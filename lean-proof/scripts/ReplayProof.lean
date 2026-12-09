import Lean.CoreM
import Lean.Replay
import Lean.Util.CollectAxioms
import Lake.Load.Manifest

/-!
Run from the project root using the pinned Lean and Mathlib artifacts:

    lake env lean --run scripts/ReplayProof.lean FixedBase.Packing FixedBase.Packing.eventual_packing_eq10

The sole imported base is `Mathlib`, including its upstream dependencies. Its search path
is built from the toolchain and the packages listed in Mathlib's own Lake manifest,
excluding the project's object directories. We then restore the target's search path,
traverse its compiled import graph and read its
additional `.olean` files as data, including private proof bodies. Every new safe, total
constant is submitted to Lean's kernel replay, regardless of its name or its use by an
endpoint. Inductive blocks are rebuilt by the kernel; constructors and recursors are
compared against the rebuilt versions. Repeated generated theorems must agree in name,
type, universe parameters and mutual block. Each additional proof body is separately
checked under a fresh theorem name against the same replayed environment. As in
`leanchecker`, unsafe and partial constants
are outside kernel replay. New axioms are rejected even when unused. For each requested
endpoint, the axiom check runs on the resulting kernel environment.

This checks one resolved set of compiled artifacts in one environment. It does not compare
source files or authenticate the trusted package cache. The script reads compacted data
only for modules outside the base, so it does not hold a second complete Mathlib import.
-/

open Lean

private unsafe def withTrustedMathlib (sysroot : System.FilePath)
    (act : Environment → IO α) : IO α := do
  let projectPath ← searchPathRef.get
  let packages := (← IO.currentDir) / ".lake" / "packages"
  let mathlib := packages / "mathlib"
  let lib := fun (pkg : System.FilePath) => pkg / ".lake" / "build" / "lib" / "lean"
  let manifest ← Lake.Manifest.load (mathlib / "lake-manifest.json")
  let deps := manifest.packages.toList.map fun p => lib (packages / p.name.toString)
  try
    searchPathRef.set ((← getBuiltinSearchPath sysroot) ++ [lib mathlib] ++ deps)
    withImportModules #[{module := `Mathlib}] {} fun env => do
      searchPathRef.set projectPath
      act env
  finally
    searchPathRef.set projectPath

private structure Inventory where
  modules : NameSet := {}
  checked : Std.HashMap Name ConstantInfo := {}
  copies : Array TheoremVal := #[]
  skipped : Nat := 0

private def readPrivateData (mod : Name) : IO ModuleData := do
  let file ← findOLean mod
  -- A module-system file requires all three parts. Never verify stripped public data.
  let server := OLeanLevel.server.adjustFileName file
  if ← server.pathExists then
    let parts ← readModuleDataParts #[file, server, OLeanLevel.private.adjustFileName file]
    if let some (data, _) := parts.back? then return data
    throw <| IO.userError s!"empty module parts: {mod}"
  let (data, _) ← readModuleData file
  if data.isModule then throw <| IO.userError s!"private module data missing: {mod}"
  return data

private partial def gather (base : Kernel.Environment) (trusted : NameSet) (mod : Name) :
    StateRefT Inventory IO Unit := do
  if trusted.contains mod || (← get).modules.contains mod then return
  modify fun s => { s with modules := s.modules.insert mod }
  let data ← readPrivateData mod
  for dep in data.imports do gather base trusted dep.module
  for ci in data.constants do
    let n := ci.name
    if ci matches .axiomInfo _ then throw <| IO.userError s!"new axiom '{n}' in {mod}"
    if ci.isUnsafe || ci.isPartial then
      modify fun s => { s with skipped := s.skipped + 1 }
    else
      if ci.getUsedConstantsAsSet.contains ``sorryAx then
        throw <| IO.userError s!"'{n}' in {mod} uses sorryAx"
      if let some prior := (← get).checked[n]? <|> base.find? n then
        match prior, ci with
        | .thmInfo a, .thmInfo b =>
          unless a.toConstantVal == b.toConstantVal && a.all == b.all do
            throw <| IO.userError s!"inconsistent theorem signatures for '{n}' in {mod}"
          modify fun s => { s with copies := s.copies.push b }
        | _, _ => throw <| IO.userError s!"non-theorem declaration collision for '{n}' in {mod}"
      else
        modify fun s => { s with checked := s.checked.insert n ci }

private def checkCopies (env : Kernel.Environment) (copies : Array TheoremVal) : IO Unit := do
  for proof in copies do
    let fresh := proof.name ++ `__kernelReplayCopy
    if (env.find? fresh).isSome then throw <| IO.userError s!"reserved name already used: {fresh}"
    let copy : ConstantInfo := .thmInfo {proof with name := fresh, all := [fresh]}
    let one : Std.HashMap Name ConstantInfo := (∅ : Std.HashMap ..).insert fresh copy
    discard <| env.replay one

private def checkEndpoint (env : Environment) (n : Name) : IO Unit := do
  let (axs, _) ← (collectAxioms n : CoreM (Array Name)).toIO
    {fileName := "ReplayProof", fileMap := default} {env}
  for ax in axs do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throw <| IO.userError s!"endpoint '{n}' depends on unexpected axiom '{ax}'"
  IO.println s!"  {n}  axioms = {axs}"

unsafe def main (args : List String) : IO UInt32 := do
  let mod :: first :: rest := args |
    throw <| IO.userError "usage: lake env lean --run scripts/ReplayProof.lean MODULE ENDPOINT [ENDPOINT ...]"
  let endpoints := (first :: rest).map String.toName
  let sysroot ← findSysroot
  initSearchPath sysroot
  let start ← IO.monoMsNow
  IO.println "Loading trusted Mathlib environment"
  withTrustedMathlib sysroot fun env => do
    let trusted := NameSet.ofList env.allImportedModuleNames.toList
    for n in trusted do
      if [`OAI, `QuadraticPi, `FixedBase].any (·.isPrefixOf n) then
        throw <| IO.userError s!"unexpected project module '{n}' in the Mathlib base"
    let base := env.toKernelEnv
    let (_, inv) ← (gather base trusted mod.toName).run {}
    for n in endpoints do
      unless inv.checked.contains n do
        throw <| IO.userError s!"endpoint '{n}' is not a new safe, total declaration in {mod}"
    IO.println s!"Replaying {inv.checked.size} distinct declarations and {inv.copies.size} repeated theorem bodies in {inv.modules.size} modules ({inv.skipped} unsafe/partial skipped)"
    let replayStart ← IO.monoMsNow
    let replayed ← base.replay inv.checked
    checkCopies replayed inv.copies
    for (n, _) in inv.checked do
      if (replayed.find? n).isNone then throw <| IO.userError s!"missing after replay: {n}"
    let checkedEnv := Environment.ofKernelEnv replayed
    for n in endpoints do checkEndpoint checkedEnv n
    IO.println s!"Verified {inv.checked.size} distinct declarations plus {inv.copies.size} repeated theorem bodies; replay and endpoint audit {(← IO.monoMsNow) - replayStart} ms; total {(← IO.monoMsNow) - start} ms"
    return 0
