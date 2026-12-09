import Lean.Replay

open Lean

structure Scan where
  seen : NameSet := {}
  checked : NameSet := {}
  referenced : Std.HashSet Name := {}
  skipped : Array (Name × Name × String) := #[]
  occurrences : Nat := 0

private def dataFor (mod : Name) : IO ModuleData := do
  let file ← findOLean mod
  let server := OLeanLevel.server.adjustFileName file
  if ← server.pathExists then
    let parts ← readModuleDataParts #[file, server, OLeanLevel.private.adjustFileName file]
    if let some (data, _) := parts.back? then return data
    throw <| IO.userError s!"empty {mod}"
  let (data, _) ← readModuleData file
  if data.isModule then throw <| IO.userError s!"missing private {mod}"
  return data

private partial def scan (mod : Name) : StateRefT Scan IO Unit := do
  if ![`FixedBase, `OAI, `QuadraticPi].contains mod.getRoot || (← get).seen.contains mod then return
  modify fun s => {s with seen := s.seen.insert mod}
  let data ← dataFor mod
  for imp in data.imports do scan imp.module
  for ci in data.constants do
    if ci.isUnsafe || ci.isPartial then
      let kind := match ci with
        | .defnInfo _ => if ci.isUnsafe then "unsafe def" else "partial def"
        | .opaqueInfo _ => "unsafe opaque"
        | .axiomInfo _ => "unsafe axiom"
        | .inductInfo _ => "unsafe inductive"
        | .ctorInfo _ => "unsafe constructor"
        | .recInfo _ => "unsafe recursor"
        | _ => "unexpected"
      modify fun s => {s with skipped := s.skipped.push (mod, ci.name, kind)}
    else
      let mut used := ci.getUsedConstantsAsSet
      match ci with
      | .inductInfo v => used := used ++ NameSet.ofList v.all
      | .ctorInfo v => used := used.insert v.induct
      | .recInfo v =>
        for r in v.rules do used := (used.insert r.ctor) ++ r.rhs.getUsedConstantsAsSet
      | _ => pure ()
      modify fun s => { s with
        checked := s.checked.insert ci.name
        occurrences := s.occurrences + 1
        referenced := used.foldl (fun acc n => acc.insert n) s.referenced }

def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let (_, s) ← (scan `FixedBase.Audit).run {}
  IO.println s!"{s.seen.size} modules; {s.checked.size} distinct safe/total; {s.occurrences} safe/total bodies; {s.referenced.size} distinct referenced symbols; {s.skipped.size} skipped"
  for (mod,n,kind) in s.skipped do
    IO.println s!"{kind} | {mod} | {n} | usedBySafe={s.referenced.contains n}"
  if !s.checked.contains `FixedBase.vb_two_div_pi then return 1
  if s.skipped.any (fun (_,n,_) => s.referenced.contains n) then return 2
  return 0


