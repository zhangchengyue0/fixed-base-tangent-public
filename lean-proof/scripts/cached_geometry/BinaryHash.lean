import Lake

open Lean Lake

def main (args : List String) : IO Unit := do
  let [base, list] := args | throw (IO.userError "expected a base and a tab-separated manifest")
  let mut count := 0
  for entry in (← IO.FS.readFile list).trimAscii.toString.splitOn "\n" do
    let [rel, expected] := entry.trimAscii.toString.splitOn "\t" | throw (IO.userError entry)
    let actual ← Lake.computeBinFileHash (System.FilePath.mk base / rel)
    unless actual.hex == expected do
      throw (IO.userError s!"{rel}: expected {expected}, found {actual.hex}")
    count := count + 1
  IO.println s!"{count} binary contents matched their fixed Lake output hashes"
