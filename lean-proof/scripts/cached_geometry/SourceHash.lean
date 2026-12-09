import Lake
open Lean Lake

def main (args : List String) : IO Unit := do
  let [base, list, out] := args | return
  let mut rows := #[]
  for line in (← IO.FS.readFile list).trimAscii.toString.splitOn "\n" do
    let path := line.trimAscii.toString
    let n := (path.dropEnd 5).toString.replace "/" "." |>.toName
    let src ← Lake.computeTextFileHash (System.FilePath.mk base / path)
    rows := rows.push s!"{n}\t{(Lake.pureHash n).hex}\t{src.hex}"
  IO.FS.writeFile out (String.intercalate "\n" rows.toList)
