import Lake

/-! Print Lake's content hash of each file given: the name Lake's cache stores it under.
Run with `lean --run scripts/LakeFileHash.lean FILE...`. -/

def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    IO.eprintln "usage: lean --run scripts/LakeFileHash.lean FILE..."
    return 2
  for file in args do
    IO.println (← Lake.computeBinFileHash file).hex
  return 0
