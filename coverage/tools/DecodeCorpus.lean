import Definitions.Def_Arm64_ISA_Decode
open Arm64

/-! Decode every distinct instruction word of a disassembled corpus (one hex word per line in the file
named by `CORPUS`), and print the words the semantics does not decode. -/

def hexVal (s : String) : Nat := s.foldl (fun n c => n * 16 + (if c.isDigit then c.toNat - 48 else c.toLower.toNat - 87)) 0

#eval do
  let ls ← IO.FS.lines "/home/claude/claude/arm64-semantics-p2m/coverage/work/words.hex"
  let mut bad : Array String := #[]
  for l in ls do
    if (decode (BitVec.ofNat 32 (hexVal l))).isNone then bad := bad.push l
  IO.FS.writeFile "/home/claude/claude/arm64-semantics-p2m/coverage/work/undecodable.hex" (String.intercalate "\n" bad.toList ++ "\n")
  IO.println s!"{ls.size} words, {bad.size} undecodable"
