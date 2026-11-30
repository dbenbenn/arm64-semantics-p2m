import Definitions.Def_Arm64V2_Isa
open Arm64

/-! v2 decode coverage: the words v1 rejects (`coverage/work/undecodable.hex`) that v2's `isa` still rejects. -/

def hexVal (s : String) : Nat := s.foldl (fun n c => n * 16 + (if c.isDigit then c.toNat - 48 else c.toLower.toNat - 87)) 0

#eval do
  let ls ← IO.FS.lines "/home/claude/claude/arm64-semantics-p2m/coverage/work/undecodable.hex"
  let ls := ls.filter (· ≠ "")
  let mut bad : Array String := #[]
  for l in ls do
    if (V2.decode V2.isa (BitVec.ofNat 32 (hexVal l))).isNone then bad := bad.push l
  IO.FS.writeFile "/home/claude/claude/arm64-semantics-p2m/coverage/work/undecodable-v2.hex" (String.intercalate "\n" bad.toList ++ "\n")
  IO.println s!"{ls.size} v1-undecodable words, {bad.size} still undecodable in v2"
