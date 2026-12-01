import Definitions.Def_Glibc_Strtoul

/-! Differential test: `Glibc.strtoulRun` in the C locale against glibc's `strtoul` (c_strtoul.c).
Reads cases.tsv (hex string, base), prints `value errno endofs` per case as c_strtoul does
(`-1` for errno unchanged and for `*endptr` not written). -/

open Glibc

def cIsSpace (c : BitVec 8) : Bool := c.toNat = 32 ∨ (9 ≤ c.toNat ∧ c.toNat ≤ 13)

def hexBytes (h : String) : List (BitVec 8) :=
  let cs := h.toList
  let nib (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toNat - 87
  (List.range (cs.length / 2)).map fun i => BitVec.ofNat 8 (16 * nib cs[2*i]! + nib cs[2*i+1]!)

def main (args : List String) : IO Unit := do
  let txt ← IO.FS.readFile args[0]!
  for l in txt.splitOn "\n" do
    if l.isEmpty then continue
    match l.splitOn "\t" with
    | [h, b] =>
      let bi := b.toInt!
      let o := strtoulRun cIsSpace (hexBytes h) (BitVec.ofInt 32 bi)
      let e : Int := match o.errno with | some x => x.toNat | none => -1
      let k : Int := match o.endOfs with | some x => x | none => -1
      IO.println s!"{o.value.toNat}\t{e}\t{k}"
    | _ => pure ()
