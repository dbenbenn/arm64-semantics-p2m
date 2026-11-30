/-
Checks for `Arm64.V2.simdElem` (AdvSIMD vector and scalar x indexed element).
Run from the repo root: `lake env lean V2Tests/SimdElem.lean` (after
`lake build Definitions.Def_Arm64V2_SimdElem Definitions.Def_Arm64V2_Semantics`). Every `#guard`
fails the file if it is false.

Instruction words and the expected disassembly were produced by LLVM 21
(`llvm-mc --disassemble --triple=aarch64 -mattr=+all`). The known-answer values in part (c) were
worked out by hand from the ASL of each instruction page (DDI 0487), not by running the Lean code.
-/
import Definitions.Def_Arm64V2_SimdElem
import Definitions.Def_Arm64V2_Semantics

open Arm64 Arm64.V2 Arm64.V2.SimdElem

/-! ## A printer in LLVM's syntax, to compare decoded fields with LLVM's disassembly -/

def vreg (r : BitVec 5) : String := "v" ++ toString r.toNat

def arr (q : Bool) : Nat → String
  | 8 => if q then "16b" else "8b"
  | 16 => if q then "8h" else "4h"
  | 32 => if q then "4s" else "2s"
  | _ => if q then "2d" else "1d"

def letter : Nat → String
  | 8 => "b"
  | 16 => "h"
  | 32 => "s"
  | _ => "d"

def Arm64.V2.SimdElem.IntOp.name : IntOp → String
  | .mul => "mul" | .mla => "mla" | .mls => "mls"
  | .sqdmulh => "sqdmulh" | .sqrdmulh => "sqrdmulh"
  | .sqrdmlah => "sqrdmlah" | .sqrdmlsh => "sqrdmlsh"
  | .mlal u => if u then "umlal" else "smlal"
  | .mlsl u => if u then "umlsl" else "smlsl"
  | .mull u => if u then "umull" else "smull"
  | .sqdmlal => "sqdmlal" | .sqdmlsl => "sqdmlsl" | .sqdmull => "sqdmull"

def Arm64.V2.SimdElem.IntOp.isLong : IntOp → Bool
  | .mlal _ | .mlsl _ | .mull _ | .sqdmlal | .sqdmlsl | .sqdmull => true
  | _ => false

def Arm64.V2.SimdElem.FpOp.name : FpOp → String
  | .fmla => "fmla" | .fmls => "fmls" | .fmul => "fmul" | .fmulx => "fmulx"

def asmText : SimdElem.Instr → String
  | .int scalar q op is32 idx rm rn rd =>
    let es := if is32 then 32 else 16
    let long := op.isLong
    let name := op.name ++ (if long && !scalar && q then "2" else "")
    let elt := vreg rm ++ "." ++ letter es ++ "[" ++ toString idx.toNat ++ "]"
    if scalar then
      name ++ " " ++ letter (if long then 2 * es else es) ++ toString rd.toNat ++ ", " ++
        letter es ++ toString rn.toNat ++ ", " ++ elt
    else
      name ++ " " ++ vreg rd ++ "." ++ (if long then arr true (2 * es) else arr q es) ++ ", " ++
        vreg rn ++ "." ++ arr q es ++ ", " ++ elt
  | .dot q u idx rm rn rd =>
    (if u then "udot" else "sdot") ++ " " ++ vreg rd ++ "." ++ arr q 32 ++ ", " ++ vreg rn ++ "." ++
      arr q 8 ++ ", " ++ vreg rm ++ ".4b[" ++ toString idx.toNat ++ "]"
  | .fp scalar q op prec idx rm rn rd =>
    let es := prec.esize
    let elt := vreg rm ++ "." ++ letter es ++ "[" ++ toString idx.toNat ++ "]"
    if scalar then
      op.name ++ " " ++ letter es ++ toString rd.toNat ++ ", " ++ letter es ++ toString rn.toNat ++
        ", " ++ elt
    else
      op.name ++ " " ++ vreg rd ++ "." ++ arr q es ++ ", " ++ vreg rn ++ "." ++ arr q es ++ ", " ++ elt

def hexVal (s : String) : Nat :=
  s.foldl (fun acc c =>
    let d := if c.isDigit then c.toNat - '0'.toNat
      else if 'a' ≤ c && c ≤ 'f' then c.toNat - 'a'.toNat + 10 else 0
    acc * 16 + d) 0

/-- `none` if line `hex|expected` agrees: v1 rejects the word, and the extension decodes it to
an instruction printing as `expected` (or rejects it when `expected` is `none`); v2's decoder routes
it to the extension. Otherwise a description of the mismatch. -/
def checkLine (l : String) : Option String :=
  match l.splitOn "|" with
  | [h, expected] =>
    let w := BitVec.ofNat 32 (hexVal h)
    let got := match simdElem.decode w with
      | some i => asmText i
      | none => "none"
    let v1Rejects := (Arm64.decode w).isNone
    let v2Routes := match V2.decode simdElem w with
      | some (.ext _) => expected != "none"
      | none => expected == "none"
      | some (.base _) => false
    if got == expected && v1Rejects && v2Routes then none
    else some (h ++ ": expected " ++ expected ++ ", got " ++ got)
  | _ => none

def checkData (d : String) : List String :=
  ((d.splitOn "\n").filter (· ≠ "")).filterMap checkLine

/-! ## (a) Corpus words

All 422 distinct words of `coverage/work/undecodable.hex` in the two by-element classes (602
occurrences in libcrypto and libmvec; `llvm-objdump` shows `fmla`, `umlal`, `fmls`, `fmul`, `umull`,
`umlsl2`). Each must decode, through the extension, to LLVM's disassembly. None is left out. -/

def corpusData : String := "4fb91bef|fmla v15.4s, v31.4s, v25.s[3]
4f991bfa|fmla v26.4s, v31.4s, v25.s[2]
4fb913fb|fmla v27.4s, v31.4s, v25.s[1]
4f9913f8|fmla v24.4s, v31.4s, v25.s[0]
4fba1818|fmla v24.4s, v0.4s, v26.s[3]
4f9a181b|fmla v27.4s, v0.4s, v26.s[2]
4fba101c|fmla v28.4s, v0.4s, v26.s[1]
4f9a1019|fmla v25.4s, v0.4s, v26.s[0]
4fa713fb|fmla v27.4s, v31.4s, v7.s[1]
4f8713fc|fmla v28.4s, v31.4s, v7.s[0]
4fb91be7|fmla v7.4s, v31.4s, v25.s[3]
4fba13f8|fmla v24.4s, v31.4s, v26.s[1]
4fba1bf9|fmla v25.4s, v31.4s, v26.s[3]
4f9a13fe|fmla v30.4s, v31.4s, v26.s[0]
4f9a1bfc|fmla v28.4s, v31.4s, v26.s[2]
4fb91847|fmla v7.4s, v2.4s, v25.s[3]
4f99185b|fmla v27.4s, v2.4s, v25.s[2]
4fb9105c|fmla v28.4s, v2.4s, v25.s[1]
4f991058|fmla v24.4s, v2.4s, v25.s[0]
4f9813be|fmla v30.4s, v29.4s, v24.s[0]
4fb813a6|fmla v6.4s, v29.4s, v24.s[1]
4f981bbc|fmla v28.4s, v29.4s, v24.s[2]
4fb81bb9|fmla v25.4s, v29.4s, v24.s[3]
4f9b53bf|fmls v31.4s, v29.4s, v27.s[0]
4fbb53bf|fmls v31.4s, v29.4s, v27.s[1]
4f9b1bfa|fmla v26.4s, v31.4s, v27.s[2]
4fbb1bfd|fmla v29.4s, v31.4s, v27.s[3]
4f861b27|fmla v7.4s, v25.4s, v6.s[2]
4f86133c|fmla v28.4s, v25.4s, v6.s[0]
4fa6533a|fmls v26.4s, v25.4s, v6.s[1]
4f9f5020|fmls v0.4s, v1.4s, v31.s[0]
4fbf5020|fmls v0.4s, v1.4s, v31.s[1]
4f9f181d|fmla v29.4s, v0.4s, v31.s[2]
4fbf181e|fmla v30.4s, v0.4s, v31.s[3]
4fbf1020|fmla v0.4s, v1.4s, v31.s[1]
4f9f181e|fmla v30.4s, v0.4s, v31.s[2]
4fbf181d|fmla v29.4s, v0.4s, v31.s[3]
4f9c13fd|fmla v29.4s, v31.4s, v28.s[0]
4fbc13fe|fmla v30.4s, v31.4s, v28.s[1]
4f9c9bff|fmul v31.4s, v31.4s, v28.s[2]
4f999bfa|fmul v26.4s, v31.4s, v25.s[2]
4f9c535f|fmls v31.4s, v26.4s, v28.s[0]
4f8e535f|fmls v31.4s, v26.4s, v14.s[0]
4f9913fd|fmla v29.4s, v31.4s, v25.s[0]
4fb913f8|fmla v24.4s, v31.4s, v25.s[1]
4fb919fd|fmla v29.4s, v15.4s, v25.s[3]
4f9b981c|fmul v28.4s, v0.4s, v27.s[2]
4f9d539f|fmls v31.4s, v28.4s, v29.s[0]
4f98539f|fmls v31.4s, v28.4s, v24.s[0]
4f9b13fe|fmla v30.4s, v31.4s, v27.s[0]
4fbb13fa|fmla v26.4s, v31.4s, v27.s[1]
4fbb1b3e|fmla v30.4s, v25.4s, v27.s[3]
4f9d101e|fmla v30.4s, v0.4s, v29.s[0]
4fbd101f|fmla v31.4s, v0.4s, v29.s[1]
4f9d1802|fmla v2.4s, v0.4s, v29.s[2]
4fbd187e|fmla v30.4s, v3.4s, v29.s[3]
4fbc1bfa|fmla v26.4s, v31.4s, v28.s[3]
4f9c1bfd|fmla v29.4s, v31.4s, v28.s[2]
4f9c13e2|fmla v2.4s, v31.4s, v28.s[0]
4fb81bf9|fmla v25.4s, v31.4s, v24.s[3]
4f981bfa|fmla v26.4s, v31.4s, v24.s[2]
4f9813ef|fmla v15.4s, v31.4s, v24.s[0]
4fb813fa|fmla v26.4s, v31.4s, v24.s[1]
4fb91807|fmla v7.4s, v0.4s, v25.s[3]
4f99181d|fmla v29.4s, v0.4s, v25.s[2]
4fb9101b|fmla v27.4s, v0.4s, v25.s[1]
4f99101a|fmla v26.4s, v0.4s, v25.s[0]
4fbb187d|fmla v29.4s, v3.4s, v27.s[3]
4f9b187e|fmla v30.4s, v3.4s, v27.s[2]
4fbb107f|fmla v31.4s, v3.4s, v27.s[1]
4f9b1062|fmla v2.4s, v3.4s, v27.s[0]
4f87535f|fmls v31.4s, v26.4s, v7.s[0]
4fb918dd|fmla v29.4s, v6.4s, v25.s[3]
4fbb181f|fmla v31.4s, v0.4s, v27.s[3]
4f9b13df|fmla v31.4s, v30.4s, v27.s[0]
4fbb13df|fmla v31.4s, v30.4s, v27.s[1]
4f9b1bdf|fmla v31.4s, v30.4s, v27.s[2]
4f9b9bfc|fmul v28.4s, v31.4s, v27.s[2]
4f87539f|fmls v31.4s, v28.4s, v7.s[0]
4f981b79|fmla v25.4s, v27.4s, v24.s[2]
4fb81b65|fmla v5.4s, v27.4s, v24.s[3]
4fb8137a|fmla v26.4s, v27.4s, v24.s[1]
4f98137e|fmla v30.4s, v27.4s, v24.s[0]
4fd81be5|fmla v5.2d, v31.2d, v24.d[1]
4fd813fb|fmla v27.2d, v31.2d, v24.d[0]
4fc313f9|fmla v25.2d, v31.2d, v3.d[0]
4fc31be6|fmla v6.2d, v31.2d, v3.d[1]
4fc21be7|fmla v7.2d, v31.2d, v2.d[1]
4fc213fc|fmla v28.2d, v31.2d, v2.d[0]
4fc4103a|fmla v26.2d, v1.2d, v4.d[0]
4fd91826|fmla v6.2d, v1.2d, v25.d[1]
4fd9103b|fmla v27.2d, v1.2d, v25.d[0]
4fc41bda|fmla v26.2d, v30.2d, v4.d[1]
4fd9183c|fmla v28.2d, v1.2d, v25.d[1]
4fd9102f|fmla v15.2d, v1.2d, v25.d[0]
4fc51839|fmla v25.2d, v1.2d, v5.d[1]
4fc5103a|fmla v26.2d, v1.2d, v5.d[0]
4fc61bbf|fmla v31.2d, v29.2d, v6.d[1]
4fc7183b|fmla v27.2d, v1.2d, v7.d[1]
4fc7103c|fmla v28.2d, v1.2d, v7.d[0]
4fc613a1|fmla v1.2d, v29.2d, v6.d[0]
4fde183a|fmla v26.2d, v1.2d, v30.d[1]
4fde103b|fmla v27.2d, v1.2d, v30.d[0]
4fc71bfc|fmla v28.2d, v31.2d, v7.d[1]
4fc6183c|fmla v28.2d, v1.2d, v6.d[1]
4fc6103e|fmla v30.2d, v1.2d, v6.d[0]
4fc7183a|fmla v26.2d, v1.2d, v7.d[1]
4fc7103b|fmla v27.2d, v1.2d, v7.d[0]
4fc71ba0|fmla v0.2d, v29.2d, v7.d[1]
4fd8183c|fmla v28.2d, v1.2d, v24.d[1]
4fd8103e|fmla v30.2d, v1.2d, v24.d[0]
4fc713a1|fmla v1.2d, v29.2d, v7.d[0]
4fc31be7|fmla v7.2d, v31.2d, v3.d[1]
4fdd1be6|fmla v6.2d, v31.2d, v29.d[1]
4fc313fe|fmla v30.2d, v31.2d, v3.d[0]
4fdd13f9|fmla v25.2d, v31.2d, v29.d[0]
4fc41bf8|fmla v24.2d, v31.2d, v4.d[1]
4fc413fb|fmla v27.2d, v31.2d, v4.d[0]
4fc61b79|fmla v25.2d, v27.2d, v6.d[1]
4fc6137f|fmla v31.2d, v27.2d, v6.d[0]
4fc713bc|fmla v28.2d, v29.2d, v7.d[0]
4fc71b1b|fmla v27.2d, v24.2d, v7.d[1]
4fda1bf8|fmla v24.2d, v31.2d, v26.d[1]
4fda13f9|fmla v25.2d, v31.2d, v26.d[0]
4fc71bfa|fmla v26.2d, v31.2d, v7.d[1]
4fc713fb|fmla v27.2d, v31.2d, v7.d[0]
4fc61bf8|fmla v24.2d, v31.2d, v6.d[1]
4fc613f9|fmla v25.2d, v31.2d, v6.d[0]
4fd51be6|fmla v6.2d, v31.2d, v21.d[1]
4fdc13fd|fmla v29.2d, v31.2d, v28.d[0]
4fdc1be2|fmla v2.2d, v31.2d, v28.d[1]
4fd513e7|fmla v7.2d, v31.2d, v21.d[0]
4fd613f8|fmla v24.2d, v31.2d, v22.d[0]
4fd61be3|fmla v3.2d, v31.2d, v22.d[1]
4fd713fe|fmla v30.2d, v31.2d, v23.d[0]
4fd71be4|fmla v4.2d, v31.2d, v23.d[1]
4fc113f9|fmla v25.2d, v31.2d, v1.d[0]
4fc11be5|fmla v5.2d, v31.2d, v1.d[1]
4fc513f9|fmla v25.2d, v31.2d, v5.d[0]
4fd81be7|fmla v7.2d, v31.2d, v24.d[1]
4fd813ef|fmla v15.2d, v31.2d, v24.d[0]
4fc51b99|fmla v25.2d, v28.2d, v5.d[1]
4fd81bfa|fmla v26.2d, v31.2d, v24.d[1]
4fcf1bdd|fmla v29.2d, v30.2d, v15.d[1]
4fcf13df|fmla v31.2d, v30.2d, v15.d[0]
4fc613fb|fmla v27.2d, v31.2d, v6.d[0]
4fc61b9b|fmla v27.2d, v28.2d, v6.d[1]
4fc61bfa|fmla v26.2d, v31.2d, v6.d[1]
4fc71bf8|fmla v24.2d, v31.2d, v7.d[1]
4fc713f9|fmla v25.2d, v31.2d, v7.d[0]
4fc713df|fmla v31.2d, v30.2d, v7.d[0]
4fc71bdd|fmla v29.2d, v30.2d, v7.d[1]
4fd71bf3|fmla v19.2d, v31.2d, v23.d[1]
4fd413fc|fmla v28.2d, v31.2d, v20.d[0]
4fd41bf2|fmla v18.2d, v31.2d, v20.d[1]
4fd713e5|fmla v5.2d, v31.2d, v23.d[0]
4fc41be2|fmla v2.2d, v31.2d, v4.d[1]
4fd11bf5|fmla v21.2d, v31.2d, v17.d[1]
4fc413e7|fmla v7.2d, v31.2d, v4.d[0]
4fd013f8|fmla v24.2d, v31.2d, v16.d[0]
4fd01bf4|fmla v20.2d, v31.2d, v16.d[1]
4fd113fd|fmla v29.2d, v31.2d, v17.d[0]
4fd9139e|fmla v30.2d, v28.2d, v25.d[0]
4fd91b9e|fmla v30.2d, v28.2d, v25.d[1]
4fc21b05|fmla v5.2d, v24.2d, v2.d[1]
4fc21304|fmla v4.2d, v24.2d, v2.d[0]
4fc793f5|fmul v21.2d, v31.2d, v7.d[0]
4fd71879|fmla v25.2d, v3.2d, v23.d[1]
4fd7107d|fmla v29.2d, v3.2d, v23.d[0]
4fc693f6|fmul v22.2d, v31.2d, v6.d[0]
4fd793f5|fmul v21.2d, v31.2d, v23.d[0]
4fc79bbd|fmul v29.2d, v29.2d, v7.d[1]
4fc193f6|fmul v22.2d, v31.2d, v1.d[0]
4fc69b9c|fmul v28.2d, v28.2d, v6.d[1]
4fd79bbd|fmul v29.2d, v29.2d, v23.d[1]
4fc293f7|fmul v23.2d, v31.2d, v2.d[0]
4fc19b18|fmul v24.2d, v24.2d, v1.d[1]
4fc29bbd|fmul v29.2d, v29.2d, v2.d[1]
4fda53df|fmls v31.2d, v30.2d, v26.d[0]
4fda5bdf|fmls v31.2d, v30.2d, v26.d[1]
4fda1be7|fmla v7.2d, v31.2d, v26.d[1]
4fda13fb|fmla v27.2d, v31.2d, v26.d[0]
4fc513fc|fmla v28.2d, v31.2d, v5.d[0]
4fc51bf8|fmla v24.2d, v31.2d, v5.d[1]
4fc61b59|fmla v25.2d, v26.2d, v6.d[1]
4fdd53df|fmls v31.2d, v30.2d, v29.d[0]
4fdd5bdf|fmls v31.2d, v30.2d, v29.d[1]
4fdd1bf8|fmla v24.2d, v31.2d, v29.d[1]
4fdd13fc|fmla v28.2d, v31.2d, v29.d[0]
4fc613fa|fmla v26.2d, v31.2d, v6.d[0]
4fc71bf9|fmla v25.2d, v31.2d, v7.d[1]
4fc61b7a|fmla v26.2d, v27.2d, v6.d[1]
4fc713fd|fmla v29.2d, v31.2d, v7.d[0]
4fda1bdf|fmla v31.2d, v30.2d, v26.d[1]
4fda13c2|fmla v2.2d, v30.2d, v26.d[0]
4fdb187f|fmla v31.2d, v3.2d, v27.d[1]
4fdb13a0|fmla v0.2d, v29.2d, v27.d[0]
4fdb13c0|fmla v0.2d, v30.2d, v27.d[0]
4fdb1bc0|fmla v0.2d, v30.2d, v27.d[1]
4fc413f9|fmla v25.2d, v31.2d, v4.d[0]
4fd81be6|fmla v6.2d, v31.2d, v24.d[1]
4fd813fa|fmla v26.2d, v31.2d, v24.d[0]
4fc41b99|fmla v25.2d, v28.2d, v4.d[1]
4fd81bfb|fmla v27.2d, v31.2d, v24.d[1]
4fd813e7|fmla v7.2d, v31.2d, v24.d[0]
4fc71bbe|fmla v30.2d, v29.2d, v7.d[1]
4fc713bf|fmla v31.2d, v29.2d, v7.d[0]
4fda13e7|fmla v7.2d, v31.2d, v26.d[0]
4fdb1bf8|fmla v24.2d, v31.2d, v27.d[1]
4fdb13f9|fmla v25.2d, v31.2d, v27.d[0]
4fda1b87|fmla v7.2d, v28.2d, v26.d[1]
4fda13e2|fmla v2.2d, v31.2d, v26.d[0]
4fda1bfe|fmla v30.2d, v31.2d, v26.d[1]
4fdb13e0|fmla v0.2d, v31.2d, v27.d[0]
4fdb187e|fmla v30.2d, v3.2d, v27.d[1]
4fd91b5e|fmla v30.2d, v26.2d, v25.d[1]
4fd91358|fmla v24.2d, v26.2d, v25.d[0]
4fc41bb9|fmla v25.2d, v29.2d, v4.d[1]
4fc413ba|fmla v26.2d, v29.2d, v4.d[0]
4fd9901e|fmul v30.2d, v0.2d, v25.d[0]
4fd85bc0|fmls v0.2d, v30.2d, v24.d[1]
4fd853c0|fmls v0.2d, v30.2d, v24.d[0]
4fd91bfa|fmla v26.2d, v31.2d, v25.d[1]
4fdc53df|fmls v31.2d, v30.2d, v28.d[0]
4fdc5bdf|fmls v31.2d, v30.2d, v28.d[1]
4fc61be7|fmla v7.2d, v31.2d, v6.d[1]
4fc413fd|fmla v29.2d, v31.2d, v4.d[0]
4fc41b5d|fmla v29.2d, v26.2d, v4.d[1]
4fde503f|fmls v31.2d, v1.2d, v30.d[0]
4fde583f|fmls v31.2d, v1.2d, v30.d[1]
4fc713fc|fmla v28.2d, v31.2d, v7.d[0]
4fc513fb|fmla v27.2d, v31.2d, v5.d[0]
4fc61bf9|fmla v25.2d, v31.2d, v6.d[1]
4fc613fd|fmla v29.2d, v31.2d, v6.d[0]
4fc51b5b|fmla v27.2d, v26.2d, v5.d[1]
4fda13e4|fmla v4.2d, v31.2d, v26.d[0]
4fc113e6|fmla v6.2d, v31.2d, v1.d[0]
4fde1bf8|fmla v24.2d, v31.2d, v30.d[1]
4fda1b84|fmla v4.2d, v28.2d, v26.d[1]
4fde13f9|fmla v25.2d, v31.2d, v30.d[0]
4fc21bfa|fmla v26.2d, v31.2d, v2.d[1]
4fc213fe|fmla v30.2d, v31.2d, v2.d[0]
2f802386|umlal v6.2d, v28.2s, v0.s[0]
2fa02387|umlal v7.2d, v28.2s, v0.s[1]
2f802b88|umlal v8.2d, v28.2s, v0.s[2]
2fa02b89|umlal v9.2d, v28.2s, v0.s[3]
2f81238a|umlal v10.2d, v28.2s, v1.s[0]
2fa1238b|umlal v11.2d, v28.2s, v1.s[1]
2f812b8c|umlal v12.2d, v28.2s, v1.s[2]
2fa12b8d|umlal v13.2d, v28.2s, v1.s[3]
2f8223a6|umlal v6.2d, v29.2s, v2.s[0]
2fa223a7|umlal v7.2d, v29.2s, v2.s[1]
2f822ba8|umlal v8.2d, v29.2s, v2.s[2]
2fa22ba9|umlal v9.2d, v29.2s, v2.s[3]
2f8323aa|umlal v10.2d, v29.2s, v3.s[0]
2fa323ab|umlal v11.2d, v29.2s, v3.s[1]
2f832bac|umlal v12.2d, v29.2s, v3.s[2]
2fa32bad|umlal v13.2d, v29.2s, v3.s[3]
2f802387|umlal v7.2d, v28.2s, v0.s[0]
2fa02388|umlal v8.2d, v28.2s, v0.s[1]
2f802b89|umlal v9.2d, v28.2s, v0.s[2]
2fa02b8a|umlal v10.2d, v28.2s, v0.s[3]
2f81238b|umlal v11.2d, v28.2s, v1.s[0]
2fa1238c|umlal v12.2d, v28.2s, v1.s[1]
2f812b8d|umlal v13.2d, v28.2s, v1.s[2]
2fa12b86|umlal v6.2d, v28.2s, v1.s[3]
2f8223a7|umlal v7.2d, v29.2s, v2.s[0]
2fa223a8|umlal v8.2d, v29.2s, v2.s[1]
2f822ba9|umlal v9.2d, v29.2s, v2.s[2]
2fa22baa|umlal v10.2d, v29.2s, v2.s[3]
2f8323ab|umlal v11.2d, v29.2s, v3.s[0]
2fa323ac|umlal v12.2d, v29.2s, v3.s[1]
2f832bad|umlal v13.2d, v29.2s, v3.s[2]
2fa32ba6|umlal v6.2d, v29.2s, v3.s[3]
2f802388|umlal v8.2d, v28.2s, v0.s[0]
2fa02389|umlal v9.2d, v28.2s, v0.s[1]
2f802b8a|umlal v10.2d, v28.2s, v0.s[2]
2fa02b8b|umlal v11.2d, v28.2s, v0.s[3]
2f81238c|umlal v12.2d, v28.2s, v1.s[0]
2fa1238d|umlal v13.2d, v28.2s, v1.s[1]
2f812b86|umlal v6.2d, v28.2s, v1.s[2]
2fa12b87|umlal v7.2d, v28.2s, v1.s[3]
2f8223a8|umlal v8.2d, v29.2s, v2.s[0]
2fa223a9|umlal v9.2d, v29.2s, v2.s[1]
2f822baa|umlal v10.2d, v29.2s, v2.s[2]
2fa22bab|umlal v11.2d, v29.2s, v2.s[3]
2f8323ac|umlal v12.2d, v29.2s, v3.s[0]
2fa323ad|umlal v13.2d, v29.2s, v3.s[1]
2f832ba6|umlal v6.2d, v29.2s, v3.s[2]
2fa32ba7|umlal v7.2d, v29.2s, v3.s[3]
2f802389|umlal v9.2d, v28.2s, v0.s[0]
2fa0238a|umlal v10.2d, v28.2s, v0.s[1]
2f802b8b|umlal v11.2d, v28.2s, v0.s[2]
2fa02b8c|umlal v12.2d, v28.2s, v0.s[3]
2f81238d|umlal v13.2d, v28.2s, v1.s[0]
2fa12386|umlal v6.2d, v28.2s, v1.s[1]
2f812b87|umlal v7.2d, v28.2s, v1.s[2]
2fa12b88|umlal v8.2d, v28.2s, v1.s[3]
2f8223a9|umlal v9.2d, v29.2s, v2.s[0]
2fa223aa|umlal v10.2d, v29.2s, v2.s[1]
2f822bab|umlal v11.2d, v29.2s, v2.s[2]
2fa22bac|umlal v12.2d, v29.2s, v2.s[3]
2f8323ad|umlal v13.2d, v29.2s, v3.s[0]
2fa323a6|umlal v6.2d, v29.2s, v3.s[1]
2f832ba7|umlal v7.2d, v29.2s, v3.s[2]
2fa32ba8|umlal v8.2d, v29.2s, v3.s[3]
2f80238a|umlal v10.2d, v28.2s, v0.s[0]
2fa0238b|umlal v11.2d, v28.2s, v0.s[1]
2f802b8c|umlal v12.2d, v28.2s, v0.s[2]
2fa02b8d|umlal v13.2d, v28.2s, v0.s[3]
2f812386|umlal v6.2d, v28.2s, v1.s[0]
2fa12387|umlal v7.2d, v28.2s, v1.s[1]
2f812b88|umlal v8.2d, v28.2s, v1.s[2]
2fa12b89|umlal v9.2d, v28.2s, v1.s[3]
2f8223aa|umlal v10.2d, v29.2s, v2.s[0]
2fa223ab|umlal v11.2d, v29.2s, v2.s[1]
2f822bac|umlal v12.2d, v29.2s, v2.s[2]
2fa22bad|umlal v13.2d, v29.2s, v2.s[3]
2f8323a6|umlal v6.2d, v29.2s, v3.s[0]
2fa323a7|umlal v7.2d, v29.2s, v3.s[1]
2f832ba8|umlal v8.2d, v29.2s, v3.s[2]
2fa32ba9|umlal v9.2d, v29.2s, v3.s[3]
2f80238b|umlal v11.2d, v28.2s, v0.s[0]
2fa0238c|umlal v12.2d, v28.2s, v0.s[1]
2f802b8d|umlal v13.2d, v28.2s, v0.s[2]
2fa02b86|umlal v6.2d, v28.2s, v0.s[3]
2f812387|umlal v7.2d, v28.2s, v1.s[0]
2fa12388|umlal v8.2d, v28.2s, v1.s[1]
2f812b89|umlal v9.2d, v28.2s, v1.s[2]
2fa12b8a|umlal v10.2d, v28.2s, v1.s[3]
2f8223ab|umlal v11.2d, v29.2s, v2.s[0]
2fa223ac|umlal v12.2d, v29.2s, v2.s[1]
2f822bad|umlal v13.2d, v29.2s, v2.s[2]
2fa22ba6|umlal v6.2d, v29.2s, v2.s[3]
2f8323a7|umlal v7.2d, v29.2s, v3.s[0]
2fa323a8|umlal v8.2d, v29.2s, v3.s[1]
2f832ba9|umlal v9.2d, v29.2s, v3.s[2]
2fa32baa|umlal v10.2d, v29.2s, v3.s[3]
2f80238c|umlal v12.2d, v28.2s, v0.s[0]
2fa0238d|umlal v13.2d, v28.2s, v0.s[1]
2f802b86|umlal v6.2d, v28.2s, v0.s[2]
2fa02b87|umlal v7.2d, v28.2s, v0.s[3]
2f812388|umlal v8.2d, v28.2s, v1.s[0]
2fa12389|umlal v9.2d, v28.2s, v1.s[1]
2f812b8a|umlal v10.2d, v28.2s, v1.s[2]
2fa12b8b|umlal v11.2d, v28.2s, v1.s[3]
2f8223ac|umlal v12.2d, v29.2s, v2.s[0]
2fa223ad|umlal v13.2d, v29.2s, v2.s[1]
2f822ba6|umlal v6.2d, v29.2s, v2.s[2]
2fa22ba7|umlal v7.2d, v29.2s, v2.s[3]
2f8323a8|umlal v8.2d, v29.2s, v3.s[0]
2fa323a9|umlal v9.2d, v29.2s, v3.s[1]
2f832baa|umlal v10.2d, v29.2s, v3.s[2]
2fa32bab|umlal v11.2d, v29.2s, v3.s[3]
2f80238d|umlal v13.2d, v28.2s, v0.s[0]
2fa02386|umlal v6.2d, v28.2s, v0.s[1]
2f802b87|umlal v7.2d, v28.2s, v0.s[2]
2fa02b88|umlal v8.2d, v28.2s, v0.s[3]
2f812389|umlal v9.2d, v28.2s, v1.s[0]
2fa1238a|umlal v10.2d, v28.2s, v1.s[1]
2f812b8b|umlal v11.2d, v28.2s, v1.s[2]
2fa12b8c|umlal v12.2d, v28.2s, v1.s[3]
2f8223ad|umlal v13.2d, v29.2s, v2.s[0]
2fa223a6|umlal v6.2d, v29.2s, v2.s[1]
2f822ba7|umlal v7.2d, v29.2s, v2.s[2]
2fa22ba8|umlal v8.2d, v29.2s, v2.s[3]
2f8323a9|umlal v9.2d, v29.2s, v3.s[0]
2fa323aa|umlal v10.2d, v29.2s, v3.s[1]
2f832bab|umlal v11.2d, v29.2s, v3.s[2]
2fa32bac|umlal v12.2d, v29.2s, v3.s[3]
6f616978|umlsl2 v24.4s, v11.8h, v1.h[6]
2f87a9d7|umull v23.2d, v14.2s, v7.s[2]
2f85a9d6|umull v22.2d, v14.2s, v5.s[2]
2f83a9d5|umull v21.2d, v14.2s, v3.s[2]
2f81a9d4|umull v20.2d, v14.2s, v1.s[2]
2f80a9d3|umull v19.2d, v14.2s, v0.s[2]
2f8529f7|umlal v23.2d, v15.2s, v5.s[2]
2f8329f6|umlal v22.2d, v15.2s, v3.s[2]
2f8129f5|umlal v21.2d, v15.2s, v1.s[2]
2f8029f4|umlal v20.2d, v15.2s, v0.s[2]
2f8829f3|umlal v19.2d, v15.2s, v8.s[2]
2f832a17|umlal v23.2d, v16.2s, v3.s[2]
2f812a16|umlal v22.2d, v16.2s, v1.s[2]
2f802a15|umlal v21.2d, v16.2s, v0.s[2]
2f882a14|umlal v20.2d, v16.2s, v8.s[2]
2f862a13|umlal v19.2d, v16.2s, v6.s[2]
2f812a37|umlal v23.2d, v17.2s, v1.s[2]
2f802a36|umlal v22.2d, v17.2s, v0.s[2]
2f882a35|umlal v21.2d, v17.2s, v8.s[2]
2f862a34|umlal v20.2d, v17.2s, v6.s[2]
2f842a33|umlal v19.2d, v17.2s, v4.s[2]
2f802a57|umlal v23.2d, v18.2s, v0.s[2]
2f882a56|umlal v22.2d, v18.2s, v8.s[2]
2f862a55|umlal v21.2d, v18.2s, v6.s[2]
2f842a54|umlal v20.2d, v18.2s, v4.s[2]
2f822a53|umlal v19.2d, v18.2s, v2.s[2]
2f812176|umlal v22.2d, v11.2s, v1.s[0]
2f862173|umlal v19.2d, v11.2s, v6.s[0]
2f832177|umlal v23.2d, v11.2s, v3.s[0]
2f882174|umlal v20.2d, v11.2s, v8.s[0]
2f802175|umlal v21.2d, v11.2s, v0.s[0]
2f852136|umlal v22.2d, v9.2s, v5.s[0]
2f872137|umlal v23.2d, v9.2s, v7.s[0]
2f832135|umlal v21.2d, v9.2s, v3.s[0]
2f802133|umlal v19.2d, v9.2s, v0.s[0]
2f812134|umlal v20.2d, v9.2s, v1.s[0]
2f832156|umlal v22.2d, v10.2s, v3.s[0]
2f852157|umlal v23.2d, v10.2s, v5.s[0]
2f882153|umlal v19.2d, v10.2s, v8.s[0]
2f812155|umlal v21.2d, v10.2s, v1.s[0]
2f802154|umlal v20.2d, v10.2s, v0.s[0]
2f802196|umlal v22.2d, v12.2s, v0.s[0]
2f842193|umlal v19.2d, v12.2s, v4.s[0]
2f812197|umlal v23.2d, v12.2s, v1.s[0]
2f862194|umlal v20.2d, v12.2s, v6.s[0]
2f882195|umlal v21.2d, v12.2s, v8.s[0]
2f8821b6|umlal v22.2d, v13.2s, v8.s[0]
2f8221b3|umlal v19.2d, v13.2s, v2.s[0]
2f8021b7|umlal v23.2d, v13.2s, v0.s[0]
2f8421b4|umlal v20.2d, v13.2s, v4.s[0]
2f8621b5|umlal v21.2d, v13.2s, v6.s[0]
6f736261|umlsl2 v1.4s, v19.8h, v3.h[3]"

#guard (corpusData.splitOn "\n").length == 422
#guard checkData corpusData == []

/-! ## (b) Whole-class sweep

Every combination of `scalar`/`Q`/`U`/`size`/`opcode`/`L`/`M`/`H` (3072 field patterns), twice,
with random `Rm<3:0>`, `Rn`, `Rd`: 6144 words. Expected: LLVM's disassembly when LLVM decodes it as
one of the covered instructions, otherwise `none` (UNALLOCATED, or a form left out: `FMLAL`/`FMLSL`,
`FCMLA`, `SUDOT`/`USDOT`, `BFDOT`/`BFMLAL`, FEAT_FP8 `FDOT`/`FMLAL{B,T}`/`FMLALL*`). -/

def sweepData : String := "0f040075|none
0f0b0a65|none
0f150260|none
0f1608cf|none
0f2a0310|none
0f220824|none
0f360334|none
0f360964|none
0f061196|fmla v22.4h, v12.4h, v6.h[0]
0f021a13|fmla v19.4h, v16.4h, v2.h[4]
0f181104|fmla v4.4h, v8.4h, v8.h[1]
0f181b94|fmla v20.4h, v28.4h, v8.h[5]
0f241242|fmla v2.4h, v18.4h, v4.h[2]
0f2b187d|fmla v29.4h, v3.4h, v11.h[6]
0f36134b|fmla v11.4h, v26.4h, v6.h[3]
0f3418da|fmla v26.4h, v6.4h, v4.h[7]
0f072080|none
0f022b3e|none
0f14220d|none
0f1e2aac|none
0f22224c|none
0f25286f|none
0f3422ef|none
0f3b283b|none
0f083031|none
0f073bfb|none
0f1e337d|none
0f1f3afe|none
0f2c30bf|none
0f293b7a|none
0f3c329b|none
0f303b95|none
0f0943f4|none
0f024bd6|none
0f1442cc|none
0f1e4acc|none
0f214274|none
0f294911|none
0f32418d|none
0f364be3|none
0f065284|fmls v4.4h, v20.4h, v6.h[0]
0f0e5981|fmls v1.4h, v12.4h, v14.h[4]
0f1551c2|fmls v2.4h, v14.4h, v5.h[1]
0f1f599b|fmls v27.4h, v12.4h, v15.h[5]
0f2f5350|fmls v16.4h, v26.4h, v15.h[2]
0f2f5b4e|fmls v14.4h, v26.4h, v15.h[6]
0f3c504f|fmls v15.4h, v2.4h, v12.h[3]
0f3c5ab3|fmls v19.4h, v21.4h, v12.h[7]
0f0f603b|none
0f056a98|none
0f1b60d2|none
0f15694c|none
0f216193|none
0f206afb|none
0f33605f|none
0f3c6ab5|none
0f087012|none
0f0c7be5|none
0f177136|none
0f107b11|none
0f2f714d|none
0f297951|none
0f32724c|none
0f377a2c|none
0f0783c3|none
0f058908|none
0f11807c|none
0f1e8bab|none
0f2283a9|none
0f2a8810|none
0f318252|none
0f3489c5|none
0f099319|fmul v25.4h, v24.4h, v9.h[0]
0f0f9aa1|fmul v1.4h, v21.4h, v15.h[4]
0f13904f|fmul v15.4h, v2.4h, v3.h[1]
0f17983b|fmul v27.4h, v1.4h, v7.h[5]
0f259013|fmul v19.4h, v0.4h, v5.h[2]
0f279818|fmul v24.4h, v0.4h, v7.h[6]
0f3090e8|fmul v8.4h, v7.4h, v0.h[3]
0f399836|fmul v22.4h, v1.4h, v9.h[7]
0f0aa0c4|none
0f04aa61|none
0f19a3fe|none
0f1ca957|none
0f2ea0d4|none
0f22aa04|none
0f37a302|none
0f3aab12|none
0f0eb0ee|none
0f0abab4|none
0f1ab37e|none
0f1bba9b|none
0f27b024|none
0f24bb8f|none
0f38b06a|none
0f31bae0|none
0f0dc206|none
0f03c9a1|none
0f19c110|none
0f10cb0d|none
0f2fc0db|none
0f2ec998|none
0f3fc21b|none
0f30ca34|none
0f0fd264|none
0f01dbb6|none
0f1ad3ae|none
0f19d9d5|none
0f26d064|none
0f24d82d|none
0f38d34c|none
0f35d83d|none
0f06e217|none
0f03e80f|none
0f19e050|none
0f13e9ef|none
0f28e1f3|none
0f2dea25|none
0f3be190|none
0f36eae0|none
0f0ff2f0|none
0f07f82c|none
0f19f049|none
0f18fbe2|none
0f22f26f|none
0f28fbfa|none
0f3cf008|none
0f3efb4b|none
0f450158|none
0f480ad2|none
0f590380|none
0f550ad7|none
0f6e0139|none
0f6b0a3b|none
0f770114|none
0f7d0b23|none
0f4c117b|none
0f491b23|none
0f511108|none
0f5619d1|none
0f6310d6|none
0f631bd1|none
0f7411da|none
0f7b1bd6|none
0f4f2014|smlal v20.4s, v0.4h, v15.h[0]
0f4228b7|smlal v23.4s, v5.4h, v2.h[4]
0f532246|smlal v6.4s, v18.4h, v3.h[1]
0f502b9a|smlal v26.4s, v28.4h, v0.h[5]
0f6b20aa|smlal v10.4s, v5.4h, v11.h[2]
0f6f2a65|smlal v5.4s, v19.4h, v15.h[6]
0f7723cf|smlal v15.4s, v30.4h, v7.h[3]
0f7c29c1|smlal v1.4s, v14.4h, v12.h[7]
0f4f3188|sqdmlal v8.4s, v12.4h, v15.h[0]
0f413a27|sqdmlal v7.4s, v17.4h, v1.h[4]
0f513242|sqdmlal v2.4s, v18.4h, v1.h[1]
0f5d38f4|sqdmlal v20.4s, v7.4h, v13.h[5]
0f643177|sqdmlal v23.4s, v11.4h, v4.h[2]
0f6c3ac7|sqdmlal v7.4s, v22.4h, v12.h[6]
0f7d3095|sqdmlal v21.4s, v4.4h, v13.h[3]
0f7d399b|sqdmlal v27.4s, v12.4h, v13.h[7]
0f4142ff|none
0f4948c9|none
0f5f419e|none
0f5e4a34|none
0f634050|none
0f6949ed|none
0f7141e7|none
0f724a90|none
0f4b51fd|none
0f495920|none
0f5b51e9|none
0f5d5864|none
0f6050b6|none
0f605b2e|none
0f72509c|none
0f715847|none
0f4461a4|smlsl v4.4s, v13.4h, v4.h[0]
0f436877|smlsl v23.4s, v3.4h, v3.h[4]
0f5f621a|smlsl v26.4s, v16.4h, v15.h[1]
0f5a6972|smlsl v18.4s, v11.4h, v10.h[5]
0f666063|smlsl v3.4s, v3.4h, v6.h[2]
0f676be4|smlsl v4.4s, v31.4h, v7.h[6]
0f79608b|smlsl v11.4s, v4.4h, v9.h[3]
0f726858|smlsl v24.4s, v2.4h, v2.h[7]
0f4a730d|sqdmlsl v13.4s, v24.4h, v10.h[0]
0f4c7a52|sqdmlsl v18.4s, v18.4h, v12.h[4]
0f537004|sqdmlsl v4.4s, v0.4h, v3.h[1]
0f577a7c|sqdmlsl v28.4s, v19.4h, v7.h[5]
0f697117|sqdmlsl v23.4s, v8.4h, v9.h[2]
0f6f788c|sqdmlsl v12.4s, v4.4h, v15.h[6]
0f7871b9|sqdmlsl v25.4s, v13.4h, v8.h[3]
0f7f7b7b|sqdmlsl v27.4s, v27.4h, v15.h[7]
0f4981e3|mul v3.4h, v15.4h, v9.h[0]
0f4c89b1|mul v17.4h, v13.4h, v12.h[4]
0f548170|mul v16.4h, v11.4h, v4.h[1]
0f538b09|mul v9.4h, v24.4h, v3.h[5]
0f6182cc|mul v12.4h, v22.4h, v1.h[2]
0f6b8b8a|mul v10.4h, v28.4h, v11.h[6]
0f7b839b|mul v27.4h, v28.4h, v11.h[3]
0f7f8a6b|mul v11.4h, v19.4h, v15.h[7]
0f419121|none
0f489800|none
0f549083|none
0f569842|none
0f6d924b|none
0f67994c|none
0f7c9118|none
0f7f98c5|none
0f4ca32a|smull v10.4s, v25.4h, v12.h[0]
0f4eaaab|smull v11.4s, v21.4h, v14.h[4]
0f56a0e0|smull v0.4s, v7.4h, v6.h[1]
0f57a889|smull v9.4s, v4.4h, v7.h[5]
0f67a17e|smull v30.4s, v11.4h, v7.h[2]
0f65a9d3|smull v19.4s, v14.4h, v5.h[6]
0f73a0e1|smull v1.4s, v7.4h, v3.h[3]
0f79abe9|smull v9.4s, v31.4h, v9.h[7]
0f43b0fb|sqdmull v27.4s, v7.4h, v3.h[0]
0f44bbe5|sqdmull v5.4s, v31.4h, v4.h[4]
0f53b2b2|sqdmull v18.4s, v21.4h, v3.h[1]
0f57bbd4|sqdmull v20.4s, v30.4h, v7.h[5]
0f67b305|sqdmull v5.4s, v24.4h, v7.h[2]
0f6aba9f|sqdmull v31.4s, v20.4h, v10.h[6]
0f72b305|sqdmull v5.4s, v24.4h, v2.h[3]
0f75bbdc|sqdmull v28.4s, v30.4h, v5.h[7]
0f42c23e|sqdmulh v30.4h, v17.4h, v2.h[0]
0f4acb23|sqdmulh v3.4h, v25.4h, v10.h[4]
0f5dc118|sqdmulh v24.4h, v8.4h, v13.h[1]
0f57cb71|sqdmulh v17.4h, v27.4h, v7.h[5]
0f61c2f5|sqdmulh v21.4h, v23.4h, v1.h[2]
0f6eca9b|sqdmulh v27.4h, v20.4h, v14.h[6]
0f79c2f4|sqdmulh v20.4h, v23.4h, v9.h[3]
0f72c913|sqdmulh v19.4h, v8.4h, v2.h[7]
0f44d33d|sqrdmulh v29.4h, v25.4h, v4.h[0]
0f4dda16|sqrdmulh v22.4h, v16.4h, v13.h[4]
0f53d28a|sqrdmulh v10.4h, v20.4h, v3.h[1]
0f57d909|sqrdmulh v9.4h, v8.4h, v7.h[5]
0f62d2ea|sqrdmulh v10.4h, v23.4h, v2.h[2]
0f62dbc0|sqrdmulh v0.4h, v30.4h, v2.h[6]
0f78d1e7|sqrdmulh v7.4h, v15.4h, v8.h[3]
0f70d849|sqrdmulh v9.4h, v2.4h, v0.h[7]
0f45e1fd|none
0f41e97f|none
0f59e0fe|none
0f5de983|none
0f6ae00e|none
0f63e9b4|none
0f7ce0f5|none
0f73e8fe|none
0f4cf163|none
0f4cf9da|none
0f58f144|none
0f55f98f|none
0f69f22d|none
0f68f833|none
0f74f372|none
0f7bf894|none
0f8d028b|none
0f800825|none
0f9903cc|none
0f9f0ab8|none
0fa7009d|none
0fa70ac9|none
0fbc02ec|none
0fb70bb0|none
0f8b1201|fmla v1.2s, v16.2s, v11.s[0]
0f881af8|fmla v24.2s, v23.2s, v8.s[2]
0f941003|fmla v3.2s, v0.2s, v20.s[0]
0f9c1b85|fmla v5.2s, v28.2s, v28.s[2]
0fab121b|fmla v27.2s, v16.2s, v11.s[1]
0fad1a17|fmla v23.2s, v16.2s, v13.s[3]
0fb013d3|fmla v19.2s, v30.2s, v16.s[1]
0fb01b16|fmla v22.2s, v24.2s, v16.s[3]
0f8e203f|smlal v31.2d, v1.2s, v14.s[0]
0f88299e|smlal v30.2d, v12.2s, v8.s[2]
0f9e2380|smlal v0.2d, v28.2s, v30.s[0]
0f9a2a1d|smlal v29.2d, v16.2s, v26.s[2]
0fa42137|smlal v23.2d, v9.2s, v4.s[1]
0fa9299f|smlal v31.2d, v12.2s, v9.s[3]
0fb0224a|smlal v10.2d, v18.2s, v16.s[1]
0fb429f8|smlal v24.2d, v15.2s, v20.s[3]
0f853098|sqdmlal v24.2d, v4.2s, v5.s[0]
0f8d3b7b|sqdmlal v27.2d, v27.2s, v13.s[2]
0f9a32cd|sqdmlal v13.2d, v22.2s, v26.s[0]
0f933b3d|sqdmlal v29.2d, v25.2s, v19.s[2]
0fa53119|sqdmlal v25.2d, v8.2s, v5.s[1]
0fae39aa|sqdmlal v10.2d, v13.2s, v14.s[3]
0fb13272|sqdmlal v18.2d, v19.2s, v17.s[1]
0fbd39a2|sqdmlal v2.2d, v13.2s, v29.s[3]
0f844135|none
0f894b1d|none
0f9a425c|none
0f944a27|none
0fa043f3|none
0fa649cb|none
0fb6439a|none
0fb5481f|none
0f8d52d0|fmls v16.2s, v22.2s, v13.s[0]
0f8258a4|fmls v4.2s, v5.2s, v2.s[2]
0f92516b|fmls v11.2s, v11.2s, v18.s[0]
0f995bfd|fmls v29.2s, v31.2s, v25.s[2]
0fac5119|fmls v25.2s, v8.2s, v12.s[1]
0fa95aa7|fmls v7.2s, v21.2s, v9.s[3]
0fba53e6|fmls v6.2s, v31.2s, v26.s[1]
0fbf5afc|fmls v28.2s, v23.2s, v31.s[3]
0f826063|smlsl v3.2d, v3.2s, v2.s[0]
0f866951|smlsl v17.2d, v10.2s, v6.s[2]
0f976041|smlsl v1.2d, v2.2s, v23.s[0]
0f9e6bfe|smlsl v30.2d, v31.2s, v30.s[2]
0fa16125|smlsl v5.2d, v9.2s, v1.s[1]
0fa46934|smlsl v20.2d, v9.2s, v4.s[3]
0fb0623c|smlsl v28.2d, v17.2s, v16.s[1]
0fb96a0e|smlsl v14.2d, v16.2s, v25.s[3]
0f8271c6|sqdmlsl v6.2d, v14.2s, v2.s[0]
0f80785b|sqdmlsl v27.2d, v2.2s, v0.s[2]
0f947244|sqdmlsl v4.2d, v18.2s, v20.s[0]
0f9e7b7f|sqdmlsl v31.2d, v27.2s, v30.s[2]
0fa570fc|sqdmlsl v28.2d, v7.2s, v5.s[1]
0fa5791f|sqdmlsl v31.2d, v8.2s, v5.s[3]
0fb47305|sqdmlsl v5.2d, v24.2s, v20.s[1]
0fb97a7e|sqdmlsl v30.2d, v19.2s, v25.s[3]
0f8182e9|mul v9.2s, v23.2s, v1.s[0]
0f8688b6|mul v22.2s, v5.2s, v6.s[2]
0f95810b|mul v11.2s, v8.2s, v21.s[0]
0f9c886d|mul v13.2s, v3.2s, v28.s[2]
0fab82ea|mul v10.2s, v23.2s, v11.s[1]
0fa58930|mul v16.2s, v9.2s, v5.s[3]
0fba828a|mul v10.2s, v20.2s, v26.s[1]
0fb58a52|mul v18.2s, v18.2s, v21.s[3]
0f839130|fmul v16.2s, v9.2s, v3.s[0]
0f809883|fmul v3.2s, v4.2s, v0.s[2]
0f9d937a|fmul v26.2s, v27.2s, v29.s[0]
0f999a24|fmul v4.2s, v17.2s, v25.s[2]
0faa92ef|fmul v15.2s, v23.2s, v10.s[1]
0fa299ec|fmul v12.2s, v15.2s, v2.s[3]
0fb0924d|fmul v13.2s, v18.2s, v16.s[1]
0fbe9a4c|fmul v12.2s, v18.2s, v30.s[3]
0f82a1bc|smull v28.2d, v13.2s, v2.s[0]
0f80a816|smull v22.2d, v0.2s, v0.s[2]
0f92a37a|smull v26.2d, v27.2s, v18.s[0]
0f92a8f8|smull v24.2d, v7.2s, v18.s[2]
0fa1a1c7|smull v7.2d, v14.2s, v1.s[1]
0fa0aab7|smull v23.2d, v21.2s, v0.s[3]
0fbaa138|smull v24.2d, v9.2s, v26.s[1]
0fb1a948|smull v8.2d, v10.2s, v17.s[3]
0f89b0c3|sqdmull v3.2d, v6.2s, v9.s[0]
0f82b90e|sqdmull v14.2d, v8.2s, v2.s[2]
0f9bb3ce|sqdmull v14.2d, v30.2s, v27.s[0]
0f9abbba|sqdmull v26.2d, v29.2s, v26.s[2]
0fa6b347|sqdmull v7.2d, v26.2s, v6.s[1]
0fa7b811|sqdmull v17.2d, v0.2s, v7.s[3]
0fb9b171|sqdmull v17.2d, v11.2s, v25.s[1]
0fbab9fe|sqdmull v30.2d, v15.2s, v26.s[3]
0f8cc36b|sqdmulh v11.2s, v27.2s, v12.s[0]
0f81c982|sqdmulh v2.2s, v12.2s, v1.s[2]
0f9bc332|sqdmulh v18.2s, v25.2s, v27.s[0]
0f94c9eb|sqdmulh v11.2s, v15.2s, v20.s[2]
0fa3c11f|sqdmulh v31.2s, v8.2s, v3.s[1]
0fadc86d|sqdmulh v13.2s, v3.2s, v13.s[3]
0fb2c0a7|sqdmulh v7.2s, v5.2s, v18.s[1]
0fbdc91e|sqdmulh v30.2s, v8.2s, v29.s[3]
0f8fd21e|sqrdmulh v30.2s, v16.2s, v15.s[0]
0f8ed8cc|sqrdmulh v12.2s, v6.2s, v14.s[2]
0f9cd253|sqrdmulh v19.2s, v18.2s, v28.s[0]
0f9fd982|sqrdmulh v2.2s, v12.2s, v31.s[2]
0fa1d1d7|sqrdmulh v23.2s, v14.2s, v1.s[1]
0facda48|sqrdmulh v8.2s, v18.2s, v12.s[3]
0fb2d2a9|sqrdmulh v9.2s, v21.2s, v18.s[1]
0fb9db4c|sqrdmulh v12.2s, v26.2s, v25.s[3]
0f82e20f|sdot v15.2s, v16.8b, v2.4b[0]
0f8ce9a2|sdot v2.2s, v13.8b, v12.4b[2]
0f9ee0f2|sdot v18.2s, v7.8b, v30.4b[0]
0f95e94a|sdot v10.2s, v10.8b, v21.4b[2]
0fa5e3f6|sdot v22.2s, v31.8b, v5.4b[1]
0fa8ebc8|sdot v8.2s, v30.8b, v8.4b[3]
0fbde3e9|sdot v9.2s, v31.8b, v29.4b[1]
0fb0e931|sdot v17.2s, v9.8b, v16.4b[3]
0f83f361|none
0f86fb52|none
0f9cf3de|none
0f98f807|none
0fa5f0c2|none
0faff865|none
0fb5f3a2|none
0fbbf898|none
0fc201da|none
0fc40831|none
0fdf030e|none
0fd30af8|none
0fed021c|none
0fe80996|none
0ff200e8|none
0ff10b92|none
0fcd13d3|none
0fc01869|none
0fdc1325|none
0fd51b66|none
0feb10dd|none
0feb1a07|none
0ff31378|none
0ffe1be4|none
0fc720c5|none
0fcf2883|none
0fd522b6|none
0fde28ed|none
0fe122b4|none
0fef2993|none
0ffe20f5|none
0ff22b74|none
0fc73376|none
0fc23b7c|none
0fd63066|none
0fdf3a59|none
0fea3143|none
0fe738d2|none
0ff232d3|none
0ff63905|none
0fcb40c4|none
0fc14969|none
0fdf41a1|none
0fd04837|none
0fe841ca|none
0fe94a71|none
0ff1415f|none
0ffb4a44|none
0fca5082|none
0fcc5830|none
0fd150f9|none
0fd359ea|none
0fe852e2|none
0fe2584c|none
0fff50f3|none
0ffa59f7|none
0fc06027|none
0fcb6ab8|none
0fd06335|none
0fdf6934|none
0fee6268|none
0fec6994|none
0ff16230|none
0ff76903|none
0fcf719b|none
0fc878b4|none
0fd67081|none
0fdd792c|none
0feb7032|none
0fe97ac6|none
0ffe731f|none
0fff7a69|none
0fc48190|none
0fcd8a02|none
0fd98218|none
0fd288b0|none
0fef81bf|none
0fe589bd|none
0ff28016|none
0ffc8801|none
0fc49011|none
0fc99b5e|none
0fdf908f|none
0fd199ae|none
0fec920b|none
0fec990b|none
0ff19383|none
0ffe98d2|none
0fc0a350|none
0fc0a98e|none
0fdca375|none
0fd0a814|none
0fe1a241|none
0fe0a9cb|none
0fffa059|none
0ff4aa7c|none
0fc3b32a|none
0fcebbcc|none
0fd3b247|none
0fd0bbd1|none
0fe1b282|none
0feabba3|none
0ff4b3d8|none
0ff5bb84|none
0fc0c093|none
0fcbc8a0|none
0fd2c080|none
0fdfcb82|none
0fe5c1a4|none
0fe4c9ee|none
0ff6c28a|none
0ffac810|none
0fcfd3e8|none
0fc2d82b|none
0fd2d20d|none
0fd1d8dc|none
0fecd34f|none
0fe0d86f|none
0ff0d000|none
0ff3da27|none
0fc5e13f|none
0fcbe9b6|none
0fd8e1a6|none
0fdbea1c|none
0febe353|none
0fe4eb8b|none
0ff1e0a5|none
0ffde914|none
0fc5f2cb|none
0fcaf909|none
0fd5f0c4|none
0fd3fb87|none
0fe6f177|none
0fe8fb68|none
0ff7f3c1|none
0ff4f803|none
2f0800c5|none
2f06098c|none
2f1402ea|none
2f140adc|none
2f250197|none
2f210843|none
2f370057|none
2f3c080e|none
2f0c10ad|none
2f0d197d|none
2f1f11aa|none
2f111a14|none
2f2e138a|none
2f25185d|none
2f35117d|none
2f371a80|none
2f02221a|none
2f0c2b44|none
2f182034|none
2f182b7f|none
2f2f23b7|none
2f2c2bb1|none
2f38217d|none
2f3c2804|none
2f06304f|none
2f013b65|none
2f163239|none
2f1e3877|none
2f27312a|none
2f273923|none
2f3b3346|none
2f3138db|none
2f0a4089|none
2f044ac2|none
2f114352|none
2f114b74|none
2f2a4330|none
2f2848fb|none
2f374246|none
2f3149e1|none
2f09516b|none
2f0e59d2|none
2f15515c|none
2f1b5a64|none
2f205394|none
2f295944|none
2f3c5348|none
2f3e5825|none
2f0e63ec|none
2f096a19|none
2f18617d|none
2f1a6a89|none
2f24637e|none
2f256934|none
2f3861f2|none
2f3a69b0|none
2f0373fc|none
2f057918|none
2f1a711f|none
2f167859|none
2f207063|none
2f2f7876|none
2f3272da|none
2f367848|none
2f018245|none
2f0588e8|none
2f158146|none
2f1e8b3d|none
2f29839f|none
2f2d8953|none
2f3b83b6|none
2f338b93|none
2f0493f2|fmulx v18.4h, v31.4h, v4.h[0]
2f019b5f|fmulx v31.4h, v26.4h, v1.h[4]
2f1793bc|fmulx v28.4h, v29.4h, v7.h[1]
2f169870|fmulx v16.4h, v3.4h, v6.h[5]
2f2791df|fmulx v31.4h, v14.4h, v7.h[2]
2f299aac|fmulx v12.4h, v21.4h, v9.h[6]
2f3c903a|fmulx v26.4h, v1.4h, v12.h[3]
2f3198ca|fmulx v10.4h, v6.4h, v1.h[7]
2f08a2be|none
2f0daaec|none
2f16a2af|none
2f17aa8b|none
2f22a087|none
2f2daab9|none
2f31a05b|none
2f3daa6e|none
2f0cb1eb|none
2f0cb9d9|none
2f19b1c6|none
2f14bbf0|none
2f24b34b|none
2f23bacb|none
2f3cb0c5|none
2f39b88c|none
2f0cc2a2|none
2f02c94e|none
2f15c28b|none
2f17cb85|none
2f24c02f|none
2f22ca01|none
2f35c014|none
2f33cb09|none
2f08d2d5|none
2f01db56|none
2f19d249|none
2f12db67|none
2f2bd110|none
2f26d839|none
2f36d349|none
2f3cdb1f|none
2f05e187|none
2f0fea29|none
2f18e29b|none
2f17ea5e|none
2f20e255|none
2f2be843|none
2f36e0d1|none
2f3de929|none
2f01f092|none
2f0af8b5|none
2f1af1ce|none
2f17fa68|none
2f2af099|none
2f26f982|none
2f38f1af|none
2f3ef863|none
2f41029c|mla v28.4h, v20.4h, v1.h[0]
2f40090a|mla v10.4h, v8.4h, v0.h[4]
2f5f0323|mla v3.4h, v25.4h, v15.h[1]
2f500911|mla v17.4h, v8.4h, v0.h[5]
2f6202cb|mla v11.4h, v22.4h, v2.h[2]
2f6f0a71|mla v17.4h, v19.4h, v15.h[6]
2f7d03e6|mla v6.4h, v31.4h, v13.h[3]
2f770bfc|mla v28.4h, v31.4h, v7.h[7]
2f4a110e|none
2f491b3e|none
2f52126e|none
2f591a9d|none
2f6313ce|none
2f631b93|none
2f771088|none
2f711aba|none
2f402183|umlal v3.4s, v12.4h, v0.h[0]
2f4f2967|umlal v7.4s, v11.4h, v15.h[4]
2f5c216b|umlal v11.4s, v11.4h, v12.h[1]
2f5f2aa3|umlal v3.4s, v21.4h, v15.h[5]
2f6421d8|umlal v24.4s, v14.4h, v4.h[2]
2f642a0d|umlal v13.4s, v16.4h, v4.h[6]
2f792010|umlal v16.4s, v0.4h, v9.h[3]
2f7c2a7c|umlal v28.4s, v19.4h, v12.h[7]
2f4d32df|none
2f473bea|none
2f5e30f9|none
2f5c3b0a|none
2f68328e|none
2f6e3a03|none
2f7630e3|none
2f7c3b91|none
2f494199|mls v25.4h, v12.4h, v9.h[0]
2f434ad9|mls v25.4h, v22.4h, v3.h[4]
2f5e42f3|mls v19.4h, v23.4h, v14.h[1]
2f514863|mls v3.4h, v3.4h, v1.h[5]
2f664058|mls v24.4h, v2.4h, v6.h[2]
2f6149e2|mls v2.4h, v15.4h, v1.h[6]
2f7c41e6|mls v6.4h, v15.4h, v12.h[3]
2f744b1f|mls v31.4h, v24.4h, v4.h[7]
2f4652df|none
2f475b52|none
2f5a529f|none
2f5c5945|none
2f6f52d1|none
2f605a75|none
2f7a508f|none
2f74599e|none
2f4263bc|umlsl v28.4s, v29.4h, v2.h[0]
2f4068ad|umlsl v13.4s, v5.4h, v0.h[4]
2f5f62b7|umlsl v23.4s, v21.4h, v15.h[1]
2f57696b|umlsl v11.4s, v11.4h, v7.h[5]
2f6a6112|umlsl v18.4s, v8.4h, v10.h[2]
2f6a683d|umlsl v29.4s, v1.4h, v10.h[6]
2f7c613a|umlsl v26.4s, v9.4h, v12.h[3]
2f7369fc|umlsl v28.4s, v15.4h, v3.h[7]
2f4e73e4|none
2f497a4f|none
2f52736a|none
2f5b7bf6|none
2f6b71aa|none
2f6b7a49|none
2f717267|none
2f7c7b0f|none
2f4983bf|none
2f4b8944|none
2f55803e|none
2f558aa5|none
2f6d8174|none
2f618bd4|none
2f7c805e|none
2f778a7e|none
2f4192df|none
2f469979|none
2f5e9259|none
2f5898f0|none
2f6b90dd|none
2f6e992b|none
2f7a90cb|none
2f7f9ad7|none
2f4ea316|umull v22.4s, v24.4h, v14.h[0]
2f4fabc7|umull v7.4s, v30.4h, v15.h[4]
2f50a3c1|umull v1.4s, v30.4h, v0.h[1]
2f54aa64|umull v4.4s, v19.4h, v4.h[5]
2f61a2e6|umull v6.4s, v23.4h, v1.h[2]
2f64aa58|umull v24.4s, v18.4h, v4.h[6]
2f76a284|umull v4.4s, v20.4h, v6.h[3]
2f74a895|umull v21.4s, v4.4h, v4.h[7]
2f4ab08d|none
2f47ba7d|none
2f54b140|none
2f5eb92f|none
2f6db04a|none
2f6cbaee|none
2f7eb2bd|none
2f72b952|none
2f49c326|none
2f48cb4f|none
2f51c199|none
2f55cbc3|none
2f6ec0bb|none
2f6cca8c|none
2f7cc2dd|none
2f78cae2|none
2f46d34f|sqrdmlah v15.4h, v26.4h, v6.h[0]
2f42d9fd|sqrdmlah v29.4h, v15.4h, v2.h[4]
2f5dd39c|sqrdmlah v28.4h, v28.4h, v13.h[1]
2f56d877|sqrdmlah v23.4h, v3.4h, v6.h[5]
2f64d3b6|sqrdmlah v22.4h, v29.4h, v4.h[2]
2f6bd960|sqrdmlah v0.4h, v11.4h, v11.h[6]
2f78d073|sqrdmlah v19.4h, v3.4h, v8.h[3]
2f7adbe7|sqrdmlah v7.4h, v31.4h, v10.h[7]
2f49e398|none
2f43e88f|none
2f5fe077|none
2f5be803|none
2f60e18f|none
2f6aeaad|none
2f7de11b|none
2f72e820|none
2f47f257|sqrdmlsh v23.4h, v18.4h, v7.h[0]
2f47f805|sqrdmlsh v5.4h, v0.4h, v7.h[4]
2f59f361|sqrdmlsh v1.4h, v27.4h, v9.h[1]
2f50fb44|sqrdmlsh v4.4h, v26.4h, v0.h[5]
2f64f1bd|sqrdmlsh v29.4h, v13.4h, v4.h[2]
2f62fa18|sqrdmlsh v24.4h, v16.4h, v2.h[6]
2f7cf0d8|sqrdmlsh v24.4h, v6.4h, v12.h[3]
2f75fa04|sqrdmlsh v4.4h, v16.4h, v5.h[7]
2f820358|mla v24.2s, v26.2s, v2.s[0]
2f840b7c|mla v28.2s, v27.2s, v4.s[2]
2f960131|mla v17.2s, v9.2s, v22.s[0]
2f9c0997|mla v23.2s, v12.2s, v28.s[2]
2fa40200|mla v0.2s, v16.2s, v4.s[1]
2faf0811|mla v17.2s, v0.2s, v15.s[3]
2fbe0343|mla v3.2s, v26.2s, v30.s[1]
2fb80b42|mla v2.2s, v26.2s, v24.s[3]
2f8710ac|none
2f861bba|none
2f9e1251|none
2f981826|none
2fa013fd|none
2fae19a9|none
2fb91205|none
2fb41bb3|none
2f8b2221|umlal v1.2d, v17.2s, v11.s[0]
2f802834|umlal v20.2d, v1.2s, v0.s[2]
2f92215b|umlal v27.2d, v10.2s, v18.s[0]
2f9a2858|umlal v24.2d, v2.2s, v26.s[2]
2fa32355|umlal v21.2d, v26.2s, v3.s[1]
2fa3295b|umlal v27.2d, v10.2s, v3.s[3]
2fbe21ee|umlal v14.2d, v15.2s, v30.s[1]
2fb12a85|umlal v5.2d, v20.2s, v17.s[3]
2f8d3040|none
2f8a3bd1|none
2f9b32ca|none
2f9e38c4|none
2fa933b4|none
2fab3bc6|none
2fbb320f|none
2fbf38b3|none
2f8143c2|mls v2.2s, v30.2s, v1.s[0]
2f814aec|mls v12.2s, v23.2s, v1.s[2]
2f914367|mls v7.2s, v27.2s, v17.s[0]
2f96491c|mls v28.2s, v8.2s, v22.s[2]
2fa74116|mls v22.2s, v8.2s, v7.s[1]
2fae4b2b|mls v11.2s, v25.2s, v14.s[3]
2fbd4147|mls v7.2s, v10.2s, v29.s[1]
2fb34934|mls v20.2s, v9.2s, v19.s[3]
2f8153a2|none
2f8c5900|none
2f9352e7|none
2f9259a0|none
2fa65279|none
2faa5b07|none
2fb253ca|none
2fba596e|none
2f8060f5|umlsl v21.2d, v7.2s, v0.s[0]
2f8768f9|umlsl v25.2d, v7.2s, v7.s[2]
2f9a618c|umlsl v12.2d, v12.2s, v26.s[0]
2f926842|umlsl v2.2d, v2.2s, v18.s[2]
2fac61aa|umlsl v10.2d, v13.2s, v12.s[1]
2fa8688f|umlsl v15.2d, v4.2s, v8.s[3]
2fba63cd|umlsl v13.2d, v30.2s, v26.s[1]
2fbf6bc8|umlsl v8.2d, v30.2s, v31.s[3]
2f8a71c9|none
2f8f7811|none
2f9673e6|none
2f907af5|none
2faa733f|none
2fa478ed|none
2fb4728a|none
2fb37b11|none
2f8482bd|none
2f85893f|none
2f988068|none
2f9b8841|none
2faf8061|none
2fa68bad|none
2fbe8009|none
2fb989ff|none
2f8992d6|fmulx v22.2s, v22.2s, v9.s[0]
2f8a9a9f|fmulx v31.2s, v20.2s, v10.s[2]
2f9c909e|fmulx v30.2s, v4.2s, v28.s[0]
2f9f9900|fmulx v0.2s, v8.2s, v31.s[2]
2faf9055|fmulx v21.2s, v2.2s, v15.s[1]
2fa39825|fmulx v5.2s, v1.2s, v3.s[3]
2fbe92b5|fmulx v21.2s, v21.2s, v30.s[1]
2fbd99ce|fmulx v14.2s, v14.2s, v29.s[3]
2f8ea088|umull v8.2d, v4.2s, v14.s[0]
2f83ab72|umull v18.2d, v27.2s, v3.s[2]
2f91a3c4|umull v4.2d, v30.2s, v17.s[0]
2f9ba875|umull v21.2d, v3.2s, v27.s[2]
2fa8a0ff|umull v31.2d, v7.2s, v8.s[1]
2fa4a86f|umull v15.2d, v3.2s, v4.s[3]
2fb9a231|umull v17.2d, v17.2s, v25.s[1]
2fb5aa25|umull v5.2d, v17.2s, v21.s[3]
2f82b0a7|none
2f8cb91a|none
2f90b1ee|none
2f9dbaf7|none
2facb13b|none
2fa6ba3e|none
2fbfb1b1|none
2fb0b97d|none
2f81c0d2|none
2f8dca64|none
2f91c21f|none
2f9cc875|none
2fa3c2e3|none
2fa7c9e9|none
2fb1c1e9|none
2fb0cb76|none
2f8cd033|sqrdmlah v19.2s, v1.2s, v12.s[0]
2f8dda77|sqrdmlah v23.2s, v19.2s, v13.s[2]
2f9dd3a6|sqrdmlah v6.2s, v29.2s, v29.s[0]
2f97d9ea|sqrdmlah v10.2s, v15.2s, v23.s[2]
2fa3d363|sqrdmlah v3.2s, v27.2s, v3.s[1]
2facd9b6|sqrdmlah v22.2s, v13.2s, v12.s[3]
2fb2d1f0|sqrdmlah v16.2s, v15.2s, v18.s[1]
2fbfdabd|sqrdmlah v29.2s, v21.2s, v31.s[3]
2f81e2da|udot v26.2s, v22.8b, v1.4b[0]
2f89e807|udot v7.2s, v0.8b, v9.4b[2]
2f9be366|udot v6.2s, v27.8b, v27.4b[0]
2f9fe99a|udot v26.2s, v12.8b, v31.4b[2]
2fa7e152|udot v18.2s, v10.8b, v7.4b[1]
2fa0e8c9|udot v9.2s, v6.8b, v0.4b[3]
2fb7e129|udot v9.2s, v9.8b, v23.4b[1]
2fbdea0d|udot v13.2s, v16.8b, v29.4b[3]
2f84f309|sqrdmlsh v9.2s, v24.2s, v4.s[0]
2f84fa41|sqrdmlsh v1.2s, v18.2s, v4.s[2]
2f96f006|sqrdmlsh v6.2s, v0.2s, v22.s[0]
2f99f817|sqrdmlsh v23.2s, v0.2s, v25.s[2]
2fa3f210|sqrdmlsh v16.2s, v16.2s, v3.s[1]
2fa6fb8b|sqrdmlsh v11.2s, v28.2s, v6.s[3]
2fb7f289|sqrdmlsh v9.2s, v20.2s, v23.s[1]
2fbff91d|sqrdmlsh v29.2s, v8.2s, v31.s[3]
2fc2004d|none
2fc10997|none
2fd8004c|none
2fd30be7|none
2fe7036c|none
2feb0a3f|none
2ff00306|none
2ff20b65|none
2fcd1389|none
2fcf1b78|none
2fdf12bc|none
2fd019df|none
2fe8119d|none
2fe51a22|none
2ffe111f|none
2ff71b80|none
2fcc20b1|none
2fcc2af2|none
2fd42183|none
2fdd2a17|none
2fe2236b|none
2fef2ae9|none
2ff12129|none
2ff228b0|none
2fc231cc|none
2fc73b42|none
2fdb3261|none
2fdc39ea|none
2fec324f|none
2fe13988|none
2ff13027|none
2ff83a80|none
2fc741a4|none
2fcd4bcd|none
2fda437c|none
2fdb4a62|none
2fe7434d|none
2fed498c|none
2ff143b2|none
2ffa4b99|none
2fc85034|none
2fc559f8|none
2fdd51a9|none
2fd95821|none
2fe0515b|none
2fef594b|none
2ffd50fa|none
2ffa5ab5|none
2fce625b|none
2fcb6ada|none
2fd662c1|none
2fdd6975|none
2fea6067|none
2fe86b44|none
2ff46057|none
2ff16a59|none
2fc772e8|none
2fc37915|none
2fd970ec|none
2fd47a2d|none
2fec71e9|none
2fea7afc|none
2ffe7054|none
2ff77b25|none
2fca8233|none
2fc989a1|none
2fd0826a|none
2fdc8a1a|none
2fe48175|none
2fe28807|none
2fff8274|none
2ff88800|none
2fc19016|none
2fc99a41|none
2fdf9375|none
2fd69ad5|none
2fe2913a|none
2fec9ac1|none
2ff99114|none
2ff39b4c|none
2fc5a39c|none
2fcaaa98|none
2fdda10f|none
2fdaaba9|none
2feea08c|none
2febaace|none
2ffca10c|none
2ff0a89f|none
2fcbb2c7|none
2fc1bb35|none
2fd9b046|none
2fd2ba54|none
2fefb28e|none
2fe7b9f0|none
2fffb111|none
2fffba0f|none
2fc8c1f3|none
2fc2c998|none
2fd9c278|none
2fd9c8c8|none
2fe5c26e|none
2fecc9bd|none
2ff2c372|none
2fffc8bf|none
2fc1d202|none
2fc5d85b|none
2fd3d296|none
2fddda94|none
2fe4d00e|none
2fe6da36|none
2ffbd2a3|none
2fffd811|none
2fcde3d9|none
2fc3ea9a|none
2fd2e3ea|none
2fdeebbe|none
2fe0e067|none
2fe1e8df|none
2fffe2ab|none
2ff8e908|none
2fcaf1d4|none
2fc9fa8f|none
2fdbf37d|none
2fd9f841|none
2fe6f147|none
2fe7fa81|none
2ff7f186|none
2ff6f954|none
4f0202ea|none
4f010ba9|none
4f1d01e4|none
4f1a0803|none
4f270328|none
4f21085b|none
4f3a001d|none
4f370a08|none
4f011106|fmla v6.8h, v8.8h, v1.h[0]
4f0419c8|fmla v8.8h, v14.8h, v4.h[4]
4f1d13c3|fmla v3.8h, v30.8h, v13.h[1]
4f1418ec|fmla v12.8h, v7.8h, v4.h[5]
4f2c10a7|fmla v7.8h, v5.8h, v12.h[2]
4f2b1ac3|fmla v3.8h, v22.8h, v11.h[6]
4f3c10a9|fmla v9.8h, v5.8h, v12.h[3]
4f36198d|fmla v13.8h, v12.8h, v6.h[7]
4f0b2312|none
4f0729db|none
4f1a237c|none
4f16297d|none
4f2a200e|none
4f2d2ad1|none
4f30204e|none
4f3f295e|none
4f053067|none
4f0d38bd|none
4f1132b2|none
4f1f394e|none
4f2a336a|none
4f22395a|none
4f3033ef|none
4f363a9a|none
4f0e43f3|none
4f064a1c|none
4f12437f|none
4f104be8|none
4f2e4311|none
4f2f4960|none
4f3943a2|none
4f3d492b|none
4f0e517f|fmls v31.8h, v11.8h, v14.h[0]
4f0c5974|fmls v20.8h, v11.8h, v12.h[4]
4f1e5319|fmls v25.8h, v24.8h, v14.h[1]
4f1759fa|fmls v26.8h, v15.8h, v7.h[5]
4f2d51df|fmls v31.8h, v14.8h, v13.h[2]
4f2c59a6|fmls v6.8h, v13.8h, v12.h[6]
4f3252af|fmls v15.8h, v21.8h, v2.h[3]
4f365a7b|fmls v27.8h, v19.8h, v6.h[7]
4f0e6107|none
4f036b8e|none
4f1660ec|none
4f116996|none
4f2a60a1|none
4f2d68ed|none
4f37639a|none
4f326a1f|none
4f0771c9|none
4f017af2|none
4f19716e|none
4f1d795d|none
4f297030|none
4f2e7b78|none
4f337262|none
4f3a7a9b|none
4f0b826a|none
4f0b8bd3|none
4f198368|none
4f17894d|none
4f2d8068|none
4f2e8a32|none
4f3982ab|none
4f3889b0|none
4f0f9394|fmul v20.8h, v28.8h, v15.h[0]
4f079beb|fmul v11.8h, v31.8h, v7.h[4]
4f159085|fmul v5.8h, v4.8h, v5.h[1]
4f1a99db|fmul v27.8h, v14.8h, v10.h[5]
4f21924d|fmul v13.8h, v18.8h, v1.h[2]
4f299adb|fmul v27.8h, v22.8h, v9.h[6]
4f32926c|fmul v12.8h, v19.8h, v2.h[3]
4f35994d|fmul v13.8h, v10.8h, v5.h[7]
4f01a3f1|none
4f07aa2b|none
4f1ea0c2|none
4f18a9e1|none
4f2ea336|none
4f23aa28|none
4f3ca0d8|none
4f36ab2f|none
4f0fb3d6|none
4f0cbbf9|none
4f1bb3e7|none
4f1dba6b|none
4f29b293|none
4f27baf6|none
4f3fb24b|none
4f3aba8f|none
4f0dc16c|none
4f06cba3|none
4f1bc0be|none
4f1ccaca|none
4f24c2c9|none
4f28caf9|none
4f31c135|none
4f35cac2|none
4f0fd36a|none
4f04db57|none
4f1ad217|none
4f13dbcb|none
4f21d0d1|none
4f2bda3a|none
4f3ed191|none
4f31d929|none
4f00e103|none
4f03eaa5|none
4f1ee39b|none
4f11e836|none
4f22e167|none
4f24e8e8|none
4f3be1fe|none
4f36eb11|none
4f0bf3da|none
4f0cfa3a|none
4f1af295|none
4f10fbd0|none
4f2af3da|none
4f27f89f|none
4f30f140|none
4f3af88c|none
4f450124|none
4f49095a|none
4f51009a|none
4f5809cd|none
4f6d03e9|none
4f680a76|none
4f7800d8|none
4f7a0b78|none
4f4911fc|none
4f431979|none
4f5c1355|none
4f5a1b93|none
4f6e1386|none
4f6b1956|none
4f7b129b|none
4f711808|none
4f4423d3|smlal2 v19.4s, v30.8h, v4.h[0]
4f492aed|smlal2 v13.4s, v23.8h, v9.h[4]
4f572214|smlal2 v20.4s, v16.8h, v7.h[1]
4f5228aa|smlal2 v10.4s, v5.8h, v2.h[5]
4f632266|smlal2 v6.4s, v19.8h, v3.h[2]
4f622953|smlal2 v19.4s, v10.8h, v2.h[6]
4f78238f|smlal2 v15.4s, v28.8h, v8.h[3]
4f7e28f7|smlal2 v23.4s, v7.8h, v14.h[7]
4f4130ff|sqdmlal2 v31.4s, v7.8h, v1.h[0]
4f433bda|sqdmlal2 v26.4s, v30.8h, v3.h[4]
4f57338a|sqdmlal2 v10.4s, v28.8h, v7.h[1]
4f5c38f2|sqdmlal2 v18.4s, v7.8h, v12.h[5]
4f6c3342|sqdmlal2 v2.4s, v26.8h, v12.h[2]
4f6d399a|sqdmlal2 v26.4s, v12.8h, v13.h[6]
4f7f3354|sqdmlal2 v20.4s, v26.8h, v15.h[3]
4f7b3acc|sqdmlal2 v12.4s, v22.8h, v11.h[7]
4f4a40f0|none
4f48484c|none
4f5540c1|none
4f5a4a6d|none
4f644103|none
4f654a8d|none
4f7e437a|none
4f774833|none
4f4c529a|none
4f4258c9|none
4f5d5128|none
4f525a9a|none
4f625253|none
4f615a03|none
4f71536d|none
4f765b92|none
4f4b60ef|smlsl2 v15.4s, v7.8h, v11.h[0]
4f4f6bb3|smlsl2 v19.4s, v29.8h, v15.h[4]
4f5c6353|smlsl2 v19.4s, v26.8h, v12.h[1]
4f5b6b35|smlsl2 v21.4s, v25.8h, v11.h[5]
4f6462db|smlsl2 v27.4s, v22.8h, v4.h[2]
4f696b33|smlsl2 v19.4s, v25.8h, v9.h[6]
4f7763d9|smlsl2 v25.4s, v30.8h, v7.h[3]
4f716aa0|smlsl2 v0.4s, v21.8h, v1.h[7]
4f457223|sqdmlsl2 v3.4s, v17.8h, v5.h[0]
4f45785d|sqdmlsl2 v29.4s, v2.8h, v5.h[4]
4f5571c5|sqdmlsl2 v5.4s, v14.8h, v5.h[1]
4f51787f|sqdmlsl2 v31.4s, v3.8h, v1.h[5]
4f6d70d3|sqdmlsl2 v19.4s, v6.8h, v13.h[2]
4f6e7988|sqdmlsl2 v8.4s, v12.8h, v14.h[6]
4f727152|sqdmlsl2 v18.4s, v10.8h, v2.h[3]
4f717bf6|sqdmlsl2 v22.4s, v31.8h, v1.h[7]
4f4881a2|mul v2.8h, v13.8h, v8.h[0]
4f4d8a17|mul v23.8h, v16.8h, v13.h[4]
4f5a8164|mul v4.8h, v11.8h, v10.h[1]
4f5488c7|mul v7.8h, v6.8h, v4.h[5]
4f6880d1|mul v17.8h, v6.8h, v8.h[2]
4f6a8839|mul v25.8h, v1.8h, v10.h[6]
4f7e8211|mul v17.8h, v16.8h, v14.h[3]
4f7f88d9|mul v25.8h, v6.8h, v15.h[7]
4f4e9021|none
4f409a0e|none
4f5892d8|none
4f559992|none
4f6a9235|none
4f6a986e|none
4f7792f4|none
4f7398fd|none
4f44a3ba|smull2 v26.4s, v29.8h, v4.h[0]
4f49ab8d|smull2 v13.4s, v28.8h, v9.h[4]
4f5fa21a|smull2 v26.4s, v16.8h, v15.h[1]
4f5daabe|smull2 v30.4s, v21.8h, v13.h[5]
4f63a2e2|smull2 v2.4s, v23.8h, v3.h[2]
4f65aa3f|smull2 v31.4s, v17.8h, v5.h[6]
4f76a38e|smull2 v14.4s, v28.8h, v6.h[3]
4f75ab09|smull2 v9.4s, v24.8h, v5.h[7]
4f44b0db|sqdmull2 v27.4s, v6.8h, v4.h[0]
4f49bbb4|sqdmull2 v20.4s, v29.8h, v9.h[4]
4f5fb279|sqdmull2 v25.4s, v19.8h, v15.h[1]
4f5fba43|sqdmull2 v3.4s, v18.8h, v15.h[5]
4f64b130|sqdmull2 v16.4s, v9.8h, v4.h[2]
4f68b811|sqdmull2 v17.4s, v0.8h, v8.h[6]
4f74b32c|sqdmull2 v12.4s, v25.8h, v4.h[3]
4f7bb936|sqdmull2 v22.4s, v9.8h, v11.h[7]
4f47c3b4|sqdmulh v20.8h, v29.8h, v7.h[0]
4f4fca8e|sqdmulh v14.8h, v20.8h, v15.h[4]
4f53c348|sqdmulh v8.8h, v26.8h, v3.h[1]
4f5cc8a6|sqdmulh v6.8h, v5.8h, v12.h[5]
4f61c061|sqdmulh v1.8h, v3.8h, v1.h[2]
4f64cbeb|sqdmulh v11.8h, v31.8h, v4.h[6]
4f7cc185|sqdmulh v5.8h, v12.8h, v12.h[3]
4f72cab5|sqdmulh v21.8h, v21.8h, v2.h[7]
4f44d31f|sqrdmulh v31.8h, v24.8h, v4.h[0]
4f4ddb48|sqrdmulh v8.8h, v26.8h, v13.h[4]
4f55d3f6|sqrdmulh v22.8h, v31.8h, v5.h[1]
4f55da0c|sqrdmulh v12.8h, v16.8h, v5.h[5]
4f6cd165|sqrdmulh v5.8h, v11.8h, v12.h[2]
4f67da61|sqrdmulh v1.8h, v19.8h, v7.h[6]
4f7ad3f4|sqrdmulh v20.8h, v31.8h, v10.h[3]
4f78db53|sqrdmulh v19.8h, v26.8h, v8.h[7]
4f43e15e|none
4f4ee973|none
4f5fe2c5|none
4f5aeac6|none
4f6fe02e|none
4f60eac8|none
4f7be082|none
4f7ceb2f|none
4f4cf198|none
4f45f970|none
4f5af298|none
4f5bf890|none
4f60f152|none
4f60fa73|none
4f79f218|none
4f73f857|none
4f8001e7|none
4f8b0972|none
4f9c0076|none
4f920bc6|none
4fa5031e|none
4fa40b3b|none
4fb8006a|none
4fb70add|none
4f841365|fmla v5.4s, v27.4s, v4.s[0]
4f8f1a69|fmla v9.4s, v19.4s, v15.s[2]
4f971085|fmla v5.4s, v4.4s, v23.s[0]
4f981bf3|fmla v19.4s, v31.4s, v24.s[2]
4fa311e8|fmla v8.4s, v15.4s, v3.s[1]
4fab197a|fmla v26.4s, v11.4s, v11.s[3]
4fb7115f|fmla v31.4s, v10.4s, v23.s[1]
4fbd1a79|fmla v25.4s, v19.4s, v29.s[3]
4f802333|smlal2 v19.2d, v25.4s, v0.s[0]
4f8e2842|smlal2 v2.2d, v2.4s, v14.s[2]
4f982138|smlal2 v24.2d, v9.4s, v24.s[0]
4f9f2800|smlal2 v0.2d, v0.4s, v31.s[2]
4fa4238d|smlal2 v13.2d, v28.4s, v4.s[1]
4fa02897|smlal2 v23.2d, v4.4s, v0.s[3]
4fb220c4|smlal2 v4.2d, v6.4s, v18.s[1]
4fb72bb3|smlal2 v19.2d, v29.4s, v23.s[3]
4f8731a2|sqdmlal2 v2.2d, v13.4s, v7.s[0]
4f8a3ac5|sqdmlal2 v5.2d, v22.4s, v10.s[2]
4f943073|sqdmlal2 v19.2d, v3.4s, v20.s[0]
4f913a4f|sqdmlal2 v15.2d, v18.4s, v17.s[2]
4fa53061|sqdmlal2 v1.2d, v3.4s, v5.s[1]
4fa13888|sqdmlal2 v8.2d, v4.4s, v1.s[3]
4fb3336a|sqdmlal2 v10.2d, v27.4s, v19.s[1]
4fb3388f|sqdmlal2 v15.2d, v4.4s, v19.s[3]
4f8041fd|none
4f884ab9|none
4f9d4076|none
4f954875|none
4fa2439f|none
4fac485a|none
4fb742fe|none
4fb8482b|none
4f8b51fb|fmls v27.4s, v15.4s, v11.s[0]
4f8b59dc|fmls v28.4s, v14.4s, v11.s[2]
4f9952b1|fmls v17.4s, v21.4s, v25.s[0]
4f915bc7|fmls v7.4s, v30.4s, v17.s[2]
4fab5089|fmls v9.4s, v4.4s, v11.s[1]
4fa659c5|fmls v5.4s, v14.4s, v6.s[3]
4fb35048|fmls v8.4s, v2.4s, v19.s[1]
4fbe59e0|fmls v0.4s, v15.4s, v30.s[3]
4f8b6117|smlsl2 v23.2d, v8.4s, v11.s[0]
4f8d6bc6|smlsl2 v6.2d, v30.4s, v13.s[2]
4f98626a|smlsl2 v10.2d, v19.4s, v24.s[0]
4f9769bb|smlsl2 v27.2d, v13.4s, v23.s[2]
4fa16235|smlsl2 v21.2d, v17.4s, v1.s[1]
4fac6986|smlsl2 v6.2d, v12.4s, v12.s[3]
4fb16382|smlsl2 v2.2d, v28.4s, v17.s[1]
4fb96866|smlsl2 v6.2d, v3.4s, v25.s[3]
4f89702d|sqdmlsl2 v13.2d, v1.4s, v9.s[0]
4f8b781e|sqdmlsl2 v30.2d, v0.4s, v11.s[2]
4f9d7254|sqdmlsl2 v20.2d, v18.4s, v29.s[0]
4f937af5|sqdmlsl2 v21.2d, v23.4s, v19.s[2]
4fae71d2|sqdmlsl2 v18.2d, v14.4s, v14.s[1]
4fa67aeb|sqdmlsl2 v11.2d, v23.4s, v6.s[3]
4fb073b5|sqdmlsl2 v21.2d, v29.4s, v16.s[1]
4fb679d5|sqdmlsl2 v21.2d, v14.4s, v22.s[3]
4f878251|mul v17.4s, v18.4s, v7.s[0]
4f878a1f|mul v31.4s, v16.4s, v7.s[2]
4f968224|mul v4.4s, v17.4s, v22.s[0]
4f9d882b|mul v11.4s, v1.4s, v29.s[2]
4fa981b3|mul v19.4s, v13.4s, v9.s[1]
4fa788fb|mul v27.4s, v7.4s, v7.s[3]
4fbc8320|mul v0.4s, v25.4s, v28.s[1]
4fb08b76|mul v22.4s, v27.4s, v16.s[3]
4f819351|fmul v17.4s, v26.4s, v1.s[0]
4f8d98ee|fmul v14.4s, v7.4s, v13.s[2]
4f9092e4|fmul v4.4s, v23.4s, v16.s[0]
4f979979|fmul v25.4s, v11.4s, v23.s[2]
4fad90f5|fmul v21.4s, v7.4s, v13.s[1]
4fa99aa2|fmul v2.4s, v21.4s, v9.s[3]
4fbc9054|fmul v20.4s, v2.4s, v28.s[1]
4fbf9b9b|fmul v27.4s, v28.4s, v31.s[3]
4f88a3ea|smull2 v10.2d, v31.4s, v8.s[0]
4f88aa46|smull2 v6.2d, v18.4s, v8.s[2]
4f98a2f8|smull2 v24.2d, v23.4s, v24.s[0]
4f93a834|smull2 v20.2d, v1.4s, v19.s[2]
4faca2e3|smull2 v3.2d, v23.4s, v12.s[1]
4fa8a849|smull2 v9.2d, v2.4s, v8.s[3]
4fb5a003|smull2 v3.2d, v0.4s, v21.s[1]
4fb5a9a6|smull2 v6.2d, v13.4s, v21.s[3]
4f80b3fb|sqdmull2 v27.2d, v31.4s, v0.s[0]
4f83b89a|sqdmull2 v26.2d, v4.4s, v3.s[2]
4f95b243|sqdmull2 v3.2d, v18.4s, v21.s[0]
4f90bb39|sqdmull2 v25.2d, v25.4s, v16.s[2]
4faeb050|sqdmull2 v16.2d, v2.4s, v14.s[1]
4facb874|sqdmull2 v20.2d, v3.4s, v12.s[3]
4fb3b383|sqdmull2 v3.2d, v28.4s, v19.s[1]
4fbfbb35|sqdmull2 v21.2d, v25.4s, v31.s[3]
4f88c3dd|sqdmulh v29.4s, v30.4s, v8.s[0]
4f88cb7e|sqdmulh v30.4s, v27.4s, v8.s[2]
4f98c225|sqdmulh v5.4s, v17.4s, v24.s[0]
4f99cad4|sqdmulh v20.4s, v22.4s, v25.s[2]
4fa6c14f|sqdmulh v15.4s, v10.4s, v6.s[1]
4fadc801|sqdmulh v1.4s, v0.4s, v13.s[3]
4fbdc08b|sqdmulh v11.4s, v4.4s, v29.s[1]
4fb4c978|sqdmulh v24.4s, v11.4s, v20.s[3]
4f86d01e|sqrdmulh v30.4s, v0.4s, v6.s[0]
4f88db0e|sqrdmulh v14.4s, v24.4s, v8.s[2]
4f92d3aa|sqrdmulh v10.4s, v29.4s, v18.s[0]
4f91d887|sqrdmulh v7.4s, v4.4s, v17.s[2]
4faed1f8|sqrdmulh v24.4s, v15.4s, v14.s[1]
4faddb87|sqrdmulh v7.4s, v28.4s, v13.s[3]
4fb1d2e8|sqrdmulh v8.4s, v23.4s, v17.s[1]
4fb6d8d9|sqrdmulh v25.4s, v6.4s, v22.s[3]
4f85e358|sdot v24.4s, v26.16b, v5.4b[0]
4f86e8e5|sdot v5.4s, v7.16b, v6.4b[2]
4f98e09b|sdot v27.4s, v4.16b, v24.4b[0]
4f94e9c1|sdot v1.4s, v14.16b, v20.4b[2]
4fa9e291|sdot v17.4s, v20.16b, v9.4b[1]
4fa1e9b7|sdot v23.4s, v13.16b, v1.4b[3]
4fbee103|sdot v3.4s, v8.16b, v30.4b[1]
4fbfe8ec|sdot v12.4s, v7.16b, v31.4b[3]
4f8ff10c|none
4f8dfadb|none
4f9af261|none
4f90f813|none
4fa2f2c9|none
4fa4fba9|none
4fbdf1cc|none
4fbef8b0|none
4fca0228|none
4fc30b2c|none
4fd400b4|none
4fdb0afc|none
4fe30353|none
4fe70b31|none
4ff30036|none
4ff70b3b|none
4fc411f5|fmla v21.2d, v15.2d, v4.d[0]
4fc41a37|fmla v23.2d, v17.2d, v4.d[1]
4fdd1153|fmla v19.2d, v10.2d, v29.d[0]
4fd11902|fmla v2.2d, v8.2d, v17.d[1]
4fe7102d|none
4fee183b|none
4ff81377|none
4ff41926|none
4fce233d|none
4fce2bcd|none
4fdb23bb|none
4fdc298d|none
4fe421b5|none
4fed2be9|none
4ff9211f|none
4ff32b54|none
4fcc324c|none
4fca3962|none
4fd63288|none
4fde393f|none
4fe63302|none
4fe43824|none
4ffe3395|none
4ff63bec|none
4fca421d|none
4fc44bfe|none
4fd1420e|none
4fd048b0|none
4fe0431d|none
4feb486b|none
4ff9426e|none
4ffc4b5a|none
4fc15118|fmls v24.2d, v8.2d, v1.d[0]
4fca5a53|fmls v19.2d, v18.2d, v10.d[1]
4fd951d9|fmls v25.2d, v14.2d, v25.d[0]
4fd759b1|fmls v17.2d, v13.2d, v23.d[1]
4fee53d9|none
4fe45b83|none
4ff15241|none
4ff05bf5|none
4fca6163|none
4fc16987|none
4fd060ec|none
4fde6a6f|none
4fe5618f|none
4fe569f0|none
4ff7605a|none
4ff96be1|none
4fc2709b|none
4fc77a1c|none
4fd870d7|none
4fda7a02|none
4fe37353|none
4fe07b29|none
4ffd726c|none
4fff7b07|none
4fcb8085|none
4fc78ab0|none
4fd0820a|none
4fd08835|none
4fe68290|none
4fe389e3|none
4ffd8395|none
4ff28809|none
4fcb9212|fmul v18.2d, v16.2d, v11.d[0]
4fc39bcf|fmul v15.2d, v30.2d, v3.d[1]
4fd793b0|fmul v16.2d, v29.2d, v23.d[0]
4fdb98e8|fmul v8.2d, v7.2d, v27.d[1]
4fe693d6|none
4fef9848|none
4fff910e|none
4ff998b4|none
4fcda19e|none
4fc8ab42|none
4fdca219|none
4fdaaae8|none
4fe7a29b|none
4fe1a8e4|none
4ffca0c5|none
4ffeaa7d|none
4fc8b067|none
4fcdb8b1|none
4fd7b2ba|none
4fd9bbec|none
4fe4b368|none
4feab84d|none
4ff7b16e|none
4ffdba56|none
4fc7c0f2|none
4fc3c9bd|none
4fd9c2d4|none
4fdfca17|none
4fedc245|none
4fecc9da|none
4ff5c0c4|none
4ffcca7d|none
4fcbd318|none
4fccdac0|none
4fd4d0b4|none
4fddda51|none
4fe1d1a8|none
4fe6da4e|none
4fffd02d|none
4fffd971|none
4fc2e067|none
4fc2eae5|none
4fd3e20c|none
4fdeea13|none
4fe4e2b6|none
4fefeb9e|none
4ffde2da|none
4ff6ea16|none
4fcff3bb|none
4fc0f9ff|none
4fd7f197|none
4fd8f86b|none
4fe1f18a|none
4fe0fbac|none
4ff5f11d|none
4ff7f8f4|none
6f090298|none
6f0008ba|none
6f140039|none
6f180852|none
6f2101dd|none
6f2d0872|none
6f3101d1|none
6f350a3a|none
6f0e13a7|none
6f061837|none
6f1a1295|none
6f1819a4|none
6f2c1210|none
6f27183d|none
6f3d1052|none
6f3e1add|none
6f0b2151|none
6f032955|none
6f16236d|none
6f12290e|none
6f232366|none
6f2d2bbc|none
6f35221c|none
6f392b98|none
6f04304c|none
6f033924|none
6f1230a2|none
6f1f39a5|none
6f2e31c9|none
6f273884|none
6f3a32ab|none
6f3b3aeb|none
6f0843db|none
6f054ada|none
6f1a43ef|none
6f1e4932|none
6f214279|none
6f274bef|none
6f3640e2|none
6f374ac1|none
6f0a537e|none
6f0c5b46|none
6f125320|none
6f1058d8|none
6f205093|none
6f205a95|none
6f3751dc|none
6f3b5a2d|none
6f0861ca|none
6f0e6951|none
6f116307|none
6f16698b|none
6f2260b3|none
6f286b19|none
6f3361e9|none
6f336b00|none
6f0a708e|none
6f027b94|none
6f1770ab|none
6f1a78c3|none
6f2970cf|none
6f2b7819|none
6f3872fa|none
6f3b7a78|none
6f0182a6|none
6f068a43|none
6f108350|none
6f19894c|none
6f2182eb|none
6f208a11|none
6f3a818c|none
6f3688d5|none
6f039049|fmulx v9.8h, v2.8h, v3.h[0]
6f0a9a2a|fmulx v10.8h, v17.8h, v10.h[4]
6f129270|fmulx v16.8h, v19.8h, v2.h[1]
6f17998b|fmulx v11.8h, v12.8h, v7.h[5]
6f2892a1|fmulx v1.8h, v21.8h, v8.h[2]
6f209b0d|fmulx v13.8h, v24.8h, v0.h[6]
6f3e918d|fmulx v13.8h, v12.8h, v14.h[3]
6f309bfd|fmulx v29.8h, v31.8h, v0.h[7]
6f02a391|none
6f0ea804|none
6f19a22f|none
6f1ea98d|none
6f2aa0a2|none
6f2ea845|none
6f3ba3f8|none
6f31aadc|none
6f0fb2d6|none
6f00b889|none
6f19b39f|none
6f11ba0b|none
6f2cb123|none
6f2db94a|none
6f38b30b|none
6f39ba36|none
6f04c0ac|none
6f0eca30|none
6f1cc3db|none
6f11c94d|none
6f23c002|none
6f25cb6f|none
6f37c36b|none
6f39cb85|none
6f04d11b|none
6f04d8e5|none
6f1ed1f4|none
6f17d98e|none
6f28d391|none
6f2ddb52|none
6f3dd370|none
6f3bd8a5|none
6f07e159|none
6f01e8d0|none
6f1de307|none
6f1eeab9|none
6f2ae3c5|none
6f26e90c|none
6f35e38d|none
6f32e872|none
6f0ef01a|none
6f09f9a2|none
6f1df026|none
6f18f829|none
6f28f000|none
6f2df91c|none
6f3df150|none
6f3cf852|none
6f4f0028|mla v8.8h, v1.8h, v15.h[0]
6f4d0893|mla v19.8h, v4.8h, v13.h[4]
6f5e031c|mla v28.8h, v24.8h, v14.h[1]
6f50083b|mla v27.8h, v1.8h, v0.h[5]
6f650034|mla v20.8h, v1.8h, v5.h[2]
6f630a12|mla v18.8h, v16.8h, v3.h[6]
6f780274|mla v20.8h, v19.8h, v8.h[3]
6f73094b|mla v11.8h, v10.8h, v3.h[7]
6f481323|none
6f4319b7|none
6f5a1326|none
6f5c1899|none
6f6d1083|none
6f631811|none
6f7b1293|none
6f701932|none
6f4d23bd|umlal2 v29.4s, v29.8h, v13.h[0]
6f4d29d8|umlal2 v24.4s, v14.8h, v13.h[4]
6f5521b3|umlal2 v19.4s, v13.8h, v5.h[1]
6f592a4a|umlal2 v10.4s, v18.8h, v9.h[5]
6f65224f|umlal2 v15.4s, v18.8h, v5.h[2]
6f6228bf|umlal2 v31.4s, v5.8h, v2.h[6]
6f76234b|umlal2 v11.4s, v26.8h, v6.h[3]
6f732871|umlal2 v17.4s, v3.8h, v3.h[7]
6f453281|none
6f453aaa|none
6f5931be|none
6f553907|none
6f66332e|none
6f663aff|none
6f7130cb|none
6f7b38fd|none
6f434225|mls v5.8h, v17.8h, v3.h[0]
6f4b4983|mls v3.8h, v12.8h, v11.h[4]
6f5842c7|mls v7.8h, v22.8h, v8.h[1]
6f564853|mls v19.8h, v2.8h, v6.h[5]
6f624314|mls v20.8h, v24.8h, v2.h[2]
6f6c48e9|mls v9.8h, v7.8h, v12.h[6]
6f744207|mls v7.8h, v16.8h, v4.h[3]
6f7b4b2e|mls v14.8h, v25.8h, v11.h[7]
6f4a5134|none
6f485a62|none
6f5e53ac|none
6f595aae|none
6f6e524a|none
6f605b54|none
6f7452eb|none
6f735931|none
6f44605d|umlsl2 v29.4s, v2.8h, v4.h[0]
6f486b37|umlsl2 v23.4s, v25.8h, v8.h[4]
6f5a6387|umlsl2 v7.4s, v28.8h, v10.h[1]
6f5668ad|umlsl2 v13.4s, v5.8h, v6.h[5]
6f696211|umlsl2 v17.4s, v16.8h, v9.h[2]
6f686b24|umlsl2 v4.4s, v25.8h, v8.h[6]
6f7b61df|umlsl2 v31.4s, v14.8h, v11.h[3]
6f7768b4|umlsl2 v20.4s, v5.8h, v7.h[7]
6f4173a3|none
6f4978e9|none
6f5770e8|none
6f58780b|none
6f677224|none
6f647bec|none
6f79724c|none
6f767ab6|none
6f498264|none
6f488bf3|none
6f5a8092|none
6f5c88ab|none
6f6b83d9|none
6f6f895f|none
6f7b8097|none
6f728b1c|none
6f4d92b2|none
6f4b9b58|none
6f569286|none
6f599acc|none
6f6290de|none
6f6399c5|none
6f7d9216|none
6f7898a0|none
6f43a22e|umull2 v14.4s, v17.8h, v3.h[0]
6f43ab61|umull2 v1.4s, v27.8h, v3.h[4]
6f52a1fb|umull2 v27.4s, v15.8h, v2.h[1]
6f58aafd|umull2 v29.4s, v23.8h, v8.h[5]
6f63a1b9|umull2 v25.4s, v13.8h, v3.h[2]
6f64ab09|umull2 v9.4s, v24.8h, v4.h[6]
6f7aa211|umull2 v17.4s, v16.8h, v10.h[3]
6f71aa4a|umull2 v10.4s, v18.8h, v1.h[7]
6f46b083|none
6f46b90d|none
6f5ab17d|none
6f59bbaa|none
6f6ab171|none
6f65ba91|none
6f73b020|none
6f7ebb5c|none
6f49c201|none
6f46c8f0|none
6f5fc28d|none
6f52cbe2|none
6f62c1a6|none
6f6ac8cf|none
6f7cc382|none
6f7ac9b5|none
6f45d279|sqrdmlah v25.8h, v19.8h, v5.h[0]
6f42dbaf|sqrdmlah v15.8h, v29.8h, v2.h[4]
6f57d0e4|sqrdmlah v4.8h, v7.8h, v7.h[1]
6f5edab9|sqrdmlah v25.8h, v21.8h, v14.h[5]
6f60d02d|sqrdmlah v13.8h, v1.8h, v0.h[2]
6f6cd8ed|sqrdmlah v13.8h, v7.8h, v12.h[6]
6f71d3b6|sqrdmlah v22.8h, v29.8h, v1.h[3]
6f7ad9dc|sqrdmlah v28.8h, v14.8h, v10.h[7]
6f4de3e5|none
6f46e87e|none
6f5ee35c|none
6f51e840|none
6f6ce275|none
6f67eb73|none
6f7ce260|none
6f73eaf6|none
6f40f00c|sqrdmlsh v12.8h, v0.8h, v0.h[0]
6f44f8bf|sqrdmlsh v31.8h, v5.8h, v4.h[4]
6f59f0c3|sqrdmlsh v3.8h, v6.8h, v9.h[1]
6f5dfad7|sqrdmlsh v23.8h, v22.8h, v13.h[5]
6f60f331|sqrdmlsh v17.8h, v25.8h, v0.h[2]
6f6cfbf2|sqrdmlsh v18.8h, v31.8h, v12.h[6]
6f7af382|sqrdmlsh v2.8h, v28.8h, v10.h[3]
6f71fa5f|sqrdmlsh v31.8h, v18.8h, v1.h[7]
6f82036d|mla v13.4s, v27.4s, v2.s[0]
6f820bde|mla v30.4s, v30.4s, v2.s[2]
6f9a014f|mla v15.4s, v10.4s, v26.s[0]
6f9a0a7c|mla v28.4s, v19.4s, v26.s[2]
6fa500b3|mla v19.4s, v5.4s, v5.s[1]
6faf0919|mla v25.4s, v8.4s, v15.s[3]
6fbc00b3|mla v19.4s, v5.4s, v28.s[1]
6fbc0bc8|mla v8.4s, v30.4s, v28.s[3]
6f8611bd|none
6f8f19e8|none
6f9d124f|none
6f9d1ace|none
6fa7111d|none
6fa0191b|none
6fbb111f|none
6fb31bf9|none
6f8420f6|umlal2 v22.2d, v7.4s, v4.s[0]
6f872a6a|umlal2 v10.2d, v19.4s, v7.s[2]
6f972078|umlal2 v24.2d, v3.4s, v23.s[0]
6f9b2bcd|umlal2 v13.2d, v30.4s, v27.s[2]
6fac21f3|umlal2 v19.2d, v15.4s, v12.s[1]
6fa72bc3|umlal2 v3.2d, v30.4s, v7.s[3]
6fb02105|umlal2 v5.2d, v8.4s, v16.s[1]
6fbe2971|umlal2 v17.2d, v11.4s, v30.s[3]
6f8e33b1|none
6f883aa0|none
6f963375|none
6f9b3a56|none
6fa63068|none
6fa03a37|none
6fb93027|none
6fb338f2|none
6f8741c3|mls v3.4s, v14.4s, v7.s[0]
6f8a4ac4|mls v4.4s, v22.4s, v10.s[2]
6f9b4263|mls v3.4s, v19.4s, v27.s[0]
6f9e4bed|mls v13.4s, v31.4s, v30.s[2]
6fa14189|mls v9.4s, v12.4s, v1.s[1]
6faa4902|mls v2.4s, v8.4s, v10.s[3]
6fb642c3|mls v3.4s, v22.4s, v22.s[1]
6fb549ab|mls v11.4s, v13.4s, v21.s[3]
6f8d5177|none
6f835851|none
6f9d502c|none
6f9d59d7|none
6fa3532e|none
6fa35898|none
6fb65165|none
6fb95b66|none
6f8f6257|umlsl2 v23.2d, v18.4s, v15.s[0]
6f8c695c|umlsl2 v28.2d, v10.4s, v12.s[2]
6f956286|umlsl2 v6.2d, v20.4s, v21.s[0]
6f9a6aa3|umlsl2 v3.2d, v21.4s, v26.s[2]
6fae62ca|umlsl2 v10.2d, v22.4s, v14.s[1]
6faf6a04|umlsl2 v4.2d, v16.4s, v15.s[3]
6fb961b3|umlsl2 v19.2d, v13.4s, v25.s[1]
6fb56b98|umlsl2 v24.2d, v28.4s, v21.s[3]
6f827096|none
6f857bfe|none
6f957271|none
6f9f7b39|none
6fa57108|none
6fa67854|none
6fbf717a|none
6fb27b0b|none
6f8d8023|none
6f8b8b0e|none
6f96827c|none
6f92897f|none
6fa280ab|none
6fa08af7|none
6fb08131|none
6fb58910|none
6f819248|fmulx v8.4s, v18.4s, v1.s[0]
6f8798ee|fmulx v14.4s, v7.4s, v7.s[2]
6f9a9376|fmulx v22.4s, v27.4s, v26.s[0]
6f9a9959|fmulx v25.4s, v10.4s, v26.s[2]
6fab939b|fmulx v27.4s, v28.4s, v11.s[1]
6fa39843|fmulx v3.4s, v2.4s, v3.s[3]
6fb09085|fmulx v5.4s, v4.4s, v16.s[1]
6fb19a38|fmulx v24.4s, v17.4s, v17.s[3]
6f8ea1a6|umull2 v6.2d, v13.4s, v14.s[0]
6f86a8b7|umull2 v23.2d, v5.4s, v6.s[2]
6f9ba36d|umull2 v13.2d, v27.4s, v27.s[0]
6f99aad4|umull2 v20.2d, v22.4s, v25.s[2]
6fa1a219|umull2 v25.2d, v16.4s, v1.s[1]
6fa9a84b|umull2 v11.2d, v2.4s, v9.s[3]
6fb3a0d7|umull2 v23.2d, v6.4s, v19.s[1]
6fb9a983|umull2 v3.2d, v12.4s, v25.s[3]
6f82b222|none
6f8eb99f|none
6f97b29c|none
6f9bb9c7|none
6faeb2fe|none
6fa8ba8c|none
6fb7b1fd|none
6fb5b889|none
6f84c396|none
6f83c997|none
6f9ac196|none
6f91c811|none
6fa9c115|none
6fa8c913|none
6fb6c371|none
6fbecaed|none
6f8fd171|sqrdmlah v17.4s, v11.4s, v15.s[0]
6f8ddbf2|sqrdmlah v18.4s, v31.4s, v13.s[2]
6f97d22f|sqrdmlah v15.4s, v17.4s, v23.s[0]
6f92daa4|sqrdmlah v4.4s, v21.4s, v18.s[2]
6faed0dc|sqrdmlah v28.4s, v6.4s, v14.s[1]
6fa5dab2|sqrdmlah v18.4s, v21.4s, v5.s[3]
6fb0d35d|sqrdmlah v29.4s, v26.4s, v16.s[1]
6fbed908|sqrdmlah v8.4s, v8.4s, v30.s[3]
6f8ae2cc|udot v12.4s, v22.16b, v10.4b[0]
6f84eb4b|udot v11.4s, v26.16b, v4.4b[2]
6f93e17b|udot v27.4s, v11.16b, v19.4b[0]
6f92ea6a|udot v10.4s, v19.16b, v18.4b[2]
6fa1e2ad|udot v13.4s, v21.16b, v1.4b[1]
6fa1e8e1|udot v1.4s, v7.16b, v1.4b[3]
6fb7e11a|udot v26.4s, v8.16b, v23.4b[1]
6fb4eafb|udot v27.4s, v23.16b, v20.4b[3]
6f89f382|sqrdmlsh v2.4s, v28.4s, v9.s[0]
6f8bfb3c|sqrdmlsh v28.4s, v25.4s, v11.s[2]
6f94f057|sqrdmlsh v23.4s, v2.4s, v20.s[0]
6f91fbc0|sqrdmlsh v0.4s, v30.4s, v17.s[2]
6faef1b8|sqrdmlsh v24.4s, v13.4s, v14.s[1]
6facfa9b|sqrdmlsh v27.4s, v20.4s, v12.s[3]
6fbef1c4|sqrdmlsh v4.4s, v14.4s, v30.s[1]
6fbcf889|sqrdmlsh v9.4s, v4.4s, v28.s[3]
6fc102bc|none
6fcc090e|none
6fd20121|none
6fd00a6a|none
6fe80332|none
6fe50b19|none
6ff10181|none
6ff8086b|none
6fc3133c|none
6fc719aa|none
6fd212f3|none
6fd91bbc|none
6fe111cd|none
6fea1abd|none
6ffa1397|none
6ff61923|none
6fc82392|none
6fc5299d|none
6fdc23ef|none
6fd02b58|none
6fec22d7|none
6fe429a6|none
6ff7214c|none
6fff2920|none
6fc430b7|none
6fc039c8|none
6fd631ba|none
6fd73b8f|none
6fe63154|none
6fe53a09|none
6ff831eb|none
6ff63b05|none
6fcb42c9|none
6fcb4bab|none
6fd1409c|none
6fda4993|none
6fe24325|none
6fe948b4|none
6ff243fd|none
6ff54a59|none
6fc851a1|none
6fc658b9|none
6fd35351|none
6fd1580a|none
6feb5353|none
6fe15807|none
6ff95235|none
6ffb59ad|none
6fcb623b|none
6fcd6a1d|none
6fd7612b|none
6fd568ad|none
6fed6089|none
6fe6681c|none
6ffb63e0|none
6ff9688e|none
6fc1719b|none
6fc17af2|none
6fd4727c|none
6fde7b40|none
6fe47081|none
6fed79c4|none
6ff073ac|none
6ffa79a9|none
6fc58295|none
6fc38860|none
6fd7802d|none
6fd18bec|none
6feb83af|none
6fe48972|none
6ffa82c0|none
6ff88949|none
6fc791ab|fmulx v11.2d, v13.2d, v7.d[0]
6fcd9ad0|fmulx v16.2d, v22.2d, v13.d[1]
6fd09338|fmulx v24.2d, v25.2d, v16.d[0]
6fd699bb|fmulx v27.2d, v13.2d, v22.d[1]
6fe89392|none
6fe19898|none
6ff790cd|none
6ff89adc|none
6fc4a230|none
6fcfa96a|none
6fdda23d|none
6fd4a85c|none
6fe8a09c|none
6fefab77|none
6ffda2b2|none
6ff1a8ca|none
6fcbb1bd|none
6fc2b930|none
6fd4b1de|none
6fd0ba27|none
6fe6b344|none
6fecb8d4|none
6fffb077|none
6ffdb9ad|none
6fc5c1e8|none
6fc7c87f|none
6fd2c08f|none
6fdec8ad|none
6fe4c2e9|none
6fefc92c|none
6ff6c0f0|none
6ff8c9ba|none
6fc9d069|none
6fc4dbe0|none
6fd9d005|none
6fd5d944|none
6fe0d1f0|none
6fe9d8fe|none
6ffcd2ac|none
6ff3d814|none
6fcbe062|none
6fc9e866|none
6fd4e243|none
6fdae89a|none
6fe2e1d5|none
6fecebb4|none
6ff0e2ca|none
6ff6e8cb|none
6fcaf0f9|none
6fc3f9e9|none
6fd0f102|none
6fd0f9cd|none
6fe0f173|none
6fe1f997|none
6ff1f07b|none
6ff3f833|none
5f0f01f2|none
5f0f094f|none
5f19032b|none
5f180b52|none
5f2c0381|none
5f2d0a51|none
5f37028a|none
5f350a10|none
5f011327|fmla h7, h25, v1.h[0]
5f071a39|fmla h25, h17, v7.h[4]
5f1e1018|fmla h24, h0, v14.h[1]
5f1718c4|fmla h4, h6, v7.h[5]
5f2911d1|fmla h17, h14, v9.h[2]
5f2819ca|fmla h10, h14, v8.h[6]
5f3c1323|fmla h3, h25, v12.h[3]
5f321851|fmla h17, h2, v2.h[7]
5f072227|none
5f0b2ba1|none
5f152084|none
5f152be1|none
5f2321b0|none
5f242b2a|none
5f3d22ca|none
5f372802|none
5f0931ac|none
5f03381e|none
5f1b30b1|none
5f173959|none
5f2d31d9|none
5f2738de|none
5f3b3393|none
5f383a4e|none
5f0e4375|none
5f064834|none
5f1d433c|none
5f1e4965|none
5f274137|none
5f254b10|none
5f3641e2|none
5f3448e5|none
5f055023|fmls h3, h1, v5.h[0]
5f0b5a4b|fmls h11, h18, v11.h[4]
5f1a5304|fmls h4, h24, v10.h[1]
5f1a5946|fmls h6, h10, v10.h[5]
5f2c51cd|fmls h13, h14, v12.h[2]
5f265bc1|fmls h1, h30, v6.h[6]
5f315246|fmls h6, h18, v1.h[3]
5f3a58c8|fmls h8, h6, v10.h[7]
5f05612f|none
5f0169cf|none
5f1462cd|none
5f1d6a18|none
5f246017|none
5f236b30|none
5f3a6197|none
5f346b99|none
5f09726f|none
5f097b50|none
5f1070ae|none
5f157bb9|none
5f2d71d5|none
5f217950|none
5f3473a4|none
5f357a7a|none
5f0a8298|none
5f068aca|none
5f1a81a6|none
5f188b5f|none
5f23829a|none
5f2d8bf7|none
5f3c81fb|none
5f328884|none
5f039179|fmul h25, h11, v3.h[0]
5f0f998c|fmul h12, h12, v15.h[4]
5f1c916d|fmul h13, h11, v12.h[1]
5f1c9908|fmul h8, h8, v12.h[5]
5f219146|fmul h6, h10, v1.h[2]
5f21988c|fmul h12, h4, v1.h[6]
5f30924b|fmul h11, h18, v0.h[3]
5f319b4e|fmul h14, h26, v1.h[7]
5f06a2c5|none
5f02a82c|none
5f18a3aa|none
5f10aa30|none
5f2fa115|none
5f2ba98a|none
5f3da1e6|none
5f35aa3e|none
5f05b2f7|none
5f0ebb01|none
5f12b36e|none
5f18bbbd|none
5f20b23c|none
5f2cbbf2|none
5f3bb2e6|none
5f3eb910|none
5f0cc3b4|none
5f0ecb70|none
5f1ac011|none
5f19cbb0|none
5f2ac19f|none
5f27cb0f|none
5f3ec1b0|none
5f39c88e|none
5f07d223|none
5f0fdbd5|none
5f18d2c3|none
5f15da98|none
5f2fd218|none
5f24db69|none
5f38d0b4|none
5f3bda03|none
5f05e3d2|none
5f0be935|none
5f17e0bf|none
5f18e9f3|none
5f2fe287|none
5f2ae80e|none
5f36e15a|none
5f35e957|none
5f08f34b|none
5f0ffa03|none
5f16f263|none
5f18fbd3|none
5f22f192|none
5f27f9a1|none
5f3ff21b|none
5f38fbb9|none
5f4b030b|none
5f4108ba|none
5f54025b|none
5f5f0a7a|none
5f6f03ea|none
5f620828|none
5f7502d9|none
5f710abc|none
5f4e11d8|none
5f4e1919|none
5f5111e6|none
5f571823|none
5f6b1053|none
5f641bff|none
5f7d1344|none
5f7119ac|none
5f4d2230|none
5f422b46|none
5f5e2173|none
5f502ad8|none
5f6a2272|none
5f64280f|none
5f7020e1|none
5f7b2887|none
5f473329|sqdmlal s9, h25, v7.h[0]
5f453b53|sqdmlal s19, h26, v5.h[4]
5f57306d|sqdmlal s13, h3, v7.h[1]
5f5b396d|sqdmlal s13, h11, v11.h[5]
5f6b32aa|sqdmlal s10, h21, v11.h[2]
5f6b3aac|sqdmlal s12, h21, v11.h[6]
5f7433a9|sqdmlal s9, h29, v4.h[3]
5f7a3a20|sqdmlal s0, h17, v10.h[7]
5f4c40f9|none
5f474928|none
5f59418c|none
5f5e48ea|none
5f6441bb|none
5f664a4d|none
5f7843a1|none
5f794b7f|none
5f4d50f3|none
5f4b5902|none
5f575399|none
5f5b5a45|none
5f6d5161|none
5f61586d|none
5f765327|none
5f7f5991|none
5f4661bc|none
5f456958|none
5f55631c|none
5f5e6a40|none
5f6862e9|none
5f646b15|none
5f7c639f|none
5f796bb4|none
5f4e7096|sqdmlsl s22, h4, v14.h[0]
5f487bf9|sqdmlsl s25, h31, v8.h[4]
5f577028|sqdmlsl s8, h1, v7.h[1]
5f507896|sqdmlsl s22, h4, v0.h[5]
5f66708f|sqdmlsl s15, h4, v6.h[2]
5f607ba3|sqdmlsl s3, h29, v0.h[6]
5f7e716f|sqdmlsl s15, h11, v14.h[3]
5f7678f2|sqdmlsl s18, h7, v6.h[7]
5f44804a|none
5f438960|none
5f5e8261|none
5f538aa7|none
5f6e82aa|none
5f60883e|none
5f7f83b7|none
5f74894d|none
5f40924a|none
5f4a9ba7|none
5f559345|none
5f559963|none
5f61938f|none
5f689b7f|none
5f769021|none
5f7d9be6|none
5f40a1ae|none
5f40aaa2|none
5f5da291|none
5f5ea9a9|none
5f6aa0c7|none
5f63a933|none
5f7aa0c3|none
5f74aa59|none
5f44b2ce|sqdmull s14, h22, v4.h[0]
5f46b8a6|sqdmull s6, h5, v6.h[4]
5f5fb38b|sqdmull s11, h28, v15.h[1]
5f52b820|sqdmull s0, h1, v2.h[5]
5f60b2c4|sqdmull s4, h22, v0.h[2]
5f60b824|sqdmull s4, h1, v0.h[6]
5f7cb044|sqdmull s4, h2, v12.h[3]
5f70bb19|sqdmull s25, h24, v0.h[7]
5f41c057|sqdmulh h23, h2, v1.h[0]
5f4acba0|sqdmulh h0, h29, v10.h[4]
5f51c059|sqdmulh h25, h2, v1.h[1]
5f53caf6|sqdmulh h22, h23, v3.h[5]
5f6bc0b5|sqdmulh h21, h5, v11.h[2]
5f6cc95b|sqdmulh h27, h10, v12.h[6]
5f70c0c0|sqdmulh h0, h6, v0.h[3]
5f7acada|sqdmulh h26, h22, v10.h[7]
5f44d0fb|sqrdmulh h27, h7, v4.h[0]
5f41d88e|sqrdmulh h14, h4, v1.h[4]
5f56d2f8|sqrdmulh h24, h23, v6.h[1]
5f58d96d|sqrdmulh h13, h11, v8.h[5]
5f60d396|sqrdmulh h22, h28, v0.h[2]
5f68dac4|sqrdmulh h4, h22, v8.h[6]
5f72d061|sqrdmulh h1, h3, v2.h[3]
5f7dda3d|sqrdmulh h29, h17, v13.h[7]
5f44e2b0|none
5f42e8e6|none
5f55e171|none
5f51eb3d|none
5f66e189|none
5f6fe8a0|none
5f70e16a|none
5f7feac7|none
5f4cf269|none
5f4efab6|none
5f5ef127|none
5f5bfa1b|none
5f60f3a4|none
5f6efbec|none
5f7bf28f|none
5f78f928|none
5f86033f|none
5f860aee|none
5f90038b|none
5f9b0a0e|none
5fab00ed|none
5fa809ed|none
5fb800b7|none
5fb4085d|none
5f8813b4|fmla s20, s29, v8.s[0]
5f8219a6|fmla s6, s13, v2.s[2]
5f931389|fmla s9, s28, v19.s[0]
5f981a96|fmla s22, s20, v24.s[2]
5fac10c8|fmla s8, s6, v12.s[1]
5fa51b0e|fmla s14, s24, v5.s[3]
5fbe115a|fmla s26, s10, v30.s[1]
5fb5199a|fmla s26, s12, v21.s[3]
5f8a205c|none
5f8c28ca|none
5f95200b|none
5f912a05|none
5fa12164|none
5fa428d2|none
5fbc217c|none
5fb12961|none
5f8b33ac|sqdmlal d12, s29, v11.s[0]
5f8e3b9c|sqdmlal d28, s28, v14.s[2]
5f9a3257|sqdmlal d23, s18, v26.s[0]
5f913ae5|sqdmlal d5, s23, v17.s[2]
5fa5339e|sqdmlal d30, s28, v5.s[1]
5faa3ad8|sqdmlal d24, s22, v10.s[3]
5fb831c9|sqdmlal d9, s14, v24.s[1]
5fb23855|sqdmlal d21, s2, v18.s[3]
5f824048|none
5f8b4a17|none
5f954305|none
5f944817|none
5faf420a|none
5fa94824|none
5fbe411e|none
5fb14b4a|none
5f8152fc|fmls s28, s23, v1.s[0]
5f8358e8|fmls s8, s7, v3.s[2]
5f9a50b0|fmls s16, s5, v26.s[0]
5f975ab1|fmls s17, s21, v23.s[2]
5fa2503c|fmls s28, s1, v2.s[1]
5fa85b51|fmls s17, s26, v8.s[3]
5fb6518b|fmls s11, s12, v22.s[1]
5fb15a22|fmls s2, s17, v17.s[3]
5f8d61b9|none
5f8b6bc3|none
5f9d60cb|none
5f996a81|none
5fae61bf|none
5fa76a9d|none
5fbc6295|none
5fbe6b64|none
5f847074|sqdmlsl d20, s3, v4.s[0]
5f8d780e|sqdmlsl d14, s0, v13.s[2]
5f9c7150|sqdmlsl d16, s10, v28.s[0]
5f967929|sqdmlsl d9, s9, v22.s[2]
5fad71cd|sqdmlsl d13, s14, v13.s[1]
5fa47b89|sqdmlsl d9, s28, v4.s[3]
5fb87162|sqdmlsl d2, s11, v24.s[1]
5fb77ab7|sqdmlsl d23, s21, v23.s[3]
5f8b809d|none
5f8a88c5|none
5f928331|none
5f918bd6|none
5fa4812d|none
5faf8b57|none
5fb48318|none
5fb28bb9|none
5f8291a9|fmul s9, s13, v2.s[0]
5f879baf|fmul s15, s29, v7.s[2]
5f99914d|fmul s13, s10, v25.s[0]
5f9699c1|fmul s1, s14, v22.s[2]
5faf9338|fmul s24, s25, v15.s[1]
5fa89bab|fmul s11, s29, v8.s[3]
5fb490e8|fmul s8, s7, v20.s[1]
5fb69971|fmul s17, s11, v22.s[3]
5f8ca2cb|none
5f8da9be|none
5f9fa306|none
5f98ab79|none
5faaa010|none
5fa5a8fa|none
5fbea049|none
5fbba8e5|none
5f8cb13c|sqdmull d28, s9, v12.s[0]
5f89ba69|sqdmull d9, s19, v9.s[2]
5f99b1cf|sqdmull d15, s14, v25.s[0]
5f9bbb93|sqdmull d19, s28, v27.s[2]
5fa0b055|sqdmull d21, s2, v0.s[1]
5fa1bb7d|sqdmull d29, s27, v1.s[3]
5fbfb030|sqdmull d16, s1, v31.s[1]
5fb3bb52|sqdmull d18, s26, v19.s[3]
5f82c151|sqdmulh s17, s10, v2.s[0]
5f8bca22|sqdmulh s2, s17, v11.s[2]
5f9cc0dd|sqdmulh s29, s6, v28.s[0]
5f90cbf7|sqdmulh s23, s31, v16.s[2]
5fadc011|sqdmulh s17, s0, v13.s[1]
5fa7ca82|sqdmulh s2, s20, v7.s[3]
5fb9c0f4|sqdmulh s20, s7, v25.s[1]
5fb8cb74|sqdmulh s20, s27, v24.s[3]
5f86d2bb|sqrdmulh s27, s21, v6.s[0]
5f85db55|sqrdmulh s21, s26, v5.s[2]
5f9dd161|sqrdmulh s1, s11, v29.s[0]
5f99d884|sqrdmulh s4, s4, v25.s[2]
5fabd04e|sqrdmulh s14, s2, v11.s[1]
5fabd8f8|sqrdmulh s24, s7, v11.s[3]
5fb5d1ad|sqrdmulh s13, s13, v21.s[1]
5fb8db8c|sqrdmulh s12, s28, v24.s[3]
5f8de0a2|none
5f89eb4e|none
5f90e197|none
5f95e814|none
5fa8e09d|none
5faeebd6|none
5fb4e2ef|none
5fb6e810|none
5f86f374|none
5f83faff|none
5f94f1a3|none
5f96fa61|none
5fa4f2a0|none
5fa0f880|none
5fbaf2d5|none
5fbdfbf6|none
5fc50279|none
5fc80881|none
5fdb0330|none
5fdc081a|none
5fec0233|none
5fe50821|none
5ff00181|none
5ffd0891|none
5fc6124f|fmla d15, d18, v6.d[0]
5fc51879|fmla d25, d3, v5.d[1]
5fd51021|fmla d1, d1, v21.d[0]
5fd91849|fmla d9, d2, v25.d[1]
5fe41078|none
5fe91873|none
5ff71167|none
5ffe1a01|none
5fc82168|none
5fcf2ad2|none
5fdf2140|none
5fd22a0f|none
5fe22221|none
5fe22a74|none
5ff3226e|none
5ff42a0a|none
5fc2318c|none
5fc93b4b|none
5fd93067|none
5fd93b08|none
5fe832ae|none
5fec3b1e|none
5ff8336c|none
5ffa3b7f|none
5fc343bd|none
5fc24b9b|none
5fd641d0|none
5fdf48dd|none
5fe6404f|none
5fec488e|none
5ffe41a9|none
5ff8488b|none
5fc95291|fmls d17, d20, v9.d[0]
5fc35902|fmls d2, d8, v3.d[1]
5fd851d2|fmls d18, d14, v24.d[0]
5fd35af7|fmls d23, d23, v19.d[1]
5fe550b0|none
5fe85936|none
5fff5188|none
5ff95ad1|none
5fc663ba|none
5fc4683f|none
5fd663e7|none
5fd96908|none
5fe26244|none
5fe168d1|none
5ff56143|none
5ff26b35|none
5fc572db|none
5fcc7955|none
5fd873cb|none
5fd6798d|none
5fe272ff|none
5fe17876|none
5ff77017|none
5ff57996|none
5fc28358|none
5fcf8ab7|none
5fd581ab|none
5fd48a36|none
5fec8119|none
5fed8812|none
5ffc80cb|none
5fff8a3d|none
5fce93b0|fmul d16, d29, v14.d[0]
5fcb98dd|fmul d29, d6, v11.d[1]
5fd49254|fmul d20, d18, v20.d[0]
5fd29806|fmul d6, d0, v18.d[1]
5fe792d8|none
5fe29a93|none
5ff490ee|none
5ff298a5|none
5fcda17a|none
5fc9a8bc|none
5fd0a28b|none
5fdeab55|none
5feca234|none
5feba82c|none
5ffaa132|none
5ff8aa00|none
5fcfb319|none
5fc1b937|none
5fd2b3ed|none
5fd9b887|none
5fefb0d5|none
5fe0bad7|none
5ff5b1aa|none
5ff1baae|none
5fc1c29c|none
5fc4c8ca|none
5fd0c341|none
5fddc94b|none
5fe5c0d6|none
5fe3cbbe|none
5ffdc04a|none
5fffc9d7|none
5fc6d2b3|none
5fc2da26|none
5fded121|none
5fd7db8d|none
5fe6d3bc|none
5fe8dbc0|none
5ffcd20a|none
5ff7d89f|none
5fc0e040|none
5fcde92b|none
5fdce03a|none
5fd4eb64|none
5fe7e104|none
5fe1ea5c|none
5ffbe3f8|none
5ff4e962|none
5fcbf325|none
5fc2f95c|none
5fdff34a|none
5fd8fa1b|none
5fe9f3e1|none
5fe1fa10|none
5ff3f15d|none
5ff2faed|none
7f0f00c5|none
7f0e0987|none
7f1403db|none
7f1e0940|none
7f260393|none
7f2c086f|none
7f3c0214|none
7f3908a2|none
7f021371|none
7f001a85|none
7f11126d|none
7f1c1b85|none
7f2313cb|none
7f231a7a|none
7f361212|none
7f381abe|none
7f0123c5|none
7f0c29f4|none
7f192328|none
7f102a79|none
7f2f2063|none
7f232b31|none
7f39231a|none
7f3d2a26|none
7f043254|none
7f0c3a20|none
7f1b3299|none
7f1e3bc6|none
7f23314b|none
7f2238b7|none
7f3a30cd|none
7f34392b|none
7f094375|none
7f024a44|none
7f1d421c|none
7f18493d|none
7f23439c|none
7f2d49cb|none
7f33424a|none
7f304bb6|none
7f0750b8|none
7f075a81|none
7f125288|none
7f1f5b85|none
7f2652c8|none
7f2a58cb|none
7f365252|none
7f3158cc|none
7f0a60c1|none
7f096aca|none
7f1b62b0|none
7f166a15|none
7f2561c0|none
7f216b56|none
7f30632d|none
7f3e6a24|none
7f07738a|none
7f0c7863|none
7f1b712a|none
7f1078d9|none
7f2571ef|none
7f2b79a6|none
7f3d7156|none
7f337afb|none
7f0581ea|none
7f0c8b2b|none
7f18839e|none
7f1e8b90|none
7f25804b|none
7f2b8910|none
7f38815d|none
7f38894a|none
7f0690d6|fmulx h22, h6, v6.h[0]
7f049832|fmulx h18, h1, v4.h[4]
7f1892d8|fmulx h24, h22, v8.h[1]
7f1899b2|fmulx h18, h13, v8.h[5]
7f2d91ea|fmulx h10, h15, v13.h[2]
7f219a1d|fmulx h29, h16, v1.h[6]
7f3193f6|fmulx h22, h31, v1.h[3]
7f3999f4|fmulx h20, h15, v9.h[7]
7f05a2e8|none
7f0faa3b|none
7f19a0eb|none
7f19aae9|none
7f25a2c0|none
7f20a8c7|none
7f32a279|none
7f3fabf2|none
7f0fb240|none
7f06bba3|none
7f12b009|none
7f1eb8b4|none
7f27b147|none
7f25b817|none
7f30b1b8|none
7f39b9b8|none
7f0ec1a2|none
7f06c842|none
7f12c349|none
7f1dc958|none
7f2ac31b|none
7f2fc810|none
7f3fc3a5|none
7f30c9f6|none
7f05d234|none
7f07da4f|none
7f1cd0c3|none
7f14d8ad|none
7f28d3b8|none
7f2cd9c9|none
7f3fd07e|none
7f31da44|none
7f07e310|none
7f04ebf7|none
7f13e33c|none
7f1ce8da|none
7f2ae282|none
7f26eadd|none
7f35e189|none
7f35e9bb|none
7f04f116|none
7f03faea|none
7f14f233|none
7f16fb0a|none
7f24f230|none
7f24fb2b|none
7f30f27a|none
7f33f948|none
7f4a032c|none
7f4c080c|none
7f5900fe|none
7f50085f|none
7f6a0089|none
7f6b0bb4|none
7f750198|none
7f7008b3|none
7f4e1364|none
7f4c1818|none
7f5e133d|none
7f5c1a33|none
7f651318|none
7f691b4f|none
7f7012d8|none
7f7a188b|none
7f46204e|none
7f4b29ac|none
7f5421f7|none
7f5e2a0c|none
7f6e2082|none
7f6b2a1a|none
7f792370|none
7f732a51|none
7f4b308a|none
7f4139ed|none
7f5233cf|none
7f593953|none
7f6e31ad|none
7f643bc3|none
7f72301a|none
7f7538f1|none
7f434373|none
7f4a48b7|none
7f524348|none
7f534855|none
7f604376|none
7f644942|none
7f7341a4|none
7f794b22|none
7f4e524b|none
7f405b0d|none
7f5051de|none
7f555a27|none
7f6b5088|none
7f6659bb|none
7f705295|none
7f705aa8|none
7f4461f1|none
7f476b38|none
7f54621c|none
7f5568c1|none
7f646109|none
7f6b6960|none
7f7261b8|none
7f7f6a60|none
7f427178|none
7f4f7bc0|none
7f59728c|none
7f5a7a71|none
7f6a7269|none
7f687807|none
7f7770cb|none
7f747a75|none
7f448263|none
7f428946|none
7f5481e8|none
7f5789c1|none
7f6e81d2|none
7f658a15|none
7f778243|none
7f7489a5|none
7f4e91c5|none
7f459962|none
7f5a9166|none
7f529ad7|none
7f639202|none
7f6e9a52|none
7f79927b|none
7f709b17|none
7f40a361|none
7f41a85c|none
7f56a2d8|none
7f56a830|none
7f69a382|none
7f6fab43|none
7f7ca26c|none
7f72ab58|none
7f4eb2f4|none
7f48babf|none
7f5bb0d0|none
7f5ab8f2|none
7f6cb3eb|none
7f6dbb69|none
7f74b247|none
7f7bb9bb|none
7f41c251|none
7f44c802|none
7f52c314|none
7f55cb9e|none
7f65c313|none
7f63cb5c|none
7f7cc381|none
7f7dcb55|none
7f42d0b3|sqrdmlah h19, h5, v2.h[0]
7f43dad9|sqrdmlah h25, h22, v3.h[4]
7f5fd34b|sqrdmlah h11, h26, v15.h[1]
7f50d9cd|sqrdmlah h13, h14, v0.h[5]
7f6ad049|sqrdmlah h9, h2, v10.h[2]
7f68db91|sqrdmlah h17, h28, v8.h[6]
7f7ad301|sqrdmlah h1, h24, v10.h[3]
7f7cd895|sqrdmlah h21, h4, v12.h[7]
7f48e3b7|none
7f48ea95|none
7f54e119|none
7f5be8eb|none
7f6de30b|none
7f62e8e6|none
7f74e37b|none
7f74e923|none
7f4ef2bd|sqrdmlsh h29, h21, v14.h[0]
7f40f94f|sqrdmlsh h15, h10, v0.h[4]
7f58f3b0|sqrdmlsh h16, h29, v8.h[1]
7f5ef8cf|sqrdmlsh h15, h6, v14.h[5]
7f69f0de|sqrdmlsh h30, h6, v9.h[2]
7f67fa84|sqrdmlsh h4, h20, v7.h[6]
7f79f351|sqrdmlsh h17, h26, v9.h[3]
7f7afbb1|sqrdmlsh h17, h29, v10.h[7]
7f8a01bd|none
7f8d0b37|none
7f9900a6|none
7f970989|none
7fa4001c|none
7fab0b75|none
7fb6000e|none
7fb70913|none
7f8312c7|none
7f821af8|none
7f981376|none
7f931a06|none
7faf10cd|none
7fa5196c|none
7fbd104d|none
7fbc19fa|none
7f8122e8|none
7f86287c|none
7f932023|none
7f972be0|none
7fa2234e|none
7fa32bf5|none
7fba237a|none
7fbc2a68|none
7f8c3250|none
7f8f38bc|none
7f903197|none
7f903927|none
7fac3158|none
7fa33923|none
7fb93063|none
7fb53bb8|none
7f814371|none
7f8b4976|none
7f9642f0|none
7f92497d|none
7faf4044|none
7fa14ae6|none
7fbb4350|none
7fb748da|none
7f8b5263|none
7f87598d|none
7f9551a1|none
7f9d5ba2|none
7fa750b9|none
7fa958ad|none
7fbf522e|none
7fb25aac|none
7f8e63d1|none
7f806a05|none
7f97638c|none
7f936b06|none
7fa16399|none
7fad695a|none
7fb761f1|none
7fbe6953|none
7f8b70eb|none
7f817bee|none
7f9671d4|none
7f97788d|none
7fa17371|none
7fa27acf|none
7fbe7197|none
7fbb7883|none
7f8d8316|none
7f8d895b|none
7f9f83f2|none
7f978acc|none
7fa7812a|none
7fae8b03|none
7fb58243|none
7fb78870|none
7f8490b1|fmulx s17, s5, v4.s[0]
7f8098c3|fmulx s3, s6, v0.s[2]
7f9c9215|fmulx s21, s16, v28.s[0]
7f9298c8|fmulx s8, s6, v18.s[2]
7fa19338|fmulx s24, s25, v1.s[1]
7fa99add|fmulx s29, s22, v9.s[3]
7fb4934d|fmulx s13, s26, v20.s[1]
7fbb99df|fmulx s31, s14, v27.s[3]
7f8ba2e2|none
7f81a9ab|none
7f98a097|none
7f9ea97e|none
7fa4a236|none
7faeaa10|none
7fb8a1b3|none
7fbba98e|none
7f8db019|none
7f8cbb73|none
7f93b36e|none
7f9db8fc|none
7fa2b38c|none
7fa2b886|none
7fb5b3c1|none
7fb3bb3a|none
7f8ec22c|none
7f80cad5|none
7f91c0ad|none
7f9ec979|none
7fa0c0ca|none
7fadc8a3|none
7fbbc1c3|none
7fb1c960|none
7f8ed38b|sqrdmlah s11, s28, v14.s[0]
7f83da8c|sqrdmlah s12, s20, v3.s[2]
7f98d1c7|sqrdmlah s7, s14, v24.s[0]
7f98dbb0|sqrdmlah s16, s29, v24.s[2]
7fabd2d1|sqrdmlah s17, s22, v11.s[1]
7fafdb71|sqrdmlah s17, s27, v15.s[3]
7fb0d032|sqrdmlah s18, s1, v16.s[1]
7fb7daac|sqrdmlah s12, s21, v23.s[3]
7f84e275|none
7f8be9c2|none
7f91e373|none
7f92e92f|none
7fa5e26f|none
7fa6e981|none
7fb1e3fe|none
7fb3e9f2|none
7f85f32d|sqrdmlsh s13, s25, v5.s[0]
7f8afb69|sqrdmlsh s9, s27, v10.s[2]
7f94f189|sqrdmlsh s9, s12, v20.s[0]
7f90f9df|sqrdmlsh s31, s14, v16.s[2]
7fa8f3b0|sqrdmlsh s16, s29, v8.s[1]
7fa8f9af|sqrdmlsh s15, s13, v8.s[3]
7fb7f228|sqrdmlsh s8, s17, v23.s[1]
7fbdf9b6|sqrdmlsh s22, s13, v29.s[3]
7fc500a5|none
7fc708f5|none
7fda0337|none
7fd509ef|none
7fe10319|none
7fe00818|none
7ffd0264|none
7ff90984|none
7fcf1381|none
7fc91950|none
7fd0137a|none
7fd218c5|none
7fee11ba|none
7fe7197b|none
7ff01224|none
7ff51bde|none
7fc32319|none
7fcc2823|none
7fd622f4|none
7fd02810|none
7fe322a7|none
7fed2928|none
7ff82105|none
7ff42ace|none
7fc332e1|none
7fc539b9|none
7fdb32c3|none
7fd53835|none
7fe83119|none
7fe43821|none
7ffe3161|none
7ff33986|none
7fcf4067|none
7fcf4ae9|none
7fdf4008|none
7fda4aed|none
7fe642f5|none
7fe148f5|none
7ff943d0|none
7ffe4add|none
7fc652cb|none
7fc858c8|none
7fd4513a|none
7fdb583d|none
7fea5171|none
7fec5a2b|none
7ffa5009|none
7ff35896|none
7fc562b3|none
7fc16bf1|none
7fd5607d|none
7fdd6b09|none
7feb62ba|none
7fe36ba0|none
7ff76132|none
7ff96a88|none
7fc170cb|none
7fc3792b|none
7fd470bf|none
7fdd79d6|none
7fec7142|none
7fe17b93|none
7ff3719b|none
7ffb78eb|none
7fc58124|none
7fc78908|none
7fd481a0|none
7fd989c3|none
7fef81be|none
7fe18821|none
7ff680ff|none
7ff78820|none
7fca90fb|fmulx d27, d7, v10.d[0]
7fc898e4|fmulx d4, d7, v8.d[1]
7fdf93ea|fmulx d10, d31, v31.d[0]
7fd29b50|fmulx d16, d26, v18.d[1]
7fed91b9|none
7fea9887|none
7ffe913d|none
7ff3986f|none
7fcaa1a1|none
7fc0a97b|none
7fd5a204|none
7fdba88b|none
7fe2a1eb|none
7fe5ab1b|none
7ff9a173|none
7ff4ab1c|none
7fc3b20a|none
7fccbae8|none
7fd0b11a|none
7fd4bbd6|none
7febb2ad|none
7fedb931|none
7ffab00c|none
7ff1b907|none
7fccc30b|none
7fc9c93f|none
7fdbc047|none
7fdfc978|none
7fecc055|none
7feac9b4|none
7ffac3fd|none
7ff4c878|none
7fc9d252|none
7fcdda84|none
7fd6d376|none
7fd6db79|none
7fe0d1f4|none
7fecdb0b|none
7ff6d041|none
7ff0d8ec|none
7fc0e16a|none
7fcce8f9|none
7fd2e3ef|none
7fdee971|none
7fe6e21d|none
7fe6ea5e|none
7ff9e114|none
7ffce8d3|none
7fc6f3b8|none
7fc7fa8a|none
7fd0f1e8|none
7fd4f827|none
7feef292|none
7fecf8d6|none
7ff7f122|none
7ff5f9b9|none
0f0f0398|none
0f080a69|none
0f13014b|none
0f180a75|none
0f210335|none
0f260856|none
0f3303f7|none
0f3d0998|none
0f0c10e0|fmla v0.4h, v7.4h, v12.h[0]
0f0c1806|fmla v6.4h, v0.4h, v12.h[4]
0f111363|fmla v3.4h, v27.4h, v1.h[1]
0f1718f1|fmla v17.4h, v7.4h, v7.h[5]
0f2e13a8|fmla v8.4h, v29.4h, v14.h[2]
0f221b6f|fmla v15.4h, v27.4h, v2.h[6]
0f301034|fmla v20.4h, v1.4h, v0.h[3]
0f3a1a53|fmla v19.4h, v18.4h, v10.h[7]
0f022172|none
0f0c295d|none
0f1222fa|none
0f1e28b5|none
0f2920fe|none
0f272947|none
0f3e20bf|none
0f3429f4|none
0f06305c|none
0f0e3883|none
0f1a33f9|none
0f1e38d1|none
0f2c31b1|none
0f273937|none
0f3932f5|none
0f3b3814|none
0f03424d|none
0f0c4ae1|none
0f1a41e3|none
0f1b4807|none
0f2c4051|none
0f234953|none
0f364398|none
0f3949e4|none
0f0751b4|fmls v20.4h, v13.4h, v7.h[0]
0f0a5aef|fmls v15.4h, v23.4h, v10.h[4]
0f12530f|fmls v15.4h, v24.4h, v2.h[1]
0f1a5aee|fmls v14.4h, v23.4h, v10.h[5]
0f235012|fmls v18.4h, v0.4h, v3.h[2]
0f225b52|fmls v18.4h, v26.4h, v2.h[6]
0f355046|fmls v6.4h, v2.4h, v5.h[3]
0f355979|fmls v25.4h, v11.4h, v5.h[7]
0f07632e|none
0f026923|none
0f11629d|none
0f1c69f6|none
0f2d61f8|none
0f2e6b12|none
0f366124|none
0f34687d|none
0f0a7114|none
0f0c7b70|none
0f12712b|none
0f1f7905|none
0f207279|none
0f277903|none
0f3d7110|none
0f3079f7|none
0f0e8319|none
0f0e8ae6|none
0f1480ab|none
0f108a1d|none
0f2a82a8|none
0f228ac4|none
0f3c83b4|none
0f368aa5|none
0f0d9157|fmul v23.4h, v10.4h, v13.h[0]
0f08994f|fmul v15.4h, v10.4h, v8.h[4]
0f14905f|fmul v31.4h, v2.4h, v4.h[1]
0f119ada|fmul v26.4h, v22.4h, v1.h[5]
0f2791ac|fmul v12.4h, v13.4h, v7.h[2]
0f2998c6|fmul v6.4h, v6.4h, v9.h[6]
0f3191bd|fmul v29.4h, v13.4h, v1.h[3]
0f3298f6|fmul v22.4h, v7.4h, v2.h[7]
0f03a156|none
0f01a99e|none
0f13a144|none
0f17aa59|none
0f2da0c2|none
0f2ba854|none
0f3ca045|none
0f3aaa9e|none
0f06b301|none
0f09ba73|none
0f1eb1c0|none
0f1fbb33|none
0f2cb027|none
0f20ba6d|none
0f3cb344|none
0f35b870|none
0f01c279|none
0f08cb6f|none
0f11c36f|none
0f1ccb2a|none
0f25c2e0|none
0f23c82a|none
0f37c2f5|none
0f3cca5c|none
0f01d141|none
0f06dbd7|none
0f16d1d4|none
0f17d856|none
0f26d273|none
0f24d81e|none
0f39d075|none
0f34dadd|none
0f04e018|none
0f0ee83c|none
0f12e173|none
0f1fe988|none
0f2ee0d2|none
0f25e861|none
0f3fe33d|none
0f3dea55|none
0f0cf2fc|none
0f0afbfb|none
0f18f2f7|none
0f1efaff|none
0f22f03a|none
0f2ef82e|none
0f30f0f3|none
0f36f88e|none
0f4b02b8|none
0f4c0bcb|none
0f5b01df|none
0f590b3d|none
0f650399|none
0f6609fa|none
0f700357|none
0f7b08d1|none
0f441170|none
0f4e1a26|none
0f5e13fa|none
0f5e1a6b|none
0f6a1386|none
0f63189f|none
0f7f11be|none
0f7119bf|none
0f4222a8|smlal v8.4s, v21.4h, v2.h[0]
0f442828|smlal v8.4s, v1.4h, v4.h[4]
0f582326|smlal v6.4s, v25.4h, v8.h[1]
0f502b18|smlal v24.4s, v24.4h, v0.h[5]
0f6721ab|smlal v11.4s, v13.4h, v7.h[2]
0f6f2a2c|smlal v12.4s, v17.4h, v15.h[6]
0f7a2032|smlal v18.4s, v1.4h, v10.h[3]
0f7d2afe|smlal v30.4s, v23.4h, v13.h[7]
0f4c307d|sqdmlal v29.4s, v3.4h, v12.h[0]
0f4c3b01|sqdmlal v1.4s, v24.4h, v12.h[4]
0f5732eb|sqdmlal v11.4s, v23.4h, v7.h[1]
0f563a45|sqdmlal v5.4s, v18.4h, v6.h[5]
0f6932ff|sqdmlal v31.4s, v23.4h, v9.h[2]
0f633918|sqdmlal v24.4s, v8.4h, v3.h[6]
0f793093|sqdmlal v19.4s, v4.4h, v9.h[3]
0f793ac7|sqdmlal v7.4s, v22.4h, v9.h[7]
0f4e4051|none
0f484979|none
0f53431e|none
0f5c49ff|none
0f644115|none
0f6e494e|none
0f70438d|none
0f714bde|none
0f4050a8|none
0f455a7a|none
0f5b50d6|none
0f5c59f7|none
0f6a52c1|none
0f68592f|none
0f735184|none
0f7d5a2c|none
0f476241|smlsl v1.4s, v18.4h, v7.h[0]
0f416906|smlsl v6.4s, v8.4h, v1.h[4]
0f5f605e|smlsl v30.4s, v2.4h, v15.h[1]
0f536b60|smlsl v0.4s, v27.4h, v3.h[5]
0f6c62c3|smlsl v3.4s, v22.4h, v12.h[2]
0f636864|smlsl v4.4s, v3.4h, v3.h[6]
0f7c60ef|smlsl v15.4s, v7.4h, v12.h[3]
0f736ba1|smlsl v1.4s, v29.4h, v3.h[7]
0f4c7077|sqdmlsl v23.4s, v3.4h, v12.h[0]
0f4f7a8f|sqdmlsl v15.4s, v20.4h, v15.h[4]
0f52718d|sqdmlsl v13.4s, v12.4h, v2.h[1]
0f577aea|sqdmlsl v10.4s, v23.4h, v7.h[5]
0f68705b|sqdmlsl v27.4s, v2.4h, v8.h[2]
0f687abb|sqdmlsl v27.4s, v21.4h, v8.h[6]
0f7671eb|sqdmlsl v11.4s, v15.4h, v6.h[3]
0f7b7a5f|sqdmlsl v31.4s, v18.4h, v11.h[7]
0f47835b|mul v27.4h, v26.4h, v7.h[0]
0f4188dc|mul v28.4h, v6.4h, v1.h[4]
0f56804f|mul v15.4h, v2.4h, v6.h[1]
0f5088c0|mul v0.4h, v6.4h, v0.h[5]
0f6c8257|mul v23.4h, v18.4h, v12.h[2]
0f6088c5|mul v5.4h, v6.4h, v0.h[6]
0f7780c7|mul v7.4h, v6.4h, v7.h[3]
0f788a2e|mul v14.4h, v17.4h, v8.h[7]
0f4d904b|none
0f4d9a3a|none
0f559082|none
0f599ad9|none
0f6b9333|none
0f679a2b|none
0f7993f7|none
0f7a9aaf|none
0f45a03c|smull v28.4s, v1.4h, v5.h[0]
0f4baa33|smull v19.4s, v17.4h, v11.h[4]
0f5ca1ab|smull v11.4s, v13.4h, v12.h[1]
0f5caa99|smull v25.4s, v20.4h, v12.h[5]
0f68a10e|smull v14.4s, v8.4h, v8.h[2]
0f6eab3f|smull v31.4s, v25.4h, v14.h[6]
0f7aa205|smull v5.4s, v16.4h, v10.h[3]
0f7dabcd|smull v13.4s, v30.4h, v13.h[7]
0f44b2a5|sqdmull v5.4s, v21.4h, v4.h[0]
0f41ba0a|sqdmull v10.4s, v16.4h, v1.h[4]
0f53b19a|sqdmull v26.4s, v12.4h, v3.h[1]
0f5fb81a|sqdmull v26.4s, v0.4h, v15.h[5]
0f67b00e|sqdmull v14.4s, v0.4h, v7.h[2]
0f63b8e9|sqdmull v9.4s, v7.4h, v3.h[6]
0f7db3de|sqdmull v30.4s, v30.4h, v13.h[3]
0f73b874|sqdmull v20.4s, v3.4h, v3.h[7]
0f45c12c|sqdmulh v12.4h, v9.4h, v5.h[0]
0f44cbcf|sqdmulh v15.4h, v30.4h, v4.h[4]
0f56c213|sqdmulh v19.4h, v16.4h, v6.h[1]
0f52cb6c|sqdmulh v12.4h, v27.4h, v2.h[5]
0f63c068|sqdmulh v8.4h, v3.4h, v3.h[2]
0f67cb87|sqdmulh v7.4h, v28.4h, v7.h[6]
0f74c110|sqdmulh v16.4h, v8.4h, v4.h[3]
0f72c9d1|sqdmulh v17.4h, v14.4h, v2.h[7]
0f42d19a|sqrdmulh v26.4h, v12.4h, v2.h[0]
0f4bd917|sqrdmulh v23.4h, v8.4h, v11.h[4]
0f55d0b4|sqrdmulh v20.4h, v5.4h, v5.h[1]
0f59d982|sqrdmulh v2.4h, v12.4h, v9.h[5]
0f67d3f5|sqrdmulh v21.4h, v31.4h, v7.h[2]
0f68d97d|sqrdmulh v29.4h, v11.4h, v8.h[6]
0f7ad29b|sqrdmulh v27.4h, v20.4h, v10.h[3]
0f71d8c9|sqrdmulh v9.4h, v6.4h, v1.h[7]
0f49e054|none
0f4ae8d8|none
0f54e36f|none
0f5deb8e|none
0f6ae309|none
0f67eb1e|none
0f75e090|none
0f7de864|none
0f4df0aa|none
0f49f8f5|none
0f53f35e|none
0f5bf86d|none
0f64f013|none
0f66fae0|none
0f72f1b8|none
0f77fba3|none
0f8a02ac|none
0f8f09d4|none
0f9d03d2|none
0f9f0b46|none
0fab00a1|none
0fa808ff|none
0fb500e1|none
0fb9080e|none
0f8c12b7|fmla v23.2s, v21.2s, v12.s[0]
0f861b96|fmla v22.2s, v28.2s, v6.s[2]
0f9910c0|fmla v0.2s, v6.2s, v25.s[0]
0f951bd1|fmla v17.2s, v30.2s, v21.s[2]
0fa8116e|fmla v14.2s, v11.2s, v8.s[1]
0faf18cb|fmla v11.2s, v6.2s, v15.s[3]
0fbe126c|fmla v12.2s, v19.2s, v30.s[1]
0fb819d4|fmla v20.2s, v14.2s, v24.s[3]
0f8e2239|smlal v25.2d, v17.2s, v14.s[0]
0f832bc9|smlal v9.2d, v30.2s, v3.s[2]
0f9722e1|smlal v1.2d, v23.2s, v23.s[0]
0f9e29ef|smlal v15.2d, v15.2s, v30.s[2]
0fad206e|smlal v14.2d, v3.2s, v13.s[1]
0fae2835|smlal v21.2d, v1.2s, v14.s[3]
0fbf2161|smlal v1.2d, v11.2s, v31.s[1]
0fb1284e|smlal v14.2d, v2.2s, v17.s[3]
0f823305|sqdmlal v5.2d, v24.2s, v2.s[0]
0f863988|sqdmlal v8.2d, v12.2s, v6.s[2]
0f953356|sqdmlal v22.2d, v26.2s, v21.s[0]
0f933ae7|sqdmlal v7.2d, v23.2s, v19.s[2]
0fa23038|sqdmlal v24.2d, v1.2s, v2.s[1]
0fa33a0d|sqdmlal v13.2d, v16.2s, v3.s[3]
0fb930cf|sqdmlal v15.2d, v6.2s, v25.s[1]
0fb939ce|sqdmlal v14.2d, v14.2s, v25.s[3]
0f8042d0|none
0f8c48d9|none
0f954209|none
0f964bb5|none
0fad427b|none
0fa74867|none
0fb04068|none
0fb14a95|none
0f8e536e|fmls v14.2s, v27.2s, v14.s[0]
0f86595e|fmls v30.2s, v10.2s, v6.s[2]
0f915249|fmls v9.2s, v18.2s, v17.s[0]
0f915974|fmls v20.2s, v11.2s, v17.s[2]
0fa85118|fmls v24.2s, v8.2s, v8.s[1]
0fa75a56|fmls v22.2s, v18.2s, v7.s[3]
0fbb5046|fmls v6.2s, v2.2s, v27.s[1]
0fbf5a85|fmls v5.2s, v20.2s, v31.s[3]
0f8863a0|smlsl v0.2d, v29.2s, v8.s[0]
0f8d680c|smlsl v12.2d, v0.2s, v13.s[2]
0f9360b6|smlsl v22.2d, v5.2s, v19.s[0]
0f996b85|smlsl v5.2d, v28.2s, v25.s[2]
0fa2616e|smlsl v14.2d, v11.2s, v2.s[1]
0fa26aee|smlsl v14.2d, v23.2s, v2.s[3]
0fb06396|smlsl v22.2d, v28.2s, v16.s[1]
0fb869d7|smlsl v23.2d, v14.2s, v24.s[3]
0f83739d|sqdmlsl v29.2d, v28.2s, v3.s[0]
0f83780c|sqdmlsl v12.2d, v0.2s, v3.s[2]
0f9d7053|sqdmlsl v19.2d, v2.2s, v29.s[0]
0f9c79f9|sqdmlsl v25.2d, v15.2s, v28.s[2]
0fa6700f|sqdmlsl v15.2d, v0.2s, v6.s[1]
0fa17a7c|sqdmlsl v28.2d, v19.2s, v1.s[3]
0fb67026|sqdmlsl v6.2d, v1.2s, v22.s[1]
0fb0782b|sqdmlsl v11.2d, v1.2s, v16.s[3]
0f8d8073|mul v19.2s, v3.2s, v13.s[0]
0f8f88f9|mul v25.2s, v7.2s, v15.s[2]
0f9b8183|mul v3.2s, v12.2s, v27.s[0]
0f928b12|mul v18.2s, v24.2s, v18.s[2]
0fac833e|mul v30.2s, v25.2s, v12.s[1]
0fa58958|mul v24.2s, v10.2s, v5.s[3]
0fb180f4|mul v20.2s, v7.2s, v17.s[1]
0fb88a65|mul v5.2s, v19.2s, v24.s[3]
0f8892d5|fmul v21.2s, v22.2s, v8.s[0]
0f8b988f|fmul v15.2s, v4.2s, v11.s[2]
0f9f9062|fmul v2.2s, v3.2s, v31.s[0]
0f969960|fmul v0.2s, v11.2s, v22.s[2]
0fa19221|fmul v1.2s, v17.2s, v1.s[1]
0fa89971|fmul v17.2s, v11.2s, v8.s[3]
0fb090e8|fmul v8.2s, v7.2s, v16.s[1]
0fb19b05|fmul v5.2s, v24.2s, v17.s[3]
0f89a0f5|smull v21.2d, v7.2s, v9.s[0]
0f87a8e3|smull v3.2d, v7.2s, v7.s[2]
0f96a064|smull v4.2d, v3.2s, v22.s[0]
0f98abb1|smull v17.2d, v29.2s, v24.s[2]
0fa2a067|smull v7.2d, v3.2s, v2.s[1]
0fa1a989|smull v9.2d, v12.2s, v1.s[3]
0fb3a3ed|smull v13.2d, v31.2s, v19.s[1]
0fbcaad4|smull v20.2d, v22.2s, v28.s[3]
0f84b180|sqdmull v0.2d, v12.2s, v4.s[0]
0f84b943|sqdmull v3.2d, v10.2s, v4.s[2]
0f9db23a|sqdmull v26.2d, v17.2s, v29.s[0]
0f96b822|sqdmull v2.2d, v1.2s, v22.s[2]
0fabb2bf|sqdmull v31.2d, v21.2s, v11.s[1]
0fa3b84a|sqdmull v10.2d, v2.2s, v3.s[3]
0fb7b275|sqdmull v21.2d, v19.2s, v23.s[1]
0fb6bbaa|sqdmull v10.2d, v29.2s, v22.s[3]
0f8cc02f|sqdmulh v15.2s, v1.2s, v12.s[0]
0f89cab1|sqdmulh v17.2s, v21.2s, v9.s[2]
0f9fc313|sqdmulh v19.2s, v24.2s, v31.s[0]
0f9dcbeb|sqdmulh v11.2s, v31.2s, v29.s[2]
0fa5c282|sqdmulh v2.2s, v20.2s, v5.s[1]
0fa2c922|sqdmulh v2.2s, v9.2s, v2.s[3]
0fbcc34c|sqdmulh v12.2s, v26.2s, v28.s[1]
0fb8c80b|sqdmulh v11.2s, v0.2s, v24.s[3]
0f86d095|sqrdmulh v21.2s, v4.2s, v6.s[0]
0f87dbcd|sqrdmulh v13.2s, v30.2s, v7.s[2]
0f97d397|sqrdmulh v23.2s, v28.2s, v23.s[0]
0f97dba1|sqrdmulh v1.2s, v29.2s, v23.s[2]
0fafd311|sqrdmulh v17.2s, v24.2s, v15.s[1]
0faed8c3|sqrdmulh v3.2s, v6.2s, v14.s[3]
0fb0d1a7|sqrdmulh v7.2s, v13.2s, v16.s[1]
0fb9d9db|sqrdmulh v27.2s, v14.2s, v25.s[3]
0f84e0c1|sdot v1.2s, v6.8b, v4.4b[0]
0f8dea0a|sdot v10.2s, v16.8b, v13.4b[2]
0f9ce228|sdot v8.2s, v17.8b, v28.4b[0]
0f99ea0e|sdot v14.2s, v16.8b, v25.4b[2]
0fa9e341|sdot v1.2s, v26.8b, v9.4b[1]
0fa5e951|sdot v17.2s, v10.8b, v5.4b[3]
0fb1e208|sdot v8.2s, v16.8b, v17.4b[1]
0fb0e83c|sdot v28.2s, v1.8b, v16.4b[3]
0f8af39a|none
0f8cfbe7|none
0f9ff051|none
0f9df957|none
0fa4f3bf|none
0fa3f8c2|none
0fb5f358|none
0fb5f9d9|none
0fc00048|none
0fca0af0|none
0fdb0128|none
0fd108af|none
0fe601dc|none
0fe50b49|none
0ffb01d8|none
0ff808eb|none
0fc81021|none
0fc71b1e|none
0fd310e3|none
0fd11ae4|none
0fe5111e|none
0fe51baa|none
0ff010a5|none
0ffe1bcf|none
0fc922a5|none
0fc128bc|none
0fdc22d9|none
0fda2881|none
0fea2009|none
0fea2ba4|none
0ff82341|none
0ffa29f2|none
0fcd30e2|none
0fc33b0e|none
0fd03329|none
0fd63ba5|none
0fe0317a|none
0fe23991|none
0ff73321|none
0ffd3af5|none
0fcf401b|none
0fc04ab2|none
0fd1430f|none
0fd64a93|none
0fed42e0|none
0fee4804|none
0ff84372|none
0ffc4a30|none
0fc6519a|none
0fc159e4|none
0fd153fc|none
0fde5b2f|none
0fe6536e|none
0fe25ab5|none
0ff95248|none
0ffb58a6|none
0fc8611d|none
0fc16be7|none
0fd06307|none
0fd368e9|none
0fe661bc|none
0fe768cc|none
0ff2615e|none
0ff569c9|none
0fc373b1|none
0fc17a00|none
0fd770c3|none
0fd87b0c|none
0fe57298|none
0fe67ba0|none
0ff570a4|none
0ffd784c|none
0fc081b1|none
0fc58ba2|none
0fda8210|none
0fd48ab8|none
0fe2805d|none
0fe48932|none
0ffc821a|none
0ff98925|none
0fc6904f|none
0fc799dc|none
0fd09251|none
0fd99a76|none
0fe293e3|none
0fe49bd3|none
0ffa903e|none
0ffa9a58|none
0fcea0f7|none
0fcbab7d|none
0fd2a32c|none
0fd1aacc|none
0feda260|none
0fe6a9ea|none
0ffea27b|none
0ffaa8e3|none
0fc8b08f|none
0fc8b931|none
0fd6b1c6|none
0fd8b968|none
0fe9b21e|none
0fe1b9e9|none
0ff3b371|none
0ff4b979|none
0fc4c102|none
0fcdc813|none
0fddc291|none
0fd4c8bc|none
0fe2c189|none
0fecc996|none
0ff5c0a6|none
0ffacb40|none
0fc7d007|none
0fcbda31|none
0fd4d3a9|none
0fd8d866|none
0fedd022|none
0fecd8e4|none
0ff6d145|none
0ff0daee|none
0fcde13b|none
0fc8e965|none
0fd7e30a|none
0fdfe9c7|none
0fefe2ce|none
0fe0e9f8|none
0ff0e1bc|none
0ff7e8a1|none
0fcdf352|none
0fcbf9a4|none
0fd9f034|none
0fdbf94c|none
0feef1e7|none
0fe8fa23|none
0ff6f37c|none
0ff0fb77|none
2f0403e2|none
2f070a43|none
2f1302cd|none
2f160925|none
2f240338|none
2f200804|none
2f3a02bd|none
2f3c0a2a|none
2f0213e8|none
2f081acc|none
2f111267|none
2f161a92|none
2f2e1122|none
2f271828|none
2f3a1206|none
2f361904|none
2f0a22ca|none
2f022846|none
2f122227|none
2f1a2878|none
2f2f220a|none
2f2e2bbc|none
2f3e228b|none
2f3c286e|none
2f0231ef|none
2f0939c5|none
2f10333a|none
2f163809|none
2f2a321c|none
2f21381d|none
2f31334b|none
2f333bb3|none
2f014002|none
2f054ad7|none
2f1940c8|none
2f144be0|none
2f244390|none
2f28485a|none
2f32427d|none
2f3f499c|none
2f025159|none
2f045919|none
2f1f51b3|none
2f105ba8|none
2f2b510e|none
2f225ba1|none
2f3852db|none
2f36599d|none
2f0c60ad|none
2f0c6a13|none
2f1b617d|none
2f1d69e9|none
2f2f632f|none
2f2d680a|none
2f356252|none
2f3d6a7c|none
2f0670c5|none
2f007a1f|none
2f157218|none
2f1b78d7|none
2f2d739a|none
2f267939|none
2f36736b|none
2f347899|none
2f05818c|none
2f0388ee|none
2f1c801f|none
2f1e891f|none
2f278029|none
2f208924|none
2f308026|none
2f348b83|none
2f029151|fmulx v17.4h, v10.4h, v2.h[0]
2f0a99a8|fmulx v8.4h, v13.4h, v10.h[4]
2f10919a|fmulx v26.4h, v12.4h, v0.h[1]
2f119ad9|fmulx v25.4h, v22.4h, v1.h[5]
2f2993ff|fmulx v31.4h, v31.4h, v9.h[2]
2f2f989a|fmulx v26.4h, v4.4h, v15.h[6]
2f399165|fmulx v5.4h, v11.4h, v9.h[3]
2f379b20|fmulx v0.4h, v25.4h, v7.h[7]
2f04a1b8|none
2f0aa8fe|none
2f1aa062|none
2f11ab12|none
2f2ea389|none
2f26a848|none
2f35a0c6|none
2f32aa59|none
2f0cb077|none
2f08bbdc|none
2f12b2d2|none
2f12b8b7|none
2f22b368|none
2f25b9a5|none
2f3eb248|none
2f3db998|none
2f0dc290|none
2f02ca72|none
2f17c318|none
2f19cbe1|none
2f23c3aa|none
2f23c957|none
2f38c1f6|none
2f36ca9f|none
2f00d324|none
2f04db79|none
2f17d07c|none
2f19db8f|none
2f2fd1f4|none
2f24dadb|none
2f35d1ba|none
2f31d97d|none
2f0be2a6|none
2f08e9ce|none
2f1fe1e4|none
2f1feac0|none
2f27e119|none
2f2ae8cb|none
2f39e2dd|none
2f3debed|none
2f0df102|none
2f06f858|none
2f18f02c|none
2f1ff931|none
2f2cf2b9|none
2f25f8cb|none
2f30f302|none
2f37f8d9|none
2f460372|mla v18.4h, v27.4h, v6.h[0]
2f4d0985|mla v5.4h, v12.4h, v13.h[4]
2f580216|mla v22.4h, v16.4h, v8.h[1]
2f550a95|mla v21.4h, v20.4h, v5.h[5]
2f690034|mla v20.4h, v1.4h, v9.h[2]
2f67099f|mla v31.4h, v12.4h, v7.h[6]
2f7102f0|mla v16.4h, v23.4h, v1.h[3]
2f730bca|mla v10.4h, v30.4h, v3.h[7]
2f481181|none
2f421b04|none
2f5911ea|none
2f5d1ba3|none
2f6a13aa|none
2f601848|none
2f7c11ba|none
2f7f180c|none
2f4b2243|umlal v3.4s, v18.4h, v11.h[0]
2f4e2bcc|umlal v12.4s, v30.4h, v14.h[4]
2f5022d7|umlal v23.4s, v22.4h, v0.h[1]
2f50288f|umlal v15.4s, v4.4h, v0.h[5]
2f6820a7|umlal v7.4s, v5.4h, v8.h[2]
2f68292a|umlal v10.4s, v9.4h, v8.h[6]
2f742057|umlal v23.4s, v2.4h, v4.h[3]
2f732ae4|umlal v4.4s, v23.4h, v3.h[7]
2f4c339c|none
2f413a36|none
2f5c3370|none
2f5938ad|none
2f6632cb|none
2f6139df|none
2f7b31ad|none
2f703a10|none
2f4743d4|mls v20.4h, v30.4h, v7.h[0]
2f4b49ec|mls v12.4h, v15.4h, v11.h[4]
2f5143f5|mls v21.4h, v31.4h, v1.h[1]
2f5e4adc|mls v28.4h, v22.4h, v14.h[5]
2f6c43c3|mls v3.4h, v30.4h, v12.h[2]
2f6e4b3f|mls v31.4h, v25.4h, v14.h[6]
2f7d420a|mls v10.4h, v16.4h, v13.h[3]
2f7b496f|mls v15.4h, v11.4h, v11.h[7]
2f4a52ad|none
2f4d59e6|none
2f5a5022|none
2f5f58a1|none
2f6253fb|none
2f665bc3|none
2f7f500f|none
2f77584f|none
2f4d6329|umlsl v9.4s, v25.4h, v13.h[0]
2f4a6b90|umlsl v16.4s, v28.4h, v10.h[4]
2f526037|umlsl v23.4s, v1.4h, v2.h[1]
2f5a6bde|umlsl v30.4s, v30.4h, v10.h[5]
2f6b628b|umlsl v11.4s, v20.4h, v11.h[2]
2f686905|umlsl v5.4s, v8.4h, v8.h[6]
2f71603a|umlsl v26.4s, v1.4h, v1.h[3]
2f706ac3|umlsl v3.4s, v22.4h, v0.h[7]
2f4370ad|none
2f45790d|none
2f597309|none
2f5b7a88|none
2f687008|none
2f6c78d4|none
2f717383|none
2f72784d|none
2f4c803c|none
2f4689b6|none
2f5680b2|none
2f508805|none
2f6180f9|none
2f648925|none
2f7e83f1|none
2f798ab9|none
2f49924c|none
2f4099f5|none
2f5b91f1|none
2f5a9bd2|none
2f68924c|none
2f639843|none
2f7f93e9|none
2f739b85|none
2f49a266|umull v6.4s, v19.4h, v9.h[0]
2f43a9ca|umull v10.4s, v14.4h, v3.h[4]
2f54a3a8|umull v8.4s, v29.4h, v4.h[1]
2f55ab59|umull v25.4s, v26.4h, v5.h[5]
2f6ea355|umull v21.4s, v26.4h, v14.h[2]
2f62a930|umull v16.4s, v9.4h, v2.h[6]
2f73a0b0|umull v16.4s, v5.4h, v3.h[3]
2f73a82b|umull v11.4s, v1.4h, v3.h[7]
2f44b2f4|none
2f4bb969|none
2f50b1c9|none
2f51b948|none
2f67b085|none
2f60b85a|none
2f77b3e5|none
2f7ab992|none
2f4bc2b8|none
2f48c8d3|none
2f5bc141|none
2f55c942|none
2f69c2f7|none
2f6acb62|none
2f79c2d8|none
2f7dc874|none
2f4cd022|sqrdmlah v2.4h, v1.4h, v12.h[0]
2f49d9d6|sqrdmlah v22.4h, v14.4h, v9.h[4]
2f55d351|sqrdmlah v17.4h, v26.4h, v5.h[1]
2f53da8c|sqrdmlah v12.4h, v20.4h, v3.h[5]
2f6ed197|sqrdmlah v23.4h, v12.4h, v14.h[2]
2f60d8a6|sqrdmlah v6.4h, v5.4h, v0.h[6]
2f78d396|sqrdmlah v22.4h, v28.4h, v8.h[3]
2f70db97|sqrdmlah v23.4h, v28.4h, v0.h[7]
2f4ce399|none
2f41eb9e|none
2f5ee226|none
2f57e92b|none
2f63e019|none
2f61e89a|none
2f73e1b9|none
2f75e82e|none
2f40f0d0|sqrdmlsh v16.4h, v6.4h, v0.h[0]
2f42fa18|sqrdmlsh v24.4h, v16.4h, v2.h[4]
2f5cf258|sqrdmlsh v24.4h, v18.4h, v12.h[1]
2f5afb48|sqrdmlsh v8.4h, v26.4h, v10.h[5]
2f6af291|sqrdmlsh v17.4h, v20.4h, v10.h[2]
2f6bf85c|sqrdmlsh v28.4h, v2.4h, v11.h[6]
2f7df0fb|sqrdmlsh v27.4h, v7.4h, v13.h[3]
2f74fbd1|sqrdmlsh v17.4h, v30.4h, v4.h[7]
2f840034|mla v20.2s, v1.2s, v4.s[0]
2f870bb9|mla v25.2s, v29.2s, v7.s[2]
2f9900f1|mla v17.2s, v7.2s, v25.s[0]
2f9b0a41|mla v1.2s, v18.2s, v27.s[2]
2fa101f9|mla v25.2s, v15.2s, v1.s[1]
2fa30ae2|mla v2.2s, v23.2s, v3.s[3]
2fbe00de|mla v30.2s, v6.2s, v30.s[1]
2fbe09b7|mla v23.2s, v13.2s, v30.s[3]
2f8a1393|none
2f821b38|none
2f9d1088|none
2f9d1959|none
2fa9137d|none
2fa818fb|none
2fb313ea|none
2fba1811|none
2f812046|umlal v6.2d, v2.2s, v1.s[0]
2f8c28ca|umlal v10.2d, v6.2s, v12.s[2]
2f9522bd|umlal v29.2d, v21.2s, v21.s[0]
2f942b78|umlal v24.2d, v27.2s, v20.s[2]
2fad2142|umlal v2.2d, v10.2s, v13.s[1]
2fa72b82|umlal v2.2d, v28.2s, v7.s[3]
2fbf215e|umlal v30.2d, v10.2s, v31.s[1]
2fb22946|umlal v6.2d, v10.2s, v18.s[3]
2f8d3363|none
2f873938|none
2f9a30e2|none
2f9638eb|none
2fae309c|none
2fae388d|none
2fbd33d2|none
2fbc3bdf|none
2f824381|mls v1.2s, v28.2s, v2.s[0]
2f894904|mls v4.2s, v8.2s, v9.s[2]
2f934313|mls v19.2s, v24.2s, v19.s[0]
2f9e481e|mls v30.2s, v0.2s, v30.s[2]
2fa54146|mls v6.2s, v10.2s, v5.s[1]
2fa54bba|mls v26.2s, v29.2s, v5.s[3]
2fb3408a|mls v10.2s, v4.2s, v19.s[1]
2fbf4b5b|mls v27.2s, v26.2s, v31.s[3]
2f8a5372|none
2f89599e|none
2f9850d2|none
2f955aff|none
2fae504e|none
2fa35a67|none
2fb750d6|none
2fb4592a|none
2f86622c|umlsl v12.2d, v17.2s, v6.s[0]
2f806ae0|umlsl v0.2d, v23.2s, v0.s[2]
2f9e6124|umlsl v4.2d, v9.2s, v30.s[0]
2f976997|umlsl v23.2d, v12.2s, v23.s[2]
2fa762cd|umlsl v13.2d, v22.2s, v7.s[1]
2faa6a05|umlsl v5.2d, v16.2s, v10.s[3]
2fb760ef|umlsl v15.2d, v7.2s, v23.s[1]
2fbc6a61|umlsl v1.2d, v19.2s, v28.s[3]
2f8b730c|none
2f8c79d5|none
2f9c70be|none
2f90793f|none
2faa7345|none
2fab7ada|none
2fbd71ce|none
2fbd7aad|none
2f838163|none
2f898baf|none
2f948352|none
2f968bf6|none
2fa0807b|none
2fa78a60|none
2fbc83a6|none
2fbc89b5|none
2f8a9248|fmulx v8.2s, v18.2s, v10.s[0]
2f8198c0|fmulx v0.2s, v6.2s, v1.s[2]
2f9093f4|fmulx v20.2s, v31.2s, v16.s[0]
2f9999ad|fmulx v13.2s, v13.2s, v25.s[2]
2faf919c|fmulx v28.2s, v12.2s, v15.s[1]
2fa49aed|fmulx v13.2s, v23.2s, v4.s[3]
2fb993ec|fmulx v12.2s, v31.2s, v25.s[1]
2fb69884|fmulx v4.2s, v4.2s, v22.s[3]
2f83a01f|umull v31.2d, v0.2s, v3.s[0]
2f8fab3d|umull v29.2d, v25.2s, v15.s[2]
2f9ca243|umull v3.2d, v18.2s, v28.s[0]
2f9aab0f|umull v15.2d, v24.2s, v26.s[2]
2faea3ea|umull v10.2d, v31.2s, v14.s[1]
2faaaa8a|umull v10.2d, v20.2s, v10.s[3]
2fbca2fb|umull v27.2d, v23.2s, v28.s[1]
2fbaa8c3|umull v3.2d, v6.2s, v26.s[3]
2f8bb070|none
2f8bbafa|none
2f92b2c0|none
2f97bb16|none
2fa7b15e|none
2fa9b867|none
2fb2b1c0|none
2fb3bb94|none
2f8ac33a|none
2f84c8ee|none
2f9dc218|none
2f9ec856|none
2fa4c18f|none
2fa2cace|none
2fb9c2da|none
2fb5cb13|none
2f87d3c1|sqrdmlah v1.2s, v30.2s, v7.s[0]
2f81dae9|sqrdmlah v9.2s, v23.2s, v1.s[2]
2f9bd1f1|sqrdmlah v17.2s, v15.2s, v27.s[0]
2f90d962|sqrdmlah v2.2s, v11.2s, v16.s[2]
2fa2d3fa|sqrdmlah v26.2s, v31.2s, v2.s[1]
2fa4da58|sqrdmlah v24.2s, v18.2s, v4.s[3]
2fb7d32b|sqrdmlah v11.2s, v25.2s, v23.s[1]
2fb6db17|sqrdmlah v23.2s, v24.2s, v22.s[3]
2f86e022|udot v2.2s, v1.8b, v6.4b[0]
2f87e9cc|udot v12.2s, v14.8b, v7.4b[2]
2f9ae172|udot v18.2s, v11.8b, v26.4b[0]
2f99eaeb|udot v11.2s, v23.8b, v25.4b[2]
2fa8e082|udot v2.2s, v4.8b, v8.4b[1]
2fa0e903|udot v3.2s, v8.8b, v0.4b[3]
2fb8e151|udot v17.2s, v10.8b, v24.4b[1]
2fbbebfc|udot v28.2s, v31.8b, v27.4b[3]
2f87f021|sqrdmlsh v1.2s, v1.2s, v7.s[0]
2f8efb28|sqrdmlsh v8.2s, v25.2s, v14.s[2]
2f93f23a|sqrdmlsh v26.2s, v17.2s, v19.s[0]
2f95f942|sqrdmlsh v2.2s, v10.2s, v21.s[2]
2fa1f1fa|sqrdmlsh v26.2s, v15.2s, v1.s[1]
2faff9ce|sqrdmlsh v14.2s, v14.2s, v15.s[3]
2fb8f37a|sqrdmlsh v26.2s, v27.2s, v24.s[1]
2fb1f8a1|sqrdmlsh v1.2s, v5.2s, v17.s[3]
2fcd029a|none
2fc20886|none
2fd4021e|none
2fdb0ba7|none
2fe602d0|none
2fec09df|none
2ff70164|none
2ffd0837|none
2fca13ac|none
2fc21bee|none
2fde1373|none
2fdb1b70|none
2fe511dd|none
2fe219c3|none
2ff01211|none
2ffd1b63|none
2fc721ca|none
2fc92905|none
2fde2019|none
2fdc2849|none
2fe721fb|none
2fef2956|none
2fff20a0|none
2fff2a3d|none
2fc932a7|none
2fce3b89|none
2fdb32b5|none
2fde39e1|none
2fe2311b|none
2fe3391b|none
2ff93246|none
2ff839ff|none
2fc04038|none
2fcc4bef|none
2fd64101|none
2fd348db|none
2fe74180|none
2fe749fa|none
2ff1426f|none
2ff548c6|none
2fc15295|none
2fc659d3|none
2fde50df|none
2fd759df|none
2fe450c4|none
2fe95840|none
2ff0526b|none
2ff55b7e|none
2fcf62fb|none
2fc568b0|none
2fda6363|none
2fd36b3f|none
2fe16256|none
2fe26b05|none
2ff86365|none
2ff66a70|none
2fca7298|none
2fc479af|none
2fdc737e|none
2fd178a4|none
2fe67019|none
2fe27b22|none
2ff672b4|none
2ff97b0f|none
2fcd810b|none
2fc28bdc|none
2fde8196|none
2fd38ad1|none
2fe88158|none
2fea8a9e|none
2ffa837f|none
2ffe884e|none
2fcd90f0|none
2fcd981f|none
2fd193f8|none
2fda987b|none
2fe393a1|none
2fe29aae|none
2ff29065|none
2ff69bb0|none
2fcca2d0|none
2fc3a85f|none
2fd3a333|none
2fd4ab54|none
2feba295|none
2fe0a81e|none
2ffda27d|none
2fffa801|none
2fc7b06a|none
2fc3b9fe|none
2fd6b045|none
2fd7ba94|none
2fe9b100|none
2fe2bb65|none
2ff0b0b9|none
2ff5b92e|none
2fcbc046|none
2fcec990|none
2fd1c08a|none
2fd9caa3|none
2fe0c272|none
2fe6cb17|none
2ff7c101|none
2fffc911|none
2fc5d295|none
2fc2d818|none
2fd6d124|none
2fd6db7f|none
2fedd140|none
2fe7d8b7|none
2ff2d1da|none
2ff3d874|none
2fc2e318|none
2fc8e979|none
2fdfe27c|none
2fd4ebd3|none
2fe8e2a0|none
2feeeaa2|none
2ff2e023|none
2ff1eb8a|none
2fcef02a|none
2fc7f9cd|none
2fd8f125|none
2fd4f90e|none
2fe1f2f7|none
2febfa1d|none
2ff4f353|none
2ff6fb0a|none
4f090198|none
4f0d09e9|none
4f170009|none
4f1709f9|none
4f2201fd|none
4f240a0c|none
4f36036f|none
4f3608d4|none
4f031131|fmla v17.8h, v9.8h, v3.h[0]
4f0c1986|fmla v6.8h, v12.8h, v12.h[4]
4f1213e6|fmla v6.8h, v31.8h, v2.h[1]
4f161b0c|fmla v12.8h, v24.8h, v6.h[5]
4f2810e4|fmla v4.8h, v7.8h, v8.h[2]
4f221877|fmla v23.8h, v3.8h, v2.h[6]
4f341039|fmla v25.8h, v1.8h, v4.h[3]
4f3519fe|fmla v30.8h, v15.8h, v5.h[7]
4f0b228a|none
4f0429a5|none
4f1921fe|none
4f1f2a06|none
4f2e22b8|none
4f272aec|none
4f3e226d|none
4f302976|none
4f0a31f1|none
4f0e3b39|none
4f1e335e|none
4f1238cd|none
4f2632aa|none
4f21397d|none
4f3f31c2|none
4f393b5e|none
4f084323|none
4f024aa6|none
4f1f411b|none
4f1148b0|none
4f29410a|none
4f224b91|none
4f3f4125|none
4f37485b|none
4f0851c4|fmls v4.8h, v14.8h, v8.h[0]
4f045802|fmls v2.8h, v0.8h, v4.h[4]
4f1a539e|fmls v30.8h, v28.8h, v10.h[1]
4f1158c1|fmls v1.8h, v6.8h, v1.h[5]
4f2a533a|fmls v26.8h, v25.8h, v10.h[2]
4f245894|fmls v20.8h, v4.8h, v4.h[6]
4f3151f3|fmls v19.8h, v15.8h, v1.h[3]
4f3f5ba8|fmls v8.8h, v29.8h, v15.h[7]
4f0560bf|none
4f096acc|none
4f18608c|none
4f1a6bc2|none
4f2261fe|none
4f2c695b|none
4f30635c|none
4f376ba4|none
4f0d70d8|none
4f0d789d|none
4f12714d|none
4f157b3a|none
4f2073e8|none
4f29792d|none
4f3a73b1|none
4f3779d4|none
4f018131|none
4f0f8973|none
4f15833b|none
4f168917|none
4f2e81e4|none
4f2a88d6|none
4f388251|none
4f378b9f|none
4f0e91c7|fmul v7.8h, v14.8h, v14.h[0]
4f0e987c|fmul v28.8h, v3.8h, v14.h[4]
4f119015|fmul v21.8h, v0.8h, v1.h[1]
4f179b54|fmul v20.8h, v26.8h, v7.h[5]
4f259021|fmul v1.8h, v1.8h, v5.h[2]
4f269abd|fmul v29.8h, v21.8h, v6.h[6]
4f319172|fmul v18.8h, v11.8h, v1.h[3]
4f3999df|fmul v31.8h, v14.8h, v9.h[7]
4f01a05b|none
4f0daa25|none
4f1ca1aa|none
4f1faaac|none
4f2fa0bb|none
4f2cab62|none
4f39a146|none
4f3daaa9|none
4f0cb02b|none
4f01b841|none
4f1ab1ee|none
4f1db90b|none
4f2db09d|none
4f2db87f|none
4f3bb24c|none
4f3ab950|none
4f0cc2fa|none
4f0fcbcf|none
4f15c3ec|none
4f1fc8c8|none
4f2ec24b|none
4f21cb8a|none
4f3dc170|none
4f3bcb93|none
4f09d15f|none
4f0fdad5|none
4f1ed16f|none
4f12d946|none
4f2cd0bd|none
4f29dbc5|none
4f38d3da|none
4f39d8f4|none
4f07e2ce|none
4f03e8d8|none
4f14e0fc|none
4f1ee9ec|none
4f2ae2fe|none
4f20ea39|none
4f33e048|none
4f34ebcc|none
4f07f054|none
4f02fb50|none
4f17f31b|none
4f13fa34|none
4f2af212|none
4f22fbea|none
4f3ef149|none
4f32f9ee|none
4f4302f2|none
4f4808ae|none
4f5b00da|none
4f510972|none
4f6b01f5|none
4f610879|none
4f7c0215|none
4f7d0a32|none
4f4c1271|none
4f4218de|none
4f5a10ca|none
4f5b190f|none
4f6512da|none
4f661bbd|none
4f70115d|none
4f751a1a|none
4f4f2392|smlal2 v18.4s, v28.8h, v15.h[0]
4f442872|smlal2 v18.4s, v3.8h, v4.h[4]
4f5a21cd|smlal2 v13.4s, v14.8h, v10.h[1]
4f532824|smlal2 v4.4s, v1.8h, v3.h[5]
4f642089|smlal2 v9.4s, v4.8h, v4.h[2]
4f632956|smlal2 v22.4s, v10.8h, v3.h[6]
4f7221cb|smlal2 v11.4s, v14.8h, v2.h[3]
4f7b2aab|smlal2 v11.4s, v21.8h, v11.h[7]
4f473325|sqdmlal2 v5.4s, v25.8h, v7.h[0]
4f41382b|sqdmlal2 v11.4s, v1.8h, v1.h[4]
4f56312e|sqdmlal2 v14.4s, v9.8h, v6.h[1]
4f57397d|sqdmlal2 v29.4s, v11.8h, v7.h[5]
4f693385|sqdmlal2 v5.4s, v28.8h, v9.h[2]
4f6d3a98|sqdmlal2 v24.4s, v20.8h, v13.h[6]
4f753383|sqdmlal2 v3.4s, v28.8h, v5.h[3]
4f773aaf|sqdmlal2 v15.4s, v21.8h, v7.h[7]
4f414061|none
4f4c4a7c|none
4f584389|none
4f5549ed|none
4f6e42bf|none
4f6e4b01|none
4f7d432a|none
4f794b43|none
4f4b50eb|none
4f445a94|none
4f56529a|none
4f505b77|none
4f685042|none
4f605bd2|none
4f7c5309|none
4f76595c|none
4f41630a|smlsl2 v10.4s, v24.8h, v1.h[0]
4f4a68b5|smlsl2 v21.4s, v5.8h, v10.h[4]
4f536218|smlsl2 v24.4s, v16.8h, v3.h[1]
4f5669ae|smlsl2 v14.4s, v13.8h, v6.h[5]
4f65608f|smlsl2 v15.4s, v4.8h, v5.h[2]
4f6e6be8|smlsl2 v8.4s, v31.8h, v14.h[6]
4f736333|smlsl2 v19.4s, v25.8h, v3.h[3]
4f7b68bf|smlsl2 v31.4s, v5.8h, v11.h[7]
4f477356|sqdmlsl2 v22.4s, v26.8h, v7.h[0]
4f487995|sqdmlsl2 v21.4s, v12.8h, v8.h[4]
4f5071c5|sqdmlsl2 v5.4s, v14.8h, v0.h[1]
4f547882|sqdmlsl2 v2.4s, v4.8h, v4.h[5]
4f6c7064|sqdmlsl2 v4.4s, v3.8h, v12.h[2]
4f6a7805|sqdmlsl2 v5.4s, v0.8h, v10.h[6]
4f76704d|sqdmlsl2 v13.4s, v2.8h, v6.h[3]
4f707aeb|sqdmlsl2 v11.4s, v23.8h, v0.h[7]
4f4b8275|mul v21.8h, v19.8h, v11.h[0]
4f418a0d|mul v13.8h, v16.8h, v1.h[4]
4f568285|mul v5.8h, v20.8h, v6.h[1]
4f57891c|mul v28.8h, v8.8h, v7.h[5]
4f6182d5|mul v21.8h, v22.8h, v1.h[2]
4f688b45|mul v5.8h, v26.8h, v8.h[6]
4f70809e|mul v30.8h, v4.8h, v0.h[3]
4f718811|mul v17.8h, v0.8h, v1.h[7]
4f4c91ba|none
4f499bb5|none
4f529030|none
4f589b81|none
4f66928e|none
4f65988d|none
4f7890f2|none
4f7b9bd8|none
4f4fa076|smull2 v22.4s, v3.8h, v15.h[0]
4f4aaba4|smull2 v4.4s, v29.8h, v10.h[4]
4f5aa07a|smull2 v26.4s, v3.8h, v10.h[1]
4f53a914|smull2 v20.4s, v8.8h, v3.h[5]
4f64a21c|smull2 v28.4s, v16.8h, v4.h[2]
4f62aab0|smull2 v16.4s, v21.8h, v2.h[6]
4f7aa222|smull2 v2.4s, v17.8h, v10.h[3]
4f78a8bc|smull2 v28.4s, v5.8h, v8.h[7]
4f4bb0e8|sqdmull2 v8.4s, v7.8h, v11.h[0]
4f45ba7f|sqdmull2 v31.4s, v19.8h, v5.h[4]
4f5eb328|sqdmull2 v8.4s, v25.8h, v14.h[1]
4f5fb892|sqdmull2 v18.4s, v4.8h, v15.h[5]
4f6bb2aa|sqdmull2 v10.4s, v21.8h, v11.h[2]
4f61bacf|sqdmull2 v15.4s, v22.8h, v1.h[6]
4f7cb234|sqdmull2 v20.4s, v17.8h, v12.h[3]
4f78b935|sqdmull2 v21.4s, v9.8h, v8.h[7]
4f4cc38b|sqdmulh v11.8h, v28.8h, v12.h[0]
4f42cbe4|sqdmulh v4.8h, v31.8h, v2.h[4]
4f56c26c|sqdmulh v12.8h, v19.8h, v6.h[1]
4f5ccad2|sqdmulh v18.8h, v22.8h, v12.h[5]
4f6cc37b|sqdmulh v27.8h, v27.8h, v12.h[2]
4f6cc805|sqdmulh v5.8h, v0.8h, v12.h[6]
4f72c167|sqdmulh v7.8h, v11.8h, v2.h[3]
4f74cb04|sqdmulh v4.8h, v24.8h, v4.h[7]
4f40d0ac|sqrdmulh v12.8h, v5.8h, v0.h[0]
4f45da3f|sqrdmulh v31.8h, v17.8h, v5.h[4]
4f5ad37f|sqrdmulh v31.8h, v27.8h, v10.h[1]
4f5cdb75|sqrdmulh v21.8h, v27.8h, v12.h[5]
4f66d3e1|sqrdmulh v1.8h, v31.8h, v6.h[2]
4f6bd89b|sqrdmulh v27.8h, v4.8h, v11.h[6]
4f7ed28e|sqrdmulh v14.8h, v20.8h, v14.h[3]
4f79d825|sqrdmulh v5.8h, v1.8h, v9.h[7]
4f4ae2ce|none
4f4ceb86|none
4f59e13f|none
4f5beab3|none
4f60e14c|none
4f63e9a6|none
4f7be2fe|none
4f7fe9c0|none
4f44f3e4|none
4f43f942|none
4f5ef302|none
4f54fa5b|none
4f65f1cf|none
4f63f954|none
4f78f10b|none
4f75f8f9|none
4f88029d|none
4f8e0b8f|none
4f970126|none
4f9e0b16|none
4fa10090|none
4fa30b9f|none
4fbb0069|none
4fb10a46|none
4f8911b7|fmla v23.4s, v13.4s, v9.s[0]
4f8a199d|fmla v29.4s, v12.4s, v10.s[2]
4f9d11b2|fmla v18.4s, v13.4s, v29.s[0]
4f941b5f|fmla v31.4s, v26.4s, v20.s[2]
4fab12a8|fmla v8.4s, v21.4s, v11.s[1]
4fab181a|fmla v26.4s, v0.4s, v11.s[3]
4fba134d|fmla v13.4s, v26.4s, v26.s[1]
4fb71877|fmla v23.4s, v3.4s, v23.s[3]
4f8b215d|smlal2 v29.2d, v10.4s, v11.s[0]
4f8f299d|smlal2 v29.2d, v12.4s, v15.s[2]
4f94222a|smlal2 v10.2d, v17.4s, v20.s[0]
4f9829e9|smlal2 v9.2d, v15.4s, v24.s[2]
4fa921cc|smlal2 v12.2d, v14.4s, v9.s[1]
4fae2b17|smlal2 v23.2d, v24.4s, v14.s[3]
4fbc202b|smlal2 v11.2d, v1.4s, v28.s[1]
4fb72845|smlal2 v5.2d, v2.4s, v23.s[3]
4f8f3335|sqdmlal2 v21.2d, v25.4s, v15.s[0]
4f843b11|sqdmlal2 v17.2d, v24.4s, v4.s[2]
4f9a30c4|sqdmlal2 v4.2d, v6.4s, v26.s[0]
4f983bdc|sqdmlal2 v28.2d, v30.4s, v24.s[2]
4fa93308|sqdmlal2 v8.2d, v24.4s, v9.s[1]
4fa93971|sqdmlal2 v17.2d, v11.4s, v9.s[3]
4fb131b4|sqdmlal2 v20.2d, v13.4s, v17.s[1]
4fb03b67|sqdmlal2 v7.2d, v27.4s, v16.s[3]
4f88411e|none
4f8f498b|none
4f9e409a|none
4f914bb9|none
4faf435e|none
4fa04954|none
4fbf4329|none
4fbb4b95|none
4f8c536a|fmls v10.4s, v27.4s, v12.s[0]
4f8f5ae4|fmls v4.4s, v23.4s, v15.s[2]
4f9e52d7|fmls v23.4s, v22.4s, v30.s[0]
4f9b5b51|fmls v17.4s, v26.4s, v27.s[2]
4fa45252|fmls v18.4s, v18.4s, v4.s[1]
4fa25831|fmls v17.4s, v1.4s, v2.s[3]
4fb251ea|fmls v10.4s, v15.4s, v18.s[1]
4fb25869|fmls v9.4s, v3.4s, v18.s[3]
4f8463fc|smlsl2 v28.2d, v31.4s, v4.s[0]
4f816a3c|smlsl2 v28.2d, v17.4s, v1.s[2]
4f966004|smlsl2 v4.2d, v0.4s, v22.s[0]
4f9d6b3d|smlsl2 v29.2d, v25.4s, v29.s[2]
4faa634b|smlsl2 v11.2d, v26.4s, v10.s[1]
4fab6a02|smlsl2 v2.2d, v16.4s, v11.s[3]
4fb06213|smlsl2 v19.2d, v16.4s, v16.s[1]
4fb66900|smlsl2 v0.2d, v8.4s, v22.s[3]
4f8373d0|sqdmlsl2 v16.2d, v30.4s, v3.s[0]
4f877b61|sqdmlsl2 v1.2d, v27.4s, v7.s[2]
4f93719e|sqdmlsl2 v30.2d, v12.4s, v19.s[0]
4f9079af|sqdmlsl2 v15.2d, v13.4s, v16.s[2]
4fae70a9|sqdmlsl2 v9.2d, v5.4s, v14.s[1]
4fae78cd|sqdmlsl2 v13.2d, v6.4s, v14.s[3]
4fb972c0|sqdmlsl2 v0.2d, v22.4s, v25.s[1]
4fb67955|sqdmlsl2 v21.2d, v10.4s, v22.s[3]
4f84837e|mul v30.4s, v27.4s, v4.s[0]
4f818aa5|mul v5.4s, v21.4s, v1.s[2]
4f9e83f2|mul v18.4s, v31.4s, v30.s[0]
4f958bec|mul v12.4s, v31.4s, v21.s[2]
4fa6806d|mul v13.4s, v3.4s, v6.s[1]
4fac89fc|mul v28.4s, v15.4s, v12.s[3]
4fbb8149|mul v9.4s, v10.4s, v27.s[1]
4fbe8b2f|mul v15.4s, v25.4s, v30.s[3]
4f8c914c|fmul v12.4s, v10.4s, v12.s[0]
4f8b98c1|fmul v1.4s, v6.4s, v11.s[2]
4f919118|fmul v24.4s, v8.4s, v17.s[0]
4f999a80|fmul v0.4s, v20.4s, v25.s[2]
4fac9024|fmul v4.4s, v1.4s, v12.s[1]
4fa198c8|fmul v8.4s, v6.4s, v1.s[3]
4fb793e9|fmul v9.4s, v31.4s, v23.s[1]
4fb09b06|fmul v6.4s, v24.4s, v16.s[3]
4f86a2d1|smull2 v17.2d, v22.4s, v6.s[0]
4f8aaa3c|smull2 v28.2d, v17.4s, v10.s[2]
4f93a19c|smull2 v28.2d, v12.4s, v19.s[0]
4f94aa98|smull2 v24.2d, v20.4s, v20.s[2]
4fafa046|smull2 v6.2d, v2.4s, v15.s[1]
4fa9a976|smull2 v22.2d, v11.4s, v9.s[3]
4fb2a164|smull2 v4.2d, v11.4s, v18.s[1]
4fb9aaf3|smull2 v19.2d, v23.4s, v25.s[3]
4f87b2fa|sqdmull2 v26.2d, v23.4s, v7.s[0]
4f85ba67|sqdmull2 v7.2d, v19.4s, v5.s[2]
4f99b087|sqdmull2 v7.2d, v4.4s, v25.s[0]
4f9db953|sqdmull2 v19.2d, v10.4s, v29.s[2]
4fa2b0a5|sqdmull2 v5.2d, v5.4s, v2.s[1]
4facbb9c|sqdmull2 v28.2d, v28.4s, v12.s[3]
4fbfb198|sqdmull2 v24.2d, v12.4s, v31.s[1]
4fb7bbcf|sqdmull2 v15.2d, v30.4s, v23.s[3]
4f86c035|sqdmulh v21.4s, v1.4s, v6.s[0]
4f8cc8ca|sqdmulh v10.4s, v6.4s, v12.s[2]
4f95c181|sqdmulh v1.4s, v12.4s, v21.s[0]
4f9dcb4b|sqdmulh v11.4s, v26.4s, v29.s[2]
4fa0c376|sqdmulh v22.4s, v27.4s, v0.s[1]
4fafc84e|sqdmulh v14.4s, v2.4s, v15.s[3]
4fbbc25b|sqdmulh v27.4s, v18.4s, v27.s[1]
4fb4c8dd|sqdmulh v29.4s, v6.4s, v20.s[3]
4f8fd3eb|sqrdmulh v11.4s, v31.4s, v15.s[0]
4f8fd808|sqrdmulh v8.4s, v0.4s, v15.s[2]
4f9dd3eb|sqrdmulh v11.4s, v31.4s, v29.s[0]
4f91da1d|sqrdmulh v29.4s, v16.4s, v17.s[2]
4fa4d131|sqrdmulh v17.4s, v9.4s, v4.s[1]
4fa2d9f9|sqrdmulh v25.4s, v15.4s, v2.s[3]
4fb2d0aa|sqrdmulh v10.4s, v5.4s, v18.s[1]
4fbddb5e|sqrdmulh v30.4s, v26.4s, v29.s[3]
4f8be3e1|sdot v1.4s, v31.16b, v11.4b[0]
4f85eb44|sdot v4.4s, v26.16b, v5.4b[2]
4f99e304|sdot v4.4s, v24.16b, v25.4b[0]
4f9de857|sdot v23.4s, v2.16b, v29.4b[2]
4fa2e1be|sdot v30.4s, v13.16b, v2.4b[1]
4fa7e86f|sdot v15.4s, v3.16b, v7.4b[3]
4fb8e122|sdot v2.4s, v9.16b, v24.4b[1]
4fb8e93c|sdot v28.4s, v9.16b, v24.4b[3]
4f8ff1b2|none
4f81fab9|none
4f9ef349|none
4f91f95a|none
4faaf3ce|none
4fa1f95f|none
4fb4f254|none
4fb0fb4e|none
4fce039a|none
4fc60a2c|none
4fdf0209|none
4fdc0b56|none
4fe702ce|none
4fe70b87|none
4ff9002d|none
4ffc0969|none
4fc512e6|fmla v6.2d, v23.2d, v5.d[0]
4fc018ee|fmla v14.2d, v7.2d, v0.d[1]
4fdf12ed|fmla v13.2d, v23.2d, v31.d[0]
4fd3191e|fmla v30.2d, v8.2d, v19.d[1]
4fed1351|none
4fe81aa0|none
4fff1399|none
4ffb1963|none
4fcf2322|none
4fc62a9f|none
4fd02145|none
4fdf2aae|none
4fe921ac|none
4fef2820|none
4ff523a5|none
4ff52b8c|none
4fca3063|none
4fc03972|none
4fd132fb|none
4fd63840|none
4fec325d|none
4fe03bb3|none
4ffc30aa|none
4ff539ac|none
4fca4320|none
4fca482f|none
4fde4384|none
4fd84a6d|none
4fea403a|none
4feb4893|none
4fff40d9|none
4ff848f7|none
4fc650aa|fmls v10.2d, v5.2d, v6.d[0]
4fc45b21|fmls v1.2d, v25.2d, v4.d[1]
4fd25331|fmls v17.2d, v25.2d, v18.d[0]
4fde5859|fmls v25.2d, v2.2d, v30.d[1]
4fe0523b|none
4fe55ab3|none
4ff252ed|none
4ff85aff|none
4fcc60f5|none
4fcd6a15|none
4fdc61dc|none
4fde6b40|none
4fe7609f|none
4fef6b57|none
4ffa61bf|none
4ff66b8b|none
4fcc71e6|none
4fcb78b7|none
4fd3726d|none
4fd07baa|none
4fe77180|none
4fe37b81|none
4ff27026|none
4ffe79c0|none
4fc882f1|none
4fc58adc|none
4fd080d6|none
4fd088a3|none
4fe3805b|none
4fe388c7|none
4ff4805c|none
4ffa8b7d|none
4fce9108|fmul v8.2d, v8.2d, v14.d[0]
4fcd9b2a|fmul v10.2d, v25.2d, v13.d[1]
4fd79308|fmul v8.2d, v24.2d, v23.d[0]
4fd1996d|fmul v13.2d, v11.2d, v17.d[1]
4fe59346|none
4fea9a03|none
4ffe91f0|none
4ffd9b6d|none
4fc3a062|none
4fc7aae1|none
4fd6a254|none
4fd0ab09|none
4fe9a1b9|none
4fe7aa9a|none
4ff7a31b|none
4ff2a997|none
4fc6b3e1|none
4fc7b8c8|none
4fdeb072|none
4fd3bbb0|none
4fe4b1ba|none
4febb948|none
4ff1b304|none
4ff9bb7f|none
4fcbc2db|none
4fcbc895|none
4fdec3bd|none
4fd1c864|none
4fefc245|none
4fe7c840|none
4ff4c05d|none
4ff0cac1|none
4fccd150|none
4fc4d861|none
4fd6d392|none
4fded9b2|none
4fe8d157|none
4fe4db84|none
4ffed190|none
4ff6da21|none
4fcee049|none
4fc4eb60|none
4fd7e068|none
4fdce928|none
4fe4e339|none
4fe3ebc7|none
4ff4e082|none
4ff1e831|none
4fcaf3fc|none
4fcbf814|none
4fdaf2ef|none
4fd9f813|none
4fe9f093|none
4fe4fb01|none
4ff8f159|none
4ff7fbbd|none
6f0f0309|none
6f0f0828|none
6f1300fe|none
6f1f09d1|none
6f2300d0|none
6f2b083a|none
6f320114|none
6f3b097e|none
6f0710cf|none
6f06190a|none
6f1e127e|none
6f1f1aca|none
6f2a1254|none
6f211874|none
6f3d102a|none
6f30180c|none
6f092072|none
6f0029d4|none
6f1a2179|none
6f1d2808|none
6f2d2125|none
6f212aee|none
6f3621f6|none
6f34284b|none
6f05333b|none
6f0f3b88|none
6f163076|none
6f1a3966|none
6f26305f|none
6f233a54|none
6f30312c|none
6f323a2f|none
6f094010|none
6f064bc8|none
6f1c408d|none
6f1f4838|none
6f294277|none
6f2849fc|none
6f3e41c9|none
6f3448c2|none
6f0a5043|none
6f0958d3|none
6f1851d3|none
6f115973|none
6f2a5229|none
6f295aa4|none
6f3a5049|none
6f365904|none
6f0a612c|none
6f0b6a82|none
6f1760c1|none
6f1f6a7c|none
6f286307|none
6f2b6905|none
6f38624b|none
6f37697f|none
6f0b70f7|none
6f007b4e|none
6f137260|none
6f1c79c4|none
6f277115|none
6f287bfe|none
6f367047|none
6f347a7f|none
6f0e8061|none
6f0889e7|none
6f1f8216|none
6f128887|none
6f2282f8|none
6f278b10|none
6f328098|none
6f3789e0|none
6f0f925d|fmulx v29.8h, v18.8h, v15.h[0]
6f009b38|fmulx v24.8h, v25.8h, v0.h[4]
6f1f91a5|fmulx v5.8h, v13.8h, v15.h[1]
6f129a01|fmulx v1.8h, v16.8h, v2.h[5]
6f259161|fmulx v1.8h, v11.8h, v5.h[2]
6f2899cd|fmulx v13.8h, v14.8h, v8.h[6]
6f3c92ae|fmulx v14.8h, v21.8h, v12.h[3]
6f3c980d|fmulx v13.8h, v0.8h, v12.h[7]
6f02a05a|none
6f0aa881|none
6f1da22a|none
6f10aad1|none
6f27a17e|none
6f2ba887|none
6f35a380|none
6f32aa34|none
6f03b18f|none
6f06bba7|none
6f14b2a6|none
6f18b809|none
6f20b075|none
6f22bb9a|none
6f35b0be|none
6f3abaf5|none
6f07c35a|none
6f0ac994|none
6f12c3cf|none
6f17cb13|none
6f23c004|none
6f20cbda|none
6f37c0b4|none
6f38c9aa|none
6f09d1d0|none
6f06d9b5|none
6f1ed171|none
6f1bd84a|none
6f2cd106|none
6f22db88|none
6f3fd137|none
6f30da38|none
6f00e00b|none
6f08e895|none
6f12e3f7|none
6f1ee97c|none
6f2de1dd|none
6f2eebe6|none
6f36e182|none
6f37eaef|none
6f0bf098|none
6f0af86f|none
6f15f292|none
6f1efa51|none
6f2af00e|none
6f20f9d8|none
6f31f111|none
6f3efb66|none
6f4b02bd|mla v29.8h, v21.8h, v11.h[0]
6f430b1f|mla v31.8h, v24.8h, v3.h[4]
6f58030d|mla v13.8h, v24.8h, v8.h[1]
6f5b0aae|mla v14.8h, v21.8h, v11.h[5]
6f67007a|mla v26.8h, v3.8h, v7.h[2]
6f6f08c4|mla v4.8h, v6.8h, v15.h[6]
6f7c03db|mla v27.8h, v30.8h, v12.h[3]
6f7f0825|mla v5.8h, v1.8h, v15.h[7]
6f44103c|none
6f471892|none
6f5a11ed|none
6f5319ee|none
6f6112de|none
6f621ac1|none
6f721193|none
6f7718b8|none
6f4721a6|umlal2 v6.4s, v13.8h, v7.h[0]
6f41285f|umlal2 v31.4s, v2.8h, v1.h[4]
6f572373|umlal2 v19.4s, v27.8h, v7.h[1]
6f572886|umlal2 v6.4s, v4.8h, v7.h[5]
6f692356|umlal2 v22.4s, v26.8h, v9.h[2]
6f6c284f|umlal2 v15.4s, v2.8h, v12.h[6]
6f7f212e|umlal2 v14.4s, v9.8h, v15.h[3]
6f712b37|umlal2 v23.4s, v25.8h, v1.h[7]
6f4633f2|none
6f483988|none
6f5f3085|none
6f533a56|none
6f6e3165|none
6f6f3b6c|none
6f7532ba|none
6f733a9f|none
6f4e40b5|mls v21.8h, v5.8h, v14.h[0]
6f414b37|mls v23.8h, v25.8h, v1.h[4]
6f5942c0|mls v0.8h, v22.8h, v9.h[1]
6f524aa6|mls v6.8h, v21.8h, v2.h[5]
6f62428a|mls v10.8h, v20.8h, v2.h[2]
6f634850|mls v16.8h, v2.8h, v3.h[6]
6f7c4092|mls v18.8h, v4.8h, v12.h[3]
6f7f4bb6|mls v22.8h, v29.8h, v15.h[7]
6f445093|none
6f415822|none
6f5452b4|none
6f575874|none
6f6b5067|none
6f6d5bcf|none
6f705188|none
6f765936|none
6f4863f1|umlsl2 v17.4s, v31.8h, v8.h[0]
6f4f68d6|umlsl2 v22.4s, v6.8h, v15.h[4]
6f5760c5|umlsl2 v5.4s, v6.8h, v7.h[1]
6f5a6849|umlsl2 v9.4s, v2.8h, v10.h[5]
6f61600a|umlsl2 v10.4s, v0.8h, v1.h[2]
6f656b49|umlsl2 v9.4s, v26.8h, v5.h[6]
6f796015|umlsl2 v21.4s, v0.8h, v9.h[3]
6f766a70|umlsl2 v16.4s, v19.8h, v6.h[7]
6f4b73c1|none
6f4f78dc|none
6f55710c|none
6f5c7a4f|none
6f6170d3|none
6f6e7930|none
6f7173ca|none
6f7879c3|none
6f478148|none
6f4b890e|none
6f5d80d8|none
6f588a9a|none
6f6f83ec|none
6f6489c5|none
6f7f81d9|none
6f76886f|none
6f4b92dc|none
6f4e99d4|none
6f5e9071|none
6f529b88|none
6f6c92c2|none
6f6899ed|none
6f719252|none
6f7b9b4e|none
6f42a05b|umull2 v27.4s, v2.8h, v2.h[0]
6f48ab53|umull2 v19.4s, v26.8h, v8.h[4]
6f57a032|umull2 v18.4s, v1.8h, v7.h[1]
6f5dab57|umull2 v23.4s, v26.8h, v13.h[5]
6f6ca18d|umull2 v13.4s, v12.8h, v12.h[2]
6f63aad7|umull2 v23.4s, v22.8h, v3.h[6]
6f74a032|umull2 v18.4s, v1.8h, v4.h[3]
6f7ea960|umull2 v0.4s, v11.8h, v14.h[7]
6f40b042|none
6f46ba54|none
6f5fb080|none
6f52baaa|none
6f62b3f7|none
6f67b828|none
6f7db045|none
6f75bbae|none
6f44c38b|none
6f46c854|none
6f5ec27d|none
6f51cbb7|none
6f64c28c|none
6f66caee|none
6f73c3c9|none
6f74c8a3|none
6f46d3a1|sqrdmlah v1.8h, v29.8h, v6.h[0]
6f4ada1c|sqrdmlah v28.8h, v16.8h, v10.h[4]
6f55d33e|sqrdmlah v30.8h, v25.8h, v5.h[1]
6f53da99|sqrdmlah v25.8h, v20.8h, v3.h[5]
6f69d15f|sqrdmlah v31.8h, v10.8h, v9.h[2]
6f60dadf|sqrdmlah v31.8h, v22.8h, v0.h[6]
6f77d221|sqrdmlah v1.8h, v17.8h, v7.h[3]
6f73dbb1|sqrdmlah v17.8h, v29.8h, v3.h[7]
6f49e33a|none
6f47eb78|none
6f52e064|none
6f51e970|none
6f67e0e2|none
6f60ea3e|none
6f76e145|none
6f7fe882|none
6f4ef38f|sqrdmlsh v15.8h, v28.8h, v14.h[0]
6f49fabf|sqrdmlsh v31.8h, v21.8h, v9.h[4]
6f57f176|sqrdmlsh v22.8h, v11.8h, v7.h[1]
6f5cfaf3|sqrdmlsh v19.8h, v23.8h, v12.h[5]
6f6cf157|sqrdmlsh v23.8h, v10.8h, v12.h[2]
6f69fa8c|sqrdmlsh v12.8h, v20.8h, v9.h[6]
6f70f186|sqrdmlsh v6.8h, v12.8h, v0.h[3]
6f7bfae5|sqrdmlsh v5.8h, v23.8h, v11.h[7]
6f83008f|mla v15.4s, v4.4s, v3.s[0]
6f860850|mla v16.4s, v2.4s, v6.s[2]
6f9502c7|mla v7.4s, v22.4s, v21.s[0]
6f9b09f0|mla v16.4s, v15.4s, v27.s[2]
6fa600da|mla v26.4s, v6.4s, v6.s[1]
6fa80b99|mla v25.4s, v28.4s, v8.s[3]
6fbb00bb|mla v27.4s, v5.4s, v27.s[1]
6fb508ac|mla v12.4s, v5.4s, v21.s[3]
6f8a10b0|none
6f8218c5|none
6f961021|none
6f911973|none
6fab1045|none
6fad18fa|none
6fb211c9|none
6fb51840|none
6f8b20df|umlal2 v31.2d, v6.4s, v11.s[0]
6f872b45|umlal2 v5.2d, v26.4s, v7.s[2]
6f9120ff|umlal2 v31.2d, v7.4s, v17.s[0]
6f9b2a9a|umlal2 v26.2d, v20.4s, v27.s[2]
6fa02365|umlal2 v5.2d, v27.4s, v0.s[1]
6fa72b09|umlal2 v9.2d, v24.4s, v7.s[3]
6fb3207b|umlal2 v27.2d, v3.4s, v19.s[1]
6fbf2868|umlal2 v8.2d, v3.4s, v31.s[3]
6f8f334d|none
6f843afc|none
6f9930ac|none
6f973b99|none
6fa83159|none
6fa638a5|none
6fb53118|none
6fb13b44|none
6f80429c|mls v28.4s, v20.4s, v0.s[0]
6f8649d7|mls v23.4s, v14.4s, v6.s[2]
6f9a4148|mls v8.4s, v10.4s, v26.s[0]
6f9e4974|mls v20.4s, v11.4s, v30.s[2]
6fab407a|mls v26.4s, v3.4s, v11.s[1]
6fa84b5b|mls v27.4s, v26.4s, v8.s[3]
6fb84214|mls v20.4s, v16.4s, v24.s[1]
6fbe489a|mls v26.4s, v4.4s, v30.s[3]
6f8c50d5|none
6f895aa4|none
6f9852a2|none
6f9d5bef|none
6fa152d1|none
6fa659a2|none
6fb85181|none
6fb7584f|none
6f8a6277|umlsl2 v23.2d, v19.4s, v10.s[0]
6f8a6ab2|umlsl2 v18.2d, v21.4s, v10.s[2]
6f986193|umlsl2 v19.2d, v12.4s, v24.s[0]
6f9d6b52|umlsl2 v18.2d, v26.4s, v29.s[2]
6fad61aa|umlsl2 v10.2d, v13.4s, v13.s[1]
6fad6b96|umlsl2 v22.2d, v28.4s, v13.s[3]
6fb26208|umlsl2 v8.2d, v16.4s, v18.s[1]
6fbd6bd0|umlsl2 v16.2d, v30.4s, v29.s[3]
6f8b705d|none
6f8c7847|none
6f9e7182|none
6f957839|none
6fac71f2|none
6fa1785a|none
6fbd7242|none
6fba7956|none
6f89818f|none
6f818b9a|none
6f9983c0|none
6f958835|none
6fa08078|none
6fac8a8d|none
6fb5836e|none
6fba8981|none
6f839299|fmulx v25.4s, v20.4s, v3.s[0]
6f8b9aac|fmulx v12.4s, v21.4s, v11.s[2]
6f9c934e|fmulx v14.4s, v26.4s, v28.s[0]
6f919b0a|fmulx v10.4s, v24.4s, v17.s[2]
6fa490fa|fmulx v26.4s, v7.4s, v4.s[1]
6faa9adf|fmulx v31.4s, v22.4s, v10.s[3]
6fbf9311|fmulx v17.4s, v24.4s, v31.s[1]
6fb29af5|fmulx v21.4s, v23.4s, v18.s[3]
6f8fa0f5|umull2 v21.2d, v7.4s, v15.s[0]
6f80a815|umull2 v21.2d, v0.4s, v0.s[2]
6f93a2dc|umull2 v28.2d, v22.4s, v19.s[0]
6f94aaa6|umull2 v6.2d, v21.4s, v20.s[2]
6fa3a142|umull2 v2.2d, v10.4s, v3.s[1]
6fa1abb2|umull2 v18.2d, v29.4s, v1.s[3]
6fbea32b|umull2 v11.2d, v25.4s, v30.s[1]
6fbca926|umull2 v6.2d, v9.4s, v28.s[3]
6f80b101|none
6f80b8e5|none
6f9eb28b|none
6f97bb73|none
6fa3b2c2|none
6fa1bbbd|none
6fbcb294|none
6fb9bb36|none
6f88c09b|none
6f8eca34|none
6f9ec37e|none
6f96cab8|none
6fa1c1d1|none
6faecac4|none
6fb4c1ba|none
6fb5cb1f|none
6f89d2f9|sqrdmlah v25.4s, v23.4s, v9.s[0]
6f8fda96|sqrdmlah v22.4s, v20.4s, v15.s[2]
6f99d0b2|sqrdmlah v18.4s, v5.4s, v25.s[0]
6f93dbac|sqrdmlah v12.4s, v29.4s, v19.s[2]
6fafd1fd|sqrdmlah v29.4s, v15.4s, v15.s[1]
6fa4d927|sqrdmlah v7.4s, v9.4s, v4.s[3]
6fb1d107|sqrdmlah v7.4s, v8.4s, v17.s[1]
6fbbd966|sqrdmlah v6.4s, v11.4s, v27.s[3]
6f8be313|udot v19.4s, v24.16b, v11.4b[0]
6f80e884|udot v4.4s, v4.16b, v0.4b[2]
6f9ee05a|udot v26.4s, v2.16b, v30.4b[0]
6f9fe90f|udot v15.4s, v8.16b, v31.4b[2]
6fade04a|udot v10.4s, v2.16b, v13.4b[1]
6fabe82e|udot v14.4s, v1.16b, v11.4b[3]
6fb9e131|udot v17.4s, v9.16b, v25.4b[1]
6fbfe849|udot v9.4s, v2.16b, v31.4b[3]
6f87f07f|sqrdmlsh v31.4s, v3.4s, v7.s[0]
6f88fa55|sqrdmlsh v21.4s, v18.4s, v8.s[2]
6f9df11e|sqrdmlsh v30.4s, v8.4s, v29.s[0]
6f9ffb77|sqrdmlsh v23.4s, v27.4s, v31.s[2]
6fa0f3ca|sqrdmlsh v10.4s, v30.4s, v0.s[1]
6fa5fbde|sqrdmlsh v30.4s, v30.4s, v5.s[3]
6fb8f06d|sqrdmlsh v13.4s, v3.4s, v24.s[1]
6fbbfade|sqrdmlsh v30.4s, v22.4s, v27.s[3]
6fcb0186|none
6fc40a90|none
6fd9036e|none
6fd20a57|none
6fed01f1|none
6fe90b47|none
6fff0229|none
6ff10afc|none
6fc41023|none
6fc51bb8|none
6fd910e3|none
6fd91be2|none
6fea1335|none
6fe81a51|none
6ffe12b3|none
6ff21900|none
6fce2291|none
6fc2290a|none
6fd12273|none
6fd12bef|none
6fe92274|none
6fee2ac3|none
6ffd22b7|none
6ffb2a9d|none
6fc4306e|none
6fc539cf|none
6fd431d5|none
6fd638d4|none
6fe231b5|none
6fee3a39|none
6ffa322f|none
6ff83911|none
6fc4427d|none
6fc44b1a|none
6fd44202|none
6fd14865|none
6fea42cc|none
6fe64bef|none
6ff04272|none
6ff74a06|none
6fca50b3|none
6fc65aee|none
6fd5511c|none
6fdf5bdc|none
6fe75121|none
6fe759cd|none
6ff252d4|none
6ffa5abd|none
6fcd626d|none
6fc56a05|none
6fda60c7|none
6fda6bc5|none
6fe26043|none
6fe5682c|none
6ff8610e|none
6ffb6bb4|none
6fca70cc|none
6fc57ad5|none
6fd37032|none
6fd07b9f|none
6feb70cf|none
6fe17a6d|none
6ffa73d9|none
6ff57bcf|none
6fc98353|none
6fc2883b|none
6fd08371|none
6fde8b2e|none
6fe780aa|none
6fe189db|none
6ffe83fd|none
6ff08849|none
6fcf93e7|fmulx v7.2d, v31.2d, v15.d[0]
6fc19828|fmulx v8.2d, v1.2d, v1.d[1]
6fd992fd|fmulx v29.2d, v23.2d, v25.d[0]
6fdb994b|fmulx v11.2d, v10.2d, v27.d[1]
6fee93c3|none
6feb9ba5|none
6ffa92e7|none
6ffa9927|none
6fcfa214|none
6fc0a9fb|none
6fd5a2d1|none
6fd5a842|none
6fefa2b6|none
6fe1a878|none
6ffca0d2|none
6ff6aa23|none
6fc3b11d|none
6fc8bb94|none
6fd6b3a9|none
6fdfb8be|none
6fecb1fc|none
6fe9b8ff|none
6ffab2f6|none
6ff4b870|none
6fcfc11a|none
6fc4cb0b|none
6fd0c35c|none
6fdbc8c8|none
6fe9c22d|none
6fefca09|none
6ff2c13c|none
6ff4c880|none
6fc2d216|none
6fc7da3f|none
6fd3d0f1|none
6fdbd94a|none
6fe6d25c|none
6fe2d8a6|none
6ff1d03f|none
6ff9dbe2|none
6fcce1c3|none
6fcfeb7d|none
6fd1e1e6|none
6fd9ebe2|none
6fe3e31b|none
6fe9eadf|none
6ff4e2a1|none
6ff1eb49|none
6fcaf1ad|none
6fc6f9a3|none
6fd9f250|none
6fd1fad2|none
6feff1ee|none
6fe7f8ce|none
6ffff29e|none
6ffdf925|none
5f060255|none
5f090b8c|none
5f1c01e3|none
5f180914|none
5f220344|none
5f270a70|none
5f350136|none
5f3f0880|none
5f091166|fmla h6, h11, v9.h[0]
5f0d1bbe|fmla h30, h29, v13.h[4]
5f1e11a7|fmla h7, h13, v14.h[1]
5f1919c3|fmla h3, h14, v9.h[5]
5f21107b|fmla h27, h3, v1.h[2]
5f2e1a84|fmla h4, h20, v14.h[6]
5f3a11d0|fmla h16, h14, v10.h[3]
5f361b1e|fmla h30, h24, v6.h[7]
5f0f2088|none
5f0f2980|none
5f1423a6|none
5f16295e|none
5f2b2049|none
5f212aa3|none
5f342165|none
5f3b2a32|none
5f01304a|none
5f0f3b6b|none
5f1131fd|none
5f1d391e|none
5f2331d0|none
5f203acc|none
5f383118|none
5f3b3922|none
5f08426d|none
5f0148cd|none
5f154399|none
5f164b2c|none
5f2541f7|none
5f2d4bb4|none
5f364232|none
5f3c4b85|none
5f0e52f6|fmls h22, h23, v14.h[0]
5f035b0b|fmls h11, h24, v3.h[4]
5f105035|fmls h21, h1, v0.h[1]
5f165a2b|fmls h11, h17, v6.h[5]
5f2852f2|fmls h18, h23, v8.h[2]
5f235a09|fmls h9, h16, v3.h[6]
5f305025|fmls h5, h1, v0.h[3]
5f3d59c7|fmls h7, h14, v13.h[7]
5f046282|none
5f0e69ed|none
5f1e630f|none
5f176a7b|none
5f2a609a|none
5f22693f|none
5f3660fc|none
5f39691a|none
5f02720c|none
5f077aaf|none
5f1a7122|none
5f157964|none
5f277276|none
5f2f7bfe|none
5f38735c|none
5f387a18|none
5f04812d|none
5f048a02|none
5f1e822c|none
5f1388db|none
5f2f8132|none
5f2988c8|none
5f3a8108|none
5f348845|none
5f0d9110|fmul h16, h8, v13.h[0]
5f069828|fmul h8, h1, v6.h[4]
5f18924c|fmul h12, h18, v8.h[1]
5f1a9a24|fmul h4, h17, v10.h[5]
5f289215|fmul h21, h16, v8.h[2]
5f259bb6|fmul h22, h29, v5.h[6]
5f3c9156|fmul h22, h10, v12.h[3]
5f309b72|fmul h18, h27, v0.h[7]
5f06a253|none
5f09a9a3|none
5f16a08f|none
5f17a8e8|none
5f29a25d|none
5f23a96e|none
5f3ba0a6|none
5f30a9ae|none
5f03b046|none
5f05bb2b|none
5f1db231|none
5f1ebb7f|none
5f28b139|none
5f27b8d8|none
5f3cb1dc|none
5f38b9f2|none
5f00c2b4|none
5f0bc8e4|none
5f12c2b2|none
5f17c9c0|none
5f20c21d|none
5f2cc847|none
5f3ac3c5|none
5f3ac893|none
5f09d1f3|none
5f01d962|none
5f1ed14a|none
5f10db9a|none
5f2bd215|none
5f28db05|none
5f3dd334|none
5f33dbda|none
5f05e1f5|none
5f03e8ef|none
5f11e230|none
5f1de9b5|none
5f2be1da|none
5f2be8dc|none
5f3ee2e3|none
5f38e837|none
5f00f1b1|none
5f03f872|none
5f16f09c|none
5f11fa92|none
5f2bf3f0|none
5f2afa0a|none
5f3bf1c8|none
5f3efa29|none
5f4e037a|none
5f430ba4|none
5f5f0313|none
5f50087a|none
5f6700d6|none
5f640954|none
5f7a02ee|none
5f7e0afc|none
5f41112e|none
5f441ac8|none
5f5112bd|none
5f5a18a4|none
5f65128b|none
5f661a2a|none
5f7013b3|none
5f771b1d|none
5f4120f5|none
5f4f28a9|none
5f52217f|none
5f5f2b0a|none
5f6321e8|none
5f632ae1|none
5f74229c|none
5f78294b|none
5f4333ea|sqdmlal s10, h31, v3.h[0]
5f4d3955|sqdmlal s21, h10, v13.h[4]
5f5c3050|sqdmlal s16, h2, v12.h[1]
5f593a40|sqdmlal s0, h18, v9.h[5]
5f603002|sqdmlal s2, h0, v0.h[2]
5f673954|sqdmlal s20, h10, v7.h[6]
5f7232c2|sqdmlal s2, h22, v2.h[3]
5f74389b|sqdmlal s27, h4, v4.h[7]
5f4140a4|none
5f49490e|none
5f5643a2|none
5f5b4a20|none
5f6a4180|none
5f634a3a|none
5f79437b|none
5f764be1|none
5f4151dc|none
5f4558a5|none
5f5453f4|none
5f5758bf|none
5f6f50be|none
5f6b58b6|none
5f705059|none
5f745a27|none
5f45605a|none
5f4a6a74|none
5f5b6307|none
5f536a00|none
5f6f61f8|none
5f626b39|none
5f7562f4|none
5f736b22|none
5f447134|sqdmlsl s20, h9, v4.h[0]
5f407836|sqdmlsl s22, h1, v0.h[4]
5f537021|sqdmlsl s1, h1, v3.h[1]
5f5c794b|sqdmlsl s11, h10, v12.h[5]
5f637341|sqdmlsl s1, h26, v3.h[2]
5f687a75|sqdmlsl s21, h19, v8.h[6]
5f7e717f|sqdmlsl s31, h11, v14.h[3]
5f737b77|sqdmlsl s23, h27, v3.h[7]
5f48822f|none
5f4c8ab9|none
5f5b81d4|none
5f5b8b43|none
5f628026|none
5f618a79|none
5f7b818f|none
5f7988c0|none
5f4b936f|none
5f469929|none
5f5990f2|none
5f539af7|none
5f6b9179|none
5f699882|none
5f7a92c0|none
5f769a59|none
5f48a355|none
5f43a8a1|none
5f53a293|none
5f5eaa15|none
5f63a2e5|none
5f63a980|none
5f74a22a|none
5f7baaa8|none
5f4bb03d|sqdmull s29, h1, v11.h[0]
5f4ab837|sqdmull s23, h1, v10.h[4]
5f54b2be|sqdmull s30, h21, v4.h[1]
5f52b866|sqdmull s6, h3, v2.h[5]
5f67b262|sqdmull s2, h19, v7.h[2]
5f68b95d|sqdmull s29, h10, v8.h[6]
5f74b097|sqdmull s23, h4, v4.h[3]
5f7db8df|sqdmull s31, h6, v13.h[7]
5f4ac3f1|sqdmulh h17, h31, v10.h[0]
5f45cbc6|sqdmulh h6, h30, v5.h[4]
5f59c0cd|sqdmulh h13, h6, v9.h[1]
5f58caaa|sqdmulh h10, h21, v8.h[5]
5f63c345|sqdmulh h5, h26, v3.h[2]
5f68c814|sqdmulh h20, h0, v8.h[6]
5f7bc25c|sqdmulh h28, h18, v11.h[3]
5f70c82f|sqdmulh h15, h1, v0.h[7]
5f4ed1c6|sqrdmulh h6, h14, v14.h[0]
5f40db52|sqrdmulh h18, h26, v0.h[4]
5f51d168|sqrdmulh h8, h11, v1.h[1]
5f5ddbc4|sqrdmulh h4, h30, v13.h[5]
5f6cd018|sqrdmulh h24, h0, v12.h[2]
5f65d970|sqrdmulh h16, h11, v5.h[6]
5f78d282|sqrdmulh h2, h20, v8.h[3]
5f73da22|sqrdmulh h2, h17, v3.h[7]
5f45e3aa|none
5f4fe845|none
5f50e0b1|none
5f50e9d3|none
5f60e082|none
5f6ae99d|none
5f7ae3ed|none
5f7deb19|none
5f41f1cd|none
5f4df8c3|none
5f50f36d|none
5f54f9cd|none
5f6df24b|none
5f67f925|none
5f7ff002|none
5f7bf9c4|none
5f8303ff|none
5f84094b|none
5f950027|none
5f930828|none
5fa00259|none
5fa20885|none
5fbb00ce|none
5fbf0b7c|none
5f861357|fmla s23, s26, v6.s[0]
5f851aa1|fmla s1, s21, v5.s[2]
5f9212a1|fmla s1, s21, v18.s[0]
5f981b61|fmla s1, s27, v24.s[2]
5fa310e5|fmla s5, s7, v3.s[1]
5fa119c9|fmla s9, s14, v1.s[3]
5fbd12ad|fmla s13, s21, v29.s[1]
5fb71bee|fmla s14, s31, v23.s[3]
5f8923af|none
5f802931|none
5f9521e5|none
5f9828f5|none
5fa52194|none
5fac2921|none
5fb2210d|none
5fb92b69|none
5f833039|sqdmlal d25, s1, v3.s[0]
5f8f39cf|sqdmlal d15, s14, v15.s[2]
5f993341|sqdmlal d1, s26, v25.s[0]
5f983bf0|sqdmlal d16, s31, v24.s[2]
5fa03279|sqdmlal d25, s19, v0.s[1]
5fad389f|sqdmlal d31, s4, v13.s[3]
5fb33210|sqdmlal d16, s16, v19.s[1]
5fbe3b82|sqdmlal d2, s28, v30.s[3]
5f814020|none
5f864afb|none
5f934225|none
5f914a56|none
5fab4261|none
5fa44af7|none
5fb543b3|none
5fbf4b36|none
5f835077|fmls s23, s3, v3.s[0]
5f805a1b|fmls s27, s16, v0.s[2]
5f9b508b|fmls s11, s4, v27.s[0]
5f9a59a6|fmls s6, s13, v26.s[2]
5faa51e4|fmls s4, s15, v10.s[1]
5fab5b68|fmls s8, s27, v11.s[3]
5fb5528c|fmls s12, s20, v21.s[1]
5fb85bde|fmls s30, s30, v24.s[3]
5f8260d8|none
5f8969f6|none
5f9563dd|none
5f966900|none
5fa56351|none
5fa6691c|none
5fb16052|none
5fb669b2|none
5f8673d6|sqdmlsl d22, s30, v6.s[0]
5f877914|sqdmlsl d20, s8, v7.s[2]
5f9b70c8|sqdmlsl d8, s6, v27.s[0]
5f96781d|sqdmlsl d29, s0, v22.s[2]
5fa873ff|sqdmlsl d31, s31, v8.s[1]
5fa37ba3|sqdmlsl d3, s29, v3.s[3]
5fb972b5|sqdmlsl d21, s21, v25.s[1]
5fbd7a74|sqdmlsl d20, s19, v29.s[3]
5f8281fe|none
5f858854|none
5f9781c4|none
5f958ae9|none
5fac8199|none
5fa4895b|none
5fbf808b|none
5fb98bba|none
5f80906a|fmul s10, s3, v0.s[0]
5f81993e|fmul s30, s9, v1.s[2]
5f9b9260|fmul s0, s19, v27.s[0]
5f969a49|fmul s9, s18, v22.s[2]
5fab9317|fmul s23, s24, v11.s[1]
5fad9b1f|fmul s31, s24, v13.s[3]
5fb691a2|fmul s2, s13, v22.s[1]
5fb79884|fmul s4, s4, v23.s[3]
5f8fa068|none
5f80ab72|none
5f94a2a4|none
5f90a9e0|none
5fa2a34f|none
5fa7a9eb|none
5fb8a18d|none
5fb2a8e1|none
5f8fb15a|sqdmull d26, s10, v15.s[0]
5f88b815|sqdmull d21, s0, v8.s[2]
5f94b396|sqdmull d22, s28, v20.s[0]
5f91b880|sqdmull d0, s4, v17.s[2]
5fa2b13d|sqdmull d29, s9, v2.s[1]
5fadb933|sqdmull d19, s9, v13.s[3]
5fb2b01a|sqdmull d26, s0, v18.s[1]
5fb5bbd6|sqdmull d22, s30, v21.s[3]
5f83c08b|sqdmulh s11, s4, v3.s[0]
5f82c98b|sqdmulh s11, s12, v2.s[2]
5f91c222|sqdmulh s2, s17, v17.s[0]
5f99cb46|sqdmulh s6, s26, v25.s[2]
5fa3c3b6|sqdmulh s22, s29, v3.s[1]
5fa7c9dd|sqdmulh s29, s14, v7.s[3]
5fbbc1ab|sqdmulh s11, s13, v27.s[1]
5fb9c841|sqdmulh s1, s2, v25.s[3]
5f82d3f8|sqrdmulh s24, s31, v2.s[0]
5f84d812|sqrdmulh s18, s0, v4.s[2]
5f93d1fc|sqrdmulh s28, s15, v19.s[0]
5f93d890|sqrdmulh s16, s4, v19.s[2]
5fa4d17e|sqrdmulh s30, s11, v4.s[1]
5faadb1a|sqrdmulh s26, s24, v10.s[3]
5fbcd05b|sqrdmulh s27, s2, v28.s[1]
5fbed9e4|sqrdmulh s4, s15, v30.s[3]
5f83e0d0|none
5f8eeac4|none
5f9ee03a|none
5f91eba3|none
5fa5e3b8|none
5faaeade|none
5fb4e25f|none
5fbbeb03|none
5f8ff365|none
5f8af83b|none
5f93f346|none
5f9efa61|none
5fa4f164|none
5fa8fab5|none
5fb4f2a1|none
5fb7fba5|none
5fcc0150|none
5fc30925|none
5fd1035b|none
5fdf09b4|none
5fed0268|none
5fe5088b|none
5ff00336|none
5ff0096d|none
5fc11038|fmla d24, d1, v1.d[0]
5fc71899|fmla d25, d4, v7.d[1]
5fd013aa|fmla d10, d29, v16.d[0]
5fdc1b82|fmla d2, d28, v28.d[1]
5fee1029|none
5fee1ada|none
5ff51266|none
5ff418d5|none
5fc52343|none
5fcd2814|none
5fda2115|none
5fdb2860|none
5feb2229|none
5fed2a7b|none
5ffe22ac|none
5ffd2948|none
5fcf3103|none
5fc63beb|none
5fd83284|none
5fd43b61|none
5fea32a7|none
5fef3b3e|none
5ffe3051|none
5ff73888|none
5fc44180|none
5fc248a7|none
5fd441d6|none
5fd1484d|none
5fe841ea|none
5fed4906|none
5ff7402a|none
5ff94871|none
5fc253f0|fmls d16, d31, v2.d[0]
5fc358d2|fmls d18, d6, v3.d[1]
5fd25364|fmls d4, d27, v18.d[0]
5fd85943|fmls d3, d10, v24.d[1]
5fe851ea|none
5fe75af2|none
5ff952c4|none
5ffb5a52|none
5fc963e0|none
5fc06979|none
5fd060f6|none
5fdb6a5e|none
5feb61e1|none
5fe56b20|none
5ffe60cc|none
5ff2690b|none
5fc673cc|none
5fcb7820|none
5fd273bb|none
5fd578b6|none
5fe8705e|none
5fec79f4|none
5ff4704b|none
5ff7797f|none
5fca81cd|none
5fcc8a58|none
5fd982f9|none
5fdf88e4|none
5fee830a|none
5fe7897a|none
5ffb8073|none
5ff38a7e|none
5fcb9030|fmul d16, d1, v11.d[0]
5fcd9903|fmul d3, d8, v13.d[1]
5fd7924e|fmul d14, d18, v23.d[0]
5fd199bf|fmul d31, d13, v17.d[1]
5fe9911f|none
5fe69b4b|none
5ff7922f|none
5ffd9928|none
5fc2a185|none
5fc9aaa6|none
5fd6a3a2|none
5fd0a8cd|none
5fe0a04e|none
5fe3aa55|none
5ff3a3e6|none
5ff2aa59|none
5fcdb31c|none
5fcbb8a8|none
5fd1b07d|none
5fd5b96f|none
5fe0b2e1|none
5fe5ba1b|none
5ffcb136|none
5ffbb998|none
5fc8c211|none
5fc1c99e|none
5fdcc3ea|none
5fd4c9b1|none
5fe3c081|none
5fedc862|none
5ff8c12f|none
5ff0c960|none
5fc5d118|none
5fc1d82b|none
5fd8d272|none
5fdedba5|none
5fe7d393|none
5fe2dbd9|none
5ff1d24b|none
5ff8da01|none
5fc1e300|none
5fceebf1|none
5fd9e117|none
5fdfe9a8|none
5feee030|none
5fe1e9c2|none
5ff4e258|none
5ff8e947|none
5fc1f191|none
5fcdfaad|none
5fdff3d1|none
5fdef945|none
5fe6f226|none
5fedfbd0|none
5ffdf183|none
5ff0fa1a|none
7f000237|none
7f080a9d|none
7f1500b1|none
7f180b05|none
7f2d01bc|none
7f290916|none
7f3c0112|none
7f3c08b4|none
7f0510f7|none
7f081b85|none
7f1210d4|none
7f1b1a59|none
7f2c1377|none
7f271bc5|none
7f37115c|none
7f391bef|none
7f02237e|none
7f0528d8|none
7f1623fa|none
7f172a62|none
7f2723d4|none
7f2f29c6|none
7f322045|none
7f352b0e|none
7f0c33c1|none
7f003ada|none
7f18314e|none
7f1a38b5|none
7f2532ae|none
7f203a93|none
7f3d3146|none
7f3b3b87|none
7f034007|none
7f014874|none
7f16409c|none
7f114b35|none
7f2940c8|none
7f244ad1|none
7f334199|none
7f3c4b05|none
7f0053aa|none
7f00580f|none
7f1a5224|none
7f145849|none
7f28531b|none
7f2f5be5|none
7f325340|none
7f3959d4|none
7f0d611b|none
7f0868a0|none
7f17609a|none
7f106a64|none
7f2863c5|none
7f206a28|none
7f3a62ce|none
7f3a6b7b|none
7f0570aa|none
7f027bae|none
7f1c7162|none
7f137ae0|none
7f25722e|none
7f2e7826|none
7f33727a|none
7f327beb|none
7f03817d|none
7f098b65|none
7f188206|none
7f1489e5|none
7f2381a4|none
7f2388e2|none
7f378212|none
7f3d8982|none
7f0e93cd|fmulx h13, h30, v14.h[0]
7f039a3b|fmulx h27, h17, v3.h[4]
7f1293ab|fmulx h11, h29, v2.h[1]
7f119916|fmulx h22, h8, v1.h[5]
7f26903b|fmulx h27, h1, v6.h[2]
7f299bf4|fmulx h20, h31, v9.h[6]
7f389101|fmulx h1, h8, v8.h[3]
7f3899da|fmulx h26, h14, v8.h[7]
7f0ea0a9|none
7f06a9a1|none
7f1ba159|none
7f1da9ab|none
7f27a07a|none
7f21a904|none
7f31a09a|none
7f3ba9d8|none
7f01b37d|none
7f07ba18|none
7f1ab2fe|none
7f1cb832|none
7f25b029|none
7f2ebad6|none
7f34b398|none
7f3cb8bb|none
7f09c32c|none
7f0cc8f9|none
7f17c0cf|none
7f11c859|none
7f22c099|none
7f20ca0c|none
7f3ec13e|none
7f32c9cb|none
7f0ed287|none
7f0cdb25|none
7f18d102|none
7f1ddab5|none
7f24d288|none
7f2ddb9d|none
7f30d332|none
7f39dac9|none
7f0ee2fc|none
7f06e844|none
7f15e021|none
7f19eb5e|none
7f28e27e|none
7f2bea22|none
7f35e2c5|none
7f34e901|none
7f0ef015|none
7f05f8c6|none
7f17f3ea|none
7f1df91b|none
7f22f18a|none
7f2bf8f2|none
7f3af130|none
7f34fa30|none
7f420111|none
7f4b0b37|none
7f5f015a|none
7f5a0a1e|none
7f6e015d|none
7f67095d|none
7f7901fb|none
7f7f0a1f|none
7f4c11ee|none
7f491bf8|none
7f5a1069|none
7f5a1a8c|none
7f6410c1|none
7f691a3a|none
7f7e10b3|none
7f781ab4|none
7f45215c|none
7f402bba|none
7f5a22c9|none
7f5e2aad|none
7f6b207d|none
7f682ab7|none
7f722000|none
7f732a63|none
7f4a319d|none
7f4d38a3|none
7f5d3351|none
7f593916|none
7f613379|none
7f6a3ba5|none
7f7233ee|none
7f773aeb|none
7f4841e2|none
7f434b9f|none
7f584080|none
7f5d4926|none
7f6643f9|none
7f654ace|none
7f7743e9|none
7f7349ec|none
7f4d523c|none
7f495967|none
7f5c5338|none
7f585a47|none
7f685071|none
7f675908|none
7f775205|none
7f755817|none
7f486176|none
7f46685d|none
7f5f634c|none
7f566854|none
7f6162ab|none
7f6568df|none
7f786142|none
7f736ba3|none
7f4a7397|none
7f4779f6|none
7f5973dc|none
7f567a81|none
7f6171a5|none
7f68787f|none
7f737131|none
7f76784d|none
7f488063|none
7f418a31|none
7f528262|none
7f538a98|none
7f628236|none
7f668a5e|none
7f7f81f9|none
7f798b0d|none
7f499351|none
7f429a6f|none
7f53931e|none
7f579ad7|none
7f64901e|none
7f649be9|none
7f7e91a2|none
7f799ba9|none
7f46a343|none
7f44a901|none
7f53a356|none
7f59a9bb|none
7f6fa2fc|none
7f67a97c|none
7f7ca380|none
7f74a98a|none
7f40b1cd|none
7f46bb44|none
7f5db366|none
7f5fb87e|none
7f6fb1c9|none
7f6cba92|none
7f72b25b|none
7f7bbb3b|none
7f43c2cc|none
7f4bc963|none
7f5fc33c|none
7f57cb62|none
7f6ac0d6|none
7f62cb00|none
7f73c125|none
7f7acb1a|none
7f47d379|sqrdmlah h25, h27, v7.h[0]
7f44d8b3|sqrdmlah h19, h5, v4.h[4]
7f53d2e5|sqrdmlah h5, h23, v3.h[1]
7f58d9fb|sqrdmlah h27, h15, v8.h[5]
7f69d07e|sqrdmlah h30, h3, v9.h[2]
7f6ed996|sqrdmlah h22, h12, v14.h[6]
7f71d26d|sqrdmlah h13, h19, v1.h[3]
7f7fdb1e|sqrdmlah h30, h24, v15.h[7]
7f4be10e|none
7f43eac7|none
7f53e3f6|none
7f55e8d9|none
7f6ee21a|none
7f64eb83|none
7f7ee2c9|none
7f72ebab|none
7f4ff0f2|sqrdmlsh h18, h7, v15.h[0]
7f4afab5|sqrdmlsh h21, h21, v10.h[4]
7f50f054|sqrdmlsh h20, h2, v0.h[1]
7f5bfb4c|sqrdmlsh h12, h26, v11.h[5]
7f6cf3ab|sqrdmlsh h11, h29, v12.h[2]
7f64faf9|sqrdmlsh h25, h23, v4.h[6]
7f73f04f|sqrdmlsh h15, h2, v3.h[3]
7f7afa0a|sqrdmlsh h10, h16, v10.h[7]
7f8602a6|none
7f8b09b7|none
7f9e02a7|none
7f9f0b13|none
7fae022f|none
7faf0b42|none
7fb3015d|none
7fb00a5e|none
7f8e1204|none
7f8119b0|none
7f9f10a2|none
7f921a08|none
7fab1297|none
7faf1a6a|none
7fb71382|none
7fbc1aa0|none
7f8521d1|none
7f8a29e3|none
7f9b2184|none
7f962adf|none
7fad22df|none
7fae2a4f|none
7fb623e0|none
7fb428f2|none
7f8132df|none
7f8939a4|none
7f94304a|none
7f963b66|none
7fa53348|none
7fa63930|none
7fb73073|none
7fb93ae7|none
7f8f412e|none
7f814a73|none
7f9541b9|none
7f904a27|none
7faf434f|none
7fa54824|none
7fb442fd|none
7fbf4abc|none
7f845112|none
7f855b3b|none
7f965228|none
7f9c5bbf|none
7fac5110|none
7fa55843|none
7fbc53cc|none
7fb65909|none
7f8f633a|none
7f8d68a4|none
7f9b6253|none
7f986816|none
7fab61ff|none
7faa68e4|none
7fb163d2|none
7fb3690f|none
7f877029|none
7f83785d|none
7f9973bf|none
7f9e780d|none
7fa9722d|none
7fa57998|none
7fb9702b|none
7fb97bdb|none
7f8c8329|none
7f81899e|none
7f948009|none
7f978891|none
7fa4811c|none
7faf88b3|none
7fbc8097|none
7fbe8b19|none
7f8293e6|fmulx s6, s31, v2.s[0]
7f8e9b22|fmulx s2, s25, v14.s[2]
7f9d914e|fmulx s14, s10, v29.s[0]
7f909806|fmulx s6, s0, v16.s[2]
7fa292d0|fmulx s16, s22, v2.s[1]
7fa59baf|fmulx s15, s29, v5.s[3]
7fb992dc|fmulx s28, s22, v25.s[1]
7fbe9845|fmulx s5, s2, v30.s[3]
7f8ea297|none
7f8fa906|none
7f95a378|none
7f90aae2|none
7fa1a345|none
7fa9aa87|none
7fb3a376|none
7fbcaa0c|none
7f87b1c6|none
7f89b833|none
7f9fb359|none
7f99ba49|none
7faab145|none
7fa8b8b4|none
7fb4b33a|none
7fb0ba94|none
7f89c19a|none
7f89c87f|none
7f97c075|none
7f9ccb1a|none
7fadc35e|none
7faec968|none
7fb8c219|none
7fb7c8fc|none
7f87d324|sqrdmlah s4, s25, v7.s[0]
7f89db90|sqrdmlah s16, s28, v9.s[2]
7f92d3a7|sqrdmlah s7, s29, v18.s[0]
7f9dd988|sqrdmlah s8, s12, v29.s[2]
7fa9d1dd|sqrdmlah s29, s14, v9.s[1]
7fa5d9be|sqrdmlah s30, s13, v5.s[3]
7fbcd2dc|sqrdmlah s28, s22, v28.s[1]
7fb8d829|sqrdmlah s9, s1, v24.s[3]
7f87e071|none
7f8eeb38|none
7f90e21c|none
7f9eeaa8|none
7fa0e107|none
7fa9e9e3|none
7fb5e0a2|none
7fbceb88|none
7f82f068|sqrdmlsh s8, s3, v2.s[0]
7f82fbed|sqrdmlsh s13, s31, v2.s[2]
7f9cf30c|sqrdmlsh s12, s24, v28.s[0]
7f9bf83f|sqrdmlsh s31, s1, v27.s[2]
7fabf270|sqrdmlsh s16, s19, v11.s[1]
7fa4fbae|sqrdmlsh s14, s29, v4.s[3]
7fb9f034|sqrdmlsh s20, s1, v25.s[1]
7fb7f8a8|sqrdmlsh s8, s5, v23.s[3]
7fcf02fd|none
7fcf0b4b|none
7fd401d2|none
7fd309bc|none
7fe60068|none
7fee0837|none
7fff0013|none
7ffa090a|none
7fcd107b|none
7fc819ab|none
7fdd1010|none
7fdf1b6a|none
7fe21043|none
7fef1baa|none
7ffa127a|none
7ffd1a73|none
7fc62346|none
7fca28a5|none
7fd02194|none
7fd72815|none
7fe121b3|none
7fe029a6|none
7ffd229a|none
7ffe29af|none
7fcd33b6|none
7fcd3a7c|none
7fd33266|none
7fdc3a97|none
7fe6300d|none
7fe13ba9|none
7ffe326d|none
7ffa39ac|none
7fc54231|none
7fc54a5d|none
7fdb4214|none
7fd348cd|none
7fe64231|none
7fe74858|none
7ff1424d|none
7ffb4a36|none
7fcd5278|none
7fce5881|none
7fd850b6|none
7fda5957|none
7fe2531c|none
7fe05b29|none
7ff95066|none
7ff15a3e|none
7fc96064|none
7fc568bd|none
7fd66225|none
7fd96b5a|none
7fe362fd|none
7fed685c|none
7ffd6244|none
7ffb6b47|none
7fce7037|none
7fcf7a57|none
7fd8700d|none
7fd17a39|none
7fe67017|none
7fe27862|none
7ff17049|none
7ff578b9|none
7fc780ab|none
7fc08b46|none
7fd5839d|none
7fdb88a0|none
7fe782e0|none
7feb89e1|none
7ffc8386|none
7ff68a97|none
7fc99023|fmulx d3, d1, v9.d[0]
7fc89874|fmulx d20, d3, v8.d[1]
7fd2938b|fmulx d11, d28, v18.d[0]
7fd09ad6|fmulx d22, d22, v16.d[1]
7feb9158|none
7fe09a99|none
7fff9345|none
7ff298cc|none
7fc9a05c|none
7fc0aa51|none
7fdfa3dd|none
7fd6aa37|none
7feda04f|none
7fedaac9|none
7ffea340|none
7ff4ab1c|none
7fc2b3f3|none
7fcdbac8|none
7fdfb235|none
7fd9b92b|none
7fe3b343|none
7fe3bbef|none
7ff7b303|none
7ff9b8fe|none
7fc9c2a0|none
7fc5ca49|none
7fd3c083|none
7fd0cac9|none
7fe0c09f|none
7fefc901|none
7ff3c150|none
7ff5cb71|none
7fc9d093|none
7fc5dbe2|none
7fdfd186|none
7fd2d9bd|none
7fefd05b|none
7feddaee|none
7ff4d13f|none
7ff2d9c8|none
7fc3e1d2|none
7fc9eada|none
7fdfe25b|none
7fdbe9e9|none
7fede087|none
7fe8e809|none
7ff9e342|none
7ffcea71|none
7fc4f1da|none
7fc1f971|none
7fddf370|none
7fd4f99f|none
7fe1f217|none
7fe7fb3a|none
7ff6f0a0|none
7ff9fb67|none"

#guard (sweepData.splitOn "\n").length == 6144
#guard checkData sweepData == []

/-! ## Decode spot checks, capability bits, v2 routing -/

/-- The decoded instruction of `w`, if any. -/
def dec (w : BitVec 32) : Option SimdElem.Instr := simdElem.decode w

-- `umlal2 v1.2d, v7.4s, v5.s[0]` (corpus): 32-bit elements, `index = H:L`, `m = M:Rm`.
#guard dec 0x6f8520e1 == some (.int false true (.mlal true) true 0 5 7 1)
-- `mul v0.4h, v1.4h, v15.h[7]`: 16-bit, `index = H:L:M = 111`, `Rm` 4 bits.
#guard dec 0x0f7f8820 == some (.int false false .mul false 7 15 1 0)
-- `sqrdmlah s0, s1, v31.s[3]`: scalar, `M:Rm = 11111`, `H:L = 11`.
#guard dec 0x7fbfd820 == some (.int true true .sqrdmlah true 3 31 1 0)
-- `fmla v0.2d, v1.2d, v2.d[1]`: double, `index = H`.
#guard dec 0x4fc21820 == some (.fp false true .fmla .d 1 2 1 0)
-- The same with `Q = 0` (`sz:Q = 10`) is UNDEFINED; so is `sz:L = 11`.
#guard dec 0x0fc21820 == none
#guard dec 0x4fe21020 == none
#guard dec 0x5fe21020 == none
-- Integer `size = 00` / `11` UNDEFINED (`mul`), `MUL` has no scalar form.
#guard dec 0x0f028020 == none
#guard dec 0x0fc28020 == none
#guard dec 0x5fa28020 == none
-- `SDOT` needs `size = 10`.
#guard dec 0x4f62e020 == none
-- Left out: `fmlal v0.2s, v1.2h, v2.h[0]` (FEAT_FHM).
#guard dec 0x0f820020 == none
-- Outside both classes (bit 10 set: shift by immediate `sshr v0.4s, v1.4s, #1`).
#guard dec 0x4f3f0420 == none

-- Capability bits.
#guard (dec 0x6f8520e1).map simdElem.reqs == some fpsimd
#guard (dec 0x6f82d020).map simdElem.reqs == some (fpsimd ++ [Hwcap.ASIMDRDM])  -- sqrdmlah
#guard (dec 0x2f42f020).map simdElem.reqs == some (fpsimd ++ [Hwcap.ASIMDRDM])  -- sqrdmlsh
#guard (dec 0x4fa2e020).map simdElem.reqs == some (fpsimd ++ [Hwcap.ASIMDDP])   -- sdot
#guard (dec 0x2fa2e820).map simdElem.reqs == some (fpsimd ++ [Hwcap.ASIMDDP])   -- udot
#guard (dec 0x4f329820).map simdElem.reqs == some (fpsimd ++ [Hwcap.ASIMDHP])   -- fmul .8h
#guard (dec 0x5f321020).map simdElem.reqs == some (fpsimd ++ [Hwcap.ASIMDHP])   -- fmla h
#guard (dec 0x4f821020).map simdElem.reqs == some fpsimd                        -- fmla .4s
#guard (dec 0x7fc29820).map simdElem.reqs == some fpsimd                        -- fmulx d

/-! ## (c) Known answers

Each case runs `simdElem.exec` on a state whose `V` registers hold the given lanes (lane 0 first);
the other registers are zero. `junk` fills lanes the instruction must not read, or destination bits
it must clear. -/

/-- A 128-bit vector from lanes of `esize` bits, lane 0 first. -/
def lanes (esize : Nat) : List Nat → BitVec 128
  | [] => 0
  | x :: xs => BitVec.ofNat 128 x ||| (lanes esize xs <<< esize)

def junk : BitVec 128 := 0xdeadbeefcafef00d0123456789abcdef#128

/-- Run `w` with `V[i] := v` for `(i, v)` in `vs` and the given `FPSR`; return `(V0, FPSR, PC)`. -/
def run (w : BitVec 32) (vs : List (Nat × BitVec 128)) (fpsr : BitVec 32 := 0) :
    Option (BitVec 128 × BitVec 32 × BitVec 64) :=
  (simdElem.decode w).map fun i =>
    let s0 : State := { (default : State) with fpsr := fpsr, pc := 0x1000 }
    let s := vs.foldl (fun s (r, v) => s.writeVReg128 (BitVec.ofNat 5 r) v) s0
    let s' := simdElem.exec i s
    (s'.readVReg128 0, s'.fpsr, s'.pc)

def qc : BitVec 32 := 0x08000000

-- 1. `mul v0.4s, v1.4s, v2.s[1]`: lane products modulo 2^32 (`-1 * 5 = 0xfffffffb`).
#guard run 0x4fa28020 [(0, junk), (1, lanes 32 [1, 2, 3, 0xffffffff]), (2, lanes 32 [7, 5, 9, 9])] ==
  some (lanes 32 [5, 10, 15, 0xfffffffb], 0, 0x1004)
-- 2. `mul v0.4h, v1.4h, v15.h[7]`: 64-bit result, upper half of V0 cleared.
#guard run 0x0f7f8820 [(0, junk), (1, lanes 16 [1, 2, 0x8000, 0xffff, 9, 9, 9, 9]),
    (15, lanes 16 [0, 0, 0, 0, 0, 0, 0, 3])] ==
  some (lanes 16 [3, 6, 0x8000, 0xfffd], 0, 0x1004)
-- 3. `mla v0.8h, v1.8h, v2.h[0]`: 1 + 2 * 3.
#guard run 0x6f420020 [(0, lanes 16 [1, 1, 1, 1, 1, 1, 1, 1]), (1, lanes 16 [2, 2, 2, 2, 2, 2, 2, 2]),
    (2, lanes 16 [3, 0xffff])] ==
  some (lanes 16 [7, 7, 7, 7, 7, 7, 7, 7], 0, 0x1004)
-- 4. `mls v0.2s, v1.2s, v2.s[3]`: 10 - 3 * 2, 10 - 4 * 2; upper half cleared.
#guard run 0x2fa24820 [(0, lanes 32 [10, 10, 0x11111111, 0x22222222]), (1, lanes 32 [3, 4, 5, 6]),
    (2, lanes 32 [0, 0, 0, 2])] ==
  some (lanes 32 [4, 2], 0, 0x1004)
-- 5. `umull v0.2d, v1.2s, v2.s[0]`.
#guard run 0x2f82a020 [(0, junk), (1, lanes 32 [0xffffffff, 2, 0x12345678, 0x9abcdef0]),
    (2, lanes 32 [0xffffffff, 7, 7, 7])] ==
  some (lanes 64 [0xfffffffe00000001, 0x1fffffffe], 0, 0x1004)
-- 6. `umull2 v0.4s, v1.8h, v2.h[2]`: the upper four halfwords of V1.
#guard run 0x6f62a020 [(1, lanes 16 [9, 9, 9, 9, 1, 2, 0xffff, 0]), (2, lanes 16 [0, 0, 0xffff])] ==
  some (lanes 32 [0xffff, 0x1fffe, 0xfffe0001, 0], 0, 0x1004)
-- 7. `smull v0.4s, v1.4h, v2.h[1]`: signed, element2 = -2.
#guard run 0x0f52a020 [(1, lanes 16 [0xffff, 2, 0x8000, 7, 1, 1, 1, 1]), (2, lanes 16 [0, 0xfffe])] ==
  some (lanes 32 [2, 0xfffffffc, 0x10000, 0xfffffff2], 0, 0x1004)
-- 8. `umlal v0.2d, v1.2s, v2.s[1]`: accumulation wraps modulo 2^64.
#guard run 0x2fa22020 [(0, lanes 64 [1, 0xffffffffffffffff]), (1, lanes 32 [2, 3, 0xffffffff, 0xffffffff]),
    (2, lanes 32 [0, 4])] ==
  some (lanes 64 [9, 11], 0, 0x1004)
-- 9. `umlsl2 v0.2d, v1.4s, v2.s[3]`: 100 - 5 * 10, 0 - 1 * 10.
#guard run 0x6fa26820 [(0, lanes 64 [100, 0]), (1, lanes 32 [0, 0, 5, 1]), (2, lanes 32 [0, 0, 0, 10])] ==
  some (lanes 64 [50, 0xfffffffffffffff6], 0, 0x1004)
-- 10. `smlal2 v0.4s, v1.8h, v2.h[5]`: element2 = -1.
#guard run 0x4f522820 [(1, lanes 16 [0, 0, 0, 0, 1, 0xffff, 0x7fff, 0x8000]),
    (2, lanes 16 [0, 0, 0, 0, 0, 0xffff])] ==
  some (lanes 32 [0xffffffff, 1, 0xffff8001, 0x8000], 0, 0x1004)
-- 11. `sqdmulh v0.4s, v1.4s, v2.s[0]`, element2 = -2^31: lane 0 saturates (QC); existing FPSR
-- bits (IXC) are kept.
#guard run 0x4f82c020 [(1, lanes 32 [0x80000000, 0x40000000, 1, 0x7fffffff]), (2, lanes 32 [0x80000000])]
    0x10 ==
  some (lanes 32 [0x7fffffff, 0xc0000000, 0xffffffff, 0x80000001], qc ||| 0x10, 0x1004)
-- 12. `sqrdmulh v0.4h, v1.4h, v2.h[3]`, element2 = 0x4000: `(a * 2^15 + 2^15) >> 16`; no QC.
#guard run 0x0f72d020 [(0, junk), (1, lanes 16 [1, 2, 0x7fff, 0xffff, 5, 5, 5, 5]),
    (2, lanes 16 [0, 0, 0, 0x4000])] ==
  some (lanes 16 [1, 1, 0x4000, 0], 0, 0x1004)
-- 13. `sqdmulh h0, h1, v2.h[1]`: scalar, -2^15 * -2^15 saturates; V0 cleared above bit 15.
#guard run 0x5f52c020 [(0, junk), (1, lanes 16 [0x8000, 1, 1, 1, 1, 1, 1, 1]), (2, lanes 16 [0, 0x8000])] ==
  some (lanes 16 [0x7fff], qc, 0x1004)
-- 14. `sqrdmlah v0.4s, v1.4s, v2.s[0]`, element2 = 2^30:
-- `(1 * 2^32 + 2^61 + 2^31) >> 32 = 2^29 + 1`; lane 1 saturates; `(-2^32 + 2^31 + 2^31) >> 32 = 0`.
#guard run 0x6f82d020 [(0, lanes 32 [1, 0x7fffffff, 0, 0xffffffff]), (1, lanes 32 [0x40000000, 0x40000000, 0, 1]),
    (2, lanes 32 [0x40000000])] ==
  some (lanes 32 [0x20000001, 0x7fffffff, 0, 0], qc, 0x1004)
-- 15. `sqrdmlsh v0.4h, v1.4h, v2.h[0]`, element2 = 0x4000:
-- `(100 * 2^16 - 2^29 + 2^15) >> 16 = -8092`; lane 1: `-40960` saturates to `-2^15`.
#guard run 0x2f42f020 [(0, lanes 16 [100, 0x8000, 0, 0, 7, 7, 7, 7]), (1, lanes 16 [0x4000, 0x4000, 0, 0]),
    (2, lanes 16 [0x4000])] ==
  some (lanes 16 [0xe064, 0x8000, 0, 0], qc, 0x1004)
-- 16. `sqdmull v0.2d, v1.2s, v2.s[1]`: `2 * (-2^31)^2 = 2^63` saturates; `2 * 3 * -2^31`.
#guard run 0x0fa2b020 [(1, lanes 32 [0x80000000, 3, 0, 0]), (2, lanes 32 [0, 0x80000000])] ==
  some (lanes 64 [0x7fffffffffffffff, 0xfffffffd00000000], qc, 0x1004)
-- 17. `sqdmull s0, h1, v2.h[7]`: scalar `2 * 3 * -4 = -24`; no QC.
#guard run 0x5f72b820 [(0, junk), (1, lanes 16 [3, 0xffff, 0xffff, 0xffff]), (2, lanes 16 [0, 0, 0, 0, 0, 0, 0, 0xfffc])] ==
  some (lanes 32 [0xffffffe8], 0, 0x1004)
-- 18. `sqdmlal v0.4s, v1.4h, v2.h[0]`, element2 = -2^15: lane 1's product saturates
-- (`SignedSatQ(2^31)`, QC) before the add; lane 2's sum saturates.
#guard run 0x0f423020 [(0, lanes 32 [0x7ffffff0, 0, 0x80000000, 5]), (1, lanes 16 [0x100, 0x8000, 1, 0, 9, 9, 9, 9]),
    (2, lanes 16 [0x8000])] ==
  some (lanes 32 [0x7efffff0, 0x7fffffff, 0x80000000, 5], qc, 0x1004)
-- 19. `sqdmlsl2 v0.2d, v1.4s, v2.s[2]`: `10 - 2 * 1 * 3 = 4`; `-2^63 - 12` saturates.
#guard run 0x4f827820 [(0, lanes 64 [10, 0x8000000000000000]), (1, lanes 32 [0, 0, 1, 2]), (2, lanes 32 [0, 0, 3])] ==
  some (lanes 64 [4, 0x8000000000000000], qc, 0x1004)
-- 20. `sqdmlal d0, s1, v2.s[0]`: scalar `1 + 2 * 2 * 3 = 13`; V0 cleared above bit 63.
#guard run 0x5f823020 [(0, lanes 64 [1, 0x5555]), (1, lanes 32 [2, 0xffffffff, 1, 1]), (2, lanes 32 [3])] ==
  some (lanes 64 [13], 0, 0x1004)
-- 21. `sdot v0.4s, v1.16b, v2.4b[1]`: bytes 4..7 of V2 are `1, -1, 2, -2`.
-- Lane 0: `-128 * (1 - 1 + 2 - 2) = 0`; lane 1: `1 - 2 + 6 - 8 = -3`; lane 3: `127 * 0`.
#guard run 0x4fa2e020 [(0, lanes 32 [10, 10, 10, 10]), (1, lanes 32 [0x80808080, 0x04030201, 0, 0x7f7f7f7f]),
    (2, lanes 32 [0x01010101, 0xfe02ff01, 0, 0])] ==
  some (lanes 32 [10, 7, 10, 10], 0, 0x1004)
-- 22. `udot v0.2s, v1.8b, v2.4b[3]`: `0xffffffff + 4 * 255 * 255` wraps to `0x3f803`.
#guard run 0x2fa2e820 [(0, lanes 32 [0xffffffff, 0, 0x33, 0x44]), (1, lanes 32 [0xffffffff, 1, 0, 0]),
    (2, lanes 32 [0, 0, 0, 0xffffffff])] ==
  some (lanes 32 [0x3f803, 0xff], 0, 0x1004)
-- 23. `fmul v0.4s, v1.4s, v2.s[2]` by 2.0: `1.0, -3.5, +inf, +0` give `2.0, -7.0, +inf, +0`.
#guard run 0x4f829820 [(1, lanes 32 [0x3f800000, 0xc0600000, 0x7f800000, 0]), (2, lanes 32 [0, 0, 0x40000000])] ==
  some (lanes 32 [0x40000000, 0xc0e00000, 0x7f800000, 0], 0, 0x1004)
-- 24. `fmul v0.2s, v1.2s, v2.s[0]` by +inf: `0 * inf` is the default NaN, a signalling NaN is
-- quietened; both raise IOC.
#guard run 0x0f829020 [(0, junk), (1, lanes 32 [0, 0x7f800001, 0, 0]), (2, lanes 32 [0x7f800000])] ==
  some (lanes 32 [0x7fc00000, 0x7fc00001], 1, 0x1004)
-- 25. `fmulx v0.2s, v1.2s, v2.s[0]` by +inf: `-0 * inf = -2.0` (`FPTwo`), no IOC.
#guard run 0x2f829020 [(1, lanes 32 [0x80000000, 0x40400000, 0, 0]), (2, lanes 32 [0x7f800000])] ==
  some (lanes 32 [0xc0000000, 0x7f800000], 0, 0x1004)
-- 26. `fmulx d0, d1, v2.d[1]`: `+0 * -inf = -2.0`; V0 cleared above bit 63.
#guard run 0x7fc29820 [(0, junk), (1, lanes 64 [0, 0x3ff0000000000000]), (2, lanes 64 [0, 0xfff0000000000000])] ==
  some (lanes 64 [0xc000000000000000], 0, 0x1004)
-- 27. `fmla v0.2d, v1.2d, v2.d[1]` by 3.0: `1 + 2 * 3 = 7`, `1 + 0.5 * 3 = 2.5`.
#guard run 0x4fc21820 [(0, lanes 64 [0x3ff0000000000000, 0x3ff0000000000000]),
    (1, lanes 64 [0x4000000000000000, 0x3fe0000000000000]), (2, lanes 64 [0, 0x4008000000000000])] ==
  some (lanes 64 [0x401c000000000000, 0x4004000000000000], 0, 0x1004)
-- 28. `fmla v0.4s, v1.4s, v2.s[0]` is fused: `-1 + (1 + 2^-12)^2 = 2^-11 + 2^-24` exactly
-- (`0x3a000400`; a separately rounded product would give `0x3a000000`).
#guard run 0x4f821020 [(0, lanes 32 [0xbf800000, 0, 0, 0]), (1, lanes 32 [0x3f800800, 0, 0, 0]),
    (2, lanes 32 [0x3f800800])] ==
  some (lanes 32 [0x3a000400, 0, 0, 0], 0, 0x1004)
-- 29. `fmls v0.4s, v1.4s, v2.s[1]` by 1.0: `1 - 1 = +0`; element1 is negated before NaN
-- propagation (`FPNeg(qNaN 0x7fc00000) = 0xffc00000`); the addend's NaN comes first; `0 - 0 = +0`.
#guard run 0x4fa25020 [(0, lanes 32 [0x3f800000, 0x3f800000, 0x7fc00001, 0]),
    (1, lanes 32 [0x3f800000, 0x7fc00000, 0x7fc00000, 0]), (2, lanes 32 [0, 0x3f800000])] ==
  some (lanes 32 [0, 0xffc00000, 0x7fc00001, 0], 0, 0x1004)
-- 30. `fmul v0.8h, v1.8h, v2.h[7]` by 2.0 (half precision): `1.5 * 2 = 3.0`; `65504 * 2`
-- overflows to +inf (OFC, IXC); the smallest subnormal doubles exactly.
#guard run 0x4f329820 [(1, lanes 16 [0x3e00, 0x7bff, 0x0001, 0, 0, 0, 0, 0]),
    (2, lanes 16 [0, 0, 0, 0, 0, 0, 0, 0x4000])] ==
  some (lanes 16 [0x4200, 0x7c00, 0x0002, 0, 0, 0, 0, 0], 0x14, 0x1004)
-- 31. `fmla h0, h1, v2.h[3]`: `1.0 + 0.5 * 0.5 = 1.25`; V0 cleared above bit 15.
#guard run 0x5f321020 [(0, lanes 64 [0xffffffffffff3c00, 0xffff]), (1, lanes 16 [0x3800]),
    (2, lanes 16 [0, 0, 0, 0x3800])] ==
  some (lanes 16 [0x3d00], 0, 0x1004)
-- 32. `fmulx v0.4h, v1.4h, v15.h[7]` by -0: `inf * -0 = -2.0`, otherwise -0.
#guard run 0x2f3f9820 [(0, junk), (1, lanes 16 [0x7c00, 0x3c00, 0, 0, 1, 1, 1, 1]),
    (15, lanes 16 [0, 0, 0, 0, 0, 0, 0, 0x8000])] ==
  some (lanes 16 [0xc000, 0x8000, 0x8000, 0x8000], 0, 0x1004)
-- 33. `fmul s0, s1, v2.s[0]` by 0.5 into the subnormal range: `2^-126 * 0.5` is exact;
-- `2^-126 (1 + 2^-23) * 0.5` is a tie, rounds to even, and raises UFC and IXC.
#guard run 0x5f829020 [(0, junk), (1, lanes 32 [0x00800000, 5]), (2, lanes 32 [0x3f000000])] ==
  some (lanes 32 [0x00400000], 0, 0x1004)
#guard run 0x5f829020 [(0, junk), (1, lanes 32 [0x00800001, 5]), (2, lanes 32 [0x3f000000])] ==
  some (lanes 32 [0x00400000], 0x18, 0x1004)
-- 34. `sqrdmlah s0, s1, v31.s[3]`: `(5 * 2^32 + 2^63 + 2^31) >> 32` saturates.
#guard run 0x7fbfd820 [(0, lanes 32 [5, 1, 1, 1]), (1, lanes 32 [0x80000000, 1, 1, 1]),
    (31, lanes 32 [0, 0, 0, 0x80000000])] ==
  some (lanes 32 [0x7fffffff], qc, 0x1004)

/-! ## Through v2's `Step`: gating on the CPU -/

/-- A CPU with every capability bit except `ASIMDRDM`. -/
def noRdm : Cpu := { Cpu.full with hwcap := BitVec.allOnes 64 &&& ~~~(1#64 <<< 12) }

#guard noRdm.hasAll ((dec 0x6f82d020).map simdElem.reqs).get! == false
#guard noRdm.hasAll ((dec 0x6f8520e1).map simdElem.reqs).get! == true
