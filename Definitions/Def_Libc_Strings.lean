import Definitions.Def_Libc_Common

/-!
# Contracts of `memcmp`, `memchr`, `strlen`, `strcmp`, `stpcpy` and `wcslen`

They state what C17 (7.24, 7.29.4.6) and POSIX.1-2024 document, not what one library does.

These functions only read their arguments, and the arguments may overlap or be the same: `strcmp(p, p)` is valid. So a contract does not ask for
separate memory for each argument. The caller lends any memory `P` that shows the bytes (`Shows`), read-only or owned, and gets `P` back. For two
separate buffers, `P` is `readable f p bs ∗ readable g q cs`; for one buffer passed twice it is `readable f p bs`.

- `memcmp(p, q, n)`: the sign of the difference of the first two bytes that differ, as unsigned numbers; 0 if there are none. Its size is not
  documented (musl returns the difference, others do not).
- `memchr(p, c, n)`: the address of the first of `n` bytes equal to the low byte of `c`, or null. It behaves "as if it reads the bytes sequentially
  and stops as soon as a matching byte is found", so fewer than `n` bytes need to be there if one of them matches.
- `strlen(p)`: the number of bytes before the NUL.
- `strcmp(p, q)`: as `memcmp`, the NULs included.
- `stpcpy(d, p)`: copies the string with its NUL to `d` and returns the address of the new NUL. The two may not overlap.
- `wcslen(p)`: the number of 32-bit wide characters before the null one; `p` is aligned.

None changes `errno` (POSIX.1-2024: "shall not change the setting of errno on valid input"; C17 does not promise it): a contract that does not
mention `errno` leaves it to the caller.

Two kinds of arguments are allowed here though C leaves the call undefined. With `n = 0`, `memcmp` and `memchr` take any pointers, null included.
And bytes at address 0, or wrapping past 2^64, are not excluded: a C object is never there, nor is memory of a Linux process.
-/

namespace Libc

open Arm64 VerifiedLibraries.Musl

/-- Memory that satisfies `P` holds the bytes `bs` at `p`, each of them read-only or owned. -/
def Shows (P : SepProp) (p : BitVec 64) (bs : List (BitVec 8)) : Prop :=
  ∀ h, P.holds h → ∀ i b, bs[i]? = some b → ∃ frozen, (readable frozen (p + BitVec.ofNat 64 i) [b] ∗ anyHeap).holds h

/-- Memory that satisfies `P` holds the C string `s` at `p`, with its NUL. -/
def ShowsStr (P : SepProp) (p : BitVec 64) (s : List (BitVec 8)) : Prop := 0#8 ∉ s ∧ Shows P p (s ++ [0#8])

/-- The difference of the first two bytes that differ, as unsigned numbers; 0 if there are none. -/
def firstDiff : List (BitVec 8) → List (BitVec 8) → Int
  | a :: as, b :: bs => if a = b then firstDiff as bs else (a.toNat : Int) - b.toNat
  | _, _ => 0

/-- The bytes of 32-bit wide characters, the low byte first. -/
def wideBytes (ws : List (BitVec 32)) : List (BitVec 8) :=
  ws.flatMap fun w => [w.extractLsb' 0 8, w.extractLsb' 8 8, w.extractLsb' 16 8, w.extractLsb' 24 8]

/-- The contract of `memcmp(p, q, n)`; ghost `(P, p, q, bs, cs)`, the lent memory, the arguments and the `n` bytes at each. -/
def memcmpSpec : Spec (SepProp × BitVec 64 × BitVec 64 × List (BitVec 8) × List (BitVec 8)) :=
  cExtern
    (fun (P, p, q, bs, cs) s => s.readReg64 .x0 = p ∧ s.readReg64 .x1 = q ∧ (s.readReg64 .x2).toNat = bs.length ∧
      cs.length = bs.length ∧ Shows P p bs ∧ Shows P q cs)
    (fun (P, _) => P)
    (fun (P, _, _, bs, cs) sf => ⌜(sf.readReg32 .x0).toInt.sign = (firstDiff bs cs).sign⌝ ∗ P)

/-- The contract of `memchr(p, c, n)`; ghost `(P, p, bs, c)`, `bs` the bytes there: all `n`, or fewer with a match among them. -/
def memchrSpec : Spec (SepProp × BitVec 64 × List (BitVec 8) × BitVec 32) :=
  cExtern
    (fun (P, p, bs, c) s => s.readReg64 .x0 = p ∧ s.readReg32 .x1 = c ∧ Shows P p bs ∧
      (bs.length = (s.readReg64 .x2).toNat ∨ bs.length < (s.readReg64 .x2).toNat ∧ c.setWidth 8 ∈ bs))
    (fun (P, _) => P)
    (fun (P, p, bs, c) sf =>
      ⌜sf.readReg64 .x0 = match bs.idxOf? (c.setWidth 8) with
        | some i => p + BitVec.ofNat 64 i
        | none => 0#64⌝ ∗ P)

/-- The contract of `strlen(p)`; ghost `(P, p, t)`, `t` the string. -/
def strlenSpec : Spec (SepProp × BitVec 64 × List (BitVec 8)) :=
  cExtern
    (fun (P, p, t) s => s.readReg64 .x0 = p ∧ ShowsStr P p t)
    (fun (P, _) => P)
    (fun (P, _, t) sf => ⌜(sf.readReg64 .x0).toNat = t.length⌝ ∗ P)

/-- The contract of `strcmp(p, q)`; ghost `(P, p, q, t, u)`, `t` and `u` the strings. -/
def strcmpSpec : Spec (SepProp × BitVec 64 × BitVec 64 × List (BitVec 8) × List (BitVec 8)) :=
  cExtern
    (fun (P, p, q, t, u) s => s.readReg64 .x0 = p ∧ s.readReg64 .x1 = q ∧ ShowsStr P p t ∧ ShowsStr P q u)
    (fun (P, _) => P)
    (fun (P, _, _, t, u) sf => ⌜(sf.readReg32 .x0).toInt.sign = (firstDiff (t ++ [0#8]) (u ++ [0#8])).sign⌝ ∗ P)

/-- The contract of `stpcpy(d, p)`; ghost `(P, d, p, t)`, `t` the string. -/
def stpcpySpec : Spec (SepProp × BitVec 64 × BitVec 64 × List (BitVec 8)) :=
  cExtern
    (fun (P, d, p, t) s => s.readReg64 .x0 = d ∧ s.readReg64 .x1 = p ∧ ShowsStr P p t)
    (fun (P, d, _, t) => memRegion d (t.length + 1) ∗ P)
    (fun (P, d, _, t) sf => ⌜sf.readReg64 .x0 = d + BitVec.ofNat 64 t.length⌝ ∗ (d ↦ₛ (t ++ [0#8])) ∗ P)

/-- The contract of `wcslen(p)`; ghost `(P, p, ws)`, `ws` the wide characters before the null one. -/
def wcslenSpec : Spec (SepProp × BitVec 64 × List (BitVec 32)) :=
  cExtern
    (fun (P, p, ws) s => s.readReg64 .x0 = p ∧ p.toNat % 4 = 0 ∧ 0#32 ∉ ws ∧ Shows P p (wideBytes (ws ++ [0#32])))
    (fun (P, _) => P)
    (fun (P, _, ws) sf => ⌜(sf.readReg64 .x0).toNat = ws.length⌝ ∗ P)

end Libc
