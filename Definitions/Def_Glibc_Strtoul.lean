module

public import Definitions.Def_Glibc_Base
public import Definitions.Def_Musl_ExternHooks

/-!
# Contract of glibc's `strtoul`

`unsigned long strtoul(const char *nptr, char **endptr, int base)` (glibc 2.41,
`stdlib/strtol_l.c`, the C11 7.22.1.4 conversion without the C23 `0b` prefix, which only
`__isoc23_strtoul` accepts): `nptr` in `x0`, `endptr` in `x1`, `base` in `w2`, the result in `x0`;
the callee may use `externStack` bytes of stack below the caller's stack pointer.

`strtoulRun isSpace s b` is glibc's computation on the string with bytes `s` and the base `b`, step
by step:
- a base other than `0` and `2`–`36` sets `errno` to `EINVAL`, returns `0` and leaves `*endptr` alone;
- leading bytes that the current locale classifies as white space (`isSpace`; the only use glibc makes
  of the locale here) are skipped, then one `+` or `-`;
- for base `0` or `16`, `0x` or `0X` is skipped and the base is `16`; otherwise, for base `0`, a
  leading `0` makes it `8` and anything else `10`;
- the longest run of digits follows (`0`–`9`, then `a`–`z` or `A`–`Z` for 10–35, as in the C locale,
  each below the base);
- with no digit, the result is `0`, `errno` is unchanged and `*endptr` is `nptr`, except that when
  the two bytes before the digits are `0` and `x` or `X` it points at that `x`;
- otherwise `*endptr` points past the last digit; a value of the digits above `2^64 - 1` returns
  `ULONG_MAX` and sets `errno` to `ERANGE`; else the value is returned, negated modulo `2^64` after a
  `-`, with `errno` unchanged.
-/

@[expose] public section

namespace Glibc

open Arm64 ProofLib VerifiedLibraries.Musl

/-- The value of the byte `c` as a digit in the C locale: `0`–`9` for `'0'`–`'9'`, `10`–`35` for
`'A'`–`'Z'` and for `'a'`–`'z'`; `none` for any other byte. -/
def digitOf (c : BitVec 8) : Option Nat :=
  let n := c.toNat
  if 48 ≤ n ∧ n ≤ 57 then some (n - 48)
  else if 65 ≤ n ∧ n ≤ 90 then some (n - 55)
  else if 97 ≤ n ∧ n ≤ 122 then some (n - 87)
  else none

/-- The value of the digits `ds`, most significant first, in base `b`. -/
def digitsValue (b : Nat) (ds : List Nat) : Nat :=
  ds.foldl (fun acc d => acc * b + d) 0

/-- The outcome of `strtoul`: the value returned, `errno` when the call sets it (`none`: unchanged),
and the offset from `nptr` that `*endptr` receives (`none`: `*endptr` is not written). -/
structure StrtoulOut where
  value : BitVec 64
  errno : Option (BitVec 32)
  endOfs : Option Nat

/-- glibc's `strtoul` on the string with bytes `s` (no NUL among them), base `base`, in a locale
whose white space is `isSpace` (see the module documentation). -/
def strtoulRun (isSpace : BitVec 8 → Bool) (s : List (BitVec 8)) (base : BitVec 32) : StrtoulOut :=
  let b := base.toInt
  if b < 0 ∨ b = 1 ∨ b > 36 then ⟨0, some EINVAL, none⟩ else
  let ws := (s.takeWhile isSpace).length
  let r := s.drop ws
  if r = [] then ⟨0, none, some 0⟩ else
  let sg := if r.head? = some 45#8 ∨ r.head? = some 43#8 then 1 else 0
  let neg := r.head? = some 45#8
  let r := r.drop sg
  let isX : Option (BitVec 8) → Bool := fun c => c = some 120#8 ∨ c = some 88#8
  let (pre, bb) : Nat × Nat :=
    if r.head? = some 48#8 then
      if (b = 0 ∨ b = 16) ∧ isX r[1]? then (2, 16)
      else if b = 0 then (0, 8) else (0, b.toNat)
    else if b = 0 then (0, 10) else (0, b.toNat)
  let ofs := ws + sg + pre
  let ds := ((s.drop ofs).map digitOf).takeWhile (fun d => d.any (· < bb))
  if ds = [] then
    let e := if 2 ≤ ofs ∧ isX s[ofs - 1]? ∧ s[ofs - 2]? = some 48#8 then ofs - 1 else 0
    ⟨0, none, some e⟩
  else
    let v := digitsValue bb (ds.map (·.getD 0))
    if 2 ^ 64 ≤ v then ⟨BitVec.allOnes 64, some ERANGE, some (ofs + ds.length)⟩
    else ⟨if neg then -(BitVec.ofNat 64 v) else BitVec.ofNat 64 v, none, some (ofs + ds.length)⟩

/-- The pointer `*endptr` holds after the call: `endptr = 0` names no cell; otherwise the eight bytes
at `endptr`, holding `w`. -/
def endCell (ep w : BitVec 64) : SepProp :=
  if ep = 0 then emp else ep ↦₆₄ w

/-- The contract of `strtoul(nptr, endptr, base)` in a locale whose white space is `isSpace`, with
the calling thread's `errno` at `ea`, ghost `(p, s, ep, w, b, e)`: entered with the NUL-terminated
string `s` at `p = nptr` (read-only), `ep = endptr` and, when `ep ≠ 0`, the pointer `w` at `ep`,
`base = b` and `errno = e`, it returns `(strtoulRun isSpace s b).value` in `x0`, with `errno` set as
`strtoulRun` says (else `e`), `*endptr = p + ofs` when `strtoulRun` gives an offset `ofs` (else `w`),
and the string unchanged. -/
def strtoulSpec (isSpace : BitVec 8 → Bool) (ea : BitVec 64) :
    Spec (BitVec 64 × List (BitVec 8) × BitVec 64 × BitVec 64 × BitVec 32 × BitVec 32) :=
  cExtern
    (fun (p, _, ep, _, b, _) st =>
      st.readReg64 .x0 = p ∧ st.readReg64 .x1 = ep ∧ st.readReg32 .x2 = b)
    (fun (p, s, ep, w, _, e) => cStringRO p s ∗ endCell ep w ∗ errnoAt ea e)
    (fun (p, s, ep, w, b, e) sf =>
      let o := strtoulRun isSpace s b
      ⌜sf.readReg64 .x0 = o.value⌝ ∗ cStringRO p s ∗
        endCell ep ((o.endOfs.map fun k => p + BitVec.ofNat 64 k).getD w) ∗
        errnoAt ea (o.errno.getD e))

end Glibc
