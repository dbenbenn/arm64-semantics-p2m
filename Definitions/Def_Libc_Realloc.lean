import Definitions.Def_Libc_Common
import Definitions.Def_Libc_Malloc

/-!
# Contracts of `realloc` and `strdup`

They extend `Def_Libc_Malloc` and use its allocator `A`, its blocks and its `errno` at `ea`. They state what C17 (7.22.3.5)
and POSIX.1-2024 document, so that any C library conforming to both meets them; the sources of glibc 2.41 and musl 1.2.5 were read against them.

`realloc(p, n)`, where `p` is null or a live block of the same allocator holding `bs`:
- A block: `n` bytes that start with the old content, up to the smaller of the two sizes; the rest is unspecified. The old block is gone. The new
  one may lie at the same address.
- Null, and `n ≠ 0`: the old block is untouched, and `errno` holds an error number (POSIX).
- Null, and `n = 0`: the old block is either untouched, and then `errno` holds an error number (POSIX), or freed, and then `errno` is
  unspecified. So a caller that set `errno` to 0 and finds 0 knows that the block is gone; one that finds another value knows nothing. C17
  leaves this case to the implementation, C23 makes it undefined, and glibc frees the block and leaves `errno` alone.
- A null `p` makes it `malloc(n)`.

`strdup(p)`: a new block holding the string and its NUL, or null with an error number in `errno`. The string is unchanged.

As with `malloc`, both may end the process for lack of memory, and `errno` is unspecified after success.
-/

namespace Libc

open Arm64 ProofLib VerifiedLibraries.Musl

/-- What the caller of `realloc(p, _)` hands over: nothing if `p` is null, otherwise the live block at `p` with its bytes `bs`. -/
def reallocOld (A : Arm64.Allocator) (p : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  if p = 0#64 then emp else A.live p bs.length ∗ (p ↦ₛ bs)

/-- The contract of `realloc(p, n)`; ghost `(p, bs, n)`, `bs` the content of the old block, empty if `p` is null. -/
def reallocSpec (A : Arm64.Allocator) (ea : BitVec 64) : Spec (BitVec 64 × List (BitVec 8) × Nat) :=
  Spec.allowOom <| cExtern
    (fun (p, bs, n) s => s.readReg64 .x0 = p ∧ (s.readReg64 .x1).toNat = n ∧ (p = 0#64 → bs = []))
    (fun (p, bs, _) => A.pool ∗ errnoAny ea ∗ reallocOld A p bs)
    (fun (p, bs, n) sf =>
      let q := sf.readReg64 .x0
      A.pool ∗
        (if q = 0#64 then
          (if n = 0 then ∃∗ freed : Bool, (if freed then errnoAny ea else errnoSet ea ∗ reallocOld A p bs)
          else errnoSet ea ∗ reallocOld A p bs)
        else errnoAny ea ∗ ∃∗ new : List (BitVec 8), ⌜new.length = n ∧ bs.take n <+: new⌝ ∗ blockWith A q new))

/-- The contract of `strdup(p)`; ghost `(frozen, p, t)`, `t` the string. -/
def strdupSpec (A : Arm64.Allocator) (ea : BitVec 64) : Spec (Bool × BitVec 64 × List (BitVec 8)) :=
  Spec.allowOom <| cExtern
    (fun (_, p, _) s => s.readReg64 .x0 = p)
    (fun (frozen, p, t) => A.pool ∗ errnoAny ea ∗ cstr frozen p t)
    (fun (frozen, p, t) sf =>
      let q := sf.readReg64 .x0
      A.pool ∗ cstr frozen p t ∗
        (if q = 0#64 then errnoSet ea else errnoAny ea ∗ blockWith A q (t ++ [0#8])))

/-- `reallocSpec` for a reliable allocator (`mallocNoFailSpec`): a nonzero size never gives null. -/
def reallocNoFailSpec (A : Arm64.Allocator) (ea : BitVec 64) : Spec (BitVec 64 × List (BitVec 8) × Nat) :=
  let s := reallocSpec A ea
  { s with post := fun g s0 sf => ⌜g.2.2 ≠ 0 → sf.readReg64 .x0 ≠ 0#64⌝ ∗ s.post g s0 sf }

/-- `strdupSpec` for a reliable allocator: never null. -/
def strdupNoFailSpec (A : Arm64.Allocator) (ea : BitVec 64) : Spec (Bool × BitVec 64 × List (BitVec 8)) :=
  let s := strdupSpec A ea
  { s with post := fun g s0 sf => ⌜sf.readReg64 .x0 ≠ 0#64⌝ ∗ s.post g s0 sf }

end Libc
