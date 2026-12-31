import Definitions.Def_Glibc_Base
import Definitions.Def_Musl_ExternHooks

/-!
# Building blocks for contracts of C library functions

- `readable frozen p bs`: the bytes `bs` at `p`, which a function may read but not write. C's `const T *` says nothing about who else may
  write, so both kinds of reading right in the semantics are allowed: `frozen` bytes (`p ↦ᵣ bs`) never change again and may be shared;
  others (`p ↦ₛ bs`) are owned by the caller, who gets them back unchanged.
- `cstr frozen p s`: a C string, the bytes `s` without a NUL, then a NUL (C17 7.1.1).
- `errnoSet ea`: `errno`, at `ea`, holds an error number, which is never 0 (C17 7.5).
-/

namespace Libc

open Arm64

/-- Bytes at `p` that may be read: `frozen` ones never change again, others are owned. -/
def readable (frozen : Bool) (p : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  if frozen then p ↦ᵣ bs else p ↦ₛ bs

/-- The C string `s` at `p`, with its NUL. -/
def cstr (frozen : Bool) (p : BitVec 64) (s : List (BitVec 8)) : SepProp :=
  ⌜0#8 ∉ s⌝ ∗ readable frozen p (s ++ [0#8])

/-- `errno`, at `ea`, holds an error number. -/
def errnoSet (ea : BitVec 64) : SepProp :=
  ∃∗ e : BitVec 32, ⌜e ≠ 0#32⌝ ∗ Glibc.errnoAt ea e

end Libc
