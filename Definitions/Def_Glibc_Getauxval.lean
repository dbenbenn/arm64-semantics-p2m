module

public import Definitions.Def_Glibc_Base
public import Definitions.Def_Musl_ExternHooks

/-!
# Contract of glibc's `getauxval`

`unsigned long getauxval(unsigned long type)` (glibc 2.41, `misc/getauxval.c`): `type` in `x0`, the
result in `x0`; the callee may use `externStack` bytes of stack below the caller's stack pointer.

The parameter `aux` is what glibc answers for each type: `aux t = some v` when glibc has a value `v`
for `t`, `none` when it has none. For `AT_HWCAP` (16) and `AT_HWCAP2` (26) glibc answers from its own
copies of the two words, so for glibc `aux 16` and `aux 26` are always `some`; for any other type `aux`
is the first entry of that type in the process's auxiliary vector. For a type with a value, the call
returns it and leaves `errno` unchanged; for a type without one, it returns `0` and sets `errno` to
`ENOENT`.
-/

@[expose] public section

namespace Glibc

open Arm64 ProofLib VerifiedLibraries.Musl

/-- `errno` after `getauxval(t)`, entered with `errno = e`: unchanged when `aux t` has a value,
`ENOENT` otherwise. -/
def auxErrno (aux : BitVec 64 → Option (BitVec 64)) (t : BitVec 64) (e : BitVec 32) : BitVec 32 :=
  if (aux t).isSome then e else ENOENT

/-- The contract of `getauxval(type)` for the answers `aux`, with the calling thread's `errno` at
`ea`, ghost `(t, e)`: entered with `type = t` and `errno = e`, it returns `(aux t).getD 0` in `x0`,
with `errno = auxErrno aux t e`. -/
def getauxvalSpec (aux : BitVec 64 → Option (BitVec 64)) (ea : BitVec 64) :
    Spec (BitVec 64 × BitVec 32) :=
  cExtern
    (fun (t, _) s => s.readReg64 .x0 = t)
    (fun (_, e) => errnoAt ea e)
    (fun (t, e) sf => ⌜sf.readReg64 .x0 = (aux t).getD 0⌝ ∗ errnoAt ea (auxErrno aux t e))

end Glibc
