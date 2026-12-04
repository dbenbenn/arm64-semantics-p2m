import Definitions.Def_Libc_Pthread

/-!
# `pthread_key_create` drawing on the keys the C library can still create

POSIX.1-2024 lists for `pthread_key_create` the error `EAGAIN`: "The system lacked the necessary
resources to create another thread-specific data key, or the system-imposed limit on the total number
of keys per process {PTHREAD_KEYS_MAX} has been exceeded." This bundle gives that resource a name:
`PthreadKeys` is a `Libc.Pthread` (bundle `Libc_Pthread`) together with `keyFree`, the C library's
capacity for one more key, and the contract of `pthread_key_create(kp, d)` takes `keyFree` with the 4
bytes at `kp`: on success it turns them into the stored key `k` and the key's thread-specific data
`tsd k d NULL`; on failure (any nonzero error number) it gives both back, the 4 bytes unspecified.
A caller that creates several keys holds `keyFree` once per key.

The reliable form (`keyCreateFreeNoFailSpec`, return 0) is the hypothesis under which a caller's
failure branch is unreachable. It replaces `Libc.keyCreateNoFailSpec` of `Libc_Pthread`, whose
success post creates `tsd k d NULL` from the 4 bytes at `kp` alone; with `pthread_setspecific`
(reliable) and `pthread_getspecific` no `Libc.Pthread` meets all three. The other contracts of
`Libc_Pthread` (`pthread_once`, `pthread_getspecific`, `pthread_setspecific`, the mutexes) are used
as they are, on `T.toPthread`.
-/

namespace Libc

open Arm64 ProofLib VerifiedLibraries.Musl

/-- What a C library keeps for POSIX threads, seen from one thread, together with its capacity to
create thread-specific data keys. -/
structure PthreadKeys extends Pthread where
  /-- The C library can create one more thread-specific data key. -/
  keyFree : SepProp

/-- The contract of `pthread_key_create(kp, d)` for `T`; ghost `(kp, d)`: with the 4 bytes at `kp`
and `T.keyFree`, it returns 0 with a new key `k` stored at `kp`, created with destructor `d` and the
value `NULL` for the calling thread; or it returns an error number with the 4 bytes at `kp`
unspecified and `T.keyFree` back. -/
def keyCreateFreeSpec (T : PthreadKeys) : Spec (BitVec 64 × BitVec 64) :=
  cExtern
    (fun (kp, d) s => s.readReg64 .x0 = kp ∧ s.readReg64 .x1 = d)
    (fun (kp, _) => memRegion kp 4 ∗ T.keyFree)
    (fun (kp, d) sf =>
      let r := sf.readReg32 .x0
      if r = 0#32 then ∃∗ k : BitVec 32, (kp ↦₃₂ k) ∗ T.tsd k d 0#64
      else memRegion kp 4 ∗ T.keyFree)

/-- `keyCreateFreeSpec` for a reliable implementation: returns 0. -/
def keyCreateFreeNoFailSpec (T : PthreadKeys) : Spec (BitVec 64 × BitVec 64) :=
  let s := keyCreateFreeSpec T
  { s with post := fun g s0 sf => ⌜sf.readReg32 .x0 = 0#32⌝ ∗ s.post g s0 sf }

end Libc
