module

public import Definitions.Def_Musl_ExternHooks

/-!
# Contract of `explicit_bzero`

A contract for `void explicit_bzero(void *s, size_t n)`, which writes zero to the `n` bytes at `s`
and returns nothing, written in the form of DeepMind's external C hook contracts (`cExtern`, as for
`cryptoMemsetSpec`): `s` in `x0`, `n` in `x1`; the callee owns the `n` bytes at `s` and may use
`externStack` bytes of stack below the caller's stack pointer; afterwards the `n` bytes at `s` are
zero. Nothing is promised about `x0` on return.
-/

@[expose] public section

namespace Libc

open Arm64 ProofLib VerifiedLibraries.Musl

/-- The contract of `explicit_bzero(s, n)`. -/
def explicitBzeroSpec : Spec (BitVec 64 × Nat) :=
  cExtern
    (fun (p, n) s => s.readReg64 .x0 = p ∧ (s.readReg64 .x1).toNat = n)
    (fun (p, n) => memRegion p n)
    (fun (p, n) _ => p ↦ₛ List.replicate n 0#8)

end Libc
