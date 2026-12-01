import Definitions.Def_Arm64_Spec_Hoare

/-!
# Memory owned by a contract lies in the AArch64 Linux user address space

The semantics' memory is a flat space of `2^64` byte addresses, and a region `[base, base + len)`
wraps modulo `2^64` (`InRegion`). A contract that bounds no address therefore admits buffers that
cross `2^63` or wrap past `2^64`. No Linux process has such a buffer: the semantics' loader
(`regionAlignedValid`, bundle `Arm64_Process_Loader`) and `mmap` (bundle `Arm64_Syscalls_Mm_Mmap`)
map nothing at or above `2^48`.

`within P` is `P` with every byte of its heap below `2^48`: the bytes it owns (`phys`) and the bytes
whose mapping it reserves (`mapped`). `Spec.within S` asks that of the precondition of `S`. The bound
is on the precondition's own heap, not on the whole memory, so a caller re-establishes it for a
callee from what it owns.
-/

namespace UserSpace

open Arm64

/-- The address `a` is below `2^48`. -/
def Addr (a : BitVec 64) : Prop :=
  a.toNat < 2 ^ 48

/-- The `n` bytes from `a` end at or below `2^48`, with no wrap: `a.toNat + n ≤ 2^48`. -/
def Range (a : BitVec 64) (n : Nat) : Prop :=
  a.toNat + n ≤ 2 ^ 48

/-- Every byte the heap `h` owns or reserves is below `2^48`. -/
def HeapOk (h : Heap) : Prop :=
  ∀ a, ((h.phys a).isSome = true ∨ h.mapped a = true) → Addr a

/-- `P`, on a heap whose every byte is below `2^48`. -/
def within (P : SepProp) : SepProp :=
  ⟨fun h => P.holds h ∧ HeapOk h⟩

/-- `S` with `within` applied to its precondition; the other fields are those of `S`. -/
def Spec.within {α : Type} (S : Spec α) : Spec α :=
  { S with pre := fun x s0 => UserSpace.within (S.pre x s0) }

end UserSpace
