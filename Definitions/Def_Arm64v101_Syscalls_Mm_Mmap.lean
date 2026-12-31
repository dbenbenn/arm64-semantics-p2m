/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/Arm64/Trusted/Syscalls/Mm/Mmap.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Mm_Mmap
public import Definitions.Def_Arm64v101_Syscalls_Include_Uapi

/-!
# Linux Virtual Memory `brk`, `mmap`, & `munmap` Syscalls (`Arm64.Trusted.Syscalls.Mm.Mmap`)

Linux AArch64 syscall numbers (`SYS_BRK = 214`, `SYS_MUNMAP = 215`, `SYS_MMAP = 222`), re-exports
of shared VM helpers from `AsmCore.Syscalls.Mm.Mmap`, and AArch64 adapters (`ValidMmapAddr`,
`execMmapAt`, `execMmapRel`, `execMunmap`, `execBrk`).
-/

@[expose] public section

namespace Arm64

namespace Mem
export AsmCore.Mem (unmapNonFrozen setPermNonFrozen)
end Mem

export AsmCore (
  PAGE_SIZE pageAlignUp
  MMAP_PROT_NONE MMAP_PROT_READ MMAP_PROT_RW
  MAP_TYPE MAP_PRIVATE MAP_FIXED MAP_ANONYMOUS
  MAP_DENYWRITE MAP_EXECUTABLE MAP_NORESERVE MAP_POPULATE MAP_NONBLOCK MAP_STACK
  MAP_FIXED_NOREPLACE
  MMAP_FLAGS_PRIVATE_ANON MMAP_FLAGS_PRIVATE_ANON_STACK MMAP_FLAGS_PRIVATE_ANON_FIXED
  MMAP_FLAGS_PRIVATE_ANON_FIXED_NOREPLACE MMAP_ALLOWED_FLAGS_MASK mmapFlagsSupported
  MMAP_MIN_ADDR BRK_GUARD_GAP
)

/-- Linux AArch64 `__NR_brk` (`214`, `include/uapi/asm-generic/unistd.h`). -/
def SYS_BRK : BitVec 64 := 214#64

/-- Linux AArch64 `__NR_munmap` (`215`, `include/uapi/asm-generic/unistd.h`). -/
def SYS_MUNMAP : BitVec 64 := 215#64

/-- Linux AArch64 `__NR_mmap` (`222`, `include/uapi/asm-generic/unistd.h`). -/
def SYS_MMAP : BitVec 64 := 222#64

/-- Valid page-aligned unmapped placement `[base, base + size)` within `[MMAP_MIN_ADDR, USER_VA_LIMIT)`. -/
abbrev ValidMmapAddr (m : Memory) (base : BitVec 64) (size : Nat) : Prop :=
  AsmCore.ValidMmapAddr USER_VA_LIMIT m base size

/-- Post-state of an anonymous `mmap` placed at `base` for `size` bytes with protection
    `prot ∈ {PROT_NONE, PROT_READ | PROT_WRITE}` over `baseMem` (default `s.mem`) with `reclaimed`
    previously-committed `Perm.rw` bytes (default `0`), `oldMapped` previously-mapped bytes
    (default `0`), and `oldData` previously-accounted non-stack data bytes (default `0`). -/
def execMmapAt (s : State) (base : BitVec 64) (size : Nat) (prot : BitVec 64)
    (baseMem : Memory := s.mem) (reclaimed : Nat := 0) (oldMapped : Nat := 0)
    (oldData : Nat := 0) : State :=
  applySyscallResult s (AsmCore.execMmapAt s.mem s.os base size prot baseMem reclaimed oldMapped oldData)

/-- Relational anonymous private `mmap(addr, len, prot, flags, fd, 0)` (`SYS_MMAP = 222`). -/
def execMmapRel (s s' : State) : Prop :=
  AsmCore.execMmapRel arm64Abi (arm64Args s) s.mem s.os (fun r => s' = applySyscallResult s r)

/-- `munmap(addr, len)` (`SYS_MUNMAP = 215`). -/
def execMunmap (s : State) : State :=
  applySyscallResult s (AsmCore.execMunmap arm64Abi (arm64Args s) s.mem s.os)

/-- `brk(addr)` (`SYS_BRK = 214`). -/
def execBrk (s : State) : State :=
  applySyscallResult s (AsmCore.execBrk arm64Abi (arm64Args s) s.mem s.os)

end Arm64
