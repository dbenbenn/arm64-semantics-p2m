/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/Arm64/Trusted/Syscalls/Alloc.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Alloc
public import Definitions.Def_Arm64v101_Syscalls_Include_Uapi
public import Definitions.Def_Arm64v101_Syscalls_Mm_Mmap
public import Definitions.Def_Arm64v101_Syscalls_Mm_Mprotect
public import Definitions.Def_Arm64v101_Syscalls_Mm_Mremap
public import Definitions.Def_Arm64v101_Syscalls_Mm_Madvise

/-!
# Virtual-Memory Allocator Syscalls

Re-exports the Linux `7.3` virtual-memory syscall models and bundles them into
`Syscall.allocTable` and `Syscall.alloc`:
- [`Arm64.Trusted.Syscalls.Mm.Mmap`](Mm/Mmap.lean) (`mm/mmap.c`, `mm/vma.c`: `brk`, `munmap`, `mmap`)
- [`Arm64.Trusted.Syscalls.Mm.Mprotect`](Mm/Mprotect.lean) (`mm/mprotect.c`: `mprotect`)
- [`Arm64.Trusted.Syscalls.Mm.Mremap`](Mm/Mremap.lean) (`mm/mremap.c`: `mremap`)
- [`Arm64.Trusted.Syscalls.Mm.Madvise`](Mm/Madvise.lean) (`mm/madvise.c`: `madvise`)
-/

@[expose] public section

namespace Arm64

/-- Linux AArch64 syscall numbers for the `Alloc` virtual-memory family. -/
def arm64AllocNrs : AsmCore.AllocNrs where
  brk      := SYS_BRK
  munmap   := SYS_MUNMAP
  mremap   := SYS_MREMAP
  mmap     := SYS_MMAP
  mprotect := SYS_MPROTECT
  madvise  := SYS_MADVISE

namespace Syscall

/-- Dispatch table for the virtual-memory allocator family (`brk`, `munmap`, `mremap`, `mmap`,
    `mprotect`, `madvise`), substituting AArch64 `execMprotect` so one-way W^X freezes
    (`Perm.rw → Perm.rx`) mark `CpuState.icache` dirty. -/
def allocTable : List (BitVec 64 × SyscallRel) :=
  AsmCore.Syscall.overrideEntry SYS_MPROTECT (SvcRel.ofFn execMprotect)
    (liftTable (AsmCore.Syscall.allocTable arm64AllocNrs))

/-- Bundle permitting virtual-memory allocator syscalls (`6` syscalls). -/
def alloc : SyscallRel := dispatch allocTable

end Syscall

end Arm64
