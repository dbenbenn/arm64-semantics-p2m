/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/AsmCore/Syscalls/Mm/Mprotect.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Common
public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Mm_Mmap

/-!
# Linux `mprotect` Syscall (`AsmCore.Syscalls.Mm.Mprotect`)

Defines `MMAP_PROT_RX` (`0x5`) and `execMprotect`, modeling Linux 7.3 `do_mprotect_pkey`
(`mm/mprotect.c:871`) for `PROT_NONE` and `PROT_READ | PROT_WRITE` on non-frozen mapped memory,
idempotent `PROT_READ | PROT_EXEC` on already-`Perm.rx` executable code pages, and one-way W^X
freezing (`Perm.rw` → `Perm.rx`) on initialized (`metaReadable`) writable mapped pages.

Soundness on both Linux 7.3 x86-64 and AArch64:
- Because `Perm.rx` is frozen (`Perm.frozen = true`, preserved by `Mem.KeepsFrozen`), a `Perm.rw`
  page has never been mapped executable before.
- On x86-64, D-cache and I-cache are hardware-coherent and the `mprotect` syscall boundary
  serializes instruction fetch, so newly frozen `Perm.rx` bytes are immediately executable.
- On AArch64, the ISA wrapper (`Arm64/Trusted/Syscalls/Mm/Mprotect.lean`) conservatively marks
  newly frozen `RW → RX` bytes `.dirty` in `CpuState.icache`, requiring the architectural
  userspace cache-maintenance sequence (`DC CVAU → DSB ISH → IC IVAU → DSB ISH → ISB`) after
  `mprotect` before instruction fetch (`CpuProgram.fetchState`) succeeds; fetching before `ISB`
  (or calling `__clear_cache` before `mprotect`) fails closed. Re-writable `RX → RW → RX` and
  `RWX` remain fail-closed across both ISAs.
-/

@[expose] public section

namespace AsmCore

/-- `mprotect` `prot` argument `PROT_READ | PROT_EXEC` (`0x5`,
    `include/uapi/asm-generic/mman-common.h:10,12`). -/
def MMAP_PROT_RX : BitVec 64 := 0x5#64

/-- Length in bytes of the longest contiguous prefix of fully-mapped `PAGE_SIZE`-byte pages
    starting at `addr`, bounded by `pages` pages. -/
def mappedPagePrefixAux (m : Memory) (addr : BitVec 64) : Nat → Nat
  | 0 => 0
  | pages + 1 =>
    if m.allPerm (·.mapped) addr PAGE_SIZE then
      PAGE_SIZE + mappedPagePrefixAux m (addr + BitVec.ofNat 64 PAGE_SIZE) pages
    else
      0

/-- Length in bytes of the longest contiguous prefix of fully-mapped `PAGE_SIZE`-byte pages
    within `[addr, addr + size)` (for page-aligned `size`). -/
def mappedPagePrefix (m : Memory) (addr : BitVec 64) (size : Nat) : Nat :=
  mappedPagePrefixAux m addr (size / PAGE_SIZE)

/-- Apply `mprotect` protection `prot` to a known-fully-mapped, page-aligned contiguous range
    `[addr, addr + span)` (`span > 0`, `mem.allPerm (·.mapped) addr span = true`), returning
    `retCode` (`0#64` when the full requested range is mapped, or `-ENOMEM` when `[addr, addr + span)`
    is the maximal mapped prefix preceding an unmapped hole in Linux 7.3 `do_mprotect_pkey`). -/
def execMprotectMapped (prot : BitVec 64) (mem : Memory) (os : LinuxOsState)
    (addr : BitVec 64) (span : Nat) (retCode : BitVec 64) : SyscallResult :=
  if prot == MMAP_PROT_RX then
    if mem.allPerm (· == some Perm.rx) addr span then
      SyscallResult.retVal mem os retCode
    else if mem.allPerm (· == some Perm.rw) addr span then
      if !mem.allMetaReadable addr span then
        SyscallResult.trap mem os "mprotect PROT_READ|PROT_EXEC on lazy-free memory"
      else
        let oldData := mem.countDataRw os.isStackByte addr span
        SyscallResult.retVal (mem.setPermNonFrozen addr span Perm.rx)
          (os.setVmAccounting os.totalVm (os.dataVm - oldData)) retCode
    else
      SyscallResult.trap mem os "mprotect PROT_READ|PROT_EXEC on non-RX memory"
  else if prot == MMAP_PROT_READ then
    if mem.allPerm (· == some Perm.ro) addr span then
      SyscallResult.retVal mem os retCode
    else if mem.allPerm (fun p => !p.frozen) addr span then
      if !mem.allMetaReadable addr span then
        SyscallResult.trap mem os "mprotect PROT_READ on lazy-free memory"
      else
        let oldData := mem.countDataRw os.isStackByte addr span
        SyscallResult.retVal (mem.setPermNonFrozen addr span Perm.ro)
          (os.setVmAccounting os.totalVm (os.dataVm - oldData)) retCode
    else
      SyscallResult.trap mem os "mprotect on frozen memory"
  else if !mem.allPerm (fun p => !p.frozen) addr span then
    SyscallResult.trap mem os "mprotect on frozen memory"
  else if prot == MMAP_PROT_NONE then
    let oldData := mem.countDataRw os.isStackByte addr span
    SyscallResult.retVal (mem.setPermNonFrozen addr span Perm.protNone)
      (os.setVmAccounting os.totalVm (os.dataVm - oldData)) retCode
  else
    let oldRw := mem.countRw addr span
    let needed := span - oldRw
    let oldData := mem.countDataRw os.isStackByte addr span
    let newData := mem.countDataMapped os.isStackByte addr span
    let dataGrow := newData - oldData
    if decide (dataGrow > 0) && os.rlimitDataExceeded dataGrow then
      if span > PAGE_SIZE then
        SyscallResult.trap mem os "mprotect multi-page RLIMIT_DATA failure may partially commit earlier VMAs"
      else
        SyscallResult.retVal mem os (-ENOMEM)
    else if !decide (needed ≤ os.physMemAvail) then
      SyscallResult.oom mem os
    else
      SyscallResult.retVal (mem.setPermNonFrozen addr span Perm.rw)
        ((os.setPhysMemAvail (os.physMemAvail - needed)).setVmAccounting os.totalVm (os.dataVm + dataGrow)) retCode

/-- `mprotect(addr, len, prot)` (`mm/mprotect.c:871` `do_mprotect_pkey`) for `PROT_NONE` (`0x0`),
    `PROT_READ` (`0x1`), `PROT_READ | PROT_WRITE` (`0x3`), and `PROT_READ | PROT_EXEC` (`0x5`).
    - When `[addr, addr + size)` is fully mapped, updates permissions across `[addr, addr + size)`
      and returns `0`:
      - `PROT_NONE` and `PROT_READ | PROT_WRITE` operate on non-frozen mapped memory;
      - `PROT_READ` is idempotent on already-`Perm.ro` pages and performs a one-way freeze
        (`Perm.rw` or `Perm.protNone` → `Perm.ro`) on initialized (`metaReadable`) non-frozen pages;
      - `PROT_READ | PROT_EXEC` is idempotent on already-`Perm.rx` code pages and performs a one-way
        W^X freeze (`Perm.rw` → `Perm.rx`) on initialized (`metaReadable`) writable pages.
    - When `[addr, addr + size)` encounters a page-aligned unmapped hole at offset `pref < size`,
      matches Linux `do_mprotect_pkey`: returns `-ENOMEM` immediately with no memory changes if
      `pref = 0` (`vma->vm_start > start`), or commits `[addr, addr + pref)` in address order and
      returns `-ENOMEM` if `0 < pref < size` (`vma->vm_start != nstart`). Sub-page partially mapped
      pages fail closed with `.trap`. -/
def execMprotect (abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) : SyscallResult :=
  let addr  := abi.untagAddr args.a0
  let len   := args.a1.toNat
  let prot  := args.a2
  let size  := pageAlignUp len
  let vaLim := abi.userVaLimit.toNat
  if prot != MMAP_PROT_NONE && prot != MMAP_PROT_READ && prot != MMAP_PROT_RW && prot != MMAP_PROT_RX then
    SyscallResult.trap mem os
      "unmodeled mprotect (only PROT_NONE, PROT_READ, PROT_READ|PROT_WRITE, and PROT_READ|PROT_EXEC)"
  else if addr.toNat % PAGE_SIZE != 0 then
    SyscallResult.retVal mem os (-EINVAL)
  else if len == 0 then
    SyscallResult.retVal mem os 0#64
  else if !decide (len ≤ 2 ^ 64 - PAGE_SIZE) || !decide (addr.toNat + size < 2 ^ 64) then
    SyscallResult.retVal mem os (-ENOMEM)
  else if !decide (addr.toNat + size ≤ vaLim) then
    SyscallResult.trap mem os "mprotect range exceeds user VA space"
  else if os.touchesUnfaultedStack mem addr size then
    SyscallResult.trap mem os "mprotect on unfaulted eager stack region"
  else if mem.allPerm (·.mapped) addr size then
    execMprotectMapped prot mem os addr size 0#64
  else if mem.canMap addr size then
    SyscallResult.retVal mem os (-ENOMEM)
  else
    let pref := mappedPagePrefix mem addr size
    if !mem.canMap (addr + BitVec.ofNat 64 pref) PAGE_SIZE then
      SyscallResult.trap mem os "mprotect on partially mapped range"
    else if pref == 0 then
      SyscallResult.retVal mem os (-ENOMEM)
    else
      execMprotectMapped prot mem os addr pref (-ENOMEM)

end AsmCore
