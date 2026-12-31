/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/AsmCore/Syscalls/Mm/Mmap.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Common

/-!
# Linux Virtual Memory `brk`, `mmap`, & `munmap` Syscalls (`AsmCore.Syscalls.Mm.Mmap`)

- **Layer / Role**: `AsmCore` Trusted Computing Base (`Role::Spec`, `CoreInitOnly`, definitions
  only, 0 theorems).
- **Linux `7.3` Upstream Sources**:
  - `mm/mmap.c:115` (`SYSCALL_DEFINE1(brk, unsigned long, brk)` -> `check_brk_limits` -> `do_brk_flags` / `do_brk_munmap`)
  - `mm/mmap.c:1661` (`SYSCALL_DEFINE6(mmap_pgoff)` / `ksys_mmap_pgoff` -> `vm_mmap_pgoff` -> `do_mmap`)
  - `mm/vma.c:1718` (`do_vmi_munmap` / `vm_munmap`, invoked from `mm/mmap.c` `SYSCALL_DEFINE2(munmap)`)
  - `include/uapi/asm-generic/mman-common.h:10` (`PROT_NONE = 0x0`, `PROT_READ | PROT_WRITE = 0x3`, `MAP_PRIVATE | MAP_ANONYMOUS = 0x22`, `MAP_STACK = 0x20000`, `MAP_FIXED = 0x10`)
  - `include/linux/mman.h:158` (`calc_vm_flag_bits`: `MAP_STACK` maps to advisory `VM_NOHUGEPAGE`)
-/

@[expose] public section

namespace AsmCore

namespace Mem

/-- Unmap all non-frozen bytes of `[base, base + len)` (they lose their cell); frozen bytes
    (`some Perm.ro`, `some Perm.rx`) and bytes outside the range are unchanged. Used for `munmap`
    (`do_vmi_munmap` in `mm/vma.c:1718`), which unmaps both `Perm.rw` and `Perm.protNone` pages
    while leaving already-unmapped holes unmapped. Never touches frozen bytes. -/
def unmapNonFrozen (m : Memory) (base : BitVec 64) (len : Nat) : Memory :=
  ⟨fun a => if (a - base).toNat < len && !(m.perm a).frozen then none else m.cells a⟩

/-- Set the permission of all non-frozen mapped bytes in `[base, base + len)` to `p`'s protection
    bits, preserving their byte values, `lazyFree` state, and `anon` state; frozen and unmapped
    bytes (and bytes outside the range) are unchanged. Used for `mprotect` transitions between
    `Perm.rw` and `Perm.protNone` (`mm/mprotect.c` `change_protection`, which updates PTE protection
    bits without clearing `folio_test_lazyfree` or changing VMA `vm_ops`). Never touches frozen bytes. -/
def setPermNonFrozen (m : Memory) (base : BitVec 64) (len : Nat) (p : Perm) : Memory :=
  ⟨fun a =>
    if (a - base).toNat < len && (m.perm a).mapped && !(m.perm a).frozen then
      some (some (p, { lazyFree := m.isLazyFree a, anon := m.isAnon a }), m.read8 a)
    else
      m.cells a⟩

end Mem

/-- Linux page size (4 KiB granule). -/
def PAGE_SIZE : Nat := 4096

/-- Round `n` up to a multiple of `PAGE_SIZE`. -/
def pageAlignUp (n : Nat) : Nat := (n + (PAGE_SIZE - 1)) / PAGE_SIZE * PAGE_SIZE

/-- `mmap` / `mprotect` `prot` argument `PROT_NONE` (`0x0`, `include/uapi/asm-generic/mman-common.h:16`). -/
def MMAP_PROT_NONE : BitVec 64 := 0x0#64

/-- `mmap` / `mprotect` `prot` argument `PROT_READ` (`0x1`, `include/uapi/asm-generic/mman-common.h:10`). -/
def MMAP_PROT_READ : BitVec 64 := 0x1#64

/-- `mmap` / `mprotect` `prot` argument `PROT_READ | PROT_WRITE` (`0x3`, `include/uapi/asm-generic/mman-common.h:10-11`). -/
def MMAP_PROT_RW : BitVec 64 := 0x3#64

/-- `mmap` `flags` bitmask `MAP_TYPE` (`0x0f`, `include/uapi/asm-generic/mman-common.h:21`). -/
def MAP_TYPE : BitVec 64 := 0x0f#64

/-- `mmap` `flags` sharing type `MAP_PRIVATE` (`0x02`, `include/uapi/linux/mman.h`). -/
def MAP_PRIVATE : BitVec 64 := 0x02#64

/-- `mmap` `flags` bit `MAP_FIXED` (`0x10`, `include/uapi/asm-generic/mman-common.h:22`). -/
def MAP_FIXED : BitVec 64 := 0x10#64

/-- `mmap` `flags` bit `MAP_ANONYMOUS` (`0x20`, `include/uapi/asm-generic/mman-common.h:23`). -/
def MAP_ANONYMOUS : BitVec 64 := 0x20#64

/-- Legacy ignored `mmap` `flags` bit `MAP_DENYWRITE` (`0x0800`, `include/uapi/asm-generic/mman.h:8`). -/
def MAP_DENYWRITE : BitVec 64 := 0x0800#64

/-- Legacy ignored `mmap` `flags` bit `MAP_EXECUTABLE` (`0x1000`, `include/uapi/asm-generic/mman.h:9`). -/
def MAP_EXECUTABLE : BitVec 64 := 0x1000#64

/-- Advisory `mmap` `flags` bit `MAP_NORESERVE` (`0x4000`, `include/uapi/asm-generic/mman.h:11`). -/
def MAP_NORESERVE : BitVec 64 := 0x4000#64

/-- Advisory prefault `mmap` `flags` bit `MAP_POPULATE` (`0x8000`, `include/uapi/asm-generic/mman-common.h:26`). -/
def MAP_POPULATE : BitVec 64 := 0x8000#64

/-- Advisory `mmap` `flags` bit `MAP_NONBLOCK` (`0x10000`, `include/uapi/asm-generic/mman-common.h:27`). -/
def MAP_NONBLOCK : BitVec 64 := 0x10000#64

/-- Advisory `mmap` `flags` bit `MAP_STACK` (`0x20000`, `include/uapi/asm-generic/mman-common.h:28`;
    maps only to advisory `VM_NOHUGEPAGE` in `include/linux/mman.h:158-159`). -/
def MAP_STACK : BitVec 64 := 0x20000#64

/-- `mmap` `flags` bit `MAP_FIXED_NOREPLACE` (`0x100000`, `include/uapi/asm-generic/mman-common.h:31`):
    like `MAP_FIXED`, except fails with `-EEXIST` instead of unmapping any existing mapping in
    `[addr, addr + size)` (`mm/mmap.c:365,419-422`). -/
def MAP_FIXED_NOREPLACE : BitVec 64 := 0x100000#64

/-- `mmap` `flags` argument `MAP_PRIVATE | MAP_ANONYMOUS` (`0x22`, `include/uapi/asm-generic/mman-common.h:20-23`). -/
def MMAP_FLAGS_PRIVATE_ANON : BitVec 64 := 0x22#64

/-- `mmap` `flags` argument `MAP_PRIVATE | MAP_ANONYMOUS | MAP_STACK` (`0x20022`). -/
def MMAP_FLAGS_PRIVATE_ANON_STACK : BitVec 64 := 0x20022#64

/-- `mmap` `flags` argument `MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED`
    (`0x32 = MMAP_FLAGS_PRIVATE_ANON ||| MAP_FIXED`). -/
def MMAP_FLAGS_PRIVATE_ANON_FIXED : BitVec 64 := 0x32#64

/-- `mmap` `flags` argument `MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE`
    (`0x100022 = MMAP_FLAGS_PRIVATE_ANON ||| MAP_FIXED_NOREPLACE`). -/
def MMAP_FLAGS_PRIVATE_ANON_FIXED_NOREPLACE : BitVec 64 := 0x100022#64

/-- Bitmask of `mmap` flags modeled for anonymous private mappings (`MAP_PRIVATE`, `MAP_ANONYMOUS`,
    `MAP_FIXED`, `MAP_FIXED_NOREPLACE`, plus advisory/ignored `MAP_STACK`, `MAP_NORESERVE`,
    `MAP_DENYWRITE`, `MAP_EXECUTABLE`, `MAP_POPULATE`, `MAP_NONBLOCK`). All other flag bits
    (`MAP_SHARED`, `MAP_GROWSDOWN`, `MAP_LOCKED`, `MAP_HUGETLB`, `MAP_SYNC`, `MAP_UNINITIALIZED`,
    `MAP_32BIT`, ...) fail closed. -/
def MMAP_ALLOWED_FLAGS_MASK : BitVec 64 :=
  MAP_PRIVATE ||| MAP_ANONYMOUS ||| MAP_FIXED ||| MAP_FIXED_NOREPLACE |||
  MAP_STACK ||| MAP_NORESERVE ||| MAP_DENYWRITE ||| MAP_EXECUTABLE |||
  MAP_POPULATE ||| MAP_NONBLOCK

/-- Whether `flags` selects an anonymous private mapping whose set bits all lie inside
    `MMAP_ALLOWED_FLAGS_MASK`. -/
def mmapFlagsSupported (flags : BitVec 64) : Bool :=
  (flags &&& MAP_TYPE) == MAP_PRIVATE &&
  (flags &&& MAP_ANONYMOUS) != 0#64 &&
  (flags &&& (~~~MMAP_ALLOWED_FLAGS_MASK)) == 0#64

/-- Lowest address at which the model starts any `mmap` / `mremap` mapping (`65536`): the
    `MAP_FIXED` lower bound in `execMmapRel` and the floor of non-fixed placements accepted by
    `ValidMmapAddr`. Linux refuses lower addresses to processes without `CAP_SYS_RAWIO`
    (`cap_mmap_addr` in `security/commoncap.c` checks `dac_mmap_min_addr`, the `vm.mmap_min_addr`
    sysctl; `CONFIG_LSM_MMAP_MIN_ADDR` adds a second bound). `65536` is the default
    `CONFIG_LSM_MMAP_MIN_ADDR`. -/
def MMAP_MIN_ADDR : Nat := 65536

/-- Valid page-aligned unmapped placement `[base, base + size)` for a non-fixed anonymous `mmap`
    or `mremap(..., MREMAP_MAYMOVE)` request of `size` bytes (`mm/mmap.c` `get_unmapped_area` ->
    `security_mmap_addr`): `size` is positive and `PAGE_SIZE`-aligned, `base` is `PAGE_SIZE`-aligned
    within `[MMAP_MIN_ADDR, vaLimit - size]`, and every byte in `[base, base + size)` is currently
    unmapped (`m.canMap base size = true`). -/
def ValidMmapAddr (vaLimit : Nat) (m : Memory) (base : BitVec 64) (size : Nat) : Prop :=
  0 < size ∧ size % PAGE_SIZE = 0 ∧
  MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
  base.toNat + size ≤ vaLimit ∧ m.canMap base size = true

/-- Post-state result of an anonymous `mmap` placed at `base` for `size` bytes with protection
    `prot ∈ {PROT_NONE, PROT_READ, PROT_READ | PROT_WRITE}` over `baseMem` (default `mem`) with
    `reclaimed` previously-committed `Perm.rw` bytes (default `0`) and `oldMapped`
    previously-mapped bytes (default `0`, non-zero only for `MAP_FIXED` overwrites). Enforces
    `RLIMIT_AS` (`PROT_NONE`, `PROT_READ`, and `PROT_READ | PROT_WRITE`) and `RLIMIT_DATA`
    (`PROT_READ | PROT_WRITE`) via `may_expand_vm` (`mm/vma.c:2575`, `mm/mmap.c:1351-1355`),
    returning `-ENOMEM` on limit exhaustion, and updates `os.totalVm` / `os.dataVm`. -/
def execMmapAt (mem : Memory) (os : LinuxOsState) (base : BitVec 64) (size : Nat)
    (prot : BitVec 64) (baseMem : Memory := mem) (reclaimed : Nat := 0) (oldMapped : Nat := 0)
    (oldData : Nat := 0) :
    SyscallResult :=
  if prot == MMAP_PROT_NONE then
    if decide (oldMapped < size) && os.rlimitAsExceeded (size - oldMapped) then
      SyscallResult.retVal mem os (-ENOMEM)
    else
      let mem' := (baseMem.mapZero base size).setPermNonFrozen base size Perm.protNone
      let os1 := if reclaimed == 0 then os else os.setPhysMemAvail (os.physMemAvail + reclaimed)
      let os' := (os1.setVmAccounting (os.totalVm + size - oldMapped) (os.dataVm - oldData)).clearStackRange base size
      SyscallResult.retVal mem' os' base
  else if prot == MMAP_PROT_READ then
    if decide (oldMapped < size) && os.rlimitAsExceeded (size - oldMapped) then
      SyscallResult.retVal mem os (-ENOMEM)
    else
      let mem' := (baseMem.mapZero base size).setPermNonFrozen base size Perm.ro
      let os1 := if reclaimed == 0 then os else os.setPhysMemAvail (os.physMemAvail + reclaimed)
      let os' := (os1.setVmAccounting (os.totalVm + size - oldMapped) (os.dataVm - oldData)).clearStackRange base size
      SyscallResult.retVal mem' os' base
  else if (decide (oldMapped < size) && os.rlimitAsExceeded (size - oldMapped)) ||
      os.rlimitDataExceeded (size - oldMapped) then
    SyscallResult.retVal mem os (-ENOMEM)
  else if !decide (size ≤ os.physMemAvail + reclaimed) then
    SyscallResult.oom mem os
  else
    let os' := ((os.setPhysMemAvail (os.physMemAvail + reclaimed - size)).setVmAccounting
      (os.totalVm + size - oldMapped) (os.dataVm + size - oldData)).clearStackRange base size
    SyscallResult.retVal (baseMem.mapZero base size) os' base

/-- Relational anonymous private `mmap(addr, len, prot, flags, fd, 0)` (`mm/mmap.c:1661`
    `ksys_mmap_pgoff` -> `do_mmap`) with `prot ∈ {PROT_NONE (0), PROT_READ (1),
    PROT_READ | PROT_WRITE (3)}` and `mmapFlagsSupported flags` (`MAP_PRIVATE | MAP_ANONYMOUS` plus
    any combination of `MAP_FIXED`, `MAP_FIXED_NOREPLACE`, `MAP_STACK`, `MAP_NORESERVE`,
    `MAP_DENYWRITE`, `MAP_EXECUTABLE`, `MAP_POPULATE`, `MAP_NONBLOCK`).
    Linux ignores `fd` for anonymous mappings, and so does the model. With `size := pageAlignUp len`
    and `vaLim := abi.userVaLimit.toNat`:
    - `[INTENTIONAL_SCOPE]`: other `prot`/`flags`/offset combinations are unmodeled and raise
      `.Exception` rather than being silently approximated;
    - `len = 0` returns `-EINVAL`, and `len > 2^64 - PAGE_SIZE` (`PAGE_ALIGN(len) == 0`) returns
      `-ENOMEM` (`mm/mmap.c:372-374`);
    - **with `MAP_FIXED_NOREPLACE`** (taking precedence over `MAP_FIXED` per `mm/mmap.c:365,419`):
      `addr + size > vaLim` returns `-ENOMEM` first, then unaligned `addr` returns `-EINVAL`
      (matching `__get_unmapped_area` in `mm/mmap.c`),
      `addr < MMAP_MIN_ADDR` rejects overlapping ranges (`!mem.canMap addr size`) with
      `-EPERM ∨ -EACCES ∨ -EEXIST` (covering `cap_mmap_addr`, LSM hooks, and
      `find_vma_intersection` across all `vm.mmap_min_addr` / capability configs) while keeping
      unmapped ranges below `MMAP_MIN_ADDR` fail-closed (`[INTENTIONAL_SCOPE]`), any overlapping
      mapping at `addr ≥ MMAP_MIN_ADDR` returns `-EEXIST` without modifying memory or OS state,
      and an unmapped range at `addr ≥ MMAP_MIN_ADDR` maps via `execMmapAt mem os addr size prot`;
    - **with `MAP_FIXED`** (without `MAP_FIXED_NOREPLACE`): `addr` must be page-aligned within
      `[MMAP_MIN_ADDR, vaLim - size]` and touch no frozen bytes; replaces `[addr, addr + size)`
      with zero-filled `Perm.protNone`, `Perm.ro`, or `Perm.rw` pages and adjusts
      `os.physMemAvail` accordingly;
    - **without `MAP_FIXED` / `MAP_FIXED_NOREPLACE`**, `[INTENTIONAL_OVERAPPROX]`:
      non-deterministically selects any `base` satisfying `ValidMmapAddr vaLim mem base size`, or
      transitions to `ExecStatus.OutOfMemory` when no free gap of `size` bytes exists in
      `[MMAP_MIN_ADDR, vaLim)`. -/
def execMmapRel (abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState)
    (post : SyscallResult → Prop) : Prop :=
  let len   := args.a1.toNat
  let prot  := args.a2
  let flags := args.a3
  let vaLim := abi.userVaLimit.toNat
  if (prot != MMAP_PROT_RW && prot != MMAP_PROT_NONE && prot != MMAP_PROT_READ) ||
      !mmapFlagsSupported flags ||
      args.a5 != 0#64 then
    post (SyscallResult.trap mem os "unmodeled mmap (only anonymous private mappings, PROT_NONE, PROT_READ, or PROT_READ|PROT_WRITE)")
  else if len == 0 then
    post (SyscallResult.retVal mem os (-EINVAL))
  else if !decide (len ≤ 2 ^ 64 - PAGE_SIZE) then
    post (SyscallResult.retVal mem os (-ENOMEM))
  else if (flags &&& MAP_FIXED_NOREPLACE) != 0#64 then
    let addr := args.a0
    let size := pageAlignUp len
    if !decide (addr.toNat + size ≤ vaLim) then
      post (SyscallResult.retVal mem os (-ENOMEM))
    else if addr.toNat % PAGE_SIZE != 0 then
      post (SyscallResult.retVal mem os (-EINVAL))
    else if addr.toNat < MMAP_MIN_ADDR then
      if !mem.canMap addr size then
        post (SyscallResult.retVal mem os (-EPERM)) ∨
        post (SyscallResult.retVal mem os (-EACCES)) ∨
        post (SyscallResult.retVal mem os (-EEXIST))
      else
        post (SyscallResult.trap mem os "unmodeled MAP_FIXED_NOREPLACE address below MMAP_MIN_ADDR")
    else if !mem.canMap addr size then
      post (SyscallResult.retVal mem os (-EEXIST))
    else
      post (execMmapAt mem os addr size prot)
  else if (flags &&& MAP_FIXED) != 0#64 then
    let addr := args.a0
    let size := pageAlignUp len
    if addr.toNat % PAGE_SIZE != 0 || addr.toNat < MMAP_MIN_ADDR ||
        !decide (addr.toNat + size ≤ vaLim) then
      post (SyscallResult.trap mem os "unmodeled MAP_FIXED address")
    else if !mem.allPerm (fun p => !p.frozen) addr size then
      post (SyscallResult.trap mem os "MAP_FIXED on frozen memory")
    else
      let oldMapped := mem.countPerm (·.mapped) addr size
      let oldData := mem.countDataRw os.isStackByte addr size
      let reclaimed := mem.countRw addr size
      post (execMmapAt mem os addr size prot (mem.unmapNonFrozen addr size) reclaimed oldMapped oldData)
  else
    let size := pageAlignUp len
    (∃ base, ValidMmapAddr vaLim mem base size ∧ post (execMmapAt mem os base size prot)) ∨
    ((¬ ∃ base, ValidMmapAddr vaLim mem base size) ∧ post (SyscallResult.oom mem os))

/-- `munmap(addr, len)` (`mm/mmap.c:1093` `vm_munmap` -> `mm/vma.c:1718` `do_vmi_munmap`).
    Untags `addr := abi.untagAddr args.a0`, and with `size := pageAlignUp len`:
    - if `addr` is not page-aligned, `len == 0`, or `[addr, addr + size)` exceeds `abi.userVaLimit`,
      returns `-EINVAL`;
    - `[INTENTIONAL_SCOPE]`: if `[addr, addr + size)` intersects any frozen byte, fails closed
      with `.Exception "munmap on frozen memory"`;
    - otherwise unmaps all non-frozen bytes in `[addr, addr + size)`, refunds
      `mem.countRw addr size` to `os.physMemAvail`, and returns `0`. -/
def execMunmap (abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) : SyscallResult :=
  let addr  := abi.untagAddr args.a0
  let len   := args.a1.toNat
  let size  := pageAlignUp len
  let vaLim := abi.userVaLimit.toNat
  if addr.toNat % PAGE_SIZE != 0 || len == 0 || !decide (addr.toNat + size ≤ vaLim) then
    SyscallResult.retVal mem os (-EINVAL)
  else if !mem.allPerm (fun p => !p.frozen) addr size then
    SyscallResult.trap mem os "munmap on frozen memory"
  else
    let unmappedTotal := mem.countPerm (·.mapped) addr size
    let unmappedData := mem.countDataRw os.isStackByte addr size
    let reclaimed := mem.countRw addr size
    let os' := ((os.setPhysMemAvail (os.physMemAvail + reclaimed)).setVmAccounting
      (os.totalVm - unmappedTotal) (os.dataVm - unmappedData)).clearStackRange addr size
    SyscallResult.retVal (mem.unmapNonFrozen addr size) os' 0#64

/-- `256`-page (`1 MiB = 1,048,576` B) virtual-address guard gap above `newPage` enforced by
    `execBrk` (`stack_guard_gap = 256UL << PAGE_SHIFT` in `mm/mmap.c:186` `vm_start_gap(next)`),
    subsuming both the 1-page `find_vma_intersection(mm, oldbrk, newbrk + PAGE_SIZE)` guard against
    ordinary VMAs and the 256-page `VM_GROWSDOWN` guard below the stack VMA. -/
def BRK_GUARD_GAP : Nat := 256 * PAGE_SIZE

/-- `brk(addr)` (`mm/mmap.c:115` `SYSCALL_DEFINE1(brk)` -> `do_brk_flags` / `do_brk_munmap`):
    query or adjust the program break deterministically. -/
def execBrk (abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) : SyscallResult :=
  let addr  := args.a0
  let vaLim := abi.userVaLimit.toNat
  if addr == 0#64 || addr.ult os.brkStart then
    SyscallResult.retVal mem os os.brk
  else if os.checkBrkDataRlimit addr then
    SyscallResult.retVal mem os os.brk
  else
    let oldPage := pageAlignUp os.brk.toNat
    let newPage := pageAlignUp addr.toNat
    if newPage == oldPage then
      SyscallResult.retVal mem (os.setBrk addr) addr
    else if newPage < oldPage then
      let shrinkBase := BitVec.ofNat 64 newPage
      let shrinkBytes := oldPage - newPage
      if mem.canMap shrinkBase shrinkBytes then
        SyscallResult.retVal mem os os.brk
      else if !mem.allPerm (fun p => !p.frozen) shrinkBase shrinkBytes then
        SyscallResult.trap mem os "brk shrink on frozen memory"
      else
        let unmappedTotal := mem.countPerm (·.mapped) shrinkBase shrinkBytes
        let unmappedData := mem.countDataRw os.isStackByte shrinkBase shrinkBytes
        let reclaimed := mem.countRw shrinkBase shrinkBytes
        let mem' := mem.unmapNonFrozen shrinkBase shrinkBytes
        let os' := (((os.setBrk addr).setPhysMemAvail (os.physMemAvail + reclaimed)).setVmAccounting
          (os.totalVm - unmappedTotal) (os.dataVm - unmappedData)).clearStackRange shrinkBase shrinkBytes
        SyscallResult.retVal mem' os' addr
    else
      let growBytes := newPage - oldPage
      if !decide (newPage + BRK_GUARD_GAP ≤ vaLim) ||
          !mem.canMap (BitVec.ofNat 64 oldPage) (growBytes + BRK_GUARD_GAP) then
        SyscallResult.retVal mem os os.brk
      else if os.rlimitAsExceeded growBytes || os.rlimitDataExceeded growBytes then
        SyscallResult.retVal mem os os.brk
      else if !decide (growBytes ≤ os.physMemAvail) then
        SyscallResult.oom mem os
      else
        let mem' := mem.mapZero (BitVec.ofNat 64 oldPage) growBytes
        let os' := (((os.setBrk addr).setPhysMemAvail (os.physMemAvail - growBytes)).setVmAccounting
          (os.totalVm + growBytes) (os.dataVm + growBytes)).clearStackRange (BitVec.ofNat 64 oldPage) growBytes
        SyscallResult.retVal mem' os' addr

end AsmCore
