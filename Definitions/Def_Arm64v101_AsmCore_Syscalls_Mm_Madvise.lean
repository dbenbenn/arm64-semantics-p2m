/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/AsmCore/Syscalls/Mm/Madvise.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Common
public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Mm_Mmap

/-!
# Linux Virtual Memory `madvise` Syscall (`AsmCore.Syscalls.Mm.Madvise`)

Models the Linux `7.3` `madvise` syscall (`mm/madvise.c:2003` `do_madvise`), including:
- upfront `madvise_behavior_valid` validation (`mm/madvise.c:1527-1568`, `2003-2004`);
- synchronous `MADV_DONTNEED` and `MADV_DONTNEED_LOCKED` zero-fill (`Mem.zeroNonFrozen`,
  `mm/madvise.c:883,958,1369`; identical in the unlocked-page model);
- asynchronous `MADV_FREE` lazy-reclaim marking (`Mem.madvFreeNonFrozen`, `mm/madvise.c:808` and
  `mm/rmap.c:2078`);
- fork-inheritance and behavioral/THP/coredump/reclaim no-op hints (`MADV_NORMAL`, `MADV_RANDOM`,
  `MADV_SEQUENTIAL`, `MADV_WILLNEED`, `MADV_DONTFORK`, `MADV_DOFORK`, `MADV_HUGEPAGE`,
  `MADV_NOHUGEPAGE`, `MADV_DONTDUMP`, `MADV_DODUMP`, `MADV_WIPEONFORK`, `MADV_KEEPONFORK`,
  `MADV_COLD`, `MADV_PAGEOUT`, `mm/madvise.c:604,635,1381-1430`);
- relational `execMadviseRel` support for kernel-config- or fault-dependent advice values:
  `MADV_MERGEABLE` / `MADV_UNMERGEABLE` (`mm/ksm.c:3010`, `CONFIG_KSM`: `0 ∨ -EINVAL ∨ -ENOMEM ∨ -EINTR`),
  `MADV_COLLAPSE` (`mm/khugepaged.c`: `0 ∨ -EINVAL ∨ -ENOMEM ∨ -EBUSY ∨ -EAGAIN`), and
  `MADV_POPULATE_READ` / `MADV_POPULATE_WRITE` (`mm/madvise.c:965`, `mm/gup.c:1390`: `-EINVAL` on
  lacking `r`/`w` permission, else `0 ∨ -ENOMEM ∨ -EINTR`).
- `[INTENTIONAL_SCOPE]`: `MADV_GUARD_INSTALL` (`102`) and `MADV_GUARD_REMOVE` (`103`) remain
  fail-closed because Linux `7.3` unconditionally installs/clears guard PTE markers (`0`, not
  `-EINVAL`) which survive `mprotect` and are outside `LinuxVmMeta`; `MADV_REMOVE`, `MADV_HWPOISON`,
  and `MADV_SOFT_OFFLINE` also remain fail-closed.
-/

@[expose] public section

namespace AsmCore

namespace Mem

/-- Zero-fill all non-frozen mapped bytes in `[base, base + len)`, clearing `lazyFree := false` and
    preserving their protection bits (`m.perm`) and `anon` state; frozen and unmapped bytes (and
    bytes outside the range) are unchanged. Used for `madvise(..., MADV_DONTNEED)` and
    `madvise(..., MADV_DONTNEED_LOCKED)` on private anonymous memory (`mm/madvise.c:936`
    `madvise_dontneed_free`, which synchronously zaps PTEs so subsequent faults allocate fresh zero
    pages). Never touches frozen bytes. -/
def zeroNonFrozen (m : Memory) (base : BitVec 64) (len : Nat) : Memory :=
  ⟨fun a =>
    if (a - base).toNat < len && (m.perm a).mapped && !(m.perm a).frozen then
      some ((m.perm a).map (fun p => (p, { lazyFree := false, anon := m.isAnon a })), 0#8)
    else
      m.cells a⟩

/-- Mark all non-frozen mapped bytes in `[base, base + len)` with `lazyFree := true`, preserving
    their protection bits (`m.perm`), `anon` state, and byte values; frozen and unmapped bytes (and
    bytes outside the range) are unchanged. Used for `madvise(..., MADV_FREE)` on private anonymous
    memory (`mm/madvise.c:808` `madvise_free_single_vma`, where Linux `7.3` marks folios `lazyfree`
    so `ttu_anon_lazyfree_folio` may asynchronously reclaim unwritten pages to zero at any later
    point until dirtied by a store). Never touches frozen bytes. -/
def madvFreeNonFrozen (m : Memory) (base : BitVec 64) (len : Nat) : Memory :=
  ⟨fun a =>
    if (a - base).toNat < len && (m.perm a).mapped && !(m.perm a).frozen then
      some ((m.perm a).map (fun p => (p, { lazyFree := true, anon := m.isAnon a })), m.read8 a)
    else
      m.cells a⟩

end Mem

/-- Linux `madvise` `advice` constants (`include/uapi/asm-generic/mman-common.h:45-83`). -/
def MADV_NORMAL          : BitVec 64 := 0#64
def MADV_RANDOM          : BitVec 64 := 1#64
def MADV_SEQUENTIAL      : BitVec 64 := 2#64
def MADV_WILLNEED        : BitVec 64 := 3#64
def MADV_DONTNEED        : BitVec 64 := 4#64
def MADV_FREE            : BitVec 64 := 8#64
def MADV_DONTFORK        : BitVec 64 := 10#64
def MADV_DOFORK          : BitVec 64 := 11#64
def MADV_MERGEABLE       : BitVec 64 := 12#64
def MADV_UNMERGEABLE     : BitVec 64 := 13#64
def MADV_HUGEPAGE        : BitVec 64 := 14#64
def MADV_NOHUGEPAGE      : BitVec 64 := 15#64
def MADV_DONTDUMP        : BitVec 64 := 16#64
def MADV_DODUMP          : BitVec 64 := 17#64
def MADV_WIPEONFORK      : BitVec 64 := 18#64
def MADV_KEEPONFORK      : BitVec 64 := 19#64
def MADV_COLD            : BitVec 64 := 20#64
def MADV_PAGEOUT         : BitVec 64 := 21#64
def MADV_POPULATE_READ   : BitVec 64 := 22#64
def MADV_POPULATE_WRITE  : BitVec 64 := 23#64
def MADV_DONTNEED_LOCKED : BitVec 64 := 24#64
def MADV_COLLAPSE        : BitVec 64 := 25#64
def MADV_GUARD_INSTALL   : BitVec 64 := 102#64
def MADV_GUARD_REMOVE    : BitVec 64 := 103#64

/-- Deterministic `madvise(addr, len, advice)` (`mm/madvise.c:2003` `do_madvise`) on non-frozen
    mapped memory for deterministic advice values (`MADV_DONTNEED`, `MADV_DONTNEED_LOCKED`,
    `MADV_FREE`, `MADV_WIPEONFORK`, and no-op hints `MADV_NORMAL`, `MADV_RANDOM`,
    `MADV_SEQUENTIAL`, `MADV_WILLNEED`, `MADV_DONTFORK`, `MADV_DOFORK`, `MADV_HUGEPAGE`,
    `MADV_NOHUGEPAGE`, `MADV_DONTDUMP`, `MADV_DODUMP`, `MADV_KEEPONFORK`, `MADV_COLD`,
    `MADV_PAGEOUT`). -/
def execMadvise (abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) : SyscallResult :=
  let rawStart := args.a0
  let addr     := abi.untagAddr rawStart
  let len      := args.a1.toNat
  let advice   := (args.a2.truncate 32).signExtend 64
  let size     := pageAlignUp len
  let vaLim    := abi.userVaLimit.toNat
  let isBehaviorValid :=
    BitVec.ult advice 5#64 ||
    (!BitVec.ult advice 8#64 && BitVec.ult advice 26#64) ||
    (!BitVec.ult advice 100#64 && BitVec.ult advice 104#64)
  let isNoopHint :=
    advice == MADV_NORMAL || advice == MADV_RANDOM || advice == MADV_SEQUENTIAL ||
    advice == MADV_WILLNEED || advice == MADV_DONTFORK || advice == MADV_DOFORK ||
    advice == MADV_HUGEPAGE || advice == MADV_NOHUGEPAGE ||
    advice == MADV_DONTDUMP || advice == MADV_DODUMP || advice == MADV_KEEPONFORK ||
    advice == MADV_COLD || advice == MADV_PAGEOUT
  let isDontneed := advice == MADV_DONTNEED || advice == MADV_DONTNEED_LOCKED
  if !isBehaviorValid then
    SyscallResult.retVal mem os (-EINVAL)
  else if !isDontneed && advice != MADV_FREE &&
      advice != MADV_WIPEONFORK && !isNoopHint then
    SyscallResult.trap mem os "unmodeled madvise advice"
  else if rawStart.toNat % PAGE_SIZE != 0 || !decide (len ≤ 2 ^ 64 - PAGE_SIZE) ||
      !decide (rawStart.toNat + size < 2 ^ 64) then
    SyscallResult.retVal mem os (-EINVAL)
  else if len == 0 then
    SyscallResult.retVal mem os 0#64
  else if !decide (addr.toNat + size ≤ vaLim) then
    SyscallResult.trap mem os "madvise range exceeds user VA space"
  else if os.touchesUnfaultedStack mem addr size then
    SyscallResult.trap mem os "madvise on unfaulted eager stack region"
  else if !mem.allPerm (fun p => !p.frozen) addr size then
    SyscallResult.trap mem os "madvise on frozen memory"
  else if !mem.allPerm (·.mapped) addr size then
    if mem.canMap addr size then
      SyscallResult.retVal mem os (-ENOMEM)
    else
      SyscallResult.trap mem os "madvise on partially mapped range"
  else if (isDontneed || advice == MADV_FREE) && !mem.allAnon addr size then
    SyscallResult.trap mem os "madvise on non-anonymous memory"
  else if advice == MADV_WIPEONFORK && !mem.allAnon addr size then
    SyscallResult.retVal mem os (-EINVAL)
  else if isDontneed then
    SyscallResult.retVal (mem.zeroNonFrozen addr size) os 0#64
  else if advice == MADV_FREE then
    SyscallResult.retVal (mem.madvFreeNonFrozen addr size) os 0#64
  else
    SyscallResult.retVal mem os 0#64

/-- Relational `madvise(addr, len, advice)` (`mm/madvise.c:2003` `do_madvise`).
    Extends `execMadvise` with sound kernel-config- and fault-aware relational outcomes for:
    - `MADV_MERGEABLE` (`12`) / `MADV_UNMERGEABLE` (`13`): `0 ∨ -EINVAL ∨ -ENOMEM ∨ -EINTR` on any
      fully-mapped range (`CONFIG_KSM=y/n`, `mm/madvise.c:1544-1546`; `mm/ksm.c:3010-3058`
      `ksm_madvise` returns `0` on `!vma_ksm_compatible` or `-ENOMEM` on `__ksm_enter`/unshare OOM;
      `mm/ksm.c:625-709` `break_ksm_pmd_entry` returns `-ERESTARTSYS` → `-EINTR` on pending
      non-`SA_RESTART` signal);
    - `MADV_POPULATE_READ` (`22`) / `MADV_POPULATE_WRITE` (`23`): `-EINVAL` when any page lacks
      `r` / `w` permission (`mm/gup.c:1390` `check_vma_flags` under `FOLL_MADV_POPULATE`), traps on
      `lazyFree` pages (`[INTENTIONAL_SCOPE]`), else `0 ∨ -ENOMEM ∨ -EINTR` (`mm/madvise.c:965-1000`);
    - `MADV_COLLAPSE` (`25`): `0 ∨ -EINVAL ∨ -ENOMEM ∨ -EBUSY ∨ -EAGAIN` (`mm/khugepaged.c:3150`);
    and delegates every other advice value directly to `execMadvise`. -/
def execMadviseRel (abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState)
    (post : SyscallResult → Prop) : Prop :=
  let rawStart := args.a0
  let addr     := abi.untagAddr rawStart
  let len      := args.a1.toNat
  let advice   := (args.a2.truncate 32).signExtend 64
  let size     := pageAlignUp len
  let vaLim    := abi.userVaLimit.toNat
  if advice == MADV_MERGEABLE || advice == MADV_UNMERGEABLE ||
      advice == MADV_POPULATE_READ || advice == MADV_POPULATE_WRITE ||
      advice == MADV_COLLAPSE then
    if rawStart.toNat % PAGE_SIZE != 0 || !decide (len ≤ 2 ^ 64 - PAGE_SIZE) ||
        !decide (rawStart.toNat + size < 2 ^ 64) then
      post (SyscallResult.retVal mem os (-EINVAL))
    else if len == 0 then
      if advice == MADV_MERGEABLE || advice == MADV_UNMERGEABLE || advice == MADV_COLLAPSE then
        post (SyscallResult.retVal mem os 0#64) ∨ post (SyscallResult.retVal mem os (-EINVAL))
      else
        post (SyscallResult.retVal mem os 0#64)
    else if !decide (addr.toNat + size ≤ vaLim) then
      post (SyscallResult.trap mem os "madvise range exceeds user VA space")
    else if os.touchesUnfaultedStack mem addr size then
      post (SyscallResult.trap mem os "madvise on unfaulted eager stack region")
    else if !mem.allPerm (fun p => !p.frozen) addr size then
      post (SyscallResult.trap mem os "madvise on frozen memory")
    else if !mem.allPerm (·.mapped) addr size then
      if mem.canMap addr size then
        if advice == MADV_MERGEABLE || advice == MADV_UNMERGEABLE || advice == MADV_COLLAPSE then
          post (SyscallResult.retVal mem os (-ENOMEM)) ∨ post (SyscallResult.retVal mem os (-EINVAL))
        else
          post (SyscallResult.retVal mem os (-ENOMEM))
      else
        post (SyscallResult.trap mem os "madvise on partially mapped range")
    else if advice == MADV_MERGEABLE || advice == MADV_UNMERGEABLE then
      post (SyscallResult.retVal mem os 0#64) ∨
      post (SyscallResult.retVal mem os (-EINVAL)) ∨
      post (SyscallResult.retVal mem os (-ENOMEM)) ∨
      post (SyscallResult.retVal mem os (-EAGAIN)) ∨
      post (SyscallResult.retVal mem os (-EINTR))
    else if advice == MADV_COLLAPSE then
      post (SyscallResult.retVal mem os 0#64) ∨
      post (SyscallResult.retVal mem os (-EINVAL)) ∨
      post (SyscallResult.retVal mem os (-ENOMEM)) ∨
      post (SyscallResult.retVal mem os (-EBUSY)) ∨
      post (SyscallResult.retVal mem os (-EAGAIN))
    else if advice == MADV_POPULATE_READ then
      if !mem.allPerm (·.r) addr size then
        post (SyscallResult.retVal mem os (-EINVAL))
      else if !mem.allMetaReadable addr size then
        post (SyscallResult.trap mem os "madvise MADV_POPULATE_READ on lazy-free memory")
      else
        post (SyscallResult.retVal mem os 0#64) ∨
        post (SyscallResult.retVal mem os (-ENOMEM)) ∨
        post (SyscallResult.retVal mem os (-EINTR))
    else
      if !mem.allPerm (·.w) addr size then
        post (SyscallResult.retVal mem os (-EINVAL))
      else if !mem.allMetaReadable addr size then
        post (SyscallResult.trap mem os "madvise MADV_POPULATE_WRITE on lazy-free memory")
      else
        post (SyscallResult.retVal mem os 0#64) ∨
        post (SyscallResult.retVal mem os (-ENOMEM)) ∨
        post (SyscallResult.retVal mem os (-EINTR))
  else
    post (execMadvise abi args mem os)

end AsmCore
