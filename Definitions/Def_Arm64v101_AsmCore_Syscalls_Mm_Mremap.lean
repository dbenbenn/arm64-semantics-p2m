/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/AsmCore/Syscalls/Mm/Mremap.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Common
public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Mm_Mmap

/-!
# Linux Virtual Memory `mremap` Syscall (`AsmCore.Syscalls.Mm.Mremap`)

Trusted model of the Linux `mremap` syscall (`mm/mremap.c`, `include/uapi/linux/mman.h`), defining
`Mem.remapRw`, `MREMAP_MAYMOVE`, and relational `execMremapRel`.
-/

@[expose] public section

namespace AsmCore

namespace Mem

/-- Move or resize a non-frozen `Perm.rw` range `[oldBase, oldBase + oldSize)` onto
    `[newBase, newBase + newSize)`:
    - frozen bytes (`(m.perm a).frozen`) are unconditionally preserved;
    - for any non-frozen byte `a` in `[newBase, newBase + newSize)` at offset
      `off := (a - newBase).toNat`, maps `some (some (Perm.rw, meta), b)` where for `off < oldSize`
      (`src := oldBase + off`) `b = m.read8 src` and `meta = { lazyFree := m.isLazyFree src,
      anon := m.isAnon src }`, and for `off ≥ oldSize` `b = 0#8` and `meta = {}`;
    - for any remaining non-frozen byte `a` in `[oldBase, oldBase + oldSize)`, unmaps (`none`);
    - all other bytes keep `m.cells a`. -/
def remapRw (m : Memory) (oldBase : BitVec 64) (oldSize : Nat)
    (newBase : BitVec 64) (newSize : Nat) : Memory :=
  ⟨fun a =>
    if (m.perm a).frozen then
      m.cells a
    else if (a - newBase).toNat < newSize then
      let off := (a - newBase).toNat
      let src := oldBase + BitVec.ofNat 64 off
      let b := if off < oldSize then m.read8 src else 0#8
      let vm : LinuxVmMeta := if off < oldSize then
        { lazyFree := m.isLazyFree src, anon := m.isAnon src }
      else {}
      some (some (Perm.rw, vm), b)
    else if (a - oldBase).toNat < oldSize then
      none
    else
      m.cells a⟩

end Mem

/-- `mremap` `flags` bit `MREMAP_MAYMOVE` (`1`, `include/uapi/linux/mman.h:8`). -/
def MREMAP_MAYMOVE : BitVec 64 := 1#64

/-- Relational `mremap(old_address, old_size, new_size, flags)` (`SYSCALL_DEFINE5(mremap)`,
    `do_mremap`, and `mremap_at` in `mm/mremap.c:1559,1641,1679,2022`), modeled for `flags == 0`
    (in-place resize) and `flags == MREMAP_MAYMOVE` (`1`) on a single mapped `Perm.rw` anonymous
    range. -/
def execMremapRel (abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState)
    (post : SyscallResult → Prop) : Prop :=
  let oldAddr := abi.untagAddr args.a0
  let oldLen  := args.a1.toNat
  let newLen  := args.a2.toNat
  let flags   := args.a3
  let vaLim   := abi.userVaLimit.toNat
  if flags != 0#64 && flags != MREMAP_MAYMOVE then
    post (SyscallResult.trap mem os "unmodeled mremap flags")
  else if oldAddr.toNat % PAGE_SIZE != 0 || newLen == 0 || !decide (newLen ≤ vaLim) then
    post (SyscallResult.retVal mem os (-EINVAL))
  else if oldLen == 0 || !decide (oldLen ≤ 2 ^ 64 - PAGE_SIZE) then
    post (SyscallResult.trap mem os "unmodeled mremap (old_size == 0)")
  else
    post (SyscallResult.retVal mem os (-ENOMEM)) ∨
    let oldAligned := pageAlignUp oldLen
    let newAligned := pageAlignUp newLen
    if !decide (oldAddr.toNat + oldAligned ≤ vaLim) then
      if !decide (oldAddr.toNat < vaLim) || mem.canMap oldAddr PAGE_SIZE then
        post (SyscallResult.retVal mem os EFAULT_RET)
      else if newAligned == oldAligned then
        post (SyscallResult.retVal mem os oldAddr)
      else if decide (newAligned < oldAligned) then
        post (SyscallResult.retVal mem os (-EINVAL))
      else
        post (SyscallResult.retVal mem os EFAULT_RET)
    else if !mem.allPerm (fun p => !p.frozen) oldAddr oldAligned then
      post (SyscallResult.trap mem os "mremap on frozen memory")
    else if mem.canMap oldAddr oldAligned then
      post (SyscallResult.retVal mem os EFAULT_RET)
    else if !mem.allPerm (· == some Perm.rw) oldAddr oldAligned then
      post (SyscallResult.trap mem os "unmodeled mremap (range not uniformly PROT_READ|PROT_WRITE)")
    else if !mem.allAnon oldAddr oldAligned then
      post (SyscallResult.trap mem os "unmodeled mremap on non-anonymous memory")
    else
      post (SyscallResult.retVal mem os EFAULT_RET) ∨
      let isStackVma := os.isStackByte oldAddr
      if flags == 0#64 then
        if decide (newAligned ≤ oldAligned) then
          let shrink := oldAligned - newAligned
          let shrinkData := mem.countDataRw os.isStackByte (oldAddr + BitVec.ofNat 64 newAligned) shrink
          let mem' := mem.remapRw oldAddr oldAligned oldAddr newAligned
          let os' := ((os.setPhysMemAvail (os.physMemAvail + oldAligned - newAligned)).setVmAccounting
            (os.totalVm - shrink) (os.dataVm - shrinkData)).clearStackRange (oldAddr + BitVec.ofNat 64 newAligned) shrink
          post (SyscallResult.retVal mem' os' oldAddr)
        else if !decide (oldAddr.toNat + newAligned ≤ vaLim) ||
            !mem.canMap (oldAddr + BitVec.ofNat 64 oldAligned) (newAligned - oldAligned) then
          post (SyscallResult.retVal mem os (-ENOMEM))
        else if os.rlimitAsExceeded (newAligned - oldAligned) ||
            (!isStackVma && os.rlimitDataExceeded (newAligned - oldAligned)) then
          post (SyscallResult.retVal mem os (-ENOMEM))
        else if !decide (newAligned ≤ os.physMemAvail + oldAligned) then
          post (SyscallResult.oom mem os)
        else
          let delta := newAligned - oldAligned
          let dataDelta := if isStackVma then 0 else delta
          let mem' := mem.remapRw oldAddr oldAligned oldAddr newAligned
          let os' := ((os.setPhysMemAvail (os.physMemAvail + oldAligned - newAligned)).setVmAccounting
            (os.totalVm + delta) (os.dataVm + dataDelta)).remapStackRange oldAddr oldAligned oldAddr newAligned isStackVma
          post (SyscallResult.retVal mem' os' oldAddr)
      else if decide (oldAligned < newAligned) &&
          (os.rlimitAsExceeded (newAligned - oldAligned) ||
            (!isStackVma && os.rlimitDataExceeded (newAligned - oldAligned))) then
        post (SyscallResult.retVal mem os (-ENOMEM))
      else
        let mUnmapped := mem.unmapNonFrozen oldAddr oldAligned
        let newTotal :=
          if decide (oldAligned ≤ newAligned) then os.totalVm + (newAligned - oldAligned)
          else os.totalVm - (oldAligned - newAligned)
        let newData :=
          if decide (oldAligned ≤ newAligned) then
            os.dataVm + (if isStackVma then 0 else newAligned - oldAligned)
          else
            os.dataVm - mem.countDataRw os.isStackByte (oldAddr + BitVec.ofNat 64 newAligned) (oldAligned - newAligned)
        (∃ newBase, ValidMmapAddr vaLim mUnmapped newBase newAligned ∧
          post (if !decide (newAligned ≤ os.physMemAvail + oldAligned) then
            SyscallResult.oom mem os
          else
            let mem' := mem.remapRw oldAddr oldAligned newBase newAligned
            let os' := ((os.setPhysMemAvail (os.physMemAvail + oldAligned - newAligned)).setVmAccounting
              newTotal newData).remapStackRange oldAddr oldAligned newBase newAligned isStackVma
            SyscallResult.retVal mem' os' newBase)) ∨
        ((¬ ∃ newBase, ValidMmapAddr vaLim mUnmapped newBase newAligned) ∧
          post (SyscallResult.retVal mem os (-ENOMEM)))

end AsmCore
