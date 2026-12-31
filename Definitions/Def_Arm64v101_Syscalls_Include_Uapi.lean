/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/Arm64/Trusted/Syscalls/Include/Uapi.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Include_Abi
public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Include_Numbers
public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Fs_Path
public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Fs_Stat
public import Definitions.Def_Arm64v101_Linux_Program
public import Definitions.Def_Arm64v101_Syscalls_Include_Errno
public import Definitions.Def_Arm64v101_Pure_Bytes

/-!
# Shared AArch64 Linux UAPI Helpers, ABI Adapter, & Syscall Table Dispatcher

- **Layer / Role**: `Arm64` Trusted Computing Base (`Role::Spec`, definitions only, 0 theorems).
- **Linux `7.3` Upstream Sources**:
  - `arch/arm64/kernel/syscall.c:55` (`el0_svc_common`: reads `X8` syscall number, `X0..X5` args,
    writes return value to `X0`)
  - `include/uapi/asm-generic/unistd.h` (AArch64 generic syscall numbering)
  - `arch/arm64/include/asm/memory.h:100,287-294` (`TASK_SIZE_64 = 2^48`, `untagged_addr`)
  - `arch/arm64/include/uapi/asm/fcntl.h` (`O_DIRECTORY`, `O_NOFOLLOW`, `O_LARGEFILE`)
  - `arch/arm64/include/uapi/asm/signal.h` (`MINSIGSTKSZ = 5120`, `UAPI_SA_FLAGS`)
  - `include/uapi/asm-generic/stat.h` (128-byte `struct stat`)
- **Purpose & Key Exports**: Re-exports shared syscall UAPI constants (`SIM_TID`, `MAX_RW_COUNT`,
  `PATH_MAX`, `NAME_MAX`, `MAXSYMLINKS`) and pathname/sockaddr helpers (`decodeSockaddrIn?`,
  `decodeSockaddrInOrUnspec?`,
  `decodeCBytes`, `readCBytes`, `readCString`, `stripTrailingSlashes`, `checkOwnerPerm`,
  `resolveDirFd`, `resolveAtPath`), defines AArch64 ABI parameters (`USER_VA_LIMIT`,
  `untaggedAddr`, `O_DIRECTORY_W32`, `O_NOFOLLOW_W32`, `O_LARGEFILE_W32`, `MINSIGSTKSZ`,
  `UAPI_SA_FLAGS`, `encodeLinuxStat`, `arm64Abi`), AArch64 argument/result adapters (`arm64Args`,
  `applySyscallResult`), and the `SVC #0` `Reg.x8` table dispatcher (`Syscall.dispatch`).
-/

@[expose] public section

namespace Arm64

export AsmCore (
  SIM_TID INT_MAX MAX_RW_COUNT PATH_MAX NAME_MAX MAXSYMLINKS TIMESPEC_NSEC_OFF
  AT_FDCWD_W32 AT_SYMLINK_NOFOLLOW_W32 AT_EMPTY_PATH_W32 O_NONBLOCK_W32 O_CLOEXEC_W32
  readTimespec decodeSockaddrIn? decodeSockaddrInOrUnspec?
  decodeCBytes readCBytesAux readCBytes readCStringAux readCString
  stripTrailingSlashes checkOwnerPerm resolveDirFd resolveAtPath
  SyscallAbi SyscallArgs SyscallResult SyscallHandler SyscallHandlerRel
)

namespace SyscallResult
export AsmCore.SyscallResult (retVal trap oom halt)
end SyscallResult

/-- Upper bound of the 48-bit Linux AArch64 user virtual address space
    (`TASK_SIZE_64 = 2 ^ 48` under `CONFIG_ARM64_VA_BITS=48` / `TCR_EL1.T0SZ = 16` with 4 KiB
    pages, `arch/arm64/include/asm/memory.h:100`, `include/asm-generic/access_ok.h:31`
    `__access_ok`). -/
def USER_VA_LIMIT : Nat := 2 ^ 48

/-- Strip an AArch64 Top-Byte-Ignore (`TBI`) user-pointer tag per Linux `untagged_addr(addr)`
    (`arch/arm64/include/asm/memory.h:287-294`, `__addr &= sign_extend64(__addr, 55)`): clears
    bits `[63:56]` when bit `55` is `0` (user-half tagged pointers) and leaves `addr` unchanged
    when bit `55` is `1`. -/
def untaggedAddr (addr : BitVec 64) : BitVec 64 :=
  if addr.getLsbD 55 then addr else addr &&& 0x00ffffffffffffff#64

/-- AArch64 `openat` flag bits (`arch/arm64/include/uapi/asm/fcntl.h`). -/
def O_DIRECTORY_W32 : BitVec 32 := 0x04000#32
def O_NOFOLLOW_W32  : BitVec 32 := 0x08000#32
def O_LARGEFILE_W32 : BitVec 32 := 0x20000#32

/-- Minimum alternate signal stack size on Linux AArch64 (`MINSIGSTKSZ = 5120`,
    `arch/arm64/include/uapi/asm/signal.h:12`). -/
def MINSIGSTKSZ : Nat := 5120

/-- `UAPI_SA_FLAGS` mask on Linux AArch64 (`include/linux/signal_types.h:57`,
    `arch/arm64/include/uapi/asm/signal.h`). -/
def UAPI_SA_FLAGS : BitVec 64 := 0xDC000807#64

/-- Serialize a 128-byte little-endian Linux AArch64 `struct stat`
    (`include/uapi/asm-generic/stat.h:24`, `fs/stat.c:405` `cp_new_stat`). -/
abbrev encodeLinuxStat : InodeId → FsInode → Nat → List (BitVec 8) := AsmCore.encodeGenericStat

/-- Linux AArch64 `SyscallAbi` parameters supplied to the ISA-neutral `AsmCore.Syscalls.*` handlers. -/
abbrev arm64Abi : AsmCore.SyscallAbi where
  userVaLimit := BitVec.ofNat 64 USER_VA_LIMIT
  untagAddr   := untaggedAddr
  oDirectory  := O_DIRECTORY_W32.zeroExtend 64
  oNofollow   := O_NOFOLLOW_W32.zeroExtend 64
  oLargefile  := O_LARGEFILE_W32.zeroExtend 64
  encodeStat    := encodeLinuxStat
  encodeDevStat := AsmCore.encodeGenericDevStat
  minSigStkSz      := BitVec.ofNat 64 MINSIGSTKSZ
  uapiSaFlags      := UAPI_SA_FLAGS
  epollEventLayout := .natural16

/-- Extract Linux AArch64 syscall arguments (`X0..X5` and `SP`) from `s : State`. -/
abbrev arm64Args (s : State) : AsmCore.SyscallArgs where
  a0 := s.readReg64 Reg.x0
  a1 := s.readReg64 Reg.x1
  a2 := s.readReg64 Reg.x2
  a3 := s.readReg64 Reg.x3
  a4 := s.readReg64 Reg.x4
  a5 := s.readReg64 Reg.x5
  sp := s.sp

/-- Apply an ISA-neutral `AsmCore.SyscallResult` back to AArch64 `State` (updating `mem`, `os`,
    non-`.Running` `status`, return register `X0` when `r.writeRet`, and `PC += 4` when
    `r.advancePc`). -/
abbrev applySyscallResult (s : State) (r : AsmCore.SyscallResult) : State :=
  { s with
    regs   := if r.writeRet then s.regs.write 0#5 r.ret else s.regs
    pc     := if r.advancePc then s.pc + 4#64 else s.pc
    mem    := r.mem
    os     := r.os
    status := match r.status with | .Running => s.status | st => st }

/-- Lift a deterministic ISA-neutral `AsmCore.SyscallHandler` to `State → State`. -/
abbrev liftHandler (h : AsmCore.SyscallHandler) (s : State) : State :=
  applySyscallResult s (h arm64Abi (arm64Args s) s.mem s.os)

/-- Lift a relational ISA-neutral `AsmCore.SyscallHandlerRel` to `State → State → Prop`. -/
abbrev liftRel (h : AsmCore.SyscallHandlerRel) (s s' : State) : Prop :=
  h arm64Abi (arm64Args s) s.mem s.os (fun r => s' = applySyscallResult s r)

/-- Lift an ISA-neutral `(nr, SyscallHandlerRel)` table into an AArch64 `(nr, SyscallRel)` table. -/
abbrev liftTable (table : List (BitVec 64 × AsmCore.SyscallHandlerRel)) :
    List (BitVec 64 × SvcRel LinuxOsState LinuxVmMeta) :=
  table.map fun (nr, h) => (nr, liftRel h)

namespace Syscall

/-- Relational Linux AArch64 supervisor-call handler (`SvcRel LinuxOsState LinuxVmMeta`). -/
abbrev SyscallRel := SvcRel LinuxOsState LinuxVmMeta

/-- Dispatch a Linux AArch64 supervisor call (`SVC #0`, `arch/arm64/kernel/syscall.c:55`
    `el0_svc_common`) on `X8` over an explicit `(nr, rel)` table.
    - `[INTENTIONAL_SCOPE]`: Any syscall number absent from `table` fails closed with
      `.Exception "unmodeled syscall (svc)"`. -/
def dispatch (table : List (BitVec 64 × SyscallRel)) (s s' : State) : Prop :=
  match table.find? (·.1 == s.readReg64 Reg.x8) with
  | some (_, h) => h s s'
  | none        => s' = s.setStatus (.Exception "unmodeled syscall (svc)")

end Syscall

end Arm64
