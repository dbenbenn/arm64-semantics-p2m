/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/Arm64/Trusted/Linux/Effects.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_AsmCore_Linux_Effects
public import Definitions.Def_Arm64v101_ISA_Semantics
public import Definitions.Def_Arm64v101_Linux_Program
public import Definitions.Def_Arm64v101_Syscalls_Include_Uapi

/-!
# Minimal Execution Effect Traces (`Arm64.Trusted.Linux.Effects`)

- **Layer / Role**: `Arm64` Trusted Computing Base (`Role::Spec`, `CoreInitOnly`, definitions only,
  0 theorems). Imports **only** `AsmCore.Linux.Effects`, `Arm64.Trusted.ISA.Semantics`,
  `Arm64.Trusted.Linux.Program`, and `Arm64.Trusted.Syscalls.Include.Uapi` (no syscall handler
  implementations).
- **Purpose**: Instantiates the ISA-agnostic effect-trace vocabulary (`AsmCore.Linux.Effects`) for
  AArch64 (`Effect := AsmCore.Effect RegWidth`) and tracks the minimal per-step `Effect` trace over
  `Arm64.Step` shared simultaneously by three properties, without modifying `State`, `Eval`, or
  `Step`:
  1. **Constant-time crypto** (`ctTrace?`, `ctTraceEquiv`): fetched `pc`, conditional branch
     outcomes (`.branch`), memory read/write addresses and widths (CPU loads/stores and kernel
     user-buffer transfers), data values read or written while `PSTATE.DIT = 0` or by instructions
     outside Armv8.4-A `FEAT_DIT` (`.nonDit`, matching the official ARM A64 XML
     `ISA_A64_xml_A_profile-2026-06` `<operationalnotes>` for `ARMARM_BEICCDDAB3` "About
     PSTATE.DIT": `CRC32*`/`CRC32C*` are DIT-covered, while `CAS*`, `SWP*`, literal loads,
     `MRS`/`MSR`, `DC ZVA`, bitwise `FMOV (general)`, and saturating/rounding-halving/reciprocal-
     estimate AdvSIMD ops are not), integer division opcode and operands (`.divOp` for
     `UDIV`/`SDIV`), modeled syscall scalar arguments and dereferenced pointer metadata (`.svcObs`),
     external syscall metadata (with written output byte values erased), and `.varTime` for
     unmodeled variable-latency steps (scalar & vector floating-point arithmetic/conversions,
     unallocated or unmodeled SIMD sub-opcodes and system registers, and unmodeled/pointer-blind
     syscalls or `fcntl`/`ioctl` commands). `ctTraceEquiv` is a partial equivalence relation in
     which `.varTime` never compares equivalent to any event, including itself.
  2. **Equivalence including external syscalls** (`syscallTrace`): logical per-syscall events
     (`SyscallEvent`) where physical pointers are replaced by pointed-to logical data (`write`,
     `pwrite64`, `sendto`, and `recvfrom` record logical bytes for external-I/O specifications
     while `ctEffect?` erases payload byte values for constant-time leakage; path-taking syscalls
     record dereferenced pathnames), environment-input syscalls (`read`, `pread64`, `fstat`,
     `statx`, `readlinkat`, `getdents64`, `clock_gettime`, `getrandom`) omit returned input data so
     equal-length reads are equal even when input bytes differ, and process-internal syscalls
     (`brk`, `mmap`, signals, `futex`, ...) are omitted. Plain equality
     `syscallTrace tr₁ = syscallTrace tr₂` expresses logical syscall equivalence.
  3. **Memory-access volume bounds** (`memAccessBytes`): total bytes read or written across
     `.memRead` and `.memWrite` events (the suggested projection for algorithmic performance bounds).
-/

set_option autoImplicit false

@[expose] public section

namespace Arm64

/-! ## 1. Logical External Syscall Events (`SyscallEvent`) & Minimal Architectural Effect (`Effect`) -/

export AsmCore (
  SyscallEvent
  readLogicalCStringAux readLogicalCStringLen readLogicalCBytesAux readLogicalIovecsAux iovTransferEvents
  ctEffect? ctTrace? ctEffectEquiv ctTraceEquiv syscallTrace memAccessBytes
)

namespace SyscallEvent
export AsmCore.SyscallEvent (
  read write pread64 openat close lseek fstat clockGettime getrandom exit signaled other
  openat2 pwrite64 ftruncate fallocate fchmod fchmodat statx readlinkat mkdirat unlinkat
  symlinkat renameat2 getdents64 fsync utimensat ppoll
  socket connect sendto recvfrom setsockopt getsockopt shutdown
  umask fchdir
)
end SyscallEvent

/-- AArch64 instantiation of `AsmCore.Effect` (`DivW := RegWidth`). -/
abbrev Effect := AsmCore.Effect RegWidth

abbrev Effect.pc := @AsmCore.Effect.pc RegWidth
abbrev Effect.branch := @AsmCore.Effect.branch RegWidth
abbrev Effect.memRead := @AsmCore.Effect.memRead RegWidth
abbrev Effect.memWrite := @AsmCore.Effect.memWrite RegWidth
abbrev Effect.nonDit := @AsmCore.Effect.nonDit RegWidth
abbrev Effect.divOp := @AsmCore.Effect.divOp RegWidth
abbrev Effect.varTime := @AsmCore.Effect.varTime RegWidth
abbrev Effect.svcObs := @AsmCore.Effect.svcObs RegWidth
abbrev Effect.syscall := @AsmCore.Effect.syscall RegWidth

/-! ## 2. Extracting Syscall & Instruction Effects (`stepEffects`) -/

/-- Pack a byte slice into little-endian 64-bit words (up to 8 bytes per word). -/
def packBytesLE : List (BitVec 8) → List (BitVec 64)
  | [] => []
  | b :: bs =>
    let chunk := b :: bs.take 7
    let w : BitVec 64 := chunk.foldr (fun (byte : BitVec 8) (acc : BitVec 64) =>
      (acc <<< 8) ||| byte.zeroExtend 64) 0#64
    w :: packBytesLE (bs.drop 7)
termination_by bs => bs.length
decreasing_by
  simp [List.length_drop]
  omega

/-- Read a logical write buffer `[buf, buf + min count MAX_RW_COUNT)` from `m`, or `none` if
    outside `USER_VA_LIMIT` or not readable. -/
@[inline] def readLogicalWriteBuf (m : Memory) (buf count : BitVec 64) : Option (List (BitVec 8)) :=
  AsmCore.readLogicalWriteBuf USER_VA_LIMIT m buf count

/-- Concatenate the pointed-to bytes of a `writev` iovec array from `m`. -/
@[inline] def readLogicalIovWriteBytes (m : Memory) :
    List (BitVec 64 × BitVec 64) → Option (List (BitVec 8)) :=
  AsmCore.readLogicalIovWriteBytes USER_VA_LIMIT m

/-- Concatenate at most `rem` pointed-to bytes of a `writev` iovec array from `m`. -/
@[inline] def readLogicalIovWriteBytesN (m : Memory) :
    List (BitVec 64 × BitVec 64) → Nat → Option (List (BitVec 8)) :=
  AsmCore.readLogicalIovWriteBytesN USER_VA_LIMIT m

/-- True when `cmd` is a terminal-only `'T'` (`0x54xx`) `ioctl` command outside the generic
    `do_vfs_ioctl` set (`FIONREAD`, `FIONBIO`, `FIONCLEX`, `FIOCLEX`, `FIOASYNC`, `FIOQSIZE`).
    On regular files these fail with a negative errno without dereferencing `arg`. -/
def isTtyOnlyIoctlCmd (cmd : BitVec 32) : Bool :=
  ((cmd >>> 8) &&& 0xFF#32) == 0x54#32 && (cmd >>> 16) == 0#32 &&
    !(cmd == 0x541B#32 || cmd == 0x5421#32 || cmd == 0x5450#32 ||
      cmd == 0x5451#32 || cmd == 0x5452#32 || cmd == 0x5460#32)

/-- True when `rawFd` resolves to an open `eventfd` descriptor (whose `write(2)` handler reads and
    branches on the 8-byte user buffer value, so constant-time traces fail closed). -/
def isEventfdTarget (os : LinuxOsState) (rawFd : BitVec 32) : Bool :=
  match os.fs.lookupFd rawFd with
  | .ok (_, { kind := .eventfd _, .. }) => true
  | _ => false

/-- Per-syscall constant-time metadata, kernel user-buffer memory transfers, and logical external
    syscall effects for a Linux `SVC #0` transition `(s, s')`.
    - Register-only and write-only-buffer syscalls emit `.svcObs nr <actual args>` plus any kernel
      `.memWrite` transfer.
    - Pointer-reading syscalls (`openat`, `readv`, `writev`, `sigaltstack`, `rt_sigaction`,
      `rt_sigprocmask`) dereference their pointed-to metadata/payloads and emit `.memRead`/
      `.memWrite`, failing closed with `.varTime` if a non-null input pointer is unreadable.
    - `write` on non-`eventfd` descriptors copies bytes linearly without branching on byte values:
      `.syscall (.write ...)` retains exact bytes for `syscallTrace` while `ctEffect?` erases byte
      values and preserves `(fd, buf, count, ret)` via `.svcObs` + `.memRead`. `write` / `writev`
      on `eventfd` descriptors branch on the 8-byte counter payload and fail closed with `.varTime`.
    - Syscalls with unmodeled pointer-dependent or kernel-queue timing (`ppoll`, `futex`, and any
      unrecognized syscall) fail closed for constant-time with `.varTime`. -/
def linuxSvcEffects (s s' : State) : List Effect :=
  let nr := s.readReg64 Reg.x8
  let a0 := s.readReg64 Reg.x0
  let a1 := s.readReg64 Reg.x1
  let a2 := s.readReg64 Reg.x2
  let a3 := s.readReg64 Reg.x3
  let a4 := s.readReg64 Reg.x4
  let a5 := s.readReg64 Reg.x5
  match s'.status with
  | .Exited code =>
    match nr.toNat with
    | 93 | 94 => [.svcObs nr [a0], .syscall (.exit code)]
    | _ => [.varTime, .syscall (.exit code)]
  | .Signaled sig =>
    match nr.toNat with
    | 130 => [.svcObs nr [a0, a1], .syscall (.signaled sig)]
    | 131 => [.svcObs nr [a0, a1, a2], .syscall (.signaled sig)]
    | 135 =>
      let ret := s'.readReg64 Reg.x0
      let readEv := if a1 != 0#64 && s.mem.canRead a1 8 then [.memRead a1 8] else []
      let outEv := if a2 != 0#64 && ret == 0#64 then [.memWrite a2 8] else []
      .varTime :: readEv ++ outEv ++ [.syscall (.signaled sig)]
    | _ => [.varTime, .syscall (.signaled sig)]
  | .Running =>
    let w0 := s.readReg32 Reg.x0
    let w1 := s.readReg32 Reg.x1
    let w2 := s.readReg32 Reg.x2
    let w3 := s.readReg32 Reg.x3
    let w4 := s.readReg32 Reg.x4
    let ret := s'.readReg64 Reg.x0
    match nr.toNat with
    | 19 => [.varTime, .syscall (.other nr ret)]
    | 20 => [.varTime, .syscall (.other nr ret)]
    | 21 =>
      -- `epoll_ctl(epfd, op, fd, event)`: `EPOLL_CTL_ADD (1)` and `EPOLL_CTL_MOD (3)` read a
      -- 16-byte `struct epoll_event` on AArch64 (`natural16`).
      let evRead :=
        if (w1 == 1#32 || w1 == 3#32) && a3 != 0#64 &&
           decide (a3.toNat + 16 ≤ USER_VA_LIMIT) && s.mem.canRead a3 16 then
          [.memRead a3 16]
        else []
      .varTime :: evRead ++ [.syscall (.other nr ret)]
    | 22 =>
      -- `epoll_pwait(epfd, events, maxevents, timeout, sigmask, sigsetsize)`: writes `ret * 16`
      -- bytes of `struct epoll_event` on AArch64 and optionally reads an 8-byte `sigmask`.
      let sigRead :=
        if a4 != 0#64 && a5 == 8#64 && decide (a4.toNat + 8 ≤ USER_VA_LIMIT) &&
           s.mem.canRead a4 8 then
          [.memRead a4 8]
        else []
      let evWrite :=
        if !ret.slt 0#64 && ret.toNat > 0 then [.memWrite a1 (ret.toNat * 16)] else []
      .varTime :: sigRead ++ evWrite ++ [.syscall (.other nr ret)]
    | 25 =>
      -- Allowlist scalar-only `F_GETFD` (1) and `F_SETFD` (2); fail closed on other commands.
      if w1 == 1#32 || w1 == 2#32 then
        [.svcObs nr [a0, a1, a2], .syscall (.other nr ret)]
      else
        [.varTime, .syscall (.other nr ret)]
    | 29 =>
      -- Allowlist `FIONCLEX` (0x5450), `FIOCLEX` (0x5451), `FIONREAD` (0x541B, 4-byte output),
      -- `TIOCGWINSZ` (0x5413, 8-byte output), `TCGETS` (0x5401, 36-byte output), and
      -- failing terminal-only `'T'` probes (e.g. `-ENOTTY` / `-EBADF`); fail closed otherwise.
      if w1 == 0x5450#32 || w1 == 0x5451#32 then
        [.svcObs nr [a0, a1, a2], .syscall (.other nr ret)]
      else if w1 == 0x541B#32 then
        let memEv := if ret == 0#64 then [.memWrite a2 4] else []
        .svcObs nr [a0, a1, a2] :: memEv ++ [.syscall (.other nr ret)]
      else if w1 == 0x5413#32 then
        let memEv := if ret == 0#64 then [.memWrite a2 8] else []
        .svcObs nr [a0, a1, a2] :: memEv ++ [.syscall (.other nr ret)]
      else if w1 == 0x5401#32 then
        let memEv := if ret == 0#64 then [.memWrite a2 36] else []
        .svcObs nr [a0, a1, a2] :: memEv ++ [.syscall (.other nr ret)]
      else if isTtyOnlyIoctlCmd w1 && ret.slt 0#64 then
        [.svcObs nr [a0, a1, a2], .syscall (.other nr ret)]
      else
        [.varTime, .syscall (.other nr ret)]
    | 34 =>
      let p? := readLogicalCStringAux s.mem a1 4096 []
      let memEv := match p? with | some p => [.memRead a1 (p.length + 1)] | none => []
      .varTime :: memEv ++ [.syscall (.mkdirat w0 p? w2 ret)]
    | 35 =>
      let p? := readLogicalCStringAux s.mem a1 4096 []
      let memEv := match p? with | some p => [.memRead a1 (p.length + 1)] | none => []
      .varTime :: memEv ++ [.syscall (.unlinkat w0 p? w2 ret)]
    | 36 =>
      let tgt? := readLogicalCBytesAux s.mem a0 4096 []
      let lp? := readLogicalCStringAux s.mem a2 4096 []
      let tgtEv := match tgt? with | some bs => [.memRead a0 (bs.length + 1)] | none => []
      let lpEv := match lp? with | some p => [.memRead a2 (p.length + 1)] | none => []
      .varTime :: tgtEv ++ lpEv ++ [.syscall (.symlinkat tgt? w1 lp? ret)]
    | 38 =>
      let oldP? := readLogicalCStringAux s.mem a1 4096 []
      let newP? := readLogicalCStringAux s.mem a3 4096 []
      let oldEv := match oldP? with | some p => [.memRead a1 (p.length + 1)] | none => []
      let newEv := match newP? with | some p => [.memRead a3 (p.length + 1)] | none => []
      .varTime :: oldEv ++ newEv ++ [.syscall (.renameat2 w0 oldP? w2 newP? 0#32 ret)]
    | 46 => [.varTime, .syscall (.ftruncate w0 a1 ret)]
    | 47 => [.varTime, .syscall (.fallocate w0 w1 a2 a3 ret)]
    | 50 =>
      let dir : Option FsPath :=
        match s.os.fs.lookupFd w0 with
        | .ok (_, d) =>
          match d.kind with
          | .localDir | .oPath =>
            match s.os.fs.tree.inodes d.ino with
            | some inode => if inode.content == .dir then s.os.fs.tree.pathOf d.ino else none
            | none => none
          | _ => none
        | _ => none
      [.varTime, .syscall (.fchdir w0 dir ret)]
    | 52 => [.varTime, .syscall (.fchmod w0 w1 ret)]
    | 53 =>
      let p? := readLogicalCStringAux s.mem a1 4096 []
      let memEv := match p? with | some p => [.memRead a1 (p.length + 1)] | none => []
      .varTime :: memEv ++ [.syscall (.fchmodat w0 p? w2 ret)]
    | 56 =>
      match readLogicalCStringAux s.mem a1 4096 [] with
      | some path =>
        [.svcObs nr [a0, a1, a2, a3], .memRead a1 (path.length + 1),
         .syscall (.openat w0 (some path) w2 w3 ret)]
      | none => [.varTime, .syscall (.openat w0 none w2 w3 ret)]
    | 57 => [.svcObs nr [a0], .syscall (.close w0 ret)]
    | 61 =>
      let memEv := if !ret.slt 0#64 && ret.toNat > 0 then [.memWrite a1 ret.toNat] else []
      .varTime :: memEv ++ [.syscall (.getdents64 w0 w2.toNat ret)]
    | 62 => [.svcObs nr [a0, a1, a2], .syscall (.lseek w0 a1 w2 ret)]
    | 63 =>
      let memEv := if !ret.slt 0#64 && ret.toNat > 0 then [.memWrite a1 ret.toNat] else []
      .svcObs nr [a0, a1, a2] :: memEv ++ [.syscall (.read w0 a2.toNat ret)]
    | 64 =>
      let data := if !ret.slt 0#64 then readLogicalWriteBuf s.mem a1 ret else none
      if isEventfdTarget s.os w0 then
        -- `eventfd_write` reads 8 bytes from `buf` before validating `ucnt == ULLONG_MAX` / overflow.
        let memEv :=
          if !ret.slt 0#64 && ret.toNat > 0 then [.memRead a1 ret.toNat]
          else if a2 == 8#64 && decide (a1.toNat + 8 ≤ USER_VA_LIMIT) && s.mem.canRead a1 8 then
            [.memRead a1 8]
          else []
        .varTime :: memEv ++ [.syscall (.write w0 data ret)]
      else
        let memEv := if !ret.slt 0#64 && ret.toNat > 0 then [.memRead a1 ret.toNat] else []
        .svcObs nr [a0, a1, a2] :: memEv ++ [.syscall (.write w0 data ret)]
    | 65 =>
      let iovs? := if w2.toNat > 1024 then none else readLogicalIovecsAux s.mem a1 w2.toNat
      match iovs? with
      | some iovs =>
        let total := iovs.foldl (fun acc (_, l) => acc + l.toNat) 0
        let iovFlat := iovs.flatMap fun (b, l) => [b, l]
        let tblEv := if w2.toNat > 0 then [.memRead a1 (16 * w2.toNat)] else []
        let bufEvs := iovTransferEvents true iovs (if !ret.slt 0#64 then ret.toNat else 0)
        .svcObs nr (a0 :: a1 :: a2 :: iovFlat) :: tblEv ++ bufEvs ++ [.syscall (.read w0 total ret)]
      | none => [.varTime, .syscall (.read w0 0 ret)]
    | 66 =>
      if isEventfdTarget s.os w0 then
        let iovs? := if w2.toNat > 1024 then none else readLogicalIovecsAux s.mem a1 w2.toNat
        let tblEv := match iovs? with
          | some _ => if w2.toNat > 0 then [.memRead a1 (16 * w2.toNat)] else []
          | none => []
        .varTime :: tblEv ++ [.syscall (.write w0 none ret)]
      else
        let iovs? := if w2.toNat > 1024 then none else readLogicalIovecsAux s.mem a1 w2.toNat
        match iovs? with
        | some iovs =>
          let data := if !ret.slt 0#64 then readLogicalIovWriteBytesN s.mem iovs ret.toNat else none
          let iovFlat := iovs.flatMap fun (b, l) => [b, l]
          let tblEv := if w2.toNat > 0 then [.memRead a1 (16 * w2.toNat)] else []
          let bufEvs := iovTransferEvents false iovs (if !ret.slt 0#64 then ret.toNat else 0)
          .svcObs nr (a0 :: a1 :: a2 :: iovFlat) :: tblEv ++ bufEvs ++ [.syscall (.write w0 data ret)]
        | none => [.varTime, .syscall (.write w0 none ret)]
    | 67 =>
      let memEv := if !ret.slt 0#64 && ret.toNat > 0 then [.memWrite a1 ret.toNat] else []
      .svcObs nr [a0, a1, a2, a3] :: memEv ++ [.syscall (.pread64 w0 a2.toNat a3 ret)]
    | 68 =>
      let data := if !ret.slt 0#64 then readLogicalWriteBuf s.mem a1 ret else none
      let memEv := if !ret.slt 0#64 && ret.toNat > 0 then [.memRead a1 ret.toNat] else []
      .varTime :: memEv ++ [.syscall (.pwrite64 w0 data a3 ret)]
    | 73 =>
      let nfds := w1.toNat
      let tmo? : Option (BitVec 64 × BitVec 64) :=
        if a2 != 0#64 && decide (a2.toNat + 16 ≤ 2 ^ 64) && s.mem.canRead a2 16 then
          some (s.mem.read64 a2, s.mem.read64 (a2 + 8#64))
        else none
      let tmoRead := match tmo? with | some _ => [.memRead a2 16] | none => []
      let tmoWrite :=
        match tmo? with
        | some (sec, nsec) =>
          if (sec != 0#64 || nsec != 0#64) && !sec.slt 0#64 && !nsec.slt 0#64 &&
              decide (nsec.toNat < 1000000000) && a3 == 0#64 && s.mem.canWrite a2 16 then
            [.memWrite a2 16]
          else []
        | none => []
      let ufdsReadable :=
        nfds > 0 && nfds ≤ 1024 && decide (a0.toNat + nfds * 8 ≤ 2 ^ 64) &&
          s.mem.canRead a0 (nfds * 8)
      let revWritable :=
        nfds > 0 && nfds ≤ 1024 &&
          (List.range nfds).all fun i => s.mem.canWrite (a0 + BitVec.ofNat 64 (i * 8 + 6)) 2
      let ufdsRead := if ufdsReadable then [.memRead a0 (nfds * 8)] else []
      let ufdsWrite :=
        if ufdsReadable && revWritable && (!ret.slt 0#64 || ret == -EINTR) then
          (List.range nfds).map fun i => .memWrite (a0 + BitVec.ofNat 64 (i * 8 + 6)) 2
        else []
      let entries? : Option (List (BitVec 32 × BitVec 16 × BitVec 16)) :=
        if nfds == 0 then some []
        else if ufdsReadable && revWritable then
          some ((List.range nfds).map fun i =>
            let entry := a0 + BitVec.ofNat 64 (i * 8)
            (s.mem.read32 entry, s.mem.read16 (entry + 4#64), s'.mem.read16 (entry + 6#64)))
        else none
      .varTime :: tmoRead ++ ufdsRead ++ ufdsWrite ++ tmoWrite ++ [.syscall (.ppoll entries? tmo? ret)]
    | 78 =>
      let p? := readLogicalCStringAux s.mem a1 4096 []
      let readEv := match p? with | some p => [.memRead a1 (p.length + 1)] | none => []
      let writeEv := if !ret.slt 0#64 && ret.toNat > 0 then [.memWrite a2 ret.toNat] else []
      .varTime :: readEv ++ writeEv ++ [.syscall (.readlinkat w0 p? w3.toNat ret)]
    | 79 =>
      -- `newfstatat(dfd, pathname, statbuf, flags)`: 128-byte AArch64 `struct stat`.
      if a1 == 0#64 && (w3 &&& AT_EMPTY_PATH_W32) != 0#32 then
        let outEv := if ret == 0#64 then [.memWrite a2 128] else []
        .svcObs nr [a0, a1, a2, a3, ret] :: outEv ++ [.syscall (.other nr ret)]
      else
        match readLogicalCStringAux s.mem a1 4096 [] with
        | some path =>
          let outEv := if ret == 0#64 then [.memWrite a2 128] else []
          let pathWords := packBytesLE (path.toList.map fun c => BitVec.ofNat 8 c.toNat)
          .svcObs nr (a0 :: a1 :: a2 :: a3 :: ret :: pathWords) :: .memRead a1 (path.length + 1) ::
            outEv ++ [.syscall (.other nr ret)]
        | none => [.varTime, .syscall (.other nr ret)]
    | 80 =>
      let memEv := if ret == 0#64 then [.memWrite a1 128] else []
      .svcObs nr [a0, a1] :: memEv ++ [.syscall (.fstat w0 ret)]
    | 82 => [.varTime, .syscall (.fsync w0 ret)]
    | 88 =>
      let p? := if a1 == 0#64 then none else readLogicalCStringAux s.mem a1 4096 []
      let pathEv := match p? with | some p => [.memRead a1 (p.length + 1)] | none => []
      let times? : Option (List (BitVec 8)) :=
        if a2 != 0#64 && decide (a2.toNat + 32 ≤ 2 ^ 64) && s.mem.canRead a2 32 then
          some (s.mem.readBytes a2 32)
        else none
      let timesEv := match times? with | some _ => [.memRead a2 32] | none => []
      .varTime :: timesEv ++ pathEv ++ [.syscall (.utimensat w0 p? times? w3 ret)]
    | 96 => [.svcObs nr [a0, ret]]
    | 98 => [.varTime]
    | 113 =>
      let memEv := if ret == 0#64 then [.memWrite a1 16] else []
      .svcObs nr [a0, a1] :: memEv ++ [.syscall (.clockGettime w0 ret)]
    | 123 =>
      let memEv := if !ret.slt 0#64 && ret.toNat > 0 then [.memWrite a2 ret.toNat] else []
      .svcObs nr [a0, a1, a2, ret] :: memEv
    | 124 => [.svcObs nr [ret]]
    | 130 => [.svcObs nr [a0, a1, ret]]
    | 131 => [.svcObs nr [a0, a1, a2, ret]]
    | 132 =>
      let outEv := if a1 != 0#64 && ret == 0#64 then [.memWrite a1 24] else []
      if a0 == 0#64 then .svcObs nr [a0, a1, s.sp, ret] :: outEv
      else if s.mem.canRead a0 24 then
        let ssSp := s.mem.read64 a0
        let ssFlags := (s.mem.read32 (a0 + 8#64)).zeroExtend 64
        let ssSize := s.mem.read64 (a0 + 16#64)
        .svcObs nr [a0, a1, s.sp, ret, ssSp, ssFlags, ssSize] :: .memRead a0 24 :: outEv
      else [.varTime]
    | 134 =>
      let outEv := if a2 != 0#64 && ret == 0#64 then [.memWrite a2 32] else []
      if a1 == 0#64 then .svcObs nr [a0, a1, a2, a3, ret] :: outEv
      else if s.mem.canRead a1 32 then
        let h := s.mem.read64 a1
        let fl := s.mem.read64 (a1 + 8#64)
        let rest := s.mem.read64 (a1 + 16#64)
        let msk := s.mem.read64 (a1 + 24#64)
        .svcObs nr [a0, a1, a2, a3, ret, h, fl, rest, msk] :: .memRead a1 32 :: outEv
      else [.varTime]
    | 135 =>
      let outEv := if a2 != 0#64 && ret == 0#64 then [.memWrite a2 8] else []
      if a1 == 0#64 then .svcObs nr [a0, a1, a2, a3, ret] :: outEv
      else if s.mem.canRead a1 8 then
        .svcObs nr [a0, a1, a2, a3, ret, s.mem.read64 a1] :: .memRead a1 8 :: outEv
      else [.varTime]
    | 166 => [.varTime, .syscall (.umask (a0.truncate 16 &&& S_IRWXUGO) ret)]
    | 167 =>
      -- `prctl(option, arg2, arg3, arg4, arg5)`: process-internal; `PR_SET_VMA` (`0x53564d41`)
      -- / `PR_SET_VMA_ANON_NAME` (`0`) scans up to 80 bytes from `arg5` when non-null (recording
      -- the full scanned prefix even when no NUL appears within 80 bytes).
      if w0 == 0x53564d41#32 && a1 == 0#64 then
        let nameEv :=
          if a4 == 0#64 then []
          else
            let n := readLogicalCStringLen s.mem a4 80
            if n > 0 then [.memRead a4 n] else []
        .varTime :: nameEv
      else
        [.varTime]
    | 172 | 178 => [.svcObs nr [ret]]
    | 198 => [.varTime, .syscall (.socket w0 w1 w2 ret)]
    | 203 =>
      let fd := w0.zeroExtend 64
      let alen := w2.toNat
      let fdOk := match s.os.fs.lookupFd w0 with | .ok _ => true | _ => false
      let addrReadable :=
        fdOk && !w2.slt 0#32 && alen > 0 && alen ≤ 128 &&
          decide (a1.toNat + alen ≤ USER_VA_LIMIT) && s.mem.canRead a1 alen
      let addrEv := if addrReadable then [.memRead a1 alen] else []
      let peer? : Option SockaddrIn :=
        if addrReadable && alen ≥ 16 then decodeSockaddrIn? (s.mem.readBytes a1 16) else none
      let ev :=
        match s.os.fs.fds fd, peer? with
        | some { kind := .socket (.inet st .unconnected), .. }, some peer =>
          .connect w0 peer st ret
        | some { kind := .socket (.inet .dgram (.connected _)), .. }, some peer =>
          .connect w0 peer .dgram ret
        | _, _ => .other nr ret
      .varTime :: addrEv ++ [.syscall ev]
    | 206 =>
      let data := if !ret.slt 0#64 then readLogicalWriteBuf s.mem a1 ret else none
      let bufEv :=
        if !ret.slt 0#64 && ret.toNat > 0 then [.memRead a1 (min ret.toNat MAX_RW_COUNT)] else []
      let w5 := a5.truncate 32
      let alen := w5.toNat
      let addrReadable :=
        a4 != 0#64 && !w5.slt 0#32 && alen > 0 && alen ≤ 128 &&
          decide (a4.toNat + alen ≤ USER_VA_LIMIT) && s.mem.canRead a4 alen
      let addrEv := if addrReadable then [.memRead a4 alen] else []
      let dest : Option SockaddrIn :=
        if addrReadable && alen ≥ 16 then
          decodeSockaddrInOrUnspec? (s.mem.readBytes a4 16)
        else none
      .varTime :: bufEv ++ addrEv ++ [.syscall (.sendto w0 data w3 dest ret)]
    | 207 =>
      let len' := min a2.toNat MAX_RW_COUNT
      let bufVaOk := decide (a1.toNat + len' ≤ USER_VA_LIMIT)
      let (isInetConn, isInetDgram) := match s.os.fs.lookupFd w0 with
        | .ok (_, { kind := .socket (.inet .dgram (.connected _)), .. }) => (true, true)
        | .ok (_, { kind := .socket (.inet .stream (.connected _)), .. }) => (true, false)
        | _ => (false, false)
      let addrLenRead :=
        a4 != 0#64 && decide (a5.toNat + 4 ≤ USER_VA_LIMIT) && s.mem.canRead a5 4
      let srcAddrFault :=
        addrLenRead && s.mem.canWrite a5 4 && isInetDgram &&
        let userLen := s.mem.read32 a5
        !userLen.slt 0#32 &&
        let copyLen := min userLen.toNat 16
        copyLen > 0 &&
        (!decide (a4.toNat + copyLen ≤ USER_VA_LIMIT) || !s.mem.canWrite a4 copyLen)
      let srcFail :=
        a4 != 0#64 && isInetConn && bufVaOk &&
        ((ret == -EFAULT &&
            (!decide (a5.toNat + 4 ≤ USER_VA_LIMIT) || !s.mem.allPerm (·.r) a5 4 ||
             (addrLenRead && !(s.mem.read32 a5).slt 0#32 &&
               (!s.mem.canWrite a5 4 || srcAddrFault)))) ||
         (ret == -EINVAL && addrLenRead && (s.mem.read32 a5).slt 0#32))
      let srcFailBuf := srcFail && len' > 0 && s.mem.canWrite a1 len'
      let written :=
        if !ret.slt 0#64 then min ret.toNat len'
        else if srcFailBuf then len'
        else 0
      let canPay :=
        ((!ret.slt 0#64) || srcFailBuf) && decide (a1.toNat + written ≤ USER_VA_LIMIT) &&
          s.mem.canWrite a1 written
      let payEv := if canPay && written > 0 then [.memWrite a1 written] else []
      let srcReadEv := if addrLenRead then [.memRead a5 4] else []
      let srcWriteEv :=
        if !ret.slt 0#64 && addrLenRead && s.mem.canWrite a5 4 then
          let userLen := s.mem.read32 a5
          let copyLen :=
            if !isInetDgram || userLen.slt 0#32 then 0 else min userLen.toNat 16
          let addrW :=
            if copyLen > 0 && decide (a4.toNat + copyLen ≤ USER_VA_LIMIT) &&
               s.mem.canWrite a4 copyLen then
              [.memWrite a4 copyLen]
            else []
          .memWrite a5 4 :: addrW
        else if ret == -EFAULT && bufVaOk && srcAddrFault then
          [.memWrite a5 4]
        else []
      let ev :=
        if canPay then
          .recvfrom w0 (some (s'.mem.readBytes a1 written)) w3
            (!ret.slt 0#64 && decide (ret.toNat > len')) ret
        else
          .recvfrom w0 none w3 false ret
      .varTime :: srcReadEv ++ payEv ++ srcWriteEv ++ [.syscall ev]
    | 208 =>
      let optSz := if !w4.slt 0#32 then min w4.toNat (if w2 == 13#32 then 8 else 4) else 0
      let optVal? : Option (List (BitVec 8)) :=
        if optSz > 0 && decide (a3.toNat + optSz ≤ USER_VA_LIMIT) && s.mem.canRead a3 optSz then
          some (s.mem.readBytes a3 optSz)
        else none
      let memEv := match optVal? with | some _ => [.memRead a3 optSz] | none => []
      .varTime :: memEv ++ [.syscall (.setsockopt w0 w1 w2 optVal? ret)]
    | 209 =>
      let optlenRead := decide (a4.toNat + 4 ≤ USER_VA_LIMIT) && s.mem.canRead a4 4
      let readEv := if optlenRead then [.memRead a4 4] else []
      let writeEv :=
        if ret == 0#64 && optlenRead then
          let rawLen := s.mem.read32 a4
          let n := if rawLen.slt 0#32 then 0 else min rawLen.toNat 4
          (if n > 0 then [.memWrite a3 n] else []) ++ [.memWrite a4 4]
        else []
      .varTime :: readEv ++ writeEv ++ [.syscall (.getsockopt w0 w1 w2 ret)]
    | 210 => [.varTime, .syscall (.shutdown w0 w1 ret)]
    | 214 => [.svcObs nr [a0, ret]]
    | 215 => [.svcObs nr [a0, a1, ret]]
    | 216 =>
      let a4' := if (a3 &&& 2#64) != 0#64 then a4 else 0#64
      [.svcObs nr [a0, a1, a2, a3, a4', ret]]
    | 222 =>
      let a4' := if (a3 &&& 0x20#64) == 0#64 then a4 else 0#64
      [.svcObs nr [a0, a1, a2, a3, a4', a5, ret]]
    | 226 => [.svcObs nr [a0, a1, a2, ret]]
    | 233 => [.svcObs nr [a0, a1, a2, ret]]
    | 276 =>
      let oldP? := readLogicalCStringAux s.mem a1 4096 []
      let newP? := readLogicalCStringAux s.mem a3 4096 []
      let oldEv := match oldP? with | some p => [.memRead a1 (p.length + 1)] | none => []
      let newEv := match newP? with | some p => [.memRead a3 (p.length + 1)] | none => []
      .varTime :: oldEv ++ newEv ++ [.syscall (.renameat2 w0 oldP? w2 newP? w4 ret)]
    | 278 =>
      let memEv := if !ret.slt 0#64 && ret.toNat > 0 then [.memWrite a0 ret.toNat] else []
      .svcObs nr [a0, a1, a2] :: memEv ++ [.syscall (.getrandom a1.toNat w2 ret)]
    | 291 =>
      let p? :=
        if a1 == 0#64 && (w2 &&& AT_EMPTY_PATH_W32) != 0#32 then some ""
        else readLogicalCStringAux s.mem a1 4096 []
      let readEv :=
        if a1 == 0#64 then []
        else match p? with | some p => [.memRead a1 (p.length + 1)] | none => []
      let writeEv := if ret == 0#64 then [.memWrite a4 256] else []
      .varTime :: readEv ++ writeEv ++ [.syscall (.statx w0 p? w2 w3 ret)]
    | 437 =>
      let sz := a3.toNat
      if decide (24 ≤ sz ∧ sz ≤ 4096 ∧ a2.toNat + sz ≤ USER_VA_LIMIT) &&
         s.mem.canRead a2 sz then
        let p? := readLogicalCStringAux s.mem a1 4096 []
        let pathEv := match p? with | some p => [.memRead a1 (p.length + 1)] | none => []
        let ev :=
          .openat2 w0 p? (s.mem.read64 a2) (s.mem.read64 (a2 + 8#64)) (s.mem.read64 (a2 + 16#64)) ret
        .varTime :: .memRead a2 sz :: pathEv ++ [.syscall ev]
      else
        [.varTime, .syscall (.other nr ret)]
    | _ => [.varTime, .syscall (.other nr ret)]
  | .Halted | .Panicked | .OutOfMemory | .Exception _ => [.varTime]

/-- Per-element memory width of a GPR register-pair access (`LDP`/`LDPSW`/`STP`). -/
def pairMemWidth (w : RegWidth) (signed : Bool) : MemWidth :=
  if signed then .W32 else match w with | .W32 => .W32 | .W64 => .X64

/-- Element memory width for AdvSIMD single-structure `LD1`/`ST1`. -/
def simdSingleWidth (opcode : BitVec 3) (size : BitVec 2) : MemWidth :=
  let opcHi := opcode.extractLsb' 1 2
  if opcHi == 0#2 then .B8
  else if opcHi == 1#2 then .H16
  else if size.extractLsb' 0 1 == 0#1 then .W32
  else .X64

/-- Pack NZCV condition flags into a 4-bit mask in `BitVec 64`. -/
def pstateBits (ps : PState) : BitVec 64 :=
  (if ps.n then 8#64 else 0#64) ||| (if ps.z then 4#64 else 0#64) |||
  (if ps.c then 2#64 else 0#64) ||| (if ps.v then 1#64 else 0#64)

/-- Source value read by a modeled `MRS` (`sysReg true sysreg _`) from pre-state `s`, independent
    of the destination register (so `MRS XZR, <sysreg>` still exposes the read value). Returns
    `none` for unmodeled system registers so `instEffectsBase` fails closed to `.varTime`. -/
def sysRegReadVal? (s : State) (sysreg : BitVec 15) : Option (BitVec 64) :=
  if sysreg == 0x5e82#15 then some s.tpidrEl0
  else if sysreg == 0x5a10#15 then some (pstateBits s.pstate <<< 28)
  else if sysreg == 0x5a20#15 then some (s.fpcr.zeroExtend 64)
  else if sysreg == 0x5a21#15 then some (s.fpsr.zeroExtend 64)
  else if sysreg == 0x5807#15 then some (dczidVal s.zvaGranule)
  else if sysreg == 0x5801#15 then some (ctrEl0ValOf s.cacheLine)
  else if sysreg == 0x5a15#15 && s.cpu.dit then some (if s.dit then 1#64 <<< 24 else 0#64)
  else none

/-- True when `sysreg` is a modeled writable system register (`MSR <sysreg>, Xt`) under `cpu`. -/
def sysRegWriteKnown (cpu : CpuProfile) (sysreg : BitVec 15) : Bool :=
  sysreg == 0x5e82#15 || sysreg == 0x5a10#15 || sysreg == 0x5a20#15 ||
  sysreg == 0x5a21#15 || (sysreg == 0x5a15#15 && cpu.dit)

/-- True when a `.fmovGprVec` encoding is one of the six bitwise GPR↔SIMD `FMOV (general)` moves
    (`fmov_float_gen.xml`, `opcode ∈ {110, 111}`), as opposed to an FP↔integer conversion
    (`FCVT*`/`SCVTF`/`UCVTF`, `opcode ∈ {000..101}`) or an unmodeled encoding. Bitwise `FMOV` is
    not on Arm's `FEAT_DIT` list, so it is classified as non-DIT (`.nonDit` on its source bits,
    allowing equal public operands while rejecting secret operands even at `PSTATE.DIT = 1`). -/
def fmovGprVecIsBitwise (sf : Bool) (ftype rmode : BitVec 2) (opcode : BitVec 3) : Bool :=
  (opcode == 0b110#3 || opcode == 0b111#3) &&
  ((!sf && ftype == 0b00#2 && rmode == 0b00#2) ||
   (sf && ftype == 0b01#2 && rmode == 0b00#2) ||
   (sf && ftype == 0b10#2 && rmode == 0b01#2))

/-- Three-way fail-closed timing class for multi-opcode instruction families:
    - `ditSafe`: explicitly allowlisted as covered by Armv8.4-A `FEAT_DIT`.
    - `nonDit`: modeled non-FP instruction outside `FEAT_DIT` (always emits `.nonDit` operands).
    - `varTime`: floating-point, unmodeled, or unallocated sub-opcode (always emits `.varTime`). -/
inductive OpTiming where
  | ditSafe
  | nonDit
  | varTime
  deriving DecidableEq, Repr, Inhabited, BEq

/-- True when a `simdInsDup` encoding is architecturally allocated in `execInstPure`. -/
def simdInsDupIsValid (q op : Bool) (imm5 : BitVec 5) (imm4 : BitVec 4) : Bool :=
  if (imm5.extractLsb' 0 4) == 0#4 then false
  else
    let esize : Nat :=
      if (imm5.extractLsb' 0 1) == 1#1 then 8
      else if (imm5.extractLsb' 0 2) == 2#2 then 16
      else if (imm5.extractLsb' 0 3) == 4#3 then 32
      else 64
    (!op && (imm4 == 0b0001#4 || imm4 == 0b0000#4) && !(esize == 64 && !q)) ||
    (q && !op && imm4 == 0b0011#4) ||
    (!op && imm4 == 0b0111#4 && ((q && esize == 64) || (!q && esize < 64))) ||
    (!op && imm4 == 0b0101#4 && ((q && esize < 64) || (!q && esize < 32))) ||
    (q && op)

/-- True when a `simdPermute` encoding is architecturally allocated in `execInstPure`. -/
def simdPermuteIsValid (q : Bool) (size : BitVec 2) (opcode : BitVec 3) : Bool :=
  opcode != 0#3 && opcode != 4#3 && !(size == 0b11#2 && !q)

/-- True when a `simdExt` encoding is architecturally allocated in `execInstPure`. -/
def simdExtIsValid (q : Bool) (imm4 : BitVec 4) : Bool :=
  q || !imm4.getLsbD 3

/-- Fail-closed timing allowlist for `simdImmShift` (modified-immediate when `immh = 0`, shift by
    immediate when `immh ≠ 0`). -/
def simdImmShiftOpTiming (q op : Bool) (immh : BitVec 4) (opc : BitVec 5) : OpTiming :=
  if immh == 0#4 then
    -- `o2 = 0` and `cmode ∈ 0000..1110`: MOVI/MVNI/ORR/BIC. `cmode = 1111` (FMOV #imm8) and
    -- `o2 = 1` (FP16 FMOV / unallocated) fail closed to `.varTime`.
    if !opc.getLsbD 0 && opc.extractLsb' 1 4 != 0b1111#4 then .ditSafe else .varTime
  else if !(immh.getLsbD 3 && !q) &&
          (opc == 0b00000#5 || opc == 0b00010#5 ||                   -- SSHR/USHR, SSRA/USRA
           opc == 0b00100#5 || opc == 0b00110#5 ||                   -- SRSHR/URSHR, SRSRA/URSRA
           (op && opc == 0b01000#5) || opc == 0b01010#5)             -- SRI, SHL/SLI
    then .ditSafe
  else if !immh.getLsbD 3 &&
          ((!op && (opc == 0b10000#5 || opc == 0b10001#5)) ||        -- SHRN/RSHRN
           opc == 0b10100#5)                                         -- SSHLL/USHLL
    then .ditSafe
  else if !(immh.getLsbD 3 && !q) &&
          ((op && opc == 0b01100#5) || opc == 0b01110#5)             -- SQSHLU, SQSHL/UQSHL
    then .nonDit
  else if !immh.getLsbD 3 &&
          ((op && (opc == 0b10000#5 || opc == 0b10001#5)) ||         -- SQSHRUN/SQRSHRUN
           opc == 0b10010#5 || opc == 0b10011#5)                     -- SQSHRN/SQRSHRN/UQSHRN/UQRSHRN
    then .nonDit
  else .varTime

/-- Fail-closed timing allowlist for `simdThreeSame`. All vector-FP (`11xxx`) and unallocated
    `(q, u, size, opc)` encodings return `.varTime`. -/
def simdThreeSameOpTiming (q u : Bool) (size : BitVec 2) (opc : BitVec 5) : OpTiming :=
  if opc == 0b00011#5                                                -- AND/BIC/ORR/ORN/EOR/BSL/BIT/BIF
    then .ditSafe
  else if !(size == 0b11#2 && !q) &&
          (opc == 0b00110#5 || opc == 0b00111#5 ||                   -- CMGT/CMHI, CMGE/CMHS
           opc == 0b01000#5 || opc == 0b01010#5 ||                   -- SSHL/USHL, SRSHL/URSHL
           opc == 0b10000#5 || opc == 0b10001#5 ||                   -- ADD/SUB, CMTST/CMEQ
           (!u && opc == 0b10111#5))                                 -- ADDP
    then .ditSafe
  else if (opc == 0b00000#5 || opc == 0b00100#5 ||                   -- SHADD/UHADD, SHSUB/UHSUB
           opc == 0b01100#5 || opc == 0b01101#5 ||                   -- SMAX/UMAX, SMIN/UMIN
           opc == 0b01110#5 || opc == 0b01111#5 ||                   -- SABD/UABD, SABA/UABA
           opc == 0b10010#5 ||                                       -- MLA/MLS
           opc == 0b10100#5 || opc == 0b10101#5) && size != 0b11#2   -- SMAXP/UMAXP, SMINP/UMINP
    then .ditSafe
  else if opc == 0b10011#5 && ((!u && size != 0b11#2) || (u && size == 0b00#2))
    then .ditSafe                                                    -- MUL (u=0), PMUL (u=1, 8B/16B)
  else if opc == 0b10110#5 && (size == 0b01#2 || size == 0b10#2)
    then .ditSafe                                                    -- SQDMULH/SQRDMULH
  else if (!(size == 0b11#2 && !q) &&
           (opc == 0b00001#5 || opc == 0b00101#5 ||                  -- SQADD/UQADD, SQSUB/UQSUB
            opc == 0b01001#5 || opc == 0b01011#5)) ||                -- SQSHL/UQSHL, SQRSHL/UQRSHL
          (opc == 0b00010#5 && size != 0b11#2)                       -- SRHADD/URHADD
    then .nonDit
  else .varTime

/-- Fail-closed timing allowlist for `simdTwoRegMisc`. All vector-FP (`FABS`/`FNEG`, `FCM*`,
    `FCVT*`, `FRINT*`, `SCVTF`/`UCVTF`, `FRECPE`/`FRSQRTE`, `FSQRT`) and unallocated encodings
    return `.varTime`. -/
def simdTwoRegMiscOpTiming (q u : Bool) (size : BitVec 2) (opc : BitVec 5) : OpTiming :=
  if (opc == 0b00000#5 && ((!u && size != 0b11#2) || (u && !size.getLsbD 1))) || -- REV64/REV32
     (!u && opc == 0b00001#5 && size == 0b00#2) ||                   -- REV16
     ((opc == 0b00010#5 || opc == 0b00100#5 || opc == 0b00110#5) && size != 0b11#2) || -- *ADDLP, CLS/CLZ, *ADALP
     (opc == 0b00101#5 && (size == 0b00#2 || (u && size == 0b01#2))) || -- CNT/NOT/RBIT
     (!(size == 0b11#2 && !q) &&
      (opc == 0b01000#5 || opc == 0b01001#5 ||                       -- CMGT/CMGE/CMEQ/CMLE #0
       (!u && opc == 0b01010#5) || opc == 0b01011#5)) ||             -- CMLT #0, ABS/NEG
     (!u && opc == 0b10010#5 && size != 0b11#2) ||                   -- XTN/XTN2
     (u && opc == 0b10011#5 && size != 0b11#2)                       -- SHLL/SHLL2
    then .ditSafe
  else if (!(size == 0b11#2 && !q) &&
           (opc == 0b00011#5 || opc == 0b00111#5)) ||                -- SUQADD/USQADD, SQABS/SQNEG
          (u && opc == 0b10010#5 && size != 0b11#2) ||               -- SQXTUN/SQXTUN2
          (opc == 0b10100#5 && size != 0b11#2) ||                    -- SQXTN/UQXTN
          (opc == 0b11100#5 && size == 0b10#2)                       -- URECPE/URSQRTE
    then .nonDit
  else .varTime

/-- Fail-closed timing allowlist for `simdAcrossLanes`. Vector-FP reductions (`FMAXV`/`FMINV`/
    `FMAXNMV`/`FMINNMV`) and unallocated encodings return `.varTime`. -/
def simdAcrossLanesOpTiming (q u : Bool) (size : BitVec 2) (opc : BitVec 5) : OpTiming :=
  if size != 0b11#2 && !(size == 0b10#2 && !q) &&
     (opc == 0b00011#5 || opc == 0b01010#5 || opc == 0b11010#5 || (!u && opc == 0b11011#5))
    then .ditSafe
  else .varTime

/-- Fail-closed timing allowlist for `simdThreeDiff`. -/
def simdThreeDiffOpTiming (size : BitVec 2) (opc : BitVec 4) : OpTiming :=
  if validSimdThreeDiff size opc then .ditSafe
  else if size != 3#2 && (opc == 9#4 || opc == 11#4 || opc == 13#4) then .nonDit
  else .varTime

/-- Exhaustive timing classification for `SimdElemIntOp` (no wildcard catchall). -/
def simdElemIntOpTiming : SimdElemIntOp → OpTiming
  | .mul | .mla | .mls | .sqdmulh | .sqrdmulh | .sqrdmlah
  | .mlal _ | .mlsl _ | .mull _ => .ditSafe
  | .sqrdmlsh | .sqdmlal | .sqdmlsl | .sqdmull => .nonDit

/-- Fail-closed timing classification for `SimdElemInstr`. -/
def simdElemOpTiming : SimdElemInstr → OpTiming
  | .fp .. => .varTime
  | .dot .. => .ditSafe
  | .int _ _ iop _ _ _ _ _ => simdElemIntOpTiming iop

/-- Fail-closed timing allowlist for `SimdScalarInstr`. -/
def simdScalarOpTiming : SimdScalarInstr → OpTiming
  | .shiftImm u _ _ opc _ _ =>
    if opc == 0b00000#5 || opc == 0b00010#5 || opc == 0b00100#5 || opc == 0b00110#5 ||
       (u && (opc == 0b01000#5 || opc == 0b01010#5)) then .ditSafe
    else if (u && opc == 0b01100#5) || opc == 0b01110#5 ||
            (u && (opc == 0b10000#5 || opc == 0b10001#5)) ||
            opc == 0b10010#5 || opc == 0b10011#5 then .nonDit
    else .varTime
  | .threeSame _ size _ opc _ _ =>
    if opc == 0b00110#5 || opc == 0b00111#5 || opc == 0b01000#5 || opc == 0b01010#5 ||
       opc == 0b10000#5 || opc == 0b10001#5 ||
       (opc == 0b10110#5 && (size == 0b01#2 || size == 0b10#2)) then .ditSafe
    else if opc == 0b00001#5 || opc == 0b00101#5 || opc == 0b01001#5 || opc == 0b01011#5
      then .nonDit
    else .varTime
  | .threeDiff size _ opc _ _ =>
    if (size == 0b01#2 || size == 0b10#2) && (opc == 9#4 || opc == 11#4 || opc == 13#4)
      then .nonDit
    else .varTime
  | .twoRegMisc u size opc _ _ =>
    if opc == 0b01000#5 || opc == 0b01001#5 || (!u && opc == 0b01010#5) || opc == 0b01011#5
      then .ditSafe
    else if opc == 0b00011#5 || opc == 0b00111#5 ||
            (u && opc == 0b10010#5 && size != 0b11#2) ||
            (opc == 0b10100#5 && size != 0b11#2) then .nonDit
    else .varTime
  | .pairwise .. => .varTime

/-- Exhaustive `FEAT_DIT` coverage check for LSE `AtomicOp` (no wildcard catchall). -/
def atomicOpIsDitCovered : AtomicOp → Bool
  | .ADD | .CLR | .EOR | .SET | .SMAX | .SMIN | .UMAX | .UMIN => true
  | .SWP => false

/-- Per-element AdvSIMD memory effects for `k` consecutive accesses of width `elemBytes`
    starting at `rawEa`, untagging each access address independently. -/
def simdElemEffects (isLoad : Bool) (s : State) (rawEa : BitVec 64) (elemBytes : Nat) :
    Nat → List Effect
  | 0 => []
  | k + 1 =>
    let ea := s.untagDataAddr rawEa
    (if isLoad then .memRead ea elemBytes else .memWrite ea elemBytes) ::
      simdElemEffects isLoad s (rawEa + BitVec.ofNat 64 elemBytes) elemBytes k

/-- Base single-instruction branch, memory, variable-latency, integer-division, and syscall effects
    for `inst` in transition `(s, s')` before non-DIT operand-leakage augmentation (no wildcard
    catchall, so extending `Arm64.Instr` requires updating this match). -/
def instEffectsBase (s s' : State) (inst : Instr) : List Effect :=
  match inst with
  -- Pure register-to-register integer ALU, unconditional branches, hints, barriers, CRC32 (on Arm
  -- FEAT_DIT list: `crc32.xml` `id="CRC32"`, `crc32c.xml` `id="CRC32C"`), integer SIMD & crypto ops
  | .adr .. | .addSubImm .. | .logicalImm .. | .moveWide .. | .bitfield .. | .extr ..
  | .b .. | .bl .. | .br .. | .blr .. | .ret ..
  | .nop | .barrier ..
  | .logicalShift .. | .addSubShift .. | .addSubExt .. | .addSubCarry ..
  | .condCompareReg .. | .condCompareImm .. | .condSelect .. | .dataProc1 ..
  | .dataProc3 ..
  | .simdTbl ..
  | .simdAddpScalar .. | .simdDupScalar .. | .simdShlScalar .. => []
  | .msrDitImm .. => if s.cpu.dit then [] else [.varTime]
  | .crc32 .. => if s.cpu.crc32 then [] else [.varTime]
  | .simdPmull _ is64 .. => if !is64 || s.cpu.pmullEnabled then [] else [.varTime]
  | .aes .. => if s.cpu.aes then [] else [.varTime]
  | .cryptoSha2Reg opcode .. =>
    if (opcode == 0#5 || opcode == 1#5) && !s.cpu.sha1 then [.varTime]
    else if opcode == 2#5 && !s.cpu.sha256 then [.varTime]
    else []
  | .cryptoSha3Reg opcode .. =>
    if (opcode == 0#3 || opcode == 1#3 || opcode == 2#3 || opcode == 3#3) && !s.cpu.sha1 then [.varTime]
    else if (opcode == 4#3 || opcode == 5#3 || opcode == 6#3) && !s.cpu.sha256 then [.varTime]
    else []
  | .cryptoSha512Reg2 .. => if s.cpu.sha512Enabled then [] else [.varTime]
  | .cryptoSha512Reg3 opcode .. =>
    if opcode == 3#2 then (if s.cpu.sha3 then [] else [.varTime])
    else (if s.cpu.sha512Enabled then [] else [.varTime])
  | .cryptoSha3FourReg .. | .cryptoXar .. => if s.cpu.sha3 then [] else [.varTime]
  | .hint imm => if isPureNopHint imm then [] else [.varTime]
  | .udf .. => [.varTime]
  -- Conditional branches record their taken/not-taken outcome explicitly so branches targeting
  -- `pc + 4` cannot hide a secret-dependent condition behind identical next-PC events.
  | .bCond cond _ => [.branch (ConditionHolds cond s.pstate)]
  | .cbz w isNonZero rt _ =>
    let val := s.readReg w rt
    [.branch (if isNonZero then (val == 0#64) != true else val == 0#64)]
  | .tbz _ isNonZero rt bitPos _ =>
    [.branch ((s.readReg64 rt).getLsbD bitPos == isNonZero)]
  -- System register reads/writes: fail closed on unmodeled `sysreg` encodings and unsupported
  -- `MSR FPCR` extension bits.
  | .sysReg isRead sysreg rt =>
    if isRead then
      if (sysRegReadVal? s sysreg).isSome then [] else [.varTime]
    else if sysreg == 0x5a20#15 && ((s.readReg64 rt).truncate 32 &&& fpcrUnsupportedExtMask) != 0#32 then
      [.varTime]
    else if sysRegWriteKnown s.cpu sysreg then []
    else [.varTime]
  -- Multi-opcode AdvSIMD families: fail closed to `.varTime` outside explicit allowlists.
  | .simdInsDup q op imm5 imm4 _ _ =>
    if simdInsDupIsValid q op imm5 imm4 then [] else [.varTime]
  | .simdPermute q size _ opcode _ _ =>
    if simdPermuteIsValid q size opcode then [] else [.varTime]
  | .simdExt q _ imm4 _ _ =>
    if simdExtIsValid q imm4 then [] else [.varTime]
  | .simdImmShift q op immh _ opc _ _ =>
    if simdImmShiftOpTiming q op immh opc == .varTime then [.varTime] else []
  | .simdThreeSame q u size _ opc _ _ =>
    if simdThreeSameOpTiming q u size opc == .varTime then [.varTime] else []
  | .simdTwoRegMisc q u size opc _ _ =>
    if simdTwoRegMiscOpTiming q u size opc == .varTime then [.varTime] else []
  | .simdAcrossLanes q u size opc _ _ =>
    if simdAcrossLanesOpTiming q u size opc == .varTime then [.varTime] else []
  | .simdThreeDiff _ _ size _ opc _ _ =>
    if simdThreeDiffOpTiming size opc == .varTime then [.varTime] else []
  | .simdElem op =>
    let featOk :=
      match op with
      | .int _ _ .sqrdmlah .. | .int _ _ .sqrdmlsh .. => s.cpu.rdm
      | .dot .. => s.cpu.dotprod
      | .fp _ _ _ .h .. => s.cpu.fp16
      | _ => true
    if !featOk || simdElemOpTiming op == .varTime then [.varTime] else []
  | .simdScalar op =>
    if simdScalarOpTiming op == .varTime then [.varTime] else []
  -- ARMv9 SVE / SVE2 instructions: emit exact memory read/write footprints for memory-access
  -- accounting and `.varTime` to fail closed for constant-time proofs.
  | .sve op =>
    if !s.cpu.sve || (op.isSve2 && !s.cpu.sve2) then [.varTime]
    else match op with
    | .ldrZ _ rn imm9 =>
      let addr := s.untagDataAddr (s.readReg64 (Reg.fromSPBits rn) + imm9.signExtend 64 * BitVec.ofNat 64 s.sve.vlBytes)
      [.memRead addr s.sve.vlBytes, .varTime]
    | .strZ _ rn imm9 =>
      let addr := s.untagDataAddr (s.readReg64 (Reg.fromSPBits rn) + imm9.signExtend 64 * BitVec.ofNat 64 s.sve.vlBytes)
      [.memWrite addr s.sve.vlBytes, .varTime]
    | .ldrP _ rn imm9 =>
      let addr := s.untagDataAddr (s.readReg64 (Reg.fromSPBits rn) + imm9.signExtend 64 * BitVec.ofNat 64 s.sve.plBytes)
      [.memRead addr s.sve.plBytes, .varTime]
    | .strP _ rn imm9 =>
      let addr := s.untagDataAddr (s.readReg64 (Reg.fromSPBits rn) + imm9.signExtend 64 * BitVec.ofNat 64 s.sve.plBytes)
      [.memWrite addr s.sve.plBytes, .varTime]
    | .ld1Imm kind es msz _ _ rn _ imm4 =>
      match kind with
      | .firstFault | .nonFault => [.varTime]
      | .normal | .nonTemporal =>
        let lanes := es.lanes s.sve.vlBytes
        let bytes := lanes * msz.bytes
        let base := s.readReg64 (Reg.fromSPBits rn) + imm4.signExtend 64 * BitVec.ofNat 64 bytes
        (List.range lanes).map (fun e => .memRead (s.untagDataAddr (base + BitVec.ofNat 64 (e * msz.bytes))) msz.bytes) ++ [.varTime]
    | .ld1Reg kind es msz _ _ rn rm _ =>
      match kind with
      | .firstFault | .nonFault => [.varTime]
      | .normal | .nonTemporal =>
        let lanes := es.lanes s.sve.vlBytes
        let base := s.readReg64 (Reg.fromSPBits rn) + (s.readReg64 (Reg.fromZRBits rm) <<< msz.shift)
        (List.range lanes).map (fun e => .memRead (s.untagDataAddr (base + BitVec.ofNat 64 (e * msz.bytes))) msz.bytes) ++ [.varTime]
    | .st1Imm _ es msz _ rn _ imm4 =>
      let lanes := es.lanes s.sve.vlBytes
      let bytes := lanes * msz.bytes
      let base := s.readReg64 (Reg.fromSPBits rn) + imm4.signExtend 64 * BitVec.ofNat 64 bytes
      (List.range lanes).map (fun e => .memWrite (s.untagDataAddr (base + BitVec.ofNat 64 (e * msz.bytes))) msz.bytes) ++ [.varTime]
    | .st1Reg _ es msz _ rn rm _ =>
      let lanes := es.lanes s.sve.vlBytes
      let base := s.readReg64 (Reg.fromSPBits rn) + (s.readReg64 (Reg.fromZRBits rm) <<< msz.shift)
      (List.range lanes).map (fun e => .memWrite (s.untagDataAddr (base + BitVec.ofNat 64 (e * msz.bytes))) msz.bytes) ++ [.varTime]
    | .ld1r _ msz _ _ rn _ imm6 =>
      let addr := s.untagDataAddr (s.readReg64 (Reg.fromSPBits rn) + BitVec.ofNat 64 (imm6.toNat * msz.bytes))
      [.memRead addr msz.bytes, .varTime]
    | .ld1rqImm es _ rn _ imm4 =>
      let base := s.readReg64 (Reg.fromSPBits rn) + imm4.signExtend 64 * 16#64
      (List.range (16 / es.bytes)).map (fun e => .memRead (s.untagDataAddr (base + BitVec.ofNat 64 (e * es.bytes))) es.bytes) ++ [.varTime]
    | .ld1rqReg es _ rn rm _ =>
      let base := s.readReg64 (Reg.fromSPBits rn) + (s.readReg64 (Reg.fromZRBits rm) <<< es.shift)
      (List.range (16 / es.bytes)).map (fun e => .memRead (s.untagDataAddr (base + BitVec.ofNat 64 (e * es.bytes))) es.bytes) ++ [.varTime]
    | .ldNImm nreg es _ rn _ imm4 =>
      let lanes := es.lanes s.sve.vlBytes
      let bytes := nreg * s.sve.vlBytes
      let base := s.readReg64 (Reg.fromSPBits rn) + imm4.signExtend 64 * BitVec.ofNat 64 bytes
      (List.range (lanes * nreg)).map (fun k => .memRead (s.untagDataAddr (base + BitVec.ofNat 64 (k * es.bytes))) es.bytes) ++ [.varTime]
    | .ldNReg nreg es _ rn rm _ =>
      let lanes := es.lanes s.sve.vlBytes
      let base := s.readReg64 (Reg.fromSPBits rn) + (s.readReg64 (Reg.fromZRBits rm) <<< es.shift)
      (List.range (lanes * nreg)).map (fun k => .memRead (s.untagDataAddr (base + BitVec.ofNat 64 (k * es.bytes))) es.bytes) ++ [.varTime]
    | .stNImm nreg es _ rn _ imm4 =>
      let lanes := es.lanes s.sve.vlBytes
      let bytes := nreg * s.sve.vlBytes
      let base := s.readReg64 (Reg.fromSPBits rn) + imm4.signExtend 64 * BitVec.ofNat 64 bytes
      (List.range (lanes * nreg)).map (fun k => .memWrite (s.untagDataAddr (base + BitVec.ofNat 64 (k * es.bytes))) es.bytes) ++ [.varTime]
    | .stNReg nreg es _ rn rm _ =>
      let lanes := es.lanes s.sve.vlBytes
      let base := s.readReg64 (Reg.fromSPBits rn) + (s.readReg64 (Reg.fromZRBits rm) <<< es.shift)
      (List.range (lanes * nreg)).map (fun k => .memWrite (s.untagDataAddr (base + BitVec.ofNat 64 (k * es.bytes))) es.bytes) ++ [.varTime]
    | .ld1GatherScalarVec is64 msz _ firstFault scaled offSigned offIs64 pg rn zm _ =>
      if firstFault then [.varTime]
      else
        let es : SveElemSize := if is64 then .D64 else .S32
        let lanes := es.lanes s.sve.vlBytes
        let pgVal := s.readPReg (pg.zeroExtend 4)
        let base := s.readReg64 (Reg.fromSPBits rn)
        let zmVal := s.readZReg zm
        let scale := if scaled then msz.shift else 0
        let laneEffs := (List.range lanes).filterMap fun e =>
          if Sve.activePredElem pgVal e es.bytes then
            let rawOff := Sve.getZLane64 zmVal e es.bits
            let extOff :=
              if offIs64 then rawOff
              else if offSigned then (rawOff.truncate 32).signExtend 64
              else (rawOff.truncate 32).zeroExtend 64
            some (.memRead (s.untagDataAddr (base + (extOff <<< scale))) msz.bytes)
          else none
        .varTime :: laneEffs
    | .ld1GatherVecImm is64 msz _ firstFault pg zn _ imm5 =>
      if firstFault then [.varTime]
      else
        let es : SveElemSize := if is64 then .D64 else .S32
        let lanes := es.lanes s.sve.vlBytes
        let pgVal := s.readPReg (pg.zeroExtend 4)
        let znVal := s.readZReg zn
        let immOff := BitVec.ofNat 64 (imm5.toNat * msz.bytes)
        let laneEffs := (List.range lanes).filterMap fun e =>
          if Sve.activePredElem pgVal e es.bytes then
            let laneBase :=
              if is64 then Sve.getZLane64 znVal e 64
              else (Sve.getZLane64 znVal e 32).truncate 32 |>.zeroExtend 64
            some (.memRead (s.untagDataAddr (laneBase + immOff)) msz.bytes)
          else none
        .varTime :: laneEffs
    | .st1ScatterScalarVec is64 msz scaled offSigned offIs64 pg rn zm _ =>
      let es : SveElemSize := if is64 then .D64 else .S32
      let lanes := es.lanes s.sve.vlBytes
      let pgVal := s.readPReg (pg.zeroExtend 4)
      let base := s.readReg64 (Reg.fromSPBits rn)
      let zmVal := s.readZReg zm
      let scale := if scaled then msz.shift else 0
      let laneEffs := (List.range lanes).filterMap fun e =>
        if Sve.activePredElem pgVal e es.bytes then
          let rawOff := Sve.getZLane64 zmVal e es.bits
          let extOff :=
            if offIs64 then rawOff
            else if offSigned then (rawOff.truncate 32).signExtend 64
            else (rawOff.truncate 32).zeroExtend 64
          some (.memWrite (s.untagDataAddr (base + (extOff <<< scale))) msz.bytes)
        else none
      .varTime :: laneEffs
    | .st1ScatterVecImm is64 msz pg zn _ imm5 =>
      let es : SveElemSize := if is64 then .D64 else .S32
      let lanes := es.lanes s.sve.vlBytes
      let pgVal := s.readPReg (pg.zeroExtend 4)
      let znVal := s.readZReg zn
      let immOff := BitVec.ofNat 64 (imm5.toNat * msz.bytes)
      let laneEffs := (List.range lanes).filterMap fun e =>
        if Sve.activePredElem pgVal e es.bytes then
          let laneBase :=
            if is64 then Sve.getZLane64 znVal e 64
            else (Sve.getZLane64 znVal e 32).truncate 32 |>.zeroExtend 64
          some (.memWrite (s.untagDataAddr (laneBase + immOff)) msz.bytes)
        else none
      .varTime :: laneEffs
    | _ => [.varTime]

  -- Supervisor call (`SVC #0`); other `.system` traps (`BRK`, non-zero `SVC`) fail closed.
  | .system isHalt imm =>
    if !isHalt && imm == 0#16 then linuxSvcEffects s s' else [.varTime]

  -- Variable-latency integer division (`UDIV`/`SDIV`, tagged with width, signedness, and
  -- width-masked operands), bitwise `FMOV (general)` (non-DIT; emits `.nonDit` on source bits),
  -- and floating-point arithmetic/conversions (`.varTime` so constant-time proofs fail closed;
  -- per `ISA_A64_xml_A_profile-2026-06`, `fmov_float_gen.xml`, `fmov_float.xml`,
  -- `fmov_float_imm.xml`, and `fmov_advsimd.xml` are NOT on Arm's `FEAT_DIT` list — NEON crypto
  -- under DIT uses `UMOV`/`SMOV`/`INS`/`DUP`, which are DIT-covered. `fcsel_float.xml` is the
  -- sole FP instruction in `FEAT_DIT` and is conservatively `.varTime`.)
  | .dataProc2 w op _rd rn rm =>
    match op with
    | .UDIV => [.divOp w false (s.readReg w rn) (s.readReg w rm)]
    | .SDIV => [.divOp w true (s.readReg w rn) (s.readReg w rm)]
    | .LSLV | .LSRV | .ASRV | .RORV => []
  | .fmovGprVec sf ftype rmode opcode _ _ =>
    if fmovGprVecIsBitwise sf ftype rmode opcode then [] else [.varTime]
  | .fpDataProc1 .. | .fpDataProc2 .. | .fpCompare .. | .fpImm ..
  | .fpCondCompare .. | .fpCondSelect .. | .fpDataProc3 .. | .fpFixedConv ..
  | .simdFabdScalar .. | .simdIntToFpScalar .. | .simdFpToIntScalar ..
  | .simdFmulElem2s .. | .simdFaddpScalar .. => [.varTime]

  -- General-purpose loads & stores
  | .ldr _w sz _signed _rt addr =>
    if !checkAddrSPAligned s addr then []
    else let ea := s.untagDataAddr (evalAddrMode s addr).1; if s.mem.canRead ea sz.bytes then [.memRead ea sz.bytes] else []
  | .ldrLit w signed _rt offset =>
    let sz : MemWidth := if signed then .W32 else (w : MemWidth)
    let ea := s.untagDataAddr (s.pc + offset); if s.mem.canRead ea sz.bytes then [.memRead ea sz.bytes] else []
  | .str sz _rt addr =>
    if !checkAddrSPAligned s addr then []
    else let ea := s.untagDataAddr (evalAddrMode s addr).1; if s.mem.canWrite ea sz.bytes then [.memWrite ea sz.bytes] else []
  | .ldp w signed _rt1 _rt2 addr =>
    if !checkAddrSPAligned s addr then []
    else
      let rawEa := (evalAddrMode s addr).1; let sz := pairMemWidth w signed
      let step := BitVec.ofNat 64 sz.bytes
      let ea1 := s.untagDataAddr rawEa; let ea2 := s.untagDataAddr (rawEa + step)
      if s.mem.canRead ea1 sz.bytes && s.mem.canRead ea2 sz.bytes then
        [.memRead ea1 sz.bytes, .memRead ea2 sz.bytes]
      else []
  | .stp w _rt1 _rt2 addr =>
    if !checkAddrSPAligned s addr then []
    else
      let rawEa := (evalAddrMode s addr).1; let sz := pairMemWidth w false
      let step := BitVec.ofNat 64 sz.bytes
      let ea1 := s.untagDataAddr rawEa; let ea2 := s.untagDataAddr (rawEa + step)
      if s.mem.canWrite ea1 sz.bytes && s.mem.canWrite ea2 sz.bytes then
        [.memWrite ea1 sz.bytes, .memWrite ea2 sz.bytes]
      else []
  | .ldnp sz rn _rt _rt2 offset =>
    let addr := AddrMode.Offset rn offset
    if !checkAddrSPAligned s addr then []
    else
      let rawEa := (evalAddrMode s addr).1
      let msz := pairMemWidth (match sz with | .X64 => .W64 | _ => .W32) false
      let step := BitVec.ofNat 64 msz.bytes
      let ea1 := s.untagDataAddr rawEa; let ea2 := s.untagDataAddr (rawEa + step)
      if s.mem.canRead ea1 msz.bytes && s.mem.canRead ea2 msz.bytes then
        [.memRead ea1 msz.bytes, .memRead ea2 msz.bytes]
      else []
  | .stnp sz rn _rt _rt2 offset =>
    let addr := AddrMode.Offset rn offset
    if !checkAddrSPAligned s addr then []
    else
      let rawEa := (evalAddrMode s addr).1
      let msz := pairMemWidth (match sz with | .X64 => .W64 | _ => .W32) false
      let step := BitVec.ofNat 64 msz.bytes
      let ea1 := s.untagDataAddr rawEa; let ea2 := s.untagDataAddr (rawEa + step)
      if s.mem.canWrite ea1 msz.bytes && s.mem.canWrite ea2 msz.bytes then
        [.memWrite ea1 msz.bytes, .memWrite ea2 msz.bytes]
      else []
  | .dcZva rt =>
    let ea := s.untagDataAddr (s.readReg64 rt) &&& s.zvaGranule.alignMask
    let n := s.zvaGranule.bytes
    if s.mem.canWrite ea n then [.memWrite ea n] else []
  | .dcCvau rt | .icIvau rt =>
    let ea := s.untagDataAddr (s.readReg64 rt) &&& s.cacheLine.alignMask
    let n := s.cacheLine.bytes
    if s.mem.canRead ea n then [.memRead ea n] else []

  -- Atomics, exclusives, ordered loads/stores, & prefetch
  | .ldarStlr sz isLoad rn _rt =>
    if !checkRegSPAligned s rn then []
    else
      let ea := s.untagDataAddr (s.readReg64 rn)
      if !sz.isAligned ea then []
      else if isLoad then if s.mem.canRead ea sz.bytes then [.memRead ea sz.bytes] else []
      else if s.mem.canWrite ea sz.bytes then [.memWrite ea sz.bytes] else []
  | .ldxr sz _acq rn _rt =>
    if !checkRegSPAligned s rn then []
    else let ea := s.untagDataAddr (s.readReg64 rn); if sz.isAligned ea && s.mem.canRead ea sz.bytes then [.memRead ea sz.bytes] else []
  | .ldapr sz rn _rt =>
    if !s.cpu.lrcpc then [.varTime]
    else if !checkRegSPAligned s rn then []
    else let ea := s.untagDataAddr (s.readReg64 rn); if sz.isAligned ea && s.mem.canRead ea sz.bytes then [.memRead ea sz.bytes] else []
  | .stxr sz _rel _rs rn _rt =>
    if !checkRegSPAligned s rn then []
    else
      let ea := s.untagDataAddr (s.readReg64 rn)
      if sz.isAligned ea && s.mem.canWrite ea sz.bytes then
        let commits :=
          match s.exclMon with
          | some mon => mon.addr == ea && mon.size == sz.bytes && !s.exclWillFail
          | none => false
        -- On missing/mismatched monitor or spurious failure no bytes are written, so record width 0
        -- to keep `ea` observable without over-counting `memAccessBytes` or reading stale memory.
        [.memWrite ea (if commits then sz.bytes else 0)]
      else []
  | .ldxp sz _acq rn _rt _rt2 =>
    if !checkRegSPAligned s rn then []
    else
      let ea := s.untagDataAddr (s.readReg64 rn); let step := BitVec.ofNat 64 sz.bytes
      if (ea &&& (step + step - 1#64)) == 0#64 && s.mem.canRead ea (2 * sz.bytes) then
        [.memRead ea sz.bytes, .memRead (ea + step) sz.bytes]
      else []
  | .stxp sz _rel _rs rn _rt _rt2 =>
    if !checkRegSPAligned s rn then []
    else
      let ea := s.untagDataAddr (s.readReg64 rn); let step := BitVec.ofNat 64 sz.bytes
      if (ea &&& (step + step - 1#64)) == 0#64 && s.mem.canWrite ea (2 * sz.bytes) then
        let commits :=
          match s.exclMon with
          | some mon => mon.addr == ea && mon.size == 2 * sz.bytes && !s.exclWillFail
          | none => false
        let n := if commits then sz.bytes else 0
        [.memWrite ea n, .memWrite (ea + step) n]
      else []
  | .cas sz _acq _rel rs rn _rt =>
    if !s.cpu.lse then [.varTime]
    else if !checkRegSPAligned s rn then []
    else
      let ea := s.untagDataAddr (s.readReg64 rn)
      if sz.isAligned ea && s.mem.canRead ea sz.bytes && s.mem.canWrite ea sz.bytes then
        let expected := match sz with
          | .B8 => ((s.readReg64 rs).truncate 8).zeroExtend 64
          | .H16 => ((s.readReg64 rs).truncate 16).zeroExtend 64
          | .W32 => ((s.readReg64 rs).truncate 32).zeroExtend 64
          | .X64 => s.readReg64 rs
        if s.mem.readSized sz false ea == expected then [.memRead ea sz.bytes, .memWrite ea sz.bytes]
        else [.memRead ea sz.bytes]
      else []
  | .casp sz _acq _rel rs rs2 rn _rt _rt2 =>
    if !s.cpu.lse then [.varTime]
    else if !checkRegSPAligned s rn then []
    else
      let ea := s.untagDataAddr (s.readReg64 rn); let step := BitVec.ofNat 64 sz.bytes
      if (ea &&& (step + step - 1#64)) == 0#64 &&
         s.mem.canRead ea (2 * sz.bytes) && s.mem.canWrite ea (2 * sz.bytes) then
        let w : RegWidth := match sz with | .X64 => .W64 | _ => .W32
        let reads := [.memRead ea sz.bytes, .memRead (ea + step) sz.bytes]
        if s.mem.readSized sz false ea == s.readReg w rs &&
           s.mem.readSized sz false (ea + step) == s.readReg w rs2 then
          reads ++ [.memWrite ea sz.bytes, .memWrite (ea + step) sz.bytes]
        else reads
      else []
  | .atomicRmw _op sz _acq _rel _rs rn _rt =>
    if !s.cpu.lse then [.varTime]
    else if !checkRegSPAligned s rn then []
    else
      let ea := s.untagDataAddr (s.readReg64 rn)
      if sz.isAligned ea && s.mem.canRead ea sz.bytes && s.mem.canWrite ea sz.bytes then
        [.memRead ea sz.bytes, .memWrite ea sz.bytes]
      else []
  | .ldapurStlur sz opc rn _rt offset =>
    if !s.cpu.lrcpc2Enabled then [.varTime]
    else if !checkRegSPAligned s rn then []
    else
      let ea := s.untagDataAddr (s.readReg64 rn + offset)
      if !sz.isAligned ea then []
      else if opc == 0#2 then if s.mem.canWrite ea sz.bytes then [.memWrite ea sz.bytes] else []
      else if s.mem.canRead ea sz.bytes then [.memRead ea sz.bytes] else []
  | .prfm _prfop addr => [.memRead (s.untagDataAddr (evalAddrMode s addr).1) 0]
  | .prfmLit _prfop offset => [.memRead (s.untagDataAddr (s.pc + offset)) 0]

  -- SIMD/FP loads & stores
  | .ldrSimd sz _vt addr =>
    if !checkAddrSPAligned s addr then []
    else let ea := s.untagDataAddr (evalAddrMode s addr).1; if s.mem.canRead ea sz.bytes then [.memRead ea sz.bytes] else []
  | .strSimd sz _vt addr =>
    if !checkAddrSPAligned s addr then []
    else let ea := s.untagDataAddr (evalAddrMode s addr).1; if s.mem.canWrite ea sz.bytes then [.memWrite ea sz.bytes] else []
  | .ldrSimdLit sz _vt offset =>
    let ea := s.untagDataAddr (s.pc + offset); if s.mem.canRead ea sz.bytes then [.memRead ea sz.bytes] else []
  | .ldpSimd sz _vt1 _vt2 addr =>
    if !checkAddrSPAligned s addr then []
    else
      let rawEa := (evalAddrMode s addr).1; let step := BitVec.ofNat 64 sz.bytes
      let ea1 := s.untagDataAddr rawEa; let ea2 := s.untagDataAddr (rawEa + step)
      if s.mem.canRead ea1 sz.bytes && s.mem.canRead ea2 sz.bytes then
        [.memRead ea1 sz.bytes, .memRead ea2 sz.bytes]
      else []
  | .stpSimd sz _vt1 _vt2 addr =>
    if !checkAddrSPAligned s addr then []
    else
      let rawEa := (evalAddrMode s addr).1; let step := BitVec.ofNat 64 sz.bytes
      let ea1 := s.untagDataAddr rawEa; let ea2 := s.untagDataAddr (rawEa + step)
      if s.mem.canWrite ea1 sz.bytes && s.mem.canWrite ea2 sz.bytes then
        [.memWrite ea1 sz.bytes, .memWrite ea2 sz.bytes]
      else []
  | .ldnpSimd sz _vt1 _vt2 rn offset =>
    if !checkRegSPAligned s rn then []
    else
      let rawEa := s.readReg64 rn + offset; let step := BitVec.ofNat 64 sz.bytes
      let ea1 := s.untagDataAddr rawEa; let ea2 := s.untagDataAddr (rawEa + step)
      if s.mem.canRead ea1 sz.bytes && s.mem.canRead ea2 sz.bytes then
        [.memRead ea1 sz.bytes, .memRead ea2 sz.bytes]
      else []
  | .stnpSimd sz _vt1 _vt2 rn offset =>
    if !checkRegSPAligned s rn then []
    else
      let rawEa := s.readReg64 rn + offset; let step := BitVec.ofNat 64 sz.bytes
      let ea1 := s.untagDataAddr rawEa; let ea2 := s.untagDataAddr (rawEa + step)
      if s.mem.canWrite ea1 sz.bytes && s.mem.canWrite ea2 sz.bytes then
        [.memWrite ea1 sz.bytes, .memWrite ea2 sz.bytes]
      else []
  | .st1SinglePost _q _rm opcode sBit size rn _vt =>
    if !validSimdLdSt1Single opcode sBit size || !checkRegSPAligned s rn then []
    else
      let msz := simdSingleWidth opcode size; let ea := s.untagDataAddr (s.readReg64 rn)
      if s.mem.canWrite ea msz.bytes then [.memWrite ea msz.bytes] else []
  | .simdLdSt1Single isLoad _q _postIdx _rm opcode sBit size rn _vt =>
    if !validSimdLdSt1Single opcode sBit size || !checkRegSPAligned s rn then []
    else
      let msz := simdSingleWidth opcode size; let ea := s.untagDataAddr (s.readReg64 rn)
      if isLoad then if s.mem.canRead ea msz.bytes then [.memRead ea msz.bytes] else []
      else if s.mem.canWrite ea msz.bytes then [.memWrite ea msz.bytes] else []
  | .simdLdStSingle isLoad _q _postIdx selem _rm scale sBit size rn _vt =>
    if !validSimdLdStSingle scale sBit size || !(selem == 2 || selem == 3 || selem == 4) ||
       !checkRegSPAligned s rn then []
    else
      let elemBytes := (simdLdStSingleWidth scale size).bytes; let rawEa := s.readReg64 rn
      if isLoad then
        if simdCanReadElems s rawEa elemBytes selem then
          simdElemEffects true s rawEa elemBytes selem
        else []
      else if simdCanWriteElems s rawEa elemBytes selem then
        simdElemEffects false s rawEa elemBytes selem
      else []
  | .simdLdSt1Multi isLoad q _size nregs rn _postIdx _rm _vt =>
    if !(nregs == 1 || nregs == 2 || nregs == 3 || nregs == 4) || !checkRegSPAligned s rn then []
    else
      let elemBytes := (SimdMemSize.ofQ q).bytes; let rawEa := s.readReg64 rn
      if isLoad then
        if simdCanReadElems s rawEa elemBytes nregs then
          simdElemEffects true s rawEa elemBytes nregs
        else []
      else if simdCanWriteElems s rawEa elemBytes nregs then
        simdElemEffects false s rawEa elemBytes nregs
      else []
  | .simdLdStMulti isLoad q size selem rn _postIdx _rm _vt =>
    if (size == 3#2 && !q) || !(selem == 2 || selem == 3 || selem == 4) ||
       !checkRegSPAligned s rn then []
    else
      let elemBytes := (SimdMemSize.ofQ q).bytes; let rawEa := s.readReg64 rn
      if isLoad then
        if simdCanReadElems s rawEa elemBytes selem then
          simdElemEffects true s rawEa elemBytes selem
        else []
      else if simdCanWriteElems s rawEa elemBytes selem then
        simdElemEffects false s rawEa elemBytes selem
      else []
  | .simdLd1r _q size rn _postIdx _rm _vt =>
    if !checkRegSPAligned s rn then []
    else
      let msz := MemWidth.ofBits size; let ea := s.untagDataAddr (s.readReg64 rn)
      if s.mem.canRead ea msz.bytes then [.memRead ea msz.bytes] else []
  | .simdLd2r _q size rn _postIdx _rm _vt =>
    if !checkRegSPAligned s rn then []
    else
      let elemBytes := (MemWidth.ofBits size).bytes; let rawEa := s.readReg64 rn
      if simdCanReadElems s rawEa elemBytes 2 then simdElemEffects true s rawEa elemBytes 2 else []
  | .simdLd3r _q size rn _postIdx _rm _vt =>
    if !checkRegSPAligned s rn then []
    else
      let elemBytes := (MemWidth.ofBits size).bytes; let rawEa := s.readReg64 rn
      if simdCanReadElems s rawEa elemBytes 3 then simdElemEffects true s rawEa elemBytes 3 else []
  | .simdLd4r _q size rn _postIdx _rm _vt =>
    if !checkRegSPAligned s rn then []
    else
      let elemBytes := (MemWidth.ofBits size).bytes; let rawEa := s.readReg64 rn
      if simdCanReadElems s rawEa elemBytes 4 then simdElemEffects true s rawEa elemBytes 4 else []

/-- Individual register operands of `AddrMode` (`RegOffset` keeps cancelling `(base, index)` pairs
    observable; `PreIndex`/`PostIndex`/`Offset`/`UnscaledOffset` keep the base register's top-byte
    `TBI0` tag bits observable when `PSTATE.DIT = 0` or on non-DIT-covered ops such as `PRFM`). -/
def addrModeDataVals (s : State) : AddrMode → List (BitVec 64)
  | .RegOffset base index _ _ => [s.readReg64 base, s.readReg64 index]
  | .PreIndex base _ | .PostIndex base _ | .Offset base _ | .UnscaledOffset base _ =>
    [s.readReg64 base]

/-- Base register `Xn` and optional register post-index stride `Xm` read by AdvSIMD structure
    loads/stores when `postIdx = true` (`rm = 31` selects the immediate transfer-size stride). -/
def postIdxRegVals (s : State) (postIdx : Bool) (rn : Reg) (rm : BitVec 5) : List (BitVec 64) :=
  if postIdx then
    if rm != 31#5 then [s.readReg64 rn, s.readReg64 (Reg.fromZRBits rm)]
    else [s.readReg64 rn]
  else []

/-- Split a 128-bit SIMD/FP register `v` into `[lo64, hi64]`. -/
def vregWords (s : State) (v : VReg) : List (BitVec 64) :=
  let x := s.vregs.read v
  [x.truncate 64, (x >>> 64).truncate 64]

/-- Loaded (`s.mem`) and stored (`s'.mem`) data bytes for memory-transfer effects in `effs`,
    packed into little-endian 64-bit words. -/
def memDataWords (s s' : State) (effs : List Effect) : List (BitVec 64) :=
  effs.flatMap fun
    | .memRead ea n => if n > 0 then packBytesLE (s.mem.readBytes ea n) else []
    | .memWrite ea n => if n > 0 then packBytesLE (s'.mem.readBytes ea n) else []
    | _ => []

/-- True when `PSTATE.DIT = 1` guarantees data-independent timing for `inst` per the official
    ARM A-Profile A64 XML (`ISA_A64_xml_A_profile-2026-06`, `<operationalnotes>` citing
    `ARMARM_BEICCDDAB3` "About PSTATE.DIT"), or `inst` is a control-flow/immediate/system
    instruction whose architectural effects are already captured by `.pc` / `.svcObs` / `.divOp` /
    `.varTime` (no wildcard catchall, so extending `Arm64.Instr` requires auditing `FEAT_DIT`).

    Key Arm ARM classifications verified against `ISA_A64_xml_A_profile-2026-06`:
    - **DIT-covered (`true`)**: `CRC32{B,H,W,X}` (`crc32.xml`) and `CRC32C{B,H,W,X}`
      (`crc32c.xml`); all modeled GP integer ALU, shifts, multiplies, non-literal loads/stores,
      ordered/exclusive accesses, LSE `LD<op>`/`ST<op>` atomics (except `SWP`), crypto
      (`AES*`, `SHA*`, `PMULL`, `RAX1`, `EOR3`, `BCAX`, `XAR`), and non-saturating /
      non-rounding-halving AdvSIMD integer ops (plus `SQDMULH`, `SQRDMULH`, `SQRDMLAH`).
    - **Not DIT-covered (`false`, emits `.nonDit` even when `PSTATE.DIT = 1`)**:
      * `CAS*`, `CASP*`, `SWP*` (`cas.xml`, `casb.xml`, `cash.xml`, `casp.xml`, `swp*.xml`;
        memory-access footprints assume `Unpredictable_WRITEFAILEDCAS = false`, matching `Eval.lean`);
      * Prefetch hints `PRFM`/`PRFUM` (`prfm_imm.xml`, `prfm_reg.xml`, `prfm_lit.xml`, `prfum.xml`);
      * PC-relative literal loads `LDR`/`LDRSW` (literal, GP and SIMD&FP: `ldr_lit_gen.xml`,
        `ldrsw_lit.xml`, `ldr_lit_fpsimd.xml`);
      * `MRS`/`MSR` (register) and `DC ZVA` (`mrs.xml`, `msr_reg.xml`, `dc_sys.xml`);
      * Bitwise `FMOV (general)` (`fmov_float_gen.xml`, the six GPR↔SIMD move encodings);
      * AdvSIMD saturating, rounding-halving, and reciprocal-estimate integer ops:
        `SQADD`/`UQADD`, `SQSUB`/`UQSUB`, `SRHADD`/`URHADD`, `SQSHL`/`UQSHL`, `SQRSHL`/`UQRSHL`,
        `SQSHLU`, `SQSHRN`/`SQRSHRN`/`UQSHRN`/`UQRSHRN`, `SQSHRUN`/`SQRSHRUN`, `SUQADD`/`USQADD`,
        `SQABS`/`SQNEG`, `SQXTN`/`UQXTN`, `SQXTUN`, `SQRDMLSH`, `SQDMLAL`, `SQDMLSL`, `SQDMULL`,
        `URECPE`, `URSQRTE`.
    - **Branches under `PSTATE.DIT = 1` (architectural assumption)**: branch instructions
      (`B.<cond>`, `CBZ`/`CBNZ`, `TBZ`/`TBNZ`, `BR`, `BLR`, `RET`) are marked `true` because their
      control-flow observability is captured by `.branch taken` and `.pc`. At `PSTATE.DIT = 1`,
      conditional branches expose only the 1-bit `taken` outcome (not the remaining bits of `Rt`
      or other `NZCV` flags), and indirect branches expose the target address via `.pc`.
    - **Not DIT-covered (`false`, already `.varTime` / `.divOp`)**: scalar & vector FP arithmetic
      and conversions, trapping/unallocated encodings (`UDF`, `BRK`, non-zero `SVC`, unmodeled
      SIMD sub-opcodes), and `UDIV`/`SDIV`. -/
def isDitCovered : Instr → Bool
  | .adr .. | .addSubImm .. | .logicalImm .. | .moveWide .. | .bitfield .. | .extr ..
  | .b .. | .bl .. | .bCond .. | .cbz .. | .tbz .. | .br .. | .blr .. | .ret ..
  | .nop | .barrier .. | .msrDitImm ..
  | .logicalShift .. | .addSubShift .. | .addSubExt .. | .addSubCarry ..
  | .condCompareReg .. | .condCompareImm .. | .condSelect .. | .dataProc1 ..
  | .dataProc3 .. | .crc32 ..
  | .ldr .. | .str .. | .ldp .. | .stp .. | .ldnp .. | .stnp ..
  | .ldarStlr .. | .ldxr .. | .stxr .. | .ldxp .. | .stxp .. | .ldapr .. | .ldapurStlur ..
  | .ldrSimd .. | .strSimd .. | .ldpSimd .. | .stpSimd .. | .ldnpSimd .. | .stnpSimd ..
  | .st1SinglePost .. | .simdLdSt1Single .. | .simdLdStSingle ..
  | .simdLdSt1Multi .. | .simdLdStMulti ..
  | .simdLd1r .. | .simdLd2r .. | .simdLd3r .. | .simdLd4r ..
  | .simdTbl ..
  | .simdAddpScalar .. | .simdDupScalar .. | .simdShlScalar .. | .simdPmull ..
  | .aes .. | .cryptoSha2Reg .. | .cryptoSha3Reg .. | .cryptoSha512Reg2 ..
  | .cryptoSha512Reg3 .. | .cryptoSha3FourReg .. | .cryptoXar .. => true
  | .hint imm => isPureNopHint imm
  | .system isHalt imm => !isHalt && imm == 0#16
  | .dataProc2 _ op _ _ _ =>
    match op with
    | .LSLV | .LSRV | .ASRV | .RORV => true
    | .UDIV | .SDIV => false
  | .udf .. | .prfm .. | .prfmLit ..
  | .sysReg .. | .dcZva .. | .dcCvau .. | .icIvau .. | .ldrLit .. | .ldrSimdLit .. | .cas .. | .casp .. => false
  | .atomicRmw op .. => atomicOpIsDitCovered op
  | .fmovGprVec .. | .fpDataProc1 .. | .fpDataProc2 .. | .fpCompare .. | .fpImm ..
  | .fpCondCompare .. | .fpCondSelect .. | .fpDataProc3 .. | .fpFixedConv ..
  | .simdFabdScalar .. | .simdIntToFpScalar .. | .simdFpToIntScalar ..
  | .simdFmulElem2s .. | .simdFaddpScalar .. => false
  | .simdInsDup q op imm5 imm4 _ _ => simdInsDupIsValid q op imm5 imm4
  | .simdPermute q size _ opcode _ _ => simdPermuteIsValid q size opcode
  | .simdExt q _ imm4 _ _ => simdExtIsValid q imm4
  | .simdImmShift q op immh _ opc _ _ => simdImmShiftOpTiming q op immh opc == .ditSafe
  | .simdThreeSame q u size _ opc _ _ => simdThreeSameOpTiming q u size opc == .ditSafe
  | .simdTwoRegMisc q u size opc _ _ => simdTwoRegMiscOpTiming q u size opc == .ditSafe
  | .simdAcrossLanes q u size opc _ _ => simdAcrossLanesOpTiming q u size opc == .ditSafe
  | .simdThreeDiff _ _ size _ opc _ _ => simdThreeDiffOpTiming size opc == .ditSafe
  | .simdElem op => simdElemOpTiming op == .ditSafe
  | .simdScalar op => simdScalarOpTiming op == .ditSafe
  | .sve _ => false

/-- Data values (source register values, including destination registers the instruction also
    reads, NZCV flags, or loaded/stored memory words) observable when `inst` executes without
    `FEAT_DIT` coverage (`PSTATE.DIT = 0` or `isDitCovered inst = false`). Pure control/immediate
    ops (`B`, `BL`, `NOP`, `HINT`, `BARRIER`, `MSR DIT, #imm`, `ADR`, `MOVZ`/`MOVN`,
    `MOVI`/`MVNI`), `UDIV`/`SDIV` (already `.divOp`), and `.varTime` ops return `[]`.
    Assumption: `SVC #0` returns `[]` because the Linux kernel runs with `PSTATE.DIT = 1` on
    entry (arm64 kernel DIT support). -/
def nonDitDataVals (s s' : State) (inst : Instr) (baseEffs : List Effect) : List (BitVec 64) :=
  match inst with
  | .b .. | .bl .. | .nop | .hint .. | .barrier .. | .msrDitImm .. | .udf ..
  | .adr .. | .system .. | .prfmLit ..
  | .fpDataProc1 .. | .fpDataProc2 .. | .fpCompare .. | .fpImm ..
  | .fpCondCompare .. | .fpCondSelect .. | .fpDataProc3 .. | .fpFixedConv ..
  | .simdFabdScalar .. | .simdIntToFpScalar .. | .simdFpToIntScalar ..
  | .simdFmulElem2s .. | .simdFaddpScalar .. => []
  | .prfm _ addr => addrModeDataVals s addr
  | .fmovGprVec sf ftype rmode opcode rn rd =>
    if opcode == 0b110#3 then
      if !sf && ftype == 0b00#2 && rmode == 0b00#2 then [(s.readVReg32 rn).zeroExtend 64]
      else if sf && ftype == 0b01#2 && rmode == 0b00#2 then [s.readVReg64 rn]
      else if sf && ftype == 0b10#2 && rmode == 0b01#2 then [(s.readVReg128 rn).extractLsb' 64 64]
      else []
    else if opcode == 0b111#3 then
      let src := Reg.fromZRBits rn
      if !sf && ftype == 0b00#2 && rmode == 0b00#2 then [(s.readReg32 src).zeroExtend 64]
      else if sf && ftype == 0b01#2 && rmode == 0b00#2 then [s.readReg64 src]
      else if sf && ftype == 0b10#2 && rmode == 0b01#2 then
        [(s.readVReg128 rd).truncate 64, s.readReg64 src]
      else []
    else []
  | .moveWide w op rd _ _ => if op == .MOVK then [s.readReg w rd] else []
  | .addSubImm w _ _ rn _ _ | .logicalImm w _ _ rn _ | .dataProc1 w _ _ rn => [s.readReg w rn]
  | .bitfield w op rd rn _ _ =>
    if op == .BFM then [s.readReg w rn, s.readReg w rd] else [s.readReg w rn]
  | .extr w _ rn rm _ | .logicalShift w _ _ rn rm _ _
  | .addSubShift w _ _ rn rm _ _ | .addSubExt w _ _ rn rm _ _ => [s.readReg w rn, s.readReg w rm]
  | .addSubCarry w _ _ rn rm | .condCompareReg w _ rn rm _ _ | .condSelect w _ _ rn rm _ =>
    [s.readReg w rn, s.readReg w rm, pstateBits s.pstate]
  | .condCompareImm w _ rn _ _ _ => [s.readReg w rn, pstateBits s.pstate]
  | .dataProc2 w op _ rn rm =>
    match op with
    | .UDIV | .SDIV => []
    | .LSLV | .LSRV | .ASRV | .RORV => [s.readReg w rn, s.readReg w rm]
  | .dataProc3 w op _ rn rm ra =>
    match op with
    | .SMADDL | .SMSUBL | .UMADDL | .UMSUBL =>
      [s.readReg .W32 rn, s.readReg .W32 rm, s.readReg64 ra]
    | .MADD | .MSUB =>
      [s.readReg w rn, s.readReg w rm, s.readReg w ra]
    | .SMULH | .UMULH =>
      [s.readReg64 rn, s.readReg64 rm]
  | .crc32 _ sz _ rn rm =>
    [s.readReg .W32 rn, s.readReg (match sz with | .X64 => .W64 | _ => .W32) rm]
  | .bCond _ _ => [pstateBits s.pstate]
  | .cbz w _ rt _ => [s.readReg w rt]
  | .tbz _ _ rt _ _ => [s.readReg64 rt]
  | .br rn | .blr rn | .ret rn | .dcZva rn | .dcCvau rn | .icIvau rn => [s.readReg64 rn]
  | .sysReg isRead sysreg rt =>
    if isRead then
      match sysRegReadVal? s sysreg with
      | some v => [v]
      | none => []
    else if sysRegWriteKnown s.cpu sysreg then
      [s.readReg64 rt]
    else []
  | .ldr _ _ _ _ addr | .str _ _ addr | .ldp _ _ _ _ addr | .stp _ _ _ addr
  | .ldrSimd _ _ addr | .strSimd _ _ addr | .ldpSimd _ _ _ addr | .stpSimd _ _ _ addr =>
    addrModeDataVals s addr ++ memDataWords s s' baseEffs
  | .ldrLit .. | .ldnp .. | .stnp ..
  | .ldarStlr .. | .ldxr .. | .ldxp .. | .ldapr .. | .ldapurStlur ..
  | .ldrSimdLit .. | .ldnpSimd .. | .stnpSimd .. => memDataWords s s' baseEffs
  | .stxr _ _ _ _ rt => s.readReg64 rt :: memDataWords s s' baseEffs
  | .stxp _ _ _ _ rt rt2 => s.readReg64 rt :: s.readReg64 rt2 :: memDataWords s s' baseEffs
  | .st1SinglePost _ rm _ _ _ rn _ =>
    postIdxRegVals s true rn rm ++ memDataWords s s' baseEffs
  | .simdLdSt1Multi _ _ _ _ rn postIdx rm _ | .simdLdStMulti _ _ _ _ rn postIdx rm _
  | .simdLd1r _ _ rn postIdx rm _ | .simdLd2r _ _ rn postIdx rm _
  | .simdLd3r _ _ rn postIdx rm _ | .simdLd4r _ _ rn postIdx rm _ =>
    postIdxRegVals s postIdx rn rm ++ memDataWords s s' baseEffs
  | .simdLdSt1Single isLoad _ postIdx rm _ _ _ rn vt =>
    postIdxRegVals s postIdx rn rm ++
    (if isLoad then vregWords s vt else []) ++ memDataWords s s' baseEffs
  | .simdLdStSingle isLoad _ postIdx selem rm _ _ _ rn vt =>
    postIdxRegVals s postIdx rn rm ++
    (if isLoad then (List.range selem).flatMap fun i => vregWords s (vt + BitVec.ofNat 5 i) else []) ++
    memDataWords s s' baseEffs
  | .cas _ _ _ rs rn rt =>
    s.readReg64 rs :: s.readReg64 rn :: s.readReg64 rt :: memDataWords s s' baseEffs
  | .atomicRmw _ _ _ _ rs rn _ => s.readReg64 rs :: s.readReg64 rn :: memDataWords s s' baseEffs
  | .casp _ _ _ rs rs2 rn rt rt2 =>
    s.readReg64 rs :: s.readReg64 rs2 :: s.readReg64 rn :: s.readReg64 rt :: s.readReg64 rt2 ::
      memDataWords s s' baseEffs
  | .simdImmShift q op immh _ opc rn rd =>
    if simdImmShiftOpTiming q op immh opc == .varTime then []
    else if immh == 0#4 then
      let cmode := opc.extractLsb' 1 4
      if (cmode &&& 0b1001#4) == 0b0001#4 || (cmode &&& 0b1101#4) == 0b1001#4 then
        vregWords s rd
      else []
    else vregWords s rn ++ vregWords s rd
  | .simdInsDup q op imm5 imm4 rn rd =>
    if simdInsDupIsValid q op imm5 imm4 then
      (if !op then [s.readReg64 (Reg.fromZRBits rn)] else []) ++ vregWords s rn ++ vregWords s rd
    else []
  | .simdTwoRegMisc q u size opc rn rd =>
    if simdTwoRegMiscOpTiming q u size opc == .varTime then []
    else vregWords s rn ++ vregWords s rd
  | .simdAcrossLanes q u size opc rn _ =>
    if simdAcrossLanesOpTiming q u size opc == .varTime then []
    else vregWords s rn
  | .simdAddpScalar rn _ | .simdDupScalar _ rn _ | .simdShlScalar _ rn _ => vregWords s rn
  | .simdThreeSame q u size rm opc rn rd =>
    if simdThreeSameOpTiming q u size opc == .varTime then []
    else vregWords s rn ++ vregWords s rm ++ vregWords s rd
  | .simdThreeDiff _ _ size rm opc rn rd =>
    if simdThreeDiffOpTiming size opc == .varTime then []
    else vregWords s rn ++ vregWords s rm ++ vregWords s rd
  | .simdPermute q size rm opcode rn _ =>
    if simdPermuteIsValid q size opcode then vregWords s rn ++ vregWords s rm else []
  | .simdExt q rm imm4 rn _ =>
    if simdExtIsValid q imm4 then vregWords s rn ++ vregWords s rm else []
  | .simdPmull _ _ rm rn _ | .cryptoXar rm _ rn _ => vregWords s rn ++ vregWords s rm
  | .simdTbl _ rm len isTbx rn rd =>
    vregWords s rm ++ (if isTbx then vregWords s rd else []) ++
    (List.range (len.toNat + 1)).flatMap fun i => vregWords s (rn + BitVec.ofNat 5 i)
  | .aes _ rd rn | .cryptoSha2Reg _ rn rd | .cryptoSha512Reg2 rn rd =>
    vregWords s rd ++ vregWords s rn
  | .cryptoSha3Reg _ rm rn rd | .cryptoSha512Reg3 _ rm rn rd =>
    vregWords s rd ++ vregWords s rn ++ vregWords s rm
  | .cryptoSha3FourReg _ rm ra rn _ =>
    vregWords s rn ++ vregWords s rm ++ vregWords s ra
  | .simdElem op =>
    match op with
    | .fp .. => []
    | .int _ _ _ _ _ rm rn rd | .dot _ _ _ rm rn rd =>
      vregWords s rn ++ vregWords s rm ++ vregWords s rd
  | .simdScalar op =>
    if simdScalarOpTiming op == .varTime then []
    else
      match op with
      | .threeSame _ _ rm _ rn rd | .threeDiff _ rm _ rn rd =>
        vregWords s rn ++ vregWords s rm ++ vregWords s rd
      | .shiftImm _ _ _ _ rn rd | .twoRegMisc _ _ _ rn rd | .pairwise _ _ rn rd =>
        vregWords s rn ++ vregWords s rd
  | .sve _ => []

/-- Single-instruction effects for `inst` in transition `(s, s')`: appends `.nonDit vals` when
    `PSTATE.DIT = 0` (`s.dit = false`) or `inst` is outside Arm's `FEAT_DIT` list
    (`isDitCovered inst = false`) and `inst` accesses register/flag/memory data values. -/
def instEffects (s s' : State) (inst : Instr) : List Effect :=
  let base := instEffectsBase s s' inst
  if s.dit && isDitCovered inst then base
  else
    match nonDitDataVals s s' inst base with
    | [] => base
    | vals => base ++ [.nonDit vals]

/-- Effects emitted by one transition `Step prog s s'`. -/
def stepEffects (prog : Program) (s s' : State) : List Effect :=
  match prog.fetchState s with
  | some inst => .pc s.pc :: instEffects s s' inst
  | none => [.pc s.pc]

/-! ## 4. Traced Multi-Step Relation (`StepsTrace`) -/

/-- Reflexive-transitive closure of `Arm64.Step` accumulating `stepEffects prog s1 s2`. -/
inductive StepsTrace (prog : Program) : State → State → List Effect → Prop where
  | refl (s : State) : StepsTrace prog s s []
  | step {s1 s2 s3 : State} {tr : List Effect}
      (h1 : Step prog s1 s2) (h2 : StepsTrace prog s2 s3 tr) :
      StepsTrace prog s1 s3 (stepEffects prog s1 s2 ++ tr)

/-- Inductive demonic reachability (`AF done` with step-totality along every branch) accumulating
    the emitted `Effect` trace prefix `tr` (`tr ++ stepEffects prog s s'` at each step). -/
inductive StepReachesTrace (prog : Program) (done : State → List Effect → Prop) :
    State → List Effect → Prop where
  | here {s : State} {tr : List Effect} (hdone : done s tr) :
      StepReachesTrace prog done s tr
  | step {s : State} {tr : List Effect}
      (hrun : s.status = .Running)
      (hprog : ∃ s', Step prog s s')
      (hnext : ∀ s', Step prog s s' → StepReachesTrace prog done s' (tr ++ stepEffects prog s s')) :
      StepReachesTrace prog done s tr

end Arm64

end
