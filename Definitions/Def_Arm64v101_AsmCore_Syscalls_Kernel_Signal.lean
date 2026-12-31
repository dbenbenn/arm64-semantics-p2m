/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/AsmCore/Syscalls/Kernel/Signal.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Common

/-!
# Signal and Abort Syscalls (`AsmCore.Syscalls.Kernel.Signal`)

Linux 7.3 signal ABI constants, `SigAction`/`SigAltStack` binary layouts, and execution semantics
for `rt_sigprocmask` (`kernel/signal.c:3247`), `sigaltstack` (`kernel/signal.c:4515`,
`include/linux/sched/signal.h:571-608`), `rt_sigaction` (`kernel/signal.c:4551`), `tgkill`
(`kernel/signal.c:4024`), and `tkill` (`kernel/signal.c:4038`).
-/

@[expose] public section

namespace AsmCore

/-- POSIX / Linux `SIGHUP` signal number (`1`, `include/uapi/asm-generic/signal.h:15`). -/
def LINUX_SIGHUP : BitVec 32 := 1#32

/-- POSIX / Linux `SIGINT` signal number (`2`, `include/uapi/asm-generic/signal.h:16`). -/
def LINUX_SIGINT : BitVec 32 := 2#32

/-- POSIX / Linux `SIGQUIT` signal number (`3`, `include/uapi/asm-generic/signal.h:17`). -/
def LINUX_SIGQUIT : BitVec 32 := 3#32

/-- POSIX / Linux `SIGILL` signal number (`4`, `include/uapi/asm-generic/signal.h:18`). -/
def LINUX_SIGILL : BitVec 32 := 4#32

/-- POSIX / Linux `SIGTRAP` signal number (`5`, `include/uapi/asm-generic/signal.h:19`). -/
def LINUX_SIGTRAP : BitVec 32 := 5#32

/-- POSIX / Linux `SIGABRT` (`SIGIOT`) signal number (`6`, `include/uapi/asm-generic/signal.h:20`). -/
def LINUX_SIGABRT : BitVec 32 := 6#32

/-- POSIX / Linux `SIGBUS` signal number (`7`, `include/uapi/asm-generic/signal.h:21`). -/
def LINUX_SIGBUS : BitVec 32 := 7#32

/-- POSIX / Linux `SIGFPE` signal number (`8`, `include/uapi/asm-generic/signal.h:22`). -/
def LINUX_SIGFPE : BitVec 32 := 8#32

/-- POSIX / Linux `SIGKILL` signal number (`9`, `include/uapi/asm-generic/signal.h:23`). -/
def LINUX_SIGKILL : BitVec 32 := 9#32

/-- POSIX / Linux `SIGUSR1` signal number (`10`, `include/uapi/asm-generic/signal.h:24`). -/
def LINUX_SIGUSR1 : BitVec 32 := 10#32

/-- POSIX / Linux `SIGSEGV` signal number (`11`, `include/uapi/asm-generic/signal.h:25`). -/
def LINUX_SIGSEGV : BitVec 32 := 11#32

/-- POSIX / Linux `SIGUSR2` signal number (`12`, `include/uapi/asm-generic/signal.h:26`). -/
def LINUX_SIGUSR2 : BitVec 32 := 12#32

/-- POSIX / Linux `SIGPIPE` signal number (`13`, `include/uapi/asm-generic/signal.h:27`). -/
def LINUX_SIGPIPE : BitVec 32 := 13#32

/-- POSIX / Linux `SIGALRM` signal number (`14`, `include/uapi/asm-generic/signal.h:28`). -/
def LINUX_SIGALRM : BitVec 32 := 14#32

/-- POSIX / Linux `SIGTERM` signal number (`15`, `include/uapi/asm-generic/signal.h:29`). -/
def LINUX_SIGTERM : BitVec 32 := 15#32

/-- POSIX / Linux `SIGSTKFLT` signal number (`16`, `include/uapi/asm-generic/signal.h:30`). -/
def LINUX_SIGSTKFLT : BitVec 32 := 16#32

/-- POSIX / Linux `SIGCHLD` signal number (`17`, `include/uapi/asm-generic/signal.h:31`). -/
def LINUX_SIGCHLD : BitVec 32 := 17#32

/-- POSIX / Linux `SIGCONT` signal number (`18`, `include/uapi/asm-generic/signal.h:32`). -/
def LINUX_SIGCONT : BitVec 32 := 18#32

/-- POSIX / Linux `SIGSTOP` signal number (`19`, `include/uapi/asm-generic/signal.h:33`). -/
def LINUX_SIGSTOP : BitVec 32 := 19#32

/-- POSIX / Linux `SIGTSTP` signal number (`20`, `include/uapi/asm-generic/signal.h:34`). -/
def LINUX_SIGTSTP : BitVec 32 := 20#32

/-- POSIX / Linux `SIGTTIN` signal number (`21`, `include/uapi/asm-generic/signal.h:35`). -/
def LINUX_SIGTTIN : BitVec 32 := 21#32

/-- POSIX / Linux `SIGTTOU` signal number (`22`, `include/uapi/asm-generic/signal.h:36`). -/
def LINUX_SIGTTOU : BitVec 32 := 22#32

/-- POSIX / Linux `SIGURG` signal number (`23`, `include/uapi/asm-generic/signal.h:37`). -/
def LINUX_SIGURG : BitVec 32 := 23#32

/-- POSIX / Linux `SIGXCPU` signal number (`24`, `include/uapi/asm-generic/signal.h:38`). -/
def LINUX_SIGXCPU : BitVec 32 := 24#32

/-- POSIX / Linux `SIGXFSZ` signal number (`25`, `include/uapi/asm-generic/signal.h:39`). -/
def LINUX_SIGXFSZ : BitVec 32 := 25#32

/-- POSIX / Linux `SIGVTALRM` signal number (`26`, `include/uapi/asm-generic/signal.h:40`). -/
def LINUX_SIGVTALRM : BitVec 32 := 26#32

/-- POSIX / Linux `SIGPROF` signal number (`27`, `include/uapi/asm-generic/signal.h:41`). -/
def LINUX_SIGPROF : BitVec 32 := 27#32

/-- POSIX / Linux `SIGWINCH` signal number (`28`, `include/uapi/asm-generic/signal.h:42`). -/
def LINUX_SIGWINCH : BitVec 32 := 28#32

/-- POSIX / Linux `SIGIO` (`SIGPOLL`) signal number (`29`, `include/uapi/asm-generic/signal.h:43`). -/
def LINUX_SIGIO : BitVec 32 := 29#32

/-- POSIX / Linux `SIGPWR` signal number (`30`, `include/uapi/asm-generic/signal.h:44`). -/
def LINUX_SIGPWR : BitVec 32 := 30#32

/-- POSIX / Linux `SIGSYS` signal number (`31`, `include/uapi/asm-generic/signal.h:45`). -/
def LINUX_SIGSYS : BitVec 32 := 31#32

/-- 64-bit signal mask covering all standard POSIX signals `1..31` (`0x7fffffff`). -/
def POSIX_STD_SIG_MASK : BitVec 64 := 0x7fffffff#64

/-- True iff `sig` is a standard POSIX signal in `1..31`. -/
def isStdSig (sig : BitVec 32) : Bool :=
  decide (1 ≤ sig.toNat ∧ sig.toNat ≤ 31)

/-- 64-bit signal mask bit for `sig` (`1 << (sig - 1)` when `1 ≤ sig ≤ 64`, `0` otherwise;
    `sigmask` in `include/linux/signal.h:340`). -/
def sigMaskBit (sig : BitVec 32) : BitVec 64 :=
  if decide (1 ≤ sig.toNat ∧ sig.toNat ≤ 64) then 1#64 <<< (sig.toNat - 1) else 0#64

/-- Default kernel disposition (`SIG_DFL`) for a standard POSIX signal `1..31`
    (`include/linux/signal.h:392-425`: `SIG_KERNEL_IGNORE_MASK`, `SIG_KERNEL_STOP_MASK`,
    and fatal termination/coredump). -/
inductive DefaultSigDisposition where
  /-- Ignored silently by default (`SIGCHLD`, `SIGCONT` when running, `SIGURG`, `SIGWINCH`). -/
  | ignore
  /-- Terminates the whole process with `ExecStatus.Signaled sig`. -/
  | terminate
  /-- Job-control stop (`SIGSTOP`, `SIGTSTP`, `SIGTTIN`, `SIGTTOU`); out of scope and fails
      closed if delivered with `SIG_DFL`. -/
  | stop
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Linux default (`SIG_DFL`) disposition for standard POSIX signal `sig` (`1..31`). -/
def defaultSigDisposition (sig : BitVec 32) : DefaultSigDisposition :=
  if sig == LINUX_SIGCHLD || sig == LINUX_SIGCONT || sig == LINUX_SIGURG || sig == LINUX_SIGWINCH then
    .ignore
  else if sig == LINUX_SIGSTOP || sig == LINUX_SIGTSTP || sig == LINUX_SIGTTIN || sig == LINUX_SIGTTOU then
    .stop
  else
    .terminate

/-- Default signal disposition constant (`SIG_DFL = 0`, `include/uapi/asm-generic/signal-defs.h:22`). -/
def SIG_DFL : BitVec 64 := 0#64

/-- Ignore signal disposition constant (`SIG_IGN = 1`, `include/uapi/asm-generic/signal-defs.h:23`). -/
def SIG_IGN : BitVec 64 := 1#64

/-- True iff signal `sig` is ignored under `sa` (`sig_handler_ignored` in `kernel/signal.c:70`:
    `SIGKILL`/`SIGSTOP` are never ignored; otherwise `SIG_IGN` or `SIG_DFL` with `.ignore`). -/
def isSigIgnoredByAction (sig : BitVec 32) (sa : SigAction) : Bool :=
  sig != LINUX_SIGKILL && sig != LINUX_SIGSTOP &&
    (sa.handler == SIG_IGN || (sa.handler == SIG_DFL && defaultSigDisposition sig == .ignore))

/-- Bitmask of signals stripped from `sa_mask` and `sigMask` (`sigmask(SIGKILL) | sigmask(SIGSTOP)
    = (1 << 8) | (1 << 18) = 0x40100`, `SIG_KERNEL_ONLY_MASK` in `include/linux/signal.h:403`). -/
def SIG_UNBLOCKABLE_MASK : BitVec 64 := 0x40100#64

/-- Bitmask bit for `SIGABRT` (`sigmask(6) = 1 << 5 = 0x20`, `sigmask` in
    `include/linux/signal.h:340`, `SIGABRT = 6` in `include/uapi/asm-generic/signal.h:20`). -/
def SIGABRT_MASK : BitVec 64 := 0x20#64

/-- Alternate signal stack active flag (`SS_ONSTACK = 1`, `include/uapi/linux/signal.h:8`). -/
def SS_ONSTACK : BitVec 32 := 1#32

/-- Alternate signal stack disabled flag (`SS_DISABLE = 2`, `include/uapi/linux/signal.h:9`). -/
def SS_DISABLE : BitVec 32 := 2#32

/-- Alternate signal stack auto-disarm flag (`SS_AUTODISARM = 1U << 31`, `include/uapi/linux/signal.h:12`). -/
def SS_AUTODISARM : BitVec 32 := 0x80000000#32

/-- Serialize a 32-byte 64-bit Linux `struct k_sigaction` (`handler`, `flags`, `restorer`, `mask`)
    in little-endian byte order (`include/linux/signal_types.h`). -/
def SigAction.toBytes (sa : SigAction) : List (BitVec 8) :=
  leBytes64 sa.handler ++ leBytes64 sa.flags ++ leBytes64 sa.restorer ++ leBytes64 sa.mask

/-- Whether the recorded raw `sas_ss_flags` word of `sas` has `SS_AUTODISARM` set
    (`current->sas_ss_flags & SS_AUTODISARM` in `include/linux/sched/signal.h:595`). -/
def SigAltStack.autodisarm (sas : SigAltStack) : Bool :=
  (sas.ssFlags &&& SS_AUTODISARM) != 0#32

/-- True when stack pointer `sp` lies on the active alternate signal stack `sas`
    (`on_sig_stack` / `__on_sig_stack` for downward-growing stacks in
    `include/linux/sched/signal.h:571-600`): returns `false` when `sas.autodisarm` is set
    (`SS_AUTODISARM`) or `sas.size = 0`, and otherwise checks `sas.sp < sp ∧ sp - sas.sp ≤ sas.size`
    using unsigned 64-bit arithmetic (`(sas.sp, sas.sp + sas.size]`). -/
def SigAltStack.onSigStack (sas : SigAltStack) (sp : BitVec 64) : Bool :=
  !sas.autodisarm && BitVec.ult sas.sp sp && BitVec.ule (sp - sas.sp) sas.size

/-- Reported 32-bit `ss_flags` word for `sas` at stack pointer `sp`
    (`sas_ss_flags(sp) | (current->sas_ss_flags & SS_FLAG_BITS)` in
    `include/linux/sched/signal.h:602-608` and `kernel/signal.c:4468-4469`). -/
def SigAltStack.flags (sas : SigAltStack) (sp : BitVec 64) : BitVec 32 :=
  let mode :=
    if sas.size == 0#64 then SS_DISABLE
    else if sas.onSigStack sp then SS_ONSTACK
    else 0#32
  if sas.autodisarm then mode ||| SS_AUTODISARM else mode

/-- Serialize a 24-byte 64-bit Linux `stack_t` (`ss_sp : u64` at `+0`, `ss_flags : i32` at `+8`,
    4 zero padding bytes at `+12` from `memset(oss, 0, sizeof(stack_t))`, `ss_size : u64` at `+16`;
    `include/uapi/asm-generic/signal.h:85-89`, `kernel/signal.c:4465-4469`). -/
def SigAltStack.toBytes (sas : SigAltStack) (sp : BitVec 64) : List (BitVec 8) :=
  leBytes64 sas.sp ++ leBytes32 (sas.flags sp) ++ [0#8, 0#8, 0#8, 0#8] ++ leBytes64 sas.size

/-- `rt_sigprocmask(how, set, oldset, sigsetsize)` (`kernel/signal.c:3247`
    `SYSCALL_DEFINE4(rt_sigprocmask)`):
    tracks the per-thread 64-bit blocked signal mask (`LinuxOsState.sigMask`) and delivers
    unblocked pending signals (`LinuxOsState.sigPending &&& ~~~LinuxOsState.sigMask`) synchronously
    on syscall return. -/
def execRtSigprocmask (abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) : SyscallResult :=
  let how        := args.a0.truncate 32
  let set        := args.a1
  let oldset     := args.a2
  let sigsetsize := args.a3
  let vaLim      := abi.userVaLimit.toNat
  if sigsetsize != 8#64 then
    SyscallResult.retVal mem os (-EINVAL)
  else if set != 0#64 && !decide (set.toNat + 8 ≤ vaLim) then
    SyscallResult.retVal mem os EFAULT_RET
  else if set != 0#64 && !mem.allPerm (·.r) set 8 then
    SyscallResult.retVal mem os EFAULT_RET
  else if set != 0#64 && !mem.canRead set 8 then
    SyscallResult.trap mem os "rt_sigprocmask set in lazy-free memory"
  else if set != 0#64 && how != 0#32 && how != 1#32 && how != 2#32 then
    SyscallResult.retVal mem os (-EINVAL)
  else
    let oldMask := os.sigMask
    let os1 :=
      if set == 0#64 then os
      else
        let m := mem.read64 set
        let newMask :=
          (if how == 0#32 then oldMask ||| m
           else if how == 1#32 then oldMask &&& ~~~m
           else m) &&& ~~~SIG_UNBLOCKABLE_MASK
        os.setSigMask newMask
    if oldset != 0#64 && decide (oldset.toNat + 8 ≤ vaLim) &&
        mem.canWrite oldset 1 && !mem.canWrite oldset 8 then
      SyscallResult.trap mem os "unmodeled rt_sigprocmask partial-fault oldset"
    else
    let (mem2, ret2) :=
      if oldset == 0#64 then
        (mem, 0#64)
      else if !decide (oldset.toNat + 8 ≤ vaLim) || !mem.canWrite oldset 8 then
        (mem, EFAULT_RET)
      else
        (mem.writeBytes oldset (leBytes64 oldMask), 0#64)
    let deliverable := os1.sigPending &&& ~~~os1.sigMask
    if deliverable == 0#64 then
      SyscallResult.retVal mem2 os1 ret2
    else if deliverable == SIGABRT_MASK then
      let os2 := os1.setSigPending (os1.sigPending &&& ~~~SIGABRT_MASK)
      let disp := (os2.getSigAction LINUX_SIGABRT).handler
      if disp == SIG_DFL then
        { mem := mem2, os := os2, status := .Signaled 6#7, ret := ret2, writeRet := true, advancePc := true }
      else if disp == SIG_IGN then
        SyscallResult.retVal mem2 os2 ret2
      else
        { mem := mem2, os := os2, status := .Exception "unmodeled signal handler delivery",
          ret := ret2, writeRet := true, advancePc := true }
    else
      { mem := mem2, os := os1, status := .Exception "unmodeled pending signal delivery",
        ret := ret2, writeRet := true, advancePc := true }

/-- `sigaltstack(uss, uoss)` (`SYSCALL_DEFINE2(sigaltstack)` and `do_sigaltstack` in
    `kernel/signal.c:4458-4527`), using `args.sp` for `on_sig_stack` and `abi.minSigStkSz` for
    `MINSIGSTKSZ`. -/
def execSigaltstack (abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) : SyscallResult :=
  let uss     := args.a0
  let uoss    := args.a1
  let vaLim   := abi.userVaLimit.toNat
  let ssSp    := mem.read64 uss
  let ssFlags := mem.read32 (uss + 8#64)
  let ssSize  := mem.read64 (uss + 16#64)
  let ssMode  := ssFlags &&& ~~~SS_AUTODISARM
  if uss != 0#64 && (!decide (uss.toNat + 24 ≤ vaLim) || !mem.allPerm (·.r) uss 24) then
    SyscallResult.retVal mem os EFAULT_RET
  else if uss != 0#64 && !mem.canRead uss 24 then
    SyscallResult.trap mem os "sigaltstack uss in lazy-free memory"
  else if uss != 0#64 && os.sigAltStack.onSigStack args.sp then
    SyscallResult.retVal mem os (-EPERM)
  else if uss != 0#64 && ssMode != SS_DISABLE && ssMode != SS_ONSTACK && ssMode != 0#32 then
    SyscallResult.retVal mem os (-EINVAL)
  else if uss != 0#64 && ssMode != SS_DISABLE && ssSize.toNat < abi.minSigStkSz.toNat &&
      os.sigAltStack != { sp := ssSp, size := ssSize, ssFlags } then
    SyscallResult.retVal mem os (-ENOMEM)
  else
    let oldBytes := os.sigAltStack.toBytes args.sp
    let os1 :=
      if uss == 0#64 then os
      else if ssMode == SS_DISABLE then
        os.setSigAltStack { sp := 0#64, size := 0#64, ssFlags }
      else
        os.setSigAltStack { sp := ssSp, size := ssSize, ssFlags }
    if uoss == 0#64 then
      SyscallResult.retVal mem os1 0#64
    else if !decide (uoss.toNat + 24 ≤ vaLim) then
      SyscallResult.retVal mem os1 EFAULT_RET
    else if !mem.canWrite uoss 24 then
      if mem.canWrite uoss 1 then
        SyscallResult.trap mem os1 "unmodeled sigaltstack partial-fault uoss"
      else
        SyscallResult.retVal mem os1 EFAULT_RET
    else
      SyscallResult.retVal (mem.writeBytes uoss oldBytes) os1 0#64

/-- `rt_sigaction(signum, act, oldact, sigsetsize)` (`SYSCALL_DEFINE4(rt_sigaction)` and
    `do_sigaction` in `kernel/signal.c:4551`), masking `sa_flags` with `abi.uapiSaFlags`. -/
def execRtSigaction (abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) : SyscallResult :=
  let signum     := args.a0.truncate 32
  let act        := args.a1
  let oldact     := args.a2
  let sigsetsize := args.a3
  let vaLim      := abi.userVaLimit.toNat
  if sigsetsize != 8#64 then
    SyscallResult.retVal mem os (-EINVAL)
  else if act != 0#64 && (!decide (act.toNat + 32 ≤ vaLim) || !mem.allPerm (·.r) act 32) then
    SyscallResult.retVal mem os EFAULT_RET
  else if act != 0#64 && !mem.canRead act 32 then
    SyscallResult.trap mem os "rt_sigaction act in lazy-free memory"
  else if signum.sle 0#32 || signum.toNat > 64 then
    SyscallResult.retVal mem os (-EINVAL)
  else if act != 0#64 && (signum == LINUX_SIGKILL || signum == LINUX_SIGSTOP) then
    SyscallResult.retVal mem os (-EINVAL)
  else
    let old := os.getSigAction signum
    let os1 :=
      if act == 0#64 then os
      else
        let handler := mem.read64 act
        let osAct := os.setSigAction signum
          { handler  := handler
            flags    := mem.read64 (act + 8#64) &&& abi.uapiSaFlags
            restorer := mem.read64 (act + 16#64)
            mask     := mem.read64 (act + 24#64) &&& ~~~SIG_UNBLOCKABLE_MASK }
        if signum == LINUX_SIGABRT && handler == SIG_IGN then
          osAct.setSigPending (osAct.sigPending &&& ~~~SIGABRT_MASK)
        else
          osAct
    if oldact == 0#64 then
      SyscallResult.retVal mem os1 0#64
    else if !decide (oldact.toNat + 32 ≤ vaLim) then
      SyscallResult.retVal mem os1 EFAULT_RET
    else if !mem.canWrite oldact 32 then
      if mem.canWrite oldact 1 then
        SyscallResult.trap mem os1 "unmodeled rt_sigaction partial-fault oldact"
      else
        SyscallResult.retVal mem os1 EFAULT_RET
    else
      SyscallResult.retVal (mem.writeBytes oldact (SigAction.toBytes old)) os1 0#64

/-- `tkill(tid, sig)` (`SYSCALL_DEFINE2(tkill)` -> `do_tkill` -> `do_send_specific` in
    `kernel/signal.c:4194-4265`). -/
def execTkill (_abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) : SyscallResult :=
  let tid := args.a0.truncate 32
  let sig := args.a1.truncate 32
  if tid.sle 0#32 then
    SyscallResult.retVal mem os (-EINVAL)
  else if tid != 1#32 then
    if tid.toNat > PID_MAX_LIMIT then
      SyscallResult.retVal mem os (-ESRCH)
    else
      SyscallResult.trap mem os "unmodeled tkill"
  else if sig.slt 0#32 || sig.toNat > 64 then
    SyscallResult.retVal mem os (-EINVAL)
  else if sig == 0#32 then
    SyscallResult.retVal mem os 0#64
  else if sig == LINUX_SIGABRT then
    if (os.sigMask &&& SIGABRT_MASK) != 0#64 then
      SyscallResult.retVal mem (os.setSigPending (os.sigPending ||| SIGABRT_MASK)) 0#64
    else
      let disp := (os.getSigAction LINUX_SIGABRT).handler
      if disp == SIG_DFL then
        SyscallResult.halt mem os (.Signaled 6#7)
      else if disp == SIG_IGN then
        SyscallResult.retVal mem os 0#64
      else
        SyscallResult.trap mem os "unmodeled tkill"
  else
    SyscallResult.trap mem os "unmodeled tkill"

/-- `tgkill(tgid, tid, sig)` (`SYSCALL_DEFINE3(tgkill)` -> `do_tkill` -> `do_send_specific` in
    `kernel/signal.c:4194-4250`). -/
def execTgkill (_abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) : SyscallResult :=
  let tgid := args.a0.truncate 32
  let tid  := args.a1.truncate 32
  let sig  := args.a2.truncate 32
  if tid.sle 0#32 || tgid.sle 0#32 then
    SyscallResult.retVal mem os (-EINVAL)
  else if tid != 1#32 then
    if tid.toNat > PID_MAX_LIMIT then
      SyscallResult.retVal mem os (-ESRCH)
    else
      SyscallResult.trap mem os "unmodeled tgkill"
  else if tgid != 1#32 then
    SyscallResult.retVal mem os (-ESRCH)
  else if sig.slt 0#32 || sig.toNat > 64 then
    SyscallResult.retVal mem os (-EINVAL)
  else if sig == 0#32 then
    SyscallResult.retVal mem os 0#64
  else if sig == LINUX_SIGABRT then
    if (os.sigMask &&& SIGABRT_MASK) != 0#64 then
      SyscallResult.retVal mem (os.setSigPending (os.sigPending ||| SIGABRT_MASK)) 0#64
    else
      let disp := (os.getSigAction LINUX_SIGABRT).handler
      if disp == SIG_DFL then
        SyscallResult.halt mem os (.Signaled 6#7)
      else if disp == SIG_IGN then
        SyscallResult.retVal mem os 0#64
      else
        SyscallResult.trap mem os "unmodeled tgkill"
  else
    SyscallResult.trap mem os "unmodeled tgkill"

namespace Syscall

/-- ISA-neutral dispatch table for the `Signals` family (`tkill`, `tgkill`, `sigaltstack`,
    `rt_sigaction`, `rt_sigprocmask`). -/
def signalsTable (nrs : SignalsNrs) : List (BitVec 64 × SyscallHandlerRel) :=
  [(nrs.tkill,         SyscallHandlerRel.ofFn execTkill),
   (nrs.tgkill,        SyscallHandlerRel.ofFn execTgkill),
   (nrs.sigaltstack,   SyscallHandlerRel.ofFn execSigaltstack),
   (nrs.rtSigaction,   SyscallHandlerRel.ofFn execRtSigaction),
   (nrs.rtSigprocmask, SyscallHandlerRel.ofFn execRtSigprocmask)]

end Syscall

end AsmCore
