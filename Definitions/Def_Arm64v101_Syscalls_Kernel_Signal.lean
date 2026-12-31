/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/Arm64/Trusted/Syscalls/Kernel/Signal.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Kernel_Signal
public import Definitions.Def_Arm64v101_Syscalls_Include_Uapi

/-!
# Signal and Abort Syscalls (`Arm64.Trusted.Syscalls.Kernel.Signal`)

Linux AArch64 signal syscall numbers (`SYS_TKILL = 130`, `SYS_TGKILL = 131`,
`SYS_SIGALTSTACK = 132`, `SYS_RT_SIGACTION = 134`, `SYS_RT_SIGPROCMASK = 135`), re-exports of
shared signal constants and serializers, and `State`-level adapters delegating to
`AsmCore.Syscalls.Kernel.Signal`.
-/

@[expose] public section

namespace Arm64

/-- Linux AArch64 `__NR_tkill` (`130`, `include/uapi/asm-generic/unistd.h`). -/
def SYS_TKILL : BitVec 64 := 130#64

/-- Linux AArch64 `__NR_tgkill` (`131`, `include/uapi/asm-generic/unistd.h`). -/
def SYS_TGKILL : BitVec 64 := 131#64

/-- Linux AArch64 `__NR_sigaltstack` (`132`, `include/uapi/asm-generic/unistd.h`). -/
def SYS_SIGALTSTACK : BitVec 64 := 132#64

/-- Linux AArch64 `__NR_rt_sigaction` (`134`, `include/uapi/asm-generic/unistd.h`). -/
def SYS_RT_SIGACTION : BitVec 64 := 134#64

/-- Linux AArch64 `__NR_rt_sigprocmask` (`135`, `include/uapi/asm-generic/unistd.h`). -/
def SYS_RT_SIGPROCMASK : BitVec 64 := 135#64

export AsmCore (
  LINUX_SIGHUP LINUX_SIGINT LINUX_SIGQUIT LINUX_SIGILL LINUX_SIGTRAP
  LINUX_SIGABRT LINUX_SIGBUS LINUX_SIGFPE LINUX_SIGKILL LINUX_SIGUSR1
  LINUX_SIGSEGV LINUX_SIGUSR2 LINUX_SIGPIPE LINUX_SIGALRM LINUX_SIGTERM
  LINUX_SIGSTKFLT LINUX_SIGCHLD LINUX_SIGCONT LINUX_SIGSTOP LINUX_SIGTSTP
  LINUX_SIGTTIN LINUX_SIGTTOU LINUX_SIGURG LINUX_SIGXCPU LINUX_SIGXFSZ
  LINUX_SIGVTALRM LINUX_SIGPROF LINUX_SIGWINCH LINUX_SIGIO LINUX_SIGPWR
  LINUX_SIGSYS POSIX_STD_SIG_MASK isStdSig sigMaskBit
  DefaultSigDisposition defaultSigDisposition isSigIgnoredByAction
  SIG_DFL SIG_IGN SIG_UNBLOCKABLE_MASK SIGABRT_MASK
  SS_ONSTACK SS_DISABLE SS_AUTODISARM PID_MAX_LIMIT
)

namespace SigAction
export AsmCore.SigAction (toBytes)
end SigAction

namespace SigAltStack
export AsmCore.SigAltStack (autodisarm onSigStack flags toBytes)
end SigAltStack

/-- `rt_sigprocmask(how, set, oldset, sigsetsize)` (`SYS_RT_SIGPROCMASK = 135`). -/
def execRtSigprocmask (s : State) : State :=
  applySyscallResult s (AsmCore.execRtSigprocmask arm64Abi (arm64Args s) s.mem s.os)

/-- `sigaltstack(uss, uoss)` (`SYS_SIGALTSTACK = 132`). -/
def execSigaltstack (s : State) : State :=
  applySyscallResult s (AsmCore.execSigaltstack arm64Abi (arm64Args s) s.mem s.os)

/-- `rt_sigaction(signum, act, oldact, sigsetsize)` (`SYS_RT_SIGACTION = 134`). -/
def execRtSigaction (s : State) : State :=
  applySyscallResult s (AsmCore.execRtSigaction arm64Abi (arm64Args s) s.mem s.os)

/-- `tkill(tid, sig)` (`SYS_TKILL = 130`). -/
def execTkill (s : State) : State :=
  applySyscallResult s (AsmCore.execTkill arm64Abi (arm64Args s) s.mem s.os)

/-- `tgkill(tgid, tid, sig)` (`SYS_TGKILL = 131`). -/
def execTgkill (s : State) : State :=
  applySyscallResult s (AsmCore.execTgkill arm64Abi (arm64Args s) s.mem s.os)

/-- Linux AArch64 syscall numbers for the `Signals` family. -/
def arm64SignalsNrs : AsmCore.SignalsNrs where
  tkill         := SYS_TKILL
  tgkill        := SYS_TGKILL
  sigaltstack   := SYS_SIGALTSTACK
  rtSigaction   := SYS_RT_SIGACTION
  rtSigprocmask := SYS_RT_SIGPROCMASK

namespace Syscall

/-- Dispatch table for synchronous signal and abort syscalls (`tkill`, `tgkill`, `sigaltstack`,
    `rt_sigaction`, `rt_sigprocmask`). -/
def signalsTable : List (BitVec 64 × SyscallRel) :=
  liftTable (AsmCore.Syscall.signalsTable arm64SignalsNrs)

/-- Syscall dispatch handler for synchronous signal and abort syscalls. -/
def signals : SyscallRel := dispatch signalsTable

end Syscall

end Arm64
