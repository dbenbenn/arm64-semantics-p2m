/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/AsmCore/Syscalls/Include/Numbers.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

/-!
# Architecture-Parameterized Linux Syscall Number Schemas (`AsmCore.Syscalls.Include.Numbers`)

- **Layer / Role**: `AsmCore` Trusted Computing Base (`Role::Spec`, `CoreInitOnly`, definitions
  only, 0 theorems).
- **Purpose**: Per-family pure `BitVec 64` syscall-number records (`StdioNrs`, `FileIoNrs`,
  `PollNrs`, `EventpollNrs`, `AllocNrs`, `SignalsNrs`, `TimeNrs`, `RandomNrs`, `MiscNrs`,
  `NetNrs`, and `StandardSyscallNrs`). Keeping syscall numbers in handler-free records lets
  shared `AsmCore.Syscall.*Table` builders enforce structural handler parity between Linux ISAs
  (AArch64 and x86-64) while preserving per-family constant-closure isolation (`#trusted_closure`).
-/

@[expose] public section

namespace AsmCore

/-- Linux syscall numbers for the `Stdio` family (`read`, `write`, `readv`, `writev`, `exit`,
    `exit_group`). -/
structure StdioNrs where
  read      : BitVec 64
  write     : BitVec 64
  readv     : BitVec 64
  writev    : BitVec 64
  exit      : BitVec 64
  exitGroup : BitVec 64
  deriving DecidableEq, Repr

/-- Linux syscall numbers for the `FileIo` family (file descriptors, path operations, and
    `umask`, excluding `Stdio`). -/
structure FileIoNrs where
  fcntl      : BitVec 64
  ioctl      : BitVec 64
  unlinkat   : BitVec 64
  renameat   : BitVec 64
  ftruncate  : BitVec 64
  fchdir     : BitVec 64
  openat     : BitVec 64
  close      : BitVec 64
  lseek      : BitVec 64
  pread64    : BitVec 64
  pwrite64   : BitVec 64
  newfstatat : BitVec 64
  fstat      : BitVec 64
  fsync      : BitVec 64
  renameat2  : BitVec 64
  mkdirat    : BitVec 64
  symlinkat  : BitVec 64
  fallocate  : BitVec 64
  fchmod     : BitVec 64
  fchmodat   : BitVec 64
  getdents64 : BitVec 64
  readlinkat : BitVec 64
  utimensat  : BitVec 64
  umask      : BitVec 64
  statx      : BitVec 64
  openat2    : BitVec 64
  deriving DecidableEq, Repr

/-- Linux syscall numbers for the `Poll` family (`ppoll`). -/
structure PollNrs where
  ppoll : BitVec 64
  deriving DecidableEq, Repr

/-- Linux syscall numbers for the `Eventpoll` family (`eventfd2`, `epoll_create1`, `epoll_ctl`,
    `epoll_pwait`). -/
structure EventpollNrs where
  eventfd2     : BitVec 64
  epollCreate1 : BitVec 64
  epollCtl     : BitVec 64
  epollPwait   : BitVec 64
  deriving DecidableEq, Repr

/-- Linux syscall numbers for the `Alloc` virtual-memory family (`brk`, `munmap`, `mremap`,
    `mmap`, `mprotect`, `madvise`). -/
structure AllocNrs where
  brk      : BitVec 64
  munmap   : BitVec 64
  mremap   : BitVec 64
  mmap     : BitVec 64
  mprotect : BitVec 64
  madvise  : BitVec 64
  deriving DecidableEq, Repr

/-- Linux syscall numbers for the `Signals` family (`tkill`, `tgkill`, `sigaltstack`,
    `rt_sigaction`, `rt_sigprocmask`). -/
structure SignalsNrs where
  tkill         : BitVec 64
  tgkill        : BitVec 64
  sigaltstack   : BitVec 64
  rtSigaction   : BitVec 64
  rtSigprocmask : BitVec 64
  deriving DecidableEq, Repr

/-- Linux syscall numbers for the `Time` family (`clock_gettime`). -/
structure TimeNrs where
  clockGettime : BitVec 64
  deriving DecidableEq, Repr

/-- Linux syscall numbers for the `Random` family (`getrandom`). -/
structure RandomNrs where
  getrandom : BitVec 64
  deriving DecidableEq, Repr

/-- Linux syscall numbers for the `Misc` process/thread/futex/prctl family (`set_tid_address`,
    `futex`, `sched_getaffinity`, `sched_yield`, `prctl`, `getpid`, `gettid`). -/
structure MiscNrs where
  setTidAddress    : BitVec 64
  futex            : BitVec 64
  schedGetaffinity : BitVec 64
  schedYield       : BitVec 64
  prctl            : BitVec 64
  getpid           : BitVec 64
  gettid           : BitVec 64
  deriving DecidableEq, Repr

/-- Linux syscall numbers for the `Net` socket family (`socket`, `connect`, `sendto`, `recvfrom`,
    `setsockopt`, `getsockopt`, `shutdown`). -/
structure NetNrs where
  socket     : BitVec 64
  connect    : BitVec 64
  sendto     : BitVec 64
  recvfrom   : BitVec 64
  setsockopt : BitVec 64
  getsockopt : BitVec 64
  shutdown   : BitVec 64
  deriving DecidableEq, Repr

/-- Complete per-architecture Linux syscall-number bundle across all 10 shared families. -/
structure StandardSyscallNrs where
  stdio     : StdioNrs
  fileIo    : FileIoNrs
  poll      : PollNrs
  eventpoll : EventpollNrs
  alloc     : AllocNrs
  signals   : SignalsNrs
  time      : TimeNrs
  random    : RandomNrs
  misc      : MiscNrs
  net       : NetNrs
  deriving DecidableEq, Repr

end AsmCore
