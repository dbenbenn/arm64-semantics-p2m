/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/AsmCore/Syscalls/Include/Errno.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

/-!
# Linux UAPI Error Numbers (`AsmCore.Syscalls.Include.Errno`)

POSIX / Linux errno constants from `include/uapi/asm-generic/errno-base.h` and
`include/uapi/asm-generic/errno.h`, along with `EFAULT_RET` and `IsSocketErrno`.
-/

@[expose] public section

namespace AsmCore

/-- Linux `EPERM` (`1`, `include/uapi/asm-generic/errno-base.h`). -/
def EPERM           : BitVec 64 := 1#64
def ENOENT          : BitVec 64 := 2#64
def ESRCH           : BitVec 64 := 3#64
def EINTR           : BitVec 64 := 4#64
def ENXIO           : BitVec 64 := 6#64
def E2BIG           : BitVec 64 := 7#64
def ENOEXEC         : BitVec 64 := 8#64
def EBADF           : BitVec 64 := 9#64
def ECHILD          : BitVec 64 := 10#64
def EAGAIN          : BitVec 64 := 11#64
def ENOMEM          : BitVec 64 := 12#64
def EACCES          : BitVec 64 := 13#64
def EFAULT          : BitVec 64 := 14#64
def EBUSY           : BitVec 64 := 16#64
def EEXIST          : BitVec 64 := 17#64
def EXDEV           : BitVec 64 := 18#64
def ENODEV          : BitVec 64 := 19#64
def ENOTDIR         : BitVec 64 := 20#64
def EISDIR          : BitVec 64 := 21#64
def EINVAL          : BitVec 64 := 22#64
def EMFILE          : BitVec 64 := 24#64
def ENOTTY          : BitVec 64 := 25#64
def EFBIG           : BitVec 64 := 27#64
def ESPIPE          : BitVec 64 := 29#64
def EPIPE           : BitVec 64 := 32#64
def ENAMETOOLONG    : BitVec 64 := 36#64
def ENOSYS          : BitVec 64 := 38#64
def ENOTEMPTY       : BitVec 64 := 39#64
def ELOOP           : BitVec 64 := 40#64
def ENONET          : BitVec 64 := 64#64
def EPROTO          : BitVec 64 := 71#64
def ENOTSOCK        : BitVec 64 := 88#64
def EDESTADDRREQ    : BitVec 64 := 89#64
def EMSGSIZE        : BitVec 64 := 90#64
def EPROTOTYPE      : BitVec 64 := 91#64
def ENOPROTOOPT     : BitVec 64 := 92#64
def EPROTONOSUPPORT : BitVec 64 := 93#64
def ESOCKTNOSUPPORT : BitVec 64 := 94#64
def EOPNOTSUPP      : BitVec 64 := 95#64
def EAFNOSUPPORT    : BitVec 64 := 97#64
def EADDRINUSE      : BitVec 64 := 98#64
def EADDRNOTAVAIL   : BitVec 64 := 99#64
def ENETDOWN        : BitVec 64 := 100#64
def ENETUNREACH     : BitVec 64 := 101#64
def ECONNABORTED    : BitVec 64 := 103#64
def ECONNRESET      : BitVec 64 := 104#64
def ENOBUFS         : BitVec 64 := 105#64
def EISCONN         : BitVec 64 := 106#64
def ENOTCONN        : BitVec 64 := 107#64
def ETIMEDOUT       : BitVec 64 := 110#64
def ECONNREFUSED    : BitVec 64 := 111#64
def EHOSTDOWN       : BitVec 64 := 112#64
def EHOSTUNREACH    : BitVec 64 := 113#64
def EALREADY        : BitVec 64 := 114#64
def EINPROGRESS     : BitVec 64 := 115#64

/-- Linux `-EFAULT` error return (`-14`, `include/uapi/asm-generic/errno-base.h:18`). -/
def EFAULT_RET : BitVec 64 := -EFAULT

/-- Socket error codes that blocking or non-blocking socket syscalls (`connect`/`send`/`recv`)
    and `getsockopt(SO_ERROR)` may report. -/
def IsSocketErrno (e : BitVec 64) : Prop :=
  e = EACCES ∨ e = EPERM ∨ e = EADDRINUSE ∨ e = EADDRNOTAVAIL ∨ e = EAFNOSUPPORT ∨
  e = EAGAIN ∨ e = EALREADY ∨ e = EBADF ∨ e = ECONNABORTED ∨ e = ECONNREFUSED ∨
  e = ECONNRESET ∨ e = EFAULT ∨ e = EHOSTDOWN ∨ e = EHOSTUNREACH ∨ e = EINTR ∨
  e = EISCONN ∨ e = EMSGSIZE ∨ e = ENETDOWN ∨ e = ENETUNREACH ∨ e = ENOBUFS ∨ e = ENOMEM ∨
  e = ENONET ∨ e = ENOPROTOOPT ∨ e = ENOTSOCK ∨ e = EOPNOTSUPP ∨ e = EPIPE ∨
  e = EPROTO ∨ e = EPROTOTYPE ∨ e = ETIMEDOUT

end AsmCore
