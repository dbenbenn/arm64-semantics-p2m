/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-
MODIFIED for prove2.me (republication of DeepMind's asm-verify v0.101.0, upstream
google-deepmind/code-verification commit f7d4b32a, file `asm-verify/AsmCore/Syscalls/Fs/ReadWrite.lean`):
every import renamed to its bundle `Definitions.Def_Arm64v101_…`.
No other change.
-/

module

public import Definitions.Def_Arm64v101_AsmCore_Syscalls_Common

/-!
# Linux VFS Read, Write, Seek, and Allocate Syscalls (`AsmCore.Syscalls.Fs.ReadWrite`)

Trusted Computing Base model of Linux `lseek`, `read`, `write`, `pread64`, `pwrite64`, and
`fallocate` over `FsState` (`fs/read_write.c` and `fs/open.c` in Linux 7.3).
-/

@[expose] public section

namespace AsmCore

/-- Linux `lseek` `whence` constants (`include/uapi/linux/fs.h:52-54`):
    `SEEK_SET = 0`, `SEEK_CUR = 1`, `SEEK_END = 2`. -/
def SEEK_SET : BitVec 32 := 0#32
def SEEK_CUR : BitVec 32 := 1#32
def SEEK_END : BitVec 32 := 2#32

/-- Current byte contents of regular file `path` in `fs` (`[]` if absent or a directory). -/
def FsState.fileBytes (fs : FsState) (path : String) : List (BitVec 8) :=
  match fs.files path with
  | some (.file bs) => bs
  | _ => []

/-- Overwrite or extend `old` starting at byte offset `pos` with `src`, zero-padding any gap
    (`fs/read_write.c:588` `vfs_write`). -/
def writeFileBytes (old : List (BitVec 8)) (pos : Nat) (src : List (BitVec 8)) : List (BitVec 8) :=
  let pre := if pos ≤ old.length then old.take pos else old ++ List.replicate (pos - old.length) 0#8
  pre ++ src ++ old.drop (pos + src.length)

/-- Resize regular-file byte sequence `old` to `newLen`, truncating excess bytes or zero-extending
    when `newLen > old.length` (`fs/open.c:164` `do_ftruncate` -> `simple_setsize`). -/
def truncateFileBytes (old : List (BitVec 8)) (newLen : Nat) : List (BitVec 8) :=
  if newLen ≤ old.length then old.take newLen
  else old ++ List.replicate (newLen - old.length) 0#8
/-- Conservative cross-filesystem regular-file offset/size bound (`0xffffffff = 4,294,967,295`
    bytes, `4 GiB - 1`): lies at or below `s_maxbytes` across `tmpfs` (`MAX_LFS_FILESIZE = 2 ^ 63 - 1`),
    1 KiB/2 KiB/4 KiB-block and non-extent `ext4` (`≥ ~2 TiB`, `fs/ext4/super.c` `ext4_max_size`),
    and `vfat` (`4 GiB - 1`). Failing closed at `newOff ≥ FS_SAFE_MAX_FILESIZE` on `lseek`
    (note `vfs_setpos` checks `offset > maxsize`, so failing closed at `≥` is sound) and
    `pos + count.toNat > FS_SAFE_MAX_FILESIZE` on `write` keeps the model sound across common
    host filesystems. -/
def FS_SAFE_MAX_FILESIZE : Nat := 0xffffffff

/-- `eventfd` 8-byte counter read (`fs/eventfd.c:214` `eventfd_read`, `fs/read_write.c:554`
    `vfs_read`):
    - returns `-EBADF` if `!desc.accMode.canRead`, `-EFAULT` if `buf + count > abi.userVaLimit`,
      `-EINVAL` if `count < 8`, and `-EAGAIN` if `efd.count == 0` with `O_NONBLOCK`;
    - on `efd.count > 0` with writable 8-byte `buf`, consumes `1` (`EFD_SEMAPHORE`) or `efd.count`
      (resetting counter to `0`), writes little-endian 8-byte value to `buf`, and returns `8`.
    - `[INTENTIONAL_SCOPE]`: Fails closed on blocking reads with `efd.count == 0` or unwritable
      user buffer when `efd.count > 0` (where Linux consumes `ctx->count` prior to `copy_to_iter`). -/
def execEventfdRead (abi : SyscallAbi) (buf count fd : BitVec 64) (desc : FdEntry)
    (efd : EventfdDesc) (mem : Memory) (os : LinuxOsState) : SyscallResult :=
  if !desc.accMode.canRead then
    SyscallResult.retVal mem os (-EBADF)
  else if decide (buf.toNat + count.toNat > abi.userVaLimit.toNat) then
    SyscallResult.retVal mem os EFAULT_RET
  else if decide (count.toNat < 8) then
    SyscallResult.retVal mem os (-EINVAL)
  else if efd.count == 0#64 then
    if desc.nonblock then SyscallResult.retVal mem os (-EAGAIN)
    else SyscallResult.trap mem os "unmodeled blocking eventfd read"
  else
    let ucnt := if efd.semaphore then 1#64 else efd.count
    let newEfd : EventfdDesc := { efd with count := efd.count - ucnt }
    if mem.canWrite buf 8 then
      let mem1 := mem.writeBytes buf (leBytes64 ucnt)
      let os1 := os.setFs (os.fs.setFd fd (some { desc with kind := .eventfd newEfd }))
      SyscallResult.retVal mem1 os1 8#64
    else
      SyscallResult.trap mem os "unmodeled eventfd read to unwritable buffer"

/-- `eventfd` 8-byte counter write (`fs/eventfd.c:247` `eventfd_write`, `fs/read_write.c:665`
    `vfs_write`):
    - returns `-EBADF` if `!desc.accMode.canWrite`, `-EFAULT` if `buf + count > abi.userVaLimit` or
      `buf` is unreadable (trapping on lazy-free), `-EINVAL` if `count ≠ 8` or `*buf == ULLONG_MAX`,
      and `-EAGAIN` if `ULLONG_MAX - efd.count ≤ ucnt` with `O_NONBLOCK`;
    - otherwise adds `ucnt` to `efd.count` and returns `8`.
    - `[INTENTIONAL_SCOPE]`: Fails closed on blocking writes when `ULLONG_MAX - efd.count ≤ ucnt`. -/
def execEventfdWrite (abi : SyscallAbi) (buf count fd : BitVec 64) (desc : FdEntry)
    (efd : EventfdDesc) (mem : Memory) (os : LinuxOsState) : SyscallResult :=
  if !desc.accMode.canWrite then
    SyscallResult.retVal mem os (-EBADF)
  else if decide (buf.toNat + count.toNat > abi.userVaLimit.toNat) then
    SyscallResult.retVal mem os EFAULT_RET
  else if count != 8#64 then
    SyscallResult.retVal mem os (-EINVAL)
  else if !decide (buf.toNat + 8 ≤ 2 ^ 64) || !mem.allPerm (·.r) buf 8 then
    SyscallResult.retVal mem os EFAULT_RET
  else if !mem.canRead buf 8 then
    SyscallResult.trap mem os "write from lazy-free memory"
  else
    let ucnt := mem.read64 buf
    if ucnt == 0xffffffffffffffff#64 then
      SyscallResult.retVal mem os (-EINVAL)
    else if decide (0xffffffffffffffff - efd.count.toNat > ucnt.toNat) then
      let newEfd : EventfdDesc := { efd with count := efd.count + ucnt }
      let os1 := os.setFs (os.fs.setFd fd (some { desc with kind := .eventfd newEfd }))
      SyscallResult.retVal mem os1 8#64
    else if desc.nonblock then
      SyscallResult.retVal mem os (-EAGAIN)
    else
      SyscallResult.trap mem os "unmodeled blocking eventfd write"

/-- Cooperative full-slice `read(fd, buf, count)` (`fs/read_write.c:709` `SYSCALL_DEFINE3(read)` ->
    `ksys_read` -> `vfs_read`):
    - `[INTENTIONAL_SCOPE]`: Models complete reads clamped to `MAX_RW_COUNT = 0x7ffff000`
      (`count' := min count.toNat MAX_RW_COUNT`, `fs/read_write.c:568-569` `vfs_read`) on
      `.localFile` / `.memfd` descriptors (with `rw_verify_area` returning `-EINVAL` when
      `desc.offset + count.toNat > MAX_LFS_FILESIZE`, matching `fs/read_write.c:458-472, 565-567`),
      sequential `.stdio` `stdin` (`fd = 0`), and `.localDir` descriptors (`-EISDIR`,
      `fs/libfs.c:223` `generic_read_dir`); fails closed with `.Exception` on `.opaqueFile` byte
      reads, when `chunk` faults after a writable prefix (`canWrite buf 1` &&
      `!canWrite buf chunk.length`), on absent unclosed `fd < 3`, or on unmodeled non-file fds.
    - `[OVERPINNED_BEHAVIOR]`: Checks `accMode.canRead` (`FMODE_READ`) and `access_ok`
      (`buf.toNat + count.toNat > abi.userVaLimit.toNat -> -EFAULT`) before `rw_verify_area`
      (`pos + count.toNat > MAX_LFS_FILESIZE -> -EINVAL`) and the `MAX_RW_COUNT` clamp, and checks
      user buffer writability only on the `chunk.length` bytes actually copied (`mm/filemap.c`
      `copy_page_to_iter`, so `chunk.length = 0` at EOF returns `0` without faulting). -/
def execRead (abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) :
    SyscallResult :=
  let rawFd := args.a0.truncate 32
  let buf   := args.a1
  let count := args.a2
  let vaLim := abi.userVaLimit.toNat
  match os.fs.lookupFd rawFd with
  | .errno err => SyscallResult.retVal mem os (-err)
  | .trap msg  => SyscallResult.trap mem os msg
  | .ok (fd, desc) =>
    if desc.kind == .oPath then
      SyscallResult.retVal mem os (-EBADF)
    else if desc.kind == .localDir then
      if !desc.accMode.canRead then SyscallResult.retVal mem os (-EBADF)
      else if decide (buf.toNat + count.toNat > vaLim) then SyscallResult.retVal mem os EFAULT_RET
      else if decide (desc.offset + count.toNat > MAX_LFS_FILESIZE) then
        SyscallResult.retVal mem os (-EINVAL)
      else SyscallResult.retVal mem os (-EISDIR)
    else if !(desc.kind == .localFile || desc.kind == .memfd || desc.kind == .stdio) then
      match desc.kind with
      | .eventfd efd => execEventfdRead abi buf count fd desc efd mem os
      | .epoll _     => SyscallResult.retVal mem os (-EINVAL)
      | _            => SyscallResult.trap mem os "unmodeled non-file fd"
    else if !desc.accMode.canRead then SyscallResult.retVal mem os (-EBADF)
    else if decide (buf.toNat + count.toNat > vaLim) then
      SyscallResult.retVal mem os EFAULT_RET
    else if desc.kind == .stdio then
      let count' := min count.toNat MAX_RW_COUNT
      let pos := os.fs.stdinPos
      let avail := os.fs.stdin.drop pos
      if avail.isEmpty && count' > 0 then
        match os.fs.stdinQueue with
        | nextChunk :: rest =>
          let chunk := nextChunk.take count'
          if mem.canWrite buf chunk.length then
            let mem1 := mem.writeBytes buf chunk
            let newPos := pos + chunk.length
            let fs1 := os.fs.setStdinState (os.fs.stdin ++ nextChunk) rest newPos
            let fs2 := fs1.setFd fd (some { desc with offset := newPos })
            let os1 := (os.setFs fs2).appendTrace (TraceEvent.ofStdinBytes chunk)
            SyscallResult.retVal mem1 os1 (BitVec.ofNat 64 chunk.length)
          else if !mem.canWrite buf 1 then
            SyscallResult.retVal mem os EFAULT_RET
          else
            SyscallResult.trap mem os "unmodeled partial-fault short read"
        | [] =>
          if mem.canWrite buf 0 then
            SyscallResult.retVal mem os 0#64
          else
            SyscallResult.retVal mem os EFAULT_RET
      else
        let chunk := avail.take count'
        if mem.canWrite buf chunk.length then
          let mem1 := mem.writeBytes buf chunk
          let newPos := pos + chunk.length
          let fs1 := os.fs.setStdinPos newPos
          let os1 := (os.setFs (fs1.setFd fd (some { desc with offset := newPos }))).appendTrace
            (TraceEvent.ofStdinBytes chunk)
          SyscallResult.retVal mem1 os1 (BitVec.ofNat 64 chunk.length)
        else if !mem.canWrite buf 1 then
          SyscallResult.retVal mem os EFAULT_RET
        else
          SyscallResult.trap mem os "unmodeled partial-fault short read"
    else
      let pos := desc.offset
      if decide (pos + count.toNat > MAX_LFS_FILESIZE) then
        SyscallResult.retVal mem os (-EINVAL)
      else if match os.fs.tree.inodes desc.ino with | some { content := .opaqueFile _, .. } => true | _ => false then
        SyscallResult.trap mem os "unmodeled read on opaque file"
      else
        let count' := min count.toNat MAX_RW_COUNT
        let fileBytes := os.fs.fdBytes desc
        let chunk := (fileBytes.drop pos).take count'
        if mem.canWrite buf chunk.length then
          let mem1 := mem.writeBytes buf chunk
          let os1 := os.setFs (os.fs.setFd fd (some { desc with offset := pos + chunk.length }))
          SyscallResult.retVal mem1 os1 (BitVec.ofNat 64 chunk.length)
        else if !mem.canWrite buf 1 then
          SyscallResult.retVal mem os EFAULT_RET
        else
          SyscallResult.trap mem os "unmodeled partial-fault short read"

/-- Relational read from an open `/dev/urandom` character device (`drivers/char/random.c:1448`
    `urandom_read_iter` -> `get_random_bytes_user`, `fs/read_write.c:554` `vfs_read`):
    - validates `FMODE_READ` (`-EBADF`), `access_ok` (`-EFAULT`), and `rw_verify_area`
      (`pos + count > MAX_LFS_FILESIZE` -> `-EINVAL`), clamps `count` to `MAX_RW_COUNT`;
    - returns `0` immediately when `count == 0` (without dereferencing `buf`);
    - otherwise non-deterministically fills `min count MAX_RW_COUNT` arbitrary bytes into `buf`
      and returns that byte count, leaving `os` (including file position `0`) unchanged;
    - `[INTENTIONAL_SCOPE]`: consistent with `execGetrandomRel` (same kernel
      `get_random_bytes_user`), single-threaded execution has no asynchronous signals so reads
      never break early on `signal_pending(current)`; partial-fault short reads fail closed. -/
def execDevUrandomReadRel (abi : SyscallAbi) (buf count : BitVec 64) (pos : Nat)
    (acc : FdAccessMode) (mem : Memory) (os : LinuxOsState) (post : SyscallResult → Prop) : Prop :=
  let vaLim := abi.userVaLimit.toNat
  if !acc.canRead then
    post (SyscallResult.retVal mem os (-EBADF))
  else if decide (buf.toNat + count.toNat > vaLim) then
    post (SyscallResult.retVal mem os EFAULT_RET)
  else if decide (pos + count.toNat > MAX_LFS_FILESIZE) then
    post (SyscallResult.retVal mem os (-EINVAL))
  else
    let count' := min count.toNat MAX_RW_COUNT
    if count' == 0 then
      post (SyscallResult.retVal mem os 0#64)
    else if !mem.canWrite buf count' then
      if !mem.canWrite buf 1 then
        post (SyscallResult.retVal mem os EFAULT_RET)
      else
        post (SyscallResult.trap mem os "unmodeled partial-fault short read")
    else
      ∃ bytes : List (BitVec 8), bytes.length = count' ∧
        post (SyscallResult.retVal (mem.writeBytes buf bytes) os (BitVec.ofNat 64 count'))

/-- Relational `read(fd, buf, count)` (`fs/read_write.c:723` `SYSCALL_DEFINE3(read)`):
    serves `.devUrandom` descriptors non-deterministically via `execDevUrandomReadRel` (leaving
    `os` unchanged) and delegates all other descriptors identically to deterministic `execRead`. -/
def execReadRel (abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState)
    (post : SyscallResult → Prop) : Prop :=
  match os.fs.lookupFd (args.a0.truncate 32) with
  | .ok (_, desc) =>
    if desc.kind == .devUrandom then
      execDevUrandomReadRel abi args.a1 args.a2 0 desc.accMode mem os post
    else
      post (execRead abi args mem os)
  | _ =>
    post (execRead abi args mem os)

/-- Linux `RLIMIT_FSIZE` limit-exceeded outcome when writing at `pos ≥ rlim_fsize`
    (`fs/read_write.c:1726-1731` `generic_write_check_limits` + `kernel/signal.c` `sig_ignored`):
    - if `SIGXFSZ` (`25`) is unblocked and `SIG_IGN` (`1`), returns `-EFBIG`;
    - if `SIGXFSZ` (`25`) is unblocked and `SIG_DFL` (`0`), terminates with `.Signaled 25#7`;
    - otherwise (blocked `SIGXFSZ` — which Linux never ignores even under `SIG_IGN` — or a caught
      user handler), fails closed with `.Exception`. -/
def fsizeExceededResult (mem : Memory) (os : LinuxOsState) : SyscallResult :=
  let act := os.getSigAction 25#32
  let blocked := (os.sigMask &&& (1#64 <<< 24)) != 0#64
  if !blocked && act.handler == 1#64 then
    SyscallResult.retVal mem os (-EFBIG)
  else if !blocked && act.handler == 0#64 then
    SyscallResult.halt mem os (.Signaled 25#7)
  else
    SyscallResult.trap mem os "unmodeled blocked or caught SIGXFSZ"

/-- Shared `write(fd, buf, count)` (`useExplicitPos = false`, `fs/read_write.c:733`
    `SYSCALL_DEFINE3(write)`) and `pwrite64(fd, buf, count, pos)` (`useExplicitPos = true`,
    `fs/read_write.c:799` `SYSCALL_DEFINE4(pwrite64)`):
    stream trace output for `fd ∈ {1, 2}` on `write`; inode-backed regular-file update otherwise.
    - `[INTENTIONAL_SCOPE]`: Models complete writes clamped to `MAX_RW_COUNT = 0x7ffff000`
      (`fs/read_write.c:681-682` `vfs_write`). On `pwrite64`, `pos < 0` returns `-EINVAL` before
      `fd` lookup (`ksys_pwrite64:786`), `.stdio` `.pipe`/`.tty` returns `-ESPIPE` (`793-796`),
      `.localDir` returns `-EBADF` (`vfs_write:672`), and `O_APPEND` still appends at EOF without
      updating `file->f_pos` (Linux `generic_write_checks_count:1748-1749`). On `.opaqueFile sz`,
      both `write` and `pwrite64` update the modeled file size to `max sz (pos + count'')`
      (consistent with `ftruncate` and `fallocate`). Fails closed with `.Exception` on
      partial-fault short writes, writes past `FS_SAFE_MAX_FILESIZE`, or unmodeled non-file
      descriptors. -/
def execWriteCommon (abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState)
    (useExplicitPos : Bool) : SyscallResult :=
  let rawFd := args.a0.truncate 32
  let buf   := args.a1
  let count := args.a2
  let posR  := args.a3
  let vaLim := abi.userVaLimit.toNat
  if useExplicitPos && posR.slt 0#64 then
    SyscallResult.retVal mem os (-EINVAL)
  else
    match os.fs.lookupFdSlot rawFd with
    | .errno err => SyscallResult.retVal mem os (-err)
    | .trap msg  => SyscallResult.trap mem os msg
    | .ok (fd32, slot, ofd) =>
      let desc := FdEntry.ofSlotOfd slot ofd
      if desc.kind == .oPath then
        SyscallResult.retVal mem os (-EBADF)
      else if desc.kind == .stdio then
        if useExplicitPos then
          match os.fs.stdioKindOfSlot fd32 slot ofd with
          | .pipe | .tty => SyscallResult.retVal mem os (-ESPIPE)
          | .regFile =>
            if !desc.accMode.canWrite then SyscallResult.retVal mem os (-EBADF)
            else SyscallResult.trap mem os "unmodeled pwrite64 on regFile stdio fd"
        else if !desc.accMode.canWrite then
          SyscallResult.retVal mem os (-EBADF)
        else
          match os.fs.stdioOutputStream? fd32 slot with
          | none =>
            if (fd32 == 1#64 || fd32 == 2#64) && os.fs.isStdioClosed fd32 then
              SyscallResult.trap mem os "unmodeled redirected stdio fd"
            else
              SyscallResult.trap mem os "unmodeled non-file fd"
          | some outStream =>
            if decide (buf.toNat + count.toNat > vaLim) then
              SyscallResult.retVal mem os EFAULT_RET
            else if count == 0#64 then
              SyscallResult.retVal mem os 0#64
            else
              let count' := min count.toNat MAX_RW_COUNT
              if mem.canRead buf count' then
                let events := TraceEvent.ofBytes outStream (mem.readBytes buf count')
                SyscallResult.retVal mem (os.appendTrace events) (BitVec.ofNat 64 count')
              else if !mem.allPerm (·.r) buf 1 then
                SyscallResult.retVal mem os EFAULT_RET
              else if !mem.allPerm (·.r) buf count' then
                SyscallResult.trap mem os "unmodeled partial-fault short write"
              else
                SyscallResult.trap mem os "write from lazy-free memory"
      else if match desc.kind with | .socket _ | .pipeEnd _ _ => true | _ => false then
        if useExplicitPos then SyscallResult.retVal mem os (-ESPIPE)
        else if !desc.accMode.canWrite then SyscallResult.retVal mem os (-EBADF)
        else SyscallResult.trap mem os "unmodeled non-file fd"
      else if desc.kind == .localDir then
        SyscallResult.retVal mem os (-EBADF)
      else if desc.kind == .devUrandom then
        if !desc.accMode.canWrite then SyscallResult.retVal mem os (-EBADF)
        else SyscallResult.trap mem os "unmodeled write to /dev/urandom"
      else if !(desc.kind == .localFile || desc.kind == .memfd) then
        match desc.kind with
        | .eventfd efd =>
          if useExplicitPos then SyscallResult.trap mem os "unmodeled pwrite64 on eventfd"
          else execEventfdWrite abi buf count fd32 desc efd mem os
        | .epoll _ =>
          if useExplicitPos then SyscallResult.retVal mem os (-ESPIPE)
          else SyscallResult.retVal mem os (-EINVAL)
        | _        => SyscallResult.trap mem os "unmodeled non-file fd"
      else if !desc.accMode.canWrite then
        SyscallResult.retVal mem os (-EBADF)
      else if decide (buf.toNat + count.toNat > vaLim) then
        SyscallResult.retVal mem os EFAULT_RET
      else
        let checkPos := if useExplicitPos then posR.toNat else desc.offset
        if decide (checkPos + count.toNat > MAX_LFS_FILESIZE) then
          SyscallResult.retVal mem os (-EINVAL)
        else if count == 0#64 then
          SyscallResult.retVal mem os 0#64
        else
          let count' := min count.toNat MAX_RW_COUNT
          let curSize := match os.fs.tree.inodes desc.ino with
            | some inode => inode.content.size
            | none => 0
          let pos := if desc.append then curSize else checkPos
          let fsizeChecked : Except SyscallResult Nat :=
            match os.rlimits.rlimFsize with
            | none => .ok count'
            | some lim =>
              if decide (pos ≥ lim) then
                .error (fsizeExceededResult mem os)
              else
                .ok (min count' (lim - pos))
          match fsizeChecked with
          | .error res => res
          | .ok count'' =>
            if decide (pos + count'' > MAX_LFS_FILESIZE) then
              SyscallResult.trap mem os "append write exceeds MAX_LFS_FILESIZE"
            else if decide (pos + count'' > FS_SAFE_MAX_FILESIZE) then
              SyscallResult.trap mem os "unmodeled file write past FS_SAFE_MAX_FILESIZE"
            else if mem.canRead buf count'' then
              let data := mem.readBytes buf count''
              let fs1 := match os.fs.tree.inodes desc.ino with
                | some inode =>
                  let newContent := match inode.content with
                    | .opaqueFile sz => .opaqueFile (max sz (pos + count''))
                    | .file bs => .file (writeFileBytes bs pos data)
                    | _ => .file (writeFileBytes [] pos data)
                  os.fs.setTree (os.fs.tree.setInode desc.ino (some { inode with content := newContent }))
                | none =>
                  os.fs.setTree (os.fs.tree.setInode desc.ino (some (FsInode.ofFsEntry (.file (writeFileBytes [] pos data)))))
              let fs' := if useExplicitPos then fs1
                else fs1.setFd fd32 (some { desc with offset := pos + count'' })
              let events := TraceEvent.ofBytes (OutputStream.fd fd32) data
              SyscallResult.retVal mem ((os.setFs fs').appendTrace events) (BitVec.ofNat 64 count'')
            else if !mem.allPerm (·.r) buf 1 then
              SyscallResult.retVal mem os EFAULT_RET
            else if !mem.allPerm (·.r) buf count'' then
              SyscallResult.trap mem os "unmodeled partial-fault short write"
            else
              SyscallResult.trap mem os "write from lazy-free memory"

/-- `write(fd, buf, count)` (`fs/read_write.c:733` `SYSCALL_DEFINE3(write)`). -/
def execWrite (abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) : SyscallResult :=
  execWriteCommon abi args mem os false

/-- `pwrite64(fd, buf, count, pos)` (`fs/read_write.c:799` `SYSCALL_DEFINE4(pwrite64)`). -/
def execPwrite64 (abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) : SyscallResult :=
  execWriteCommon abi args mem os true

/-- `lseek(fd, offset, whence)` (`fs/read_write.c:412` `SYSCALL_DEFINE3(lseek)` ->
    `ksys_lseek` -> `generic_file_llseek_size` / `fs/libfs.c` `dcache_dir_lseek` &
    `offset_dir_llseek`, `include/uapi/linux/fs.h:52-57`
    `SEEK_SET = 0`, `SEEK_CUR = 1`, `SEEK_END = 2`, `SEEK_DATA = 3`, `SEEK_HOLE = 4`):
    - `[INTENTIONAL_SCOPE]`: Models `SEEK_SET`/`SEEK_CUR`/`SEEK_END` below `FS_SAFE_MAX_FILESIZE`
      (`0xffffffff`) and past-EOF `SEEK_DATA`/`SEEK_HOLE` (`offS ≥ fileLen` -> `-ENXIO`, matching
      `fs/read_write.c:122-138`, `mm/shmem.c:3606`, and `fs/ext4/file.c`) on `.localFile`, `.memfd`,
      and `.regFile` `.stdio` descriptors, `-ESPIPE` on `.pipe`/`.tty` `.stdio` and `.socket _`
      descriptors, `-EBADF` on `.oPath` descriptors, and the filesystem-independent 64-bit
      `SEEK_SET`/`SEEK_CUR` intersection on `.localDir` descriptors (`0 ≤ newOff < 2 ^ 63`,
      resetting `dirSnapshot := none` on rewind to `0`; `-EINVAL` on negative/overflow result or
      unknown `whence ∉ 0..4`);
      fails closed with `.Exception` on `newOff ≥ FS_SAFE_MAX_FILESIZE` for regular files, negative
      or in-bounds `SEEK_DATA`/`SEEK_HOLE` (`offS < fileLen`), `SEEK_END`/`SEEK_DATA`/`SEEK_HOLE`
      on `.localDir` descriptors, unmodeled non-file descriptor kinds, and absent unclosed `fd < 3`. -/
def execLseek (_abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) : SyscallResult :=
  let rawFd  := args.a0.truncate 32
  let offS   := args.a1.toInt
  let whence := args.a2.truncate 32
  match os.fs.lookupFd rawFd with
  | .errno err => SyscallResult.retVal mem os (-err)
  | .trap msg  => SyscallResult.trap mem os msg
  | .ok (fd, desc) =>
    if desc.kind == .stdio then
      match os.fs.stdioKindOf fd desc with
      | .pipe | .tty => SyscallResult.retVal mem os (-ESPIPE)
      | .regFile =>
        let allBytes := os.fs.allStdin
        let fileLen : Int := allBytes.length
        let curOff : Nat := os.fs.stdinPos
        if whence == 3#32 || whence == 4#32 then
          if decide (offS ≥ fileLen) then SyscallResult.retVal mem os (-ENXIO)
          else SyscallResult.trap mem os "unmodeled SEEK_DATA/SEEK_HOLE in-bounds offset"
        else
          let baseOff? : Option Int :=
            if whence == SEEK_SET then some 0
            else if whence == SEEK_CUR then some (Int.ofNat curOff)
            else if whence == SEEK_END then some fileLen
            else none
          match baseOff? with
          | none => SyscallResult.retVal mem os (-EINVAL)
          | some base =>
            let newOff := base + offS
            if newOff < 0 || newOff ≥ 2 ^ 63 then SyscallResult.retVal mem os (-EINVAL)
            else if decide (newOff ≥ Int.ofNat FS_SAFE_MAX_FILESIZE) then
              SyscallResult.trap mem os "unmodeled lseek offset >= FS_SAFE_MAX_FILESIZE"
            else
              let n := newOff.toNat
              let fs1 := os.fs.setStdinState allBytes [] n
              let fs' := fs1.setFd fd (some { desc with offset := n })
              SyscallResult.retVal mem (os.setFs fs') (BitVec.ofNat 64 n)
    else if desc.kind == .oPath then
      SyscallResult.retVal mem os (-EBADF)
    else if match desc.kind with | .socket _ | .pipeEnd _ _ => true | _ => false then
      SyscallResult.retVal mem os (-ESPIPE)
    else if desc.kind == .devUrandom then
      if decide (whence.toNat ≤ 4) then
        SyscallResult.retVal mem os (BitVec.ofNat 64 desc.offset)
      else
        SyscallResult.retVal mem os (-EINVAL)
    else if desc.kind == .localDir then
      if whence == SEEK_SET || whence == SEEK_CUR then
        let base : Int := if whence == SEEK_SET then 0 else Int.ofNat desc.offset
        let newOff := base + offS
        if newOff < 0 || newOff ≥ 2 ^ 63 then SyscallResult.retVal mem os (-EINVAL)
        else
          let n := newOff.toNat
          let snap := if n == 0 then none else desc.dirSnapshot
          let fs' := os.fs.setFd fd (some { desc with offset := n, dirSnapshot := snap })
          SyscallResult.retVal mem (os.setFs fs') (BitVec.ofNat 64 n)
      else if whence == SEEK_END || whence == 3#32 || whence == 4#32 then
        SyscallResult.trap mem os "unmodeled SEEK_END/SEEK_DATA/SEEK_HOLE on directory fd"
      else
        SyscallResult.retVal mem os (-EINVAL)
    else if !(desc.kind == .localFile || desc.kind == .memfd) then
      SyscallResult.trap mem os "unmodeled non-file fd"
    else
      let fileLen : Int := match os.fs.tree.inodes desc.ino with | some inode => inode.content.size | none => 0
      if whence == 3#32 || whence == 4#32 then
        if decide (offS ≥ fileLen) then
          SyscallResult.retVal mem os (-ENXIO)
        else
          SyscallResult.trap mem os "unmodeled SEEK_DATA/SEEK_HOLE in-bounds offset"
      else
        let baseOff? : Option Int :=
          if whence == SEEK_SET then some 0
          else if whence == SEEK_CUR then some (Int.ofNat desc.offset)
          else if whence == SEEK_END then some fileLen
          else none
        match baseOff? with
        | none => SyscallResult.retVal mem os (-EINVAL)
        | some base =>
          let newOff := base + offS
          if newOff < 0 || newOff ≥ 2 ^ 63 then SyscallResult.retVal mem os (-EINVAL)
          else if decide (newOff ≥ Int.ofNat FS_SAFE_MAX_FILESIZE) then
            SyscallResult.trap mem os "unmodeled lseek offset >= FS_SAFE_MAX_FILESIZE"
          else
            let n := newOff.toNat
            let fs' := os.fs.setFd fd (some { desc with offset := n })
            SyscallResult.retVal mem (os.setFs fs') (BitVec.ofNat 64 n)

/-- Relational `pread64(fd, buf, count, pos)` (`fs/read_write.c:753` `ksys_pread64`,
    `SYSCALL_DEFINE4(pread64)`):
    - Checks `pos < 0` (`-EINVAL`) before `fd` lookup (`fs/read_write.c:756`), then `-EBADF` on
      negative/closed/`O_PATH` descriptors, `-ESPIPE` on non-seekable `.stdio` (`.pipe`/`.tty`) and
      `.socket` descriptors (`!(f_mode & FMODE_PREAD)`), `-EISDIR` on readable `.localDir`
      descriptors (after `access_ok` and `rw_verify_area`), and `-EBADF` on `!accMode.canRead`.
    - Clamps `count` to `MAX_RW_COUNT = 0x7ffff000` after `access_ok` and `rw_verify_area`
      (`pos + count > MAX_LFS_FILESIZE -> -EINVAL`), leaving `desc.offset` unchanged.
    - Deterministic on concrete `.file bs` (including `.memfd` backed by `.file bs`).
    - `[INTENTIONAL_OVERAPPROX]`: On `.opaqueFile sz`, non-deterministically fills `buf` with any
      `outBytes` of length `min (min count MAX_RW_COUNT) (sz - pos)` (`0` when `pos ≥ sz`) and
      returns `outBytes.length`.
    - `[INTENTIONAL_SCOPE]`: Fails closed with `.Exception` on partial-fault short reads,
      `.regFile` `.stdio` descriptors, unmodeled absent unclosed `fd < 3`, and `.custom` fds. -/
def execPread64Rel (abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState)
    (post : SyscallResult → Prop) : Prop :=
  let rawFd := args.a0.truncate 32
  let buf   := args.a1
  let count := args.a2
  let posR  := args.a3
  let vaLim := abi.userVaLimit.toNat
  if posR.slt 0#64 then post (SyscallResult.retVal mem os (-EINVAL))
  else
    match os.fs.lookupFd rawFd with
    | .errno err => post (SyscallResult.retVal mem os (-err))
    | .trap msg  => post (SyscallResult.trap mem os msg)
    | .ok (fd, desc) =>
      if desc.kind == .oPath then
        post (SyscallResult.retVal mem os (-EBADF))
      else if match desc.kind with | .socket _ | .pipeEnd _ _ => true | _ => false then
        post (SyscallResult.retVal mem os (-ESPIPE))
      else if desc.kind == .stdio then
        match os.fs.stdioKindOf fd desc with
        | .pipe | .tty => post (SyscallResult.retVal mem os (-ESPIPE))
        | .regFile =>
          if !desc.accMode.canRead then post (SyscallResult.retVal mem os (-EBADF))
          else post (SyscallResult.trap mem os "unmodeled pread64 on regFile stdio fd")
      else if desc.kind == .localDir then
        if !desc.accMode.canRead then post (SyscallResult.retVal mem os (-EBADF))
        else if decide (buf.toNat + count.toNat > vaLim) then
          post (SyscallResult.retVal mem os EFAULT_RET)
        else if decide (posR.toNat + count.toNat > MAX_LFS_FILESIZE) then
          post (SyscallResult.retVal mem os (-EINVAL))
        else
          post (SyscallResult.retVal mem os (-EISDIR))
      else if desc.kind == .devUrandom then
        execDevUrandomReadRel abi buf count posR.toNat desc.accMode mem os post
      else if !(desc.kind == .localFile || desc.kind == .memfd) then
        post (SyscallResult.trap mem os "unmodeled non-file fd")
      else if !desc.accMode.canRead then
        post (SyscallResult.retVal mem os (-EBADF))
      else if decide (buf.toNat + count.toNat > vaLim) then
        post (SyscallResult.retVal mem os EFAULT_RET)
      else
        let pos := posR.toNat
        if decide (pos + count.toNat > MAX_LFS_FILESIZE) then
          post (SyscallResult.retVal mem os (-EINVAL))
        else
          let count' := min count.toNat MAX_RW_COUNT
          match os.fs.tree.inodes desc.ino with
          | some { content := .opaqueFile sz, .. } =>
            let n := min count' (sz - pos)
            if mem.canWrite buf n then
              ∃ outBytes : List (BitVec 8), outBytes.length = n ∧
                post (SyscallResult.retVal (mem.writeBytes buf outBytes) os
                  (BitVec.ofNat 64 outBytes.length))
            else if !mem.canWrite buf 1 then
              post (SyscallResult.retVal mem os EFAULT_RET)
            else
              post (SyscallResult.trap mem os "unmodeled partial-fault short read")
          | _ =>
            let fileBytes := os.fs.fdBytes desc
            let chunk := (fileBytes.drop pos).take count'
            if mem.canWrite buf chunk.length then
              post (SyscallResult.retVal (mem.writeBytes buf chunk) os
                (BitVec.ofNat 64 chunk.length))
            else if !mem.canWrite buf 1 then
              post (SyscallResult.retVal mem os EFAULT_RET)
            else
              post (SyscallResult.trap mem os "unmodeled partial-fault short read")

/-- `fallocate(fd, mode, offset, len)` (`fs/open.c:355` `ksys_fallocate` -> `fs/open.c:250`
    `vfs_fallocate`, `include/uapi/linux/falloc.h`, `include/linux/falloc.h`,
    `SYSCALL_DEFINE4(fallocate)`):
    - Looks up `fd` first (`-EBADF` on negative/closed/`O_PATH` descriptors, `fs/open.c:357`), then
      checks `offset < 0 || len ≤ 0` (`-EINVAL`), validates `mode` against Linux `7.3`
      `FALLOC_FL_*` masks (`-EOPNOTSUPP` on invalid flags/combinations, fail-closed `.Exception` on
      valid non-zero modes), checks `accMode.canWrite` (`-EBADF`), and rejects `.pipe` (`-ESPIPE`),
      `.localDir` (`-EISDIR`), and `.tty`/`.socket` (`-ENODEV`).
    - Returns `-EFBIG` on signed 64-bit `offset + len > MAX_LFS_FILESIZE` overflow
      (`fs/open.c:328`), traps fail-closed above `FS_SAFE_MAX_FILESIZE`, checks `RLIMIT_FSIZE` via
      `fsizeExceededResult` when extending (`inode_newsize_ok`), and zero-extends `.file bs` (or
      grows `.opaqueFile`) to `offset + len` when `offset + len > curSize`, returning `0`.
    - `[INTENTIONAL_SCOPE]`: Only default allocate mode `mode = 0` (`FALLOC_FL_ALLOCATE_RANGE`) is
      modeled; valid non-zero `FALLOC_FL_*` modes, ranges past `FS_SAFE_MAX_FILESIZE`, writable
      `.regFile` `.stdio` fds, absent unclosed `fd < 3`, and `.custom` fds fail closed. -/
def execFallocate (_abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) :
    SyscallResult :=
  let rawFd  := args.a0.truncate 32
  let mode   := args.a1.truncate 32
  let offset := args.a2
  let len    := args.a3
  match os.fs.lookupFd rawFd with
  | .errno err => SyscallResult.retVal mem os (-err)
  | .trap msg  => SyscallResult.trap mem os msg
  | .ok (fd, desc) =>
    if desc.kind == .oPath then
      SyscallResult.retVal mem os (-EBADF)
    else if offset.slt 0#64 || len.sle 0#64 then
      SyscallResult.retVal mem os (-EINVAL)
    else
      let modeBits := mode &&& 0xfa#32
      let keepSize := (mode &&& 0x01#32) != 0#32
      let modeValid :=
        (mode &&& ~~~0xfb#32) == 0#32 &&
        (modeBits == 0x00#32 || modeBits == 0x40#32 || modeBits == 0x10#32 ||
         (modeBits == 0x02#32 && keepSize) ||
         ((modeBits == 0x08#32 || modeBits == 0x20#32 || modeBits == 0x80#32) && !keepSize))
      if !modeValid then
        SyscallResult.retVal mem os (-EOPNOTSUPP)
      else if mode != 0#32 then
        SyscallResult.trap mem os "unmodeled fallocate mode"
      else if !desc.accMode.canWrite then
        SyscallResult.retVal mem os (-EBADF)
      else if desc.kind == .stdio then
        match os.fs.stdioKindOf fd desc with
        | .pipe    => SyscallResult.retVal mem os (-ESPIPE)
        | .tty     => SyscallResult.retVal mem os (-ENODEV)
        | .regFile => SyscallResult.trap mem os "unmodeled fallocate on regFile stdio fd"
      else if desc.kind == .localDir then
        SyscallResult.retVal mem os (-EISDIR)
      else if match desc.kind with | .pipeEnd _ _ => true | _ => false then
        SyscallResult.retVal mem os (-ESPIPE)
      else if match desc.kind with | .socket _ => true | _ => false then
        SyscallResult.retVal mem os (-ENODEV)
      else if desc.kind == .devUrandom then
        SyscallResult.retVal mem os (-ENODEV)
      else if !(desc.kind == .localFile || desc.kind == .memfd) then
        SyscallResult.trap mem os "unmodeled non-file fd"
      else
        let endOff := offset.toNat + len.toNat
        if decide (endOff > MAX_LFS_FILESIZE) then
          SyscallResult.retVal mem os (-EFBIG)
        else if decide (endOff > FS_SAFE_MAX_FILESIZE) then
          SyscallResult.trap mem os "unmodeled fallocate past FS_SAFE_MAX_FILESIZE"
        else
          let inode? := os.fs.tree.inodes desc.ino
          match inode? with
          | some { content := .dir, .. } =>
            SyscallResult.retVal mem os (-EISDIR)
          | some { content := .symlink _, .. } | some { content := .opaqueSymlink _, .. } =>
            SyscallResult.retVal mem os (-ENODEV)
          | _ =>
            let curSize := match inode? with | some inode => inode.content.size | none => 0
            if decide (endOff ≤ curSize) then
              SyscallResult.retVal mem os 0#64
            else
              let rlimErr? : Option SyscallResult :=
                match os.rlimits.rlimFsize with
                | some lim => if decide (endOff > lim) then some (fsizeExceededResult mem os) else none
                | none => none
              match rlimErr? with
              | some res => res
              | none =>
                let path? := if desc.kind == .localFile then os.fs.tree.pathOf desc.ino else none
                match os.fs.tree.inodes desc.ino with
                | some inode =>
                  match inode.content with
                  | .opaqueFile _ =>
                    let fs' := os.fs.setTree (os.fs.tree.setInode desc.ino (some { inode with content := .opaqueFile endOff }))
                    let os1 := os.setFs fs'
                    let os' := match path? with
                      | some p => os1.appendTrace [.fileChanged p.toPathString]
                      | none => os1
                    SyscallResult.retVal mem os' 0#64
                  | .file bs =>
                    let fs' := os.fs.setTree (os.fs.tree.setInode desc.ino (some { inode with content := .file (truncateFileBytes bs endOff) }))
                    let os1 := os.setFs fs'
                    let os' := match path? with
                      | some p => os1.appendTrace [.fileChanged p.toPathString]
                      | none => os1
                    SyscallResult.retVal mem os' 0#64
                  | _ =>
                    SyscallResult.retVal mem os 0#64
                | none =>
                  let fs' := os.fs.setTree (os.fs.tree.setInode desc.ino (some (FsInode.ofFsEntry (.file (List.replicate endOff 0#8)))))
                  let os1 := os.setFs fs'
                  let os' := match path? with
                    | some p => os1.appendTrace [.fileChanged p.toPathString]
                    | none => os1
                  SyscallResult.retVal mem os' 0#64

end AsmCore
