module

public import Definitions.Def_Arm64_Spec_SepLogic

/-!
# glibc contracts: common definitions

The pieces shared by the contracts of glibc functions in the form of DeepMind's external C hook
contracts (`cExtern`): a NUL-terminated string lent read-only, and the calling thread's `errno`.

`errno` is a thread-local `int`; `__errno_location()` returns its address, the same for every call
of one thread. A contract takes that address `ea` as a parameter and owns the four bytes there: a
function that sets `errno` writes them, one that does not set it hands them back unchanged. The
values are those of Linux on AArch64 (`asm-generic/errno-base.h`, `asm-generic/errno.h`).
-/

@[expose] public section

namespace Glibc

open Arm64

/-- The NUL-terminated string with bytes `s` (no NUL among them) at `a`, read-only. -/
def cStringRO (a : BitVec 64) (s : List (BitVec 8)) : SepProp :=
  ⌜0#8 ∉ s⌝ ∗ (a ↦ᵣ (s ++ [0#8]))

/-- The calling thread's `errno`, at `ea`, holding `e` (a little-endian `int`), owned. -/
def errnoAt (ea : BitVec 64) (e : BitVec 32) : SepProp :=
  ea ↦₃₂ e

/-- `ENOENT`, "No such file or directory". -/
def ENOENT : BitVec 32 := 2#32

/-- `EINVAL`, "Invalid argument". -/
def EINVAL : BitVec 32 := 22#32

/-- `ERANGE`, "Math result not representable". -/
def ERANGE : BitVec 32 := 34#32

end Glibc
