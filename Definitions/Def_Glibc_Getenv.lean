module

public import Definitions.Def_Glibc_Base
public import Definitions.Def_Musl_ExternHooks

/-!
# Contract of glibc's `getenv`

`char *getenv(const char *name)` (glibc 2.41, `stdlib/getenv.c`): `name` in `x0`, the result in
`x0`; the callee may use `externStack` bytes of stack below the caller's stack pointer.

The environment is the parameter `env`, the entries of `environ` in order, each the address of a
`NAME=value` string and its bytes (without the terminating NUL). glibc returns `NULL` for the empty
name; otherwise it returns the address just past `name=` in the first entry that begins with the
bytes of `name` followed by `=`, or `NULL` when none does (`envLookup`). A name containing `=` is
compared like any other (musl returns `NULL` for it instead). `getenv` does not set `errno`.

The caller lends the name (NUL-terminated, read-only) and, when the variable is set, the rest of the
entry, its value string (read-only); both are returned unchanged. The environment is a snapshot:
another thread changing it during the call is not modelled.
-/

@[expose] public section

namespace Glibc

open Arm64 ProofLib VerifiedLibraries.Musl

/-- The entries of `environ`: each the address of a NUL-terminated `NAME=value` string and its
bytes. -/
abbrev Environ := List (BitVec 64 × List (BitVec 8))

/-- What `getenv(n)` finds in `env`: `none` for the empty name or when no entry begins with
`n ++ "="`; otherwise, for the first entry `(a, e)` that does, the address `a + |n| + 1` of the
value and the value's bytes, the rest of `e`. -/
def envLookup (env : Environ) (n : List (BitVec 8)) : Option (BitVec 64 × List (BitVec 8)) :=
  if n = [] then none else
    env.findSome? fun (a, e) =>
      if (n ++ [61#8]).isPrefixOf e then some (a + BitVec.ofNat 64 (n.length + 1), e.drop (n.length + 1))
      else none

/-- `env` is an environment a process can have: every entry is a string without NUL bytes, at a
nonzero address, lying with its NUL below `2^48`. -/
def EnvironOk (env : Environ) : Prop :=
  ∀ ae ∈ env, ae.1 ≠ 0 ∧ 0#8 ∉ ae.2 ∧ ae.1.toNat + ae.2.length + 1 ≤ 2 ^ 48

/-- The value string of the variable named `n` in `env`, read-only, when it is set; nothing when it
is not. -/
def envValue (env : Environ) (n : List (BitVec 8)) : SepProp :=
  match envLookup env n with
  | some (a, v) => cStringRO a v
  | none => emp

/-- The contract of `getenv(name)` in the environment `env`, ghost `(p, n)`: entered with the
NUL-terminated name `n` at `p = name` and the variable's value string (`envValue env n`), it returns
in `x0` the value's address when `envLookup env n = some (a, v)`, and `0` when it is `none`. -/
def getenvSpec (env : Environ) : Spec (BitVec 64 × List (BitVec 8)) :=
  cExtern
    (fun (p, _) s => s.readReg64 .x0 = p)
    (fun (p, n) => cStringRO p n ∗ envValue env n)
    (fun (p, n) sf =>
      ⌜sf.readReg64 .x0 = ((envLookup env n).map Prod.fst).getD 0⌝ ∗ cStringRO p n ∗ envValue env n)

end Glibc
