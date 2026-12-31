# DeepMind's AArch64/Linux semantics as prove2.me definition bundles

This repo republishes the trusted Lean semantics `Arm64.Trusted` from
[google-deepmind/code-verification](https://github.com/google-deepmind/code-verification)
(Apache 2.0, upstream commit
[`8c8d371f`](https://github.com/google-deepmind/code-verification/tree/8c8d371f1962ac73435c8eb148678991f5c3470d/arm64-semantics/Arm64/Trusted), 2026-11-19) as
[prove2.me](https://prove2.me) definition bundles. It is meant as a **reusable library** for
prove2.me machine-code verification missions. The first mission to use it is zlib 1.3.1 CRC-32
on AArch64.

This is a derived copy, not a fork: the bundles are generated from that upstream commit, and
anyone can regenerate and check them (see [Tools](#tools)):

```
# from this repository's root
git clone https://github.com/google-deepmind/code-verification
git -C code-verification checkout 8c8d371f1962ac73435c8eb148678991f5c3470d
python3 tools/make_bundles.py code-verification/arm64-semantics Definitions 8c8d371f   # regenerate
python3 tools/check_bundles.py code-verification/arm64-semantics Definitions           # textual diff
python3 tools/compare_consts.py code-verification/arm64-semantics                      # elaborated constants
```

## What is published

**56 bundles, one per upstream module**, named after the module path:

- `Arm64/Trusted/ISA/Eval.lean` becomes the bundle `Arm64_ISA_Eval`, imported as
  `Definitions.Def_Arm64_ISA_Eval`.
- The upstream barrel `Arm64/Trusted.lean` becomes `Arm64`.
- `Syscalls.lean` and `Process.lean` become `Arm64_Syscalls` and `Arm64_Process`.

**The Lean namespace is upstream's `Arm64`, unchanged.** Definitions keep their upstream names,
such as `Arm64.Step` and `Arm64.Obj.PlacedLib.subroutineOk`, so specifications written against
upstream read the same here. Nothing in the library is specific to zlib or CRC.

Each file differs from upstream only as stated in a `MODIFIED for prove2.me` notice placed after
its Apache header:

1. **Imports.** Every `import Arm64.Trusted.<M>` becomes `import Definitions.Def_Arm64_<M>`.
2. **The `Surface` layer is not published.** These are upstream's six modules of `macro`/`syntax`/`elab`
   specification DSLs and file loaders (`Abi`, `CType`, `HexCode`, `Ascii`, `IncludeBytes`,
   `FileBytes`). prove2.me rejects metaprogramming in every submission, bundles included; a
   private probe on 2026-11-21 showed this. Imports of them are removed from the two barrels
   (`Arm64`, `Arm64_Process`). Nothing else imports them. Their elaborators only produce terms the
   published modules define, so a specification written with the DSL can be written out
   directly.
3. **`Step.extern` is renamed `Step.externHook`.** prove2.me's scanner rejects the token `extern`
   in code as a native-code binding, even as a constructor name. A private probe showed this
   too. The rename also covers the four backticked mentions in comments.
4. **Interpolated strings are written out.** The 69 `s!"…"` error messages, in `ISA_Decode`,
   `ISA_Eval`, `Process_Loader` and `Process_Overrides`, become their exact elaboration
   `(toString "…" ++ toString (e) ++ … : String)`. prove2.me rejects interpolated strings
   ("interpolations embed executable terms the guard cannot scan"), as the dry run found.
5. **One `meta import` is removed.** `Process/Loader` had `public meta import` of a module it
   already imports publicly, and the duplicate is dropped.

## Tools

- `tools/make_bundles.py UPSTREAM_DIR Definitions COMMIT` regenerates `Definitions/` from an
  upstream checkout. `UPSTREAM_DIR` is the `arm64-semantics` folder.
- `tools/check_bundles.py UPSTREAM_DIR Definitions` checks that every bundle equals its
  upstream file apart from the changes above.
- `tools/compare_consts.py UPSTREAM_LEAN_PROJECT` elaborates both sides and compares every
  constant's type and value. On 2026-11-21 all 5,962 constants matched. The comparison ignores
  hygienic binder names, module-name prefixes and the `extern` rename, none of which changes a
  term.
- `lake build` builds all 56 bundles on prove2.me's Lean `v4.33.1`, in about 25 s. The library
  needs no Mathlib.
- `tools/dryrun_publish.py` publishes the bundles privately under the throwaway prefix
  `P2mProbeArm64`, dependencies first, so the platform's compile and scanner can be tested
  before a real Submit.

## How v1 was checked by execution

Upstream already tests the ISA semantics against Sail Armv9.4-A (Arm's ASL, translated by the REMS
group) and Unicorn (QEMU 5) in lockstep: a 224-case multi-instruction suite, and single-instruction
fuzzing of 49 instruction families, 500 cases each per CI pass, branches and PC-relative forms
included ([`Arm64/Testing/README.md`](https://github.com/google-deepmind/code-verification/blob/8c8d371f1962ac73435c8eb148678991f5c3470d/arm64-semantics/Arm64/Testing/README.md)).
That fuzzing skips the cases where the Lean model faults, compares 64 bytes of memory, rewrites the PAC
and BTI hints to NOPs, and runs on no real hardware.

On top of that, [`v2-work/difftest`](v2-work/difftest/RESULTS-base.md) compares v1's whole
general-purpose instruction set, one instruction from a random state, with qemu-user 10.2.4 and
Unicorn (about 330,000 cases plus configuration runs) and with Sail-ARM (about 38,000 cases): every
instruction form v1 decodes (3,500 forms), faults included (page permissions, alignment, SP
alignment, undefined encodings), both data pages, TPIDR_EL0, and the PC after the step. Branches
execute for real: the test word sits on its own code page at a varying PC and the runner records
where the next fetch went, so targets that are misaligned, tagged, non-executable or the instruction
itself are compared. No case was found where v1 computes a wrong value under its stated assumptions
or executes what the architecture makes fault. The disagreements are upstream's stated modelling
choices against real Linux user space (no Top-Byte-Ignore: a branch to a tagged address lands
elsewhere and a tagged data address faults; no pointer authentication: the PAC hints are NOPs, while
Linux enables the keys by default), documented fail-closed forms (FP16 scalar, unmodelled system
registers, non-zero FPCR, unaligned atomics that FEAT_LSE2 allows), CPU parameters (MIDR_EL1,
DCZID_EL0) and emulator bugs. The same runs then ran natively on real hardware, on five core designs
one at a time: the Pixel 11's two (Arm parts 0xd8b and 0xd8c), the Pixel 4's two (Qualcomm Kryo 485
Silver and Gold) and a Raspberry Pi 400's Cortex-A72 (no cryptography extensions), about 1.2 million cases (`v2-work/difftest/RESULTS-base.md` section 6). Every
mismatch there is one of the causes above, or a store-exclusive that failed spuriously on the phone,
which the architecture allows and v1 models (`State.exclFails`).

## The object-file exporter (rust-obj2lean)

Missions turn compiled objects into `PlacedLib` bundles with DeepMind's `rust-obj2lean` (same
upstream commit). Two changes were needed. The first was for objects built with branch protection, such as
Debian's arm64 packages: GCC then emits an allocated `.note.gnu.property` section (loader
metadata marking the code BTI/PAC-compatible, read by no instruction), which the upstream
exporter rejects ("unsupported allocated section"). `tools/rust-obj2lean/skip-note-sections.patch`
makes it skip ELF note sections the way it already skips `.eh_frame`, and adds a regression test;
`tools/rust-obj2lean/build.sh [WORKDIR]` clones upstream at `8c8d371f`, applies the patch and
builds the binary. The change is offered upstream as [issue #6](https://github.com/google-deepmind/code-verification/issues/6).

A second change (2026-11-29), `tools/rust-obj2lean/relro-readonly.patch`, applied after the first:
the placed-library exporter took a data object's `readOnly` from the object file's `SHF_WRITE`
bit alone, so `.data.rel.ro` (a `static const` table of pointers in position-independent C, such
as OpenSSL's `PROV_GCM_HW` method tables) came out writable. It is writable in the object only so
that the loader can apply its relocations; `PT_GNU_RELRO` makes it read-only before any code runs,
and upstream's own section classifier (`SecKind::classify`) already treats it as read-only. With
the patch the exporter emits it read-only, and a regression test checks the section names. Bundles
exported before this patch (the AES-GCM Debian mission's `AesGcmDebian_PlacedObj`) keep their
writable table; their contracts describe the library after relocation and before `RELRO`.

## Semantics v2: CPU features (`Def_Arm64V2_*`)

Ten further bundles, new for prove2.me (not part of upstream), extend the semantics with the CPU as a
parameter. Design: [DESIGN-v2.md](DESIGN-v2.md). They change nothing in the 56 bundles above.

- `Def_Arm64V2_Cpu`: an `Arm64.V2.Cpu` is what Linux reports to a process: `AT_HWCAP`, `AT_HWCAP2`
  (Linux 6.12 bit numbers) and the value an emulated EL0 read of `MIDR_EL1` returns.
- `Def_Arm64V2_Ext`, `Def_Arm64V2_Isa`: an instruction-set extension decodes only words v1's
  `Arm64.decode` rejects. `Arm64.V2.isa` combines four groups: AdvSIMD scalar (`_SimdScalar`), AdvSIMD
  by element (`_SimdElem`), AdvSIMD single-structure loads and stores (`_SimdLane`), SM3/SM4
  (`_CryptoSm`).
- `Def_Arm64V2_BaseReqs`, `Def_Arm64V2_Semantics`: each instruction needs the capability bits of the
  extensions it uses (checked against LLVM's feature tables on 709,926 words and QEMU 10.2.4's CPU
  models); an instruction whose bit the CPU does not report raises `SIGILL`. `MRS Xt, MIDR_EL1` returns
  `cpu.midr` when the CPU reports `HWCAP_CPUID`, as Linux emulates it. `Arm64.V2.Step isa cpu` is v1's
  `Step` with these changes.
- `Def_Arm64V2_Hoare`: v1's judgments (`subroutine_ok` and the rest) restated over `Arm64.V2.Step`.

A bit Linux reports means the instruction runs; the model may raise `SIGILL` where hardware would not,
never the reverse. (One exception found on 2026-12-01: the pointer-authentication hints, which v1 and v2 execute as
NOPs, sign and authenticate on a CPU that reports `HWCAP_PACA` unless the process disables its keys;
see [`v2-work/difftest/RESULTS-base.md`](v2-work/difftest/RESULTS-base.md) section 4.3.) Every group was compared instruction by instruction with qemu-user 10.2.4 and
Unicorn 2.1.4 (`v2-work/difftest`, about 400,000 cases): no value mismatches, and gating agrees with
QEMU's CPU models. The same suite run natively on real hardware (a Google Pixel 11, whose CPU has every
extension the groups use; about 260,000 cases) found no mismatch either. Against Arm's own specification: Sail-ARM (the REMS group's mechanical
translation of Arm's ASL, Armv9.4), executed by Isla, agrees with v2 on about 200,000 cases, faults
included, and Arm's current ASL (release 2026-09) differs from that version for these instructions only
in modes v2 excludes ([`v2-work/sailcheck`](v2-work/sailcheck/RESULTS.md)). `V2Proofs/Transfer.lean` proves that a v1 `subroutine_ok` holds on v2 for a CPU
reporting every bit.

## C library contracts (`Def_Glibc_*`, `Def_Musl_*`, `Def_Libc_*`, `Def_Link_LinkOk`, `Def_UserSpace_Addr`)

A mission whose code calls a C library function assumes of it only a shared contract, in the form of
DeepMind's external C hook contracts (`cExtern`). These bundles hold those contracts and two
predicates the machine-code missions share.

- `Def_Arm64_Surface_CType`, `Def_Musl_StringContracts`, `Def_Musl_ExternHooks`: republished from
  upstream (C-type vocabulary; musl 1.2.5's `memcpy`, `memset`, `memcmp` and the other string
  functions; the hook form), with the same `MODIFIED for prove2.me` notices as above.
- `Def_Glibc_Base`, `Def_Glibc_Getauxval`, `Def_Glibc_Getenv`, `Def_Glibc_Strtoul`: glibc 2.41 (the
  version Debian trixie ships) as its source behaves, `errno` included. `Glibc.strtoulRun` is
  `strtoul`'s full conversion. The glibc files they follow are in [`libc-sources/glibc-2.41`](libc-sources/glibc-2.41)
  (LGPL 2.1 or later, as their headers say).
- `Def_Libc_Realloc`: `realloc` and `strdup`, over the allocator of `Def_Libc_Malloc`; `Def_Libc_Common`:
  readable bytes, C strings, `errno` set.
- `Def_Libc_Strings`: `memcmp`, `memchr`, `strlen`, `strcmp`, `stpcpy` and `wcslen`, whose arguments may
  overlap. [`LibcTests/strings`](LibcTests/strings) tests them on glibc and musl, x86-64 and arm64.
- `Def_Libc_ExplicitBzero`: `explicit_bzero`. `Def_Link_LinkOk`: link sanity for a placed library.
  `Def_UserSpace_Addr`: memory a contract owns lies below `2^48`, as in any AArch64 Linux process.

Checked by execution: [`LibcTests/strtoul`](LibcTests/strtoul) compares `Glibc.strtoulRun` with
glibc's `strtoul` on 2,954 strings and bases (value, `errno`, `*endptr`): no mismatches. The README
there says how to rerun it.
[`LibcTests/pthread_malloc`](LibcTests/pthread_malloc) and [`LibcTests/realloc`](LibcTests/realloc) check the
claims of `Def_Libc_Malloc`, `Def_Libc_Pthread` and `Def_Libc_Realloc` on glibc and musl: no failures.

## Later upstream versions

Published bundles are frozen, so a later upstream revision cannot replace these. It goes up
under a new prefix beside this one, and missions pin the version they import. The Lean namespace
stays upstream's `Arm64` in every version, so one development imports one version only.

### v0.80.0 (`Def_Arm64v080_*`, published 2026-12-11)

Upstream commit [`72cffaef`](https://github.com/google-deepmind/code-verification/tree/72cffaef/arm64-semantics/Arm64/Trusted)
(2026-12-09) moved the program logic (separation logic, Hoare triples, the placed-object layer) out of
`Arm64.Trusted` into untrusted libraries. What stays trusted is the ISA, the Linux process model and
whole-ELF statements: `ElfRunsTo`, `ElfCorrect`, and the effect-trace specifications
`ElfConstantTime` and `ElfSyscallEquiv` (`Process/Effects.lean`, over the traces of `Linux/Effects.lean`).
So the trusted part is smaller: 46 modules, against 56 before.

```
git -C code-verification checkout 72cffaef
python3 tools/make_bundles.py code-verification/arm64-semantics Definitions 72cffaef Arm64v080
python3 tools/check_bundles.py code-verification/arm64-semantics Definitions Arm64v080
python3 tools/compare_consts.py code-verification/arm64-semantics/Arm64 Arm64v080
```

- The same five changes as above, and no others (`check_bundles.py`: 46 of 46).
- They build on prove2.me's Lean `v4.33.1` unchanged, although upstream uses `v4.35.0`.
- A private dry run under throwaway names (`tools/dryrun_publish.py Arm64v080 72cffaef`) published all 46;
  the public bundles were published standalone on 2026-12-11 (`Def_Arm64v080_Process_Effects` is
  [`0a70f7ca`](https://prove2.me/theorems/0a70f7ca-e17d-5b9f-a510-b5b34f284b43)).
- `compare_consts.py` across the two Lean versions: of 5,153 constants on both sides, 5,083 are
  identical. Every type is identical. The 70 differing values, and the 36 constants on only one side,
  are compiler-generated (`noConfusion`, `toCtorIdx`, auxiliary instance lemmas), except seven
  definitions. In five of those, `==` on `Int` or `Fin` elaborates through `Std`'s order-package
  `BEq` in v4.35.0 and through `instBEqOfDecidableEq` in v4.33.1; both are decidable equality. In
  the other two, only a binder name differs.
- AdvSIMD scalar shift-by-immediate, which the first set lacked and AES-GCM's standard kernels
  need, decodes in this version: `shl d8, d8, #56` (`0x5f785508`) gives `simdShlScalar` (checked
  2026-12-10).
- The first mission on this version is
  [BoringSSL's ChaCha20-Poly1305 AEAD API runs in constant time on AArch64](https://prove2.me/missions/BoringSSL%27s%20ChaCha20-Poly1305%20AEAD%20API%20runs%20in%20constant%20time%20on%20AArch64)
  (live 2026-12-13), whose goal is upstream's trusted `ElfConstantTime` for a whole static ELF.

### v0.101.0 (`Def_Arm64v101_*`, published 2026-12-31)

Upstream commit [`f7d4b32a`](https://github.com/google-deepmind/code-verification/tree/f7d4b32a9cb7426ea5c939809674062520db28e9/asm-verify)
(2026-12-30). Upstream now shares the operating-system model between AArch64 and x86-64, so the definitions
come from three packages: `Arm64.Trusted` (the CPU), `AsmCore` (memory, ELF files, Linux) and the part of
`Specs.Dsl` that states contracts for functions of a whole ELF. The set is everything that `Specs.Dsl.Linux`
imports, except `Arm64.Trusted.Surface` (syntax, which prove2.me does not accept): 120 modules. Upstream's
constant-time contracts (`Specs.Dsl.Ct`) are not included, because they import a module of macros.

| upstream | bundle |
|---|---|
| `Arm64.Trusted.X.Y` | `Def_Arm64v101_X_Y` |
| `AsmCore.X.Y` | `Def_Arm64v101_AsmCore_X_Y` |
| `Specs.Dsl.X` | `Def_Arm64v101_Specs_X` |

```
git -C code-verification checkout f7d4b32a9cb7426ea5c939809674062520db28e9
python3 tools/make_bundles_v101.py code-verification/asm-verify Definitions f7d4b32a
python3 tools/make_bundles_v101.py code-verification/asm-verify Definitions f7d4b32a --check
python3 tools/compare_consts_v101.py UPSTREAM_PROJECT code-verification/asm-verify
```

- Changes: the import lines (renamed; imports of the syntax layer removed; `meta import` made plain), the notice
  after the license header, and interpolated strings written out as the terms they stand for. `--check` finds no other difference from upstream.
- They build on prove2.me's Lean `v4.33.1` unchanged, although upstream uses `v4.37.0`.
- `compare_consts_v101.py` across the two Lean versions: of 14,167 constants on both sides, 13,653 are
  identical. All 191 constants on only one side, and all 17 whose types differ, are compiler-generated.
  Of the 514 whose values differ, 212 are compiler-generated. In 279 more the only difference is a binder name or
  which instance `==` elaborates through (`Std`'s order-package instance or `instBEqOfDecidableEq`; `instBEqOption`
  or `Option.instBEq`). The remaining 23, which the script lists, were read one by one up to their first difference: 21 are
  derived `Decidable`, `BEq` or `Repr` instances, or an equation lemma, that the two versions generate differently,
  and `MtExitThreadStep` and `MtFutexStep` cite a different proof that `==` on `Nat` is lawful.
- A private dry run under throwaway names (`tools/dryrun_publish.py Arm64v101 f7d4b32a`) published all 120;
  the public bundles were published standalone on 2026-12-31 (`Def_Arm64v101_Specs_Linux`, which imports the rest, is
  [`47a108f8`](https://prove2.me/theorems/47a108f8-b418-5065-b4ef-8c455b5ef3e8)).

## License

Apache License 2.0. Upstream's `LICENSE` is included unchanged. Every file keeps upstream's
copyright header (Google LLC) and carries the modification notice that section 4(b) of the
license requires.
Files new for prove2.me are under the same license. The glibc excerpts in `libc-sources/` keep
glibc's own license, the GNU LGPL 2.1 or later, stated in each file's header.
