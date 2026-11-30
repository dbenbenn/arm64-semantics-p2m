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
never the reverse. Every group was compared instruction by instruction with qemu-user 10.2.4 and
Unicorn 2.1.4 (`v2-work/difftest`, about 400,000 cases): no value mismatches, and gating agrees with
QEMU's CPU models. `V2Proofs/Transfer.lean` proves that a v1 `subroutine_ok` holds on v2 for a CPU
reporting every bit.

## Later upstream versions

Published bundles are frozen, so a later upstream revision cannot replace these. It would go
up under a new prefix, such as `Arm64v2_…`, beside this one. Missions pin the version they
import.

## License

Apache License 2.0. Upstream's `LICENSE` is included unchanged. Every file keeps upstream's
copyright header (Google LLC) and carries the modification notice that section 4(b) of the
license requires.
