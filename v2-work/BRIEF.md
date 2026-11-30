# Brief for agents building semantics v2 (2026-11-30)

Read first: `DESIGN-v2.md`, `coverage/REPORT.md`, and the v2 core in `Definitions/`:
`Def_Arm64V2_Cpu.lean` (CPU = Linux `AT_HWCAP`/`AT_HWCAP2`/`MIDR_EL1`, `Hwcap.*` bit names),
`Def_Arm64V2_Ext.lean` (the `Ext` interface: `Instr`, `decode`, `reqs`, `exec`),
`Def_Arm64V2_BaseReqs.lean` (capability table for v1's instructions; `fpsimd`),
`Def_Arm64V2_Semantics.lean` (v2 decode = v1's `Arm64.decode` first, then the extension; gating; `Step`).
v1's syntax, decoder and evaluator: `Definitions/Def_Arm64_ISA_{Syntax,Decode,Eval,Float,State}.lean`
(namespace `Arm64`). Reuse v1's helpers (`getSimdLane`, `setSimdLane`, `mapSimdLanes`, `aslSat`,
`evalSimdImmShiftNonZeroExt`, the `Float` module, `State.readVReg`/`writeVReg`-style accessors, ...)
rather than re-implementing.

## Rules for every file you write

- These are prove2.me **definition bundles**: the platform rejects `macro`/`syntax`/`elab`/`notation`
  declarations, the token `extern` anywhere in code, interpolated strings (`s!"…"`; write
  `toString "…" ++ toString x`), `import Mathlib`, `partial`/`unsafe`/`implemented_by`, and `sorry`.
  Header and layout as in `Def_Arm64V2_Cpu.lean` (`module`, `public import`, `@[expose] public section`,
  `namespace Arm64.V2`).
- **Semantics follow the Arm ARM** (DDI 0487, the ASL pseudocode of each instruction). Cite the
  section or instruction name in a comment per case. Match v1's conventions: scalar and 64-bit vector
  results zero the upper bits of the destination; `FPCR` is pinned to 0 (round to nearest even, no
  flush-to-zero, default NaN off); `FPSR` cumulative flags (`QC`, IEEE flags) updated as v1 does for the
  vector forms; anything you cannot model exactly ends the run with `.Exception "…"` (fail closed),
  never with a guess.
- **Decode only words v1's `Arm64.decode` rejects** (v2 never asks the extension about others, but keep
  the decoder honest: test that it returns `none` on v1-decodable words of the same class, or document
  the overlap). Cover whole ARM encoding classes where the extra cost is small, not just the mnemonics
  seen in the corpus; reserved or UNALLOCATED encodings decode to `none`.
- **`reqs`**: the Linux capability bits (`Hwcap.*`) without which the instruction is UNDEFINED. Every
  SIMD&FP instruction needs `fpsimd`; add `FPHP`/`ASIMDHP` for half-precision arithmetic, `ASIMDRDM`
  (SQRDMLAH/SQRDMLSH), `ASIMDDP` (SDOT/UDOT), `ASIMDFHM` (FMLAL/FMLSL), `I8MM`, `BF16`, `SM3`, `SM4`,
  as the Arm ARM's decode says (`IsFeatureImplemented(FEAT_…)`). When unsure, require more (it can only
  make v2 fault where hardware would not), and say so in your report.
- **Executable**: everything must evaluate with `#eval` (differential tests against Unicorn run it).
- Touch only the files your task names. Do **not** edit shared files (`Def_Arm64V2_Cpu/Ext/Semantics/
  BaseReqs`, `lakefile.toml` unless told) and do **not** commit; the coordinating session commits. If a
  shared file needs a change, say so in your report.
- Build with `lake build Definitions.<Module>` from the repo root (the `lake` on PATH is the lean-cap
  wrapper; it queues when the machine is busy, which is normal).
- Search with `rg`, never `grep -r`.
- Corpus words: `coverage/work/undecodable.hex` (one hex word per line) and `coverage/work/words.tsv`
  (word, mnemonic, operands example, count, libraries); `/nix/store/vravw6d9gh8vmbmmfs5qbgq4nqrmi2y5-llvm-21.1.8/bin/llvm-objdump` (LLVM 21) is available for
  disassembling single words (`--mattr=+all`).
