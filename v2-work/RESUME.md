# Semantics v2: state (2026-11-30)

Plan: ../DESIGN-v2.md. Decisions (dbenbenn 2026-11-30): four instruction groups (AdvSIMD scalar, by-element,
single-lane ld/st, SM3/SM4), CPU feature gating as designed, and an AES-GCM "every CPU" mission (all dispatch
paths + OPENSSL_cpuid_setup) on v2.

Done (commit 1cbce57):
- `Definitions/Def_Arm64V2_Cpu.lean` (Cpu = hwcap/hwcap2/midr, Linux 6.12 bit names), `_Ext` (Ext interface,
  append, Extends), `_BaseReqs` (FIRST CUT, being audited), `_Semantics` (decode, gating, MIDR emulation, Step),
  `_Hoare` (judgments over V2.Step).
- `V2Proofs/Transfer.lean`: subroutine_ok_of_v1(_full), subroutine_ok_mono (extension and CPU), extends lemmas.
  Axioms: propext, Classical.choice, Quot.sound.

In progress (background agents, started 2026-11-30 ~17:10 CET; brief in BRIEF.md):
- groups: Def_Arm64V2_SimdScalar, _SimdElem, _SimdLane, _CryptoSm (+ V2Tests/<Group>.lean)
- differential test harness vs Unicorn 2.1.4 / qemu-user 10.2.4: v2-work/difftest/
- baseReqs audit (LLVM feature oracle): v2-work/BaseReqs.proposed.lean
- mission D inventory: ~/claude/aes-gcm-openssl-aarch64-allcpu (local git)

Next: combine the groups into `Def_Arm64V2_Isa.lean` (`isa := simdScalar.append simdElem ...`), apply the audited
baseReqs, run the full differential suite, then the dry run of the new bundles on prove2.me (private probe prefix).
