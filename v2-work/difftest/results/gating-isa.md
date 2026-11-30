# Feature gating: qemu-user 10.2.4 CPU models vs AT_HWCAP vs v2

## AT_HWCAP / AT_HWCAP2 per model (read in the guest with getauxval)

- **a64fx**: HWCAP 0000000000415ffb HWCAP2 0000000000000000
  - HWCAP: FP ASIMD AES PMULL SHA1 SHA2 CRC32 ATOMICS FPHP ASIMDHP CPUID ASIMDRDM FCMA DCPOP SVE
  - HWCAP2: (none)
- **cortex-a35**: HWCAP 00000000000008fb HWCAP2 0000000000000000
  - HWCAP: FP ASIMD AES PMULL SHA1 SHA2 CRC32 CPUID
  - HWCAP2: (none)
- **cortex-a53**: HWCAP 00000000000008fb HWCAP2 0000000000000000
  - HWCAP: FP ASIMD AES PMULL SHA1 SHA2 CRC32 CPUID
  - HWCAP2: (none)
- **cortex-a55**: HWCAP 0000000000119ffb HWCAP2 0000000000000000
  - HWCAP: FP ASIMD AES PMULL SHA1 SHA2 CRC32 ATOMICS FPHP ASIMDHP CPUID ASIMDRDM LRCPC DCPOP ASIMDDP
  - HWCAP2: (none)
- **cortex-a57**: HWCAP 00000000000008fb HWCAP2 0000000000000000
  - HWCAP: FP ASIMD AES PMULL SHA1 SHA2 CRC32 CPUID
  - HWCAP2: (none)
- **cortex-a710**: HWCAP 00000000effffffb HWCAP2 00000000000673ff
  - HWCAP: FP ASIMD AES PMULL SHA1 SHA2 CRC32 ATOMICS FPHP ASIMDHP CPUID ASIMDRDM JSCVT FCMA LRCPC DCPOP SHA3 SM3 SM4 ASIMDDP SHA512 SVE ASIMDFHM DIT USCAT ILRCPC FLAGM SB PACA PACG
  - HWCAP2: DCPODP SVE2 SVEAES SVEPMULL SVEBITPERM SVESHA3 SVESM4 FLAGM2 FRINT SVEI8MM SVEBF16 I8MM BF16 BTI MTE
- **cortex-a72**: HWCAP 00000000000008fb HWCAP2 0000000000000000
  - HWCAP: FP ASIMD AES PMULL SHA1 SHA2 CRC32 CPUID
  - HWCAP2: (none)
- **cortex-a76**: HWCAP 0000000000119ffb HWCAP2 0000000000000000
  - HWCAP: FP ASIMD AES PMULL SHA1 SHA2 CRC32 ATOMICS FPHP ASIMDHP CPUID ASIMDRDM LRCPC DCPOP ASIMDDP
  - HWCAP2: (none)
- **cortex-a78ae**: HWCAP 000000000e119ffb HWCAP2 0000000000000000
  - HWCAP: FP ASIMD AES PMULL SHA1 SHA2 CRC32 ATOMICS FPHP ASIMDHP CPUID ASIMDRDM LRCPC DCPOP ASIMDDP USCAT ILRCPC FLAGM
  - HWCAP2: (none)
- **max**: HWCAP 00000001effffffb HWCAP2 0000bff47fc77fff
  - HWCAP: FP ASIMD AES PMULL SHA1 SHA2 CRC32 ATOMICS FPHP ASIMDHP CPUID ASIMDRDM JSCVT FCMA LRCPC DCPOP SHA3 SM3 SM4 ASIMDDP SHA512 SVE ASIMDFHM DIT USCAT ILRCPC FLAGM SB PACA PACG GCS
  - HWCAP2: DCPODP SVE2 SVEAES SVEPMULL SVEBITPERM SVESHA3 SVESM4 FLAGM2 FRINT SVEI8MM SVEF32MM SVEF64MM SVEBF16 I8MM BF16 RNG BTI MTE MTE3 SME SME_I16I64 SME_F64F64 SME_I8I32 SME_F16F32 SME_B16F32 SME_F32F32 SME_FA64 CSSC SVE2P1 SME2 SME2P1 SME_I16I32 SME_BI32I32 SME_B16B16 SME_F16F16 MOPS HBC SVE_B16B16 LSE128
- **neoverse-n1**: HWCAP 0000000000119ffb HWCAP2 0000000000000000
  - HWCAP: FP ASIMD AES PMULL SHA1 SHA2 CRC32 ATOMICS FPHP ASIMDHP CPUID ASIMDRDM LRCPC DCPOP ASIMDDP
  - HWCAP2: (none)
- **neoverse-n2**: HWCAP 00000000effffffb HWCAP2 00000000000773ff
  - HWCAP: FP ASIMD AES PMULL SHA1 SHA2 CRC32 ATOMICS FPHP ASIMDHP CPUID ASIMDRDM JSCVT FCMA LRCPC DCPOP SHA3 SM3 SM4 ASIMDDP SHA512 SVE ASIMDFHM DIT USCAT ILRCPC FLAGM SB PACA PACG
  - HWCAP2: DCPODP SVE2 SVEAES SVEPMULL SVEBITPERM SVESHA3 SVESM4 FLAGM2 FRINT SVEI8MM SVEBF16 I8MM BF16 RNG BTI MTE
- **neoverse-v1**: HWCAP 00000000cffffffb HWCAP2 0000000000013201
  - HWCAP: FP ASIMD AES PMULL SHA1 SHA2 CRC32 ATOMICS FPHP ASIMDHP CPUID ASIMDRDM JSCVT FCMA LRCPC DCPOP SHA3 SM3 SM4 ASIMDDP SHA512 SVE ASIMDFHM DIT USCAT ILRCPC FLAGM PACA PACG
  - HWCAP2: DCPODP SVEI8MM SVEBF16 I8MM RNG

## SIGILL per word and model

Cell: `ILL` = qemu raised SIGILL, `ok` = executed (or another signal: shown). `!` marks a disagreement with the HWCAP bit (expected SIGILL iff the bit is clear). After `/`: v2 on a CPU with that model's HWCAP bits (`ILL` = `sigill`, `ok` = executed, `exc` = another Exception, i.e. v2 fails closed, `-` = v2 does not decode the word); `!` = v2 executes where qemu raises SIGILL or the reverse.

| word | instruction | needs | a64fx | cortex-a35 | cortex-a53 | cortex-a55 | cortex-a57 | cortex-a710 | cortex-a72 | cortex-a76 | cortex-a78ae | max | neoverse-n1 | neoverse-n2 | neoverse-v1 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 0e22e020 | pmull v0.8h, v1.8b, v2.8b (base AdvSIMD) | - | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok |
| 4e284820 | aese v0.16b, v1.16b | AES | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok |
| 4e286820 | aesmc v0.16b, v1.16b | AES | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok |
| 0ee2e020 | pmull v0.1q, v1.1d, v2.1d | PMULL | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok |
| 5e280820 | sha1h s0, s1 | SHA1 | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok |
| 5e020020 | sha1c q0, s1, v2.4s | SHA1 | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok |
| 5e024020 | sha256h q0, q1, v2.4s | SHA2 | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok |
| 5e282820 | sha256su0 v0.4s, v1.4s | SHA2 | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok |
| 1ac24020 | crc32b w0, w1, w2 | CRC32 | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok |
| 9ac25c20 | crc32cx w0, w1, x2 | CRC32 | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok |
| f8200041 | ldadd x0, x1, [x2] | ATOMICS | ok/ok | ILL/ILL | ILL/ILL | ok/ok | ILL/ILL | ok/ok | ILL/ILL | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok |
| c8a07c41 | cas x0, x1, [x2] | ATOMICS | ok/ok | ILL/ILL | ILL/ILL | ok/ok | ILL/ILL | ok/ok | ILL/ILL | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok |
| f8208041 | swp x0, x1, [x2] | ATOMICS | ok/ok | ILL/ILL | ILL/ILL | ok/ok | ILL/ILL | ok/ok | ILL/ILL | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok |
| 1ee22820 | fadd h0, h1, h2 | FPHP | ok/exc | ILL/ILL | ILL/ILL | ok/exc | ILL/ILL | ok/exc | ILL/ILL | ok/exc | ok/exc | ok/exc | ok/exc | ok/exc | ok/exc |
| 4e421420 | fadd v0.8h, v1.8h, v2.8h | ASIMDHP | ok/- | ILL/- | ILL/- | ok/- | ILL/- | ok/- | ILL/- | ok/- | ok/- | ok/- | ok/- | ok/- | ok/- |
| 6e828420 | sqrdmlah v0.4s, v1.4s, v2.4s | ASIMDRDM | ok/- | ILL/- | ILL/- | ok/- | ILL/- | ok/- | ILL/- | ok/- | ok/- | ok/- | ok/- | ok/- | ok/- |
| 4f029020 | fmul v0.8h, v1.8h, v2.h[0] (v2 simdElem) | ASIMDHP | ok/ok | ILL/ILL | ILL/ILL | ok/ok | ILL/ILL | ok/ok | ILL/ILL | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok |
| 5f029020 | fmul h0, h1, v2.h[0] (v2 simdElem) | ASIMDHP | ok/ok | ILL/ILL | ILL/ILL | ok/ok | ILL/ILL | ok/ok | ILL/ILL | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok |
| 6f82d020 | sqrdmlah v0.4s, v1.4s, v2.s[0] (v2 simdElem) | ASIMDRDM | ok/ok | ILL/ILL | ILL/ILL | ok/ok | ILL/ILL | ok/ok | ILL/ILL | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok |
| 4f82e020 | sdot v0.4s, v1.16b, v2.4b[0] (v2 simdElem) | ASIMDDP | ILL/ILL | ILL/ILL | ILL/ILL | ok/ok | ILL/ILL | ok/ok | ILL/ILL | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok |
| 0d600040 | ld2 { v0.b, v1.b }[0], [x2] (v2 simdLane) | - | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok |
| 1e7e0020 | fjcvtzs w0, d1 | JSCVT | ILL/ILL | ILL/ILL | ILL/ILL | ILL/ILL | ILL/ILL | ok/exc | ILL/ILL | ILL/ILL | ILL/ILL | ok/exc | ILL/ILL | ok/exc | ok/exc |
| 6e82c420 | fcmla v0.4s, v1.4s, v2.4s, #0 | FCMA | ok/- | ILL/- | ILL/- | ILL/- | ILL/- | ok/- | ILL/- | ILL/- | ILL/- | ok/- | ILL/- | ok/- | ok/- |
| f8bfc040 | ldapr x0, [x2] | LRCPC | ILL/ILL | ILL/ILL | ILL/ILL | ok/ok | ILL/ILL | ok/ok | ILL/ILL | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok | ok/ok |
| ce020420 | eor3 v0.16b, v1.16b, v2.16b, v1.16b | SHA3 | ILL/ILL | ILL/ILL | ILL/ILL | ILL/ILL | ILL/ILL | ok/ok | ILL/ILL | ILL/ILL | ILL/ILL | ok/ok | ILL/ILL | ok/ok | ok/ok |
| ce220420 | bcax v0.16b, v1.16b, v2.16b, v1.16b | SHA3 | ILL/ILL | ILL/ILL | ILL/ILL | ILL/ILL | ILL/ILL | ok/ok | ILL/ILL | ILL/ILL | ILL/ILL | ok/ok | ILL/ILL | ok/ok | ok/ok |
| ce628c20 | rax1 v0.2d, v1.2d, v2.2d | SHA3 | ILL/ILL | ILL/ILL | ILL/ILL | ILL/ILL | ILL/ILL | ok/ok | ILL/ILL | ILL/ILL | ILL/ILL | ok/ok | ILL/ILL | ok/ok | ok/ok |
| ce820420 | xar v0.2d, v1.2d, v2.2d, #1 | SHA3 | ILL/ILL | ILL/ILL | ILL/ILL | ILL/ILL | ILL/ILL | ok/ok | ILL/ILL | ILL/ILL | ILL/ILL | ok/ok | ILL/ILL | ok/ok | ok/ok |
| ce420c20 | sm3ss1 v0.4s, v1.4s, v2.4s, v3.4s | SM3 | ILL/ILL | ILL/ILL | ILL/ILL | ILL/ILL | ILL/ILL | ok/ok | ILL/ILL | ILL/ILL | ILL/ILL | ok/ok | ILL/ILL | ok/ok | ok/ok |
| ce428020 | sm3tt1a v0.4s, v1.4s, v2.s[0] | SM3 | ILL/ILL | ILL/ILL | ILL/ILL | ILL/ILL | ILL/ILL | ok/ok | ILL/ILL | ILL/ILL | ILL/ILL | ok/ok | ILL/ILL | ok/ok | ok/ok |
| ce62c020 | sm3partw1 v0.4s, v1.4s, v2.4s | SM3 | ILL/ILL | ILL/ILL | ILL/ILL | ILL/ILL | ILL/ILL | ok/ok | ILL/ILL | ILL/ILL | ILL/ILL | ok/ok | ILL/ILL | ok/ok | ok/ok |
| cec08420 | sm4e v0.4s, v1.4s | SM4 | ILL/ILL | ILL/ILL | ILL/ILL | ILL/ILL | ILL/ILL | ok/ok | ILL/ILL | ILL/ILL | ILL/ILL | ok/ok | ILL/ILL | ok/ok | ok/ok |
| ce62c820 | sm4ekey v0.4s, v1.4s, v2.4s | SM4 | ILL/ILL | ILL/ILL | ILL/ILL | ILL/ILL | ILL/ILL | ok/ok | ILL/ILL | ILL/ILL | ILL/ILL | ok/ok | ILL/ILL | ok/ok | ok/ok |
| 4e829420 | sdot v0.4s, v1.16b, v2.16b | ASIMDDP | ILL/- | ILL/- | ILL/- | ok/- | ILL/- | ok/- | ILL/- | ok/- | ok/- | ok/- | ok/- | ok/- | ok/- |
| ce628020 | sha512h q0, q1, v2.2d | SHA512 | ILL/ILL | ILL/ILL | ILL/ILL | ILL/ILL | ILL/ILL | ok/ok | ILL/ILL | ILL/ILL | ILL/ILL | ok/ok | ILL/ILL | ok/ok | ok/ok |
| cec08020 | sha512su0 v0.2d, v1.2d | SHA512 | ILL/ILL | ILL/ILL | ILL/ILL | ILL/ILL | ILL/ILL | ok/ok | ILL/ILL | ILL/ILL | ILL/ILL | ok/ok | ILL/ILL | ok/ok | ok/ok |
| 0e22ec20 | fmlal v0.2s, v1.2h, v2.2h | ASIMDFHM | ILL/ILL | ILL/ILL | ILL/ILL | ILL/ILL | ILL/ILL | ok/exc | ILL/ILL | ILL/ILL | ILL/ILL | ok/exc | ILL/ILL | ok/exc | ok/exc |
| 99400040 | ldapur x0, [x2] | ILRCPC | ILL/ILL | ILL/ILL | ILL/ILL | ILL/ILL | ILL/ILL | ok/ok | ILL/ILL | ILL/ILL | ok/ok | ok/ok | ILL/ILL | ok/ok | ok/ok |
| d500401f | cfinv | FLAGM | ILL/- | ILL/- | ILL/- | ILL/- | ILL/- | ok/- | ILL/- | ILL/- | ok/- | ok/- | ILL/- | ok/- | ok/- |
| d50330ff | sb | SB | ILL/- | ILL/- | ILL/- | ILL/- | ILL/- | ok/- | ILL/- | ILL/- | ILL/- | ok/- | ILL/- | ok/- | ILL/- |
| 2e21e820 | frint32x v0.2s, v1.2s | FRINT | ILL/ILL | ILL/ILL | ILL/ILL | ILL/ILL | ILL/ILL | ok/exc | ILL/ILL | ILL/ILL | ILL/ILL | ok/exc | ILL/ILL | ok/exc | ILL/ILL |
| 4e82a420 | smmla v0.4s, v1.16b, v2.16b | I8MM | ILL/- | ILL/- | ILL/- | ILL/- | ILL/- | ok/- | ILL/- | ILL/- | ILL/- | ok/- | ILL/- | ok/- | ok/- |
| 2e42fc20 | bfdot v0.2s, v1.4h, v2.4h | BF16 | ILL/- | ILL/- | ILL/- | ILL/- | ILL/- | ok/- | ILL/- | ILL/- | ILL/- | ok/- | ILL/- | ok/- | ILL/- |
| dac02020 | abs x0, x1 (CSSC) | CSSC | ILL/- | ILL/- | ILL/- | ILL/- | ILL/- | ILL/- | ILL/- | ILL/- | ILL/- | ok/- | ILL/- | ILL/- | ILL/- |

## Disagreements

None.

## v2 decodes but fails closed (Exception on every CPU; qemu SIGILLs or executes per HWCAP)

- 0e22ec20 fmlal v0.2s, v1.2h, v2.2h: v2 exc:unsupported_AdvSIMD:_simdThreeSame_vector-FP_FMLAL2/FMLSL2_(q=0_u=0_size=0_opcode=29)_—_vector_FP_not_mode
- 1e7e0020 fjcvtzs w0, d1: v2 exc:unsupported_FP/SIMD:_fmovGprVec_(sf=0_ftype=1_rmode=3_opcode=6)_—_FP16_or_architecturally_UNDEFINED_not_mo
- 1ee22820 fadd h0, h1, h2: v2 exc:unsupported_FP/SIMD:_fpDataProc2_(ftype=3_opcode=2)_—_FP16_or_architecturally_UNDEFINED_not_modeled_in_Arm
- 2e21e820 frint32x v0.2s, v1.2s: v2 exc:unsupported_AdvSIMD:_simdTwoRegMisc_vector-FP_FRINT32X_(q=0_u=1_size=0_opcode=30)_—_vector_FP_not_modeled_
