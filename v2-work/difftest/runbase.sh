#!/bin/sh
# v1's general-purpose (base) instruction set against qemu-user 10.2.4 and Unicorn 2.1.4: one run per
# class (base-* spaces of difftest.py), then the configuration runs (PAC keys on, DC ZVA block size).
# Reports results/base-*.txt (+ .json counts, .log stderr). See RESULTS-base.md.
# The qemu CPU is neoverse-n2 with pauth=off: DCZID_EL0.BS = 4 (v1 pins 64-byte DC ZVA blocks;
# `max` has 512) and no pointer authentication (v1 models the PAC hints as NOPs).
cd "$(dirname "$0")"
MON=~/.claude/skills/monitor/section.py
i=0
run() { out=$1; shift; i=$((i+1))
  python3 $MON set v1-base-difftest --phase "qemu runs=$((i-1))/11:running:$out" >/dev/null 2>&1
  python3 difftest.py run --pac off --cpu neoverse-n2 --reduce 8 --out results/base-$out.txt "$@" > /dev/null 2> results/base-$out.log; }
run dpimm --space base-dpimm -n ${N_DPIMM:-30000} --seed 101
run dpreg --space base-dpreg -n ${N_DPREG:-80000} --seed 102
run branch --space base-branch -n ${N_BRANCH:-40000} --seed 103
run pcrel --space base-pcrel -n ${N_PCREL:-20000} --seed 111
run ldst --space base-ldst -n ${N_LDST:-80000} --seed 104
run fp --space base-fp -n ${N_FP:-30000} --seed 105
run fp-fpvals --space base-fp --vmode fp -n ${N_FP:-30000} --seed 106
run sys --space base-sys -n ${N_SYS:-20000} --seed 107
# configuration runs: the PAC hints with the keys enabled (Linux's default; qemu max has FEAT_PAuth
# and FEAT_FPAC), DC ZVA / DCZID_EL0 on `max` (512-byte blocks), all of base on the qemu `max` CPU
run pac-on --space base-sys --pac os --cpu max -n 4000 --seed 108 \
  --mnemonics paciasp,autiasp,pacibsp,autibsp,paciaz,autiaz,pacibz,autibz,pacia1716,autia1716,pacib1716,autib1716,xpaclri,pacm,bti,hint,nop
run dczva-max --space base-sys --cpu max,pauth=off -n 2000 --seed 109 --mnemonics dc,mrs
run all-max --space base --cpu max,pauth=off -n ${N_ALL:-40000} --seed 110
python3 $MON set v1-base-difftest --phase "qemu runs=11/11:done:all qemu/Unicorn runs finished" >/dev/null 2>&1
