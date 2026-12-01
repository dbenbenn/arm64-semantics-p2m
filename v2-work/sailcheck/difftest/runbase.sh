#!/bin/sh
# v1's general-purpose (base) instruction set against Sail-ARM v9.4 (under Isla), qemu-user
# (neoverse-n2, pauth=off) as the third side. One run per class of the base-* spaces of
# ../../difftest/difftest.py; fewer cases than the qemu runs (Sail is slower), enough to draw every
# instruction form several times. Reports results/base-*.txt (+ .json, .log). See ../RESULTS.md.
cd "$(dirname "$0")"
MON=~/.claude/skills/monitor/section.py
i=0
run() { out=$1; shift; i=$((i+1))
  python3 $MON set v1-base-difftest --phase "Sail runs=$((i-1))/9:running:$out" >/dev/null 2>&1
  python3 difftest.py run --backends sail,qemu --pac off --cpu neoverse-n2 --reduce 6 --out results/base-$out.txt "$@" > /dev/null 2> results/base-$out.log; }
run dpimm --space base-dpimm -n ${N_DPIMM:-3000} --seed 201
run branch --space base-branch -n ${N_BRANCH:-4000} --seed 203
run pcrel --space base-pcrel -n ${N_PCREL:-3000} --seed 211
run sys --space base-sys -n ${N_SYS:-3000} --seed 207
run fp --space base-fp -n ${N_FP:-5000} --seed 205
run fp-fpvals --space base-fp --vmode fp -n ${N_FPV:-3000} --seed 206
run dpreg --space base-dpreg -n ${N_DPREG:-10000} --seed 202
run ldst --space base-ldst -n ${N_LDST:-6000} --seed 204
run ldst-spmisalign --space base-ldst --sp-misalign 0.3 -n ${N_SPM:-1500} --seed 208 \
  --mnemonics ldr,str,ldp,stp,ldrb,strb,ldur,stur,ldxr,stxr,ldar,stlr,ldadd,cas,swp,ldapr,ldnp,stnp
python3 $MON set v1-base-difftest --phase "Sail runs=8/9:done:all Sail runs finished" >/dev/null 2>&1
