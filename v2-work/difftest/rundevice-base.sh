#!/bin/sh
# v1's base instruction set natively on a real AArch64 device: the runs of runbase.sh with the
# device as the oracle (no emulator). Transport:
#   adb:  ADB_SERIAL=100.x.y.z:PORT ./rundevice-base.sh              (Android phone; NAME defaults to device)
#   ssh:  DEVICE_SSH=pi@raspberrypi NAME=pi ./rundevice-base.sh       (Linux board; runner copied to /tmp)
# Reports results/$NAME-base-*.txt (+ .json, .log). v2 is gated by the device's own AT_HWCAP/AT_HWCAP2
# and runs with its MIDR_EL1. --pac off disables the PAC keys with PR_PAC_SET_ENABLED_KEYS (the
# configuration v1 models); the pac-on run keeps the kernel's default keys.
# Before the first run, check the device: python3 difftest.py one --backends device --base 8b020020
cd "$(dirname "$0")"
NAME=${NAME:-device}
N=${N:-20000}
MON=~/.claude/skills/monitor/section.py
i=0
run() { out=$1; shift; i=$((i+1))
  python3 $MON set $NAME-base-difftest --title "v1 base ISA on real hardware: $NAME" --state running --phase "Runs=$((i-1))/11:running:$out" >/dev/null 2>&1
  python3 difftest.py run --backends device --reduce 8 --out results/$NAME-base-$out.txt "$@" > /dev/null 2> results/$NAME-base-$out.log
  python3 $MON set $NAME-base-difftest --note "last: $out: $(grep -m1 '^## device' results/$NAME-base-$out.txt)" >/dev/null 2>&1; }
run dpimm --space base-dpimm --pac off -n $N --seed 101
run dpreg --space base-dpreg --pac off -n $((N * 2)) --seed 102
run branch --space base-branch --pac off -n $N --seed 103
run pcrel --space base-pcrel --pac off -n $N --seed 111
run ldst --space base-ldst --pac off -n $((N * 2)) --seed 104
run fp --space base-fp --pac off -n $N --seed 105
run fp-fpvals --space base-fp --vmode fp --pac off -n $N --seed 106
run sys --space base-sys --pac off -n $N --seed 107
# real hardware checks SP alignment (SCTLR_EL1.SA0), which qemu-user does not
run ldst-spmisalign --space base-ldst --sp-misalign 0.3 --pac off -n 4000 --seed 208 \
  --mnemonics ldr,str,ldp,stp,ldrb,strb,ldur,stur,ldxr,stxr,ldar,stlr,ldadd,cas,swp,ldapr,ldnp,stnp
# the PAC hints with the kernel's default keys (on a CPU with FEAT_PAuth they are not NOPs)
run pac-on --space base-sys --pac os -n 4000 --seed 108 \
  --mnemonics paciasp,autiasp,pacibsp,autibsp,paciaz,autiaz,pacibz,autibz,pacia1716,autia1716,pacib1716,autib1716,xpaclri,pacm,bti,hint,nop
run all --space base --pac off -n $((N * 2)) --seed 110
python3 $MON set $NAME-base-difftest --title "v1 base ISA on real hardware: $NAME" --state done --phase "Runs=11/11:done" >/dev/null 2>&1
