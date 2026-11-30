#!/bin/sh
# usage: dis.sh mattr out
L=/nix/store/vravw6d9gh8vmbmmfs5qbgq4nqrmi2y5-llvm-21.1.8/bin
S=/tmp/claude-1001/-home-claude-claude/bac52559-1e3d-5ae2-9576-02202c64a897/scratchpad
$L/llvm-objdump -d --no-show-raw-insn --mattr="$1" $S/all.o 2>/dev/null | awk -F'\t' '/^ +[0-9a-f]+:/{m=$2; o=$3; sub(/ +$/,"",o); print m " " o}' > "$2"
