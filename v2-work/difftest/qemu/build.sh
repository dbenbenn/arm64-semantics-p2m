#!/bin/sh
# Build the qemu-user runner (static aarch64-linux-musl).
set -e
cd "$(dirname "$0")"
ZIG=${ZIG:-/nix/store/p3jg4qds0w03309wkbp19yylmr3pmd5i-zig-0.16.0/bin/zig}
$ZIG cc -target aarch64-linux-musl -static -O2 -fno-stack-protector -o runner runner.c tramp.S
