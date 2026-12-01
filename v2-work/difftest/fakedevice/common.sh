# Shared by the fake adb/ssh/scp: a "device" is a directory (FAKEDEV_ROOT, default /tmp/fakedev)
# whose files stand for the device's filesystem; commands run under qemu-aarch64 with
# FAKEDEV_CPU (default cortex-a72). Device paths are mapped by prefixing the root.
QEMU=${QEMU:-/nix/store/72yvgbzqvh99gd35nclwckvbgr7fcb8j-qemu-user-10.2.4/bin/qemu-aarch64}
ROOT=${FAKEDEV_ROOT:-/tmp/fakedev}
CPU=${FAKEDEV_CPU:-cortex-a72}
mkdir -p "$ROOT"
devrun() {   # devrun PATH ARGS...: run a device binary (or chmod)
  cmd=$1; shift
  case "$cmd" in
    chmod) chmod "$1" "$ROOT$2" ;;
    *) exec "$QEMU" -cpu "$CPU" "$ROOT$cmd" "$@" ;;
  esac
}
