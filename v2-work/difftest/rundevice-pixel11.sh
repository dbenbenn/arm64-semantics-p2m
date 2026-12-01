#!/bin/sh
# Pixel 11 (Android 17, Linux 6.12) over adb on the tailnet: the v2 suite and the v1 base suite, once
# per core type: cpus 0-5 = Arm part 0xd8b, cpu 6 = Arm part 0xd8c. The unpinned v2 run of 2026-12-01
# is results/device-*.
cd "$(dirname "$0")"
export ADB_SERIAL=${ADB_SERIAL:?set ADB_SERIAL to the adb address of the phone}
for c in d8b:3f d8c:40; do
  n=${c%%:*}; m=${c#*:}
  DEVICE_CPUS=$m NAME=pixel11-$n ./rundevice.sh
  DEVICE_CPUS=$m NAME=pixel11-$n ./rundevice-base.sh
done
