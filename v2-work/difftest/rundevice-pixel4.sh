#!/bin/sh
# Pixel 4 (Snapdragon 855; GrapheneOS, Android 13, Linux 4.14) over USB adb: the v2 suite and the v1
# base suite, once per core type: cpus 0-3 = Kryo 485 Silver (MIDR part 0x805, Cortex-A55 derived),
# cpus 4-7 = Kryo 485 Gold (0x804, Cortex-A76 derived).
cd "$(dirname "$0")"
export ADB_SERIAL=${ADB_SERIAL:?set ADB_SERIAL to the serial number of the phone (adb devices)}
for c in silver:0f gold:f0; do
  n=${c%%:*}; m=${c#*:}
  DEVICE_CPUS=$m NAME=pixel4-$n ./rundevice.sh
  DEVICE_CPUS=$m NAME=pixel4-$n ./rundevice-base.sh
done
