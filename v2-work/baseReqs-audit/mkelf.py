import struct, sys
code = open(sys.argv[1], 'rb').read()
base = 0x400000
codeoff = 0x1000
memsz = codeoff + ((len(code) + 0xfff) & ~0xfff) + 0xA00000
eh = struct.pack('<16sHHIQQQIHHHHHH', b'\x7fELF\x02\x01\x01' + b'\0' * 9, 2, 183, 1, base + codeoff, 64, 0, 0, 64, 56, 1, 0, 0, 0)
ph = struct.pack('<IIQQQQQQ', 1, 7, 0, base, base, codeoff + len(code), memsz, 0x1000)
img = eh + ph
img += b'\0' * (codeoff - len(img)) + code
open(sys.argv[2], 'wb').write(img)
