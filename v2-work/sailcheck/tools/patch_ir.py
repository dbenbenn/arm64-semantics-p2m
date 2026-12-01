#!/usr/bin/env python3
"""Rewrite the Sail-ARM v9.4 Isla IR so AdvSIMD V registers are concrete under Isla.

Sail-ARM keeps the SIMD&FP registers in `_Z : vector(32, bits(2048))` (SVE Z registers).
Isla holds concrete bitvectors of at most 129 bits, so every V register value becomes an SMT
term and every FP operation on it is symbolic (the real-number FP primitives then fail).

This replaces the bodies of the two accessors the AdvSIMD/FP instructions use, V_read and
V_set (v8_base.sail 22336 and 7404), by reads and writes of a new register
`isla_V : vector(32, bits(128))`:

    V_read(n, width)        = isla_V[n][width-1 .. 0]
    V_set(n, width, value)  : isla_V[n] = ZeroExtend(value, 128)

This is exact for what the harness observes (V<n> = Z<n>[127:0]): with SVE disabled at EL0
(CPACR_EL1.ZEN = 0, so vlen = 128) the original V_set writes ZeroExtend(value, 128) to
bits 127:0 in both branches of ConstrainUnpredictableBool(Unpredictable_SVEZEROUPPER), and
differs only in Z bits above 127, which do not exist for AArch64 AdvSIMD. Nothing else in the
model reads `_Z` on the paths these instructions take (Z_read/Z_set are SVE-only).

It also makes isla_footprint run the model's top-level decode (SEE retry), and records ASL
EndOfInstruction() in a register `isla_eoi`; see below.

usage: patch_ir.py IN.ir OUT.ir
"""
import re
import sys

src, dst = sys.argv[1], sys.argv[2]
s = open(src).read()

V_READ = '''fn zV_read(zn, zwidth) {
  zq1 : %vec(%bv128);
  zq1 = zisla_V;
  zq2 : %bv128;
  zq2 = zisla_vacc128(zq1, zn);
  zq3 : %i;
  zq3 = zz5i64zDzKz5i(zwidth);
  zq4 : %i;
  zq4 = zz5i64zDzKz5i(1);
  zq5 : %i;
  zq5 = zsub_atom(zq3, zq4);
  zq6 : %i;
  zq6 = zz5i64zDzKz5i(0);
  zq7 : %bv;
  zq7 = zq2;
  zq8 : %bv;
  zq8 = zsubrange_bits(zq7, zq5, zq6);
  return = zq8;
  end;
}'''

V_SET = '''fn zV_set(zn, zwidth, zvalue_name) {
  zq0 : %i;
  zq0 = zz5i64zDzKz5i(128);
  zq1 : %bv;
  zq1 = zsail_zzero_extend(zvalue_name, zq0);
  zq2 : %bv128;
  zq2 = zq1;
  zq3 : %vec(%bv128);
  zq3 = zisla_V;
  zq4 : %vec(%bv128);
  zq4 = zisla_vupd128(zq3, zn, zq2);
  zisla_V = zq4;
  return = ();
  end;
}'''

DECLS = '''register zisla_V : %fvec(32, %bv128)

register zisla_eoi : %bool

val zisla_vacc128 = "vector_access" : (%vec(%bv128), %i) ->  %bv128

val zisla_vupd128 = "vector_update" : (%vec(%bv128), %i, %bv128) ->  %vec(%bv128)

'''

def replace_fn(s, name, body):
    m = re.search(r'^fn %s\(.*?^}' % re.escape(name), s, flags=re.S | re.M)
    assert m, name
    return s[:m.start()] + body + s[m.end():]

# isla_footprint_common decodes with __DecodeA64 inside a catch-all, so an ASL `SEE` (Sail's
# Error_See, thrown to make the top level retry the decode past the clause it tried) ends
# the instruction as if UNDEFINED. Use the model's own top level, __DecodeExecute
# (fetch.sail): it retries on SEE, and ExecuteA64 turns UNDEFINED into the architectural
# Undefined exception (taken to EL1, as data aborts already are).
old = 'zz42 = z__DecodeA64(zz41, zopcode)'
m = re.search(r'^fn zisla_footprint_common\(.*?^}', s, flags=re.S | re.M)
body = m.group(0)
assert body.count(old) == 1
s = s[:m.start()] + body.replace(old, 'zz42 = z__DecodeExecute(z__A64, zopcode)') + s[m.end():]
# ASL EndOfInstruction() ends an instruction early without an exception (a hint whose feature is
# not implemented, such as PSB CSYNC, then executes as a NOP). Sail throws Error_ExceptionTaken
# for it, which isla_footprint's catch-all cannot tell apart from other exceptions: record it in
# a new register `isla_eoi` that the runner resets to false and reads back.
old_eoi = '''fn zEndOfInstruction(zgsz3139) {
'''
assert s.count(old_eoi) == 1
s = s.replace(old_eoi, old_eoi + '''  zisla_eoi = true;
''')
s = replace_fn(s, 'zV_read', V_READ)
s = replace_fn(s, 'zV_set', V_SET)
i = s.index('register z_Z : ')
s = s[:i] + DECLS + s[i:]
open(dst, 'w').write(s)
print('patched', dst)
