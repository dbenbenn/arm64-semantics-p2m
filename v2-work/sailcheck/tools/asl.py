#!/usr/bin/env python3
"""Print ASL from Arm's machine-readable A64 spec (ISA_A64_xml_A_profile-2026-09).

  asl.py insn frecpe_advsimd        decode + execute pseudocode of an instruction file
  asl.py fn FPRecipEstimate ...     shared pseudocode functions (by last path component)
  asl.py grep REGEX                 names of shared functions whose text matches
"""
import html
import os
import re
import sys
import xml.etree.ElementTree as ET

D = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'dl', 'x', 'ISA_A64_xml_A_profile-2026-09')


def text(el):
    return html.unescape(''.join(el.itertext()))


def ps_blocks(path):
    root = ET.parse(path).getroot()
    for ps in root.iter('ps'):
        for pt in ps.iter('pstext'):
            yield ps.get('name'), pt.get('section'), text(pt)


def main():
    cmd = sys.argv[1]
    if cmd == 'insn':
        for f in sys.argv[2:]:
            seen = set()
            for name, sec, t in ps_blocks(os.path.join(D, f + '.xml')):
                if (sec, t) in seen:
                    continue
                seen.add((sec, t))
                print('== %s.xml  %s  [%s]' % (f, name, sec))
                print(t)
                print()
    elif cmd == 'fn':
        want = set(sys.argv[2:])
        for name, sec, t in ps_blocks(os.path.join(D, 'shared_pseudocode.xml')):
            if name.split('/')[-1] in want:
                print('== shared_pseudocode.xml  %s' % name)
                print(t)
                print()
    elif cmd == 'grep':
        rx = re.compile(sys.argv[2])
        for name, sec, t in ps_blocks(os.path.join(D, 'shared_pseudocode.xml')):
            if rx.search(t):
                print(name)


main()
