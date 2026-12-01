#!/usr/bin/env python3
"""The harness is v2-work/difftest/difftest.py (one harness, with the `sail` backend; merged
2026-12-01). This shim keeps `python3 difftest.py ...` and `import difftest` working from this
directory, so runall.sh, cmp2.py, sm4_sbox.py and selfcheck_fp.py run unchanged. The results in
results/ were produced by this directory's own copy before the merge (git history: 7a85e05)."""
import importlib.util
import os
import sys

_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'difftest', 'difftest.py')
_spec = importlib.util.spec_from_file_location('difftest', _path)
_mod = importlib.util.module_from_spec(_spec)
sys.modules['difftest'] = _mod
_spec.loader.exec_module(_mod)

if __name__ == '__main__':
    _mod.main()
