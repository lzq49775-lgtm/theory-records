# SPDX-License-Identifier: BSD-3-Clause
"""Run all certificate checks in place. No files are written."""
from pathlib import Path
import runpy
import sys

def main():
    sys.dont_write_bytecode = True
    import flint
    if flint.__version__ != '0.9.0':
        print('Reference computation used python-flint 0.9.0')
    print('L1 | python-flint', flint.__version__, '| 18 states, r = 1')
    root = Path(__file__).resolve().parent / 'proof'
    for script in ('certify.py', 'radius.py', 'polynomial.py'):
        print('---', script)
        runpy.run_path(str(root / script), run_name='__main__')
    print('PASS L1 | local minimum above one | no state-count improvement')

if __name__ == '__main__':
    main()
