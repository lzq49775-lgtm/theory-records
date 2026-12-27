"""Rebuild all checks in a fresh interpreter per stage, using only Python's standard library."""
from pathlib import Path
import sys
import subprocess
from hashlib import sha256

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    here=Path(__file__).resolve().parent
    old=here.parent/'联合边界复核'
    print(sys.version.splitlines()[0])
    for p in [old/'rational.py',old/'lower.py',*sorted(here.glob('*.py'))]:
        print('SHA256', ('upstream/' if p.parent==old else '')+p.name,sha256(p.read_bytes()).hexdigest())
    for stage in ('exterior','local','diagnostics'):
        data=subprocess.check_output([sys.executable,'-B','-X','utf8',stage+'.py'],cwd=here,encoding='utf-8')
        assert data.strip().endswith('PASS')
        print('\n'+stage+'.py\n'+data.strip())
    print('ALL CHECKS PASSED')
