"""Cross-run the author's cover with a different subdivision and binary64 successor."""
from pathlib import Path
import tempfile, sys, os, subprocess, shutil
base=Path(__file__).resolve().parent
src=base.parent/'临界下限'
tmp=base/'tmp'
tmp.mkdir(exist_ok=True)
if not __debug__:raise SystemExit('Remove -O.')
os.environ.update(TEMP='.',TMP='.',TMPDIR='.')
def run(command,folder):
    subprocess.run(command,cwd=folder,check=True)
def change(s,old,new):
    assert s.count(old)==1
    return s.replace(old,new)
with tempfile.TemporaryDirectory(dir=tmp) as td:
    path=Path(td)
    header=(src/'real.hpp').read_text(encoding='utf-8')
    header=change(header,'''    if(x==0)return std::numeric_limits<double>::denorm_min();
    uint64_t u=std::bit_cast<uint64_t>(x);
    return std::bit_cast<double>(x>0?u+1:u-1);''',
    '''    return std::nextafter(x,std::numeric_limits<double>::infinity());''')
    (path/'real.hpp').write_text(header,encoding='utf-8')
    cpp=(src/'cover.cpp').read_text(encoding='utf-8')
    cpp=change(cpp,'I E(-4.75,2.25),T(-.75,40);','I E(-4.875,2.375),T(-.875,41);')
    cpp=change(cpp,'if(e.width()>t.width())','if(e.width()>1.0625*t.width())')
    (path/'cover.cpp').write_text(cpp,encoding='utf-8')
    compiler=shutil.which('g++')
    run([compiler,'--version'],path)
    exe=path/('audit.exe' if os.name=='nt' else 'audit')
    run([compiler,'-std=c++20','-save-temps=obj','-O3','-ffp-contract=off','-fno-fast-math','cover.cpp','-o',exe.name],path)
    run([exe,'slabs.txt','suffix.txt'],src)
print('PASS: modified outer cover with std::nextafter, enlarged rectangle and alternate split order.')


