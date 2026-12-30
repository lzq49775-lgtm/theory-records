"""Offline replay in a fresh private subtree of this directory."""
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib,os,shutil,subprocess,sys
HOME=Path(__file__).resolve().parent
FILES=['geom.py','matrices.py','transverse.py','paired.cpp','exterior.cpp',
       '../DominanceLower/verify.py','../TenState/interval.hpp']
def run():
    with TemporaryDirectory(prefix='replay_',dir=HOME) as d:
        wd=Path(d)/'ElevenGap'
        wd.mkdir()
        for file in FILES:
            path=(wd/file).resolve()
            path.relative_to(Path(d).resolve())
            path.parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(HOME/file,path)
            print(file,hashlib.sha256(path.read_bytes()).hexdigest())
        env=dict(os.environ,TMP=str(wd),TEMP=str(wd),TMPDIR=str(wd))
        def command(args):
            q=subprocess.run(args,cwd=wd,env=env,capture_output=True)
            if q.stderr:print(q.stderr.decode('utf8','replace'),file=sys.stderr)
            q.check_returncode()
            return q.stdout.decode('utf8').replace('\r\n','\n').strip()
        print('Python',sys.version.split()[0])
        print(command(['g++','--version']).splitlines()[0],flush=True)
        for file in FILES[:3]:
            print(command([sys.executable,'-B','-X','utf8',file]),flush=True)
        def normalized(p):
            return p.read_bytes().replace(b'\r\n',b'\n')
        if normalized(wd/'params.txt')!=normalized(HOME/'params.txt'):
            raise RuntimeError('matrix parameters changed')
        print('params.txt',hashlib.sha256(normalized(wd/'params.txt')).hexdigest(),flush=True)
        for name in ('paired','exterior'):
            out=name+('.exe' if os.name=='nt' else '')
            command(['g++','-std=c++17','-O3','-Wall','-Wextra','-ftrapv','-save-temps=obj',
                     name+'.cpp','-o',out])
            result=command([str(wd/out)])
            if 'PASS' not in result:raise RuntimeError(result)
            print(result,flush=True)
    print('PASS 11-state interval certificate for 1.29 <= rho <= 1.35')
if __name__=='__main__':run()
