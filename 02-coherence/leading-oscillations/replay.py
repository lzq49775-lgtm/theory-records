"""Recheck the original mathematical certificates. Does not write files or access the network."""
from pathlib import Path
import sys,subprocess,os
import argparse
parser=argparse.ArgumentParser()
parser.add_argument('--audit',action='store_true',help='include optional numerical assembly checks with NumPy')
args=parser.parse_args()
here=Path(__file__).resolve().parent
checks=['trace','tilt','coefficients','geometry','verify','integer','witness','controls']
if args.audit: checks.append('audit')
env=os.environ.copy()
for k in ['OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS']:env[k]='1'
for name in checks:
    print('---',name+'.py',flush=True)
    subprocess.run([sys.executable,'-B','-X','utf8',str(here/'proof'/(name+'.py'))],env=env,check=True)
print('PASS all requested checks')
