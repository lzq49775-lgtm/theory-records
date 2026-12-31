"""Recompute the complete S4 certificate with no graph search or network access."""
from pathlib import Path
import subprocess
import sys

root=Path(__file__).resolve().parent
for script in ("rational.py","sector.py","verify.py","audit.py","controls.py"):
    print("==",script,"==",flush=True)
    subprocess.run([sys.executable,"-B","-X","utf8",script],cwd=root,check=True)
print("PASS S4")
