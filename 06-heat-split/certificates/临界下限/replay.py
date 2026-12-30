"""Run all critical-threshold checks. No source or result files are overwritten."""
from pathlib import Path
from tempfile import TemporaryDirectory
from shutil import which
import os
import subprocess
import sys

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parent


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    cxx = which("g++")
    if cxx is None:
        raise RuntimeError("A C++20 g++ compiler is needed on PATH.")
    for source in (ROOT.parent/"直线复核"/"path.py",ROOT/"central.py"):
        subprocess.run([sys.executable,"-B","-X","utf8",str(source)],cwd=ROOT,check=True)
    with TemporaryDirectory(prefix="heat-proof-") as tmp:
        exe = Path(tmp)/("check.exe" if os.name=="nt" else "check")
        subprocess.run([cxx,"-std=c++20","-O3","-ffp-contract=off","-fno-fast-math",
                        "cover.cpp","-o",str(exe)],cwd=ROOT,check=True)
        subprocess.run([str(exe),"slabs.txt","suffix.txt"],cwd=ROOT,check=True)
    print("PASS. Critical point and separation of the two switching regimes.")


if __name__=="__main__":
    main()
