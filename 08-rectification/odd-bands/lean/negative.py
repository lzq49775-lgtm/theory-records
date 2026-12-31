"""Optional sensitivity checks on copies. Run replay.py --dev first."""
from pathlib import Path
import argparse,os,tempfile,subprocess as sp,re,sys
sys.stdout.reconfigure(encoding="utf8")
HERE=Path(__file__).resolve().parent
ROOT=next((p for p in HERE.parents if (p/".lake/packages/mathlib").is_dir()),Path.cwd())
cli=argparse.ArgumentParser()
cli.add_argument("--packages",type=Path,default=ROOT/".lake/packages")
cli.add_argument("--lean",default=str(Path(os.environ.get("LOCALAPPDATA",""))/"HeatLean419/lean-4.19.0-windows/bin/lean.exe"))
args=cli.parse_args()
build=HERE.parent/"build"
if not (build/"OddTree.olean").is_file():raise SystemExit("first run lean/replay.py --dev")
libs=[build]+sorted(p.resolve() for p in args.packages.glob("*/.lake/build/lib/lean") if p.is_dir())
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,libs)))
cases=[
    ("OddPort","flip e.m,e.w","e.m,e.w","retain the original label on reflection"),
    ("OddChain","(H n) (1-2*a+2*U)","(H n) (1-2*a+U)","count the forward bypass once"),
    ("OddOverlap","(hu : c≤1/2)","(hu : c≤3/4)","weaken the seam hypothesis")]
with tempfile.TemporaryDirectory(prefix="odd-negative-") as tmp:
    path=Path(tmp)/"Changed.lean"
    for mod,src,dst,description in cases:
        body=(HERE/(mod+".lean")).read_text(encoding="utf8")
        if body.count(src)!=1: raise SystemExit("ambiguous edit "+mod)
        for tag,test in [("original",body),("mutant",body.replace(src,dst))]:
            path.write_text(test,encoding="utf-8")
            r=sp.run([args.lean,"-j2",path.name],env=env,cwd=tmp,stdout=sp.PIPE,stderr=sp.STDOUT,encoding="utf-8",errors="replace")
            if tag=="original" and r.returncode:raise SystemExit("original failed "+mod)
            if tag=="mutant":
                msg=re.search(r"Changed\.lean:(\d+):\d+: error: ([^\n]+)",r.stdout)
                if not r.returncode or not msg or int(msg[1])<3 or "unknown module" in r.stdout:raise SystemExit("unexpected check "+mod)
                print(f"{mod}: original accepted, mutant rejected at line {msg[1]} ({description})")
print("PASS three controlled source edits. Rejection tests proof sensitivity, not negation of a theorem.")
