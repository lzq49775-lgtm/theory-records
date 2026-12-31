"""Lean 4.19.0. Rebuild project modules from pinned sources, keeping Mathlib read-only."""
from pathlib import Path
import os, re, sys, subprocess as sp, hashlib, time, tempfile, argparse
HERE=Path(__file__).resolve().parent
ROOT=next((p for p in HERE.parents if (p/'公开发布_20261227/theory-records/08-rectification/core/NetworkLimit.lean').is_file()),Path.cwd())
cli=argparse.ArgumentParser()
cli.add_argument("--base",type=Path,default=ROOT/"公开发布_20261227/theory-records")
cli.add_argument("--packages",type=Path,default=ROOT/".lake/packages")
cli.add_argument("--lean",default=str(Path(os.environ.get("LOCALAPPDATA",""))/"HeatLean419/lean-4.19.0-windows/bin/lean.exe"))
cli.add_argument("--dev",action="store_true",help="reuse local development outputs")
cli.add_argument("modules",nargs="*",default=["DualAudit"])
args=cli.parse_args()
sys.stdout.reconfigure(encoding="utf-8",line_buffering=True)
BASE=args.base.resolve()
chapter=BASE/"08-rectification"
rev="583dacc6e8848dacb10fdeb5f1a47c3d7dd364b9"
if (BASE/".git").exists():
    got=sp.check_output(["git","-C",str(BASE),"rev-parse","HEAD"],text=True).strip()
    if got!=rev: raise SystemExit("Unexpected revision "+got)
    sp.run(["git","-C",str(BASE),"diff","--exit-code",rev,"--","08-rectification"],check=True,stdout=sp.DEVNULL)
dirs=[HERE,chapter/"core",chapter/"three-bands",chapter/"three-bands/review"]
pkgs=sorted(p.resolve() for p in args.packages.glob("*/.lake/build/lib/lean") if p.is_dir())
exe=args.lean
start=time.monotonic()
seen={}
def build(mod):
    if mod in seen:return seen[mod]
    candidates=[p/(mod+".lean") for p in dirs if (p/(mod+".lean")).exists()]
    if len(candidates)!=1:raise SystemExit(f"{mod}: expected one source")
    src=candidates[0]
    code=src.read_text(encoding="utf-8-sig")
    if re.search(r"\b(sorry|admit|native_decide|axiom|unsafe)\b",code):raise SystemExit("forbidden token "+mod)
    deps=re.findall(r"^import (\w+)\b",code,re.M)
    stamps=[build(dep) for dep in deps if dep!="Mathlib"]
    out=folder/(mod+".olean")
    digest=hashlib.sha256(src.read_bytes()).hexdigest()
    if not args.dev or not out.exists() or max([src.stat().st_mtime_ns]+stamps)>out.stat().st_mtime_ns or mod=="DualAudit":
        print(f"{len(seen)+1:02} {mod} {digest}")
        job=sp.run([exe,"-j2","-o",str(out),src.name],cwd=src.parent,env=env,stdout=sp.PIPE,stderr=sp.STDOUT,encoding="utf8",errors="replace")
        if job.stdout: print(job.stdout.rstrip())
        if job.returncode or "declaration uses 'sorry'" in job.stdout:raise SystemExit("FAIL "+mod)
        if mod=="DualAudit":
            expected=re.findall(r"^#print axioms (\S+)",code,re.M)
            found=re.findall(r"'([^'\n]+)' depends on axioms:\s*\[([^\]]+)\]",job.stdout)
            if not expected or sorted(expected)!=sorted(x for x,_ in found):raise SystemExit("missing audit")
            for name,group in found:
                if set(s.strip() for s in group.split(","))-{"propext","Quot.sound","Classical.choice"}:raise SystemExit("unexpected axiom in "+name)
            print("axiom checks:",len(found))
    seen[mod]=out.stat().st_mtime_ns
    return seen[mod]
with tempfile.TemporaryDirectory(prefix="dual-replay-") as tmp:
    folder=HERE.parent/"build" if args.dev else Path(tmp)
    folder.mkdir(exist_ok=True)
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[folder]+pkgs)))
    version=sp.check_output([exe,"--version"],env=env,cwd=HERE,encoding="utf8").strip()
    if not re.search(r"version 4\.19\.0\b",version): raise SystemExit(version)
    print(version,rev, "incremental" if args.dev else "fresh")
    for name in args.modules:build(name)
    print(f"PASS {len(seen)} modules, {time.monotonic()-start:.2f} s")
