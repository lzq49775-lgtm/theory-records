"""Rebuild the local proof in a fresh directory with Lean 4.19."""
import os, sys, re, argparse, shutil, tempfile, subprocess, time, hashlib
from pathlib import Path

ROOT = Path(__file__).resolve().parent
cli = argparse.ArgumentParser(description=__doc__)
cli.add_argument("--base", type=Path, default=ROOT.parent/"DiodeBounds")
cli.add_argument("--packages", type=Path)
cli.add_argument("--lean", default=shutil.which("lean"))
args = cli.parse_args()
base = args.base.resolve()
packages = args.packages or next((p/".lake"/"packages" for p in [base,base.parent] if (p/".lake"/"packages"/"mathlib").is_dir()),None)
if not args.lean or packages is None:
    raise SystemExit("Supply --lean and --packages (see README).")
exe = str(Path(args.lean).resolve()) if Path(args.lean).is_file() else args.lean
libs = sorted(d.resolve() for d in packages.glob("*/.lake/build/lib/lean") if d.is_dir())
if not any((d/"Mathlib"/"Data"/"Real"/"Basic.olean").is_file() for d in libs):
    raise SystemExit("Missing Mathlib cache")
folder = Path(tempfile.mkdtemp(prefix="three-",dir=ROOT))
env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,[folder]+libs)))
version = subprocess.check_output([exe,"--version"],env=env,cwd=ROOT,encoding="utf-8").strip()
if not re.search(r"version 4\.19\.0\b",version):
    raise SystemExit("Expected Lean 4.19.0")
print(version,flush=True)
print("Mathlib target v4.19.0 (c44e0c8ee63ca166450922a373c7409c5d26b00b)")
start = time.monotonic()
seen = set()
def build(mod):
    if mod in seen:
        return
    src = ROOT/(mod+".lean")
    if not src.is_file():
        src = base/src.name
    elif not (mod.startswith("Three") or mod == "AuditThree"):
        raise SystemExit("Refusing local shadow of "+mod)
    code = src.read_text(encoding="utf-8-sig")
    if re.search(r"\b(sorry|admit|native_decide|axiom|unsafe)\b",code):
        raise SystemExit("Forbidden token in "+mod)
    deps = re.findall(r"^import (\w+)\b",code,re.MULTILINE)
    for dep in deps:
        if dep != "Mathlib":
            build(dep)
    out = folder/(mod+".olean")
    seen.add(mod)
    print(f"{len(seen):02d} {mod} {hashlib.sha256(src.read_bytes()).hexdigest()}",flush=True)
    job = subprocess.run([exe,"-j2","-o",str(out),src.name],cwd=src.parent,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding="utf-8",errors="replace")
    if job.stdout:
        print(job.stdout.rstrip(),flush=True)
    if job.returncode or "declaration uses 'sorry'" in job.stdout:
        raise SystemExit("Lean rejected "+mod)
    if mod == "AuditThree":
        expected = re.findall(r"^#print axioms (\S+)",code,re.MULTILINE)
        found = re.findall(r"'([^'\n]+)' depends on axioms:\s*\[([^\]]+)\]",job.stdout)
        empty = re.findall(r"'([^'\n]+)' does not depend on any axioms",job.stdout)
        if not expected or sorted(expected)!=sorted([n for n,_ in found]+empty):
            raise SystemExit("Incomplete audit")
        for name,group in found:
            if set(s.strip() for s in group.split(","))-{"propext","Quot.sound","Classical.choice"}:
                raise SystemExit("Unexpected dependency of "+name)
        print(f"Audit OK ({len(expected)} declarations)")
if hasattr(sys.stdout,"reconfigure"):
    sys.stdout.reconfigure(encoding="utf-8")
try:
    build("AuditThree")
    print(f"PASS {len(seen)} modules in {time.monotonic()-start:.1f} s")
finally:
    shutil.rmtree(folder)
