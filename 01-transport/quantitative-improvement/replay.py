"""Offline verification. Source files and accompanying logs remain read-only by default."""
from pathlib import Path
import argparse,sys,os,hashlib,re,tempfile,subprocess

root=Path(__file__).resolve().parent
parser=argparse.ArgumentParser()
parser.add_argument("--lean",action="store_true",help="use Lean 4.19 with Mathlib in LEAN_PATH")
parser.add_argument("--paper",action="store_true",help="rebuild PDF in memory")
parser.add_argument("--record",action="store_true",help="write fresh evidence into logs/")
arg=parser.parse_args()
if not __debug__: raise RuntimeError("Python assertions must be enabled")
env=dict(os.environ,PYTHONUTF8="1",PYTHONDONTWRITEBYTECODE="1")
env.pop("PYTHONOPTIMIZE",None)

def run(cmd,cwd=root):
    r=subprocess.run(cmd,cwd=cwd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                     env=env,text=True,encoding="utf-8")
    if r.returncode:
        print(r.stdout)
        raise SystemExit(r.returncode)
    return r.stdout

def record(name,s):
    print(name,s,sep="\n",end="")
    if arg.record:
        (root/"logs").mkdir(exist_ok=True)
        (root/"logs"/(name+".txt")).write_text(s,encoding="utf-8",newline="\n")
    elif (root/"logs"/(name+".txt")).is_file():
        if s!=(root/"logs"/(name+".txt")).read_text(encoding="utf-8"):
            if name in ("reference","parameters","cores","law"):
                raise RuntimeError("check output differs from snapshot")
            print("tool output differs from frozen log; compare versions or font environment")

def check_lean(module,count):
    src=(root/"proof"/(module+".lean")).read_text(encoding="utf-8")
    assert not re.search(r"\b(admit|axiom|unsafe|sorry|sorryAx|native_decide|implemented_by)\b",src)
    names=[module+"."+n for n in re.findall(r"^theorem (\w+)",src,re.M)]
    assert len(names)==count
    lean=os.environ.get("LEAN","lean")
    v=run([lean,"--version"])
    with tempfile.TemporaryDirectory() as wd:
        path=Path(wd)/(module+".lean")
        path.write_text(src+"".join("\n#print axioms "+n for n in names)+"\n",encoding="utf-8",newline="\n")
        out=run([lean,"-j2","-DwarningAsError=true",path.name],wd)
    used=re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",out)
    assert [s for s,t in used]==names
    for s,t in used:
        assert not set(t.replace(","," ").split())-{"Classical.choice","Quot.sound","propext"}
    record("lean-"+module,v+"source "+hashlib.sha256(src.encode()).hexdigest()+"\n"+out+"PASS "+str(len(names))+" theorem declarations\n")

if (root/"sha256.json").is_file():
    import json
    manifest=json.loads((root/"sha256.json").read_text(encoding="utf-8"))
    for filename,digest in manifest.items():
        obj=(root/filename).resolve()
        assert obj.is_relative_to(root) and hashlib.sha256(obj.read_bytes()).hexdigest()==digest,filename
    print("SHA256 manifest verified",len(manifest),"files")
for name in ("reference","parameters","cores","law"):
    record(name,run([sys.executable,"-B","checks/"+name+".py"]))
if arg.lean:
    check_lean("Priced",14)
    # Signed packing and the construction of the probability law are also checked on finite instances.
if arg.paper:
    record("paper",run([sys.executable,"-B","paper/build.py"]))
print("requested checks passed")
