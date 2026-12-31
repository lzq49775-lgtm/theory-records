"""Read-only verification of the mathematical checks and optional builds."""
from pathlib import Path
import argparse,sys,os,hashlib,re,tempfile,subprocess

root=Path(__file__).resolve().parent
parser=argparse.ArgumentParser()
parser.add_argument("--lean",action="store_true",help="use Lean 4.19 with Mathlib in LEAN_PATH")
parser.add_argument("--paper",action="store_true",help="rebuild the English article in memory")
parser.add_argument("--guide",action="store_true",help="rebuild the one-page Chinese guide")
# Expected SHA-256 of each Python check on UTF-8 output with LF endings.
expected={
    "boundaries":"5be1be6f0478af0a0e368c016527b2295d23b8c9f7af177b989f94a24820ae0b",
    "cores":"6a3d1755370b463308b39ca0bb13378ebdbe705b1b1d31c55f4b6b98b3c48e63",
    "hits":"55a5fe09c7565032c7d586d946fa92d84fbf57c06919bf94ae1641b72462c4aa",
    "law":"dc8fbf2c0d34ba4c71327d14a2a30e4bac364ef6904574980788581a7fc6c192",
    "parameters":"b666171d2c4054da9f8d0ceb7e70c8d725bb3cb028f32cac8cf1910f695221cb",
    "recover":"ec377514f232d42f13661b02401d365494bb42adb031de62da58a95762d50d9b",
    "reference":"e2408aef5ba57f62f4453e2e0f593c2532c6a60ef19785b7a8e5a25b230fc349",
    "charges":"d891885c2a91ca1c9555e57cd4042fbb17237bd10ddeeeba5bf214f5f95ba8c1",
}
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
    if name in expected and hashlib.sha256(s.encode("utf-8")).hexdigest()!=expected[name]:
        raise RuntimeError("check output differs from reference: "+name)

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
for name in expected:
    record(name,run([sys.executable,"-B","checks/"+name+".py"]))
if arg.lean:
    check_lean("Priced",14)
    # Signed packing and the construction of the probability law are also checked on finite instances.
if arg.paper:
    record("paper",run([sys.executable,"-B","paper/build.py"]))
if arg.guide:
    record("guide",run([sys.executable,"-B","paper/build.py","--guide"]))
print("requested checks passed")
