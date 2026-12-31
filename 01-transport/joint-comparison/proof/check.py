"""Verify Transfer and Global together. Set LEAN_PATH for Mathlib 4.19.0."""
from pathlib import Path
import sys, os, subprocess, tempfile, re, hashlib
here=Path(__file__).resolve().parent
imports={}
names=[]
body=''
for file,ns in [('Transfer.lean','Transfer'),('Global.lean','GlobalCost')]:
    data=(here/file).read_text(encoding='utf-8')
    for entry in re.findall(r'^import .+$',data,re.M): imports[entry]=None
    names.extend(ns+'.'+n for n in re.findall(r'^theorem (\w+)',data,re.M))
    body+='\nsection\n'+re.sub(r'^import .+$','',data,flags=re.M)+'\nend\n'
src='\n'.join(imports)+body
if not names or re.search(r'\b(admit|axiom|unsafe|sorry|sorryAx|native_decide|implemented_by)\b',src):
    raise ValueError('source audit')
lean=os.environ.get('LEAN','lean')
print(subprocess.check_output([lean,'--version'],text=True).strip())
print('Merged LF source SHA256',hashlib.sha256(src.encode()).hexdigest())
with tempfile.TemporaryDirectory() as d:
    p=Path(d)/'Transfer.lean'
    p.write_text(src+''.join('\n#print axioms '+n for n in names)+'\n',encoding='utf-8')
    proc=subprocess.run([lean,'-j2','-DwarningAsError=true',p.name],cwd=d,stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,text=True,encoding='utf-8')
    print(proc.stdout,end='')
    proc.check_returncode()
    report=re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",proc.stdout)
    if [n for n,_ in report]!=names: raise ValueError(report)
    for n,data in report:
        if set(data.replace(',',' ').split())-{'propext','Classical.choice','Quot.sound'}:
            raise ValueError(n)
print('PASS',len(names),'declarations')
