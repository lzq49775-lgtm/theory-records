"""Rebuild with Python typst and PyMuPDF. Optional --render uses Poppler."""
from pathlib import Path
import sys, subprocess, hashlib, typst, fitz
root=Path(__file__).resolve().parent
pdf=root/'PFCTS.pdf'
source=root/'main.typ'
data,diagnostics=typst.compile_with_warnings(str(source),timestamp=1798675200)
if diagnostics: raise RuntimeError(diagnostics)
result=['source SHA256 '+hashlib.sha256(source.read_bytes()).hexdigest(),
        'typst-py '+typst.__version__+' PyMuPDF '+fitz.__version__,'warnings 0']
doc=fitz.open(stream=data,filetype='pdf')
assert len(doc)==16
destinations=set()
for i,p in enumerate(doc,1):
    blocks=[b for b in p.get_text('blocks') if b[1]>49 and b[3]<797]
    assert blocks and len(p.get_text())>900
    assert '\ufffd' not in p.get_text()
    for x,y,u,v,*rest in blocks:
        assert 46<x<=u<549 and 54<y<=v<777,(i,x,y,u,v)
    destinations.update(l['uri'] for l in p.get_links() if l.get('uri'))
    result.append('page %02d  body y %.1f..%.1f pt  characters %d'%(i,min(b[1] for b in blocks),max(b[3] for b in blocks),len(p.get_text())))
assert len(destinations)>=11 and all(x.startswith('https://') for x in destinations)
assert not doc.metadata.get('author')
result.extend(['unique https links '+str(len(destinations)),'PASS'])
pdf.write_bytes(data)
(root/'verification.txt').write_text('\n'.join(result)+'\n',encoding='utf-8',newline='\n')
if '--render' in sys.argv:
    (root/'preview').mkdir(exist_ok=True)
    subprocess.run(['pdftoppm','-png','-scale-to','930',str(pdf),str(root/'preview/p')],check=True)
print('\n'.join(result))
