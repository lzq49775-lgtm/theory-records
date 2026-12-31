"""Build the supplement from a fixed source timestamp. Use --output DIR to keep a copy."""
import argparse
from pathlib import Path
import hashlib
import re
import typst
import fitz

parser=argparse.ArgumentParser()
parser.add_argument("--output",type=Path)
arg=parser.parse_args()
src=Path(__file__).resolve().with_name("main.typ")
# A function argument may otherwise be swallowed by an adjacent Typst
# subscript. A bare closing chevron can also become a fraction numerator.
text=src.read_text(encoding="utf-8")
assert not re.search(r"[A-Za-z]+_[a-z]\(|chevron\.r\s*/",text)
data,notes=typst.compile_with_warnings(str(src),timestamp=1798675200)
if notes: raise RuntimeError(notes)
pdf=fitz.open(stream=data,filetype="pdf")
assert len(pdf)==19 and not pdf.metadata.get("author")
urls=set()
for p in pdf:
    body=[b for b in p.get_text("blocks") if b[1]>50 and b[3]<795]
    assert body and len(p.get_text())>1300 and "\ufffd" not in p.get_text()
    for x,y,u,v,*rest in body:
        assert 52<x<u<543 and 54<y<v<782,(p.number+1,x,y,u,v)
    urls.update(e["uri"] for e in p.get_links() if "uri" in e)
assert len(urls)==7 and all(s.startswith("https://") for s in urls)
print("python typst",typst.__version__,"PyMuPDF",fitz.__version__)
print("source",hashlib.sha256(src.read_bytes()).hexdigest())
print("pdf",hashlib.sha256(data).hexdigest())
print("pages",len(pdf),"external links",len(urls),"warnings",len(notes))
if arg.output is not None:
    arg.output.mkdir(parents=True,exist_ok=True)
    (arg.output/"PFCTS-S4.1.pdf").write_bytes(data)
print("PASS")
