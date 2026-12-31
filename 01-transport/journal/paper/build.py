"""In-memory PDF build and checks. Use --output DIR for a copy of the selected PDF."""
from pathlib import Path
import argparse,hashlib,re,typst,fitz

parser=argparse.ArgumentParser()
parser.add_argument("--guide",action="store_true")
parser.add_argument("--output",type=Path)
arg=parser.parse_args()
if not __debug__:raise RuntimeError("enable Python assertions")
folder=Path(__file__).resolve().parent
source=folder/("guide-zh.typ" if arg.guide else "main.typ")
target="guide-zh.pdf" if arg.guide else "PFCT-S.pdf"
text=source.read_text(encoding="utf-8")
assert not re.search(r"[A-Za-z]+_[a-zA-Z]\(|chevron\.r\s*/",text)
title=re.search(r'^#let title\s*=\s*"([^"]+)"',text).group(1)
pdf,warnings=typst.compile_with_warnings(str(source),timestamp=1798675200)
if warnings:raise RuntimeError([w.diagnostic for w in warnings])
doc=fitz.open(stream=pdf,filetype="pdf")
assert len(doc)==(1 if arg.guide else 24)
assert not doc.metadata.get("author") and doc.metadata["title"]==title
assert " ".join(title.split()) in " ".join(doc[0].get_text().split())
assert not doc.embfile_count()
urls=set()
for p in doc:
    t=p.get_text()
    assert len(t)>(820 if arg.guide else 1600) and "\ufffd" not in t
    for x,y,u,v,*_ in p.get_text("blocks"):
        if not arg.guide and (v<53 or y>788): continue
        assert 55<x<u<544 and 51<y<v<789,(p.number+1,x,y,u,v)
    for link in p.get_links():
        assert "file" not in link
        if "uri" in link:urls.add(link["uri"])
assert len(urls)==(0 if arg.guide else 15) and all(t.startswith("https://") for t in urls)
print("python typst",typst.__version__,"PyMuPDF",fitz.__version__)
print("title",title)
print("source",hashlib.sha256(source.read_bytes()).hexdigest())
print("pdf",hashlib.sha256(pdf).hexdigest())
print("pages",len(doc),"external links",len(urls),"warnings",len(warnings))
if arg.output is not None:
    arg.output.mkdir(parents=True,exist_ok=True)
    (arg.output/target).write_bytes(pdf)
print("PASS")
