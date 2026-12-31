"""Optional PDF structural replay, requires PyMuPDF."""
from pathlib import Path
from hashlib import sha256
import fitz
if not __debug__: raise SystemExit("enable assertions")
base=Path(__file__).resolve().parents[1]/"paper"
pdf=base/"two.pdf"
doc=fitz.open(pdf)
assert not doc.metadata["author"] and len(doc)==9 and len(doc.get_toc())==8
urls=set()
fonts=set()
for p in doc:
    text=p.get_text()
    assert len(text)>1400 and "??" not in text and "\ufffd" not in text
    assert text.rstrip().endswith(str(p.number+1))
    assert all(min(x,y)>=0 and X<=p.rect.width and Y<=p.rect.height for x,y,X,Y,*rest in p.get_text("words"))
    for l in p.get_links():
        if l.get("uri"): urls.add(l["uri"])
    for f in p.get_fonts():
        assert doc.extract_font(f[0])[-1]
        fonts.add(f[0])
    print("page",p.number+1,"text length",len(text),"bounds OK")
assert len(urls)==2 and all(x.startswith(("https://github.com/","https://doi.org/")) for x in urls)
paths=doc[5].get_drawings()
assert any(d.get("color") and d["color"][1]>d["color"][0]+.2 for d in paths)
assert any(d.get("color") and d["color"][0]>d["color"][1]+.2 for d in paths)
print("embedded fonts",len(fonts),"distinct URLs",len(urls),"bookmarks",len(doc.get_toc()))
for f in (base/"two.tex",pdf):print(f.name,sha256(f.read_bytes()).hexdigest())
print("PASS PDF structure and both leaf routes")
