"""Optional structural PDF checks. Requires PyMuPDF. No network access."""
from pathlib import Path
import fitz,hashlib
p=Path(__file__).resolve().parents[1]/"paper"
pdf=p/"odd.pdf"
doc=fitz.open(pdf)
assert len(doc)==12 and not doc.metadata["author"]
fonts=set(); uris=set()
for page in doc:
    text=page.get_text()
    assert len(text)>1200 and "??" not in text and "\ufffd" not in text
    assert text.rstrip().endswith(str(page.number+1))
    words=page.get_text("words")
    assert all(x>=0 and y>=0 and a<=page.rect.width and b<=page.rect.height for x,y,a,b,*_ in words)
    for font in page.get_fonts():
        assert doc.extract_font(font[0])[-1]
        fonts.add(font[0])
    for link in page.get_links():
        if link.get("uri"):uris.add(link["uri"])
    print(f"page {page.number+1:02d} text length {len(text):4d} bounds OK")
assert len(uris)==7 and all(x.startswith(("https://doi.org/","https://github.com/")) for x in uris)
assert len(doc.get_toc())==11
print("embedded fonts",len(fonts),"bookmarks",len(doc.get_toc()),"distinct external links",len(uris))
for f in (p/"odd.tex",pdf):
    print(f.name,hashlib.sha256(f.read_bytes()).hexdigest())
print("PASS structural checks")

