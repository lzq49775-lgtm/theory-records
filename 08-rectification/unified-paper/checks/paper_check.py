"""Validate the source and the supplied (or rebuilt) article. Requires PyMuPDF."""
from pathlib import Path
import re
import sys
import fitz

if not __debug__:
    raise RuntimeError("run with assertions enabled")
root = Path(__file__).resolve().parents[1]
folder = root / "paper"
doc = fitz.open(sys.argv[1] if len(sys.argv) == 2 else folder/"article.pdf")
tex = (folder/"article.tex").read_text(encoding="utf-8")
assert len(doc) == 14 and not doc.metadata.get("author")
toc = doc.get_toc()
assert [o[2] for o in toc] == list(range(1, 11))+[10, 11, 12, 13, 13, 14]
assert all(chr(65533) not in title for _, title, _ in toc)
assert not any(k in tex for k in ("file://", "\\input{", "\\include{", "\\write18", "TODO"))
figs = re.findall(r"\\includegraphics\[[^\]]*\]\{([^}]+)\}", tex)
assert figs == ["bridge.pdf", "stage.pdf", "sequence.pdf"]
bib = re.findall(r"\\bibitem\{([^}]+)\}", tex)
cit = re.findall(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", tex)
eqs = re.findall(r"\\label\{([^}]+)\}", tex)
refs = set(re.findall(r"\\eqref\{([^}]+)\}", tex))
assert len(bib) == len(set(bib)) == 9 and set(bib) == set(cit)
assert len(eqs) == len(set(eqs)) == 11 and set(eqs)-refs == {"main"}
assert refs <= set(eqs)
urls = {f"https://doi.org/{x}" for x in re.findall(r"\\doi\{([^}]+)\}", tex)}
urls |= set(re.findall(r"\\href\{([^}]+)\}", tex.split(r"\begin{document}")[1]))
assert len(urls) == 10
internal, external, fontrefs = set(), set(), set()
for i, page in enumerate(doc, 1):
    assert abs(page.rect.width-595.28) < 1 and abs(page.rect.height-841.89) < 1
    words, text = page.get_text("words"), page.get_text()
    assert len(words) > 175 and text.strip().endswith("\n"+str(i))
    assert chr(65533) not in text and "??" not in text
    assert all(58 < w[0] and w[2] < 538 and 32 < w[1] and w[3] < 818 for w in words)
    assert not page.get_images(full=True), "expected vector content"
    fontrefs.update(f[0] for f in page.get_fonts(full=True))
    for link in page.get_links():
        if "uri" in link:
            external.add(link["uri"])
        else:
            assert 0 <= link["page"] < 14
            name = link["nameddest"]
            if name.startswith("cite."):
                assert link["page"] == 13
            internal.add(name)
    print(f"p.{i:02} words={len(words)} links={len(page.get_links())} "
          f"body_bottom={max(round(w[3]) for w in words if w[3] < 780)}pt")
assert internal == {"cite."+b for b in bib} | {
    "equation.0."+str(eqs.index(e)+1) for e in refs}
assert all(doc.extract_font(x)[-1] for x in fontrefs)
assert external == urls
for name, i in zip(figs, (3, 8, 11)):
    fig = fitz.open(folder/name)
    assert len(fig) == 1 and not fig[0].get_images(full=True)
    assert all(fig.extract_font(f[0])[-1] for f in fig[0].get_fonts(full=True))
    assert "Figure "+str(figs.index(name)+1) in doc[i-1].get_text()
    assert len(doc[i-1].get_drawings()) > 15
print(f"PASS 14 A4 pages, {len(toc)} bookmarks, {len(fontrefs)} embedded font objects")
print("PASS 3 vector figures, 9 cited entries, 11 labelled equations, 10 unique external URLs")
print("Checks validate destinations and source/PDF agreement, not remote availability.")
