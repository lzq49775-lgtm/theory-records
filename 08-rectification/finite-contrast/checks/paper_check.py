"""Local source, link and layout checks with PyMuPDF. No network access."""
from pathlib import Path
import fitz
import re, sys
if not __debug__:raise RuntimeError("assertions required")
root=Path(__file__).resolve().parents[1]/'paper'
tex=(root/'article.tex').read_text(encoding="utf-8")
doc=fitz.open(sys.argv[1] if len(sys.argv)>1 else root/'article.pdf')
body=tex.split(r'\begin{document}')[1]
assert not doc.embfile_count() and not doc.metadata['author']
assert len(doc)==8 and [a[2] for a in doc.get_toc()]==list(range(1,9))
def keys(pattern):return re.findall(pattern,body)
refs=keys(r"\\bibitem\{(\w+)\}")
labels=keys(r"\\label\{(\w+)\}")
assert len(refs)==5 and set(refs)==set(keys(r"\\cite(?:\[[^\]]+\])?\{(\w+)\}"))
assert len(labels)==6 and set(labels)==set(keys(r"\\eqref\{(\w+)\}"))
assert keys(r"\\includegraphics\[.*?\]\{(.+?)\}")==["networks.pdf"]
urls=set(keys(r"\\href\{(.+?)\}"))|{"https://doi.org/"+doi for doi in keys(r"\\doi\{(.+?)\}")}
seen=set()
inside=0
fonts=set()
for i,p in enumerate(doc,1):
    words=p.get_text("words")
    text=p.get_text()
    assert len(words)>300 and text.strip().endswith('\n'+str(i))
    assert abs(p.rect.width-595)<1 and abs(p.rect.height-842)<1
    assert '??' not in text and '\ufffd' not in text
    assert all(w[0]>63 and w[2]<532 and w[1]>37 and w[3]<820 for w in words)
    assert not p.get_images(full=True)
    fonts.update(row[0] for row in p.get_fonts(full=True))
    for link in p.get_links():
        if 'uri' in link:
            seen.add(link['uri'])
        else:
            assert 0<=link['page']<len(doc)
            inside+=1
    print('page',i,'words',len(words),'drawings',len(p.get_drawings()),'OK')
assert len(doc[2].get_drawings())>=30
assert len(urls)==5 and urls==seen and inside>15
assert all(doc.extract_font(ref)[3] for ref in fonts)
with fitz.open(root/'networks.pdf') as fig:
    assert len(fig)==1 and not fig[0].get_images(full=True)
    assert not fig.metadata.get('author')
    assert len(fig[0].get_drawings())>=30
    assert all(fig.extract_font(row[0])[3] for row in fig[0].get_fonts(full=True))
print("PASS 8 pages, 8 bookmarks, 6 equation labels, 5 references, 5 external destinations")
print("PASS",inside,"internal links,",len(fonts),"embedded font objects, vector diagram")
