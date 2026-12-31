"""Quick structure and claim checks. Requires PyMuPDF. No network requests."""
from pathlib import Path
import re,unicodedata as uni
import pymupdf as pdf
from fractions import Fraction as Q
import csv
root=Path(__file__).resolve().parents[1]
if not __debug__: raise RuntimeError("run with assertions")
src=(root/'paper'/'article.tex').read_text(encoding="utf-8")
def names(s):return re.findall(r'\\'+s+r'\{([^}]+)\}',src)
src=src.split(r'\begin{document}',1)[1]
refs=names('bibitem')
assert len(refs)==len(set(refs))==11
assert set(refs)=={k for v in names("cite") for k in v.split(',')}
assert set(names('eqref'))<=set(names('label')) and len(set(names('label')))==20
assert names('draw')==['devices','cost','windows','stage']
assert len(names('doi'))==6 and len(names('href'))==7
abstract=src.split(r'\lead{Abstract}')[1].split('\n')[0]
assert abstract.replace(r'\%','%').replace('--','–') in (root/'abstract.md').read_text(encoding='utf8')
doc=pdf.open(root/'paper'/'article.pdf')
assert len(doc)==24 and [w[2] for w in doc.get_toc()]==list(range(1,25))
assert not doc.metadata.get('author')
out=set(); inside=set()
for p in doc:
    text=p.get_text()
    assert '??' not in text and '\ufffd' not in text and 'Not peer reviewed' in text
    assert all(x[0]>=69 and x[2]<=526 and x[1]>20 and x[3]<820 for x in p.get_text('blocks'))
    assert not p.get_images()
    assert all(doc.extract_font(f[0])[-1] for f in p.get_fonts())
    for item in p.get_links():
        if 'uri' in item:out.add(item['uri'])
        else:
            assert 0<=item['page']<len(doc)
            inside.add(item.get('nameddest',''))
assert all('cite.'+r in inside for r in refs)
assert out==set(names('href'))|{'https://doi.org/'+u for u in names('doi')}
assert len(out)==13
print('PASS 24 pages and bookmarks, 11 references, 20 numbered formulas, 13 unique external targets')
print('PASS abstract and four vector figures, page bounds, embedded fonts, internal targets')
guide=pdf.open(root/'guide.pdf')
assert len(guide)==1 and all(guide.extract_font(f[0])[-1] for f in guide[0].get_fonts())
chinese=uni.normalize('NFKC',guide[0].get_text())
assert '任意有限串并联' in chinese and '未经同行评议' in chinese
def data(key):
    with (root/'evidence'/(key+'.csv')).open(encoding='utf8') as f:return list(csv.DictReader(f))
for row in data('cases'):
    H=row['span']; box=sorted([a for a in data('transitions') if a['span']==H],key=lambda a:a['gamma_pct'])
    floors=(Q(row['g']),Q(row['errors511']),*(Q(a['gain_floor']) for a in box))
    lines=[l for l in src.splitlines() if l.startswith(H+' & ') and l.count('&')==8]
    assert len(lines)==1
    decimals=lines[0].split(' & ')[-4:]
    decimals[-1]=decimals[-1].split('\\')[0]
    for j,(f,a) in enumerate(zip(floors,decimals)):
        assert a in chinese and Q(a)<f<Q(a)+Q(1,10**(4 if j==0 else 3))
print('PASS one-page Chinese guide and all 16 displayed gain thresholds in both documents')

