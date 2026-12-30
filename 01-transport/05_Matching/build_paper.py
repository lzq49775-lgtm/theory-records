"""Typeset the PFCT-S research note with native equations and linked sources.
Run python -B build_paper.py [--draft] [--no-render].
Dependencies: typst 0.15, reportlab 5, pypdf 6, PyMuPDF. Optional Poppler.
"""
import io, os, subprocess, sys, shutil
from pathlib import Path
if hasattr(sys.stdout,"reconfigure"):
    sys.stdout.reconfigure(encoding="utf-8")
HERE=Path(__file__).resolve().parent
import typst, fitz
from pypdf import PdfReader, PdfWriter
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
SCRATCH=HERE/"tmp"/"pdfs"
OUT=HERE/"output"/"pdf"
SCRATCH.mkdir(exist_ok=True,parents=True)
OUT.mkdir(exist_ok=True,parents=True)
draft="--draft" in sys.argv
target=(SCRATCH/"draft.pdf" if draft else OUT/"TieredTransport.pdf")
labels=('The approximation theorem', 'Two complementary charges', 'Model and prior bounds', 'Events in an optimal forest', 'Shifting the fee tiers', 'A. Opening common capacity', 'A. A signed state variable', 'A. Repair without extra cost', 'X. Stars with separate deadlines', 'X. A finite packing program', 'X. The comparison matching', 'X. A tilted capacity threshold', 'A one-sided matching lemma', 'Half marginals on a small core', 'Peeling in bounded depth', 'Freezing a product distribution', 'Solving the packing programs', 'Cutting off expensive rows', 'The global approximation ratio', 'Complexity and representation', 'The reference parameterization', 'Tests and limitations', 'One statistic per prefix', 'Charging the signed variant', 'Formal verification', 'The subset comparison in detail', 'References')
captions=('RESULT', 'PROOF STRATEGY', 'CONTEXT', 'COMPARISON', 'PRICE BLOCKS', 'RESERVATIONS', 'DYNAMIC PROGRAM', 'EXACT FILLING', 'RESERVATIONS', 'CAPACITY TEST', 'PROFIT BOUND', 'ROUNDING', 'MATCHING', 'PRIOR RESULT', 'LOCALIZATION', 'DERANDOMIZATION', 'WEIGHT UPDATES', 'PREFIX', 'SYNTHESIS', 'COMPUTATION', 'IMPLEMENTATION', 'EVIDENCE', 'SIGNED MOMENTS', 'COST RECOVERY', 'FORMAL PROOF', 'SUBSETS', 'SOURCES')
def font_pair():
    base=Path(os.environ.get("WINDIR","C:/Windows"))/"Fonts"
    if (base/"arial.ttf").exists():
        pdfmetrics.registerFont(TTFont("Lab",str(base/"arial.ttf")))
        pdfmetrics.registerFont(TTFont("LabB",str(base/"arialbd.ttf")))
        return "Lab","LabB"
    return "Helvetica","Helvetica-Bold"
regular,bold=font_pair()
def layer(i,n,w,h):
    stream=io.BytesIO()
    c=Canvas(stream,pagesize=(w,h),invariant=1)
    x=18*72/25.4
    navy=HexColor("#122c40"); blue=HexColor("#125987")
    accent=HexColor("#00776f"); pale=HexColor("#bed0d9")
    c.setStrokeColor(pale);c.setLineWidth(.6)
    c.line(x,h-42,w-x,h-42);c.line(x,40,w-x,40)
    c.setStrokeColor(accent);c.setLineWidth(2.1);c.line(x,h-42,x+38,h-42)
    c.setFillColor(accent);c.setFont(bold,8.2);c.drawString(x,h-32,"APPROXIMATION ALGORITHMS")
    c.setFillColor(navy);c.setFont(regular,8.2);c.drawRightString(w-x,h-32,"RESEARCH NOTE    /    "+(captions[i] if i<len(captions) else "DRAFT"))
    c.setFillColor(blue);c.setFont(regular,8.2);c.drawString(x,24,"SOURCE-DEPENDENT FIXED CHARGES    /    DECEMBER 2026")
    c.setFillColor(navy);c.setFont(bold,8.4);c.drawRightString(w-x,24,f"{i+1:02d}   /   {n:02d}")
    c.showPage();c.save()
    return PdfReader(io.BytesIO(stream.getvalue())).pages[0]
from transport_figures import make_figures
make_figures(HERE/"fig",regular,bold)
pdf,warns=typst.compile_with_warnings(str(HERE/"transport.typ"),root=str(HERE.parent),timestamp=1798300000,pdf_tags=False)
for warn in warns:
    print("WARNING",warn)
if not draft and warns:
    raise ValueError("Check all warnings before release")
(SCRATCH/"body.pdf").write_bytes(pdf)
pages=PdfReader(io.BytesIO(pdf)).pages
if not draft and len(pages)!=len(labels):
    raise ValueError(f"Found {len(pages)} pages; expected {len(labels)}")
writer=PdfWriter()
writer.add_metadata({"/Title":"Approximating pure fixed-charge transportation with source-dependent fees",
                     "/Subject":"A deterministic 4/3 + epsilon bound for balanced PFCT-S",
                     "/Creator":"Typst + ReportLab"})
for i,page in enumerate(pages):
    dest=writer.add_page(page)
    dest.merge_page(layer(i,len(pages),float(page.mediabox.width),float(page.mediabox.height)),over=True)
    if i<len(labels):
        writer.add_outline_item(labels[i],i)
with target.open("wb") as stream:
    writer.write(stream)
raw=fitz.open(SCRATCH/"body.pdf")
doc=fitz.open(target)
for idx,p in enumerate(raw):
    blocks=[b for b in p.get_text("blocks") if (b[4].strip() and b[6]==0)]
    if not blocks:
        raise ValueError(f"Empty page {idx+1}")
    b=[round(f(t[j] for t in blocks),1) for j,f in enumerate([min,min,max,max])]
    seen=p.get_text()
    print("Page",idx+1,repr(seen[:26].strip()),"bounds",b,"text",len(seen),"links",len(doc[idx].get_links()),"paths",len(doc[idx].get_drawings()))
    if not draft:
        assert b[0]>45 and b[1]>44 and b[2]<553 and b[3]<791, b
        assert "\ufffd" not in seen and len(seen)>600
        assert len(doc[idx].get_links())==len(p.get_links())
if not draft:
    assert len(doc.get_toc())==len(labels) and len(doc[0].get_drawings())>18
    assert len(doc[0].get_images())==0 and len(doc[8].get_images())==0 and len(doc[8].get_drawings())>20
    assert len(PdfReader(target).pages)==len(labels)
    assert len(doc[-1].get_links())>=8
    assert all(x.get("uri","").startswith("https://") for page in doc for x in page.get_links())
if shutil.which("pdftoppm") and "--no-render" not in sys.argv:
    subprocess.run(["pdftoppm","-scale-to","900","-png",str(target),str(SCRATCH/"page")],check=True)
print("Wrote",target.name,target.stat().st_size)
