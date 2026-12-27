"""Vector figures for the research manuscript. Requires ReportLab."""
from pathlib import Path
from math import log, sqrt
import csv
import json
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont

HERE=Path(__file__).resolve().parent
DATA=HERE.parent/'data'
NAVY='#193550'
TEAL='#007B72'
GOLD='#BB551F'
GRAY='#435569'
LIGHT='#CDD8DD'
PALE='#E8EFF0'
WHITE='#FFFFFF'
COL={'A':NAVY,'B':TEAL,'C':GOLD}
W=456
def new(name,h):
    c=canvas.Canvas(str(HERE/(name+'.pdf')),pagesize=(W,h),invariant=1)
    c.setTitle(name.capitalize())
    c.setAuthor('Thermal rectification research note')
    c.setLineCap(1); c.setLineJoin(1)
    return c
def label(c,x,y,s,sz=8,color=NAVY,face='Helvetica',align='left'):
    c.setFont(face,sz);c.setFillColor(HexColor(color))
    {'center':c.drawCentredString,'left':c.drawString,'right':c.drawRightString}[align](x,y,str(s))
def path(c,xy,color=GRAY,wd=.65,dash=None):
    c.setLineWidth(wd);c.setStrokeColor(HexColor(color));c.setDash(dash or [])
    p=c.beginPath()
    for i,(x,y) in enumerate(xy):
        if i==0:p.moveTo(x,y)
        else:p.lineTo(x,y)
    c.drawPath(p);c.setDash([])
def dot(c,x,y,r,fill,edge=None,wd=.7):
    c.setFillColor(HexColor(fill));c.setLineWidth(wd)
    if edge:c.setStrokeColor(HexColor(edge))
    c.circle(x,y,r,stroke=int(edge is not None),fill=1)
def title(c,x,y,part,cap):
    label(c,x,y,part,9,TEAL,'Helvetica-Bold')
    label(c,x+17,y,cap,9,NAVY,'Helvetica-Bold')

def bridge(c,x=0,y=0,k=1):
    c.saveState()
    c.translate(x,y);c.scale(k,k)
    p={'O':(14,66),'P':(91,112),'J':(160,112),'M':(91,20),'H':(207,66)}
    for a,b,m,dx,dy in [('O','P','A',-6,5),('O','M','B',-7,-8),('P','J','A',0,6),('J','H','C',7,4),
                        ('M','H','C',4,-11),('P','M','C',10,-3)]:
        u,v=p[a];z,w=p[b]
        path(c,[(u,v),(z,w)],COL[m],2.5 if (a,b)==('P','M') else 1.8)
        label(c,(u+z)/2+dx,(v+w)/2+dy,m,9.4,COL[m],'Helvetica-Bold','center')
    for m,(u,v) in p.items():
        terminal=m in 'OH'
        dot(c,u,v,8.2,NAVY if terminal else WHITE,NAVY,1)
        label(c,u,v-3.3,m,10,WHITE if terminal else NAVY,'Times-Italic','center')
    c.restoreState()

def gain2(h):
    t=sqrt(h)
    return (4*t**9+2*t**8+4*t**7-t**5-3*t**4-6*t**3-6*t**2-2*t-4)/(2*t**9+4*t**8+6*t**7-t**4-7*t**3-8*t**2-2*t-6)

def mechanism():
    c=new('mechanism',166)
    title(c,2,153,'a','The six-edge bridge')
    title(c,237,153,'b','Bridge ratio divided by the SP optimum')
    bridge(c,2,8,.97)
    label(c,109,2.5,'Terminals O and H exchange temperatures.',7.8,GRAY,'Helvetica','center')
    left,base=262,28
    xx=lambda t:left+183*log(t)/log(4096)
    yy=lambda g:base+(g-1)*105
    for j in [1,1.25,1.5,1.75,2]:
        path(c,[(left,yy(j)),(445,yy(j))],LIGHT,.5)
        label(c,left-7,yy(j)-2.6,f'{j:g}',7.5,GRAY,'Helvetica','right')
    for h in [1,4,16,64,256,1024,4096]:
        path(c,[(xx(h),base-3),(xx(h),base)],GRAY)
        label(c,xx(h),base-13,h,7.4,GRAY,'Helvetica','center')
    path(c,[(left,yy(2)),(left,base),(445,base)],GRAY)
    for n,clr,fun in [(0,TEAL,lambda x:1+(x-1)**3/(2*(x**3+4*x**2+x+2))),(1,GOLD,gain2)]:
        pts=[(xx(t),yy(fun(t))) for t in (4**(i/100) for i in range(100*n,601))]
        path(c,pts,clr,1.75)
    label(c,438,86,'I',8,TEAL,'Helvetica-Bold')
    label(c,436,116,'II',8,GOLD,'Helvetica-Bold')
    label(c,354,2.5,'SP optimum h (log scale)',7.8,GRAY,'Helvetica','center')
    c.showPage();c.save()

def ladder():
    c=new('ladder',162)
    for k,tag in enumerate(['critical','equal']):
        off=k*232
        title(c,off+2,149,'ab'[k],['Widths 16, 1, 4','Three equal widths'][k])
        with (DATA/(tag+'_design.csv')).open(encoding='utf-8') as source: rows=list(csv.DictReader(source))
        U=[int(r['100000_X'])/1e5 for r in rows];V=[int(r['100000_s'])/1e5 for r in rows]
        xl,xr=(10,35) if not k else (.45,2.75)
        yl,yr=(3.44,4.02) if not k else (.82,1.006)
        X=lambda u:off+30+184*(u-xl)/(xr-xl)
        Y=lambda v:26+105*(v-yl)/(yr-yl)
        for z in ([3.5,3.75,4] if not k else [.85,.9,.95,1.]):
            path(c,[(X(xl),Y(z)),(X(xr),Y(z))],LIGHT,.4)
            label(c,off+25,Y(z)-2.5,f'{z:g}',7.4,GRAY,'Helvetica','right')
        for z in ([10,15,20,25,30,35] if not k else [.5,1,1.5,2,2.5]):
            path(c,[(X(z),24),(X(z),26)],GRAY)
            label(c,X(z),14,f'{z:g}',7.5,GRAY,'Helvetica','center')
        path(c,[(X(xl),Y(yr)),(X(xl),Y(yl)),(X(xr),Y(yl))])
        pts=[(X(u),Y(v)) for u,v in zip(U,V)]
        for j in range(17):path(c,pts[25*j:25*j+25],GOLD,.52)
        for i in range(24):path(c,pts[i::25],TEAL,.59)
        for i,(u,v) in enumerate(pts):
            dot(c,u,v,1.1 if i%25==24 else .61,NAVY if i%25==24 else GRAY)
        dot(c,*pts[-25],2.5,WHITE,NAVY,1.25)
        label(c,X(xl)-14,134,'s',9,NAVY,'Times-Italic')
        label(c,off+123,2.5,'X',9,NAVY,'Times-Italic','center')
    c.showPage();c.save()

def basis():
    c=new('patches',158)
    title(c,2,145,'a','Six derivative tests per cubic patch')
    title(c,230,145,'b','Detail of the critical mesh')
    def pt(x,y):return (23+48*x+15*y,19+34*y)
    for i in range(3):
        for j in range(3-i):
            p=c.beginPath();p.moveTo(*pt(i,j));p.lineTo(*pt(i+1,j));p.lineTo(*pt(i,j+1));p.close()
            c.setFillColor(HexColor('#D7EFEC'));c.setStrokeColor(HexColor(TEAL));c.setLineWidth(.86)
            c.drawPath(p,fill=1,stroke=1)
            x,y=pt(i+1/3,j+1/3)
            label(c,x,y-2.3,str(1+[0,3,5][i]+j),7.6,TEAL,'Helvetica-Bold','center')
    for i in range(4):
        for j in range(4-i): dot(c,*pt(i,j),2.2,NAVY)
    for nm,i,j,dx,dy in [('a',0,0,-10,-6),('b',3,0,7,-6),('c',0,3,0,6)]:
        u,v=pt(i,j);label(c,u+dx,v+dy,nm,10,NAVY,'Times-Italic')
    d=json.loads((DATA/'critical_upper.json').read_text())
    p=[(x/d['scale'],y/d['scale']) for x,y in d['points']]
    x0,x1=15.72,16.40;y0,y1=16.92,17.34
    tx=lambda x:261+179*(x-x0)/(x1-x0)
    ty=lambda y:24+105*(y-y0)/(y1-y0)
    c.saveState();box=c.beginPath();box.rect(261,24,179,105);c.clipPath(box,stroke=0,fill=0)
    for i,j,k in d['faces']:
        points=[p[i],p[j],p[k],p[i]]
        if max(x for x,y in points)<x0 or min(x for x,y in points)>x1 or max(y for x,y in points)<y0 or min(y for x,y in points)>y1:continue
        path(c,[(tx(x),ty(y)) for x,y in points],'#527386',.22)
    path(c,[(tx(16),24),(tx(16),129)],GOLD,1.05)
    path(c,[(261,ty(17)),(440,ty(17))],GOLD,1.05)
    c.restoreState()
    path(c,[(261,24),(440,24),(440,129),(261,129),(261,24)],NAVY,.5)
    for v in [15.8,16,16.2,16.4]:label(c,tx(v),13,v,7.4,GRAY,'Helvetica','center')
    for v in [17,17.1,17.2,17.3]:label(c,256,ty(v)-2.5,v,7.4,GRAY,'Helvetica','right')
    label(c,350,2.5,'u',9,NAVY,'Times-Italic','center')
    label(c,249,126,'v',9,NAVY,'Times-Italic')
    c.showPage();c.save()
if __name__=='__main__':
    mechanism()
    ladder()
    basis()

