"""Vector figures for the counterflow paper. Invoked by build_branch.py."""
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from pathlib import Path
import csv


def make_figures(directory,reg,bold):
    directory.mkdir(exist_ok=True)
    navy,teal,blue,warm,grey,grid,pale,maple,white = map(HexColor,(
        "#122c40","#00776f","#125987","#b04727","#435f72","#bcced6",
        "#dcefeb","#faece7","#ffffff"))
    def txt(x,y,msg,c=navy,size=9.5,b=False,align="start"):
        ctx.setFillColor(c)
        ctx.setFont(bold if b else reg,size)
        {"start":ctx.drawString,"middle":ctx.drawCentredString,"end":ctx.drawRightString}[align](x,y,msg)
    def line(x1,y1,x2,y2,c=grid,lw=.6,dash=None):
        ctx.setLineWidth(lw)
        ctx.setStrokeColor(c)
        ctx.setDash(dash or [])
        ctx.line(x1,y1,x2,y2)
        ctx.setDash([])
    def box(x,y,w,h,c):
        ctx.setFillColor(c)
        ctx.rect(x,y,w,h,stroke=0,fill=1)
    def dot(x,y,c,r=3):
        ctx.setFillColor(c)
        ctx.setStrokeColor(white)
        ctx.setLineWidth(1.0)
        ctx.circle(x,y,r,stroke=1,fill=1)
    width=492

    ctx=Canvas(str(directory/"branch-loss.pdf"),pagesize=(width,229),invariant=1)
    ctx.setTitle("Predicted loss and proved enclosure at r = 0.99, m = 0.50")
    with (directory.parent/"双端结构"/"curve.csv").open(encoding="utf-8") as f:
        data=[tuple(map(float,row)) for row in list(csv.reader(f))[1:]]
    x=lambda K:36+(K-.405)/.07*435
    y=lambda L:36+3.7*L
    def polyline(points,color=blue,lw=1.5,dash=None,fill=None):
        path=ctx.beginPath()
        path.moveTo(*points[0])
        for xx,yy in points[1:]:
            path.lineTo(xx,yy)
        if fill:
            path.close()
            ctx.setFillColor(fill)
        ctx.setStrokeColor(color)
        ctx.setLineWidth(lw)
        ctx.setDash(dash or [])
        ctx.drawPath(path,stroke=0 if fill else 1,fill=1 if fill else 0)
        ctx.setDash([])
    kb,ku,k1,ke=.40856853317771456,.4124491350000674,.44,.470549547561
    Lb,L1=22.62298433029,4400*(1-.999505761389422736)
    def top(k):
        return (Lb+(L1-Lb)*(k-kb)/(k1-kb) if k<k1 else L1*(ke-k)/(ke-k1))
    # Include each breakpoint of the piecewise-linear bounds at plotting precision.
    d0,d1=1398.2048509753033,222.30917541153844
    def bot(k):
        return max(0,Lb-d0*(k-kb),L1-d1*(k-k1))
    cross=(Lb-L1+d0*kb-d1*k1)/(d0-d1)
    meet=k1+L1/d1
    assert kb<cross<k1<meet<ke
    knots=[kb,cross,k1,meet,ke]
    polyline([(x(k),y(top(k))) for k in knots]+[(x(k),y(bot(k))) for k in knots[::-1]],fill=HexColor("#c5e6df"))
    txt(0,215,"LOSS   /   PARTS PER MILLION OF THE INLET DUTY SCALE",grey,8.7,True)
    for v in [0,10,20,30,40]:
        line(x(.405),y(v),x(.475),y(v),grid,.5,[2,2] if v else None)
        txt(x(.405)-8,y(v)-3,str(v),grey,9.3,False,"end")
    for i in range(8):
        k=.405+i*.010
        line(x(k),y(0),x(k),y(0)-3.2,grey)
        txt(x(k),y(0)-15,f"{k*10:.2f}",navy,9.3,False,"middle")
    txt(253,2,"UNCONSTRAINED INCREMENT   /   THOUSANDTHS OF THE INLET DUTY SCALE",grey,8.5,True,"middle")
    pairrows=[(x(k),y(l)) for k,l,*_ in data if k<ku]+[(x(ku),y(0)),(x(.475),y(0))]
    polyline(pairrows,blue,2.05)
    allrows=sorted([(x(kb),y(Lb)),(x(k1),y(L1)),(x(ke),y(0))]+[(x(k),y(l)) for k,_,l,*_ in data if kb+1e-12<k<ke-1e-12])
    polyline(allrows,warm,2.0,[4.8,2.0])
    for k,L in [(kb,Lb),(k1,L1),(ke,0)]:
        dot(x(k),y(L),navy,3.7)
    dot(x(ku),y(0),blue,3.4)
    line(x(kb)+3,y(Lb)+3,98,159,navy,.6)
    txt(103,164,"Two optima tie",navy,10.4,True)
    txt(103,150,"4.085685   /   22.623 ppm",grey,9.6)
    line(x(ku),y(0)-1,x(ku)+3,y(0)+14,blue,.6)
    txt(95,53,"Pair recovers",blue,9.4,True)
    txt(95,41,"at 4.12449",blue,9.2)
    line(x(k1),y(L1)+4,x(k1)+7,77,navy,.6)
    txt(x(k1)+10,82,"4.40   /   2.175 ppm",navy,9.6,True)
    txt(x(k1)+10,69,"Three types required",grey,9.3)
    line(x(ke),y(0)+4,x(ke)+4,54,navy,.6)
    txt(468,60,"4.70550",navy,9.3,True,"end")
    txt(468,73,"All plants",grey,9.3,False,"end")
    line(291,193,317,193,blue,2.05)
    txt(326,190,"Two units, exact",blue,9.6,True)
    line(291,176,317,176,warm,2.05,[4.8,2.0])
    txt(326,173,"Three types, numerical trials",warm,9.6,True)
    box(291,155,26,8,HexColor("#c5e6df"))
    txt(326,156,"Bounds from convexity",teal,9.6,True)
    dot(304,142,navy,3.7)
    txt(326,139,"Certified values, rounded",navy,9.6,True)
    ctx.showPage()
    ctx.save()

    ctx=Canvas(str(directory/"branch-routing.pdf"),pagesize=(width,166),invariant=1)
    ctx.setTitle("Where the displaced cold flow goes at the first switch")
    txt(0,154,"CHANGE IN COLD FLOW   /   TEN-THOUSANDTHS OF THE NOMINAL TOTAL",grey,8.7,True)
    txt(0,132,"Limiting plant",grey,9.3,True)
    txt(162,132,"Constant hot temperature",blue,9.3,True,"middle")
    txt(310,132,"Finite device",teal,9.3,True,"middle")
    txt(448,132,"Saturated",warm,9.3,True,"middle")
    line(0,124,492,124)
    for vy,label,x0,w0,end,dest in [
        (99,"Pair",6.729336233303675,.001742361763364368,448,warm),
        (42,"Triple",7.390256592559512,.000905200958438735,310,teal)]:
        release=1e4*(x0-6.643856189774725)*w0
        txt(0,vy-1,label,navy,11.5,True)
        txt(0,vy-15,"Floor imposed",grey,9.2)
        txt(162,vy,"−%.4f"%release,blue,11.9,True,"middle")
        txt(end,vy,"+%.4f"%release,dest,11.9,True,"middle")
        txt(310 if end==448 else 448,vy,"Absent" if end==448 else "Unchanged",grey,9.6,False,"middle")
        y0=vy-16
        line(162,y0+8,162,y0,blue,1.1)
        line(162,y0,end,y0,dest,1.1)
        line(end,y0,end,y0+7,dest,1.1)
        line(end,y0+7,end-2.9,y0+3,dest,1.1)
        line(end,y0+7,end+2.9,y0+3,dest,1.1)
    line(0,67,492,67)
    ctx.showPage()
    ctx.save()
