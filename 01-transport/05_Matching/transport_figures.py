"""Vector figures for the PFCT-S note. Invoked by build_paper.py."""
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from fractions import Fraction as Q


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
    ctx=Canvas(str(directory/"envelope.pdf"),pagesize=(width,199),invariant=1)
    ctx.setTitle("The limiting envelope of two upper bounds")
    txt(0,188,"LIMITING COST RATIO",grey,8.7,True)
    x=lambda t:38+256*float(t)
    y=lambda a:30+138*(float(a)-1)
    mid=Q(1,3)
    a=lambda t:1+t
    b=lambda t:1+(1-t)*Q(1,2)
    assert a(mid)==b(mid)==Q(4,3)
    path=ctx.beginPath()
    path.moveTo(x(0),y(1))
    path.lineTo(x(mid),y(a(mid)))
    path.lineTo(x(1),y(1))
    path.close()
    ctx.setFillColor(pale)
    ctx.drawPath(path,stroke=0,fill=1)
    for v,s in [(1,"1"),(Q(4,3),"4/3"),(Q(3,2),"3/2"),(2,"2")]:
        line(x(0),y(v),x(1),y(v),grid,.52,[2,2] if v!=1 else None)
        txt(29,y(v)-3,s,navy,9.8,v==Q(4,3),"end")
    line(x(0),y(1),x(0),y(2),grey)
    line(x(0),y(1),x(1),y(1),grey)
    line(x(mid),y(1),x(mid),y(a(mid)),teal,.82,[2,2])
    for t,s in [(0,"0"),(mid,"1/3"),(1,"1")]:
        line(x(t),y(1),x(t),y(1)-3,grey)
        txt(x(t),15,s,navy,9.6,t==mid,"middle")
    txt(165,1.3,"EVENT CHARGE  /  OPTIMUM",grey,8.4,True,"middle")
    for curve,color,start,end in [(a,blue,0,mid),(b,warm,mid,1)]:
        line(x(0),y(curve(0)),x(1),y(curve(1)),color,1.15,[3.4,2])
        line(x(start),y(curve(start)),x(end),y(curve(end)),color,2.6)
    dot(x(mid),y(a(mid)),navy,4.4)
    txt(258,163,"A",blue,10,True)
    txt(51,112,"X",warm,10,True)
    line(316,8,316,179,grid,.65)
    for v,label,formula,color in [(160,"A    OPEN CAPACITY","1 + t",blue),
                                  (106,"X    RESERVE STARS","1 + (1 – t) / 2",warm)]:
        txt(333,v,label,color,9.1,True)
        txt(333,v-20,formula,navy,13.1,True)
    txt(333,49,"LOWER OF THE TWO",teal,9.1,True)
    txt(333,30,"At most 4/3",navy,13.1,True)
    txt(333,13,"Equality at t = 1/3",grey,9.7)
    ctx.showPage()
    ctx.save()

    ctx=Canvas(str(directory/"expiry.pdf"),pagesize=(width,140),invariant=1)
    ctx.setTitle("Separate expiration times for a two-column reservation")
    # Supply 6, early and late columns of capacities 5 and 4.
    # Comparator uses 3+3, leaving 2 for a later shared row in the first column.
    txt(0,128,"CAPACITY USED BY THE RESERVED ROW",grey,8.8,True)
    txt(320,128,"EARLY COLUMN FREE",grey,8.8,True)
    txt(121,106,"Early   /   5",navy,9.3,True)
    txt(230,106,"Late   /   4",navy,9.3,True)
    for k,(label,a,b,result,color) in enumerate([
       ("Comparator",3,3,"2   available",blue),
       ("Later first",2,4,"3   available",teal),
       ("Earlier first",5,1,"0   shortfall of 2",warm)]):
        y=79-29*k
        txt(0,y+4,label,color,10,True)
        for x,q,v in [(121,5,a),(230,4,b)]:
            for i in range(q):
                box(x+i*17,y,16,17,color if i<v else pale)
                txt(x+8+i*17,y+5,"1" if i<v else "·",white if i<v else teal,8.5,True,"middle")
        txt(320,y+4,result,color,10.4,True)
    txt(0,1,"A later shared row needs two units in the early column before the late column expires.",grey,9.3)
    ctx.showPage()
    ctx.save()
