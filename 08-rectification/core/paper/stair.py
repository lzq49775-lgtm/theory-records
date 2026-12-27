"""The attainable staircase and the all-network certificate, exact before plotting."""
from fractions import Fraction as Q
import sys
from figures import HERE, new, path, dot, label, TEAL, NAVY, GOLD, LIGHT, WHITE, GRAY
sys.path.insert(0,str(HERE.parent))
import short


def plot(c, x=0, y=0, k=1):
    c.saveState()
    c.translate(x,y)
    c.scale(k,k)
    entries=[short.for_budget(10,p) for p in range(10,21)]
    for d in entries:
        short.check(d)
    xx=lambda p: 36+40*(p-10)
    yy=lambda q: 20+132*(float(q)-1.65)
    for v in (1.75,2,2.25,2.5):
        path(c,[(xx(10),yy(v)),(xx(20),yy(v))],LIGHT,.6)
        label(c,xx(10)-9,yy(v)-2.8,f"{v:.2f}",8.5,GRAY,"Helvetica","right")
    for p in range(10,21):
        path(c,[(xx(p),20),(xx(p),yy(2.5))],LIGHT,.37)
        label(c,xx(p),7.2,p,8.5,GRAY,"Helvetica","center")
    path(c,[(xx(10),yy(2.5)),(xx(10),20),(xx(20),20)],GRAY,.8)
    path(c,[(xx(10),yy(2.375)),(xx(20),yy(2.375))],NAVY,.8,[2,2])
    label(c,xx(10)+6,yy(2.375)+4,"95%",8.5,NAVY,"Helvetica-Bold")
    caps=[(xx(d["budget"]),yy(Q(d["global_cap"]))) for d in entries]
    vals=[(xx(d["budget"]),yy(Q(d["SP"]))) for d in entries]
    path(c,caps,GOLD,1.25,[4,2])
    for i in range(0,10,2):
        path(c,[vals[i],vals[i+1]],TEAL,2.35)
        path(c,[vals[i+1],vals[i+2]],TEAL,.75,[1.8,2.5])
    for a,b in caps:
        dot(c,a,b,3.35,WHITE,GOLD,1.35)
    for a,b in vals:
        dot(c,a,b,2.45,TEAL)
    c.restoreState()


def main():
    c=new("stair",164)
    label(c,5,151,"Rectification ratio",9,NAVY,"Helvetica-Bold")
    dot(c,131,154,2.5,TEAL)
    label(c,139,151,"SP optimum",8.6,TEAL,"Helvetica-Bold")
    dot(c,214,154,3.2,WHITE,GOLD,1.2)
    label(c,222,151,"Upper bound for any wiring",8.6,GOLD,"Helvetica-Bold")
    label(c,435,151,"n = 10",9.5,NAVY,"Times-Italic","right")
    plot(c)
    label(c,447,7.4,"p",10,NAVY,"Times-Italic")
    c.showPage()
    c.save()


if __name__=="__main__":
    main()

