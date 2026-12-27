"""Exact rod-count example in the manuscript. Requires ReportLab."""
import sys
from figures import *
sys.path.insert(0,str(HERE.parent))
import budget
from fractions import Fraction as Q

def draw(c,x=0,y=0,k=1):
    c.saveState()
    c.translate(x,y);c.scale(k,k)
    table,sol,stats=budget.experiment(3,Q(8,3),Q(3,2))
    if stats["short_upper"]!="128/53" or stats["S"]!="8/3":
        raise ValueError("budget data")
    colors={"U":TEAL,"V":GOLD}
    base=23
    xx=lambda t:30+20*t
    yy=lambda z:base+16+38*(1+log(z,4))
    for v,u in [(4,'4'),(1,'1'),(.25,'1/4')]:
        path(c,[(xx(0),yy(v)),(xx(9),yy(v))],LIGHT,.55)
        label(c,xx(0)-6,yy(v)-2.6,u,8,GRAY,'Helvetica','right')
    for j in [0,2,4,6,7,8,9]:
        path(c,[(xx(j),base),(xx(j),136)],LIGHT,.45)
        label(c,xx(j),base-12,j,8,GRAY,'Helvetica','center')
    path(c,[(xx(0),136),(xx(0),base),(xx(9),base)],GRAY,.75)
    label(c,13,132,"k",10,NAVY,"Times-Italic")
    label(c,xx(9)+8,base-3,"T",10,NAVY,"Times-Italic")
    path(c,[(xx(0),yy(1)),(xx(6),yy(1))],NAVY,2.2)
    label(c,xx(3),yy(1)+7,"U = V",8,NAVY,"Helvetica-Bold","center")
    for name,row in table["laws"].items():
        for j in range(1,4):
            h=yy(float(Q(row[j])))
            path(c,[(xx(5+j),h),(xx(6+j),h)],colors[name],2.4)
            label(c,xx(5.5+j),h+6 if h>80 else h-10,name,8.5,colors[name],"Helvetica-Bold","center")
    xx=lambda t:259+18.8*t
    yy=lambda t:base+12.5*t
    for j in [0,2,4,6,7,8,9]:
        path(c,[(xx(j),base),(xx(j),yy(9))],LIGHT,.6)
        path(c,[(xx(0),yy(j)),(xx(9),yy(j))],LIGHT,.6)
        label(c,xx(j),base-12,j,8,GRAY,'Helvetica','center')
        label(c,xx(0)-7,yy(j)-2.7,j,8,GRAY,'Helvetica','right')
    path(c,[(xx(0),yy(9)),(xx(0),base),(xx(9),base)],GRAY,.75)
    label(c,238,132,"v",10,NAVY,"Times-Italic")
    label(c,xx(9)+9,base-3,"u",10,NAVY,"Times-Italic")
    pts=[[float(Q(t)) for t in z] for z in sol["points"]]
    p=[(xx(x),yy(y)) for x,y in pts]
    for i,(a,b) in enumerate(zip(p,p[1:])):
        law=next(m for start,end,m,w in sol["rods"] if start<=i<end)
        path(c,[a,b],NAVY if i==3 else colors[law],2.35)
        label(c,(a[0]+b[0])/2+11 if i<3 else (a[0]+b[0])/2-10,
              (a[1]+b[1])/2-1,"" if i==3 else law,8,colors[law],"Helvetica-Bold","center")
    label(c,xx(4.35),yy(5.9),"U or V",8,NAVY,"Helvetica-Bold","center")
    for cx,cy in p:
        dot(c,cx,cy,2.35,WHITE,NAVY,1)
    c.restoreState()

def count():
    c=new("count",158)
    title(c,2,146,"a","Two conductivities on four bands")
    title(c,233,146,"b","An optimal path with six rods")
    draw(c)
    c.showPage()
    c.save()

if __name__=="__main__":
    count()

