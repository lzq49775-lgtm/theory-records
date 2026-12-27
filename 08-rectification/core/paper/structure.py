"""Structural results. Each plotted dataset is checked against the exact network."""
from figures import *
from math import log10
import sys
sys.path.insert(0,str(HERE.parent))
import cascade as example


def arrow(c,a,b,color=GRAY,w=1.3):
    path(c,[a,b],color,w)
    x,y=a
    u,v=b
    t=.57
    mx=x*(1-t)+u*t
    my=y*(1-t)+v*t
    h=((x-u)**2+(y-v)**2)**.5
    dx=(u-x)/h
    dy=(v-y)/h
    p=c.beginPath()
    p.moveTo(mx+dx*3,my+dy*3)
    for sign in (-1,1):
        p.lineTo(mx-dx*3+dy*sign*2.6,my-dy*3-dx*sign*2.6)
    p.close()
    c.setFillColor(HexColor(color))
    c.drawPath(p,fill=1,stroke=0)


def oneunit(c,x=0,y=0,k=1):
    c.saveState(); c.translate(x,y);c.scale(k,k)
    pts={'O':(14,28),'W':(76,28),'P':(67,82),'M':(152,82),
         'Z':(95,130),'J':(152,130),'H':(210,130)}
    for i,j in [('P','Z'),('Z','J'),('J','H'),('O','W'),('W','M')]:
        arrow(c,pts[i],pts[j],GOLD,1.75)
    arrow(c,(7,82),pts['P'],NAVY,2)
    arrow(c,pts['P'],pts['M'],TEAL,2)
    arrow(c,pts['M'],(216,82),NAVY,2)
    for name,(a,b) in pts.items():
        solid=name in 'OH'
        dot(c,a,b,7.5,NAVY if solid else WHITE,NAVY,.95)
        label(c,a,b-3,name,9.5,WHITE if solid else NAVY,'Times-Italic','center')
    for a in (35,188):
        label(c,a,89,'(a, 1)',9,NAVY,'Times-Italic','center')
    label(c,110,90,'(1 - p, 1 - p)',9,TEAL,'Times-Italic','center')
    label(c,179,115,'(Dp, p)',9,GOLD,'Times-Italic','center')
    label(c,45,36,'(Dp, p)',9,GOLD,'Times-Italic','center')
    label(c,111,4,'Each arrow carries a pair of currents (f, r).',7.9,GRAY,'Helvetica','center')
    c.restoreState()


def gain(N,t):
    a=t-2
    D=t*t/8
    p=(a-1)/(D-1)
    return (a+(N-2)*D*p)/(1+(N-2)*p)/t


def curveplot(c,ox=0,oy=0,k=1):
    c.saveState(); c.translate(ox,oy);c.scale(k,k)
    X=lambda t:23+172*log10(t/16)/log10(100000/16)
    Y=lambda v:28+108*(v-1)/8
    for z in [1,3,5,7,9]:
        path(c,[(23,Y(z)),(195,Y(z))],LIGHT,.55)
        label(c,18,Y(z)-2.6,z,7.8,GRAY,'Helvetica','right')
    for t in (16,100,1000,10000,100000):
        path(c,[(X(t),25),(X(t),28)],GRAY,.75)
        label(c,X(t),15,format(t,',d'),7.2,GRAY,'Helvetica','center')
    path(c,[(23,138),(23,28),(195,28)],GRAY)
    for N,clr in [(4,TEAL),(6,NAVY),(10,GOLD)]:
        tt=[16*(100000/16)**(i/300) for i in range(301)]
        path(c,[(X(t),Y(gain(N,t))) for t in tt],clr,1.65)
        for t in [16,100,1000,10000,100000]:
            val=float(example.check(example.build(N//2,t)))
            if abs(gain(N,t)-val)>1e-11:raise ValueError('incorrect ratio')
            dot(c,X(t),Y(val),1.7,WHITE,clr,.9)
        label(c,200,Y(N-1)-2.5,'m = '+str(N),7.3,clr,'Helvetica-Bold')
    label(c,110,3,'SP optimum t (log scale)',7.8,GRAY,'Helvetica','center')
    c.restoreState()


def cascade():
    c=new('cascade',171)
    title(c,2,157,'a','One junction pair in the cascade')
    title(c,227,157,'b','Gain over the best series-parallel network')
    oneunit(c)
    curveplot(c,225)
    c.showPage();c.save()


def crossing():
    c=new('crossing',176)
    title(c,2,162,'a','Five strips for six bands')
    title(c,227,162,'b','Profiles after successive strips')
    xp=lambda x:28+22*x
    yp=lambda y:23+21*y
    rows=[0,1,2,4,5,6]
    cols=['#5F7DA0','#0F817D','#BD5621','#0C635A','#304E70']
    anchors=[0,1,2,1,0]
    for j,(a,b) in enumerate(zip(rows,rows[1:])):
        c.setFillColor(HexColor(['#E9EFF5','#DFEFEC','#FAEADD','#DFEFEC','#E9EFF5'][j]))
        c.rect(xp(0),yp(6-b),132,21*(b-a),fill=1,stroke=0)
        label(c,169,yp(6-(a+b)/2)-2.5,'strip '+str(j+1),7.6,cols[j],'Helvetica-Bold')
    for j in range(7):
        path(c,[(xp(j),yp(0)),(xp(j),yp(6))],LIGHT,.5)
        path(c,[(xp(0),yp(j)),(xp(6),yp(j))],LIGHT,.5)
        label(c,xp(j),11,j,7.5,GRAY,'Helvetica','center')
        label(c,21,yp(j)-2.8,j,7.5,GRAY,'Helvetica','right')
    path(c,[(xp(0),yp(0)),(xp(6),yp(6))],GRAY,.9,[2,3])
    path(c,[(xp(0),yp(6)),(xp(0),yp(0)),(xp(6),yp(0))],GRAY,.7)
    for j,(a,b) in enumerate(zip(rows,rows[1:])):
        path(c,[(xp(a),yp(6-a)),(xp(b),yp(6-b))],cols[j],2.4)
        dot(c,xp(a),yp(6-a),2,NAVY)
    dot(c,xp(6),yp(0),2,NAVY)
    dot(c,xp(3),yp(3),3.5,WHITE,GOLD,1.2)
    label(c,8,yp(6)-3,'v',10,NAVY,'Times-Italic','center')
    label(c,xp(6)+9,13,'x',10,NAVY,'Times-Italic','center')
    # Exact slopes of the two sample laws. Their optimal path is v=6-x.
    mats=[[2,8,32,16,4,1],[16,4,1,2,8,32]]
    X=lambda x:255+30*x
    Y=lambda y:23+111*y
    for j in (0,.25,.5,.75,1):
        path(c,[(X(0),Y(j)),(X(6),Y(j))],LIGHT,.55)
        label(c,249,Y(j)-2.6,f'{j:g}',7.5,GRAY,'Helvetica','right')
    for j in range(7):
        path(c,[(X(j),Y(0)-2.5),(X(j),Y(0))],GRAY,.6)
        label(c,X(j),11,j,7.5,GRAY,'Helvetica','center')
    path(c,[(X(0),Y(1.06)),(X(0),Y(0)),(X(6),Y(0))],GRAY)
    label(c,240,Y(1.11)-2,'F',9.5,NAVY,'Times-Italic','center')
    label(c,444,13,'x',10,NAVY,'Times-Italic','center')
    fs=[]
    def integral(values,x):
        return sum(r*max(0,min(x-i,1)) for i,r in enumerate(values))
    for j,(p,a,b) in enumerate(zip(anchors,rows,rows[1:])):
        u=[max(row[i]/row[p] for row in mats) for i in range(6)]
        v=[min(row[i]/row[p] for row in mats) for i in range(6)]
        us=integral(u,a);ue=integral(u,b)
        if abs(ue-us-2*(integral(v,6-a)-integral(v,6-b)))>1e-10:raise ValueError('charge')
        fs.append(lambda x,u=u,us=us,ue=ue:min(1,2-(integral(u,x)-us)/(ue-us)))
    for j in reversed(range(5)):
        vals=[(X(i/500),Y(max([0]+[f(i/500) for f in fs[:j+1]]))) for i in range(3001)]
        step=max(1,len(vals)//1000)
        path(c,vals[::step],cols[j],1.6)
        label(c,X(rows[j+1]),Y(1)+7,str(j+1),7.8,cols[j],'Helvetica-Bold','center')
    c.showPage();c.save()


if __name__=='__main__':
    cascade()
    crossing()

