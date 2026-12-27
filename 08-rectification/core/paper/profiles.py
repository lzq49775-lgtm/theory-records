"""Two different conductivity pairs with one exact budget curve."""
import sys
from fractions import Fraction as Q
from figures import HERE, new, path, label, dot, title, TEAL, GOLD, NAVY, GRAY, LIGHT, WHITE
sys.path.insert(0,str(HERE.parent))
import curve


def profile(c,x=0,y=0,k=1):
    c.saveState()
    c.translate(x,y)
    c.scale(k,k)
    step=curve.build(4,5)
    cont=curve.build(4,5,True)
    if curve.check(step)!=curve.check(cont) or step["materials_and_weights"]!=cont["materials_and_weights"]:
        raise ValueError("different optima")
    for smooth in (False,True):
        left=258 if smooth else 28
        base=25
        width=188
        scale=109/(16.6 if smooth else 3.25)
        xx=lambda t: left+width*t/4
        yy=lambda v: base+scale*v
        ticks=[1,4,8,12,16] if smooth else [Q(1,3),1,2,3]
        for v in ticks:
            height=yy(float(v))
            path(c,[(left,height),(left+width,height)],LIGHT,.5)
            label(c,left-5.5,height-2.7,str(v),8,GRAY,"Helvetica","right")
        for j in range(5):
            path(c,[(xx(j),base),(xx(j),base+109)],LIGHT,.6)
            label(c,xx(j),base-12,j if smooth else 3*j,8,GRAY,"Helvetica","center")
        path(c,[(left,base+109),(left,base),(left+width,base)],GRAY,.7)
        for j in range(4):
            names=["U","V"] if j%2==0 else ["V","U"]
            colors=[TEAL,GOLD] if j%2==0 else [GOLD,TEAL]
            if smooth:
                high=[(xx(j+t/80),yy(1+240*((t/80)*(1-t/80))**2)) for t in range(81)]
                low=1
                label(c,xx(j+.5),yy(9.2),names[1],8.5,colors[1],"Helvetica-Bold","center")
                label(c,xx(j+.5),yy(2.4),names[0],8.5,colors[0],"Helvetica-Bold","center")
            else:
                high=[(xx(j),yy(3)),(xx(j+1),yy(3))]
                low=1/3
                label(c,xx(j+.5),yy(2.5),names[1],8.5,colors[1],"Helvetica-Bold","center")
                label(c,xx(j+.5),yy(.58),names[0],8.5,colors[0],"Helvetica-Bold","center")
            path(c,[(xx(j),yy(low)),(xx(j+1),yy(low))],colors[0],2.1)
            path(c,high,colors[1],2.1)
        if smooth:
            for j in range(5):
                dot(c,xx(j),yy(1),1.85,WHITE,NAVY,.7)
    c.restoreState()


def main():
    c=new("profiles",157)
    title(c,2,145,"a","Step laws, width 3")
    title(c,235,145,"b","Smooth laws, width 1")
    profile(c)
    for x in (122,352):
        label(c,x,1.7,"Temperature above the common band",8,GRAY,"Helvetica","center")
    c.showPage()
    c.save()


if __name__=="__main__":
    main()

