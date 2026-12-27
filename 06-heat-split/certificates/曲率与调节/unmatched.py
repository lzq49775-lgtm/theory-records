"""An unequal-capacity 3+1 example. Same nominal zero of the printed
temperature rule under both heat laws. Opposite true directional derivatives.
All transcendental enclosures use the earlier rational Taylor remainder.
"""
from fractions import Fraction as Q
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"逆流检验"))
from endpoint import I,interval as pt
from plant import expbox
if not __debug__:raise RuntimeError("Enable assertions")

def train(inlets,w,h,exact):
    # h=1/v, K=2/(3-h), giving the same AMTD fraction at every stage.
    w=pt(w)
    h=pt(h)
    k=2/(3-h)
    z=k*(1/w-h)
    if exact:
        E=expbox(z)
        L=z*E/(E-1)
        slope=E*(E-1-z)/((E-1)*(E-1))
        F=1/(h+L/k)
    else:
        slope=pt(Q(1,2))
        F=2*w/(1+3*w)
    r=F/w
    y=a=g=p=pt(0)
    gaps=[]
    for H in inlets:
        u=H-y
        gaps.extend([(1-r)*u,(1-h*F)*u])
        g=(1-r)*g+r*y+r*r*slope*u
        old=y
        y=y+r*u
        a=r*(y+old-a)
        p=p+a
    assert max(abs(z.lo),abs(z.hi))<Q(1,3)
    assert all(e.lo>Q(7,4) for e in gaps)
    return p,g,w*y
def plant(delta,h,exact):
    A=train([4,20,40],1-delta,Q(3,4),exact)
    B=train([89],1+delta,h,exact)
    return B[0]-A[0],B[1]-A[1],A[2]+B[2]
def main():
    l,r=Q(6,5),Q(121,100)
    assert plant(0,l,True)[0].lo>0>plant(0,r,True)[0].hi
    for _ in range(65):
        mid=(l+r)/2; v=plant(0,mid,True)[0]
        if v.lo>0:l=mid
        elif v.hi<0:r=mid
        else:raise ArithmeticError("score root")
    h=I(l,r)
    print("Counterflow nominal equal-score root h=1/v_B",h.show(17))
    for law in [False,True]:
        p,g,R=plant(0,h,law)
        print("Exact counterflow" if law else "AMTD","original score A",train([4,20,40],1,Q(3,4),law)[0].show(12))
        print("B - A true derivative",g.show(12),"nominal duty",R.show(10))
        assert p.lo<=0<=p.hi
        if law: assert g.hi<0
        else: assert p==pt(0) and g==pt(Q(1,4))
        # Verify opposite derivative signs for the proper optimum and
        # feasibility on the full interval [-.03,.03].
        assert plant(Q(-3,100),h,law)[1].lo>0>plant(Q(3,100),h,law)[1].hi
        a,b=(Q(-3,100),Q(0)) if law else (Q(0),Q(3,100))
        for _ in range(49):
            c=(a+b)/2
            u=plant(c,h,law)[1]
            if u.lo>0:a=c
            elif u.hi<0:b=c
            else:raise ArithmeticError("optimum root")
        t=I(a,b)
        print("optimal q",t.show(14),"gain in ppm",(10**6*(plant(t,h,law)[2]/R-1)).show(6))
        if not law:qA=t
    print("LMTD at AMTD optimum (ppm)",(10**6*(plant(qA,h,True)[2]/R-1)).show(6))
    print("PASS. Equal nominal scores separately for both laws, opposite optimum directions.")
if __name__=="__main__":main()
