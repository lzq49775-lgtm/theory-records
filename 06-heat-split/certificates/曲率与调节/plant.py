"""A corrected AMTD optimum can lose counterflow duty.
Python 3.10+, fractions only, all signs and reported enclosures are rigorous.
Run from any directory. Numbers in ppm are measured from nominal recovery.
"""
from fractions import Fraction as Q
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"逆流检验"))
from endpoint import I, interval as pt, expo
if not __debug__: raise RuntimeError("Enable Python assertions")

HA=[Q(12),Q(24),Q(108)]
HB=[Q(2433,16)]
K=Q(7)
TOP=Q(37,1000)
D=10**19

def expbox(z):
    if z.hi<0:return expbox(-z).reciprocal()
    assert z.lo>0
    return I(expo(z.lo,23).lo,expo(z.hi,23).hi)
def model(H,s,exact):
    z=K*(1/s-1)
    if not exact or z.lo==z.hi==0:
        r=2*K/(K+(2+K)*s)
        l=pt(Q(1,2))
    else:
        e=expbox(z)
        r=K/(s*(K+z*e/(e-1)))
        l=e*(e-1-z)/((e-1)*(e-1))
    Fp=r*r*l
    a=p=v=g=pt(0)
    gaps=[]
    for h in H:
        u=h-v
        assert u.lo>0
        gaps.extend([(1-r)*u,(1-s*r)*u])
        w=v+r*u
        a=r*(w+v-a)
        p=p+a
        g=(1-r)*g+r*v+Fp*u
        v=w
    assert min(x.lo for x in gaps)>0
    return s*v,g,p,min(x.lo for x in gaps)
def net(q,exact):
    a,b=[model(H,1+t*q,exact) for H,t in [(HA,-1),(HB,1)]]
    return a[0]+b[0],b[1]-a[1],a[2]-b[2],min(a[3],b[3])
def root(exact):
    a,b=0,int(TOP*D)
    assert net(pt(Q(a,D)),exact)[1].lo>0 and net(pt(Q(b,D)),exact)[1].hi<0
    while a+1<b:
        m=(a+b)//2
        g=net(pt(Q(m,D)),exact)[1]
        if g.lo>0:a=m
        elif g.hi<0:b=m
        else:raise ArithmeticError("ambiguous derivative")
    return I(Q(a,D),Q(b,D))
def main():
    v0,g0,p0,_=net(pt(0),False)
    assert p0==pt(0) and g0==pt(Q(6*343,512))
    assert net(pt(0),True)==net(pt(0),False)
    print("Nominal. H_A =",[int(h) for h in HA],"H_B =",HB[0],"v=1, K=7.")
    print("Score",model(HA,pt(1),False)[2].lo,"duty",v0.lo,"slope along transfer",g0.lo)
    # On [0, TOP], both terminal differences fall on the donor as flow falls
    # except for the hot-end factor. Bound the smaller one at the low endpoint.
    # On the single receiver the cold-end factor is bounded at the high rate.
    for exact in [False,True]:
        assert net(pt(TOP),exact)[3]>Q(5,4)
    # z lies between -0.27 and 0.27. The AMTD pair has the larger ratio.
    z=K*TOP/(1-TOP)
    assert z<Q(27,100) and (2+z)/(2-z)<Q(4,3) and expo(z).hi<Q(4,3)
    # For either pair, use u=|B-A|/(B+A) and atanh(u)/u.
    u=z/2
    err=u*u/3+u**4/(5*(1-u*u))
    assert err<Q(31,5000)
    print("Whole path to q=0.037. Minimum gap > 1.25, maximum ratio < 4/3, mean excess <",pt(err).show(10))
    a,b=root(False),root(True)
    assert 0<b.lo<=b.hi<a.lo<=a.hi<TOP
    print("q_A",a.show(18),"q_L",b.show(18))
    def gain(t,exact):
        return 10**6*(net(t,exact)[0]/v0-1)
    tau=K*(1+K)/(3*(K+2))
    step=2/(2+tau)
    for label,t in [("AMTD optimum",a),("LMTD optimum",b),("damped AMTD",step*a)]:
        print(label,"q",t.show(14))
        print("   ppm (AMTD)",gain(t,False).show(8),"(LMTD)",gain(t,True).show(8))
    assert gain(a,False).lo>317 and gain(a,True).hi<-291
    assert gain(b,True).lo>108 and gain(step*a,True).lo>0
    print("LMTD gains ratio for full move",(gain(a,True)/gain(b,True)).show(8))
    print("PASS. Exact signs at both optima and strict common feasibility.")
if __name__=="__main__":main()
