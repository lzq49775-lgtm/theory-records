"""Rigorous equal-outlet checks, Python 3.10+ standard library.
See README.md for the model and the uniqueness proof.
"""
from fractions import Fraction as Q
from math import ceil, floor
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"逆流检验"))
from endpoint import I, interval as pt, expo, require


def box(x):
    D=10**76
    x=pt(x)
    return I(Q(floor(D*x.lo),D),Q(ceil(D*x.hi),D))


def expv(x):
    # Range reduction and a Taylor series with a geometric tail.
    def e(t):
        if t==0: return pt(1)
        if t<0: return e(-t).reciprocal()
        if t>1:
            y=e(t/2)
            return box(y*y)
        return box(expo(t,65))
    x=box(x)
    return box(I(e(x.lo).lo,e(x.hi).hi))


def logv(x):
    x=Q(x)
    require(x>0,"log domain")
    if x<1: return -logv(1/x)
    if x>2: return logv(2)+logv(x/2)
    t=(x-1)/(x+1)
    n=86
    lo=2*sum(t**(2*j+1)/(2*j+1) for j in range(n))
    return box(I(lo,lo+2*t**(2*n+1)/((2*n+1)*(1-t*t))))


def stats(b):
    a=expv(-pt(b))
    r=1-a
    t=b/r
    d=t-1
    E=expv(d)
    sign=d*(1-a*t)-(E-t)
    return sign,r,t,a/r*(1-t/E),a*d/r,b/d


def global_limit():
    l=Q("1.274510419457473674464444034076008824412211080556350281368748")
    h=l+Q(1,10**60)
    require(stats(l)[0].lo>0 and stats(h)[0].hi<0,"critical signs")
    b=I(l,h)
    _,r,t,g,w,u=stats(b)
    require(0<r.lo<r.hi<1 and 1<u.lo and 0<w.lo<w.hi<1,"critical regime")
    require(g.lo>Q("0.06990551024253262762") and g.hi<Q("0.06990551024253262763"),"value")
    for name,value in [("b",b),("common cold outlet r",r),("t",t),("gain over initial",g),
                       ("loss over optimum",g/(1+g)),("receiver nominal weight",w),
                       ("receiver relative rate",u)]:
        print(name,value.show(31))
    print("PASS. A width-1e-60 bracket for the unique stationary point.")


def equipment(c):
    # c = B/A at nominal. The normalized hot inlet is 1.
    r=Q(7,10)
    c=Q(c)
    require(c>0 and c!=1 and (1-r)*c<1,"finite hot capacity")
    k=r*logv(c)/((1-r)*(c-1))
    v=r/(1-(1-r)*c)
    require(k.lo>0 and v>r,"positive hardware")
    return k,v


def unit(equip,u):
    k,v=equip
    u=pt(u)
    z=box(k*(1/u-1/v))
    require(z.lo>0 or z.hi<0,"use a divided difference at zero")
    e=expv(z)
    L=box(z*e/(e-1))
    dL=box(e*(e-1-z)/((e-1)*(e-1)))
    F=box(1/(1/v+L/k))
    r=F/u
    p=box(r*r*dL)
    A,B=1-r,1-F/v
    require(min(A.lo,B.lo,F.lo,p.lo)>0 and p.hi<r.lo,"physical signs")
    return F,p,A,B,z


def plant(name,cR,cD,X,lower,goal,gap):
    eR,eD=equipment(cR),equipment(cD)
    def pair(q):
        R=unit(eR,1+pt(q))
        D=unit(eD,1-pt(q)/X)
        return R[0]+X*D[0],R[1]-D[1],R,D
    l=Q(lower)
    h=l+Q(1,10**39)
    require(0<l<h<X and pair(l)[1].lo>0 and pair(h)[1].hi<0,"marginal signs")
    q=I(l,h)
    v0=Q(7,10)*(1+X)
    val,deriv,R,D=pair(q)
    require(deriv.lo<=0<=deriv.hi and val.lo>v0,"positive improvement")
    gain=val/v0-1
    require(gain.lo>Q(goal) and gain.hi<Q(goal)+Q(1,10**18),"gain")
    # Each terminal gap is monotone along a unidirectional transfer.
    _,g0,R0,D0=pair(0)
    require(g0.lo>0 and R0[0].lo<=Q(7,10)<=R0[0].hi and
            D0[0].lo<=Q(7,10)<=D0[0].hi,"initial equality and gradient")
    require(min(x.lo for s in [R,D,R0,D0] for x in s[2:4])>Q(gap,100),"gaps")
    require(logv(cD).hi<D[4].lo<D[4].hi<R[4].lo<R[4].hi<logv(cR).lo,"ratio ordering")
    print("\n"+name,"B/A at nominal",cR,cD,"nominal rates 1 and",X)
    for a,x in zip(["receiver normalized UA","donor normalized UA"],(eR,eD)):
        print(a,x[0].show(15),"hot ratio",x[1])
    print("transfer",q.show(28),"initial derivative",g0.show(14))
    print("nominal kW",v0*100,"optimal kW",(100*val).show(20))
    print("gain percent",(100*gain).show(19),"minimum gaps >",gap,"K")
    print("final z receiver",R[4].show(13),"donor",D[4].show(13))


if __name__=="__main__":
    global_limit()
    plant("Wider ratios",Q(3),Q(1,20),2,"0.379424577092001828683941995171937664062",
          "0.026899841269131363",1)
    plant("Narrow ratios",Q(7,5),Q(5,7),1,"0.053263900508461188546766573080357031519",
          "0.001047185349751641",20)
    print("PASS. Common inlet difference 100 K. Marginal signs, gains and strict gaps.")
