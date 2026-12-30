"""Optional regression tests against the upstream implementation. Not used in the proof."""
from math import factorial
from pathlib import Path
import sys

from transition import Slab, G, pt, A, exp, r, b, U, P, invert
from bounds import kernel, moments
from slopes import N, Np

upstream = Path(__file__).resolve().parents[1]/"双端结构"
sys.path.insert(0,str(upstream))
import boundary as old
import jets

assert 2*old.G<16**33*factorial(33)
assert 2*old.G<8**37*factorial(37)
assert G%old.G==0
scale = G//old.G


def tighter(old_range,new_range):
    assert old_range.l*scale<=new_range.l<=new_range.h<=old_range.u*scale, (
        old_range.fmt(54),new_range.show(58))


def probe_kernel():
    seeds = {0,1,10**43,old.G//16,old.G//3,old.G,7*old.G,32*old.G}
    points = sorted({sign*x+k for x in seeds for sign in (-1,1) for k in (-1,0,1)})
    for j in points:
        u = pt(j*scale)
        n,nd = kernel(A.axis(u,0,n=1,second=True),True)
        ours = (n.c,nd.c,nd.d[0],nd.hess()[0])
        if j==0: ours = pt(G),pt(-G//2),pt(G)/6,pt(0)
        theirs = jets.Nvals(old.raw(j),3)
        for a,c in zip(theirs,ours): tighter(a,c)
        for a,c in zip(jets.moments(j),moments(u.l)): tighter(a,c)
    print("N through third order and 4 exponential moments:",len(points),"arguments")


def direct(box,e,t):
    h = e+99*e/(1-exp(-e))
    k = h-e
    F = k/(h+N(t))
    x = k/(h-t)
    p = -(F/x)*(F/x)*Np(t)
    d = invert(p,True)
    X = b/d
    S0 = (X*(1-exp(-d))-r)/(X-r)
    S = (F-r)/(x-r)
    w = (box.k-S0)/(S-S0)
    need = r+(x-r)*(box.D-(1-w)*P/(X-r))/w
    target = k/need-h
    y = x+(X-U)*(1-w)*(x-r)/(w*(X-r))
    return target-N((h-target)/2),target-N(h-k/y)


def probe_jets():
    total = 0
    for k in (old.KL,old.KH):
        c = old.Boundary(k)
        b0 = Slab(pt(k.l*scale))
        for de,dt in ((0,0),(1,-1),(-1,1),(1,1),(-1,-1)):
            e,t = old.E0+de*old.RAD,old.T0+dt*old.RAD
            original = c.eval(old.Jet.e(e,True),old.Jet.t(t,True),"ad")
            x = A.axis(pt(e.l*scale),0,second=True)
            y = A.axis(pt(t.l*scale),1,second=True)
            ours = direct(b0,x,y)
            for u,v in zip(original,ours):
                for a,q in zip((u.v,*u.g,*u.h),(v.c,*v.d,*v.hess())):
                    tighter(a,q)
                    total += 1
    print("two original tests, value/gradient/Hessian inclusions:",total)


if __name__=="__main__":
    probe_kernel()
    probe_jets()
