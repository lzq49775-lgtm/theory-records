"""Finite, equal-score obstructions to using an excessive interpolation fraction.
All inputs except exp(u) are rational. Only compare analytically bounded secants.
All stages share a single relative k=K/x within each plant.
"""
from fractions import Fraction as Q
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"逆流检验"))
from endpoint import expo,interval as pt
from rule import sharp
if not __debug__:raise RuntimeError("Enable assertions")
def example(k,band,alpha,s,L,n):
    k,band,alpha,s,L=map(Q,(k,band,alpha,s,L))
    assert sharp(k,band)[1]<alpha<=1
    t=1-(s-1)/L
    assert 0<t<1<s and max(k*(1-1/s),k*(1/t-1))<=band
    r=lambda w: 2*k/(k+(k+2)*w)
    assert r(t)<1 and s*r(s)<1
    # R is a single exchanger with inlet temperature 1.
    p=r(1)**2/2
    z=1+alpha*(s-1)
    w=k*(1-1/z)
    assert 0<w<=1
    F=1/(1+(w/k)/(expo(w)-1))
    cL=(F-r(1))/(z-1)
    c=r(1)*r(s)/2
    assert 0<cL.hi<c<p
    # Unit constant donor inlets, plus a last-stage perturbation.
    P=h=b=Q(0)
    for _ in range(n):
        y=h+r(1)*(1-h)
        b=r(1)*((h+y)/2-b)
        P+=b
        h=y
    def G(w):
        a=r(w)
        return 1-(1-a)**n-n*a*(1-a/2)*(1-a)**(n-1)
    for optimal in [False,True]:
        d=r(s)**2/2 if optimal else (cL.hi+c)/2
        # Shorten the non-critical rational inputs if needed.
        if not optimal:d=Q(int(d*10**15),10**15)
        w=t if optimal else Q(1)
        j=r(w)**2/2
        A=(j-d)/(P*j/p-G(w))
        B=1-P*A/p
        assert A>0 and B>0
        assert A*P+B*p==p
        d0=A*G(Q(1))+B*p
        d1=A*G(t)+B*r(t)**2/2
        assert 0<d0<d1<c
        # Actual gain is <= alpha*(s-1)*(cL-d0). AMTD prediction is
        # >= (s-1)*(c-d1). Both sides use strict concavity of the donor.
        assert c-d1>cL.hi-d0
        if optimal:
            assert d1==r(s)**2/2
        else:
            assert d0>cL.hi
        print("opt" if optimal else "cmp",k,band,alpha,s,L,n,
              pt(A).show(9),pt(B).show(9),
              "margin",pt(c-d1-cL.hi+d0).show(10))
if __name__=="__main__":
    print("type k delta alpha s x_D n_D A B lower bound on chord deficit per transferred unit")
    example(7,"1/3","0.322","1.049",10000,3)
    example(7,2,"0.299","1.399999",10**7,4)
    example(1,2,"0.8",12,10**7,260)
    print("PASS. Excessive steps fail even at nominal equal scores with a common k.")
