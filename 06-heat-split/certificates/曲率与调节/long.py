"""Exact member of the equal-k, long-train family, including the tiny perturbation.
All heat values below use nominal capacity 2 for D and 1 for R.
Both trains have K_i=x and v_i=x. No floating point operations.
"""
from fractions import Fraction as Q
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"逆流检验"))
from endpoint import expo,interval
if not __debug__: raise RuntimeError("Enable assertions")
N=4096
x=Q(2)
s=Q(3,2)
t=Q(3,4)

def score(first):
    # First-only or constant hot temperature (1).
    p=f=y=Q(0)
    for i in range(N):
        h=int(not first or i==0)
        w=(y+h)/2
        f=((y+w)/2-f)/2
        p+=f
        y=w
    return p

def train(w):
    # G = w*(1-a^n); T = w*(1-a)*a^(n-1); temperature probes use AMTD.
    r=2/(1+3*w)
    a=1-r
    ap=3*r*r/2
    z=a**(N-1)
    return (w*(1-a*z),1-z*(a+w*N*ap),
            w*r*z,z*(r-w*ap+w*r*(N-1)*ap/a))

def mag(q):
    q=abs(q)
    j=0
    while q<1:
        q*=10
        j-=1
    while q>=10:
        q/=10
        j+=1
    return interval(q).show(6)+'e'+str(j)

def main():
    assert x*(1-t)==s-1
    P=score(False)
    p=score(True)
    b=p/P
    A,A1,B,B1=train(t)
    R,R1,_,_=train(s)
    G,G1,T,T1=train(Q(1))
    d=(A1-R1)/(b*A1-B1)
    c=1-b*d
    assert 0<d<c/4 and c*P+d*p==P
    assert c*A1+d*B1==R1
    start=G1-(c*G1+d*T1)
    assert start>0
    base=(x*c+1)*G+x*d*T
    pred=x*(c*A+d*B)+R-base
    assert pred>0 and (c+d)*Q(8,13)<c
    # Exact counterflow deficits at the two endpoints. Equation for F
    # uses u=1-1/w. At 3/4 the first cold rise is below 8/13.
    e=expo(Q(1,3))
    aD=1-1/(t*(1+e/(3*(e-1))))
    aR=1-1/(s*(1+1/(3*(e-1))))
    assert 0<aD.lo<=aD.hi<Q(2,5) and aR.lo>Q(319,500)
    loss_upper=(s-1)*b*d+(x*c+1)*Q(1,2)**N-s*Q(319,500)**N+x*t*d*Q(2,5)**(N-1)
    assert loss_upper<0 and loss_upper< -10*x*start
    print("n =",N,"per train. c = 1 - b d. d =",mag(d))
    print("b =",interval(b).show(13)," 1-c =",mag(1-c))
    print("AMTD gain (not percentage)",mag(pred))
    print("LMTD gain below",'-'+mag(-loss_upper))
    print("Positive best LMTD gain below",mag(x*start))
    print("Ratio below",interval(loss_upper/(x*start)).show(6))
    print("PASS. Common k=1, both nominal scores and AMTD final marginals equal.")
if __name__=="__main__":main()
