"""Certified worst recovery gain at a finite length (AMTD, open comparison).
Python >=3.10. Stored certificates: standard library only. Generating a new
proposal: mpmath 1.3, then exact rational checks. No plant or network I/O.
"""
from math import comb
from pathlib import Path
from fractions import Fraction as F
import argparse, csv
if not __debug__: raise RuntimeError("Run Python without -O")
HERE=Path(__file__).resolve().parent
CAND=HERE/"witness.csv"
PREC=20
SCALE=10**PREC
STEP=10**44
ROOT=10**35

def fmt(i):
    return f"{i//SCALE}.{i%SCALE:0{PREC}d}"

def coeffs(n):
    # Ascending coefficients of 2p_n.
    P=[0]*(n+3)
    b=[0]*(n+3)
    for j in range(1,n+1):
        v=[-u for u in b]
        v[0]+=2; v[j-1]-=1; v[j]-=1
        b=[v[0]]+[v[k]-v[k-1] for k in range(1,n+3)]
        P=[u+w for u,w in zip(P,b)]
    return P

def donor_poly(n,a,m):
    # Numerator q*(2 h) + a*(1+q)*(1-q^n) - m*q*(2p), divided by 1-q.
    # Inputs scaled by integer denominators. Coefficients in ascending order.
    P=coeffs(n)
    assert P[-1]==0
    V=[0]*(n+3)
    e=a.denominator*m.denominator
    V[1]+=2*e; V[n]-=e; V[n+1]-=e
    for i in (0,1):
        V[i]+=a.numerator*m.denominator
        V[i+n]-=a.numerator*m.denominator
    for j,b in enumerate(P[:-1]): V[j+1]-=b*m.numerator*a.denominator
    # For q in (0,1), divide out the positive common factor 1-q.
    for j in range(1,len(V)): V[j]+=V[j-1]
    assert V.pop()==0
    return V

def positive_split(V,t):
    # Homogeneous Bernstein coefficients, scaled by binomial(N,i).
    N=len(V)-1
    buf=[0]*(N+1)
    for j,v in enumerate(V):
        if not v: continue
        c=1
        for i in range(j,N+1):
            buf[i]+=v*c
            c=c*(N-i)//(i+1-j)
    # Common positive denominator. De Casteljau, one split at rational t.
    # Multiplication by N! / binomial(N,i) avoids fractions.
    import math
    fact=math.factorial(N)
    row=[v*(fact//comb(N,i)) for i,v in enumerate(buf)]
    s=t.numerator; r=t.denominator-s
    assert s>0 and r>0
    for j in range(N,-1,-1):
        if row[0]<=0 or row[-1]<=0:
            raise ArithmeticError("donor coefficients inconclusive, refine proposal")
        row=[r*w+s*u for w,u in zip(row,row[1:])]
    return 2*N+1

def floor_root(a,m):
    # Greatest integer u with (u / ROOT)^(m+1) <= a / (2m).
    x,y=0,ROOT
    rhs=a.numerator*ROOT**(m+1)
    mult=2*m*a.denominator
    assert 0<rhs<mult*ROOT**(m+1)
    while x+1<y:
        k=(x+y)//2
        if mult*k**(m+1)<=rhs: x=k
        else: y=k
    assert mult*x**(m+1)<=rhs<mult*y**(m+1)
    return x

def cap(a,m):
    if a>=2*m: return F(0)
    x=floor_root(a,m)
    # B is decreasing in x, so round x down, then the result up.
    v=F(2,m)*(1-F((m+1)*ROOT-m*x,ROOT)*F(x,ROOT)**m)
    return F(-((-v.numerator*ROOT)//v.denominator),ROOT)

def receiver_cap(n,a):
    largest=F(0); selected=None; tested=0
    for m in range(2,n,2):
        if F(2,m)<=largest: break  # all remaining values bounded by 2/m
        v=cap(a,m); tested+=1
        if v>largest: largest=v; selected=m
    assert largest>0
    return largest,selected,tested


def lower(n,m,q,y):
    # Limiting pair, approached by strictly feasible equipment (see proof).
    assert 0<q<1 and 0<y<1 and 0<m<n and m%2==0
    r=1-q
    p=n*r/(1+r)-q*(1+q)*(1-q**n)/2-r**3*q*(1-(-r)**n)/(2*(1+r)**2)
    assert p>0
    if n<=16:
        b=naive=0
        for j in range(1,n+1):
            b=r*(1-(1+q)*q**(j-1)/2-b)
            naive+=b
        assert p==naive
    gd=(1-(1+q)*q**(n-1)/2)/p
    cd=(1+q)*(1-q**n)/(2*q*p)
    gr=2*(1-y**m)/m
    cr=(1-y)/(m*y)
    return (gr-gd)/(cd+cr)

def prove(n,m,qi,yi):
    assert n>=3
    q,y=F(qi,STEP),F(yi,STEP)
    low=lower(n,m,q,y)
    lower_int=(low.numerator*SCALE)//low.denominator
    assert lower_int>0
    # Strict control coefficients give an interval of one or two final units.
    for add in (1,2):
        hi=F(lower_int+add,SCALE)
        sep,top,tested=receiver_cap(n,hi)
        sep=max(sep,F(2,n))   # also includes A_n
        try:
            count=positive_split(donor_poly(n,hi,sep),q)
            # Certify the active receiver throughout the bracket, not only at hi.
            assert top==m and 0<hi<2*m
            v=F(2,m)*(1-y**m-hi*(1-y)/(2*y))
            assert v>F(2,n)
            lo=F(lower_int,SCALE)
            for k in range(2,n,2):
                if F(2,k)<v: break
                if k!=m: assert cap(lo,k)<v
            return lower_int,lower_int+add,top,tested,count
        except ArithmeticError:
            if add==2: raise
    raise AssertionError("no certificate")

def propose(n):
    # Floating arithmetic proposes a near-tangent split and active even length.
    # It is never relied on for optimality or enclosure.
    from mpmath import mp
    mp.dps=79
    def slope(q,a):
        r=1-q
        p=n*r/(1+r)-q*(1+q)*(1-q**n)/2-r**3*q*(1-(-r)**n)/(2*(1+r)**2)
        return (1-(1+q)*q**(n-1)/2+a*(1+q)*(1-q**n)/(2*q))/p
    def trial(m,a):
        if a>=2*m: return 0
        y=(a/(2*m))**(1/(1+m))
        return 2/m*(1-(m+1)*y**m+m*y**(m+1))
    def gap(a):
        l,h=1e-5,.94
        for _ in range(68):
            u=(2*l+h)/3;v=(l+2*h)/3
            if slope(u,a)<slope(v,a): h=v
            else: l=u
        q=(l+h)/2
        M,m=max((trial(j,a),j) for j in range(2,n,2))
        return slope(q,a)-M,q,m
    l,h=0.,float(n)
    for _ in range(54):
        a=(l+h)/2
        z,q,m=gap(a)
        if z<0: l=a
        else: h=a
    def rec(a):
        y=mp.root(a/(2*m),m+1)
        return mp.mpf(2)/m*(1-(m+1)*y**m+m*y**(m+1))
    q,a=mp.findroot(lambda q,a: (slope(q,a)-rec(a),mp.diff(lambda u:slope(u,a),q)),(q,a))
    y=mp.root(a/(2*m),m+1)
    return n,m,int(mp.nint(q*STEP)),int(mp.nint(y*STEP))

def rows():
    with CAND.open(encoding="utf8") as f:
        yield from (tuple(int(x) for x in line) for line in list(csv.reader(f))[1:])

def show(n,m,q,y):
    lo,hi,top,tested,count=prove(n,m,q,y)
    print(f"{n:4d}  {m:3d}   [{fmt(lo)}, {fmt(hi)}]   {top:3d} {tested:3d} {count:4d}",flush=True)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("n",type=int,nargs="*",help="optional maximum lengths, default rechecks stored witnesses")
    args=p.parse_args()
    records=list(rows())
    stored={row[0]:row for row in records}
    assert stored and len(records)==len(stored) and all(n>=3 for n in stored)
    print("   n    m    certified interval for sup G                             cap tested signs")
    for n in (args.n or sorted(stored)):
        if n<1: p.error("length must be positive")
        if n<3:
            print(n,"exactly zero, by concavity and score equality")
        else:
            show(*(stored[n] if n in stored else propose(n)))
    print("PASS. The proof uses the envelope theorem and integer/rational tests.")
if __name__=="__main__":
    main()
