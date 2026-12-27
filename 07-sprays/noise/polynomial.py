"""Exact polynomial helpers copied from ../front/verify.py."""
import math
from math import comb
from functools import lru_cache
from fractions import Fraction as Q
def require(ok,msg):
    if not ok:
        raise ValueError(msg)

def add(*polys):
    out=[0]*max(map(len,polys))
    for p in polys:
        for j,v in enumerate(p):
            out[j]+=v
    return out

def mul(p,q):
    out=[0]*(len(p)+len(q)-1)
    for i,v in enumerate(p):
        for j,w in enumerate(q):
            out[i+j]+=v*w
    return out

def scale(q,factor):
    return [factor*x for x in q]

def lincomb(c,V):
    require(len(c)==len(V),'coefficient count')
    return add(*(scale(p,x) for x,p in zip(c,V)))

def integer_poly(c):
    D=math.lcm(*(Q(x).denominator for x in c))
    return [int(x*D) for x in c]

@lru_cache(None)
def cheb(k):
    # The polynomial coordinate is t=z-1/2, with -1+2t in [-1,1].
    T=[[1],[-1,2]]
    for j in range(2,k+1):
        T.append(add(mul([-2,4],T[-1]),scale(T[-2],-1)))
    return T

def bern(p):
    """Bernstein coefficients on [0,1] multiplied by a common positive integer."""
    c=integer_poly(p)
    n=len(c)-1
    D=math.lcm(*(comb(n,j) for j in range(n+1)))
    a=[v*(D//comb(n,j)) for j,v in enumerate(c)]
    return [sum(a[j]*comb(i,j) for j in range(i+1)) for i in range(n+1)]

def split(c,t=Q(1,2)):
    """de Casteljau, exact, two children independently scaled by positive constants."""
    u,v=t.numerator,t.denominator
    L,R=[],[]
    while c:
        L.append(c[0]*v**(len(c)-1))
        R.append(c[-1]*v**(len(c)-1))
        c=[(v-u)*x+u*y for x,y in zip(c,c[1:])]
    return L,R[::-1]

def certify(polys,depth=0):
    """On each subinterval at least one polynomial in the tuple must be nonnegative."""
    if any(min(p)>=0 for p in polys):
        return 1,depth
    require(not all(p[0]<0 for p in polys) and not all(p[-1]<0 for p in polys),'invalid envelope')
    require(depth<36,'unresolved subinterval')
    children=[split(p) for p in polys]
    L,a=certify([c[0] for c in children],depth+1)
    R,b=certify([c[1] for c in children],depth+1)
    return L+R,max(a,b)

def out(x,up=False,digits=16):
    # Directed decimal printing, without converting a bound to float.
    D=10**digits
    n=math.ceil(x*D) if up else math.floor(x*D)
    return f"{n//D}.{n%D:0{digits}d}"


