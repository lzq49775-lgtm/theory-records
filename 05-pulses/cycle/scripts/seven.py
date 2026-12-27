"""Short seven-increment rule. Exact, standard library only.

The minimality test is restricted to positive integer weights cancelling the
slope, with uniform absolute *modal* ripple at most 1/20000 after division by
the sum. It does not optimize arbitrary estimators, or rounded instruments.
"""
from fractions import Fraction as Q
from math import prod, ceil, floor, comb
from itertools import combinations
from functools import lru_cache

WEIGHTS=(1,14,66,143,156,83,17)
EPS=Q(1,20000)
GRID=tuple(Q(j,100) for j in (5,15,24,39,52,68,82,94,97))

def need(ok):
    if not ok:raise ArithmeticError("certificate failure")

def enclose(b,k=0):
    if max(map(abs,b))<=sum(WEIGHTS)*EPS:
        return 1
    need(k<30)
    v=[b]
    while len(v[-1])>1:
        v.append([(a+c)/2 for a,c in zip(v[-1],v[-1][1:])])
    return enclose([x[0] for x in v],k+1)+enclose([x[-1] for x in v[::-1]],k+1)

def poly(q,z):
    return sum(v*z**i for i,v in enumerate(q))

# A balanced integer vector has generating polynomial z(1+z)Q(z).
# Given the first k coefficients, the quotient after removing this prefix
# and dividing by z^k has degree <= 5-k. Interpolate its value at 0.
@lru_cache(None)
def stencil(k):
    data=[]
    for knots in combinations(GRID,5-k):
        pts=(1,)+tuple(-x for x in knots)
        w=[prod(y/(y-z) for y in pts if y!=z)/Q(z)**k for z in pts]
        radius=sum(abs(v)*2*EPS/(x*(1-x)) for x,v in zip(knots,w[1:]))
        terms=[sum(v*z**j for v,z in zip(w,pts)) for j in range(k)]
        data.append((w[0],terms,radius))
    return sorted(data,key=lambda row:row[2])

def possible(s,q,counts):
    k=len(q)
    counts[k]+=1
    if k==6:
        need(sum(q)==s)
        if q[-1]>0 and all(abs(x*(1-x)*poly(q,-x))<=2*s*EPS for x in (Q(i,100) for i in range(1,100))):
            yield q
        return
    lo=1-(q[-1] if q else 0)
    hi=2*s-6-(q[-1] if q else 0)
    for a,b,c in stencil(k):
        mid=a*s-sum(y*v for y,v in zip(b,q))
        lo=max(lo,ceil(mid-c*s))
        hi=min(hi,floor(mid+c*s))
        if lo>hi:return
    for v in range(lo,hi+1):
        yield from possible(s,q+(v,),counts)

def check():
    w=WEIGHTS
    n=len(w)
    need(n==7 and sum(w)==480 and sum(w[::2])==sum(w[1::2]))
    q=(1,13,53,90,66,17)
    need(tuple(x+y for x,y in zip((0,)+q,q+(0,)))==w)
    b=[sum(Q((-1)**j*w[j-1]*comb(i,j),comb(n,j)) for j in range(1,i+1)) for i in range(n+1)]
    print("Bernstein leaves",enclose(b))
    d=Q(201,2000)
    risk=(20*EPS+2*d)/(20+2*d)
    need(risk==Q(202,20201)<Q(1,100))
    print("Seven half-cycles, guaranteed risk",risk)
    counts=[0]*7
    for s in range(4,240):
        witness=next(possible(s,(),counts),None)
        if witness:raise ArithmeticError((s,witness,counts))
    print("No smaller weight sum passed the necessary constraints. Prefix counts",counts)
    need(q in list(possible(240,(),counts)))
    print("Positive integer optimum for 50 ppm symmetric modal ripple and zero slope response: 480")

if __name__=="__main__":check()
