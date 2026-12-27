"""Select and certify the best ring for a positive rational coherence.
Reuses integer interval arithmetic from the independent crossing audit.
Only standard Python 3.10+ is needed. The proof of unimodality is in section 1.
"""
from fractions import Fraction as Q
from pathlib import Path
from functools import lru_cache
import sys,argparse,math,importlib.util
source=Path(__file__).resolve().parents[1]/"核验"/"AllRangeReview"/"direct.py"
sp=importlib.util.spec_from_file_location("crossing_audit",source)
cert=importlib.util.module_from_spec(sp)
sys.modules[sp.name]=cert
sp.loader.exec_module(cert)
Box,S,box=cert.Box,cert.S,cert.box

def require(ok,explanation):
    if not ok:raise ArithmeticError(explanation)

def enclose(t):
    q=Q(t)*S
    return Box(q.__floor__(),q.__ceil__())

def print_bounds(b,d=14):
    if not 0<=d<=32:raise ValueError("invalid precision")
    den=10**(32-d)
    def term(x):
        a,b=divmod(abs(x),10**d)
        return ("-" if x<0 else "")+str(a)+(f".{b:0{d}d}" if d else "")
    return "["+term(b.lo//den)+", "+term(-(-b.hi//den))+"]"

@lru_cache(maxsize=2048)
def angle(n):
    if n==3:return box(3).root()/2,box(1)/2
    if n==4:
        t=box(2).root()/2
        return t,t
    if n<3:raise ValueError("at least 3 states")
    return cert.trig(cert.PI/n)

def ah(x):
    mul=1
    while 2*x.hi>S:
        require(x.hi<S and mul<2**12,"atanh argument not resolved")
        x=x/(1+(1-x*x).root())
        mul*=2
    return mul*cert.atanh_small(x)

def best(coherence,decay="1",cap=None):
    rho,r=map(Q,(coherence,decay))
    if rho<=0 or r<=0:raise ValueError("positive rho and decay required")
    if cap is not None and (type(cap)!=int or cap<3):raise ValueError("cap must be an integer >= 3")
    t,h=enclose(rho),enclose(r)
    require(t.lo>0 and h.lo>0,"data below interval resolution")
    @lru_cache(None)
    def score(n):
        sn,cs=angle(n)
        x=t*sn/cs if n!=4 else t
        if x.lo>=S:return None
        require(0<x.lo and x.hi<S,"feasibility is unresolved at this precision")
        u=ah(x)
        val=cs*cs*x/(n*u)
        require(val.lo>0,"value is unresolved")
        return val,x,u,sn
    def better(n):
        # Choose right when left ring is infeasible. n is never a terminal cap here.
        L=score(n)
        if L is None:return True
        R=score(n+1)
        require(R is not None,"feasibility must be monotone")
        if L[0].hi<R[0].lo:return True
        if R[0].hi<L[0].lo:return False
        raise ArithmeticError(f"indistinguishable scores at {n} and {n+1}; no tie claimed")
    lo=min(cap,5) if cap is not None else 5
    hi=lo
    while (cap is None or hi<cap) and better(hi):
        lo=hi+1
        hi=min(2*hi,cap) if cap is not None else 2*hi
    while lo<hi:
        m=(lo+hi)//2
        if better(m):lo=m+1
        else:hi=m
    n=lo
    winner=score(n)
    if winner is None:raise ValueError("no feasible ring under this cap")
    value,x,u,sn=winner
    for k in (n-1,n+1):
        if k>=3 and (cap is None or k<=cap):
            rival=score(k)
            require(rival is None or rival[0].hi<value.lo,"adjacent comparison inconclusive")
    f=h/(4*sn*sn)
    require(f.lo>0,"rates unresolved")
    plus,minus=f*(1+x),f*(1-x)
    require(minus.lo>0,"backward rate unresolved")
    sigma=4*f*x*u
    cost=t*t/value
    require(cost.lo<=n*(sigma/h).hi and cost.hi>=n*(sigma/h).lo,"entropy cross-check")
    return dict(states=n,bias=x,forward=plus,backward=minus,R=value,sigma=sigma,
                normalized=cost,omega=t*h)

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rho",help="positive integer, rational or decimal string")
    parser.add_argument("--decay",default="1")
    parser.add_argument("--cap",type=int,help="maximum allowed length, not a prescribed state count")
    args=parser.parse_args()
    try:
        for k,v in best(args.rho,args.decay,args.cap).items():
            print(k,v if type(v)==int else print_bounds(v))
    except (ArithmeticError,ValueError) as e:
        parser.error(str(e))
