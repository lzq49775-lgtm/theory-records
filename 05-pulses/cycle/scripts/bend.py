"""Bounded first and second differences in the instrument bias.
All coefficients and inequalities use fractions. Always check the rounded
coefficients in the larger class before accepting a design.
"""
from fractions import Fraction as Q
from argparse import ArgumentParser
from itertools import product
import json
import bounded, drift
from drift import need, decimal

def design(n,d,L,G,V=None):
    d,L,G=map(Q,(d,L,G))
    V=None if V is None else Q(V)
    if min(d,G)<0 or L<=0 or (V is not None and V<0) or not 1<=n<=16:
        raise ValueError("Use 1..16 intervals, L>0 and nonnegative bounds")
    h=G/4 if V is None else min(G/4,V/2)
    M=None if V is None else V-2*h
    if n==1 and M is None:
        return dict(c=[Q(0)],offset=Q(0),lo=Q(1),hi=Q(1),h=h,M=M)
    s=drift.design(n,d+h,L) if M is None else bounded.design(n,d+h,L,M)
    c=s['c']
    pairs=[]
    tail=Q(0)
    for a in c:
        tail=a-tail
        pairs.append(tail)
    tail=pairs.pop()
    need(min(pairs+[tail])>=0 and (not tail or (n%2 and V is not None)), "unpaired coefficient")
    need(all(x==y+z for x,y,z in zip(c,[0]+pairs,pairs+[tail])),"coefficient reconstruction")
    fee=2*d*sum(c)+4*h*sum(pairs)+(V or 0)*tail
    need(fee==2*(d+h)*sum(c)+(M or 0)*tail,"drift cost")
    need(1+s['hi']-2*fee/L>0 and s['hi']<1, "interval inversion")
    return dict(c=c,offset=fee,lo=s["lo"],hi=s["hi"],h=h,M=M)

def report(n,d,L,G,V=None,t=None):
    r=design(n,d,L,G,V)
    fmt=lambda x,y:[decimal(x,15,-1),decimal(y,15,1)]
    data=dict(half_cycles=n,relative_risk=fmt(r["lo"],r["hi"]),effective_delta=str(d+r['h']),
              effective_slope="unbounded" if V is None else str(r["M"]),
              increment_weights=list(map(str,r["c"])),intercept_K=str(r["offset"]))
    if t is not None:
        if len(t)!=n+1:raise ValueError("Include one baseline reading")
        if r["hi"]==1:raise ValueError("One interval cannot constrain arbitrary drift")
        D=[(y-x)*(-1)**i for i,(x,y) in enumerate(zip(t,t[1:]))]
        if V is not None and min(D)+V+2*d<=0:raise ValueError("Incompatible signed increment")
        if n>=4 and D[0]+D[1]-D[2]-D[3]+6*d+8*r["h"]<=0:
            raise ValueError("Incompatible four-switch contrast")
        f=sum(a*x for a,x in zip(r["c"],D))+r["offset"]
        lo=max(L,(f-2*r["offset"])/(1+r["hi"]-2*r["offset"]/L))
        hi=f/(1-r["hi"])
        if lo>hi:raise ValueError("No consistent positive interval")
        data.update(estimate_K=str(f),conditional_range_K=fmt(lo,hi),
                    scope="Cold, collocated positive spectrum. Necessary tests only.")
    return data

def check():
    L=Q(20)
    d=Q(1,10)
    g=Q(97,48510)
    need(design(6,d,L,g)["hi"]==Q(1,100),"boundary")
    ntests=0
    for n,V,G in product(range(1,11),(None,Q(0),Q(1,10),Q(4),Q(8)),(Q(0),g,Q(1,5),Q(1))):
        r=design(n,d,L,G,V)
        if n==1 and V is None:continue
        m=r["M"] or 0
        b=[k*m-(-1)**k*r["h"] for k in range(n+1)]
        slopes=[y-x for x,y in zip(b,b[1:])]
        need(V is None or max(map(abs,slopes))<=V,"speed")
        need(all(abs(y-x)<=G for x,y in zip(slopes,slopes[1:])),"curvature")
        need(sum(a*(x*(-1)**k+2*d) for k,(a,x) in enumerate(zip(r['c'],slopes)))==r['offset'],"saturation")
        ntests+=1
    print(ntests,"bias saturation checks and exact 1% boundary passed")
    for G in (Q(0),g,Q(2,1000),Q(2,495)):
        print("G =",G)
        for n in range(5,9):
            r=design(n,d,L,G)
            print(n,decimal(100*r["lo"],10,-1),decimal(100*r["hi"],10,1))

if __name__=="__main__":
    p=ArgumentParser(description=__doc__)
    for key,default in [("delta",".1"),("floor","20"),("bend","0"),("speed",None)]:
        p.add_argument("--"+key,type=Q,default=default)
    p.add_argument("--length",type=int)
    p.add_argument("--samples",nargs="+",type=Q)
    p.add_argument("--check",action="store_true")
    a=p.parse_args()
    if a.check:check()
    else:
        n=a.length if a.length is not None else (len(a.samples)-1 if a.samples else 6)
        try:print(json.dumps(report(n,a.delta,a.floor,a.bend,a.speed,a.samples),indent=2))
        except (ArithmeticError,ValueError) as e:p.error(str(e))
