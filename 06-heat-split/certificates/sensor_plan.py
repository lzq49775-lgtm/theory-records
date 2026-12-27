"""Minimax outlet selection for simultaneous estimation of all exchange gradients.
Exact rational coefficients of logarithms, comparisons by outward enclosures.
Unknown outlets are independent. Prices and known temperatures are exact.
"""
from safe_marginals import Reading, Q, scores, sign, display, log_bounds, plus, scaled, difference
from dataclasses import dataclass
from functools import lru_cache
from math import gcd

def zero_logs(terms):
    """Exact rational-power equality by splitting common divisors."""
    factors={}
    def add(a,e):
        if a==1 or not e:return
        z=factors.get(a,0)+e
        if z:factors[a]=z
        else:factors.pop(a,None)
    for x,c in terms:
        add(x.numerator,c)
        add(x.denominator,-c)
    while factors:
        b=list(factors)
        pair=next(((a,d) for i,a in enumerate(b) for d in b[:i] if gcd(a,d)>1),None)
        if not pair:return False
        a,d=pair
        g=gcd(a,d)
        m,n=factors.pop(a),factors.pop(d)
        add(g,m+n)
        add(a//g,m)
        add(d//g,n)
    return True

@dataclass(frozen=True)
class Width:
    constant: Q=Q(0)
    terms: tuple=()

    @lru_cache(maxsize=8192)
    def bounds(self,n=40):
        out=(self.constant,self.constant)
        for x,c in self.terms:
            out=plus(out,scaled(c,log_bounds(x,n)))
        return out

    def combine(self,r,s):
        d=dict(self.terms)
        for x,c in r.terms:d[x]=d.get(x,Q(0))+s*c
        return Width(self.constant+s*r.constant,tuple(sorted((x,c) for x,c in d.items() if c)))

    def __add__(self,r):return self.combine(r,1)
    def __sub__(self,r):return self.combine(r,-1)

    def __lt__(self,r):
        if self==r:return False
        u=self-r
        for n in [20,40,80,160]:
            test=sign(u.bounds(n))
            if test is not None:return test<0
            if n==20 and not u.constant and zero_logs(u.terms):return False
        raise ArithmeticError("unresolved comparison; no unproved ranking is returned")

def candidates(rows):
    """(one-based stage, contribution to interval length), largest first."""
    rows=tuple(rows)
    scores(rows)
    rec=[]
    t=Q(0)
    for i,row in enumerate(rows,1):
        H,u,p=map(Q,(row.hot_in,row.cold_out,row.price))
        D=H-t
        rec.append((i,D,(u-t)/D,p,row.hot_out is None))
        t=u
    lam=nextp=nextr=Q(0)
    widths=[]
    for i,D,r,p,unknown in reversed(rec):
        lam=p-nextp+(1-nextr)*lam
        if lam and unknown:
            a=abs(lam)*D
            widths.append((i,Width(a*r,((1-r,a*(1-r)),))))
        nextp,nextr=p,r
    return sorted(reversed(widths),key=lambda pair:pair[1],reverse=True)

def all_pairs(trains,budget):
    """Return optimal sensors (one-based branch and stage) and twice worst error."""
    if len(trains)<2 or not isinstance(budget,int) or budget<0:raise ValueError("need at least two trains and an integer budget >= 0")
    options=list(map(candidates,trains))
    m=len(options)
    budget=min(budget,sum(map(len,options)))
    rem=[]
    for items in options:
        seq=[Width()]
        for i,u in reversed(items):seq.append(seq[-1]+u)
        rem.append(seq[::-1])
    best=None
    for j in range(m):
        others=[i for i in range(m) if i!=j]
        for used in range(min(budget,len(options[j]))+1):
            num=[0]*m
            num[j]=used
            def current(i):return rem[i][num[i]]
            for _ in range(budget-used):
                i=max(others,key=current)
                if num[i]==len(options[i]):break
                num[i]+=1
            next_largest=max(current(i) for i in others)
            if current(j)<next_largest:continue
            value=current(j)+next_largest
            if best is None or value<best[0]:best=value,num
    if best is None:raise ArithmeticError("no residual maximum located")
    value,num=best
    chosen=[(j+1,i) for j,opts in enumerate(options) for i,_ in opts[:num[j]]]
    return chosen,value

def first_error(trains,budget):
    chosen,gap=all_pairs(trains,budget)
    return chosen,scaled(Q(1,2),gap.bounds())

def regret(L,U,t):
    """Two branches. Inputs are exact numbers, not interval endpoints rounded
    outwards. Worst first-order regret per unit: binary and bounded directions.
    """
    L,U,t=map(Q,(L,U,t))
    if not 0<=t<=U-L:raise ValueError("invalid residual length")
    if L>=0 or U<=0 or t==0:return Q(0),Q(0)
    m=min(-L,U,t/2)
    return 2*m,2*m*(t-m)/t

if __name__=="__main__":
    if not __debug__:raise RuntimeError("use Python without -O")
    a=[Reading(16,8),Reading(20,14),Reading(24,19)]
    b=[Reading(100,50)]
    def gradient(a,b):return difference(scores(a).counterflow_marginal,scores(b).counterflow_marginal)
    for k in range(5):
        chosen,box=first_error([a,b],k)
        print("two trains, budget",k,"selected",chosen,"maximum estimation error",display(box,13))
        if k==1:assert chosen==[(2,1)]
    ga=gradient(a,b)
    gb=gradient(a,[Reading(100,50,1,50)])
    gc=gradient([Reading(16,8,1,8),Reading(20,14,1,14),Reading(24,19,1,19)],b)
    assert sign(ga) is None and sign(gb)==-1 and sign(gc) is None
    for name,x in zip(("no extra sensor","only B","A1,A2,A3 only"),(ga,gb,gc)):
        print(name,"dV/dx",display(x,14))
    d=[Reading(12,6),Reading(12,9)]
    e=[Reading(7,'3.5')]
    chosen,value=all_pairs([d,d,e],1)
    assert chosen[0][0]!=3 and value==Width(Q(19,2),((Q(1,2),Q(19,2)),))
    print("three trains, budget 1:",chosen,"maximum estimation error",display(scaled(Q(1,2),value.bounds())))
