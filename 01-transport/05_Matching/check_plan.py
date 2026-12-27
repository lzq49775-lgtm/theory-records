"""Check PFCT-S feasibility, true cost and a lower certificate without solver code."""
from fractions import Fraction
from itertools import accumulate
from math import lcm
from pathlib import Path
import json,sys

def require(cond,why):
    if not cond:raise ValueError(why)

def check(request,response):
    a,b,f=([Fraction(s) for s in request[key]] for key in ("supply","demand","fee"))
    n,m=len(a),len(b)
    require(n and m and len(f)==n and min(a)>0 and min(b)>0 and sum(a)==sum(b)
            and min(f)>=0,"instance")
    plan=[[Fraction(t) for t in row] for row in response["flow"]]
    require(len(plan)==n and all(len(x)==m and min(x)>=0 for x in plan),"matrix")
    require(list(map(sum,plan))==a and list(map(sum,zip(*plan)))==b,"marginals")
    value=sum(f[i] for i in range(n) for x in plan[i] if x>0)
    require(Fraction(response["cost"])==value,"actual cost")
    scale=lcm(*(t.denominator for t in f))
    order=sorted(range(n),key=lambda j:-f[j])
    a=[a[i] for i in order]
    f=[int(f[i]*scale) for i in order]+[0]
    # An upper limit on the k-th largest designated entry of column j is b_j/k.
    top=sorted([v/i for v in b for i in range(1,n+1)],reverse=True)[:n]
    deg=[[None]*n for _ in a]
    for j,cap in enumerate(top):
        accum=tuple(accumulate(sorted([min(y,cap) for y in b],reverse=True)))
        for i,x in enumerate(a):
            deg[i][j]=next((k for k,s in enumerate(accum,1) if s>=x),None)
    def dual(pair,weights):
        u,v=pair
        require(len(u)==len(weights) and len(v)==n and
                all(type(s)==int for s in [*u,*v]) and max(v)<=0,"dual shape and sign")
        for i,h in enumerate(u):
            for j,z in enumerate(v):
                require(deg[i][j] is None or h+z<=weights[i]*deg[i][j],"dual constraint")
        return sum(u)+sum(v)
    proof=response["dual"]
    require(len(proof["prefix"])==n,"prefix count")
    lower1=dual(proof["assignment"],f[:n])
    lower2=0
    columns=tuple(accumulate(sorted(b,reverse=True)))
    for i,pair in enumerate(proof["prefix"],1):
        D=dual(pair,[1]*i)
        s=min(k for k,x in enumerate(columns,1) if x>=sum(a[:i]))
        missing=max([0]+[sum(q>=t for q in a[:i])-sum(q>=t for q in b) for t in a[:i]])
        # M_i <= i - missing by threshold cardinality.
        h=max(s,D,(i+s+missing+1)//2)
        lower2+=h*(f[i-1]-f[i])
    result=Fraction(max(lower1,lower2),scale)
    require(0<=result<=value and result==Fraction(response["lower_bound"]),"lower bound")
    require(response["optimal"] is (result==value),"equality")
    ratio=response["cost_over_lower_bound"]
    require((ratio is None and value==result==0) or
            (result>0 and Fraction(ratio)==value/result),"reported ratio")
    # No trust in algorithm labels, candidate timings, or any global theorem is needed.
    return result,value

def read(p):
    return json.loads(Path(p).read_text("utf-8-sig"),parse_float=str)

if __name__=="__main__":
    if len(sys.argv)!=3:raise SystemExit("usage: check_plan.py instance.json answer.json")
    lo,hi=check(read(sys.argv[1]),read(sys.argv[2]))
    print("PASS. Lower bound",lo,"feasible cost",hi,"proved optimal" if lo==hi else "open interval")
