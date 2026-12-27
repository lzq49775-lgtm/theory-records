"""Balanced PFCT-S. A feasible plan with an instance-specific lower bound.

python -B -X utf8 plan.py example.json
Use check_plan.py to verify the certificate without running the solver.
"""
from fractions import Fraction as Q
from bisect import bisect_left
from pathlib import Path
import json,sys
from pfct import solve,integer_scale

def assignment_prefixes(matrix):
    """Hungarian dual witnesses after each prefix. An absent arc costs
    more than any feasible matching. Full feasibility implies prefix feasibility.
    """
    n=len(matrix)
    huge=1+sum(max(w for w in line if w is not None) for line in matrix)
    u=[0]*(n+1)
    v=[0]*(n+1)
    row=[0]*(n+1)
    for i in range(1,n+1):
        prev=[0]*(n+1)
        row[0]=i
        j=0
        visited=[False]*(n+1)
        slack=[None]*(n+1)
        while True:
            visited[j]=True
            x=row[j]
            for t in range(1,n+1):
                if visited[t]:continue
                c=matrix[x-1][t-1]
                cur=(huge if c is None else c)-u[x]-v[t]
                if slack[t] is None or cur<slack[t]:
                    slack[t]=cur
                    prev[t]=j
            gap,jj=min((slack[t],t) for t in range(1,n+1) if not visited[t])
            if gap<0:raise ArithmeticError("dual feasibility")
            for t in range(n+1):
                if visited[t]:
                    u[row[t]]+=gap
                    v[t]-=gap
                else:
                    slack[t]-=gap
            j=jj
            if not row[j]:break
        while j:
            row[j]=row[prev[j]]
            j=prev[j]
        used=[matrix[x-1][t] for t,x in enumerate(row[1:]) if x]
        if None in used or sum(used)!=-v[0]:raise ArithmeticError("assignment")
        yield -v[0],(u[1:i+1],v[1:])

def capacities(a,b):
    """Necessary row degrees under an upper limit on the largest shipment."""
    n=len(a)
    thresholds=sorted((Q(d,k) for d in b for k in range(1,n+1)),reverse=True)[:n]
    cols=sorted(b,reverse=True)
    deg=[[] for _ in a]
    for s in thresholds:
        total=0
        partial=[]
        for c in cols:
            total+=min(c*s.denominator,s.numerator)
            partial.append(total)
        for t,x in enumerate(a):
            j=bisect_left(partial,x*s.denominator)
            deg[t].append(None if j==len(cols) else j+1)
    return deg

def lower_bound(a,b,f):
    """Dual data use fee-sorted rows and integer-scaled fees."""
    n=len(a)
    degree=capacities(a,b)
    weighted=[[None if d is None else d*w for d in row] for row,w in zip(degree,f)]
    val,dual=list(assignment_prefixes(weighted))[-1]
    total=0
    prefix=[]
    partial=[]
    b=sorted(b,reverse=True)
    for d in b:partial.append(d+(partial[-1] if partial else 0))
    amount=0
    for i,(e,d) in enumerate(assignment_prefixes(degree),1):
        amount+=a[i-1]
        c=bisect_left(partial,amount)+1
        t=0
        for x in sorted(a[:i],reverse=True):
            if t<len(b) and x<=b[t]:
                t+=1
        edges=max(e,c,(2*i+c-t+1)//2)
        total+=edges*(f[i-1]-(f[i] if i<n else 0))
        prefix.append(d)
    return max(val,total),{"assignment":dual,"prefix":prefix}

def fill_closest(a,b):
    """An extra candidate. Finish a row in the smallest fitting column."""
    left=list(b)
    X=[[0]*len(b) for _ in a]
    for i,x in enumerate(a):
        while x:
            j=min(range(len(b)),key=lambda j:(left[j]<x,left[j] if left[j]>=x else -left[j],j))
            amount=min(x,left[j])
            if not amount:raise ArithmeticError("unbalanced")
            X[i][j]+=amount
            x-=amount
            left[j]-=amount
    return X

def solve_instance(supply,demand,fee):
    supply,demand,fee=(tuple(map(Q,x)) for x in (supply,demand,fee))
    scale,(a,b)=integer_scale(supply,demand)
    money,(f,)=integer_scale(fee)
    if (not a or not b or len(a)!=len(f) or min(a)<=0 or min(b)<=0
        or min(f)<0 or sum(a)!=sum(b)):
        raise ValueError("require nonempty positive balanced supply/demand and nonnegative row fees")
    order=sorted(range(len(a)),key=lambda i:(-f[i],i))
    a=tuple(a[i] for i in order)
    f=tuple(f[i] for i in order)
    bound,cert=lower_bound(a,b,f)
    candidates={"closest":fill_closest(a,b)}
    scores={}
    for base in (6,8,7,11):
        candidates[str(base)]=solve(a,b,f,base)[1]
    for tag,X in candidates.items():
        if any(sum(row)!=amt or min(row)<0 or len(row)!=len(b) for amt,row in zip(a,X,strict=True)):
            raise ArithmeticError("row")
        if tuple(map(sum,zip(*X)))!=tuple(b):raise ArithmeticError("column")
        scores[tag]=sum(w*sum(t>0 for t in line) for w,line in zip(f,X))
    tag=min(scores,key=scores.get)
    val=scores[tag]
    if not 0<=bound<=val or (bound==0 and val):
        raise ArithmeticError("bound")
    X=[None]*len(a)
    for i,line in zip(order,candidates[tag]):
        X[i]=[str(Q(x,scale)) for x in line]
    return {
        "cost":str(Q(val,money)),
        "lower_bound":str(Q(bound,money)),
        "optimal":bound==val,
        "cost_over_lower_bound":str(Q(val,bound)) if bound else None,
        "selected":tag,
        "candidate_costs":{key:str(Q(v,money)) for key,v in scores.items()},
        "flow":X,"dual":cert}

if __name__=="__main__":
    if len(sys.argv)>2:raise SystemExit("usage: plan.py [example.json]")
    p=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("example.json")
    request=json.loads(p.read_text("utf-8-sig"),parse_float=str)
    print(json.dumps(solve_instance(**request),indent=2))
