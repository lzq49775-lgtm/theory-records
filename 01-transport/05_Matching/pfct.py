"""Deterministic balanced PFCT-S. Exact nonnegative costs, positive marginals.

Integers and fractions (or strings such as '3/10') avoid any precision loss.
All returned matrix positions refer to the original input order.
"""
from fractions import Fraction as Q
from math import lcm
from itertools import groupby

def integer_scale(*parts):
    q=[tuple(map(Q,a)) for a in parts]
    denom=lcm(*(v.denominator for a in q for v in a))
    return denom,[tuple(int(v*denom) for v in a) for a in q]

def choose(a,rem,group):
    """Select disjoint singleton pairs and a minimum-cardinality free pool."""
    rows=sorted(group,key=lambda i:(-a[i],i))
    cols=sorted((j for j,x in enumerate(rem) if x),key=lambda j:(-rem[j],j))
    n,m=len(rows),len(cols)
    total=sum(a[i] for i in rows)
    if total>sum(rem): raise ValueError("insufficient remaining capacity")
    # prev[i][d] holds the best value in the previous column.
    # Store -1 for impossible counts. 1 = skip row, 2 = skip column,
    # 3 = reserve column for pool, 4 = pair it with one distinct row.
    prev=[[0] for _ in range(n+1)]
    trace=[]
    for t,j in enumerate(cols,1):
        curr=[[-1]*(t+1) for _ in range(n+1)]
        codes=[bytearray(t+1) for _ in range(n+1)]
        for i in range(n+1):
            item=a[rows[i-1]] if i else None
            for d in range(t+1):
                best,code=(prev[i][d],2) if d<t else (-1,0)
                if i and curr[i-1][d]>best: best,code=curr[i-1][d],1
                if d and prev[i][d-1]>=0:
                    v=prev[i][d-1]+rem[j]
                    if v>best: best,code=v,3
                if i and d<t and item<=rem[j] and prev[i-1][d]>=0:
                    v=prev[i-1][d]+item
                    # Prefer an additional singleton in ties.
                    if v>=best: best,code=v,4
                curr[i][d]=best
                codes[i][d]=code
        trace.append(codes)
        prev=curr
    d=next(d for d,v in enumerate(prev[n]) if v>=total)
    best_d,best_score=d,prev[n][d]
    assert all(v<total for v in prev[n][:d])
    pairs=[]
    pool=[]
    i,t=n,m
    while t:
        code=trace[t-1][i][d]
        if code==1: i-=1; continue
        if code==4:
            pairs.append((rows[i-1],cols[t-1]))
            i-=1
        elif code==3:
            pool.append(cols[t-1])
            d-=1
        elif code!=2:
            raise ArithmeticError("impossible backtrack")
        t-=1
    if d or sum(a[i] for i,j in pairs)+sum(rem[j] for j in pool)<total:
        raise ArithmeticError("trace infeasible")
    # Among columns outside the chosen pool, assign the selected rows to
    # the smallest remaining compatible column, in nonincreasing load order.
    # This preserves feasibility by exchange and keeps the same DP value.
    available=set(cols)-set(pool)
    repl=[]
    for i in sorted((i for i,j in pairs),key=lambda z:(-a[z],z)):
        j=min((j for j in available if rem[j]>=a[i]),key=lambda z:(rem[z],z))
        available.remove(j)
        repl.append((i,j))
    missing=set(rows)-{i for i,j in repl}
    assert len(pool)==best_d and len(set(pool))==best_d
    assert len(missing)+len(repl)==n
    assert sum(a[i] for i,j in repl)+sum(rem[j] for j in pool)==best_score
    assert all(a[i]>rem[j] for i in missing for j in available)
    assert all(not (a[t]<a[i]<=rem[j]) for i in missing for t,j in repl)
    return repl,pool[::-1]

def fill(a,rem,group,cols,x):
    t=0
    for i in group:
        left=a[i]
        while left:
            while t<len(cols) and not rem[cols[t]]: t+=1
            if t==len(cols): raise ArithmeticError("pool exhausted")
            j=cols[t]
            put=min(left,rem[j])
            rem[j]-=put
            left-=put
            x[i][j]+=put

def partitions(fs,q):
    """All distinct partitions during a full logarithmic shift; no logarithms."""
    positive=sum(v>0 for v in fs)
    if not positive:return
    pows=[1]
    while pows[-1]*q<=fs[0]:pows.append(pows[-1]*q)
    level=len(pows)-1
    data=[]
    for v in fs[:positive]:
        while pows[level]>v: level-=1
        data.append((level,Q(v,pows[level])))
    seen=set()
    for shift in sorted({Q(1)}|{w for t,w in data}):
        levels=[t-int(w<=shift) for t,w in data]
        groups=tuple(tuple(g) for _,g in groupby(range(positive),key=levels.__getitem__))
        if groups not in seen:
            seen.add(groups)
            yield groups

def cost(f,x):
    return sum(f[i]*sum(v>0 for v in row) for i,row in enumerate(x))

def check(a,b,x):
    if (len(x)!=len(a) or any(len(r)!=len(b) or min(r)<0 for r in x)
        or tuple(map(sum,x))!=tuple(a) or tuple(map(sum,zip(*x)))!=tuple(b)):
        raise ArithmeticError("invalid transport")

def candidates(a,b,f,q=7,trace=False):
    """Internal interface. Rows sorted by decreasing costs, integer inputs."""
    assert all(u>=v for u,v in zip(f,f[1:])) and min(f)>=0
    n,m=len(a),len(b)
    cols=sorted(range(m),key=lambda j:(-b[j],j))
    x=[[0]*m for _ in a]
    fill(a,list(b),range(n),cols,x)
    check(a,b,x)
    yield cost(f,x),x,[],()
    for groups in partitions(f,q):
        x=[[0]*m for _ in a]
        rem=list(b)
        log=[]
        for group in groups:
            pairs,pool=choose(a,rem,group)
            paired={i for i,j in pairs}
            old_pool=[rem[j] for j in pool]
            for i,j in pairs:
                rem[j]-=a[i]
                x[i][j]=a[i]
            fill(a,rem,(i for i in group if i not in paired),pool,x)
            assert sum(rem[j]>0 for j in pool)<=1
            assert all(rem[j]<v for j,v in zip(pool,old_pool))
            if trace:
                e=sum(sum(v>0 for v in x[i])-1 for i in group)
                p=sum(0<r<w for r,w in zip(rem,b))
                assert e<=max(0,len(pool)-1) and p<=group[-1]+1
                log.append((group[0],group[-1]+1,len(pool),e,p))
        fill(a,rem,range(groups[-1][-1]+1,n),cols,x)
        check(a,b,x)
        yield cost(f,x),x,log,groups

def solve(a,b,f,base=7):
    m1,(a,b)=integer_scale(a,b)
    m2,(f,)=integer_scale(f)
    if (not a or not b or len(a)!=len(f) or min(a)<=0 or min(b)<=0 or
        min(f)<0 or sum(a)!=sum(b) or not isinstance(base,int) or base<2):
        raise ValueError("positive balanced supply/demand, nonnegative row costs, integer base >=2 required")
    order=sorted(range(len(a)),key=lambda i:(-f[i],i))
    aa=tuple(a[i] for i in order)
    ff=tuple(f[i] for i in order)
    val,ans,_,gr=min(candidates(aa,b,ff,base),key=lambda v:v[0])
    x=[None]*len(a)
    for i,row in zip(order,ans):x[i]=row
    check(a,b,x)
    assert cost(f,x)==val
    return Q(val,m2),[[Q(v,m1) for v in r] for r in x]

if __name__=="__main__":
    a,b,f=[2,3,4],[4,3,2],[19,18,1]
    c,x=solve(a,b,f)
    print("cost",c)
    for row in x: print(*row)
