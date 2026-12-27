"""Reference 4/3 + epsilon algorithm. Use only on small, exactly balanced inputs.

It is usually optimal to evaluate the small-instance certificate in
../certified.py first. The serviceable input sizes of this proof
implementation are much smaller than the degrees in its complexity bound.
"""
from fractions import Fraction as F
from math import ceil, floor
from collections import Counter
from itertools import combinations,groupby
from pathlib import Path
import argparse,json
from star_block import block,capped_power,fill,cost
import tiered


def factor(H):
    """The theoretical upper bound, cancelling the large truncation constants."""
    if type(H) is not int or H<2:
        raise ValueError("H must be an integer >= 2")
    t = F(1,H)
    rho,p = 1+t,(1-t)/2
    xi = rho*t
    assert (1+rho)*p<1
    a = 2*t+2*xi
    x = t+(1+p)*(1+rho)*xi+(1+rho)*t
    return (3-2*p+(1-p)*a+x)/(2-p)


def choose(epsilon):
    e = F(epsilon)
    if e<=0:
        raise ValueError("positive epsilon required")
    h = 2
    while factor(h) >= F(4,3)+e:
        h *= 2
    return h


def constants(H, ratio):
    """Return None if all positive rows are provably in every high prefix.

    Large powers are saturated only to decide that case. Otherwise return the
    exact degree bound D and threshold tau. The ratio is G/min_positive_fee.
    """
    rho = 1+F(1,H)
    k = H*H
    cap = max(2,ceil(ratio))
    if 12*k >= cap:
        return None
    # D >= 180 H and J >= 2^(9 D^3). Cheap saturation avoids expanding
    # a large rational power even when G/min(f) is very large.
    if capped_power(2,9*(180*H)**3,cap)>=cap:
        return None
    W = capped_power(rho,2*k,cap)
    D = ceil(180*H*W)
    if D >= cap:
        return None
    R = 3*D*D+4*D
    J = capped_power(3*D,3*D*R+2,cap)
    A = (1+4*k)*(15*D+J**3)
    if 12*(A+1)*k >= ratio:
        return None
    return D,F(1,12*(A+1)*k)


def exact_prefix(a,b,f,G):
    """Minimum high-row cost on at most floor(G/f_min) columns.

    An optimal projection uses no more columns. A zero-fee dummy row fills
    the selected residuals, so the resulting support is a forest before
    the dummy is removed. Enumerate leaves only on the selected subgraph.
    """
    if not a:
        return []
    n,m = len(a),len(b)
    assert min(f)>0
    if n==1:
        X = [[F(0)]*m]
        fill(a,list(b),[0],sorted(range(m),key=lambda j:(-b[j],j)),X)
        return X
    if m==1:
        return [[s] for s in a]
    q = min(m,floor(F(G,min(f))))
    best = None
    for ids in combinations(range(m),q):
        cap = tuple(b[j] for j in ids)
        if sum(cap)<sum(a):
            continue
        supply = tuple(a)+(sum(cap)-sum(a),)
        money = tuple(f)+(F(0),)
        def branches(x,y):
            rows = set()
            for i,s in enumerate(x):
                if s==0 or (s,money[i]) in rows:
                    continue
                rows.add((s,money[i]))
                columns = set()
                for j,d in enumerate(y):
                    if d==0 or d in columns:
                        continue
                    columns.add(d)
                    z = min(s,d)
                    child = (x[:i]+(s-z,)+x[i+1:],y[:j]+(d-z,)+y[j+1:])
                    yield child,(i,j,z)
        # A child has strictly less unshipped mass. Process a DAG with an
        # explicit stack so very long forced chains cannot hit the recursion cap.
        base = (supply,cap)
        memo = {}
        stack = [(base,None)]
        while stack:
            key,nexts = stack.pop()
            if key in memo:
                continue
            if not any(key[0]):
                assert not any(key[1])
                memo[key] = F(0),None,None
                continue
            if nexts is None:
                nexts = list(branches(*key))
                stack.append((key,nexts))
                stack.extend((child,None) for child,step in nexts if child not in memo)
            else:
                memo[key] = min((money[step[0]]+memo[child][0],step,child)
                                for child,step in nexts)
        value = memo[base][0]
        pairs = []
        while base is not None:
            val,step,base = memo[base]
            if step is not None:
                pairs.append(step)
        if best is None or value<best[0]:
            X = [[F(0)]*m for _ in a]
            for i,k,z in pairs:
                if i<n:
                    X[i][ids[k]] += z
            best = value,X
            if value==sum(f):
                break
    assert best is not None
    val,X = best
    assert cost(f,X)==val and tuple(map(sum,X))==tuple(a)
    assert sum(0<t<d for t,d in zip(map(sum,zip(*X)),b))<=len(a)
    assert all(t<=d for t,d in zip(map(sum,zip(*X)),b))
    return X


def layers(f,rho):
    """With sorted positive f, return zero-based row levels and their prices."""
    h,u = [],[]
    for value in f:
        if not u or rho*value < u[-1]:
            u.append(value)
        h.append(len(u)-1)
    return tuple(h),tuple(u)


def positions(u,rho,K):
    """Cap each gap before adding it to the integer positions."""
    pos = [0]
    for a,b in zip(u,u[1:]):
        q = F(a)/b
        assert q>rho
        lo,hi = 1,K+1
        while hi>lo+1:
            j = (lo+hi)//2
            if capped_power(rho,j,q+1)<=q:
                lo = j
            else:
                hi = j
        pos.append(pos[-1]+lo)
    return tuple(pos)


def cuts(u,rho,K,tau,G):
    """Exactly the distinct cut sizes. Skip repeated shifts by binary search."""
    at = Counter()
    for value in u:
        q = F(tau)*G/value
        lo,hi = -1,K
        while hi>lo+1:
            j = (lo+hi)//2
            if q<=1 or capped_power(rho,j,q)>=q:
                hi = j
            else:
                lo = j
        if hi<K:
            at[hi] += 1
    out = []
    total = 0
    for j in sorted(set(at)|{0}):
        total += at[j]
        out.append(total)
    return out


def partitions(h,pos,K,t):
    """List of row index tuples for each low block, starting after t tiers."""
    shifts = {0}|{p%K+1 for p in pos[t:] if p%K+1<K}
    seen = set()
    for offset in sorted(shifts):
        low = (i for i,v in enumerate(h) if v>=t)
        layout = tuple(tuple(group) for _,group in
                       groupby(low,key=lambda i:(pos[h[i]]-offset)//K))
        if layout not in seen:
            seen.add(layout)
            yield layout


def initial(a,b,f):
    """Rows already sorted. Include all zero-fee rows at the end."""
    X = [[F(0)]*len(b) for _ in a]
    fill(a,list(b),range(len(a)),sorted(range(len(b)),key=lambda j:(-b[j],j)),X)
    return cost(f,X),X


def assemble(a,b,f,prefix,layout,h,u,H,D,stats):
    """Given one exact prefix and a shift, solve successive low blocks."""
    X = [row[:] for row in prefix]+[[F(0)]*len(b) for _ in a[len(prefix):]]
    rem = [d-sum(row[j] for row in prefix) for j,d in enumerate(b)]
    done = len(prefix)
    for ids in layout:
        assert ids[0]==done
        cols = tuple(j for j,d in enumerate(rem) if d)
        levels = tuple(h[i]-h[ids[0]] for i in ids)
        prices = u[h[ids[0]]:h[ids[-1]]+1]
        val,Y = block(tuple(a[i] for i in ids),tuple(rem[j] for j in cols),
                      tuple(f[i] for i in ids),levels,prices,D,H,stats)
        for i,row in zip(ids,Y):
            for j,z in zip(cols,row):
                X[i][j] = z
                rem[j] -= z
        done += len(ids)
        assert min(rem)>=0 and sum(0<d<z for d,z in zip(rem,b))<=done
        stats["low blocks"] += 1
    assert done==len(h)
    fill(a,rem,range(done,len(a)),range(len(b)),X)
    assert not any(rem) and tuple(map(sum,X))==tuple(a)
    assert tuple(map(sum,zip(*X)))==tuple(b)
    assert min(map(min,X))>=0
    return cost(f,X),X


def star_solutions(a,b,f,G,H,D,tau,stats):
    """Positive rows first. Exposed separately to test the tail with small D."""
    m = sum(y>0 for y in f)
    K,rho = H*H,1+F(1,H)
    h,u = layers(f[:m],rho)
    pos = positions(u,rho,K)
    for t in cuts(u,rho,K,tau,G):
        r = sum(level<t for level in h)
        pref = exact_prefix(a[:r],b,f[:r],G)
        stats["distinct high prefixes"] += 1
        for layout in partitions(h,pos,K,t):
            stats["layouts"] += 1
            yield assemble(a,b,f,pref,layout,h,u,H,D,stats)


def solve(supply,demand,fee,H=16384,stats=None):
    """Return the exact cost and a matrix. No floating-point optimization."""
    stats = Counter() if stats is None else stats
    factor(H)
    a,b,f = (tuple(map(F,seq)) for seq in (supply,demand,fee))
    if not a or not b or len(a)!=len(f) or min(a)<=0 or min(b)<=0 or min(f)<0 or sum(a)!=sum(b):
        raise ValueError("Require positive balanced margins and nonnegative row fees")
    perm = sorted(range(len(a)),key=lambda i:(-f[i],i))
    a,f = (tuple(seq[i] for i in perm) for seq in (a,f))
    G,X = initial(a,b,f)
    n = sum(y>0 for y in f)
    params = constants(H,G/f[n-1]) if n else None
    if params is None:
        h,u = layers(f[:n],1+F(1,H))
        Y = exact_prefix(a[:n],b,f[:n],G)
        value,X = assemble(a,b,f,Y,(),h,u,H,None,stats)
        stats["all high or free"] += 1
    else:
        D,tau = params
        value,X = tiered.solve(a,b,f,1+F(1,H),H*H)
        for val,Y in star_solutions(a,b,f,G,H,D,tau,stats):
            if val<value:
                value,X = val,Y
    answer = [None]*len(perm)
    for i,y in zip(perm,X):
        answer[i] = y
    assert value<=G and value==cost(f,X)
    return value,answer


if __name__=="__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("instance",nargs="?",type=Path,default=Path(__file__).resolve().parents[1]/"example.json")
    choice = cli.add_mutually_exclusive_group()
    choice.add_argument("--H",type=int,default=16384)
    choice.add_argument("--epsilon")
    args = cli.parse_args()
    H = args.H if args.epsilon is None else choose(args.epsilon)
    stats = Counter()
    obj = json.loads(args.instance.read_text(encoding="utf-8-sig"),parse_float=str)
    val,X = solve(obj["supply"],obj["demand"],obj["fee"],H,stats)
    print(json.dumps(dict(cost=str(val),flow=[[str(y) for y in row] for row in X],
                          H=H,factor=str(factor(H)),
                          optimum_proved=bool(stats["all high or free"]),counts=stats),indent=2))
