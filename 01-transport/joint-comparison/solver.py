"""PFCT-S. Exact arithmetic, for small tests. Python >=3.10, no dependencies.

solve(a,b,fees,H) uses theorem parameters. Only solve is the public algorithm.
The other functions expose individual steps for certification and stress tests.
The number of operations is polynomial with a VERY large parameter factor.
"""
from fractions import Fraction as R
from itertools import combinations, product, groupby
from collections import Counter, defaultdict
from math import ceil, prod, lcm
import json

def bound(H):
    if type(H)!=int or H<2: raise ValueError("integer H >= 2")
    t=R(1,H)
    return R(4,3)+3*t+R(23,3)*t*t+6*t**3+3*t**4

def precision(eps):
    eps=R(eps)
    if eps<=0: raise ValueError("positive epsilon")
    H=2
    while bound(H)>=R(4,3)+eps: H*=2
    return H

def dot(x,y):
    return sum((u*v for u,v in zip(x,y,strict=True)),R())

def charge(X,f):
    return sum(sum(t>0 for t in line)*p for line,p in zip(X,f,strict=True))

def descending(v):
    return sorted(range(len(v)),key=lambda k:(-v[k],k))

def sweep(X,a,left,ids):
    order=descending(left)
    pos=0
    for i in ids:
        need=a[i]
        while need:
            j=order[pos]
            z=min(need,left[j])
            X[i][j]+=z
            need-=z
            left[j]-=z
            if left[j]==0: pos+=1

def blank(a,c):
    return [[R() for _ in c] for _ in a]

def exact(a,c,f,upper):
    """Project onto the largest q columns. Enumerate leaf sequences without recursion."""
    n,m=len(a),len(c)
    js=descending(c)[:min(m,int(R(upper,min(f))))]
    slack=sum(c[j] for j in js)-sum(a)
    assert slack>=0
    stack=[(tuple(a)+(slack,),tuple(c[j] for j in js),(),R())]
    best=None
    while stack:
        x,y,steps,value=stack.pop()
        if best is not None and value>=best: continue
        if not any(y):
            best,history=value,steps
            if best==sum(f): break
            continue
        for i in reversed(range(n+1)):
            if not x[i]: continue
            for k in reversed(range(len(y))):
                if not y[k]: continue
                z=min(x[i],y[k])
                nx,ny=list(x),list(y)
                nx[i]-=z
                ny[k]-=z
                stack.append((tuple(nx),tuple(ny),steps+((i,js[k],z),),value+(f[i] if i<n else 0)))
    assert best is not None
    X=blank(a,c)
    for i,j,z in history:
        if i<n: X[i][j]=z
    assert best==charge(X,f)
    # A real row incident to two positive dummy entries would make a four-cycle.
    spare=[c[j]-sum(row[j] for row in X) for j in js]
    assert all(sum(row[j]>0 and z>0 for j,z in zip(js,spare))<=1 for row in X)
    return X

def linear(cols,rhs=None):
    """First nonzero null vector, or unique solution for independent columns."""
    k=len(cols)
    mat=[list(map(R,l)) for l in zip(*cols,strict=True)]
    if rhs is not None:
        for row,z in zip(mat,rhs,strict=True): row.append(R(z))
    lead=[]
    for j in range(k):
        t=len(lead)
        pick=next((i for i in range(t,len(mat)) if mat[i][j]),None)
        if pick is None: continue
        mat[t],mat[pick]=mat[pick],mat[t]
        row=mat[t]=[v/mat[t][j] for v in mat[t]]
        for i in range(len(mat)):
            if i!=t and mat[i][j]:
                mat[i]=[a-mat[i][j]*b for a,b in zip(mat[i],row)]
        lead.append(j)
    if rhs is not None:
        if len(lead)<k or any(row[-1] for row in mat[k:]): return None
        return [row[-1] for row in mat[:k]]
    if len(lead)==k: return None
    j=next(i for i in range(k) if i not in lead)
    x=[R()]*k
    x[j]=R(1)
    for i,p in enumerate(lead): x[p]=-mat[i][j]
    den=lcm(*(z.denominator for z in x))
    return [int(den*z) for z in x]

def incidence(edges,ids):
    I=defaultdict(set)
    for i in sorted(ids):
        for v in edges[i]: I[v].add(i)
    return I

def compress(edges,x,W):
    z=list(map(R,x))
    while True:
        J=[i for i,t in enumerate(z) if t]
        if not J: return z
        I=incidence(edges,J)
        load={v:sum(z[j] for j in I[v]) for v in I}
        assert min(z)>=0 and max(load.values())<=1
        tight=[v for v in sorted(I) if load[v]==1]
        col=[list(W[i])+[int(v in edges[i]) for v in tight] for i in J]
        vec=linear(col)
        if vec is None:
            assert len(J)<=len(tight)+len(W[J[0]])
            return z
        if min(vec)>=0: vec=[-t for t in vec]
        d=dict(zip(J,vec))
        limits=[-z[i]/d[i] for i in J if d[i]<0]
        for v in I:
            inc=sum(d[i] for i in I[v])
            if inc>0: limits.append((1-load[v])/inc)
        step=min(limits)
        for i in J: z[i]+=step*d[i]

def graph(edges,live):
    I=incidence(edges,live)
    return {i:set().union(*(I[v] for v in edges[i]))-{i} for i in live}

def reach(g,start,k):
    seen={start}
    front=seen
    while front and k:
        front=set().union(*(g[i] for i in front))-seen
        seen=seen|front
        k-=1
    return seen

def components(g):
    pool=set(g)
    while pool:
        group=reach(g,min(pool),len(g))
        pool-=group
        yield group

def split(edges,z,n,r,d,pair,stats):
    """Return small components and batches in their order of removal."""
    live={i for i,y in enumerate(z) if y}
    N=3*n+r
    assert len(live)<=N
    if pair:
        # Integral edges are isolated. Only fractional vertices branch.
        J={i for i in live if z[i]<1}
        I=incidence(edges,J)
        high=[v for v in I if len(I[v])>=3]
        assert len(high)<=2*r
        live-=set().union(*(I[v] for v in high))
        g=graph(edges,live)
        assert all(len(nb)<=2 for nb in g.values())
        for part in components(g):
            if len(part)<=d: continue
            k=min(part,key=lambda i:(len(g[i]),i))
            unseen=set(part)
            line=[]
            while unseen:
                line.append(k)
                unseen.remove(k)
                if unseen: k=min(g[k]&unseen)
            live.difference_update(line[::d])
        return list(components(graph(edges,live))),[]
    live={i for i in live if d*z[i]>=1}
    batches=[]
    def peel(limit):
        while live:
            I=incidence(edges,live)
            low=[s for s in I.values() if len(s)<=2]
            if len(low)*d<=limit: return
            grab={max(s,key=lambda i:(z[i],-i)) for s in low}
            for i in grab:
                assert sum(z[t] for t in set().union(*(I[v] for v in edges[i])))<=2
            batches.append(grab)
            live.difference_update(grab)
    peel(N)
    I=incidence(edges,live)
    live-=set().union(*(s for s in I.values() if len(s)>3))
    g=graph(edges,live)
    cores=[]
    for part in components(g):
        if len(part)<=d:
            cores.append(part)
            live-=part
        else:
            pool=set(part)
            while pool:
                i=min(pool)
                live.remove(i)
                pool-=reach(g,i,2*d)
                stats['centers']+=1
    peel(0)
    assert not live and len(batches)<=7*d
    return cores,batches

def local_law(part,z,adj,scale):
    """Caratheodory search, feasible by the two bounded-component lemmas."""
    J=sorted(part)
    sets=[frozenset()]
    for i in J: sets+=[s|{i} for s in sets if not (s&adj[i])]
    cols={s:[1]+[int(i in s) for i in J] for s in sets}
    for k in range(1,min(len(sets),len(J)+1)+1):
        for vals in combinations(sets,k):
            y=linear([cols[s] for s in vals],[1]+[scale*z[i] for i in J])
            if y and min(y)>=0: return {s:t for s,t in zip(vals,y) if t}
    raise ArithmeticError("no local law")

def colors(ids,conflict):
    groups=[]
    for i in sorted(ids):
        for g in groups:
            if g.isdisjoint(conflict[i]):
                g.add(i)
                break
        else: groups.append({i})
    return groups

def circuit(edges,z,cores,batches,scale):
    kept=set().union(*cores,*batches)
    adj=graph(edges,kept)
    laws={}
    deps={}
    yes={}
    def probability(s):
        return prod(laws[k][b] for k,b in s)
    for i,group in enumerate(cores,1):
        laws[-i]=local_law(group,z,adj,scale)
        for e in group:
            deps[e]={-i}
            yes[e]=[((-i,s),) for s in laws[-i] if e in s]
    for batch in reversed(batches):
        for col in colors(batch,adj):
            for e in sorted(col):
                before=adj[e]&deps.keys()
                ids=sorted(set().union(*(deps[k] for k in before)))
                deps[e]=set(ids)|{e}
                good=[]
                for vals in product(*(laws[i] for i in ids)):
                    state=dict(zip(ids,vals))
                    if not any(all(state[k]==v for k,v in term) for j in before for term in yes[j]):
                        good.append(tuple(state.items()))
                avail=sum(map(probability,good))
                target=scale*z[e]
                assert avail>=target>0
                p=target/avail
                laws[e]={True:p}
                if p<1: laws[e][False]=1-p
                yes[e]=[term+((e,True),) for term in good]
    for e in kept:
        assert sum(map(probability,yes[e]))==scale*z[e]
    return laws,deps,yes

def freeze(W,laws,deps,yes,stats):
    r=len(W[0])
    touch=defaultdict(set)
    for e,s in deps.items():
        for v in s: touch[v].add(e)
    conflict={v:set().union(*(deps[e] for e in touch[v]))-{v} for v in laws}
    def prob(e):
        return sum((prod(laws[k].get(s,0) for k,s in term) for term in yes[e]),R())
    previous=set()
    for group in colors([v for v in laws if len(laws[v])>1],conflict):
        heavy={v for v in group if previous&conflict[v]}
        # Bound coefficient growth. Finish light variables before mixing in heavy ones.
        for pool in (group-heavy,group):
            while True:
                live=[v for v in sorted(pool) if len(laws[v])>1][:r+1]
                if len(live)<=r: break
                moves=[]
                cols=[]
                for v in live:
                    law=laws[v]
                    a,b=list(law)[:2]
                    moves.append((v,a,b))
                    laws[v]={a:R(1)}
                    weights={e:prob(e) for e in touch[v]}
                    laws[v]={b:R(1)}
                    for e in weights: weights[e]-=prob(e)
                    laws[v]=law
                    cols.append([sum(c*W[e][j] for e,c in weights.items()) for j in range(r)])
                direction=linear(cols)
                step=min(laws[v][b if t>0 else a]/abs(t) for t,(v,a,b) in zip(direction,moves) if t)
                for t,(v,a,b) in zip(direction,moves):
                    laws[v][a]+=t*step
                    laws[v][b]-=t*step
                    laws[v]={s:p for s,p in laws[v].items() if p}
                    assert min(laws[v].values())>0 and sum(laws[v].values())==1
                stats['transfers']+=1
        previous.update(v for v in group if len(laws[v])>1)
    fixed={e for e in deps if deps[e].isdisjoint(previous)}
    assert all(prob(e) in (0,1) for e in fixed)
    return {e for e in fixed if prob(e)}, {e:prob(e) for e in deps.keys()-fixed}

def round_matching(edges,x,W,n,d,pair,stats):
    """Signed statistics. Return a matching together with a common deletion certificate."""
    if not edges: return set(),[]
    scale=R(1,1 if pair else 2)
    z=compress(edges,x,W)
    cores,batches=split(edges,z,n,len(W[0]),d,pair,stats)
    stats['components']+=len(cores)
    stats['peel_batches']+=len(batches)
    laws,deps,yes=circuit(edges,z,cores,batches,scale)
    S,loss=freeze(W,laws,deps,yes,stats)
    eta=[(loss.get(i,R()) if i in deps else scale*z[i]) for i in range(len(x))]
    assert min(eta)>=0
    for col in zip(*W,strict=True):
        assert scale*dot(col,x)-sum(col[i] for i in S)==dot(col,eta)
    assert sum(len(edges[i]) for i in S)==len(set().union(*(edges[i] for i in S)))
    stats['kept_pairs' if pair else 'kept_mixed']+=len(S)
    return S,eta

def offers(a,c,h,u,pair):
    """Each record is (footprint, allocation, residual, count, amount, prepay, profit)."""
    L=len(u)
    for nr,nc in ([(1,1)] if pair else [(1,1),(2,1),(1,2)]):
        for I in combinations(range(len(a)),nr):
            mass=sum(a[i] for i in I)
            start=h[I[0]]
            amt=[sum(a[i] for i in I if h[i]<=t) for t in range(L)]
            for J in combinations(range(len(c)),nc):
                if sum(c[j] for j in J)<mass: continue
                for stop in product(range(h[I[-1]],L+1),repeat=nc):
                    profit=u[start]-sum(u[t] for t in stop if t<L)
                    if profit<=0: continue
                    k=[sum(start<=t<q for q in stop) for t in range(L)]
                    residue={j:c[j] for j in J}
                    order=sorted(range(nc),key=lambda k:-stop[k])
                    plan=[]
                    for i in I:
                        need=a[i]
                        for l in order:
                            j=J[l]
                            take=min(need,residue[j])
                            if take: plan.append((i,j,take))
                            residue[j]-=take
                            need-=take
                        assert need==0
                    yield (set(I)|{~j for j in J},plan,residue,k,amt,(nc-1)*u[start],profit)

def test(e,c,t,y):
    return e[3][t]*y-e[4][t]+sum(max(c[j]-y,0)-max(v-y,0) for j,v in e[2].items())

def system(E,c,s,mass,knots):
    rows=[]
    for v in sorted(set().union(*(e[0] for e in E))):
        rows.append(([int(v in e[0]) for e in E],R(1)))
    for t,q in enumerate(s):
        rows.append(([e[3][t] for e in E],q))
        for y in knots:
            rhs=y*q+sum(max(v-y,0) for v in c)-mass[t]
            if rhs<0: return None
            rows.append(([max(test(e,c,t,y),0) for e in E],rhs))
    ids=[i for i in range(len(E)) if all(row[i]<=rhs for row,rhs in rows)]
    B=[tuple(R(row[i],rhs) for i in ids) for row,rhs in rows if rhs and any(row[i] for i in ids)]
    return [E[i] for i in ids],B

def packing(B,profit,H,stats):
    if not profit: return []
    m=len(B)
    cols=list(zip(*B,strict=True))
    assert all(max(col)==1 and min(col)>=0 for col in cols)
    zeta=R(1,2*H*H)
    w=[R(1)]*m
    load=[R()]*m
    counts=[0]*len(cols)
    U=sum(profit)
    value=R()
    while True:
        ratios=[p/dot(w,b) for p,b in zip(profit,cols)]
        j=max(range(len(cols)),key=ratios.__getitem__)
        U=min(U,sum(w)*ratios[j])
        top=max(load)
        if top and value>=(1-2*zeta)*top*U:
            x=[R(i,top) for i in counts]
            assert all(dot(row,x)<=1 for row in B)
            return x
        assert top<m/zeta**2
        counts[j]+=1
        value+=profit[j]
        for i,b in enumerate(cols[j]):
            if b:
                load[i]+=b
                w[i]*=1+zeta*b
        stats['updates']+=1

def moments(E,c,s,y,delta,A,knots,stats):
    stats['tilt_calls']+=1
    W=[[-e[5]] for e in E]
    for t,q in enumerate(s):
        def val(l):
            return l*(q+2*A)+sum(max(v-l,0) for v in c)-dot(y,[test(e,c,t,l) for e in E])
        l=min(knots,key=val)
        stats['positive_knots']+=l>0
        def mark(v,theta): return int(v>l)+theta*int(v==l)
        def dropped(e,theta):
            return sum(mark(c[j],theta)-mark(v,theta) for j,v in e[2].items())
        def slope(theta):
            return q+2*A-sum(mark(v,theta) for v in c)-dot(y,[e[3][t]-dropped(e,theta) for e in E])
        right=slope(R(0))
        left=slope(R(1))
        assert right>=0 and (not l or left<=0)
        theta=right/(right-left) if l and right>0 else R()
        assert 0<=theta<=1 and slope(theta)*l==0
        stats['fractional_slope']+=0<theta<1
        for i,e in enumerate(E):
            dec=dropped(e,theta)
            W[i][0]+=delta[t]*dec
            z=test(e,c,t,l)-l*(e[3][t]-dec)
            assert z>=-2*l
            W[i].append(z)
    return W

def realize(a,c,E,S):
    X=blank(a,c)
    left=list(c)
    shared=set(range(len(a)))
    for i in sorted(S):
        for k,j,z in E[i][1]:
            X[k][j]+=z
            left[j]-=z
            shared.discard(k)
    assert min(left)>=0
    sweep(X,a,left,sorted(shared))
    assert list(map(sum,X))==list(a)
    assert sum(0<v<q for v,q in zip(left,c))<=len(a)
    return X

def quotas(G,delta,M,H):
    """Distinct positive floors of the capped cash grid. Thin equivalent schedules."""
    N=H**4
    pools=[]
    for dp in delta:
        step=G/(N*dp)
        if step<1:
            pool=list(range(1,min(M,int(step*N))+1))
        else:
            pool=[min(M,int(k*step)) for k in range(1,min(N,ceil(M/step))+1)]
        pools.append(pool)
    yield from product(*pools)

def round_candidate(a,c,f,delta,mass,knots,s,E,H,d,pair,A,stats):
    res=system(E,c,s,mass,knots)
    if res is None: return None
    E,B=res
    x=packing(B,[e[-1] for e in E],H,stats)
    E=[e for e,p in zip(E,x) if p]
    x=[p for p in x if p]
    y=[p if pair else p/2 for p in x]
    W=moments(E,c,s,y,delta,A,knots,stats)
    chosen,eta=round_matching([e[0] for e in E],x,W,len(a),d,pair,stats)
    if sum(eta)>A: raise ArithmeticError('actual deletion exceeds budget')
    X=realize(a,c,E,chosen)
    val=charge(X,f)
    assert val<=sum(f)+dot(delta,s)-dot(y,[e[-1] for e in E])+4*A*sum(delta)
    return val,X

def both(a,c,f,h,u,H,G,d,A,stats):
    delta=[p-q for p,q in zip(u,[*u[1:],0])]
    mass=[sum(z for z,l in zip(a,h) if l<=t) for t in range(len(u))]
    best=None
    for pair in (True,False):
        E=list(offers(a,c,h,u,pair))
        knots=sorted(set([0,*c]+[v for e in E for v in e[2].values()]))
        for s in quotas(G,delta,len(c),H):
            stats['guesses']+=1
            ans=round_candidate(a,c,f,delta,mass,knots,s,E,H,d,pair,A,stats)
            if ans and (best is None or ans[0]<best[0]): best=ans
    return best

def schedule(f,H):
    rho=1+R(1,H)
    K=H**2
    prices=[]
    h=[]
    for p in f:
        if p<=0: break
        if not prices or p*rho<prices[-1]: prices.append(p)
        h.append(len(prices)-1)
    if not prices:
        yield []
        return
    pos=[0]
    for hi,lo in zip(prices,prices[1:]):
        target=hi/lo
        powers=[(1,rho)]
        while 2*powers[-1][0]<=K:
            count,factor=powers[-1]
            nxt=factor*factor
            if nxt>target: break
            powers.append((2*count,nxt))
        gap=0
        x=R(1)
        for count,factor in reversed(powers):
            if gap+count<=K and x*factor<=target:
                x*=factor
                gap+=count
        pos.append(pos[-1]+gap)
    for off in sorted({0}|{x%K+1 for x in pos if x%K+1<K}):
        blocks=[]
        for _,it in groupby(range(len(h)),key=lambda i:(pos[h[i]]-off)//K):
            rows=list(it)
            lo,hi=h[rows[0]],h[rows[-1]]
            blocks.append((rows,[h[i]-lo for i in rows],prices[lo:hi+1]))
        yield blocks

def capped(b,n,cap):
    y=1
    while n:
        if n%2: y=min(y*b,cap)
        n//=2
        b=min(b*b,cap)
    return y

def parameters(n,G,u,H):
    """Return None exactly when the exact-block rule suffices."""
    r=H**2+1
    target=G/(8*H**2*r*u)
    if target<=6: return None
    cap=ceil(target)
    if capped(2,63*(48*H*H)**2,cap)>=target: return None
    d=ceil(48*H**2*(1+R(1,H))**(2*H**2))
    J3=capped(3*d,3*(21*d*d+2),cap)
    if 5+J3>=target: return None
    return d,r*(5+J3)+R(6*n,d)

def block(a,c,f,h,u,H,stats):
    X=blank(a,c)
    sweep(X,a,list(c),range(len(a)))
    G=charge(X,f)
    if G==sum(f):
        stats['trivial']+=1
        return X
    par=parameters(len(a),G,u[0],H)
    if par is None:
        stats['exact']+=1
        return exact(a,c,f,G)
    stats['round']+=1
    answer=both(a,c,f,h,u,H,G,*par,stats)
    return answer[1] if answer and answer[0]<G else X

def solve(supply,demand,fees,H=8192,stats=None):
    bound(H)
    if not __debug__: raise RuntimeError('enable assertions')
    if stats is None: stats=Counter()
    a,b,f=[list(map(R,z)) for z in (supply,demand,fees)]
    if not a or not b or len(a)!=len(f) or min(a)<=0 or min(b)<=0 or min(f)<0 or sum(a)!=sum(b):
        raise ValueError('positive balanced margins and nonnegative fees required')
    perm=descending(f)
    sorted_f=[f[i] for i in perm]
    best=None
    for layout in schedule(sorted_f,H):
        stats['schedules']+=1
        X=blank(a,b)
        rem=list(b)
        end=0
        for ids,h,u in layout:
            entry=rem.copy()
            rows=[perm[t] for t in ids]
            cols=[j for j,v in enumerate(rem) if v]
            sub=block([a[i] for i in rows],[rem[j] for j in cols],
                      [f[i] for i in rows],h,u,H,stats)
            for i,line in zip(rows,sub):
                for j,amount in zip(cols,line):
                    X[i][j]=amount
                    rem[j]-=amount
            # A split is relative to this block. An inherited partial column
            # can stay partial without being split, even in the selected set.
            assert all(0<=z<=c<=d for z,c,d in zip(rem,entry,b))
            old={j for j,c in enumerate(entry) if 0<c<b[j]}
            split={j for j,z in enumerate(rem) if 0<z<entry[j]}
            partial={j for j,z in enumerate(rem) if 0<z<b[j]}
            assert len(old)<=end and len(split)<=len(rows) and partial-old<=split
            end+=len(rows)
            assert len(partial)<=end
        sweep(X,a,rem,perm[end:])
        assert list(map(sum,X))==a and list(map(sum,zip(*X)))==b and min(map(min,X))>=0
        cost=charge(X,f)
        if best is None or cost<best[0]: best=cost,X
    return best

def _integer_text(value):
    """Exact decimal output only. Keep Python's input and process limits intact."""
    try:
        return str(value)
    except ValueError:
        # Decimal conversion can exceed the configured limit even if every
        # operand fitted. Use small groups and join once, without floats.
        magnitude=abs(value)
        low=[]
        while magnitude>=10**9:
            magnitude,tail=divmod(magnitude,10**9)
            low.append(f'{tail:09d}')
        return ('-' if value<0 else '')+str(magnitude)+''.join(reversed(low))

def _rational_text(value):
    top=_integer_text(value.numerator)
    return top if value.denominator==1 else top+'/'+_integer_text(value.denominator)

if __name__=='__main__':
    import sys
    obj=json.load(sys.stdin,parse_float=str)
    H=obj.get('H',8192)
    stats=Counter()
    val,X=solve(obj['supply'],obj['demand'],obj['fee'],H,stats)
    print(json.dumps(dict(cost=_rational_text(val),flow=[[_rational_text(t) for t in row] for row in X],
                          H=H,bound=_rational_text(bound(H)),counts=stats),indent=2))
