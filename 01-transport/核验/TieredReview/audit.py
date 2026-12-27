"""Independent verification of tiered.py. No edits or monkey-patching of source.

Use python -B audit.py. Captures a complete DP table after each event. Replay
every exactly feasible physical plan on selected blocks through the actual
representatives, with comparison sums computed from the underlying partial plan.
"""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product, combinations
from pathlib import Path
from random import Random
from sys import version, path, settrace

import inspect

path.insert(0,str(Path(__file__).resolve().parents[2]/'05_Matching'))
import tiered as tr
import plan

def find_line(prefix):
    src, start = inspect.getsourcelines(tr.block_plan)
    (line,) = [i for i, s in enumerate(src, start) if s.strip().startswith(prefix)]
    return line

AT_GENERATE = find_line('if any((m-1)*x')
AT_COMMIT = find_line('live = after')
AT_PRUNE = AT_GENERATE+1
counts = Counter()
witnesses = {}

def snapshot(c,a,h,price):
    tables = []
    def capture(frame,kind,data):
        if frame.f_code is not tr.block_plan.__code__:
            return
        if kind == 'line':
            ln = frame.f_lineno
            if ln == AT_COMMIT:
                d = frame.f_locals
                tables.append((d['after'],tuple(d['future']),tuple(d['grid'])))
            elif ln == AT_GENERATE:
                counts['generated'] += 1
            elif ln == AT_PRUNE:
                counts['pruned'] += 1
        return capture
    settrace(capture)
    try:
        paid,fixed,owner,rel = tr.block_plan(c,a,h,price)
    finally:
        settrace(None)
    assert len(tables) == len(c)+len(a)
    return tables,paid,fixed,owner,rel

def audit_block(c,a,h):
    m,n,L = len(c),len(a),max(h)+1
    price = tuple(5**(L-t-1) for t in range(L))
    tables,paid,fixed,owner,rel = snapshot(c,a,h,price)
    N = n+m
    J = m*N
    base = sum(c)-sum(a)
    # Row and column event order, independently built by grouped values.
    sizes = sorted(set(c+a),reverse=True)
    events = []
    for z in sizes:
        events.extend((z,0,j) for j,y in enumerate(c) if y == z)
        events.extend((z,1,i) for i,y in enumerate(a) if y == z)
    levels = [val for val,_,_ in events]+[0]
    seen = [set(i for _,s,i in events[:k] if s) for k in range(N+1)]
    future = [tuple(sum(x for i,x in enumerate(a) if h[i]>t and i not in seen[k])
                    for t in range(L)) for k in range(N+1)]
    grid = tables[0][2]
    primitives = {base,*a,*(x-y for x,y in zip(levels,levels[1:])),0}
    assert grid == tuple(sorted({u*(1<<i) for u in primitives
                                 for i in range((m*(N+1)).bit_length())}))
    def state(releases,match,k):
        # Direct partial profile from the columns. Never integrate slots.
        cut = levels[k]
        assigned = {j:i for i,j in enumerate(match) if j>=0}
        assert len(assigned) == sum(j>=0 for j in match)
        o = tuple(sum(r==l and j not in assigned for j,r in enumerate(releases)) for l in range(L+1))
        parts = [y-(a[assigned[j]] if j in assigned else cut) if releases[j]>=0 else 0
                 for j,y in enumerate(c)]
        assert min(parts) >= 0
        w = tuple(sum(z for z,r in zip(parts,releases) if r>t) for t in range(L))
        b = tuple(base+sum(a[i] for i in seen[k] if h[i]>t and match[i]<0) for t in range(L))
        cost = sum(price[r] for r in releases if 0<=r<L)
        return o,w,b,tuple(releases),tuple(match),cost
    def index(st):
        cells = []
        for w,b in zip(st[1],st[2]):
            upper = max(w,b)
            j = max(i for i,u in enumerate(grid) if u<=upper)
            v = grid[j]
            if not v:
                assert not upper
                cells.append((0,0))
            else:
                assert upper<2*v
                z = Q((w-b)*J,v)
                r = z.numerator//z.denominator
                assert -2*J <= r < 2*J and v*r <= (w-b)*J < v*(r+1)
                cells.append((j,r))
        return st[0],tuple(cells)
    def check_weak(st,k):
        return all(m*(u-y-f)<=u for u,y,f in zip(st[1],st[2],future[k]))
    start = state([-1]*m,[-1]*n,0)
    for k,(tab,future1,g) in enumerate(tables,1):
        assert g==grid and future1==future[k]
        for key,st in tab.items():
            assert state(st[3],st[4],k)==st and index(st)==key
            assert check_weak(st,k)
            counts['real_states']+=1
    assert min(s[-1] for s in tables[-1][0].values()) == paid
    final = state(rel,owner,N)
    assert final[-1] == paid and check_weak(final,N)
    moved = state(fixed,owner,N)
    assert all(x<=y for x,y in zip(moved[1],moved[2]))
    for t in range(L):
        assert sum(z<=t<r for z,r in zip(fixed,rel))<=1
    counts['blocks'] += 1
    counts['releases_advanced'] += sum(x<y for x,y in zip(fixed,rel))
    best = None
    replayed = set()
    for owners in product(*[[-1]+[j for j,y in enumerate(c) if x<=y] for x in a]):
        assigned = {j:i for i,j in enumerate(owners) if j>=0}
        if len(assigned) != sum(j>=0 for j in owners):
            continue
        windows = [range(h[assigned[j]]+1 if j in assigned else 0,L+1) for j in range(m)]
        for releases in product(*windows):
            counts['physical_plans']+=1
            full = state(releases,owners,N)
            if any(x>y for x,y in zip(full[1],full[2])):
                continue
            counts['feasible_plans']+=1
            best = full[-1] if best is None else min(best,full[-1])
            key = releases,tuple(releases[j] if j>=0 else -1 for j in owners)
            if key in replayed:
                continue
            replayed.add(key)
            counts['feasible_traces']+=1
            actual = start
            V = [base]*L
            target_rel,target_assign = [-1]*m,[-1]*n
            for k,(_,side,idx) in enumerate(events,1):
                rr,mm = list(actual[3]),list(actual[4])
                if not side:
                    target_rel[idx] = rr[idx] = releases[idx]
                elif owners[idx]>=0:
                    target_assign[idx] = owners[idx]
                    ell = releases[owners[idx]]
                    # Intentionally use the LAST eligible physical column.
                    mm[idx] = max(j for j,r in enumerate(rr) if r==ell and j not in mm)
                ref = state(target_rel,target_assign,k)
                raw = state(rr,mm,k)
                assert raw[0]==ref[0] and raw[-1]<=ref[-1]
                assert check_weak(raw,k)
                K = index(raw)
                rep = tables[k-1][0][K]
                assert rep[-1]<=raw[-1]
                for t, (q,_) in enumerate(K[1]):
                    delta = lambda s:s[1][t]-s[2][t]
                    v = grid[q]
                    assert V[t]<=v
                    assert delta(ref)<=future[k][t]
                    assert abs(delta(raw)-delta(ref))*J <= (k-1)*V[t]
                    assert abs(delta(rep)-delta(ref))*J <= k*v
                    assert abs(delta(rep)-delta(raw))*J < v or v==0 and delta(rep)==delta(raw)
                    if m*delta(raw)>raw[1][t]:
                        counts['needs_future']+=1
                    if delta(rep)!=delta(raw):
                        counts['changed_gap']+=1
                    if delta(rep)>delta(raw):
                        counts['increased_gap']+=1
                    if rep[1][t]<actual[1][t] or rep[2][t]<actual[2][t]:
                        counts['coordinate_decrease']+=1
                        witnesses.setdefault('decrease',(c,a,h,releases,owners,k,t,
                            tuple((s[1][t],s[2][t]) for s in (actual,raw,rep)),V[t],v))
                    if delta(rep)>future[k][t]:
                        counts['needs_relaxation']+=1
                        witnesses.setdefault('relax',(c,a,h,releases,owners,k,t,
                            delta(ref),delta(raw),delta(rep),future[k][t],v))
                    if delta(raw)>future[k][t]:
                        counts['prefilter_needs_relaxation']+=1
                        witnesses.setdefault('before_filter',(c,a,h,releases,owners,k,t,
                            delta(ref),delta(raw),delta(rep),future[k][t],v))
                    V[t]=v
                counts['trace_steps']+=1
                actual = rep
            assert actual[-1] <= full[-1] and check_weak(actual,N)
    assert paid<=best
    counts['strict_payment_savings'] += paid<best

def blocks():
    rng = Random(280194)
    for c,a,h in [((1001,1003,1005),(998,996,1006,8,1),(0,0,1,0,0)),((2,2,1),(3,2),(0,1)),((1,1),(1,1),(0,1)),((7,),(2,3,2),(0,2,1)),
                  ((7,7,8),(1,2,7,4),(0,1,1,2)),((13,5,4),(1,2,7,4),(0,1,1,2))]:
        audit_block(c,a,h)
    for trial in range(115):
        n,m=rng.randint(2,4),rng.randint(2,3)
        L=rng.randint(1,min(n,3))
        layers=list(range(L))+[rng.randrange(L) for _ in range(n-L)]
        rng.shuffle(layers)
        size=rng.choice((4,10,500,10**5,10**8)) if trial<107 else 2**(1300+trial)
        denom=1 if trial<107 else 2**521-1
        c=tuple(size+rng.randint(0,8) for _ in range(m))
        a=tuple(max(1,size+rng.randint(-12,6)) if i<m else rng.randint(1,7) for i in range(n))
        if sum(a)>sum(c):
            c=(c[0]+sum(a)-sum(c),)+c[1:]
        scaled=lambda vec:vec if denom==1 else tuple(Q(x,denom) for x in vec)
        audit_block(scaled(c),scaled(a),tuple(layers))
    print("DP replay",dict(counts),flush=True)
    print("Witnesses",witnesses,flush=True)
    assert counts['changed_gap'] and counts['needs_future'] and counts['pruned']
    assert counts['prefilter_needs_relaxation'] and counts['coordinate_decrease']
    assert counts['releases_advanced'] and counts['strict_payment_savings']


def oracle(a,b,fee):
    """Enumerate allowed support masks. Use ALL Hall cuts, not leaf recursion."""
    n,m=len(a),len(b)
    rows=range(1<<n)
    source=[sum(z for i,z in enumerate(a) if (mask>>i)&1) for mask in rows]
    dest=[sum(z for j,z in enumerate(b) if (mask>>j)&1) for mask in range(1<<m)]
    masks=[sorted((k for k in range(1,1<<m) if dest[k]>=x),key=int.bit_count) for x in a]
    # If feasible for an allowed mask, a support no larger exists.
    # Every optimal support is also one of the masks enumerated here.
    best=None
    for subset in product(*masks):
        cost=sum(k.bit_count()*f for k,f in zip(subset,fee))
        if best is not None and cost>=best:
            continue
        unions=[0]*(1<<n)
        for s in range(1,1<<n):
            i=s.bit_length()-1
            mask=unions[s^(1<<i)]|subset[i]
            if source[s]>dest[mask]:
                break
            unions[s]=mask
        else:
            best=cost
    assert best is not None
    return best

def composed(total,n):
    for cuts in combinations(range(1,total),n-1):
        yield tuple(y-x for x,y in zip((0,)+cuts,cuts+(total,)))

def global_audit():
    rng=Random(250912)
    stats=Counter()
    worst=(Q(0),())
    def check(a,b,f,rho,K):
        nonlocal worst
        opt=oracle(a,b,f)
        cost,flow=tr.solve(a,b,f,rho,K)
        assert min(map(min,flow))>=0
        assert tuple(map(sum,flow))==a and tuple(map(sum,zip(*flow)))==b
        assert cost==sum(u for u,row in zip(f,flow) for z in row if z)
        g=rho/(K*(rho-1))
        beta=min(Q(2),(4*rho-1)/(2*rho-g)) if 2*rho>g else Q(2)
        assert tr.bound(rho,K)==beta
        assert opt<=cost and cost+max(f)<=2*opt
        assert 2*g>=1 or cost*(2*rho-g)+(2*rho-1-g)*max(f)<=(4*rho-1)*opt
        stats['cases']+=1
        stats['exact']+=cost==opt
        stats['zero']+=opt==0
        stats['improved_bound']+=2*g<1
        if 2*g<1 and len({v for v in f if v})>K:
            stats['improved_with_required_boundary']+=int(all(len(p)>1 for p in tr.layouts(f,rho,K)))
        if opt and cost/opt>worst[0]:
            worst=(cost/opt,(a,b,f,rho,K))
    for n,m in ((1,3),(2,2),(2,3),(3,2),(3,3),(4,2)):
        for total in range(max(n,m),7):
            for a,b in product(composed(total,n),composed(total,m)):
                f=rng.choice([(0,)*n,(2,)*n,(0,8,3,7)[:n],(5,0,5,5)[:n],(17,8,3,1)[:n]])
                check(a,b,f,Q(3,2),24)
    for trial in range(70):
        n,m=4,rng.randint(2,3)
        total=rng.randint(5,16)
        a=rng.choice(tuple(composed(total,n)))
        b=rng.choice(tuple(composed(total,m)))
        f=[1,6,37,229]
        rng.shuffle(f)
        check(a,b,tuple(f),Q(5),3)
    for trial in range(19):
        n,m=rng.randint(2,4),rng.randint(2,3)
        # Distinct, large independent denominators from the flow itself.
        hidden=[[Q(rng.randint(2,6),(1<<rng.randint(100,1400))-1) for _ in range(m)] for _ in range(n)]
        a,b=tuple(map(sum,hidden)),tuple(map(sum,zip(*hidden)))
        f=tuple(Q(1<<rng.randint(0,1200),(1<<rng.randint(100,1300))-1) for _ in range(n))
        check(a,b,f,*tr.parameters(Q(1,(1<<1800)-1)))
    assert tr.solve([3,2],[1,2,2],[7,1])[0]==16
    x=plan.solve_instance([3,2],[1,2,2],[7,1])
    assert x['cost']==x['lower_bound']=='15' and x['optimal']
    assert oracle((3,2),(1,2,2),(7,1))==15
    print("Global Hall verification",dict(stats),"worst ratio",worst[0],"at",worst[1],flush=True)
    print("Example costs 16 for tiered.solve, 15 for plan.solve_instance, exact Hall optimum 15",flush=True)

def constants():
    checked=0
    for p in range(1,51):
        for q in range(1,201):
            e=Q(p,q)
            rho,K=tr.parameters(e)
            assert (4*rho-1)<(Q(3,2)+e)*(2*rho-rho/(K*(rho-1)))
            x=min(e,Q(1,3))
            K0=(1+x)*(3+2*x)/(2*x*x*(1+2*x))
            assert K0.denominator>1 and K-1<K0<K
            checked+=1
    for e in [Q(1,3),Q(1,6),Q(1,10),Q(1,100)]:
        rho,K=tr.parameters(e)
        g=rho/(K*(rho-1))
        print("eps",e,"rho",rho,"K",K,"gamma",g,"multiplier",tr.bound(rho,K),"deduction",(2*rho-1-g)/(2*rho-g))
    print("Parameters checked",checked,flush=True)

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Run without -O")
    print("Python",version,"target SHA256",sha256(Path(tr.__file__).read_bytes()).hexdigest(),flush=True)
    blocks()
    global_audit()
    constants()
    print("PASS",flush=True)
