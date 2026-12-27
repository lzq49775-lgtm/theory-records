"""Brute-force sensor allocation and discretized adaptive minimax tests."""
from functools import lru_cache
from itertools import combinations,combinations_with_replacement
from random import Random
from safe_marginals import Reading,Q
from sensor_plan import regret,all_pairs,Width,zero_logs

if not __debug__:raise RuntimeError("use Python without -O")

def all_transfers():
    # All hidden stage widths equal a specified integer times (1-log 2)/2.
    # H_i > u_i > t_i is enforced, and v=K=w=1 realizes every stage.
    rng=Random(67491)
    net=tests=placements=0
    for m in [2,3,4,5]:
        for _ in range(40):
            sizes=[1]*m
            for j in range(rng.randrange(0,11-m)):sizes[rng.randrange(m)]+=1
            trains=[]
            weights={}
            for j,size in enumerate(sizes,1):
                rows=[]
                prev=Q(0)
                for i in range(1,size+1):
                    weight=rng.randint(1,12)
                    D=weight*2**(size-i)
                    rows.append(Reading(prev+D,prev+Q(D,2)))
                    prev+=Q(D,2)
                    weights[j,i]=weight
                trains.append(rows)
            def residual(selection):
                a=[0]*m
                for key,y in weights.items():
                    if key not in selection:a[key[0]-1]+=y
                return sum(sorted(a)[-2:])
            net+=1
            for b in range(len(weights)+1):
                chosen,gap=all_pairs(trains,b)
                opts=[residual(positions) for positions in combinations(weights,b)]
                target=min(opts)
                expected=Width(Q(target,2),((Q(1,2),Q(target,2)),)) if target else Width()
                assert len(chosen)==b and len(set(chosen))==b
                assert gap==expected and residual(chosen)==target
                placements+=len(opts)
                tests+=1
    print("All transfers:",net,"networks,",tests,"budgets,",placements,"placements checked.")

@lru_cache(maxsize=None)
def game(x,widths,k):
    # The adversary can show each integer value 0,...,width. Even widths
    # include midpoints, and using a closed grid checks limiting cases.
    T=sum(widths)
    if x<=0 or x>=T:return (Q(0),Q(0))
    if k==0:return (2*min(x,T-x),Q(2*x*(T-x),T))
    policy=[]
    for i,w in enumerate(widths):
        if i and widths[i-1]==w:continue
        rest=widths[:i]+widths[i+1:]
        children=[game(x-y,rest,k-1) for y in range(w+1)]
        policy.append(tuple(map(max,zip(*children))))
    return tuple(map(min,zip(*policy)))

def decisions():
    tests=0
    for n in range(1,6):
        for v in combinations_with_replacement([2,4,6,8,10],n):
            for x in range(-1,sum(v)+2):
                for k in range(n+1):
                    assert game(x,v,k)==regret(-x,sum(v)-x,sum(v[:n-k])),(x,v,k)
                    tests+=1
    print("Two choices: adaptive integer-grid games checked",tests,"memoized subgames",game.cache_info().currsize)

def logs():
    rng=Random(39172)
    for j in range(1250):
        ts=[(Q(rng.randint(1,100),rng.randint(1,100)),rng.randint(-5,5)) for _ in range(5)]
        p=Q(1)
        for x,y in ts:p*=x**y
        assert zero_logs(ts)==(p==1)
        assert zero_logs(ts+[(1/p,1)])
    print("Rational log equality tests: 2500")
if __name__=="__main__":
    logs()
    all_transfers()
    decisions()
    print("PASS")
