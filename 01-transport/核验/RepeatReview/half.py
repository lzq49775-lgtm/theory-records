"""Structural checks of direct high-degree deletion in the half-marginal variant.
The test inputs carry a direct injection of all but r edges to incident vertices,
the only rank consequence needed for the new steps.
"""
from collections import Counter,defaultdict,deque
from fractions import Fraction as Q
from random import Random

T=Counter()
def run(E,r,D):
    N=len(E)
    n=len({v for e in E for v in e if v%2==0})
    N0=3*n+r
    assert D>=2 and N<=N0
    assert all(2<=len(e)<=3 and {v%2 for v in e}=={0,1} for e in E)
    assert all(i in E[i] for i in range(N-r))
    def incident(I):
        M=defaultdict(set)
        for i in I:
            for v in E[i]: M[v].add(i)
        assert len(I)<=len(M)+r
        return M
    live=set(range(N))
    A=incident(live)
    z={i:Q(1,max(len(A[v]) for v in E[i])) for i in live}
    # For large deg vertices this local feasible construction can have tiny edges.
    assert all(sum(z[i] for i in inc)<=1 for inc in A.values())
    tiny={i for i in live if z[i]*D<1}
    live-=tiny
    adj={i:set.union(*(A[v] for v in E[i]))-{i} for i in live}
    batches=[]
    def move(inc):
        step={max(ids,key=lambda i:(z[i],-i)) for ids in inc.values() if 0<len(ids)<=2}
        assert step and all(sum(z[j] for j in (adj[i]&live)|{i})<=2 for i in step)
        batches.append(step)
        live.difference_update(step)
        return len(step)
    while True:
        A=incident(live)
        m=sum(1<=len(ids)<=2 for ids in A.values())
        if m*D<=N0: break
        assert 3*move(A)>=m
    assert len(batches)<=3*D
    T["warm batches"]+=len(batches)
    high={v for v in A if len(A[v])>=4}
    bad=set().union(*(A[v] for v in high))
    assert len(high)<=2*Q(N0,D)+3*r and sum(z[i] for i in bad)<=len(high)
    live-=bad
    assert max(map(len,incident(live).values()),default=0)<=3
    G={i:adj[i]&live for i in live}
    def reach(i,d):
        out={i}
        todo=deque([(i,d)])
        while todo:
            j,left=todo.popleft()
            if not left: continue
            for k in G[j]-out:
                todo.append((k,left-1));out.add(k)
        return out
    unused=set(live)
    cores=set()
    seeds=set()
    while unused:
        i=min(unused)
        ball=reach(i,D)
        if len(ball)<=D:
            assert all(G[j]<=ball for j in ball)
            cores.update(ball)
            unused-=ball
        else:
            assert all(j not in reach(i,2*D) for j in seeds)
            seeds.add(i)
            unused-=reach(i,2*D)
    assert len(seeds)*(D+1)<=len(live)
    live-=cores|seeds
    assert all(reach(i,2*D)&seeds for i in live)
    wave=0
    while live:
        move(incident(live))
        wave+=1
        assert wave<=4*D
        assert all(not (reach(i,wave//2)&seeds) for i in live)
    assert sum(z[i] for i in tiny|bad|seeds)<=Q(12*n,D)+5*r
    assert sum(map(len,batches))+len(cores|tiny|bad|seeds)==N
    placed=set(cores)
    for batch in reversed(batches):
        for i in sorted(batch):
            assert sum(z[j] for j in adj[i]&placed)<=2-z[i]
            placed.add(i)
    T.update({"graphs":1,"seeds":len(seeds),"tiny":len(tiny),"high":len(high),
              "dropped_at_high":len(bad),"cores_edges":len(cores),"waves":wave,
              "reverse_steps":sum(map(len,batches))})
    T["longest_wave"]=max(T["longest_wave"],wave)

def main():
    rng=Random(112716)
    for D in (3,4,7,10,16):
        for n in (6,8,20,54,100,230):
            E=[{i,(i+1)%n,(i+2)%n} for i in range(n)]
            run(E,0,D)
            F=[e.copy() for e in E]
            F[0]={0,1,3}
            run(F,0,D)
    for _ in range(300):
        n=2*rng.randint(5,72)
        r=rng.randint(0,4)
        E=[]
        for i in range(n+r):
            v=i%n
            x=2*rng.randrange(n//2)+(1-v%2)
            E.append({v,x,rng.randrange(n)})
        run(E,r,rng.randint(2,20))
    assert T["high"] and T["seeds"] and T["tiny"] and T["warm batches"]
    print("half-marginal schedule",dict(T))
    for H in (16384,32768):
        rho=1+Q(1,H)
        p=Q(H-1,2*H)
        xi=rho/H
        a=2*(rho-1)+2*xi
        x0=rho-1+(1+p)*(1+rho)*xi+(rho+1)/H
        ratio=(3-2*p+(1-p)*a+x0)/(2-p)
        assert (1+rho)*p<1 and ratio<Q(1334,1000)
        print("H",H,"ratio",ratio,float(ratio))
if __name__=="__main__":
    if not __debug__: raise ValueError("Assertions required")
    main()
    print("PASS")
