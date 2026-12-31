"""Deterministic exact tests, incl. an independent capacitated-support oracle."""
import sys
from fractions import Fraction as R
from random import Random
from collections import Counter
from itertools import product, combinations
from math import ceil
import solver as s

def opt(a,c,f):
    # Each listed support may contain unused cells. Min over all lists is exact.
    n,m=len(a),len(c)
    T=[sum(x for i,x in enumerate(a) if k>>i&1) for k in range(1<<n)]
    J=[sum(x for j,x in enumerate(c) if k>>j&1) for k in range(1<<m)]
    feasible=[[k for k in range(1,1<<m) if J[k]>=x] for x in a]
    best=None
    for y in product(*feasible):
        value=sum(v.bit_count()*p for v,p in zip(y,f))
        if best is not None and best<=value: continue
        masks=[0]
        for v in y: masks+=[a|v for a in masks]
        if all(J[k]>=t for k,t in zip(masks,T)): best=value
    assert best is not None
    return best

def partition(rng,N,k):
    q=[0]+sorted(rng.sample(range(1,N),k-1))+[N]
    return [y-x for x,y in zip(q,q[1:])]

def full():
    rng=Random(13019)
    stat=Counter()
    worst=R()
    win=None
    for i in range(300):
        n,m=rng.randint(1,4),rng.randint(1,3)
        a=partition(rng,9,n)
        b=partition(rng,9,m)
        f=[rng.choice([0,0,2,2,3,5,9,47]) for _ in a]
        H=[2,3,8192][i%3]
        val,X=s.solve(a,b,f,H,stat)
        O=opt(a,b,f)
        assert O<=val<=O*s.bound(H)
        if not O: stat['free']+=1
        if O and val/O>worst: worst,win=val/O,(a,b,f,H)
        k=R(2**131+1,7**61)
        l=R(3**89+1,5**33)
        w,Z=s.solve([v*k for v in a],[v*k for v in b],[v*l for v in f],H)
        assert w==l*val and Z==[[v*k for v in row] for row in X]
        c=[b[0]+rng.randrange(4),*b[1:]]
        f=[1+q for q in f]
        X=s.blank(a,c)
        s.sweep(X,a,list(c),range(n))
        Y=s.exact(a,c,f,s.charge(X,f))
        assert s.charge(Y,f)==opt(a,c,f)
        assert list(map(sum,Y))==a and all(t<=v for t,v in zip(map(sum,zip(*Y)),c))
    for bad in [([1],[2],[1]),([1],[1],[-1]),([0],[0],[0]),([],[1],[]),([1],[1],[])]:
        try: s.solve(*bad)
        except ValueError: continue
        raise AssertionError(bad)
    print('300 full inputs + 300 rescalings + 300 partial top-column optima + 5 rejects',dict(sorted(stat.items())))
    print('maximum observed ratio on positive cases',worst,win)
    assert s.precision(R(1,1500))==8192

def grid():
    rng=Random(318)
    checks=0
    for H in (2,3,4):
        N=H**4
        for _ in range(250):
            M=rng.randint(1,25)
            dp=R(rng.randint(1,40),rng.randint(1,40))
            G=dp*M+R(rng.randint(1,99),7)
            actual=set(q for q, in s.quotas(G,[dp],M,H))
            ref={min(int(i*G/(dp*N)),M) for i in range(1,N+1)}-{0}
            assert actual==ref
            for q in range(1,M+1):
                k=ceil(q*dp*N/G)
                v=min(M,int(k*G/(N*dp)))
                assert v in actual and q<=v and (v-q)*dp<G/N
                checks+=1
    print('Cash grids 750, quota witnesses',checks)

def matching():
    rng=Random(41688)
    totals=Counter()
    trials=0
    for pair in (True,False):
        for size in (4,8,13):
            for case in range(21):
                n=size
                E=[]
                for j in range(size+2):
                    r,c=(1,1) if pair else rng.choice([(1,1),(1,2),(2,1)])
                    E.append(set(rng.sample(range(n),r))|{~t for t in rng.sample(range(n),c)})
                used=s.incidence(E,range(len(E)))
                x=[R(1,max(len(used[v]) for v in e)) for e in E]
                W=[[R(rng.randint(-23,41),rng.randint(1,7)) for j in range(2)] for e in E]
                out,loss=s.round_matching(E,x,W,n,4,pair,totals)
                assert sum(loss)<=n
                trials+=1
    # Small cubic component. Parallel labels are also allowed in the random tests.
    E=[{0,1,-1},{0,1,-2},{-1,-2,0},{-1,-2,1}]
    x=[R(1,3)]*4
    law=s.local_law(set(range(4)),x,s.graph(E,set(range(4))),R(1,2))
    assert law[frozenset()]==R(1,3) and len(law)==5
    # Cycle cutting and deletion propagation.
    J=list(range(25))+[~k for k in range(25)]
    v=[z for pair in zip(J[:25],J[25:]) for z in pair]
    for r in [2,3]:
        E=[{v[(i+j)%50] for j in range(r)} for i in range(50)]
        base=[R(1,r)]*len(E)
        cores,batches=s.split(E,base,25,1,4,r==2,totals)
        assert all(len(t)<=4 for t in cores)
        if r==3: assert batches and totals['centers']>0
    # Different total mass after compression, even with one strictly positive statistic.
    J=[{0,-1},{1,-2}]
    a=[R(1,4),R(1,4)]
    v=s.compress(J,a,[[2],[1]])
    assert sum(v)>sum(a) and s.dot(v,[2,1])==s.dot(a,[2,1])
    print('Negative control, untracked mass',sum(a),'->',sum(v))
    print('Signed matching trials',trials,'and two cycles',dict(sorted(totals.items())))

def reduced():
    rng=Random(825105)
    totals=Counter()
    for case in range(30):
        n,m=rng.choice([(2,2),(2,3),(3,2),(3,3)])
        a=list(map(R,partition(rng,8,n)))
        c=list(map(R,partition(rng,8,m)))
        f=[R(4)]+[R(1)]*(n-1)
        h=[0]+[1]*(n-1)
        X=s.blank(a,c)
        s.sweep(X,a,list(c),range(n))
        cost=s.charge(X,f)
        val,Y=s.both(a,c,f,h,[R(4),R(1)],2,cost,3,R(n),totals)
        assert list(map(sum,Y))==a and list(map(sum,zip(*Y)))==c and val==s.charge(Y,f)
        assert opt(a,c,f)<=val
    print('Reduced budgets, 30 forced two-family blocks',dict(sorted(totals.items())))
    # Reach positive thresholds and fractional supporting slopes with an explicit feasible point.
    # Six isolated pairs, target y=x, row size 1, capacity 5, count 4, one tier.
    n=6
    a=[R(1)]*n
    c=[R(5)]*n
    h=[0]*n
    u=[R(1)]
    E=[e for e in s.offers(a,c,h,u,True) if e[1][0][0]==e[1][0][1]]
    x=[R(1,3)]*n
    q=[4]
    knots=[R(0),R(4),R(5)]
    items,B=s.system(E,c,q,[R(6)],knots)
    assert items==E and all(s.dot(b,x)<=1 for b in B)
    A=R(1,2)
    stats=Counter()
    W=s.moments(E,c,q,x,[R(1)],A,knots,stats)
    S,loss=s.round_matching([e[0] for e in E],x,W,n,4,True,stats)
    assert sum(loss)<=A and stats['positive_knots'] and stats['fractional_slope']
    Y=s.realize(a,c,E,S)
    assert s.charge(Y,u*n)<=sum(u*n)+4-sum(x)+4*A
    print('Hand budget, nonintegral supporting slope',dict(sorted(stats.items())),'loss',sum(loss),'kept',len(S))
    # Eight disjoint two-column reservations, different deadlines, early residual one.
    n=8
    a=[R(6)]*n+[R(8)]
    c=[R(t) for _ in range(n) for t in (5,2)]
    h=[0]*n+[1]
    u=[R(4),R(1)]
    f=[u[t] for t in h]
    E=[e for e in s.offers(a,c,h,u,False) if e[3]==[2,1] and len(e[1])==2 and
       e[1][0][1]==2*e[1][0][0] and e[1][1][1]==2*e[1][0][0]+1]
    assert len(E)==n and all(e[1][0][2]==5 and e[1][1][2]==1 for e in E)
    stat=Counter()
    x=[R(1)]*n
    s0=[16,16]
    knots=list(map(R,[0,1,2,5]))
    E1,B=s.system(E,c,s0,[48,56],knots)
    assert E1==E and all(s.dot(b,x)<=1 for b in B)
    try: s.round_candidate(a,c,f,[R(3),R(1)],[48,56],knots,s0,E,2,4,False,R(0),Counter())
    except ArithmeticError as ex: assert 'deletion exceeds' in str(ex)
    else: raise AssertionError('expected an insufficient zero budget')
    result=s.round_candidate(a,c,f,[R(3),R(1)],[48,56],knots,s0,E,2,4,False,R(1),stat)
    assert stat['kept_mixed']==2 and result[0]==s.charge(result[1],f)
    print('Two deadlines on disjoint triples, zero rejected, budget one verified',dict(sorted(stat.items())),'cost',result[0])

def dual_check():
    # Independent enumeration of all vertices of a bounded two-variable LP.
    rng=Random(973)
    cases=0
    worst=R(1)
    for H in (2,3,5):
        for _ in range(18):
            B=[(R(1),R(0)),(R(0),R(1))]
            B.extend((R(rng.randrange(1,11),10),R(rng.randrange(1,11),10)) for _ in range(3))
            p=[R(rng.randrange(1,16)),R(rng.randrange(1,16))]
            eq=[(a,b,R(1)) for a,b in B]+[(1,0,R(0)),(0,1,R(0))]
            optimum=R()
            for (a,b,c),(d,e,f) in combinations(eq,2):
                det=a*e-b*d
                if not det: continue
                x,y=(c*e-b*f)/det,(a*f-c*d)/det
                if x>=0 and y>=0 and all(u*x+v*y<=1 for u,v in B):
                    optimum=max(optimum,x*p[0]+y*p[1])
            x,y=s.packing(B,p,H,Counter())
            ratio=(p[0]*x+p[1]*y)/optimum
            assert 1-R(1,H*H)<=ratio<=1
            worst=min(worst,ratio)
            cases+=1
    print('Vertex-enumerated two-variable MW programs',cases,'worst observed',worst)

def shifts():
    rng=Random(7091)
    checks=0
    for H in (2,3,5,8):
        K=H**2
        rho=1+R(1,H)
        for _ in range(50):
            f=sorted([R(rng.randrange(1,15))*rho**rng.randrange(2*K) for i in range(15)],reverse=True)
            u=[]
            h=[]
            for q in f:
                if not u or q*rho<u[-1]: u.append(q)
                h.append(len(u)-1)
            pos=[0]
            for p,q in zip(u,u[1:]):
                pos.append(pos[-1]+max(j for j in range(1,K+1) if q*rho**j<=p))
            target=set()
            for off in range(K):
                groups=[(pos[t]-off)//K for t in h]
                target.add(tuple(i for i in range(1,len(f)) if groups[i]!=groups[i-1]))
                checks+=1
            got={tuple(rows[0] for rows,_,_ in layout if rows[0]) for layout in s.schedule(f,H)}
            assert got==target
    print('Shift membership checks',checks,'across 200 fee lists')

if __name__=='__main__':
    if not __debug__: raise RuntimeError('enable assertions')
    print('Python',sys.version.split()[0])
    full()
    grid()
    shifts()
    dual_check()
    matching()
    reduced()
    print('PASS')
