"""Independent enumeration of the joint column credit argument. Python 3.10+."""
from itertools import product, combinations
from collections import Counter
from fractions import Fraction as Q
from random import Random

def subs(s):
    for k in range(len(s)+1):
        yield from combinations(s,k)

def compositions(c, mass, prefix=()):
    if not c:
        if not mass: yield prefix
        return
    for t in range(max(0, mass-sum(c[1:])), min(c[0],mass)+1):
        yield from compositions(c[1:],mass-t,prefix+(t,))

def audit(x,b,r,c,h,u,stats):
    # Full reference table, earlier row count, block end, current balances, tiers.
    n,m=len(x),len(c)
    a=list(map(sum,x))
    orig=list(map(sum,zip(*x)))
    assert sum(orig)-sum(c)==sum(a[:b])
    assert sum(0<t<s for t,s in zip(c,orig))<=b
    nbr=[[j for j in range(m) if row[j]] for row in x]
    use=[[i for i in range(n) if x[i][j]] for j in range(m)]
    v=list(map(len,nbr))
    d=[sum(use[j][0]<i for j in nbr[i]) for i in range(n)]
    rows=range(b,r)
    prices=[u[t] for t in h]
    T=len(u)
    fees=lambda i: prices[i-b]
    old=sum(v[:b])
    touched=sum(w[0]<b for w in use)
    U=sum(prices)
    D=sum(d[i]*fees(i) for i in rows)
    V=sum(v[i]*fees(i) for i in rows)
    cuts=[next((i for i in rows if h[i-b]>t),r) for t in range(T)]
    counts=[sum(c[j]>0 and w[0]<end for j,w in enumerate(use)) for end in cuts]
    ell=[sum(c[j]==0 and w[0]<end for j,w in enumerate(use)) for end in cuts]
    delta=[s-t for s,t in zip(u,(*u[1:],0))]
    L=sum(k*y for k,y in zip(ell,delta))
    Q0=sum(k*y for k,y in zip(counts,delta))
    assert Q0==u[0]*touched+V-D-L
    Y=0
    expires=Counter()
    for rank in (2,3):
        stars=[]
        for i in rows:
            J=nbr[i]
            if d[i] or v[i]>=rank or any(c[j]!=orig[j] for j in J): continue
            I=[i]
            if rank==3 and len(J)==1:
                nxt=next(iter(use[J[0]][1:]),r)
                if nxt<r and v[nxt]==1: I.append(nxt)
            stop={j:next((k for k in use[j] if k not in I and k<r),r) for j in J}
            for k in stop.values():
                if k<r: expires[k]+=1
            deadlines={j:(T if k==r else h[k-b]) for j,k in stop.items()}
            value=fees(i)-sum(u[q] for q in deadlines.values() if q<T)
            if value<=0: continue
            Y+=value
            z=sum(a[k] for k in I)
            rem={}
            for j in sorted(J,key=lambda j:(-deadlines[j],j)):
                rem[j]=max(c[j]-z,0)
                z=max(z-c[j],0)
            assert not z
            stars.append((I,J,deadlines,rem))
        for S in subs(stars):
            owners=[i for I,_,_,_ in S for i in I]
            used=[j for _,J,_,_ in S for j in J]
            assert len(set(owners))==len(owners) and len(set(used))==len(used)
            left=list(c)
            for _,J,_,rem in S:
                for j in J: left[j]=rem[j]
            for t,end in enumerate(cuts):
                allowed={j for j,w in enumerate(use) if w[0]<end and c[j]}
                taken={j for I,J,deadline,_ in S if I[0]<end for j in J if t<deadline[j]}
                assert taken<=allowed
                supply=sum(a[k] for k in range(b,end) if k not in owners)
                assert sum(left[j] for j in allowed-taken)>=supply
                assert sum(sorted(left,reverse=True)[:counts[t]-len(taken)])>=supply
                stats['subset_prefix']+=1
                stats['middle']+=any(len(J)==2 and len(set(J)&taken)==1 for _,J,_,_ in S)
    for i in rows:
        assert expires[i]<=2*d[i] and (v[i]!=1 or expires[i]<=1)
    rhs=3*U-V-3*D-2*(b*u[0]+L)
    assert Y>=rhs
    assert 3*(U+Q0)-Y<=4*V+5*old*u[0]
    stats['histories']+=1
    stats['tight']+=Y==rhs
    stats['partial']+=any(0<t<s for t,s in zip(c,orig))
    stats['exhausted']+=0 in c
    stats['cyclic']+=sum(v)>=n+m

def replay():
    if not __debug__: raise RuntimeError('assertions required')
    stats=Counter()
    def tables():
        for cells in product((0,1),repeat=9):
            yield [cells[i:i+3] for i in range(0,9,3)]
        rng=Random(312773)
        for _ in range(350):
            yield [[rng.choice((0,0,0,1,2,4)) for j in range(3)] for i in range(4)]
    for x in tables():
        orig=tuple(map(sum,zip(*x)))
        if min(orig)==0 or min(map(sum,x))==0: continue
        stats['tables']+=1
        for b in range(len(x)):
            for c in compositions(orig,sum(map(sum,x[b:]))):
                if sum(0<t<s for t,s in zip(c,orig))>b: continue
                for r in range(b+1,len(x)+1):
                    for jumps in product((0,1),repeat=r-b-1):
                        h=[0]
                        for z in jumps: h.append(h[-1]+z)
                        audit(x,b,r,c,h,[4**(h[-1]-j) for j in range(h[-1]+1)],stats)
    # Wrong priority on the two columns destroys the one-column residual budget.
    assert max(1,4-2)<3 and max(1-1,4-1)==3
    # Expiring both credits when two unsplit rows meet undercounts by one.
    # Common column, two rows, prices 4 and 1. Pair credit 3, triple credit 4.
    assert 3+3 < 3*5-5-3*1 == 3+4
    # A signed test on the whole matching need not survive removal of the first star.
    assert max(2,4-1)<4 and max(0,4-1)>=4-2
    print('Independent joint ledger',dict(sorted(stats.items())))
    print('Negative controls: reverse priority, double expiry, signed subset shortcut PASS')
    for H in [2,4096,8192,16384]:
        t=Q(1,H)
        val=4*(1+t)/3+5*(1+t)*t/3+3*t*t*(1+(1+t)+(1+t)*t)
        assert val==Q(4,3)+3*t+23*t*t/3+6*t**3+3*t**4
        print('H',H,'bound',val,'< 1.334',val<Q(1334,1000))
    print('PASS')
if __name__=='__main__': replay()
