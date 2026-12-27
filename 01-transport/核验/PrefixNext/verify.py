"""Small independent oracles for the cumulative-capacity algorithm.
Run from this directory with python -B verify.py. No output files are used.
"""
from collections import Counter,defaultdict
from fractions import Fraction as Q
from itertools import product,combinations,combinations_with_replacement,permutations
from math import ceil
from random import Random
from activation import (plan,repair,solve,parameters,guarantee,layouts)

def options(a,c):
    for r in range(min(len(a),len(c))+1):
        for rows in combinations(range(len(a)),r):
            for cols in permutations(range(len(c)),r):
                if all(a[i]<=c[j] for i,j in zip(rows,cols)):
                    mat=[-1]*len(a)
                    for i,j in zip(rows,cols):
                        mat[i]=j
                    yield tuple(mat)

def check_plan(c,a,h,L,rel,mat):
    chosen=[j for j in mat if j>=0]
    if len(set(chosen))!=len(chosen):
        return False
    if any(a[i]>c[j] or h[i]>=rel[j] for i,j in enumerate(mat) if j>=0):
        return False
    # Directly simulate the second-stage fill, without the cumulative formula.
    rem=list(c)
    for i,j in enumerate(mat):
        if j>=0:
            rem[j]-=a[i]
    for i in sorted(range(len(a)),key=lambda i:h[i]):
        if mat[i]>=0:
            continue
        left=a[i]
        for j in sorted(range(len(c)),key=lambda j:rel[j]):
            if rel[j]<=h[i]:
                delta=min(left,rem[j])
                rem[j]-=delta
                left-=delta
        if left:
            return False
    return True

def oracle(c,a,h,prices):
    L=len(prices)
    best=None
    for rel in product(range(L+1),repeat=len(c)):
        paid=sum(prices[u] for u in rel if u<L)
        if best is not None and paid>=best:
            continue
        for mat in options(a,c):
            if check_plan(c,a,h,L,rel,mat):
                best=paid
                break
    assert best is not None
    return best

def one_block(count):
    stats=Counter()
    small=[x for n in range(1,4) for x in combinations_with_replacement(range(1,4),n)]
    rng=Random(20261227)
    for a,c in product(small,repeat=2):
        if sum(a)>sum(c):
            continue
        for L in range(1,len(a)+1):
            h=tuple(rng.sample(range(L),L))+tuple(rng.randrange(L) for _ in range(len(a)-L))
            prices=tuple(2**(L-i) for i in range(L))
            exact=oracle(c,a,h,prices)
            count["oracle block inputs"]+=1
            for exp in range(L+1):
                val,rel,mat=plan(c,a,h,prices,exp,len(c),stats)
                assert check_plan(c,a,h,L,rel,mat)
                assert exact<=val<=exact+sum(prices[exp:])
                count["block calls"]+=1
    for _ in range(160):
        c=tuple(100000+rng.randrange(8) for _ in range(3))
        a=(100000+rng.randrange(6),100000+rng.randrange(6),99980)
        h=(0,1,2)
        prices=(4,2,1)
        val,rel,mat=plan(c,a,h,prices,0,0,stats)
        exact=oracle(c,a,h,prices)
        assert check_plan(c,a,h,3,rel,mat) and exact<=val<=exact+sum(prices)
        count["near-tie blocks"]+=1
    assert stats["unequal_merges"]>0
    # One deficient earlier tier, repair removes the later row's prior match.
    assert repair((100,),(1,99),(0,1),(2,),(-1,0),2,0)==((0,),(-1,-1))
    # Earlier matched row stays eligible after release moves forward.
    assert repair((100,),(99,1),(0,1),(2,),(0,-1),2,1)==((1,),(0,-1))
    print("internal events across explored states",dict(stats),flush=True)

def comparator(count):
    for masks in product(range(1,8),repeat=3):
        if masks[0]|masks[1]|masks[2]!=7:
            continue
        count["3-by-3 supports"]+=1
        b=tuple(sum((v>>j)&1 for v in masks) for j in range(3))
        a=tuple(v.bit_count() for v in masks)
        rows_at=[[i for i,v in enumerate(masks) if v&(1<<j)] for j in range(3)]
        for start in range(3):
            for end in range(start+1,4):
                for left in product(*(range(y+1) for y in b)):
                    if sum(left)!=sum(a[start:]) or sum(0<c<y for c,y in zip(left,b))>start:
                        continue
                    for tiers in combinations_with_replacement(range(end-start),end-start):
                        if set(tiers)!=set(range(max(tiers)+1)):
                            continue
                        L=max(tiers)+1
                        h=lambda i:tiers[i-start]
                        rel=[L]*3
                        mat=[-1]*(end-start)
                        for j,rows in enumerate(rows_at):
                            i=rows[0]
                            if not left[j] or i>=end:
                                continue
                            if i<start:
                                rel[j]=0
                            elif left[j]<b[j] or a[i]>1:
                                rel[j]=h(i)
                            else:
                                if len(rows)>1 and rows[1]<end:
                                    rel[j]=h(rows[1])
                                if h(i)<rel[j]:
                                    mat[i-start]=j
                        assert check_plan(left,a[start:end],tiers,L,rel,mat)
                        for t in range(L):
                            stop=start+sum(u<=t for u in tiers)
                            s=lambda i:sum(rs[0]<i for rs in rows_at)
                            e=lambda i:sum(a[:i])
                            dr=e(stop)-e(start)-(stop-start)
                            dd=e(stop)-e(start)-s(stop)+s(start)
                            d=sum(l<=t for l in rel)
                            assert d<=min(s(stop),s(start)+start+2*dr+dd)
                            count["prefix comparisons"]+=1
                        count["simultaneous plans"]+=1

def compositions(total,cells):
    for cut in combinations(range(total+cells-1),cells-1):
        positions=(-1,)+cut+(total+cells-1,)
        yield tuple(y-x-1 for x,y in zip(positions,positions[1:]))

def objectives(count):
    worst=Q(0)
    for n,m in product(range(1,4),repeat=2):
        for total in range(max(n,m),7):
            cases=defaultdict(set)
            for f0 in compositions(total,n*m):
                matrix=[f0[k:k+m] for k in range(0,len(f0),m)]
                a=tuple(map(sum,matrix))
                b=tuple(map(sum,zip(*matrix)))
                if min(a+b)==0:
                    continue
                count["integer matrices"]+=1
                cases[a,b].add(tuple(sum(x>0 for x in row) for row in matrix))
            for (a,b),degrees in cases.items():
                for f in sorted({(0,)*n,(1,)*n,(0,9,1)[:n],(7,3,1)[:n],(1,1000000,1)[:n]}):
                    opt=min(sum(x*y for x,y in zip(f,d)) for d in degrees)
                    aa=tuple(Q(x,7) for x in a)
                    bb=tuple(Q(x,7) for x in b)
                    ff=tuple(Q(x,11) for x in f)
                    val,x=solve(aa,bb,ff)
                    assert min(map(min,x))>=0 and tuple(map(sum,x))==aa
                    assert tuple(map(sum,zip(*x)))==bb
                    assert val==sum(y for y,row in zip(ff,x) for v in row if v)
                    assert opt<=val*11<=guarantee()*opt
                    count["rational instances"]+=1
                    if opt:
                        worst=max(worst,val*11/opt)
                    else:
                        count["zero optimum"]+=1
    print("maximum ratio on rational sample",worst,flush=True)

def constants(count):
    for r in range(1,100):
        eps=Q(r,100)
        assert guarantee(*parameters(eps))<Q(3,2)+eps
    assert guarantee()==Q(43,24)
    assert guarantee(*parameters(Q(1,10)))==Q(351,220)
    assert guarantee(*parameters(Q(1,100)))==Q(30501,20200)
    assert len(list(layouts([1,1,1],Q(3,2),24)))==1
    for n in (2,3,4,6,8,10,12):
        a=[n+1]*n
        b=[n]*n+[1]*n
        f=[1]*n
        v,x=solve(a,b,f)
        assert v==3*n-1
        count["limiting family"]+=1

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    counter=Counter()
    constants(counter)
    comparator(counter)
    one_block(counter)
    objectives(counter)
    print("completed",dict(counter))
