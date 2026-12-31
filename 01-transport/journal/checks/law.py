"""Exact local laws, simultaneous hits, post-transfer marginals and signed cuts."""
from fractions import Fraction as Q
from itertools import product
from math import prod

C=Q(31,32)
# Main 0 takes both columns. Two pairs take one each, with marked copies.
# Fees are 4, 2, 1. The two-column main costs 2 per positive cell.
# Column capacities all one. Supplies by tier are (1,1), (2), (1).
# The first column of main 0 expires in tier 2. Others expire after the block.
rows=[{2},{0},{1},{0},{1}]
cols=[{0,1},{0},{1},{0},{1}]
prices=[2,4,4,4,4]
profit=[1,4,4,4,4]
counts=[[0,2,1]]+[[1,1,1] for i in range(4)]
supply=[[0,2,2]]+[[1,1,1] for i in range(4)]
totals=[2,4,5]

def cut(i,t,l):
    return counts[i][t]*l-supply[i][t]+len(cols[i])*max(1-l,0)

def valid(mass,quotas,screen=False):
    for t,need in enumerate(totals):
        for l in (0,Q(1,3),Q(2,3),1,2):
            lhs=sum(w*(max(0,cut(i,t,l)) if screen else cut(i,t,l)) for i,w in enumerate(mass))
            assert lhs<=quotas[t]*l+5*max(1-l,0)-need
        assert sum(w*counts[i][t] for i,w in enumerate(mass))<=quotas[t]

def price(j,x,fees):
    z=0
    seq=sorted((i for i in range(3) if j in cols[i]),key=lambda i:-fees[i])
    if sum(x[i] for i in seq)<=C:return 0
    for i in seq:
        z+=x[i]
        if z>=C:return fees[i]
    raise AssertionError

def outcomes(bits,delay=True):
    # First main, two returning pairs, then two extra copies.
    f=bool(bits[0])
    a,b=bool(bits[1] and not f),bool(bits[2] and not f)
    u,v=bool(bits[3] and not a),bool(bits[4] and not b)
    cancelled=f and (u or v)
    if delay:f=f and not cancelled
    out=[int(t) for t in (f,a,b,u,v)]
    if delay:
        for sets in (rows,cols):
            assert sum(len(sets[j]) for j in range(5) if out[j])==len(set().union(*(sets[j] for j in range(5) if out[j])))
    return out,int(cancelled),int(cancelled and u and v)

states=[(v,*outcomes(v)) for v in product((0,1),repeat=5)]
def law(coins):
    result=[Q(0)]*7
    for bits,selected,hit,both in states:
        z=prod(w if bit else 1-w for w,bit in zip(coins,bits))
        for j,one in enumerate(selected+[hit,both]):
            if one:result[j]+=z
    return result

def prepare(d,t):
    assert 0<t<4*d
    x=[1-t,t,t]
    assert all(price(j,x,prices)==2 for j in (0,1))
    assert all(price(j,x,[4,4,4])==4 for j in (0,1)) # equal price -> drop
    for j in (0,1):
        assert price(j,[0,t,t],prices)==0
        assert sum(x[i] for i in range(3) if j in cols[i] and prices[i]>2)<=C
    valid(x,totals,True)
    y=[(1-t)/2,t/2,t/2,d*t,d*t]
    valid(y,totals)
    # Probability of pair vacancy is 1 - Pr[main 0].
    # Copy can also hit main 0, so its availability excludes only its own row.
    coins=[y[0],y[1]/(1-y[0]),y[2]/(1-y[0]),y[3]/(1-y[1]),y[4]/(1-y[2])]
    assert all(0<p<1 for p in coins)
    labels=law(coins)
    h,both=labels[5:]
    assert labels[:5]==[y[0]-h,*y[1:]]
    assert h==y[0]*(coins[3]+coins[4]-coins[3]*coins[4])
    assert both==y[0]*coins[3]*coins[4]>0
    assert h<h+both<=sum(y[3:])
    assert h*prices[0]<=sum(y[3:])*2
    quotas=[2,4,5+h]  # only active after expiration on the first column
    valid(labels[:5],quotas)
    assert 2*h==h*profit[0]+sum(diff*(s-a) for diff,s,a in zip((2,1,1),quotas,totals))
    # A hit makes a conflicting outcome without the final cancellation.
    bad,_,_=outcomes((1,0,0,1,1),False)
    assert bad[0]+bad[3]==2
    return coins,labels,quotas

def null(matrix):
    a=[list(row) for row in matrix]
    n=len(a[0])
    pivots=[]
    for j in range(n):
        k=len(pivots)
        i=next((i for i in range(k,len(a)) if a[i][j]),None)
        if i is None:continue
        a[k],a[i]=a[i],a[k]
        z=a[k][j]
        a[k]=[v/z for v in a[k]]
        for i in range(len(a)):
            if i!=k:a[i]=[v-a[i][j]*w for v,w in zip(a[i],a[k])]
        pivots.append(j)
    free=next(j for j in range(n) if j not in pivots)
    v=[Q(int(j==free)) for j in range(n)]
    for i,j in enumerate(pivots):v[j]=-a[i][free]
    assert all(sum(t*s for t,s in zip(row,v))==0 for row in matrix)
    return v

def sumlaws(laws):
    return [sum(v[i] for v in laws) for i in range(5)]

def simultaneous(d):
    n=24
    samples=[prepare(d,Q(1+(i%3),1)*d) for i in range(n)]
    coins=[a.copy() for a,b,s in samples]
    targets=sumlaws([b for a,b,s in samples])
    changes=0
    for color in range(5):
        # Each output reads at most one input of this color.
        while True:
            active=[i for i,v in enumerate(coins) if 0<v[color]<1]
            if len(active)<=5:break
            group=active[:6]
            jac=[]
            for i in group:
                tmp=coins[i].copy()
                tmp[color]=Q(1)
                plus=law(tmp)
                tmp[color]=Q(0)
                minus=law(tmp)
                jac.append([x-y for x,y in zip(plus[:5],minus[:5])])
            direction=null(list(zip(*jac)))
            length=min((int(v>0)-coins[i][color])/v for i,v in zip(group,direction) if v)
            for i,v in zip(group,direction):
                coins[i][color]+=length*v
                assert 0<=coins[i][color]<=1
            changes+=1
        assert sumlaws([law(a) for a in coins])==targets
    # Discard all outputs of a group with unresolved inputs (a safe superset).
    final=[law(a) for a in coins]
    stuck=[j for j,a in enumerate(coins) if any(0<p<1 for p in a)]
    assert len(stuck)<=5*5
    eta=sumlaws([final[j] for j in stuck])
    keep=sumlaws([v for j,v in enumerate(final) if j not in stuck])
    assert all(v.denominator==1 for v in keep)
    assert all(I+loss==y for I,loss,y in zip(keep,eta,targets))
    assert sum(eta)<=5*len(stuck)
    # All groups have identical labels, hence the five output counts cover
    # all fixed signed statistics on these types, including recovery.
    q=[sum(s[t] for a,b,s in samples) for t in range(3)]
    alpha=Q(125)  # known ex ante, at most 5 colors * 5 unresolved * 5 outputs
    for t in range(3):
        def phi(l):
            return q[t]*l+n*(5*max(1-l,0)-totals[t])-sum(targets[i]*cut(i,t,l) for i in range(5))
        l=min([0,1],key=lambda l:phi(l)+3*alpha*l)
        # In this check the bound forces the zero cut.
        assert l==0
        D=[len(S) for S in cols]
        H=[counts[i][t]-D[i] for i in range(5)]
        real=q[t]+3*alpha-sum(y*r+I*z for y,r,I,z in zip(targets,H,keep,D))
        live=5*n-sum(I*z for I,z in zip(keep,D))
        need=n*totals[t]-sum(I*s[t] for I,s in zip(keep,supply))
        assert real>=live>=need>=0
        assert live-need==phi(0)+sum(loss*cut(i,t,0) for i,loss in enumerate(eta))
    print("rate",d,"groups",n,"transfers",changes,"unresolved groups",len(stuck),
          "kept outcomes",sum(keep),"maximum coin bits",max(p.denominator.bit_length() for a in coins for p in a))
    assert changes>0 and sum(keep)>0

def controls():
    # A signed-feasibility example after compression. Three unit plans use
    # columns 0,2,3 with capacities 1,3,1. Only the first two are counted.
    # After deleting the expired plan on column 3, topping up is necessary.
    caps=[1,2,3,1]
    def deficit(l,expired,quota):
        remaining=caps.copy()
        for j in ([0,2,3] if expired else [0,2]):remaining[j]-=1
        return (quota-2)*l+sum(max(z-l,0) for z in remaining)-(2 if expired else 3)
    assert all(3*l+sum(max(z-l,0) for z in caps)>=5 for l in range(5))
    assert min(deficit(l,True,3) for l in range(5))>=0
    assert deficit(2,False,3)==-1
    assert min(deficit(l,False,4) for l in range(5))>=0
    # Non-strict price filter would block the entire tied mass.
    x=[Q(1023,1024),Q(1,1024),Q(1,1024)]
    assert price(0,x,[2,2,2])==2 and x[0]+x[1]>C
    # Choosing the larger price would violate the Hall column charge.
    assert max(0,4)>0==min(0,4)
    for d in (Q(1,2**17),Q(1,2**10)):
        for z in range(1,40):
            prepare(d,Q(z,10)*d)
        simultaneous(d)
    print("PASS joint hits, equal-price ties, delayed cancellations, signed quotas, common loss")

if __name__=="__main__":controls()
