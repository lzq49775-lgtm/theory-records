"""Lemma 2. Compare the prescribed charge to the least signed quotas.
Only the local interfaces are tested. All amounts and masses are rational.
"""
from fractions import Fraction as Q
from itertools import accumulate, product

def dot(a,b):
    return sum(x*y for x,y in zip(a,b,strict=True))

def floors(c, supply, plans, y):
    """Least real quota per tier at fixed masses for all nonnegative cuts.
    Each plan gives its residual balances, prefix volumes and active counts.
    Between consecutive knots the signed slack is affine. Its slope on
    the last ray is the quota less the weighted count. Check zero separately.
    """
    knots = set(c)
    for resid,vol,count in plans:
        assert all(0 <= r <= b for r,b in zip(resid,c,strict=True))
        assert sum(c)-sum(resid)==vol[-1]
        knots.update(resid)
    def hinge(b,l):
        return sum(max(0,x-l) for x in b)
    def required(t,l):
        need=supply[t]-hinge(c,l)
        for (res,v,k),mass in zip(plans,y,strict=True):
            need+=mass*(k[t]*l-v[t]+hinge(c,l)-hinge(res,l))
        return need
    result=[]
    for t in range(len(supply)):
        assert required(t,0)<=0
        bounds=[dot(y,[k[t] for r,v,k in plans])]
        bounds.extend(Q(required(t,l),l) for l in knots if l>0)
        result.append(max(bounds))
    return tuple(result)

def tree():
    # One root cell and two child cells, one in a newly introduced column.
    # In the second instance the exhibited tree is also a minimum-cost table.
    for b0,b1 in [(2,1),(3,2)]:
        flows=((1,0),(b0-1,b1))
        supply=tuple(accumulate(map(sum,flows)))
        demand=tuple(map(sum,zip(*flows)))
        assert demand==(b0,b1)
        active=tuple(len({j for row in flows[:i] for j,v in enumerate(row) if v}) for i in (1,2))
        assert active==(1,2)
        tree_plan=[((0,0),supply,active)]
        for mass in (Q(1),Q(1,4),Q(0)):
            assert all(s>=u for s,u in zip(active,floors(demand,supply,tree_plan,[mass])))
        for first,child in [(4,2),(9,1),(Q(7,2),Q(3,2))]:
            delta=(first-child,child)
            pre=sum((sum(v>0 for v in row)-1)*fee for row,fee in zip(flows,(first,child)))
            profit=dot(delta,active)-pre
            wrong=profit+dot(delta,[len(demand)-k for k in active])
            assert pre==child!=first and profit==first
            assert wrong==2*first-child>first
            if first==4:assert wrong==6
            if b0==3:
                # The child alone supplies four units, more than either column.
                assert sum(flows[1])>max(demand)
                fee=sum(f for row,f in zip(flows,(first,child)) for v in row if v>0)
                assert fee==first+2*child
    print('PASS staggered tree, first price 4, prepayment 2, profit 4, inapplicable simultaneous-start charge 6')

def star(t):
    # The star ships two units at the second tier. Its columns have
    # deadline prices 1 and 0. Identical pair projections expire at block end.
    c=(1,)*5
    prefix=(2,4,5)
    delta=(2,1,1)
    main=((0,0,1,1,1),(0,2,2),(0,2,1))
    pairs=[(tuple(int(j!=i) for j in range(5)),(1,)*3,(1,)*3) for i in range(2)]
    plans=[main]+pairs+pairs
    p=(1-t)/2
    coin=t*t/(1-t/2)
    h=p*(1-(1-coin)**2)
    assert h>0
    aux=(t/2,t/2,t*t,t*t)
    assert p+aux[0]+aux[2]<=1
    # Check the initial packing via all subsets of its three labels.
    # Each projection here is identical to its associated one-cell main.
    for mask in product((0,1),repeat=3):
        mass=tuple(x*b for x,b in zip((1-t,t,t),mask))
        assert all(u<=s for u,s in zip(floors(c,prefix,plans[:3],mass),prefix))
    before=floors(c,prefix,plans,(p,*aux))
    after=floors(c,prefix,plans,(p-h,*aux))
    assert before==(2,4,5-p) and after==(2,4,5-p+h)
    # With the stated integer quotas, deleting the hit mass needs no
    # increase for signed feasibility. Still apply the rule in the paper.
    charge=tuple(0 if i==0 else h*(2-k) for i,k in enumerate(main[2]))
    adjusted=tuple(s+z for s,z in zip(prefix,charge))
    assert adjusted==(2,4,5+h)
    assert all(u<=s<=a for u,s,a in zip(after,prefix,adjusted))
    profit=dot(delta,main[2])-2
    assert profit==1 and dot(delta,charge)==h and profit*h+dot(delta,charge)==2*h
    # Conversely at the least real quotas before deletion, the cut at 1
    # forces all of the increment on the last tier. This is a signed test,
    # not an assertion about a grid guess or a choice by the full algorithm.
    assert after[-1]>before[-1] and after==tuple(s+z for s,z in zip(before,charge))
    print('PASS five columns, delta',t,'increase from (2,4,5) needed 0, prescribed',h)
    print('PASS last-tier minimum at fixed masses 5-p to 5-p+h, tight increase',h)
if __name__=='__main__':
    tree()
    for power in (17,10):
        star(Q(1,2**power))
    print('PASS Lemma 2 scope and sufficient versus least quota increments')
