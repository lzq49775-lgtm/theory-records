"""Check the shape restriction used for the rank-five core.
The control is a finite incidence system, not a transportation table.
"""
from itertools import combinations,product
from fractions import Fraction as Q
from random import Random

def conflict(edges):
    return [{j for j,f in enumerate(edges) if i!=j and e&f} for i,e in enumerate(edges)]

def test_positive():
    # Five independent perfect partitions into triples of rows and pairs
    # of columns give degree five, including coincident footprints.
    rng=Random(556718)
    tested=0
    high=0
    for n in range(1,23):
        for trial in range(12):
            parts=[]
            for _ in range(5):
                order=list(range(5*n))
                rng.shuffle(order)
                parts.append([v//5 for v in order])
            edges=[{(s,parts[s][i]) for s in range(5)} for i in range(5*n)]
            assert all(sum(s<3 for s,v in edge)==3 for edge in edges)
            assert all(sum((s,a) in e for e in edges)==5 for s in range(5) for a in range(n))
            graph=conflict(edges)
            assert max(map(len,graph))<=20
            high+=int(max(map(len,graph))==20)
            colors={}
            for i in sorted(range(len(edges)),key=lambda i:-len(graph[i])):
                forbidden={colors[j] for j in graph[i] if j in colors}
                colors[i]=next(c for c in range(20) if c not in forbidden)
            for c in range(20):
                selected=[e for i,e in enumerate(edges) if colors[i]==c]
                assert len(set().union(*selected))==5*len(selected)
            assert all(sum(Q(1,20) for c in range(20) if colors[i]==c)==Q(1,5)/4
                       for i in range(len(edges)))
            tested+=1
    print("balanced three-row two-column cores",tested,"attaining degree 20",high)
    assert high>0

def control():
    # The affine plane over four elements, completed with five directions.
    # Represent a+b*u by a+2*b with u^2=u+1. Addition is XOR.
    def times(x,y):
        a,b=x%2,x//2
        c,d=y%2,y//2
        return (a*c+b*d)%2+2*((a*d+b*c+b*d)%2)
    field=range(4)
    lines=[{4*x+(times(m,x)^c) for x in field}|{16+m} for m,c in product(field,repeat=2)]
    lines+=[{4*x+y for y in field}|{20} for x in field]
    lines.append(set(range(16,21)))
    assert len(lines)==21 and all(len(e)==5 for e in lines)
    assert all(len(a&b)==1 for a,b in combinations(lines,2))
    assert all(sum(i in e for e in lines)==5 for i in range(21))
    assert 21*Q(1,5)/4>1
    assert 3*len(lines)%5!=0
    print("negative control: rank five without the shape constraint, 21-clique, required mass 21/20")

if __name__=="__main__":
    test_positive()
    control()
    print("PASS")
