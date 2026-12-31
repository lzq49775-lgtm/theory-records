"""Finite witnesses. Run from the supplement root with python -B -S checks/replay.py."""
from pair import build,laws
from verify import Q,physical,optimal,overlap
import sys

def formula(n,t,z,even):
    if even: return t
    c=sum((t*t*z)**(-r)+z**(-r)/t for r in range(1,n+1))
    return (t*c+1)/(c+1)

def check(n,d,B,t,h,a,even=False,bounds=None):
    table,V,edges=data=build(n,d,B,t,h,a,even=even)
    f,r=physical(data)
    z=table[0][n-1]/t
    m=2*n+1+int(even)
    assert len(table[0])==m
    assert all(x*y==t*z**n for x,y in zip(*table))
    assert all(max(row[i]/row[m-1-i] for row in table)<=t for i in range(m))
    assert all(table[0][i]!=table[0][i-1] for i in range(1,m))
    F,E=overlap(d,B,h)
    assert F+E<=Q(1,4)
    assert (f,r)==(1-2*a+2*n*(1-F),1+2*n*E)
    S,path=optimal(table)
    assert 1<S==formula(n,t,z,even)<=t and (S==t)==even
    gain=f/r/S
    assert f>r and gain<2*n+1
    assert len(edges)<=2*n*(3*(d+1)*(2*B+1)+6)+1
    if bounds: assert bounds[0]<gain<bounds[1]
    print(f"m={m} d={d} B={B} vertices={len(V)} rods={len(edges)} cells={len(path)} "
          f"S={float(S):.11f} f={float(f):.10f} r={float(r):.10f} R/S={float(gain):.12f}",flush=True)
    return data

def cases():
    for t in [Q(2),Q(7,5),Q(101,100)]:
        for z in [Q(1,64),Q(1,127),Q(1,5000)]:
            for n in range(1,10):
                for even in [True,False]:
                    s,path=optimal(laws(n,even,t,z))
                    assert s==formula(n,t,z,even)
                    assert len(path)==(2*n+2 if even else 4*n+1)
    print("PASS 162 exact SP ray comparisons, 3 through 20 bands")
    for n,even in [(1,False),(2,False),(3,False),(5,False),(1,True),(2,True),(4,True)]:
        check(n,13,14,Q(2),Q(39,20),Q(1,16),even)
    # Both signs of the count difference, a tie and nonuniform leaf depths.
    data=check(2,32,7,Q(2),Q(7,4),Q(1,16))
    rows,V,edges=data
    f,r=physical(data)
    u,v,k,w=edges[0]
    assert physical((rows,V,[(v,u,k,w)]+edges[1:]))==(f,r)
    assert physical((rows,V,[(u,v,k,w/2)]*2+edges[1:]))==(f,r)
    # A blind reflection of the first half retains the incorrect geometry.
    br=len(edges)//2
    wrong=edges[:br]+[(u,v,k,src[3]) for src,(u,v,k,_) in zip(edges[:br],edges[br:-1])]+edges[-1:]
    tests=[(rows,V,wrong),(rows,V,edges[:-1]),(rows,V,edges[1:]),
           (rows,V,[(u,v,1-k,w)]+edges[1:]),(rows,V,[(u,v,k,2*w)]+edges[1:]),
           (rows,V,edges+[(u,u,k,w)]),(rows,V,edges+[(u,v,k,-w)]),
           (rows,V+[(1,1)],edges),(rows,V[:2]+[(0,0)]+V[3:],edges)]
    for item in tests:
        try: physical(item)
        except AssertionError: continue
        raise AssertionError("corrupt witness survived")
    for kwargs in [dict(B=1),dict(t=1),dict(h=Q(7,5)),dict(z=0),dict(z=Q(1,5)),dict(a=0)]:
        try: build(**(dict(n=1,d=5)|kwargs))
        except ValueError:continue
        raise AssertionError("parameter control")
    print("PASS two invariances, nine graph corruptions, six rejected inputs")
    if "--quick" not in sys.argv:
        for n,bounds in [(1,(Q(2066,1000),Q(2067,1000))),(2,(Q(3359,1000),Q(3360,1000)))]:
            check(n,201,19,Q(7,5),Q(11,8),Q(1,256),bounds=bounds)
        print("PASS strict intervals (2.066,2.067) and (3.359,3.360)")
    print("PASS rational checks. Decimals rounded for display.")
if __name__=="__main__":cases()
