"""Re-integrate the two biases without using any prescribed edge currents."""
from fractions import Fraction as Q
from collections import defaultdict
from functools import lru_cache
from device import design, injection_margin
import sys
if not __debug__: raise SystemExit("run without -O")

def verify(data):
    rows,pts,edges=data
    L=len(rows[0])
    assert all(len(row)==L and all(x>0 for x in row) for row in rows)
    assert pts[:2]==[(0,L),(L,0)]
    assert all(0<=x<=L and 0<=v<=L for x,v in pts)
    @lru_cache(None)
    def primitive(b,x):
        return sum(k*max(0,min(x-i,1)) for i,k in enumerate(rows[b]))
    flux=[[Q(0),Q(0)] for _ in pts]
    adj=[set() for _ in pts]
    for u,v,b,w in edges:
        assert 0<=u<len(pts) and 0<=v<len(pts) and u!=v
        assert 0<=b<len(rows) and w>0
        adj[u].add(v); adj[v].add(u)
        for side,sign in enumerate([1,-1]):
            cur=sign*w*(primitive(b,pts[v][side])-primitive(b,pts[u][side]))
            flux[u][side]+=cur
            flux[v][side]-=cur
    seen=set(); stack=[0]
    while stack:
        u=stack.pop()
        if u not in seen:
            seen.add(u)
            stack.extend(adj[u]-seen)
    assert len(seen)==len(pts)
    f,r=flux[0]
    assert f>0 and r>0 and flux[1]==[-f,-r]
    assert all(x==y==0 for x,y in flux[2:])
    return f,r

def shoot(rows):
    # Bilayer candidate followed by independent maximizing-cell integration.
    L=len(rows[0]); n=L//2
    a=sum(rows[0][:n])+rows[0][n]/2
    b=sum(rows[0][n+1:])+rows[0][n]/2
    S=a/b
    assert rows[1]==rows[0][::-1]
    x=y=Q(0); itinerary=[]
    while x<L and y<L:
        i,j=int(x),L-1-int(y)
        slope=max(row[i]/row[j] for row in rows)/S
        step=min(i+1-x,(L-j-y)/slope)
        assert step>0
        x+=step; y+=step*slope
        itinerary.append((i,j))
    assert x==y==L
    return S,itinerary

def tails(d,cut,h):
    # Propagate probability on signed differences, treating stopped states as absorbing.
    p=h/(1+h)
    prob={0:Q(1)}
    for _ in range(d):
        nxt=defaultdict(Q)
        for k,val in prob.items():
            if abs(k)>=cut:nxt[k]+=val
            else:
                nxt[k+1]+=val*p
                nxt[k-1]+=val*(1-p)
        prob=nxt
    assert sum(prob.values())==1
    return sum(v for k,v in prob.items() if k<0),sum(v for k,v in prob.items() if k<=0)

def check(n,d,c,bound=None,t=Q(7,5),h=Q(4,3),a=Q(1,256)):
    data=design(n,d,t,h,a,c)
    rows,pts,edges=data
    f,r=verify(data)
    F,E=tails(d,c,h)
    z=1-rows[1][0]
    assert injection_margin(n,t,a,z,F,E)[1]>=0
    assert Q(2)/(1+h**c)<=F+E<1
    if c>=d: assert (F+E)**2<=(4*h/(1+h)**2)**d
    assert (f,r)==(1-2*a+2*n*(1-F),1+2*n*E)
    S,path=shoot(rows)
    assert 1<S<t
    gain=max(f,r)/min(f,r)/S
    assert gain<2*n+1
    if bound:
        assert bound[0]<gain<bound[1]
    print(f"m={2*n+1} depth={d} stop={c} V={len(pts)} rods={len(edges)} S={float(S):.10f} "
          f"f={float(f):.10f} r={float(r):.10f} R/S={float(gain):.12f} path={path}",flush=True)
    return data

def bad_test():
    rows,pts,edges=check(2,3,3)
    orig=verify((rows,pts,edges))
    u,v,b,w=edges[0]
    assert verify((rows,pts,[(v,u,b,w)]+edges[1:]))==orig
    assert verify((rows,pts,[(u,v,b,w/2)]*2+edges[1:]))==orig
    bad=[
        (rows,pts,edges[1:]),(rows,pts,edges+[(u,v,b,-w)]),
        (rows,pts,[(u,v,b,w*2)]+edges[1:]),(rows,pts,[(u,v,1-b,w)]+edges[1:]),
        (rows,pts,edges+[(u,u,b,w)]),(rows,pts+[(1,1)],edges),
        (rows,pts[:2]+[(6,0)]+pts[3:],edges),
        (rows,pts[:2]+[(pts[2][0],pts[2][1]+Q(1,100))]+pts[3:],edges),
        (rows,pts,edges[:len(edges)//2]+[(i,j,(1,0,2)[k],s) for i,j,k,s in edges[len(edges)//2:]]),
        ([[0]+rows[0][1:]]+rows[1:],pts,edges)]
    for case in bad:
        try:verify(case)
        except AssertionError:continue
        raise AssertionError("missed negative control")
    for kw in [dict(h=Q(1)),dict(h=Q(7,5)),dict(n=0),dict(z=0),dict(z=Q(1,5)),dict(a=0)]:
        try:design(**(dict(depth=5)|kw))
        except ValueError:continue
        raise AssertionError("accepted invalid input "+str(kw))
    print("PASS 2 invariances, 10 corrupted devices and 6 rejected parameter sets")

if __name__=="__main__":
    bad_test()
    for k in (1,2,3,5):check(k,4,9)
    check(2,9,1)
    check(2,9,11,t=Q(81,80),h=Q(161,160),a=Q(1,640))
    if "--quick" not in sys.argv:
        check(2,171,19,(Q(3101,1000),Q(3102,1000)))
    print("PASS all assertions. Only printed decimals are rounded.")
