"""Independently integrate every rod, check actual connectivity and compute the SP optimum."""
from fractions import Fraction as Q
from collections import Counter
from functools import lru_cache
from math import comb
if not __debug__: raise SystemExit("enable assertions")

def physical(data):
    rows,V,rods=data
    m=len(rows[0])
    assert len(rows)==2 and all(len(r)==m and min(r)>0 for r in rows)
    assert all(isinstance(x,(int,Q)) for r in rows for x in r)
    assert V[:2]==[(0,m),(m,0)]
    assert all(0<=x<=m and isinstance(x,(int,Q)) for p in V for x in p)
    @lru_cache(None)
    def primitive(k,x):
        return sum(w*max(0,min(1,x-i)) for i,w in enumerate(rows[k]))
    flux=[[Q(),Q()] for p in V]
    adj=[set() for p in V]
    for u,v,k,w in rods:
        assert 0<=u<len(V) and 0<=v<len(V) and u!=v and k in (0,1)
        assert w>0 and isinstance(w,(int,Q))
        adj[u].add(v); adj[v].add(u)
        for b,sign in enumerate([1,-1]):
            cur=w*sign*(primitive(k,V[v][b])-primitive(k,V[u][b]))
            flux[u][b]+=cur
            flux[v][b]-=cur
    for ii in range(2):
        assert flux[0][ii]>0 and flux[1][ii]==-flux[0][ii]
    assert all(f==r==0 for f,r in flux[2:])
    seen=set()
    todo=[0]
    while todo:
        v=todo.pop()
        if v not in seen:
            seen.add(v); todo.extend(adj[v]-seen)
    assert len(seen)==len(V)
    return tuple(flux[0])

def optimal(rows):
    # X = forward temperature, Y = s*(m - reverse temperature).
    # The path hits X=i+1 or Y=(k+1)*s. Each decision is affine in s.
    m=len(rows[0])
    A=[[max(Q(r[i],r[m-1-k]) for r in rows) for k in range(m)] for i in range(m)]
    def ray(s):
        i=k=0
        x=y=Q()
        pieces=[]
        while i<m and k<m:
            b=A[i][k]
            dx=min(i+1-x,((k+1)*s-y)/b)
            dy=b*dx
            assert dx>0 and dy>0
            pieces.append((i,m-1-k,dx,dy/s))
            x+=dx; y+=dy
            i+=x==i+1
            k+=y==(k+1)*s
        if k==m and i<m: return -1,[]    # s too small
        if i==m and k<m: return 1,[]
        return 0,pieces
    # Carry y-b*x as an affine function U+V*s. An interior breakpoint can
    # be tested by a complete rational ray, so no floating tolerance is used.
    i=k=0
    U=V=Q()
    while i<m and k<m:
        b=A[i][k]
        assert U+b*(i+1)>0 and k+1>V
        s=(U+b*(i+1))/(k+1-V)
        sign,segments=ray(s)
        if not sign:
            assert sum(dx for _,_,dx,_ in segments)==m
            assert sum(dy for _,_,_,dy in segments)==m
            for i,j,dx,dy in segments:
                ratios=[Q(row[i],row[j])*dx/dy for row in rows]
                assert max(ratios)==s
            return s,segments
        if sign<0:
            # true s is larger, so exit at the vertical line
            i+=1
            if i<m: U+=(b-A[i][k])*i
        else:
            k+=1
            if k<m:
                c=A[i][k]/b
                U,V=U*c,k+(V-k)*c
    raise AssertionError("path did not reach the final corner")

def overlap(d,B,h):
    # Probabilities of surviving walks. Both walls remove mass permanently.
    p=h/(1+h)
    q=1-p
    F=E=Q()
    dist={0:Q(1)}
    for _ in range(d):
        step=Counter()
        for w,v in dist.items():
            step[w+1]+=v*p
            step[w-1]+=v*q
        F+=step.pop(-B,0)
        step.pop(B,0)
        dist=step
    F+=sum(v for w,v in dist.items() if w<0)
    E=F+dist.get(0,0)
    assert 2/(1+h**B)<=F+E<1
    if B>=d:
        assert F==sum(comb(d,j)*p**j*q**(d-j) for j in range((d+1)//2))
    return F,E
