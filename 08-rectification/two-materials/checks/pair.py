"""Two reciprocal conductivity laws. Generate a finite graph in rational arithmetic."""
from fractions import Fraction as Q
from itertools import accumulate
from collections import Counter

def laws(n,even,t,z):
    I=[t*z**(n-i) for i in range(n)]
    D=[z**i for i in range(n)]
    return [I+([t,1] if even else [1])+[w/t for w in I[::-1]],
            D+([z**n,t*z**n] if even else [t*z**n])+[t*w for w in D[::-1]]]

def build(n=1,d=101,B=19,t=Q(7,5),h=Q(4,3),a=Q(1,256),z=None,even=False):
    if not all(type(k) is int and k>=1 for k in (n,d,B)) or type(even) is not bool:
        raise ValueError("n,d,B,even")
    t,h,a=map(Q,(t,h,a))
    if not (1<h<t<=2 and 0<a<=(t-1)/8): raise ValueError("t,h,a")
    p,q=h/(1+h),1/(1+h)
    alpha=(t-h)/(t-1)
    beta=alpha/h
    limit=a*(t-1)*min(beta,q)**d/64
    z=limit if z is None else Q(z)
    if not 0<z<=limit: raise ValueError("outside sufficient z range")
    rows=laws(n,even,t,z)
    m=len(rows[0])
    pts=[(Q(0),Q(m)),(Q(m),Q(0))]
    edges=[]
    def node(x,y):
        pts.append((m-x,m-y) if right else (x,y))
        return len(pts)-1
    # Build each half in its own material coordinate system.
    for right in (False,True):
        tab=[r[::-1] for r in rows] if right else rows
        prefix=[list(accumulate(r,initial=Q())) for r in tab]
        def K(b,x):
            k=min(m-1,int(x))
            return prefix[b][k]+(x-k)*tab[b][k]
        def emit(u,v,f,r,lo,hi=None):
            if right: u,v=v,u
            def delta(b):
                if right: x,y,X,Y=m-pts[v][0],m-pts[v][1],m-pts[u][0],m-pts[u][1]
                else: x,y,X,Y=*pts[u],*pts[v]
                return K(b,X)-K(b,x),K(b,y)-K(b,Y)
            x,y=delta(lo)
            if min(f,r,x,y)<=0: raise ArithmeticError("nonpositive")
            if hi is None:
                if f*y!=r*x: raise ArithmeticError("single rod")
                edges.append((u,v,lo,r/y))
                return
            X,Y=delta(hi)
            if min(X,Y)<=0 or not x*r<f*y or not f*Y<X*r:
                raise ArithmeticError("bracket")
            den=X*y-x*Y
            edges.extend([(u,v,lo,(X*r-f*Y)/den),(u,v,hi,(f*y-x*r)/den)])
        O,H=(1,0) if right else (0,1)
        high,low=(1,0) if right else (0,1)
        root=O
        for j in range(1,n+1):
            M=node(j+(2*a if even and j==n else a),m-j)
            J=node(Q(j),Q(j))
            F=E=Q()
            level={0:1}
            ids={}
            half=Q(1,2)
            gamma=(t-1)/t
            def point(k,l):
                if (k,l) not in ids:
                    ids[k,l]=node(j-half*alpha**k*beta**l,m-j+half*beta**k*alpha**l)
                return ids[k,l]
            emit(root,point(0,0),Q(1),Q(1),low,high)
            for depth in range(d+1):
                nxt=Counter()
                for k,mult in sorted(level.items()):
                    l=depth-k
                    u=point(k,l)
                    f,r=mult*p**k*q**l,mult*q**k*p**l
                    if depth==d or abs(k-l)==B:
                        if k>=l:
                            E+=r
                            Z=node(j-gamma*half*alpha**k*beta**l,Q(m-j))
                            emit(u,Z,f,r,high)
                            emit(Z,J,f,r,0,1)
                        else:
                            F+=f
                            W=node(Q(j),m-j+gamma*half*beta**k*alpha**l)
                            emit(u,W,f,r,low)
                            emit(W,M,f,r,1,0)
                    else:
                        emit(u,point(k+1,l),p*f,q*r,high)
                        emit(u,point(k,l+1),q*f,p*r,low)
                        nxt[k+1]+=mult
                        nxt[k]+=mult
                level=nxt
                if not level: break
            if not (0<E and F+E<=Q(1,4)): raise ValueError("actual overlap exceeds sufficient budget")
            emit(J,H,1-F,E,1,0)
            emit(O,M,(1-2*a if j==n else 1)-F,E,1,0)
            root=M
        if not right: start=root
        else: edges.append((start,root,0,1/(1+t) if even else Q(1)))
    return rows,pts,edges
