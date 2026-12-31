"""Construct a finite device. All geometric multipliers are exact rationals."""
from fractions import Fraction as Q
from collections import defaultdict
from itertools import accumulate

def injection_margin(n,t,a,z,F,E):
    """Last O -> M link. Exact B rate and signed surplus over that rate.

    F,E are computed on the actual leaves. For z at or below the prescribed
    scale, surplus >= 0 is necessary and sufficient for this direct link.
    A zero surplus uses one B rod. Positive surplus still needs a C check
    on custom tables exceeding the prescribed scale.
    """
    t,a,z,F,E=map(Q,(t,a,z,F,E))
    low=(1-z**n+a*(t+1)*z**n)/(t*(1-z**n))
    return low,1-2*a-F-low*E

def design(n=2,depth=171,t=Q(7,5),h=Q(4,3),a=Q(1,256),cut=19,z=None):
    if not all(type(i) is int for i in (n,depth,cut)):
        raise ValueError("integer dimension, depth and absorbing boundary required")
    t,h,a=map(Q,(t,h,a))
    if z is not None: z=Q(z)
    if not (n>=1 and depth>=1 and 1<h<t<=2 and 0<a<=(t-1)/8 and cut>=1):
        raise ValueError("design parameters")
    alpha=(t-h)/(t-1)
    beta=alpha/h
    if z is None:
        z=a*(t-1)*min(beta,1/(1+h))**depth/64
    if not 0<z<Q(1,4): raise ValueError("z")
    L=2*n+1
    w=[(1-z)*z**i for i in range(n)]
    A=[t*b for b in w]+[(t+1)*z**n]+w[::-1]
    C=[(1-z)*z**abs(i-n) for i in range(L)]
    rows=[A,A[::-1],C]
    P=[list(accumulate(row,initial=Q(0))) for row in rows]
    def K(j,x):
        k=min(L-1,int(x))
        return P[j][k]+(x-k)*rows[j][k]
    O,H=0,1
    pts=[(Q(0),Q(L)),(Q(L),Q(0))]
    def node(x,v):
        pts.append((Q(x),Q(v)))
        return len(pts)-1
    edges=[]
    def drops(u,v,j):
        x,y=pts[u]; X,Y=pts[v]
        return K(j,X)-K(j,x),K(j,y)-K(j,Y)
    def link(u,v,f,r,b,c=None):
        x,y=drops(u,v,b)
        if c is None:
            if x*r!=f*y or r<=0: raise ValueError("pure rod")
            edges.append((u,v,b,r/y))
        else:
            X,Y=drops(u,v,c)
            den=X*y-x*Y
            if not x*r<f*y or not X*r>f*Y: raise ValueError("bracket")
            edges.extend([(u,v,b,(X*r-f*Y)/den),(u,v,c,(f*y-x*r)/den)])
    root=O
    p=h/(1+h); q=1/(1+h)
    for i in range(n):
        j=i+1
        M=node(j+a,L-j)
        J=node(j,j)
        start=node(i+Q(1,2),L-i-Q(1,2))
        link(root,start,Q(1),Q(1),1,0)
        ids={(0,0):start}
        counts={0:1}
        F=R=Q(0)
        for d in range(depth+1):
            nxt=defaultdict(int)
            for u,count in sorted(counts.items()):
                v=d-u
                src=ids[d,u]
                f=count*p**u*q**v
                r=count*q**u*p**v
                if d==depth or abs(u-v)>=cut:
                    dest=M if u<v else J
                    if dest==M:
                        F+=f; R+=r
                    link(src,dest,f,r,1,0)
                    continue
                for inc,b,l,m in [(1,0,p,q),(0,1,q,p)]:
                    U=u+inc; V=d+1-U
                    if (d+1,U) not in ids:
                        ids[d+1,U]=node(j-alpha**U*beta**V/2,L-j+beta**U*alpha**V/2)
                    link(src,ids[d+1,U],l*f,m*r,b)
                    nxt[U]+=count
            counts=nxt
        link(J,H,1-F,1-R,0,2)
        last_pair=2
        if j==n:
            low,slack=injection_margin(n,t,a,z,F,1-R)
            dx,dy=drops(O,M,1)
            if low*dy!=dx: raise ArithmeticError("last B drop")
            if slack<0: raise ValueError("last injection below B on actual leaves")
            if slack==0: last_pair=None
        link(O,M,(1-2*a if j==n else 1)-F,1-R,1,last_pair)
        root=M
    mirror=[H,O]+[node(L-x,L-y) for x,y in pts[2:]]
    edges+= [(mirror[v],mirror[u],(1,0,2)[b],g) for u,v,b,g in edges]
    link(root,mirror[root],1-2*a,Q(1),2)
    return rows,pts,edges
