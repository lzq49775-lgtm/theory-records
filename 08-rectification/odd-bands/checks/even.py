"""Refine the middle band with distinct columns. All old weights remain valid
except possibly long/leaf links, whose primitive integrals are checked afresh."""
from replay import Q,design,shoot,verify
def refine(n,d):
    t=Q(7,5)
    z=Q(1,10**(d+4))
    a=Q(1,256)
    K,pts,edges=design(n,depth=d,t=t,a=a,z=z)
    f,r=verify((K,pts,edges))
    assert shoot(K)[0]<t
    A=K[0][:n]+[t*z**n,z**n]+K[0][n+1:]
    R=K[2][:n]+[(1-z)/2]*2+K[2][n+1:]
    rows=[A,A[::-1],R]
    m=len(A)
    assert all(any(K1[i]*K2[i+1]!=K2[i]*K1[i+1] for K1 in rows for K2 in rows) for i in range(m-1))
    assert all(max(row[j]/row[m-j-1] for row in rows)==t for j in range(m))
    assert sum(A[:n+1])==t*sum(A[n+1:])
    def coord(x):
        if x<=n:return x
        if x>=n+1:return x+1
        return n+2*(x-n)
    corr=[(coord(x),coord(y)) for x,y in pts]
    # Single-material tree rods, entry links and almost all exits are unchanged.
    # Only B on the final injection and A/B on the last P->M see a partial centre.
    # Recompute every *parallel* link from the old integrated edge currents.
    def drop(k,p,u,v,b):
        def D(x):return sum(max(0,min(1,x-i))*s for i,s in enumerate(k[b]))
        return D(p[v][0])-D(p[u][0]),D(p[u][1])-D(p[v][1])
    new=[]; i=0
    while i<len(edges):
        u,v,b,w=edges[i]
        x,y=drop(K,pts,u,v,b)
        X,Y=drop(rows,corr,u,v,b)
        if i+1<len(edges) and (u,v)==edges[i+1][:2]:
            _,_,c,w2=edges[i+1]
            x2,y2=drop(K,pts,u,v,c)
            X2,Y2=drop(rows,corr,u,v,c)
            F=w*x+w2*x2; E=w*y+w2*y2
            den=X*Y2-X2*Y
            new.extend([(u,v,b,(F*Y2-X2*E)/den),(u,v,c,(X*E-Y*F)/den)])
            i+=2
        else:
            assert (x,y)==(X,Y)
            new.append((u,v,b,w))
            i+=1
    assert verify((rows,corr,new))==(f,r)
    print(f"m={m} depth={d} rods={len(edges)} all interfaces distinct S=7/5 preserved currents")
for n,d in ((1,1),(2,4),(3,7),(5,13)):
    refine(n,d)
print("PASS four even refinements, positive multipliers, exact balance")
