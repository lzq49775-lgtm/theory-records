"""Exact independent stress tests of the shifted strip certificate."""
from fractions import Fraction as Q
from itertools import product,combinations
from functools import lru_cache
from device import design
from replay import shoot
from random import Random
if not __debug__: raise SystemExit("run without -O")
rng=Random(913729)
def certificate(K,S,cuts,mode="safe"):
    m=len(K[0])
    A=[[max(row[i]/row[j] for row in K) for j in range(m)] for i in range(m)]
    @lru_cache(None)
    def P(k,x):
        return sum(t*max(0,min(1,x-i)) for i,t in enumerate(k))
    U=[tuple(A[i][j] for i in range(m)) for j in range(m)]
    B=[tuple(1/A[j][i] for i in range(m)) for j in range(m)]
    C=max(Q(4),max(A[i][j]*A[j][i] for i,j in product(range(m),repeat=2)))
    assert all(K[a][b]>0 for a in range(len(K)) for b in range(m))
    strips=[]
    x=y=Q(0)
    def value(X,Y):
        # Y = reflected reverse progress, from 0 to m
        F=G=Q(0)
        for j,X0,Y0,Y1,D,c in strips:
            z=min(Y,Y1)
            w=(1-c)*S
            l=P(B[j],m-Y0)-P(B[j],m-z)
            E=(c*D+P(U[j],X0)-P(U[j],X)+2*w*l)/((1-c)*D)
            F=max(F,min(1,E))
            G+=w*w*l/((1-c)*D)
            if Y<=Y1:break
        return F,G
    for j,X,Y in cuts:
        D=P(U[j],X)-P(U[j],x)
        assert D>0 and D==S*(P(B[j],m-y)-P(B[j],m-Y))
        c=Q(0)
        if strips:
            prev,_,_,_,W,old=strips[-1]
            c=min(Q(1,2),W/(2*A[j][prev]*D))
            if mode=="excess":c=Q(3,4)
            # Exact seam check at all table breaks, and at both clipping points of the new ramp.
            extra=P(U[j],x)+c*D
            idx=next(i for i in range(m) if P(U[j],i+1)>=extra)
            edge=idx+(extra-P(U[j],idx))/U[j][idx]
            front=max(P(U[j],x),extra-(1-c)*D)
            u=next(i for i in range(m) if P(U[j],i+1)>=front)
            plateau=u+(front-P(U[j],u))/U[j][u]
            for z in [x,plateau,edge,*range(m+1)]:
                oldF=value(z,y)[0]
                ramp=(extra-P(U[j],z))/((1-c)*D)
                assert min(1,ramp)<=oldF,"seam"
        strips.append((j,x,y,Y,D,c))
        x,y=X,Y
        assert value(x,y)[0]==1
    assert (x,y)==(m,m)
    assert value(0,0)==(0,0)
    budget=sum(1-u[-1] for u in strips)
    assert value(m,m)==(1,S*budget)
    nodes=list(product(range(m+1),repeat=2))
    nodes+=[(Q(rng.randrange(13*m),13),Q(rng.randrange(17*m),17)) for _ in range(24)]
    nodes+=[(x,y) for _,x,y in cuts]
    vals=[value(X,Y) for X,Y in nodes]
    counter=0
    for row in K:
        raw=[(P(tuple(row),X),P(tuple(row),m-Y)) for X,Y in nodes]
        for i,j in combinations(range(len(nodes)),2):
            dx=raw[i][0]-raw[j][0]; dv=raw[i][1]-raw[j][1]
            dF=vals[i][0]-vals[j][0]; dG=vals[i][1]-vals[j][1]
            assert dx*dF+dv*dG<=0,"secant"
            counter+=1
    return budget,C,counter

def run(rows,S,path,desc):
    m=len(rows[0]); k=len(path)
    starts=[(Q(0),Q(0))]+[(x,y) for j,x,y in path[:-1]]
    mirrored=[(m-1-j,m-x,m-y) for (j,_,_),(x,y) in zip(path,starts)][::-1]
    a,C,c=certificate(rows,S,path)
    b,J,d=certificate([r[::-1] for r in rows],S,mirrored)
    assert J==C
    assert 4*C*(k-min(a,b))**2>=(k-1)**2 and min(a,b)<=k
    print(f"{desc:17s} m={m} strips={k} bound={float(min(a,b)):.9f} secants={c+d}")
    return c+d
if __name__=="__main__":
    count=0
    for m in (1,2,3,4,5,6,9):
        n=m//2
        t=Q(1) if m%2 else Q(7,4)
        w=[Q(1+i*i) for i in range(n)]
        row=[t*a for a in w]+[Q(2)]*(m%2)+w[::-1]
        K=[row,row[::-1],[Q(1)]*m]
        path=[(min(i,m-1-i),Q(i+1),Q(i+1)) for i in range(m)]
        if m%2==0:del path[n-1]
        count+=run(K,t,path,"simultaneous")
    for n in (1,2,3):
        K,_,_=design(n,3,z=Q(1,10**6))
        S,_=shoot(K)
        # At the end of a low x-band y is the inverse B primitive.
        left=[]
        for i in range(n):
            mass=sum(K[0][:i+1])/S
            j=next(u for u in range(len(K[1])) if sum(K[1][:u+1])>=mass)
            left.append((i,Q(i+1),j+(mass-sum(K[1][:j]))/K[1][j]))
        m=2*n+1
        # Mirror the first half through the midpoint. The central strip uses band n.
        right=[(m-1-i,m-x,m-y) for i,(_,x,y) in enumerate([(0,Q(0),Q(0))]+left[:-1])][::-1]
        cuts=left+[(n,m-left[-1][1],m-left[-1][2])]+right
        count+=run(K,S,cuts,"unequal crossings")
    # When c=3/4, the seam can jump. Identical laws with many bands make this visible.
    try:certificate([[Q(1)]*3],Q(1),[(i,Q(i+1),Q(i+1)) for i in range(3)],"excess")
    except AssertionError as e: assert str(e)=="seam"
    else:raise AssertionError("unsafe offset accepted")
    print("PASS",count,"rational secants; rejected excessive shift at seam")
