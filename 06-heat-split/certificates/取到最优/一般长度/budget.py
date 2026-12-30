"""Total number of stages: supplementary integer certificate. Python 3.10+."""
from certify import (UNIT, GRID, PRINT, F, ceildiv, contact, donor, fmt, interval,
                     root_box, upper, SHORT, LONG, scalar_test)

B=UNIT

def cap(k,m,v,skip=0):
    """Upper bound times UNIT for R of length at most k, even k>=2.
    If skip>0, omit that even tail (certified analytically at contact)."""
    assert k>=2 and k%2==0 and 8*m>3*v>=0
    J=0
    for j in range(2,k,2):
        if j==skip or m>=2*j*B:continue
        J=max(J,upper(j,m,v,*root_box(j,m,v)))
    if m>=(2*k-1)*B:return J
    def c(j,x):
        return B*B-v*(j+1)*(B-x)
    def sign(x):
        return x**k*((k-1)*B*c(k-1,x)+k*x*c(k,x))-m*B**(k+2)
    a,b=0,B
    while b>a+1:
        mid=(a+b)//2
        if sign(mid)<0:a=mid
        else:b=mid
    assert 0<a<b and sign(a)<=0<=sign(b) and c(k,a)>0
    U=(k-1)*upper(k-1,m,v,a,b)+k*upper(k,m,v,a,b)
    return max(J,ceildiv(U,2*k))

def pair(n,j,d,k,C,sharp):
    """Prove G<M for d donors' stages and k receivers' stages as caps."""
    X,Y,G,V,H=C
    m,v,h=(z.a*B//GRID for z in (G,V,H))
    M,w,u=(ceildiv(z.b*B,GRID) for z in (G,V,H))
    assert d>=37 and 8*m>3*w
    A=cap(k,m,v,j if sharp else 0)
    if sharp:
        assert d==n and j+2==k and A<h
        a,b=h,u
    else:
        a=b=max(3*h//4,A)
        p,dp,g,dg=donor(d,X)
        W=(B+m)*g+m*(1-X)/(2*X)-w-a*p
        slope=(B+m)*dg-m/(2*X**2)-a*dp
        assert (8*m*W-slope*slope).a>0
    assert 9*m>2*w+b*d
    l=100
    for r,f in SHORT if n<=257 else LONG:
        if f==1000:
            assert r<=620
            scalar_test(l,r,m,M,w,a,b)
        else:
            assert l>=600 and f>0
            z=f*v//1000
            J=max(h,cap(k,m,z))
            scalar_test(l,r,m,M,z,J,J)
            L,R=interval(F(l,1000)),interval(F(r,1000))
            p,_,g,_=donor(d,L)
            assert ((B+m)*g+m*(1-L)/(2*L)-z-J*p).a>0
            assert (J*(d/(2-L)**2-d*R**d-1)-M/(2*L**2)-(B+M)*d*R**(d-2)).a>0
        l=r
    A=cap(k,m,0)
    assert 4*A<B+m and 100*d*(1000-l)*A<96*1000*(B+m)

def length_j(n):
    assert 37<=n<=1351
    return 2 if n<=64 else 4 if n<=256 else 6 if n<=653 else 8 if n<=1330 else 10

def budget(N):
    assert 40<=N<=1360
    j=2 if N<=74 else 4 if N<=272 else 6 if N<=675 else 8 if N<=1359 else 10
    n=N-j-1
    C=contact(n,j)
    if length_j(n)!=j:
        # Only near a transition: bound lengths j+1,j+2 at their own contact,
        # larger receivers by the independent unrestricted theorem at n-2.
        pair(n,j,n,j+2,C,True)
        other=contact(n-2,length_j(n-2))
        assert other[2].b<C[2].a
    # Otherwise the unrestricted theorem applies to all receivers >= j+1.
    if N==676:
        other=contact(669,6)
        pair(669,6,669,8,other,True)
        assert other[2].b<C[2].a
    else:
        pair(n,j,n+2,j,C,False)  # R= j-1 or j
    if j>=4:
        pair(n,j,N-1,j-2,C,False)
    return n,j+1,C[2]

def main(args):
    indices=sorted(set(map(int,args))) if args else range(40,1361)
    print("N     D    R    gain lower bound         gain upper bound")
    prev=None
    for N in indices:
        try:
            d,r,M=budget(N)
        except Exception:
            print("Failure at",N)
            raise
        if prev is not None:assert prev.b<M.a
        prev=M
        if N in (40,67,68,74,75,261,262,272,273,660,661,675,676,1339,1340,1359,1360) or args:
            v=M.a*PRINT//GRID
            assert v*GRID<M.a*PRINT<=M.b*PRINT<(v+1)*GRID
            print(f"{N:4d} {d:4d} {r:4d}   {fmt(v)} {fmt(v+1)}",flush=True)
    print("PASS. Verified",len(indices),"budgets using the unrestricted theorem from certify.py.")
    if not args:print("Range: 40 through 1360. Only selected rows printed.")

if __name__=="__main__":
    import sys
    main(sys.argv[1:])
