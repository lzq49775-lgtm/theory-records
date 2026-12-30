"""AMTD attained maxima. Offline proof certificate, Python 3.10+, no data files.
Decimal and float only propose intervals. Every accepted inequality uses integers
or exact fractions, with outward rounding on the indicated fixed-point grids.
"""
from decimal import Decimal as Dec, localcontext
from fractions import Fraction as F
from math import isqrt
import sys

if not __debug__:
    raise RuntimeError("Use python without -O")

GRID = 10**68
UNIT = 10**12
PRINT = 10**22

def ceildiv(x, y):
    assert y > 0
    return -((-x)//y)

class I:
    """Closed [a/GRID,b/GRID]. Powers here always have positive bases."""
    __slots__ = ("a","b")
    def __init__(self, a, b):
        assert isinstance(a,int) and isinstance(b,int) and a<=b
        self.a,self.b=a,b
    def __neg__(self):
        return I(-self.b,-self.a)
    def __add__(self,y):
        y=interval(y)
        return I(self.a+y.a,self.b+y.b)
    __radd__=__add__
    def __sub__(self,y):
        return self+(-y)
    def __rsub__(self,y):
        return -self+y
    def __mul__(self,y):
        if isinstance(y,int) and y>=0:
            return I(self.a*y,self.b*y)
        y=interval(y)
        c=(self.a*y.a,self.a*y.b,self.b*y.a,self.b*y.b)
        return I(min(c)//GRID,ceildiv(max(c),GRID))
    __rmul__=__mul__
    def inv(self):
        assert self.a>0
        return I(GRID**2//self.b,ceildiv(GRID**2,self.a))
    def __truediv__(self,y):
        return self*interval(y).inv()
    def __rtruediv__(self,y):
        return y*self.inv()
    def __pow__(self,k):
        assert isinstance(k,int) and k>=0 and self.a>0
        x,y=self,interval(1)
        while k:
            if k%2:y=y*x
            k//=2
            if k:x=x*x
        return y
    def lower(self):
        return F(self.a,GRID)
    def upper(self):
        return F(self.b,GRID)

def interval(x):
    if isinstance(x,I):return x
    assert isinstance(x,(F,int))
    v=x*GRID
    return I(int(v//1),-int((-v)//1))

def box(d,k):
    # A proposal is rounded to a short exact decimal, then enlarged.
    assert isinstance(d,Dec)
    c=int(d*(10**k))*(GRID//10**k)
    e=2*(GRID//10**k)
    return I(c-e,c+e)

def donor(n,x):
    r=1-x
    b=x*r**3/(2*(1+r)**2)
    db=r**3/(2*(1+r)**2)-x*r**2*(3+r)/(2*(1+r)**3)
    z=(-1)**n*r**n
    p=n*r/(1+r)-x*(1+x)*(1-x**n)/2-b*(1-z)
    dp=-n/(1+r)**2-(1+2*x)*(1-x**n)/2+n*(1+x)*x**n/2
    dp-=db*(1-z)+b*n*z/r
    h=1-(1+x)*x**(n-1)/2
    dh=-(x**(n-1)+(n-1)*(1+x)*x**(n-2))/2
    return p,dp,h,dh

def mu(j,y):
    return 1-(1+j*(1-y))*y**j

def params(n,j,x,y):
    p,dp,h,dh=donor(n,x)
    B=(1-y)/(2*y)
    U=h+(1-x)/(2*x)
    M=(2*p*(1-y**j)-j*h)/(j*U+2*p*B)
    v=(1-M/(2*j*y**(j+1)))/((j+1)*(1-y))
    J=2*(1-y**j-M*B-v*mu(j,y))/j
    stat=(1+M)*dh-M/(2*x*x)-J*dp
    return stat,M,v,J

def propose_y(n,j,x):
    p=donor(n,x)[0]
    y=1-(1/((j+1)*p)).sqrt()
    for _ in range(10):
        y+=(mu(j,y)-j/(2*p))/(j*(j+1)*(1-y)*y**(j-1))
    return y

def contact(n,j):
    """Isolate by opposite signs, then enclose the whole contact rectangle."""
    with localcontext() as ctx:
        ctx.prec=82
        x=Dec(".63")-Dec(".49")/Dec(n)**(Dec(1)/3)
        z=x+Dec(".012")
        def value(u):
            return params(n,j,u,propose_y(n,j,u))[0]
        f=value(x)
        for _ in range(12):
            g=value(z)
            if abs(g)<Dec("1e-60"):break
            x,z,f=z,z-g*(z-x)/(g-f),g
        X,Y=box(z,38),box(propose_y(n,j,z),31)
        assert GRID*4//10<X.a<X.b<GRID*6//10 and 0<Y.a<Y.b<GRID
        p=donor(n,X)[0]
        assert (2*p*mu(j,I(Y.a,Y.a))-j).a>0
        assert (2*p*mu(j,I(Y.b,Y.b))-j).b<0
        for w,sign in ((X.a,-1),(X.b,1)):
            x=I(w,w)
            y=box(propose_y(n,j,Dec(w)/GRID),51)
            assert Y.a<y.a<y.b<Y.b
            p=donor(n,x)[0]
            assert (2*p*mu(j,I(y.a,y.a))-j).a>0
            assert (2*p*mu(j,I(y.b,y.b))-j).b<0
            assert (sign*params(n,j,x,y)[0]).a>0
    _,M,v,J=params(n,j,X,Y)
    assert GRID<M.a<=M.b<2*j*GRID
    assert v.a>0 and 8*M.a>3*v.b and J.a>0
    assert M.a*PRINT//GRID == M.b*PRINT//GRID
    return X,Y,M,v,J

CUT=9831*UNIT//10000

def root_box(j,m,v):
    """Grid bracket for M=2j s^(j+1)[1-(j+1)v(1-s)]. m,v scaled by UNIT."""
    B=UNIT
    assert 0<m<2*j*B and v>=0
    M=m/B
    c=(j+1)*v/B
    l,r=0.,1.
    for _ in range(43):
        s=(l+r)/2
        if 2*j*s**(j+1)*(1-c*(1-s))<M:l=s
        else:r=s
    a=int(l*B)-1
    b=a+3
    def sign(x):
        return 2*j*x**(j+1)*(B*B-(j+1)*v*(B-x))-m*B**(j+2)
    assert 0<a<b<=B and sign(a)<=0<=sign(b)
    return a,b

def upper(j,m,v,a,b):
    # ceil(UNIT * 2/j * [1-a^j - v mu_j(b) - M B(b)]), a,b,m,v scaled
    B=UNIT
    C=B**(j+1)
    return ceildiv((2*(B-v)*C-2*B**2*a**j+2*v*b**j*(B+j*(B-b)))*b
                   -m*(B-b)*C, j*C*b)

def receiver(n,m,v,skip=0,side=0):
    """All positive even candidates except skip. side -1/1 restricts s
    below/above CUT. m,v are lower approximations scaled by UNIT."""
    B=UNIT
    assert 0<=3*v<8*m
    J=ceildiv(2*B,n)
    assert not skip or 2<=skip<n and skip%2==0
    for j in range(2,n,2):
        # N_j < min(1,1/(2*nu)) when nu>0
        if j*J>=2*B or j*J*v>=B*B:break
        if j==skip or m>=2*j*B:continue
        a,b=root_box(j,m,v)
        if side<0:a,b=min(CUT,a),min(CUT,b)
        if side>0:a,b=max(CUT,a),max(CUT,b)
        J=max(J,upper(j,m,v,a,b))
    return J

def split_endpoint(m,v,J):
    """At s=0.9831 exclude D>=0.23 and then all binary words."""
    B=UNIT
    s=F(CUT,B)
    assert m>=534*B//100 and 381*B//100<=v<=384*B//100
    assert J>=112*B//10000
    assert F(100,384)-(1-s)*(2+s)/(1+s)>F(23,100)
    c=F(100,381)
    assert c/2-c**2/6+c**3/24 < F(534,100)*(1-s)/(2*s)+F(112,10000)*F(23,100)/(2*(1-s))
    # Individual vertex bounds, retaining both odd and even lengths
    def N(k):
        return B*(1-s**k)-v*mu(k,s)-m*(1-s)/(2*s)
    for k in range(0,2*B//J+2):
        assert N(k)<J*((k+1)//2)
        assert N(k)+N(k+1)<J*(k+1)

# q endpoints and multiplier as a fraction of nu*, both in thousandths.
HEAD=((200,1000),(300,1000),(400,1000),(500,1000))
SHORT=HEAD+((600,1000),(625,950),(638,875),(667,800),(700,700),(739,600),
            (776,500),(815,400),(855,300),(890,200),(900,100))
LONG=HEAD+((620,1000),(642,950),(661,880),(689,800),(716,710),(742,630),
           (770,550),(801,460),(832,380),(864,290),(900,200),(940,100),(950,50))

def scalar_test(l,r,m,M,v,k,K):
    """For q in [l/1000,r/1000], check the small and medium h ranges
    and the derivative threshold for high h. Grid units UNIT throughout."""
    B=UNIT
    assert 100<=l<r<=950 and 0<m<=M and 0<k<=K
    a=m*(1000-r)//(2*r)               # lower bound for M*(1-q)/(2q)
    b=B+m-ceildiv(K*1000,l)           # lower bound for 1+M-J/q
    assert b>0
    # (sqrt(a q)+sqrt(b rho))^2 > v (1+q). Here a q=M rho/2.
    assert (isqrt(m*B//2)+isqrt(b*B))**2*(1000-r)>v*B*(1000+r)
    d=1
    while (B+M)*10**9*(1000+r)>=2**d*k*l*l*(1000-r)*min(500,l):
        d+=1
    assert (2**d)*l>1000  # delta=2^(-d)<q
    assert 10*(a-v+B+m-ceildiv(B+m,2**d))>7*d*K

def verify(n,j,side=0):
    assert n>=37 and (not side or n==1331)
    X,Y,G,V,H=contact(n,j)
    B=UNIT
    m,v,k=(c.a*B//GRID for c in (G,V,H))
    M,w,K=(ceildiv(c.b*B,GRID) for c in (G,V,H))
    assert 8*m>3*w and k>receiver(n,m,v,j,side)
    if side:
        assert (Y.b*B<CUT*GRID if side<0 else Y.a*B>CUT*GRID)
        split_endpoint(m,v,k)
    # q<0.1: a>4.5 M, p<=n/2.
    assert 9*m>2*w+K*n
    l=100
    for r,f in SHORT if n<=257 else LONG:
        if f==1000:
            # h+M U-v-J p is strictly convex here and has a double zero.
            assert r<=620
            scalar_test(l,r,m,M,w,k,K)
        else:
            assert l>=600 and f>0
            z=f*v//1000
            A=receiver(n,m,z)
            scalar_test(l,r,m,M,z,A,A)
            # Strictly positive at l and increasing everywhere up to r.
            L,R=interval(F(l,1000)),interval(F(r,1000))
            p,_,h,_=donor(n,L)
            assert ((B+m)*h+m*(1-L)/(2*L)-z-A*p).a>0, (n,l,j)
            derivative=A*(n/(2-L)**2-n*R**n-1)-M/(2*L**2)-(B+M)*n*R**(n-2)
            assert derivative.a>0,(n,l,j)
        l=r
    # Final region: p<= n*rho and p<=-log(1-h).
    A=receiver(n,m,0)
    assert 4*A<B+m and 100*n*(1000-l)*A<96*1000*(B+m)
    return X,Y,G,V,H

def dual_gap(M):
    """A fictitious convex mixture of two receivers, not a network."""
    q=F(592773345,10**9)
    p,_,h,_=donor(1331,q)
    g,C,L=h/p,(h+(1-q)/(2*q))/p,1/p
    def point(j,s):
        return 2*(1-s**j)/j,(1-s)/(s*j),2*mu(j,s)/j
    g8,c8,l8=point(8,F(98237755,10**8))
    g10,c10,l10=point(10,F(983863945,10**9))
    assert 0<l8<L<l10<1
    a=(l10-L)/(l10-l8)
    A=(a*g8+(1-a)*g10-g)/(a*c8+(1-a)*c10+C)
    assert A>F("5.343602468684") and A-M.upper()>F("0.000000013")
    print("n=1331 virtual receiver pair, lower bound",fmt(int(A*PRINT)))

def fmt(i):
    return f"{i//PRINT}.{i%PRINT:022d}"

def main(args):
    selected=sorted({int(x) for x in args}) if args else range(37,1352)
    highlight={37,64,65,256,257,653,654,1330,1331,1351}
    print("n    shortest R   gain lower bound         gain upper bound")
    prev=None
    for n in selected:
        assert 37<=n<=1351
        j=2 if n<=64 else 4 if n<=256 else 6 if n<=653 else 8 if n<=1330 else 10
        if n==1331:
            _,_,A,_,_=verify(n,8,-1)
            _,_,M,_,_=verify(n,10,1)
            assert A.b<M.a
            assert A.a>F("5.3435632")*GRID and A.b<F("5.3435633")*GRID
        else:
            _,_,M,_,_=verify(n,j)
        if prev is not None:assert prev.b<M.a
        prev=M
        if n in highlight or args:
            v=M.a*PRINT//GRID
            assert v*GRID<M.a*PRINT<=M.b*PRINT<(v+1)*GRID
            print(f"{n:4d} {j+1:6d}       {fmt(v)} {fmt(v+1)}",flush=True)
        if n==1331:dual_gap(M)
    print("PASS. Verified",len(selected),"lengths. Non-contact bounds are strict.")
    if not args:print("Range: all integers 37 through 1351. Only selected rows printed.")

if __name__=="__main__":
    main(sys.argv[1:])
