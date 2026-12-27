"""Rational attained-optimum enclosures. No packages, no optimizer. Python >=3.10."""
from fractions import Fraction as F
from pathlib import Path
from math import factorial, comb, lcm
import csv,sys

if not __debug__:
    raise RuntimeError("Run without -O")

UNIT=10**36
SCALE=10**22
def decimal(x):
    return f"{x//SCALE}.{x%SCALE:022d}"

FIX=10**88
class I:
    """Closed intervals on integer multiples of 1/FIX. All operations round out."""
    def __init__(self,x,y=None):
        if y is None:
            assert isinstance(x,(int,F))
            v=x*FIX
            self.a,self.b=int(v//1),-int((-v)//1)
        else:
            assert isinstance(x,int) and isinstance(y,int) and x<=y
            self.a,self.b=x,y
    def __neg__(self): return I(-self.b,-self.a)
    def __add__(self,v):
        v=asI(v)
        return I(self.a+v.a,self.b+v.b)
    __radd__=__add__
    def __sub__(self,v): return self+(-asI(v))
    def __rsub__(self,v): return (-self)+v
    def __mul__(self,v):
        v=asI(v)
        z=[x*y for x in (self.a,self.b) for y in (v.a,v.b)]
        return I(min(z)//FIX,-((-max(z))//FIX))
    __rmul__=__mul__
    def inverse(self):
        assert self.a>0
        return I(FIX**2//self.b,-((-FIX**2)//self.a))
    def __truediv__(self,v): return self*asI(v).inverse()
    def __rtruediv__(self,v): return self.inverse()*v
    def __pow__(self,k):
        assert k>=0
        out=I(1)
        for _ in range(k):
            out=out*self
        return out
    def lo(self): return F(self.a,FIX)
    def hi(self): return F(self.b,FIX)

def asI(v): return v if isinstance(v,I) else I(v)
def span(x,y): return I(asI(x).a,asI(y).b)

def contact(n,a,b,poly,last):
    # Isolate a zero of the contact equations. Uniqueness of an arbitrary
    # stationary point is unnecessary: the global certificate suffices.
    xlo=F(a-2,UNIT)
    xhi=F(a+2,UNIT)
    ylo=F(b-10**8,UNIT)
    yhi=F(b+10**8,UNIT)
    assert 0<xlo<xhi<last<1 and 0<ylo<yhi<1
    def p(q):
        return sum(w*q**(k-1) for k,w in poly)/2
    def mu(s):
        return 1-s*s*(3-2*s)
    def params(q,s):
        P=p(q)
        D=sum(w*(k-1)*q**(k-2) for k,w in poly if k>=2)/2
        h=1-(1+q)*q**(n-1)/2
        dh=-(q**(n-1)+(n-1)*(1+q)*q**(n-2))/2
        U=(1+q)*(1-q**n)/(2*q)
        B=(1-s)/(2*s)
        M=(P*(1-s*s)-h)/(U+P*B)
        nu=(1-M/(4*s**3))/(3*(1-s))
        J=1-s*s-M*B-nu*mu(s)
        return dh*(1+M)-M/(2*q*q)-J*D,M,nu,J
    X,Y=span(xlo,xhi),span(ylo,yhi)
    assert (p(X)*mu(I(ylo))-1).a>0 and (p(X)*mu(I(yhi))-1).b<0
    def residual(x):
        P=p(x)
        l,h=ylo,yhi
        for _ in range(65):
            s=(l+h)/2
            if P*mu(s)>1: l=s
            else: h=s
        assert P*mu(l)>1>=P*mu(h)
        return params(I(x),span(l,h))[0]
    d0,d1=residual(xlo),residual(xhi)
    assert d0.b<0<d1.a or d1.b<0<d0.a
    _,M,nu,J=params(X,Y)
    assert 0<M.a<M.b<4*FIX and nu.a>0 and J.a>0
    # W(q)=2q(h+MU-nu-Jp) has a double zero at X by the exact equations.
    W=[I(0) for _ in range(n+3)]
    W[0]=M
    W[1]=2+M-2*nu
    W[n]=W[n+1]=-1-M
    for k,w in poly: W[k]=W[k]-w*J
    Q=[I(0) for _ in range(n+3)]
    for i in range(n,-1,-1):
        Q[i]=W[i+2]+2*X*Q[i+1]-X*X*Q[i+2]
    for row in rows(n,F(0),last):
        assert sum(x.a*r for x,r in zip(Q,row))>0
    assert (M.a*SCALE)//FIX==(M.b*SCALE)//FIX
    return M,nu,J

def receiver(n,M,nu,skip_two=False):
    # Sufficient M >= nu/e, using e > 8/3.
    assert nu>=0 and M>0
    small=n in (4,5) and nu>0
    if small:
        if n==4:
            assert F(409,1000)<=nu<=F(410,1000) and M>=F(859,10000)
        else:
            assert F(459,1000)<=nu<=F(460,1000) and M>=F(139,1000)
    else:
        assert M*8>=nu*3
    H=10**32
    J=F(2,n)  # full candidate upper bound
    for m in range(4 if skip_two else 2,n,2):
        if J>=F(2,m): break
        if M>=2*m: continue
        # Stationary root in (0,1). Integer arithmetic in the bisection.
        def residual(v):
            return 2*m*v**(m+1)*(nu.denominator*H-nu.numerator*(m+1)*(H-v))*M.denominator-M.numerator*nu.denominator*H**(m+2)
        i,j=0,H
        while i+1<j:
            k=(i+j)//2
            if residual(k)<=0: i=k
            else: j=k
        assert i>0 and residual(i)<=0<residual(j)
        x,y=F(i,H),F(j,H)
        U=2*(1-x**m-nu*(1-y**m*(1+m*(1-y)))-M*(1-y)/(2*y))/m
        J=max(J,F(-((-U*H)//1),H))
    return J

def rows(n,l,r):
    # For each Bernstein index k return coefficients of 1, q, ..., q^D
    # on [l,r], all multiplied by D! * denom^D.
    D=n+2
    base=lcm(l.denominator,r.denominator)
    a,b=int(base*l),int(base*(r-l))
    assert 0<=a<a+b<=base
    fact=factorial(D)
    G=[fact//comb(D,j) for j in range(D+1)]
    W=[[comb(i,j)*a**(i-j)*b**j*base**(D-i)*G[j] for j in range(i+1)] for i in range(D+1)]
    for k in range(D+1):
        choose=[comb(k,j) for j in range(k+1)]
        yield [sum(u*v for u,v in zip(w,choose)) for w in W]

def runs(n,e):
    # For each j<=i, polynomial of twice q times the sum of the scores
    # over a contiguous run whose active positions have ranks j,...,i.
    L=n-1+e
    D=n+2
    out={}
    for j in range(1,L+1):
        tail=[0]*(D+1)
        tot=[0]*(D+1)
        for i in range(j,L+1):
            v=[-u for u in tail]
            v[1]+=2
            v[i]-=e
            v[i+1]-=2-e
            assert v[-1]==0
            tail=[v[0]]+[v[k]-v[k-1] for k in range(1,D+1)]
            tot=[u+v for u,v in zip(tot,tail)]
            out[j,i]=tuple((k,w) for k,w in enumerate(tot) if w)
    return out

def maxscores(n,e,poly,row):
    # P[m]: largest coefficient of 2q p among the words with m active
    # stages, first bit e. The score of a word adds over its runs.
    L=n-1+e
    w={key:sum(row[k]*v for k,v in terms) for key,terms in poly.items()}
    prev={i:w[1,i] for i in range(1,L+1)}
    P=dict(prev)
    for b in range(2,(L+1)//2+1):
        # b runs require at least b-1 zero separators.
        prev={i:max(prev[j-1]+w[j,i] for j in range(b,i+1)) for i in range(b,L-b+2)}
        for i,c in prev.items():
            P[i]=max(P[i],c)
    return P

def donor(n,M,nu,J,polys,l,r,skip_full=False):
    # 2q times each corrected residual is polynomial.
    base=lcm(M.denominator,nu.denominator,J.denominator)
    m,v,j=(int(base*u) for u in (M,nu,J))
    for k,row in enumerate(rows(n,l,r)):
        h0,h1,h2=row[:3]
        for e in (0,1):
            if nu==0 and not e: continue
            if nu==0:
                # The unpenalized donor theorem reduces to the full vertex.
                P={n:sum(row[t]*w for t,w in polys[e][1,n])}
            else:
                P=maxscores(n,e,polys[e],row)
            for count,p in P.items():
                if skip_full and count==n: continue
                h=2*h1-e*row[count]-(2-e)*row[count+1]  # 2q * h
                extra=h2 if count==1 and e else 2*h2 if count==1 else h2 if count==2 and e else 0
                marginal=h1 if count==1 and e else 2*h1
                value=m*(h0-h1)+(base+m)*h-v*(marginal+extra)-j*p
                if value<0 or (value==0 and (r!=1 or k!=n+2)):
                    return False,(e,count,k)
    return True,None

def cuts(n,q):
    # End of each donor interval, multiplier as a fraction of its contact value.
    if n<=5:
        tail=[(33 if n==4 else 38,100)]
    elif n<=8:
        tail=[(39,100),(47,73),(53,50)]
    elif n<=12:
        tail=[(43,100),(48,85),(54,65),(61,45)]
    elif n<=16:
        tail=[(45,100),(48,90),(52,80),(57,65),(65,45)]
    elif n<=20:
        tail=[(47,100),(49,92),(52,82),(56,70),(61,55),(68,35)]
    elif n<=24:
        tail=[(475,100),(490,95),(515,86),(545,75),(585,62),(635,46),(705,27)]
        return [(q,100)]+[(F(x,1000),d) for x,d in tail]+[(F(1),0)]
    elif n<=28:
        tail=[(481,100),(495,96),(510,91),(530,85),(555,77),(590,66),(630,53),(675,37),(740,20)]
        return [(q,100)]+[(F(x,1000),d) for x,d in tail]+[(F(1),0)]
    else:
        start=485 if n<=30 else 488
        tail=[(start,100),(494,97),(500,95),(507,92),(515,89),(525,85),(538,81),(550,76),(570,70),(590,62),(610,56),(630,50),(675,37),(740,20)]
        return [(q,100)]+[(F(x,1000),d) for x,d in tail]+[(F(1),0)]
    return [(q,100)]+[(F(x,100),d) for x,d in tail]+[(F(1),0)]

def check(n,a,b,v):
    polys=[runs(n,e) for e in (0,1)]
    l=F(0)
    q=F(a//10**30,10**6)
    parts=cuts(n,q)
    assert parts[0][1]==parts[1][1]==100
    m,nu0,J0=contact(n,a,b,polys[1][1,n],parts[1][0])
    k=(m.a*SCALE)//FIX
    M=F(k,SCALE)
    assert M<m.lo()<m.hi()<F(k+1,SCALE)
    if n==4: assert nu0.lo()>=F(409,1000) and J0.lo()>=F(51,100)
    if n==5: assert nu0.lo()>=F(459,1000) and J0.lo()>=F(45,100)
    assert receiver(n,M,nu0.lo(),True)<J0.lo()
    receiver(n,M,nu0.hi(),True)  # also check sufficient ratio or small-n range
    intervals=0
    for r,factor in parts:
        assert l<r<=1
        if intervals<2:
            nu,J=nu0.hi(),J0.hi()
        else:
            nu=F(v*factor,100*UNIT)
            J=receiver(n,M,nu)
        ok,key=donor(n,M,nu,J,polys,l,r,intervals<2)
        if not ok:
            raise ArithmeticError((n,l,r,factor,key))
        intervals+=1
        l=r
    assert l==1
    print(f"{n:2d} {decimal(k)}  {decimal(k+1)}  {intervals:2d}",flush=True)

if __name__=='__main__':
    with Path(__file__).with_name('contacts.csv').open(encoding='ascii') as f:
        data=list(csv.reader(f))[1:]
    records={int(n):tuple(map(int,(a,b,v))) for n,a,b,v in data}
    assert len(records)==len(data) and set(records)==set(range(4,33))
    print(" n  lower bound               upper bound                donor intervals")
    for n in list(map(int,sys.argv[1:])) or sorted(records):
        check(n,*records[n])
    print("PASS. Exact rational bounds using the analytic donor and receiver lemmas.")
