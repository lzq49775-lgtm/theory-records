"""Rational enclosures of onset curvature and both fractional-power coefficients.

Python >=3.10, standard library. No imports of project code. Uses the
proved strong-concavity estimate for the unconstrained peak (see README).
"""
import csv
from fractions import Fraction
from math import factorial
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run without -O.")
U=2**484


def ceil(n,d):
    return -((-n)//d)


class I:
    def __init__(self,a,b):
        assert isinstance(a,int) and isinstance(b,int) and a<=b
        self.a,self.b=a,b

    def __neg__(self):
        return I(-self.b,-self.a)

    def __add__(self,x):
        x=iv(x)
        return I(self.a+x.a,self.b+x.b)

    __radd__=__add__

    def __sub__(self,x):
        return self+(-iv(x))

    def __rsub__(self,x):
        return iv(x)-self

    def __mul__(self,x):
        x=iv(x)
        p=[a*b for a in (self.a,self.b) for b in (x.a,x.b)]
        return I(min(p)//U,ceil(max(p),U))

    __rmul__=__mul__

    def inverse(self):
        assert self.a*self.b>0
        return I(U*U//self.b,ceil(U*U,self.a))

    def __truediv__(self,x):
        return self*iv(x).inverse()

    def __rtruediv__(self,x):
        return self.inverse()*iv(x)

    def mag(self):
        return max(abs(self.a),abs(self.b))

    def exp(self):
        assert self.mag()<=U and 3*U < factorial(155)
        a=iv(1)
        for i in range(154,0,-1):
            a=1+a*self/i
        return a+I(-1,1)

    def cube_root(self):
        assert self.a>0
        def lo(n):
            a,b=0,n*U**2+1
            while b-a>1:
                m=(a+b)//2
                if m**3<=n*U**2:
                    a=m
                else:
                    b=m
            return a
        return I(lo(self.a),lo(self.b)+1)

    def __str__(self):
        digits=40
        scale=10**digits
        assert self.a>0 and scale*(self.b-self.a)<U
        def decimal(a):
            return str(a//scale)+'.'+str(a%scale).zfill(digits)
        return '['+decimal(self.a*scale//U)+', '+decimal(ceil(self.b*scale,U))+']'


def iv(x):
    if isinstance(x,I):
        return x
    assert isinstance(x,(str,int,Fraction))
    p=Fraction(x)*U
    return I(p.numerator//p.denominator,ceil(p.numerator,p.denominator))


def width():
    n=180
    s=sum(iv(Fraction(1,(2*j+1)*3**(2*j+1))) for j in range(n))
    assert 9*U<8*(2*n+1)*3**(2*n+1)
    return s+I(0,1)


d=width()


class Jet:
    """One-dimensional value, first derivative and ordinary second derivative."""
    def __init__(self,f,g=0,h=0):
        self.f,self.g,self.h=map(iv,(f,g,h))

    def __add__(self,t):
        t=jet(t)
        return Jet(self.f+t.f,self.g+t.g,self.h+t.h)

    __radd__=__add__

    def __neg__(self):
        return Jet(-self.f,-self.g,-self.h)

    def __sub__(self,t):
        return self+(-jet(t))

    def __rsub__(self,t):
        return jet(t)-self

    def __mul__(self,t):
        t=jet(t)
        return Jet(self.f*t.f,self.g*t.f+self.f*t.g,self.h*t.f+2*self.g*t.g+self.f*t.h)

    __rmul__=__mul__

    def inverse(self):
        a=1/self.f
        return Jet(a,-self.g*a*a,a*a*(2*a*self.g*self.g-self.h))

    def __truediv__(self,t):
        return self*jet(t).inverse()

    def __rtruediv__(self,t):
        return self.inverse()*jet(t)

    def exp(self):
        a=self.f.exp()
        return Jet(a,a*self.g,a*(self.h+self.g*self.g))


def jet(t):
    return t if isinstance(t,Jet) else Jet(t)


def directions(coords,idx):
    l,x,y=[Jet(q,q if j in idx else 0) for j,q in enumerate(coords)]
    r=1/(1+l)
    w=y*(1+l*x)/(x+y)
    transfer=l*x*y/(x+y)
    def duty(w,t,z):
        a=1-r
        b=a*z.exp()
        hot=w*r/(1-b)
        ua=w*r*z/(b-a)
        flow=w+t
        assert min(hot.f.a,ua.f.a,flow.f.a)>0
        # C_min and C_max keep a fixed ordering on the two peak branches.
        lo,hi=(hot,flow) if hot.f.b<flow.f.a else (flow,hot)
        assert lo.f.b<hi.f.a
        cr=lo/hi
        ex=(-ua/lo*(1-cr)).exp()
        return lo*(1-ex)/(1-cr*ex)
    qd=duty(w,-transfer,-d)
    qr=duty(1-w,transfer,d)
    return (qd+qr)/r-1,1-qr/((1-w+transfer)*r)


def det(A):
    if len(A)==1:
        return A[0][0]
    return sum((-1)**j*v*det([r[:j]+r[j+1:] for r in A[1:]]) for j,v in enumerate(A[0]))


def onset():
    root=Path(__file__).resolve().parent.parent/'双约束'
    with (root/'candidates.csv').open(encoding='utf8',newline='') as f:
        row=next(csv.DictReader(f))
    assert row['alpha']=='base'
    z=[iv(row[key]) for key in ('lambda','x','y')]
    assert min(q.a for q in z)*1000>U and max(q.b for q in z)<U
    assert (2*(1-(-d).exp())-z[1]).a>0 and (2*(d.exp()-1)-z[2]).a>0
    test=[directions(z,(j,))[0] for j in range(3)]
    assert all(t.f.a*1000>U for t in test)
    assert sum((t.g/t.f).mag() for t in test)*10**100<U
    # From the strong log-curvature bound 10^-13 on G>=.001.
    radius=ceil(U,10**85)
    z=[q+I(-radius,radius) for q in z]
    jets=[directions(z,(j,)) for j in range(3)]
    g,delta=(t.f for t in jets[0])
    assert all(t.g.a<=0<=t.g.b for t,_ in jets)
    H=[[None]*3 for _ in range(3)]
    for i in range(3):
        H[i][i]=-jets[i][0].h
        for j in range(i):
            H[i][j]=H[j][i]=(-directions(z,(i,j))[0].h-H[i][i]-H[j][j])/2
    b=[pair[1].g for pair in jets]
    for j in range(1,4):
        assert det([r[:j] for r in H[:j]]).a>0
    bordered=[r+[v] for r,v in zip(H,b,strict=True)]+[b+[iv(0)]]
    q=-det(bordered)/det(H)
    assert q.a>0
    print('G (fraction)',g)
    print('alpha_d',1-delta)
    print('onset loss coefficient',1/(2*q))


def limit():
    q=(-d).exp()
    a=1-q
    p=1/a-d*q/(a*a)
    L2=-2*q/(a*a)+d*q*(1+q)/(a*a*a)
    L3=3*q*(1+q)/(a*a*a)-d*q*(1+4*q+q*q)/(a*a*a*a)
    D=1-p
    gap=2*p-1
    J=d*L2/(2*a)
    K=q*J
    H=-L3*d*d/(6*a*a)
    k=(J/(gap*D*D)).cube_root()
    c2=k*k*(5+p-p*K/(D*J)-H*gap/(J*J)-D*D*p/J)
    print('limiting slope magnitude',gap/D)
    print('kappa',k)
    print('coefficient of delta^(2/3) inside brackets',c2)


if __name__=='__main__':
    onset()
    limit()
    print('PASS. Outward binary-grid enclosures at c=sqrt(2).')
