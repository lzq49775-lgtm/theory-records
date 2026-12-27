"""Strictly attained AMTD optimum, at most three stages per train.

Run python -B sharp3_interior.py (Python 3.10+, standard library).
No floating point, interval dependencies or external data.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import comb

if not __debug__:
    raise RuntimeError("Use ordinary Python without -O")

def box(lo,hi=None,n=26):
    if hi is None: hi=lo
    q=10**n
    def text(k):
        return ('-' if k<0 else '')+str(abs(k)//q)+'.'+str(abs(k)%q).zfill(n)
    return '['+text(lo*q//1)+', '+text(-((-hi*q)//1))+']'

@dataclass(frozen=True)
class I:
    lo: F
    hi: F
    def __post_init__(self):
        assert self.lo<=self.hi
    def __neg__(self): return I(-self.hi,-self.lo)
    def __add__(self,o):
        o=iv(o)
        return I(self.lo+o.lo,self.hi+o.hi)
    __radd__=__add__
    def __sub__(self,o): return self+(-iv(o))
    def __rsub__(self,o): return iv(o)+(-self)
    def __mul__(self,o):
        o=iv(o)
        p=[u*v for u in (self.lo,self.hi) for v in (o.lo,o.hi)]
        return I(min(p),max(p))
    __rmul__=__mul__
    def inv(self):
        assert self.lo*self.hi>0
        return I(1/self.hi,1/self.lo)
    def __truediv__(self,o): return self*iv(o).inv()
    def __rtruediv__(self,o): return iv(o)*self.inv()
    def __pow__(self,n):
        assert n>=0
        p=iv(1)
        for _ in range(n): p=p*self
        return p
    def inside(self,o): return o.lo<=self.lo<=self.hi<=o.hi
    def fmt(self,n=26): return box(self.lo,self.hi,n)

def iv(v):
    if isinstance(v,I): return v
    assert isinstance(v,(F,int))
    return I(F(v),F(v))

def data(a,b):
    p=F(3,2)*(1-a)*(1-a**3)
    E=(1+a)*a**2/2
    U=(1+a)/(2*a)-E
    V=(1-b)/(2*b)
    m=1-3*b**2+2*b**3
    M=(p*(1-b**2)-(1-E))/(U+p*V)
    v=(4*b**3-M)/(12*b**3*(1-b))
    J=1-b**2-M*V-v*m
    dp=F(3,2)*(-1-3*a**2+4*a**3)
    de=a+F(3,2)*a**2
    return p*m-1,-de*(1+M)-M/(2*a**2)-J*dp,M,v,J

def a_at(b):
    lo,hi=F('.14'),F('.15')
    def sign(a):
        return F(3,2)*(1-a)*(1-a**3)*(1-3*b*b+2*b**3)-1
    assert sign(lo)>0>sign(hi)
    for _ in range(170):
        a=(lo+hi)/2
        if sign(a)>0: lo=a
        else: hi=a
    assert sign(lo)>0>=sign(hi)
    return I(lo,hi)


def slope(a,b,M,v,J):
    # dS/db along p(a)m(b)=1. All inputs are intervals.
    p=F(3,2)*(1-a)*(1-a**3)
    p1=F(3,2)*(-1-3*a**2+4*a**3)
    p2=F(3,2)*(-6*a+12*a**2)
    E=(1+a)*a**2/2
    E1=a+F(3,2)*a**2
    E2=1+3*a
    U=(1+a)/(2*a)-E
    U1=-1/(2*a**2)-E1
    V=(1-b)/(2*b)
    V1=-1/(2*b**2)
    m=1-3*b**2+2*b**3
    m1=6*b*(b-1)
    da=-p*m1/(p1*m)
    dM=(p1*da*(1-b**2)-2*b*p+E1*da-M*((U1+p1*V)*da+p*V1))/(U+p*V)
    dv=(12*b**2-dM-12*v*(3*b**2-4*b**3))/(12*b**3*(1-b))
    dJ=-2*b-dM*V-M*V1-dv*m-v*m1
    return -E2*da*(1+M)-E1*dM-dM/(2*a**2)+M*da/a**3-dJ*p1-J*p2*da

def isolate():
    bl=F('.30221512272034888336692995163221531')
    br=bl+F(1,10**35)
    al,ar=a_at(bl),a_at(br)
    sl=data(al,iv(bl))[1]; sr=data(ar,iv(br))[1]
    assert sl.lo>0>sr.hi
    # The implicit solution a(b) is strictly decreasing.
    a,b=I(ar.lo,al.hi),I(bl,br)
    h,s,M,v,J=data(a,b)
    assert h.lo<=0<=h.hi and s.lo<=0<=s.hi
    assert F('.03219432711614037320960492133') < M.lo <= M.hi < F('.03219432711614037320960492134')
    S1=slope(a,b,M,v,J)
    assert -16<S1.lo<=S1.hi<-15
    print('dS/db',S1.fmt(12))
    print('S(left)',sl.fmt(42),'S(right)',sr.fmt(42))
    for name,x in [('a',a),('b',b),('M',M),('v',v),('J',J),('t',(1-a)/(1+a)),
                   ('d',2*b/(1-b)),('lambda',1-3*b**2+2*b**3),
                   ('gain %',100*M),('missed %',100*M/(1+M))]:
        print(name, x.fmt(29))
    for x,y in zip((M,v,J),parameters):
        assert x.inside(y)
    assert a.inside(I(F('.144056'),F('.144057')))
    assert b.inside(I(F('.302215'),F('.302216')))
    return a,b,M,v,J

parameters=[I(F(u),F(u)+F(1,10**6)) for u in ('.032194','.338409','.607132')]

# Sparse integer polynomials in s,x,y,z. No polynomial interpolation is assumed.
class Poly(dict):
    def __add__(self,q):
        if isinstance(q,int): q=constant(q)
        z=Poly(self)
        for e,c in q.items(): z[e]=z.get(e,0)+c
        return Poly({e:c for e,c in z.items() if c})
    __radd__=__add__
    def __neg__(self): return Poly({e:-c for e,c in self.items()})
    def __sub__(self,q): return self+(-q)
    def __rsub__(self,q): return q+(-self)
    def __mul__(self,q):
        if isinstance(q,int): q=constant(q)
        z=Poly()
        for e,c in self.items():
            for f,d in q.items():
                g=tuple(a+b for a,b in zip(e,f))
                z[g]=z.get(g,0)+c*d
        return Poly({e:c for e,c in z.items() if c})
    __rmul__=__mul__
    def __pow__(self,n):
        assert n>=0
        z=constant(1)
        for _ in range(n): z=z*self
        return z

def constant(k):
    return Poly({(0,0,0,0):k}) if k else Poly()

def parts(is_donor):
    s,x,y,z=[Poly({tuple(int(i==j) for j in range(4)):1}) for i in range(4)]
    A,B,C=1+s*x,1+s*y,1+s*z
    X,Y,Z=x+s,y+s,z+s
    D=A*B*C
    L2=(1+x)*y*z                              # twice E_L
    H2D=(A+X)*Y*Z                             # 2 D E_H
    W=(A**2-X**2)*Y*Z*B*C+(A+X)*A*((B**2-Y**2)*Z*C+Y*B*(C**2-Z**2))
    m=(1+s)*D*(2*D-H2D)-s*W                   # 2(1+s) D^2 m_H
    low=2-L2+(1-x)*(1-z)                      # 2 p_L
    high=m+(A-s*X)*(A-X)*(C-Z)*B**2*C        # 2(1+s) D^2 p_H
    g=(1+s)*D*s*(2*D-H2D)
    if is_donor:
        return [g,(1+s)*D*((1+s)*D-s*H2D),-s*(1+s)*D**2*(2-L2),-s*high]
    return [-g,(1+s)*(1-s)*D**2,s*m,s*(1+s)*D**2*low]

@cache
def basis(k,i,n,l,r):
    # Bernstein coefficient k of the power x^i on [l,r], using degree n.
    return sum(F(comb(i,j)*comb(k,j),comb(n,j))*l**(i-j)*(r-l)**j
               for j in range(min(k,i)+1))

def tensor(poly,lo,hi):
    degrees=(8,3,3,3)
    assert all(all(0<=j<=n for j,n in zip(e,degrees)) for e in poly)
    d=poly
    for t,n in enumerate(degrees):
        a,b=(lo,hi) if t==0 else (F(0),F(1))
        q={}
        for e,c in d.items():
            for k in range(n+1):
                w=basis(k,e[t],n,a,b)
                if not w: continue
                f=e[:t]+(k,)+e[t+1:]
                q[f]=q.get(f,0)+w*c
        d=q
    return d

def check_cell(name,lo,hi):
    active={'large':None,'D':(0,0,0),'R':(3,0,0)}[name]
    vals=[iv(1),*parameters]
    if name=='large': vals[2:]=[iv(0),iv(1)]
    pp=[tensor(p,lo,hi) for p in parts(name!='R')]
    pos=[]; zeros=[]
    for e in product(range(9),range(4),range(4),range(4)):
        if e[1:]==active: continue
        c=sum(w*p.get(e,0) for w,p in zip(vals,pp))
        if c.lo==c.hi==0: zeros.append(e)
        else:
            assert c.lo>0,(name,e,c)
            pos.append(c.lo)
    if name=='large':
        assert len(zeros)==64 and all(e[0]==8 for e in zeros)
    elif name=='R':
        assert zeros==[(8,3,3,3)]
    else: assert not zeros
    print(name,lo,hi,'positive',len(pos),'exact zeros',len(zeros),'minimum lower',min(pos))

def polys_at_corner(donor):
    # Check the factorization of the exceptional coefficient as a polynomial
    # identity, separately for its constant, M, v and J parts.
    s=Poly({(1,0,0,0):1})
    if donor:
        expected=[2*s-s**3-s**4,1+s-s**3-s**4,-2*s,-3*s*(1-s)*(1-s**3)]
    else:
        expected=[2*s**3-2*s,1-s,2*s-6*s**3+4*s**4,2*s]
    for p,expect in zip(parts(donor),expected):
        q=constant(0)
        for (i,j,k,l),w in p.items():
            if k+l==0 and (j==0 or not donor):
                q=q+w*s**i
        assert q==(1+s)**(1 if donor else 3)*expect

def corner_quotients(a,b,M,v,J):
    # The remainders vanish analytically by the two double-contact identities.
    # Only leading coefficients enter the quotients.
    for donor,t,P,end in [(True,a,[M,2+M-2*v-3*J,3*J,-1-M,3*J-1-M,-3*J],F(2,5)),
                           (False,b,[M,-2-M+2*v+2*J,0,2-6*v,4*v],F(1))]:
        polys_at_corner(donor)
        q=[]
        for j in range(len(P)-3,-1,-1):
            c=P[j+2]
            if len(q)>0: c+=2*t*q[0]
            if len(q)>1: c-=t*t*q[1]
            q.insert(0,c)
        bq=[sum(c*basis(k,i,len(q)-1,F(0),end) for i,c in enumerate(q))
            for k in range(len(q))]
        assert all(x.lo>0 for x in bq)
        print('D' if donor else 'R','quotient controls',*(x.fmt(8) for x in bq))


def check_model():
    """Check the polynomial parts against direct propagations on a rational grid.
    Unit rises here may have zero downstream driving differences.
    """
    def direct(w,u,H):
        t=f=p=der=F(0)
        for j,h in zip(u,H):
            r=2*j/(w+j)
            old=t
            t+=r*(h-old)
            der=(1-r)*der-r*(h-old)/(w+j)
            f=r*((t+old)/2-f)
            p+=f
        return p,w*t,t+w*der
    donor,receiver=parts(True),parts(False)
    count=0
    for s,x,y,z in product((F(1,11),F(3,10),F(2,5),F(8,9)),repeat=4):
        u=[(1-j)/(1+j) for j in (x,y,z)]
        H=[1/(1-x),F(1),F(1)]
        h=(1+s)/(1-s)
        low,vl,ml=direct(F(1),u,H)
        high,vh,mh=direct(h,u,H)
        assert vl==1
        sec=(vh-vl)/(h-1)
        K=2*s*(1+s)*((1+s*x)*(1+s*y)*(1+s*z))**2
        vals=[[sec,vh/(h-1),-ml,-high],[-sec,vl/(h-1),mh,low]]
        for A,expected in zip((donor,receiver),vals):
            for p,c in zip(A,expected):
                assert sum(k*s**i*x**j*y**l*z**f for (i,j,l,f),k in p.items())==K*c
                count+=1
    print('Direct rational checks of certificate entries:',count)

def duties(x,w,u,H):
    """Independent dimensional AMTD calculation. Returns (half-score,duty,slope).
    Computes the true derivative by differentiating the cold outlet explicitly.
    """
    th=prev=P=der=F(0)
    for p,h in zip(u,H):
        v=4*x
        K=2*x/(1/p-F(1,4))
        L=2/K+1/v
        r=2/(1+w*L)
        dr=-2*L/(1+w*L)**2
        gap=h-th
        old=th
        th=th+r*gap
        der=(1-r)*der+dr*gap
        q=w*(th-old)
        A=h-th; B=h-q/v-old
        assert min(v,K,q,A,B,gap)>0 and q==K*(A+B)/2
        prev=r*((th+old)/2-prev)
        P+=prev
    return P,w*th,th+w*der

def plant(a,b,e):
    # Fix the final transfer first. Then solve affine equations for the last
    # receiver rise and the overall inlet-temperature factor.
    t=(1-a)/(1+a)
    d=2*b/(1-b)
    xt=(1-t)/d
    assert 0<t<1 and d>0 and xt>0 and xt+1==t+xt*(1+d)
    ud=[t*(1-e)]*3
    hd=[F(1)]*3
    pd,rd,_=duties(F(1),F(1),ud,hd)
    _,sd,md=duties(F(1),t,ud,hd)
    ur=[e,1-e,1-e]
    def receiver(h,scale=F(1)):
        T=F(0); hr=[]
        for rise,u in zip((F(1),e,h),ur):
            hr.append(scale*(T+rise*(1+u)/(2*u)))
            T+=rise
        p,r,_=duties(xt,xt,ur,hr)
        _,s,m=duties(xt,xt*(1+d),ur,hr)
        return p,r,s,m
    def mismatch(h):
        p,_,_,m=receiver(h)
        return pd*m-md*p
    l=mismatch(e); U=mismatch(F(1))
    h=e-l*(1-e)/(U-l)
    assert h>0
    pr=receiver(h)[0]
    p,r,s,m=receiver(h,pd/pr)
    assert p==pd and m==md
    gain=(sd+s)/(rd+r)-1
    return h,gain

def witnesses(a,b,M):
    prev=F(0)
    for k in [2,3,4,6,8,12,18,24]:
        e=F(1,10**k)
        A=(a.lo//e)*e
        B=(b.lo//e-5)*e
        h,g=plant(A,B,e)
        assert prev<g<M.lo
        prev=g
        print("1e-"+str(k),"last rise / eps",box(h/e,n=8),"gain (%)",box(100*g,n=24))
    assert M.hi-prev<F(1,10**21)

if __name__=='__main__':
    a,b,M,v,J=isolate()
    check_cell('large',F(2,5),F(1))
    check_cell('D',F(0),F(3,20))
    check_cell('D',F(3,20),F(2,5))
    check_cell('R',F(0),F(1))
    corner_quotients(a,b,M,v,J)
    check_model()
    witnesses(a,b,M)
    print('PASS. All interval signs, coefficients and finite optimal allocations use exact arithmetic.')
