"""Rational certificate for fixed hardware. Python 3.10+, standard library.
No floating point is used. Output decimals are rounded outwards.
Run python -B verify.py. The search programs are not required.
"""
from fractions import Fraction as Q
from dataclasses import dataclass
from math import factorial

S=10**58

def check(ok,tag):
    if not ok:
        raise ArithmeticError(tag)

def fmt(n,digits):
    a,b=divmod(abs(n),10**digits)
    return ('-' if n<0 else '')+str(a)+'.'+str(b).zfill(digits)

@dataclass(frozen=True)
class I:
    """All endpoints denote integers divided by S."""
    lo:int
    hi:int
    def __post_init__(self):
        check(type(self.lo) is type(self.hi) is int and self.lo<=self.hi,"interval")
    def __neg__(self):return I(-self.hi,-self.lo)
    def __add__(self,v):
        v=iv(v)
        return I(self.lo+v.lo,self.hi+v.hi)
    __radd__=__add__
    def __sub__(self,v):return self+-iv(v)
    def __rsub__(self,v):return iv(v)+-self
    def __mul__(self,v):
        v=iv(v)
        p=[x*y for x in (self.lo,self.hi) for y in (v.lo,v.hi)]
        return I(min(p)//S,-(-max(p)//S))
    __rmul__=__mul__
    def inv(self):
        check(self.lo*self.hi>0,"division by zero")
        return I(S*S//self.hi,-(-S*S//self.lo))
    def __truediv__(self,v):return self*iv(v).inv()
    def __rtruediv__(self,v):return iv(v)*self.inv()
    def show(self,d=11):
        return '['+fmt(self.lo*10**d//S,d)+', '+fmt(-(-self.hi*10**d//S),d)+']'

def iv(v):
    if isinstance(v,I):return v
    check(type(v) in (Q,int),"expected exact input")
    return I((v*S)//1,-((-v*S)//1))

def expo(z):
    """e^z on [-1,1]. Bound the positive Taylor tail by a geometric sum."""
    if z<0:return expo(-z).inv()
    check(z<=1,"exp domain")
    n=36
    p=sum(z**j/factorial(j) for j in range(n+1))
    tail=z**(n+1)/factorial(n+1)/(1-z/(n+2))
    return I(iv(p).lo,iv(p+tail).hi)

def coefficients(k,s,exact):
    z=k*(1/s-1)
    if exact and z!=0:
        E=expo(z)
        L=z*E/(E-1)
        slope=E*(E-1-z)/((E-1)*(E-1))
    else:
        L=iv(1+z/2)
        slope=iv(Q(1,2))
    r=k/(s*(k+L))
    return r,r*r*slope

def nominal(k,H):
    r=k/(1+k)
    t=a=P=Q(0)
    for h in H:
        y=t+r*(h-t)
        a=r*(t+y-a)
        P+=a
        t=y
    return P,t

def branch(k,H,s,exact):
    r,Fp=coefficients(k,s,exact)
    t=m=iv(0)
    gap=S*10**6
    for h in H:
        D=h-t
        m=(1-r)*m+r*t+Fp*D
        t=t+r*D
        gap=min(gap,((1-r)*D).lo,((1-s*r)*D).lo)
    check(gap>0,"positive gaps")
    return t,m,gap

def report(n,m,ka,kb,b,h0,shift,scale,cut,goal,cap):
    H=[scale*(h0+max(i-shift,0)) for i in range(1,n+1)]
    P,T=nominal(ka,H)
    h=P/nominal(kb,[Q(1)]*m)[0]
    J=[h]*m
    P2,U=nominal(kb,J)
    R0=T+b*U
    check(P==P2 and h==max(H+J) and h<125,"equal original scores / H")
    print(f"\n{n}+{m}; kA={ka}, kB={kb}, xB={b}, H_A(i)={scale}*({h0}+max(i-{shift},0))")
    print("H_B =",h,iv(h).show(),"; P =",P,iv(P).show())
    print("R0 =",R0,iv(R0).show())
    def z(t):return 1+(1-t)/b
    def network(t,exact):
        Ta,Ma,_=branch(ka,H,t,exact)
        Tb,Mb,_=branch(kb,J,z(t),exact)
        return t*Ta+(1+b-t)*Tb,Ma-Mb
    # z is the capacity multiplier, not the counterflow exponent.
    e=max(ka*(1/cut-1),kb*(1-1/z(cut)))
    ratio=(2+e)/(2-e)
    check(1<ratio and ratio**2<2 and expo(e).hi<=ratio*S,"band")
    check(0<cut<1 and z(cut)>1,"path")
    _,_,gapA=branch(ka,H,cut,False)
    rB,_=coefficients(kb,z(cut),False)
    gapB=((1-z(cut)*rB)*h/(1+kb)**(m-1)).lo
    g=Q(min(gapA,gapB),S)
    check(g>1 and h<cap*g,"gap and scale")
    if n==25:check(g>Q(5,4) and z(cut)==2 and ratio==Q(7,5),"uniform K example")
    print("path starting at t=1 through t =",cut,"; z(cut) =",z(cut))
    print("  max |exponent|",e,"; max reciprocal or direct end ratio <=",ratio,iv(ratio).show())
    print("  gap lower bounds A,B",iv(Q(gapA,S)).show(),iv(Q(gapB,S)).show(),
          "; H/min gap upper bound",iv(h/g).show(8))
    for exact in (False,True):
        name="LMTD" if exact else "AMTD"
        a,c=cut,Q(1)
        u0,d0=network(c,exact)
        check(u0.lo<=S*R0<=u0.hi,"R0")
        u1,d1=network(a,exact)
        check(d0.hi<0<d1.lo,"interior root")
        check((100*(u1/R0-1)).lo>goal*S,"same feasible change")
        print(f"  {name}: R'(1)",d0.show(),"R'(cut)",d1.show(),"G(cut), %",(100*(u1/R0-1)).show())
        for _ in range(56):
            t=(a+c)/2
            _,d=network(t,exact)
            if d.hi<0:c=t
            elif d.lo>0:a=t
            else:raise ArithmeticError("undetermined marginal")
        u,d=network(a,exact)
        check(d.lo>0>network(c,exact)[1].hi,"bracket")
        R=I(u.lo,(u+d*(c-a)).hi)
        G=100*(R/R0-1)
        loss=100*(1-R0/R)
        check(G.lo>goal*S,"global gain")
        print("    t*",I(iv(a).lo,iv(c).hi).show(),"z*",I(iv(z(c)).lo,iv(z(a)).hi).show())
        print("    R*",R.show(),"G*, %",G.show(),"loss, %",loss.show())
    print("PASS")

if __name__=="__main__":
    report(16,5,Q(5,8),Q(5,8),Q(2,7),19,4,Q(5,4),Q(653,1000),10,113)
    report(25,5,Q(1,3),Q(2,3),Q(1,2),6,0,Q(1),Q(1,2),10,63)
    report(24,6,Q(23,50),Q(4,7),Q(2,7),19,4,Q(1),Q(573,1000),14,121)
