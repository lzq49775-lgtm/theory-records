"""Independent rational certificate. Python 3.10+ standard library only.
The decision under test equates the temperatures on the nominal split.
The comparison uses the SAME physical constants under AMTD and counterflow.
"""
from fractions import Fraction as Q
from dataclasses import dataclass
from math import factorial

def require(p,label):
    if not p:raise ArithmeticError(label)

@dataclass(frozen=True)
class I:
    lo: Q
    hi: Q
    def __post_init__(self):
        require(isinstance(self.lo,Q) and isinstance(self.hi,Q) and self.lo<=self.hi,"interval")
    def __neg__(self):return I(-self.hi,-self.lo)
    def __add__(self,t):
        t=interval(t)
        return I(self.lo+t.lo,self.hi+t.hi)
    __radd__=__add__
    def __sub__(self,t):return self+-interval(t)
    def __rsub__(self,t):return interval(t)+(-self)
    def __mul__(self,t):
        t=interval(t)
        vals=[u*v for u in (self.lo,self.hi) for v in (t.lo,t.hi)]
        return I(min(vals),max(vals))
    __rmul__=__mul__
    def reciprocal(self):
        require(self.lo*self.hi>0,"zero divider")
        return I(1/self.hi,1/self.lo)
    def __truediv__(self,t):return self*interval(t).reciprocal()
    def __rtruediv__(self,t):return self.reciprocal()*interval(t)
    def show(self,d=12):
        D=10**d
        def fmt(x):
            a,b=divmod(abs(x),D)
            return ("-" if x<0 else "")+str(a)+"."+str(b).zfill(d)
        return "["+fmt((D*self.lo).__floor__())+", "+fmt((D*self.hi).__ceil__())+"]"

def interval(t):
    return t if isinstance(t,I) else I(Q(t),Q(t))

def expo(u,n=26):
    u=Q(u)
    require(0<u<=1,"positive small argument")
    l=sum(u**j/factorial(j) for j in range(n+1))
    return I(l,l+u**(n+1)/factorial(n+1)/(1-u/(n+2)))

def log14(n=26):
    t=Q(1,6)
    l=2*sum(t**(2*j+1)/(2*j+1) for j in range(n))
    return I(l,l+2*t**(2*n+1)/((2*n+1)*(1-t*t)))

def at(H,w,v,mode):
    # K=v. All actual capacity rates w,v are rational.
    s=w/v
    z=1/s-1
    if mode=="AMTD" or z==0:
        r=interval(2/(1+3*s))
        slope=interval(Q(1,2))
    else:
        E=expo(abs(z))
        q=E if z>0 else E.reciprocal()
        L=z*q/(q-1)
        r=1/(s*(1+L))
        slope=q*(q-1-z)/((q-1)*(q-1))
    Fprime=r*r*slope
    t=m=a=P=interval(0)
    cold=[]
    gaps=[]
    for h in H:
        D=h-t
        A=(1-r)*D
        B=(1-s*r)*D
        require(min(D.lo,A.lo,B.lo)>0,"temperature crossing")
        y=t+r*D
        m=(1-r)*m+r*t+Fprime*D
        a=r*(y+t-a)
        P+=a
        t=y
        cold.append(y)
        gaps.extend([A,B])
    return t*w,m,P,r,min(q.lo for q in gaps)

def report(A,B,x,y,newx,goal):
    print("stages",len(A),"+",len(B),"nominal A B",x,y,"adjusted",newx,x+y-newx)
    for model in ["AMTD","LMTD"]:
        VA,mA,PA,_,_=at(A,x,x,model)
        VB,mB,PB,_,_=at(B,y,y,model)
        R=VA+VB
        require(PA==PB and PA.lo==PA.hi and mA.hi<mB.lo,"counterexample")
        print(model,"P_A=P_B",str(PA.lo),"R0",R.show(),"R'(nom)",(mA-mB).show())
        U,a,_,rA,gA=at(A,newx,x,model)
        V,b,_,rB,gB=at(B,x+y-newx,y,model)
        if len(A)==16:
            require(PA.lo==Q(1618983,4096),"printed score")
            require(R.lo==Q(231156283,1802240),"nominal heat")
            require(a.hi<b.lo,"decreasing total heat at band edge")
            require(rA.hi<=Q(8,13) and rB.hi<=Q(4,11),"effectiveness")
            require(min(gA,gB)>Q(5,4),"end gaps")
            require(B[-1]*Q(5,11*16)>4,"B-path gap")
        W=U+V
        G=100*(W/R-1)
        rate=100*(1-R/W)
        require(G.lo>goal,"gain")
        print("  R1",W.show(),"R'(adjusted)",(a-b).show())
        print("  100*(R1/R0-1)",G.show(),"100*(1-R0/R1)",rate.show())
        print("  terminal minimum lower bounds at adjusted point",interval(gA).show(6),interval(gB).show(6))

if __name__=="__main__":
    E=expo(Q(1,3))
    require(E.hi<Q(7,5),"terminal ratio")
    err=3*log14()-1
    require(err.hi<Q(1,100),"AMTD relative error")
    print("exp(1/3)",E.show(18),"upper extremum for arithmetic/log ratio minus one",err.show(18))
    A=list(map(Q,range(26,58,2)))
    B=[Q(539661,3520)]*5
    require(max(A+B)<154,"inlet bound")
    report(A,B,Q(1),Q(1,2),Q(3,4),Q(12))
    report([Q(16),Q(20),Q(24)],[Q(100)],Q(1),Q(1),Q(97,100),Q(0))
    print("PASS. Exact inequalities at two endpoints. See text for the path and optimality proof.")
