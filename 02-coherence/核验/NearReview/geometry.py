"""Independent real bounds with integer endpoints. No imports from the proof."""
from fractions import Fraction as F
from functools import cache
from math import isqrt, factorial
from pathlib import Path

def check(ok, *details):
    if not ok:
        raise ArithmeticError(details)

D = 1 << 68

class I:
    __slots__ = "l", "h"
    def __init__(self, l, h):
        check(type(l) is int and type(h) is int and l <= h, l, h)
        self.l, self.h = l, h
    def __neg__(self):
        return I(-self.h, -self.l)
    def __add__(self, b):
        b = interv(b)
        return I(self.l + b.l, self.h + b.h)
    __radd__ = __add__
    def __sub__(self, b):
        return self + (-b)
    def __rsub__(self, b):
        return (-self) + b
    def __mul__(self, b):
        b = interv(b)
        a = (self.l*b.l, self.h*b.h, self.l*b.h, self.h*b.l)
        return I(min(a)//D, -(-max(a)//D))
    __rmul__ = __mul__
    def __truediv__(self, b):
        b = interv(b)
        check(b.l > 0, b.l)
        return self * I(D*D//b.h, -(-D*D//b.l))
    def __rtruediv__(self, b):
        return interv(b) / self
    def root(self):
        check(self.l >= 0)
        return I(isqrt(D*self.l), 1+isqrt(D*self.h))
    def absmax(self):
        return F(max(-self.l, self.h), D)
    def low(self):
        return F(self.l, D)
    def high(self):
        return F(self.h, D)

def interv(a):
    if type(a) is I:
        return a
    if type(a) is int:
        return I(a*D, a*D)
    check(type(a) is F, type(a))
    return I((a.numerator*D)//a.denominator, -((-a.numerator*D)//a.denominator))

def ataninv(n):
    z = sum(F((-1)**j, n**(2*j+1)*(2*j+1)) for j in range(20))
    return I(interv(z).l, interv(z + F(1, 41*n**41)).h)

pi = 16*ataninv(5) - 4*ataninv(239)
check(3*D < pi.l < pi.h < 4*D)
# sin,cos via two angle doublings after Taylor through degree 21.
check(D < factorial(22))
@cache
def trig(l, h):
    x = I(l,h)/4
    check(x.absmax() <= 1)
    w = -(x*x)
    s = c = interv(1)
    for j in range(20, 1, -2):
        s = 1 + w*s/(j*(j+1))
        c = 1 + w*c/(j*(j-1))
    s,c = x*s+I(-1,1), c+I(-1,1)
    for _ in range(2):
        s,c = 2*s*c, c*c-s*s
    return s,c

def sc(x):
    return trig(x.l,x.h)

def log12(x):
    # log x, 1 <= x <= 2. 2*atanh(y), y<=1/3, terms through y^41.
    check(D <= x.l <= x.h <= 2*D)
    y=(x-1)/(x+1)
    q=y*y
    lower=power=y.l
    upper=yp=y.h
    for j in range(3,42,2):
        power=power*q.l//D
        yp=-(-yp*q.h//D)
        lower+=power//j
        upper+=-(-yp//j)
    check(18*D < 8*43*3**43)
    return I(2*lower,2*upper+1)

ln2=log12(interv(2))

def logpoint(t):
    check(t>=D)
    shift=t.bit_length()-D.bit_length()
    return shift*ln2+log12(I(t >> shift, -(-t >> shift)))

def cost(l,b,e):
    # Exact optimizer via x^2 F'(x)=q. This routine never evaluates l=0.
    q=b*l*l/4
    r=q/(q+1) if e==0 else (2*q)/((q*q+4*q).root()+q)
    x=r.root()
    check(0<x.l<=x.h<D)
    u=(1+x)/(1-x)
    h=I(logpoint(u.l).l,logpoint(u.h).h)-2*e*x+2*q/x
    return h,b*l/x

def cycles(n,b,e,T,d):
    leaves=0
    for k in range(3,n+1):
        q = 1-F(n-k,n)*(1-d)**2
        eta=pi/k
        sn,cs=sc(eta)
        den=4*sn*sn*cs
        # Normalize angle as h/pi. cos(2h-3eta) is smallest at an endpoint.
        todo=[(F(1,k),F(1,2))]
        while todo:
            l,r=todo.pop()
            y=max(abs(2*t-F(3,k)) for t in (l,r))
            check(y<=1)
            delta=max(F(0),((sc(pi*y)[1]-cs)/den).low())
            # alpha is an upper bound held fixed throughout this interval.
            alpha=interv(q/(1+delta))
            s,c=sc(pi*l)
            mult=interv(l).root() if not e else 1/(k*interv(r).root())
            chord=2*s*alpha.root()*mult
            # H(l)/l increases, so evaluate at the smallest possible chord.
            z=cost(chord,b,e)[0]/chord
            if (z-T*c*(alpha*r).root()).l>0:
                leaves+=1
            else:
                check(r-l > F(1,1<<30), "cycle", n,b,e,k,l,r)
                mid=(l+r)/2
                todo.extend([(l,mid),(mid,r)])
    return leaves

def projection(n,d,v,w,c,P):
    # Recover a permissible M from the claimed P using individual cosines.
    ans=[]
    hurt=n*d+interv(n*(11-n)).root().high()*v
    check(w*n < 3 and c>=0 and w>=0 and P>=0)
    for k in range(1,n):
        a=sum(sc(interv((2*j-k)*w))[1].low() for j in range(k+1))
        # Count how many paths from the center use each edge.
        weights=[sum(max(F(0),min(i,F(k,2))-max(i-1,j))+
                     max(F(0),min(i,j)-max(i-1,F(k,2))) for j in range(k+1))
                 for i in range(1,k+1)]
        check(weights==[min(i,k+1-i) for i in range(1,k+1)])
        gain=c*max(0,a-(n-1-k)-hurt)**2/(4*sum(x*x for x in weights))
        ans.append((P+gain)/k)
    return F((min(ans)*10**9)//1,10**9)

SPECIAL={(9,12):(22640,771,805),(9,17):(27225,909,1067),
         (9,24):(32795,1066,1440),(10,15):(26150,740,717),(11,15):(26250,647,550)}

def steps(n,b,e,T,w,c,P,d,v):
    M=projection(n,d,v,w,c,P)
    check(M>0)
    mass=(n>=9 and not e)
    tight=(n==7 and b==15 and not e)
    if mass:
        key,L,d1=SPECIAL[n,b]
        check(T==F(key,1000))
        L,d1=F(L,1000),F(d1,1000)
        check((d1*pi/n-L*(1-(1-d)**2)).l>0)
    if mass or tight:
        y=(interv(b)/n).root()
        big=F('24.43') if tight else T
        check((4*y*(1-d)/pi+2*y*(1+d)-big*(1+d)**2/n).l>0)
    count=0
    least=None
    for a in [(1-d)**2,(1+d)**2]:
        rad=2*(interv(a)/n).root()
        todo=[(F(0),F(1,2))]
        while todo:
            lo,hi=todo.pop()
            t=pi*((lo+hi)/2)
            r=(pi*((hi-lo)/2)).high()
            si,co=sc(t)
            s2,c2=sc(2*t)
            H,deriv=cost(rad*si,b,e)
            amps=deriv*rad
            # H(convex) at midpoint plus derivative times chord change.
            # Bound sin by tangent minus r^2/2. -sin(2t) is convex here.
            def lower(mult,y,dy,curvature):
                f=H-mult*a*s2/n-y
                df=amps*co-2*mult*a*c2/n-dy
                return (f-r*df.absmax()-(amps/2+curvature)*r*r).l
            x=t-w
            p=I(max(0,x.l),max(0,x.h))
            margin=lower(T,c*p*p-M,2*c*p,c)
            if mass:
                margin=min(margin,lower(T,d1*(t-pi/n)-L*(a-1),d1,0))
            if tight:
                off=t-pi/n
                margin=min(margin,lower(F('24.19'),F('1.94')*off-F('1.197')*(a-1)
                                       +4*off*off,F('1.94')+8*off,4))
            if margin>0:
                least=margin if least is None else min(margin,least)
                count+=1
            else:
                check(hi-lo>F(1,1<<29),"step",n,b,e,T,w,c,P,M,a,lo,hi,margin)
                mid=(lo+hi)/2
                todo.extend([(lo,mid),(mid,hi)])
    return M,count,least*10**12//D

def seven(P,T,d,v):
    # Independently certify the extra area multiplier constants.
    check(d==v==F(1,100) and F('24.19')<=T<=F('24.43') and P<=F('.69'))
    L,s,g,cap=map(F,('1.197','1.94','1.614','.24'))
    check((s*pi/7-L*(1-(1-d)**2)).low()>F('.8'))
    check((pi/7-(interv(cap)/4).root()).low()>F('.2'))
    check((4*(interv(15)/7).root()*(1-d)*sc(interv(F('.2')))[0]).low()>1)
    check(1>F('.63')+L*(1-(1-d)**2))
    check(g*cap < F('.63')**2 and (P-F('.073'))**2 < g*cap)
    for r in range(1,7):
        check(s*s*r*(7-r)/28 < g)
        check(L*min(r*((1+d)**2-1),(7-r)*(1-(1-d)**2))<F('.073'))
        check(r*(1+d)**2/7 < F('.88'))
    check((1-d)**2/7 < F('.38')**2)
    check(225*(1-d)**2/7 > v*v*(225+F('24.43')**2))

CASES={2:(80,80),3:(80,80),4:(80,80),5:(40,40),6:(16,16),7:(10,10),
       8:(10,10),9:(25,25),10:(60,80),11:(100,0)}
BASE=Path(__file__).resolve().parent.parent

def inputs():
    rows={}
    for line in (BASE/"ElevenState"/"circle.txt").read_text("ascii").splitlines():
        n,b,e,t,w,c,*_=map(int,line.split())
        if 5<=n<=9:
            if (n,b) in SPECIAL and e==0:
                t=SPECIAL[n,b][0]
            rows[n,b,e]=(t,w,c)
    for n in [2,3,4,10,11]:
        rows[n,15,0]=(26100 if n<5 else SPECIAL[n,15][0],0,0)
    out={n:[] for n in CASES}
    for line in (BASE/"ElevenGeneral"/"certificate.txt").read_text("ascii").splitlines():
        if not line.startswith("support "):
            continue
        parts=line.split()
        n,b,e=map(int,parts[1:4])
        t,w,c=rows.pop((n,b,e))
        out[n].append((b,e,F(t,1000),F(w,1000),F(c,1000),F(parts[-1])))
    check(not rows and sum(map(len,out.values()))==31)
    return out

def run():
    data=inputs()
    print("n beta epsilon T P M*1e9 cycle_bins step_bins min_step_lower_bound*1e12")
    for n,group in data.items():
        d,v=(F(s,1000) for s in CASES[n])
        for b,e,T,w,c,P in group:
            check(e in (0,1) and b>0 and T>0)
            check(b*b*(1-d)**2/n>v*v*(b*b+T*T))
            cyc=cycles(n,b,e,T,d) if e or n<9 else 'mass'
            m,leaves,low=steps(n,b,e,T,w,c,P,d,v)
            print(n,b,e,T,P,m*10**9,cyc,leaves,low,flush=True)
            if (n,b,e)==(7,15,0):
                seven(P,T,d,v)
    print("PASS all angular supports and path costs")

if __name__=="__main__":
    run()
