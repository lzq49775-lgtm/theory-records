"""Transparent sign certificates in Z[u], u=s-2. No CAS or rounding.
Rational functions are fractions of coefficient lists, with no cancellation.
"""
if not __debug__: raise RuntimeError('enable assertions')


def add(p,q,sign=1):
    a=p+[0]*max(0,len(q)-len(p))
    for i,x in enumerate(q): a[i]+=sign*x
    while len(a)>1 and a[-1]==0:a.pop()
    return a


def mul(p,q):
    a=[0]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q):a[i+j]+=x*y
    while len(a)>1 and a[-1]==0:a.pop()
    return a


class Rat:
    def __init__(self,p,q=None):
        self.p=[p] if type(p)==int else p
        self.q=[1] if q is None else q
    def __add__(self,z):
        z=lift(z)
        return Rat(add(mul(self.p,z.q),mul(self.q,z.p)),mul(self.q,z.q))
    __radd__=__add__
    def __neg__(self):
        return Rat([-a for a in self.p],self.q)
    def __sub__(self,z):return self+(-z)
    def __rsub__(self,z):return z+(-self)
    def __mul__(self,z):
        z=lift(z)
        return Rat(mul(self.p,z.p),mul(self.q,z.q))
    __rmul__=__mul__
    def __truediv__(self,z):
        z=lift(z)
        assert pos(z.p) and pos(z.q), "denominator sign"
        return Rat(mul(self.p,z.q),mul(self.q,z.p))
    def __rtruediv__(self,z):return lift(z)/self
    def __pow__(self,i):
        assert type(i)==int and i>=0
        a=Rat(1)
        for _ in range(i):a=a*self
        return a


def lift(x):
    if type(x)==int:return Rat(x)
    assert type(x)==Rat
    return x


def pos(p):
    return p[0]>0 and min(p)>=0


def check(name,x):
    x=lift(x)
    assert pos(x.p) and pos(x.q), (name,x.p[:6],x.q[:6])
    print(f"{name:21} degrees {len(x.p)-1:4} {len(x.q)-1:4}    positive")


def limit(x,p,q):
    assert len(x.p)==len(x.q) and x.p[-1]*q==x.q[-1]*p


def rising(name,f):
    def deriv(a):return [k*v for k,v in enumerate(a) if k]
    p=add(mul(deriv(f.p),f.q),mul(deriv(f.q),f.p),-1)
    assert pos(p)
    print(f"{name:21} derivative numerator degree {len(p)-1}    positive")


def family(m):
    s=Rat([2,1])
    if m==3:
        H,t,c=s**5,s**2,1/(2*s)
        a,b,e=0,1,0
        D=1+H*c
        y=c*t/H*D/(t*t-D)
        S=(2*t+c*t/H)/(2+c*t/H)
    else:
        H,t,c=8*s**8,2*s**3,1/(2*s)
        a,y=1/(4*s**3),1/(8*s**6)
        D=1+c*H/2*(1+1/t)
        b=t*(1-2*a/c)
        S=t
    x=D/t*(y+c*t/H)
    A=t*(1-x)/(1-y)
    d=(x+t*a/H)/(t*y)
    print("family",m)
    for tag,z in [('t-1',t-1),('H-t',H-t),('y',y),('x-y',x-y),('1-x',1-x),
                  ('c-2a',c-2*a),('d',d),('A-d',A-d),('D-A',D-A)]:check(tag,z)
    if m==4:
        M=1+a*H
        check("b-d",b-d)
        check("injection-b",M-b)
        e=(b-d)/(M-d)
    else:assert (d-1).p==[0]
    j=(1-e)*(A-d)/(D-A)
    gain=(b+2*D*j)/(S*(1+2*j))
    check("gain-1",gain-1)
    rising("gain",gain)
    if m==4:assert gain.p[0]*170343832==gain.q[0]*342598197
    gap=(m-1)-gain
    check("gap",gap)
    k,ell=(6,1) if m==3 else (9,2)
    check("upper loss margin",k-ell*s*s*gap)
    limit(s*s*gap,k,ell)
    w=[(1-e+j)*t/(H*(1-y)),j*D/(H*x),j,(1-e)/(H*y)]
    if m==4:
        w+=[e,2*t/(H*c)]
        imin,imax=0,3
        for i,v in enumerate(w):
            if i not in (imin,imax):check(f"w{i}-w{imin}",v-w[imin])
            if i!=imax:check(f"w{imax}-w{i}",w[imax]-v)
        check("geometry",4*s**3*w[imin]-w[imax])
        limit(w[imax]/(s**3*w[imin]),4,1)
        check("Cf=b",b-2*d*(1-e))
        check("Cr=2(1-e)",1-2*e)
        l,h=95*99**2,105*101**2
        safe=((l*(b+2*D*j)-(h-l)*b)*99**2/
              ((h*(1+2*j)+(h-l)*2*(1-e))*101**2*S))
        limit(safe,115576659,61257005)
        check("box - 1.323",1000*safe-1323)
        assert 4031603251749203384*safe.p[0]==5336416344142506843*safe.q[0]
        rising("box",safe)
        delta=115576659-61257005*safe
        check("box gap",delta)
        check("box gap rate",5*61257005-2*s*s*delta)
    else:
        w+=[1/(H*c)]
        for i,v in enumerate(w):
            if i!=4:check(f"w{i}-w4",v-w[4])
            check(f"w{i} upper",2*s**3*w[4]-v)
    print("PASS all s>=2, scaled loss tends to",f"{k}/{ell}")


if __name__=="__main__":
    family(3)
    family(4)

