"""High-precision proposal for a three-way transition. mpmath optional.
This script supplies seeds only. No proof claim is based on its output.
"""
import mpmath as m
m.mp.dps=75
r=m.mpf('.99')
U=m.log(100,2)
b=m.log(100)
A=U/2-r

def N(t): return t/m.expm1(t)
def P(d): return 1-(1+d)*m.exp(-d)
def f(d): return (b*(-m.expm1(-d))-r*d)/(b-r*d)
def D(d): return A*d/(b-r*d)
def d0(p): return m.findroot(lambda d:P(d)-p,(.45,.8))

def form(eta,t,v,details=False):
    K=f(v)
    n=N(eta)
    h=100*eta+99*n
    k=h-eta
    s=(h-t)/(h+N(t))
    p=-s*s*m.diff(N,t)
    d=d0(p)
    S0=f(d)
    S=s*(n-N(t))/(n+t)
    a=(K-S0)/(S-S0)
    x=k/(h-t)
    X=b/d
    y=x+(1-a)/a*(x-r)*(X-U)/(X-r)
    Y=(1-a)*D(d)+a*(k/(h+N(h-k/y))-r)/(x-r)
    if details:
        for label,val in zip("eta t v K p d h s S0 S x y Y retention z".split(),
            (eta,t,v,K,p,d,h,s,S0,S,x,y,Y,Y/K,-m.diff(N,h-k/y)*(k/(h+N(h-k/y))/y)**2)):
            print(label,m.nstr(val,52))
    return Y-D(v)
def solve():
    triple=m.findroot(lambda e,t,v:(form(e,t,v),
                    m.diff(lambda x:form(x,t,v),e),
                    m.diff(lambda x:form(e,x,v),t)),
                    (-3.18,1.97,.68434))
    form(*triple,details=True)
if __name__=="__main__":solve()
