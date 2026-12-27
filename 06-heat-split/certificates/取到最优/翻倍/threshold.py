"""No optimizer or imported research helpers. Rational test of the AMTD
doubling thresholds for an attained maximum in the open physical domain.
Requires the analytic unit-rise, marginal and insertion lemmas in README.md.
"""
from fractions import Fraction as F
from math import comb
from pathlib import Path
import csv, sys
if not __debug__: raise RuntimeError('Use plain Python, without -O')

class P(list):
    """Integer univariate polynomials in increasing order of degree."""
    @staticmethod
    def cast(x): return x if isinstance(x,P) else P([x])
    def __neg__(self): return P(-x for x in self)
    def __add__(self,v):
        v=P.cast(v)
        out=P([0]*max(len(self),len(v)))
        for l in (self,v):
            for i,a in enumerate(l):out[i]+=a
        return out
    __radd__=__add__
    def __sub__(self,v):return self+(-P.cast(v))
    def __rsub__(self,v):return P.cast(v)+(-self)
    def __mul__(self,v):
        v=P.cast(v)
        out=P([0]*(len(self)+len(v)-1))
        for i,c in enumerate(self):
            if c:
                for j,b in enumerate(v):out[i+j]+=c*b
        return out
    __rmul__=__mul__
    def __pow__(self,n):
        assert n>=0 and self==[0,1]
        return P([0]*n+[1])
q=P([0,1])

def positive(p,L,R,scale,allow_one=False,depth=0):
    # (scale*(1+z))^d * p((L+R*z)/(scale*(1+z))).
    # A nonnegative coefficient proof covers the entire interval, including
    # endpoints via the first and last coefficients. Only q=1 may be a zero.
    d=len(p)-1
    a=[p[d]]
    w=1
    for t in range(1,d+1):
        w*=scale
        a=[L*x+R*y+w*p[d-t]*comb(t,i) for i,(x,y) in enumerate(zip(a+[0],[0]+a))]
    assert min(L,R-L,scale-R)>=0 and L<R and a[0]>0
    assert a[-1]>0 or (a[-1]==0 and R==scale and allow_one)
    if min(a)>=0: return 1
    assert depth<24, (L,R)
    return (positive(p,2*L,L+R,2*scale,allow_one,depth+1)+
            positive(p,L+R,2*R,2*scale,allow_one,depth+1))

def full(n,j,v):
    # p2=2 p_n, directly from the nominal half-score recursion.
    p2=b=P([0])
    for i in range(1,n+1):
        b=(1-q)*(2-(1+q)*q**(i-1)-b)
        p2=p2+b
    # Parameters j, v are J and nu multiplied by 100000.
    return 100000*(1-q+2*q*(2-(1+q)*q**(n-1)))-2*v*q-j*q*p2

def offer(n,j,v):
    # Upper bound on g_R-C_R-nu*lambda_R for all lengths <= n.
    assert n*j>=200000 and 0<=v<=105000
    blocks=0
    for k in range(2,n,2):
        if k*j>=200000: break
        p=100000+(k*j-300000+2*v)*q+2*(100000-(k+1)*v)*q**(k+1)+2*k*v*q**(k+2)
        blocks+=positive(p,0,1,1)
    return blocks

def sparse(m,e,j,v):
    # Avoid run enumeration using p <= m*(1-q)*h.
    h2=2-e*q**(m-1)-(2-e)*q**m
    mu2=1+q if m==1 and e else 2+2*q if m==1 else 2+q if m==2 and e else 2
    return 100000*(1-q+2*q*h2)-v*q*mu2-j*m*q*(1-q)*h2

# Endpoint (thousandths), multiplier (thousandths), separator (hundred thousandths).
PIECES=[[330,950,13679],[470,950,13679],[500,950,13679],[520,880,14353],[540,820,14980],[570,750,15774],[610,650,17042],[670,500,19291],[735,350,22045],[1000,0,30945]]

def upper():
    count=0;L=0;n=35
    print('right/1000 nu/1000 J/100000 cutoff certified intervals')
    for R,w,j in PIECES:
        v=w*100
        blocks=offer(n,j,v)+positive(full(n,j,v),L,R,1000,True)
        l,r=F(L,1000),F(R,1000)
        # If A >= nu, non-special vertices are controlled by monotone p/h.
        if not v: cutoff=1
        elif (1-r)*100000>=2*r*v: cutoff=3
        else:
            cutoff=next(k for k in range(3,n+1)
                        if 2*r**(k-1)*100000 < j*l*min((1-r)/2,l))
        for m in range(1,cutoff):
            for e in (0,1):
                blocks+=positive(sparse(m,e,j,v),L,R,1000)
        print(f'{R:5d}     {w:5d}    {j:5d}    {cutoff:3d}    {blocks:4d}')
        count+=blocks
        L=R
    assert L==1000
    # A donor of length <=37 against a receiver of length <=2.
    # A_2(1) < 1/5, D_37(1)>1/5.
    count+=positive(5-13*q+5*q**2+5*q**3,0,1,1)
    count+=positive(full(37,20000,0),0,1,1,True)
    print('PASS. No doubling for maximum length <=35 or total size <=38.',count,'intervals.')

if __name__=='__main__':upper()
