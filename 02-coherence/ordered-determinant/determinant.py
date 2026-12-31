"""Exact arithmetic for the ordered determinant estimate. Python 3.10+."""
from fractions import Fraction as Q
from math import factorial
def check(b):
    if not b: raise ArithmeticError("failed bound")
u=Q(7,2)
h=1+u/10
B=Q(11,8)
def scalar():
    # tangent at .1, endpoint zero and right curvature
    logh=sum((-1)**(i+1)*(h-1)**i/i for i in range(1,12))
    check(u*u/100+2*B*((h-1)/h-logh)>0)
    check(1-B/h**2>Q(6,25))
    check(sum(Q(63,25)**k/factorial(k) for k in range(11))>12)
    check((u*Q(16,25)-1)/(u*Q(16,25)+1)<Q(2,5))
    check((u*Q(3,7)-1)/(u*Q(3,7)+1)==Q(1,5))
    check(Q(6,25)*u*u*(1/u-Q(1,10))**2>2*B/29)
    check(Q(16,25)**2>Q(405,1000))
    # old test obstruction, C=0.79, mean absolute imbalance 7/40
    k=Q(28,11); C=Q(79,100); y=Q(7,40)
    check(Q(404,1000)>C/k and (Q(404,1000)-C/k)**2>Q(2,3)*(C*y)**2/k)
    print("ordered kernel / tangent / negative-product cases / obstruction PASS")
def trace(r):
    # imported mathematical bounds from v1.1.0, ElevenGap
    return Q(2,3)*(8*r*r+min(Q('8.5')-Q('12.95')*r,Q('12.2')-Q('16.046')*r))
def band(lo,hi,m):
    switch=Q(925,774)
    delta=max(trace(r) for r in [lo,hi]+([switch] if lo<=switch<=hi else []))
    i=next(j for j in range(3000,4000) if Q(1000,j)+Q(81000,10000-j)>10+delta)
    v=Q(i,1000)
    D=v*((10-v)/9)**9
    target=Q(m,1000)
    b=1+(target-Q(1,10))*u*u/10
    check(1<b<=B and m<=405 and b**10<D*h**20/4)
    print(str(lo),str(hi),"Delta <=",delta,"t =",v,"floor >",target)
def run():
    scalar()
    lo=Q(1)
    for hi,m in [(1000,404),(1050,396),(1100,387),(1150,375),(1200,364),
                 (1230,359),(1250,356),(1260,354),(1270,353),(1280,351),(1290,349),(1350,336)]:
        band(lo,Q(hi,1000),m);lo=Q(hi,1000)
if __name__=='__main__':run()