"""Reproduce the finite inequalities in README.md, with integer endpoint checks.
No network access.  Uses the neighbouring DominanceLower interval primitives.
Run with python -B verify_reduction.py from any directory.
"""
import sys
from pathlib import Path
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"DominanceLower"))
from verify import S, Box, box, trig, PI, atanh, tangent, need
# Entries indexed by the proposed gap fraction, in percent.
#    t, m, alpha, p are scaled by 10^4.
GAP = {100:(29300,2990,3410,890),99:(29400,2970,3360,860),90:(30540,2750,2940,610),
       75:(32870,2360,2280,310),70:(33820,2200,2060,230)}
# n : T*100, m_min*1000, amplitude_only_min*1000, amp_gap (%).
ROW = {3:(2400,540,540,None),4:(2400,470,470,None),
       5:(2363,347,400,70),6:(2307,343,400,99),
       7:(2328,312,345,99),8:(2380,273,300,70),
       9:(2400,290,290,None)}
# n : A upper bound (100 times the desired number), (radius*1000, gap %)...
NEAR = {5:(1170,(100,70)),6:(846,(65,99),(50,90),(15,75)),
        7:(814,(65,99),(50,90),(15,75)),8:(777,(80,70))}
X0 = {3:[800],4:[798],5:[701],6:[607],7:[523],8:[452],9:[392,510,590,660]}

def spectral():
    for g,row in GAP.items():
        gamma=Q(g,100)
        t,h,a,p=(Q(e,10000) for e in row)
        need(1/t+64/(9-t)>9+Q(188,100)/gamma,g)
        need(t*((9-t)/8)**8 > h*h*((9-2*h)/7)**7,g)
        need(gamma/t>a and (gamma*h)**2>p,g)
    for T,*_ in ROW.values():
        need(2260<=T<=2400)
    print("PASS spectral compression parameters")

def bisect(x):
    m=(x.lo+x.hi)//2
    need(x.hi-x.lo>1,x)
    return Box(x.lo,m),Box(m,x.hi)

@lru_cache(None)
def supports(k):
    return [tangent(box(14),box(x)/1000,box(0)) for x in X0[k]]

def internal(n,k):
    T,m=ROW[n][:2]
    q=1-(n-k)*box(m*m)/10**6
    eta=PI/k
    den=trig(eta)[0]*trig(2*eta)[0]
    pending=[Box(eta.lo,(PI.hi+1)//2)]
    count=0
    while pending:
        h=pending.pop()
        sn,cs=trig(h)
        x=trig(h-eta)[0]*trig(2*eta-h)[0]/den
        d=Box(max(0,x.lo),max(0,x.hi))
        y=((PI/h)*(1+d)/q).sqrt()
        lhs=max((u*y+2*v*sn-(box(T)/100)*cs).lo for u,v in supports(k))
        if lhs>0:
            count+=1
        else:
            need(h.hi-h.lo>S//10**11,"cycle",n,k,h,lhs)
            pending.extend(bisect(h))
    return count

def h_bound(l):
    # asinh(y)=2*atanh(y/(1+sqrt(1+y^2))).
    y=box(14).sqrt()*l/2
    t=(1+y*y).sqrt()
    return 2*(2*atanh(y/(1+t))+y*t)

def gradients(n):
    T=box(ROW[n][0])/100
    r=1/box(n).sqrt()
    a=box(NEAR[n][0])/100
    d=box(NEAR[n][1][0])/1000
    need((r-d).lo>=ROW[n][1]*S//1000)
    for j in range(1,n):
        h=PI*j/n
        sn,cs=trig(h)
        s,c=2*sn*cs,cs*cs-sn*sn
        l=2*r*sn
        g=h_bound(l)-T*r*r*s
        L=2*(14*(1+14*l*l/4)).sqrt()
        u=L*sn-T*r*s
        v=L*cs-T*r*c
        if j==1:
            need(u.hi<0 and g.lo>0 and (a*a-n*u*u).lo>0 and (a*a-n*v*v).lo>0,n,u,v)
        else:
            need((g-(2*(u*u+v*v)).sqrt()*d-T*d*d/2).lo>0,n,j)

# Work in exact fixed point integers in the 2D scalar verification.
Z=10**9
def updiv(a,b=Z):
    return -(-a//b)
def up_root(a):
    return isqrt(a)+1

def amp_endpoint(s,T):
    """Concave one-variable maximisation, argument t in [0,1].
    The tangent to H(2 sqrt(s) t) is evaluated at a near-optimal t
    (located using floats, then verified by exact intervals).
    """
    import math
    def numeric(t):
        l=2*math.sqrt(s)*t
        y=math.sqrt(14)*l/2
        return 2*T*s*t*math.sqrt(1-t*t)-2*(math.asinh(y)+y*math.sqrt(1+y*y))
    lo,hi=0.,1.
    for _ in range(70):
        c,d=(2*lo+hi)/3,(lo+2*hi)/3
        if numeric(c)>numeric(d):
            hi=d
        else:
            lo=c
    # Any rational interior point works. Only interval endpoints certify.
    t=box(max(1,round((lo+hi)*5*10**8)))/10**9
    r=box(s).sqrt()
    l=2*r*t
    w=(1-t*t).sqrt()
    v=2*box(T)*box(s)*t*w-h_bound(l)
    slope=2*box(T)*box(s)*(1-2*t*t)/w-4*r*(14*(1+14*l*l/4)).sqrt()
    return max((v-slope*t).hi,(v+slope*(1-t)).hi)

def amplitude_path(n):
    T,_,m,_=ROW[n]
    q=Q(m*m,10**6)
    r=(1-(n-2)*q)/2
    need(0<q<r)
    p0=amp_endpoint(q,Q(T,100))
    p1=amp_endpoint(r,Q(T,100))
    return updiv(((n-3)*p0+2*p1)*Z,S)

@lru_cache(None)
def cross_min(n,g,x):
    """Largest integer C/Z on the lower side of the cubic inequality at x/Z."""
    if g is None:
        return 0
    *_,a,p=GAP[g]
    k=n*(10-n) # kappa=k/10
    lo,hi=0,Z
    # C*(1+C^2*x^2/(kappa*p)) <= kappa*alpha .
    # C=c/Z, x=u/Z, p=p/10000, alpha=a/10000
    while hi-lo>1:
        c=(hi+lo)//2
        if (Z*k*a-100000*c)*Z**4*k*p >= c**3*x*x*10**10:
            lo=c
        else:
            hi=c
    need(hi<Z)
    return lo

def check_cut(n,g,m,P,E,custom=None):
    """B>0 and C_min*B+(T-lambda)*v^2 > 24-T.
    m,P,E are already multiplied by Z.  x,v denote scaled endpoints.
    """
    T=ROW[n][0]*Z//100
    b=14*Z
    target=24*Z-T
    if custom is None:
        rho=Z
        credit=T
    else:
        T,b,rho,mp=custom
        target=10*rho**2//Z+b-T*rho//Z
        credit=b
    stack=[(0,Z,0,E)]
    leaves=0
    margin=10*Z
    while stack:
        x,u,v,w=stack.pop()
        if custom is not None:
            m,P=mp(v,w)
        # lambda=T^2*v^2/8
        lm=T*T*v*v//(8*Z**3)
        lM=updiv(T*T*w*w,8*Z**3)
        need(lM<b and lM<T)
        # A^2=(b+lambda)^2+((b-lambda)^2+4T^2)*u^2 .
        A=up_root((b+lM)**2+updiv(((b-lm)**2+4*T*T)*u*u,Z**2))
        # min_{r>=m} b*r^2-A*r*w
        if 2*b*m>=A*w:
            basic=(b*m*m-A*m*w)//Z**2
        else:
            basic=-(updiv(A*A*w*w,4*b*Z**2))
        # lower 4*x*atanh(x), six positive terms.
        h=0
        for j in range(11,0,-2):
            h=4*Z//j+x*x*h//Z**2
        B=basic+x*x*h//Z**2-updiv(P*u)
        if B>0:
            C=cross_min(n,g,u)
            residual=C*B//Z+(credit-lM)*v*v//Z**2-target
            if residual>0 or (g is None and target==0):
                margin=min(margin,B if g is None else min(B,residual))
                leaves+=1
                continue
        need(u-x>1 and w-v>1,"cut",n,g,m,P,x,u,v,w,B)
        if u-x>3*(w-v):
            a=(x+u)//2
            stack.extend([(x,a,v,w),(a,u,v,w)])
        else:
            a=(v+w)//2
            stack.extend([(x,u,v,a),(x,u,a,w)])
    return leaves,margin

def main():
    spectral()
    total=0
    for n in ROW:
        count=sum(internal(n,k) for k in range(3,n+1))
        total+=count
        print("PASS internal",n,"subintervals",count)
    print("PASS all internal supports",total)
    print("case n gap(%) m*1e9 P*1e9 leaves margin*1e9")
    for n in ROW:
        _,_,m,g=ROW[n]
        P=amplitude_path(n)
        m=m*Z//1000
        c,h=check_cut(n,g,m,P,15*Z//100)
        print("amp",n,g,m,P,c,h)
        if n not in NEAR:
            continue
        gradients(n)
        a,*cases=NEAR[n]
        for d,g in cases:
            m=isqrt(Z**2//n)-d*Z//1000
            P=updiv((a*1000*d+ROW[n][0]*d*d)*Z,10**8)
            c,h=check_cut(n,g,m,P,18*Z//100)
            print("near",n,g,m,P,c,h)
    print("PASS all cut inequalities")

if __name__=="__main__":
    main()
