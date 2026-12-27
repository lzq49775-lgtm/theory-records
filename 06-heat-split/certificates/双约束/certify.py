"""Joint terminal-ratio and minimum-temperature constraints, c = sqrt(2).

Python 3.10+, standard library. Numbers in the two CSV files are untrusted.
The argument for globality, including the multiplier and the range lambda<1,
is in README.md. Intervals use the previously checked integer grid.
"""
import csv
from fractions import Fraction as F
from importlib.util import module_from_spec, spec_from_file_location
from math import isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
spec = spec_from_file_location("band", HERE.parent/"等温界"/"verify.py")
v = module_from_spec(spec)
spec.loader.exec_module(v)
Q, I, iv, check, d = v.Q, v.I, v.iv, v.check, v.d
FORWARD = ('0.966','0.97','0.975','0.98','0.985','0.99','0.992','0.995','0.997',
           '0.998','0.999','0.9995','0.9998','0.9999','0.99995','0.99998',
           '0.99999','0.999995','0.999998','0.999999','0.9999995','0.9999998',
           '0.9999999','0.99999995','0.99999998','0.99999999')
INVERSE = ('0.11','0.10','0.08','0.05','0.01','0.001')


def rows(name):
    with (HERE/name).open(encoding='utf-8',newline='') as file:
        r = csv.reader(file)
        labels = ['alpha','lambda','x','y','multiplier']
        check(next(r)==(['target_pct'] if name=='inverse.csv' else [])+labels,"header")
        return list(r)


def root(x):
    p=iv(x)
    check(p.lo>0,'positive radical')
    return I(isqrt(p.lo*Q),isqrt(p.hi*Q)+1)


def compare():
    # Uniform exclusion of lambda>=1. Rational endpoints from Sections 4-6.
    # Inputs d<.347, receiver slope in [.5,.558], donor slope in [.442,.5].
    D=F('.347')
    t=F('.101')
    z=F('.38')
    check((iv(D)-d).lo>0,'width')
    check(F(2,5)*z*(1-(1-t*D)*F(5,14)) < t, 'balanced pair feasible at t >= .101')
    check(F(2,7)*z/2*(F('.328')-z*(F('.169')+F('.4')*(F('.322')+F('.336')/F('.978')))) >
          F('.0088'), 'uniform candidate lower bound')
    h=root('.355')+root('.443')
    check((iv('.0088')-1/(72*h*h)).lo>0,'unrestricted exclusion')
    # Variable c in the paper is the band factor. A,B below are cost coefficients.
    check(F(2)/(2-F('.558')) < F('1.388'), 'loose upper cap')
    check(F(2)/(F('1.4')-(1-t*D)/2)>F('2.1'),'lower pair feasible')
    check(F('2.1')*t*F(7,4) < z and F('.82')/4*F(7,4) < z, 'small motions')
    check(1-F(2,7)*z*D*F('.558')>F('.978'), 'receiver denominator')
    check(F(1,2)*(1-F(5,14)) < F('.322') and
          F('.558')*(1-F(5,7)*F('.558')) < F('.336'), 'slope products')
    check(F('1.184')/12 < F('.099') and (F('.099')+F('.4')*F('.322'))*F(7,4)<F('.400') and
          (F('.084')+F('.4')*F('.336')/F('.978'))*F(7,4)<F('.400'), 'uniform lower cost')
    # Maximum of Y*(sqrt(c+(a-b)Y)-sqrt(aY))^2 is at
    # Y=c / [2 sqrt(b) (sqrt(a)+sqrt(b))].
    check((1/(6*root('.443')*h)-iv('1.388')*iv(t)).lo>0, 'upper curve increases')
    check((iv('.088')*root(3)/2-iv('.076')).lo>0, 'radical tangent')
    check((root(F('2.1')*F('.328'))-root(F('1.388')/3)-iv('.149')).lo>0,
          'constant')
    check((iv('.503')-iv('2.1')*root('.4')+iv('1.388')*root('.355')).lo>0,
          'linear')
    check((iv('.076')*iv('1.388')*root('1.388')-iv('.124')).lo>0,'quadratic')
    check((iv('.149')-iv('.503')*root(t)+iv('.124')*iv(t)).lo>0, 'uniform strict gap')
    check(F('.442')*(F('.132')-F('.084'))>F('.83')*F('.084')**2,
          'log-convexity of 1-alpha A')
    print('PASS. Uniform exclusion, cap inequalities and curvature constants.')


def cap_data(l,y,a):
    t=v.L(-d)*y
    z=d-t
    A=(v.L(d)-v.L(z))/t
    B=v.Lp(z)
    N=1+l-a*A
    u=l*y*N/(1+l)
    rel=(1-l*y)/(1-l*y*A/(1+l))
    grad=(1+l/N-l/(1+l),iv(0),1-a*(B-A)/N)
    return u,rel,grad


def onset(row):
    tag,l,x,y,k=row
    check(tag=='base' and F(k)==0,'base')
    p=tuple(map(iv,(l,x,y)))
    g,grad=v.model(*p)
    check(g.lo>Q//1000 and sum(z.mag() for z in grad)<Q//10**100,'base residual')
    # The same log-Hessian certificate as in ../等温界/verify.py.
    for t in p:
        check(Q//1000<t.lo<=t.hi<Q,'base box')
    R=Q//10**79
    l,x,y=(t+I(-R,R) for t in p)
    check((2*d-v.L(d)*x).lo>0 and (2*d-v.L(-d)*y).lo>0,'base feasible')
    g,grad=v.model(l,x,y)
    check(all(z.lo<=0<=z.hi for z in grad),'base stationarity')
    _,a,_=cap_data(l,y,iv(0))
    check((a-iv('.96561343645217238316')).lo>0 and
          (a-iv('.96561343645217238317')).hi<0,'transition bracket')
    print('Plateau G in %',100*g)
    print('Last alpha on plateau in %',100*a)
    J=v.Lp(d)
    print('Limiting slope magnitude of G versus alpha',(2*J-1)/(1-J))
    return a,g


def physical(l,x,y,a,g,verbose=False):
    # Independent direct check with the conductance and two capacity rates.
    r=1/(1+l)
    w=y*(1+l*x)/(x+y)
    def unit(s,q,weight):
        k=weight*v.L(s*d)/l
        H=1/(1/weight+s*d/k)
        new=weight/(1+s*l*q)
        check(min(k.lo,H.lo,weight.lo,new.lo)>0,'positive hardware')
        def duty(rate):
            z=k*(1/rate-1/H)
            e=v.exp(z)
            T=(e-1)/(e/rate-1/H)
            check(T.lo>0 and (rate-T).lo>0 and (H-T).lo>0,'positive gaps')
            return z,T
        z0,T0=duty(weight)
        z,T=duty(new)
        check((z0+s*d).mag()<Q//10**110 and (T0/weight-r).mag()<Q//10**110,'initial')
        check(z.mag()<d.lo and (T/new-a*r).lo>0,'final heat and band')
        if verbose:
            for tag,value in (('initial flow',weight),('K',k),('hot flow',H),
                              ('final flow',new),('final cold rise',T/new),('final z',z),
                              ('final duty',T)):
                print('donor' if s==1 else 'receiver',tag,value)
        return new,T
    tD,fD=unit(1,x,w)
    tR,fR=unit(-1,y,1-w)
    check((tD+tR-1).mag()<Q//10**100 and ((fD+fR)/r-1-g).mag()<Q//10**100,
          'physical agreement')


def certify(row,start):
    tag,l,x,y,k=row
    a,l,x,y,k=map(iv,(tag,l,x,y,k))
    check(a.lo>start.hi and a.hi<Q and k.lo>0 and k.hi<Q,'active floor')
    y=y*(1-iv('1e-76'))  # Ensure strict feasibility on the receiving branch.
    check(0<l.lo<=l.hi<Q and min(x.lo,y.lo)>0 and (2*d-v.L(d)*x).lo>0 and
          (2*d-v.L(-d)*y).lo>0, 'feasible coordinates')
    g,grad=v.model(l,x,y)
    B,rel,h=cap_data(l,y,a)
    check(g.lo>Q//10**9 and g.hi<Q and rel.lo>a.hi and 0<B.lo<=B.hi<Q-a.hi,
          'strictly feasible')
    physical(l,x,y,a,g,tag=='0.99')
    # For G>=g, every coordinate exceeds g>1e-9 and is <1. Hence the
    # log-coordinate distance in the infinity norm is <21 (exp(7)>1000).
    # By concavity of log G - k log B, log(G/g) is bounded as follows.
    norm=sum((z-k*u).mag() for z,u in zip(grad,h,strict=True))
    error=21*I(0,norm)+k*((1-a)/B-1)
    check(0<=error.lo<=error.hi<Q//10**70,'support error')
    exact_bound=I(g.lo,(g*v.exp(error)).hi)
    check(exact_bound.hi-exact_bound.lo<Q//10**68,'enclosure width')
    return a,exact_bound


def main():
    compare()
    e=v.exp(iv(1))
    check((e*e*e*e*e*e*e).lo>1000*Q,'log radius')
    base,*data=rows('candidates.csv')
    start,last=onset(base)
    check(tuple(r[0] for r in data)==FORWARD,'forward targets')
    for row in data:
        a,g=certify(row,start)
        check(g.hi<last.lo,'ordering')
        print('alpha',row[0],'G in %',100*g)
        last=g
    inv=rows('inverse.csv')
    check(len(inv)==2*len(INVERSE),'inverse count')
    for j,goal in enumerate(INVERSE):
        left,right=inv[2*j:2*j+2]
        check(left[0]==right[0]==goal,'inverse targets')
        l,gl=certify(left[1:],start)
        u,gu=certify(right[1:],start)
        check(l.hi<u.lo and u.hi-l.lo<3*Q//10**36,'inverse bracket')
        check((100*gl-iv(goal)).lo>0 and (100*gu-iv(goal)).hi<0,'inverse signs')
        q=Q//10**8
        check(l.lo//q==u.hi//q,'rounded grid')
        print('limit',goal,'%, alpha in %',100*I(l.lo,u.hi),
              'sufficient %',format((l.lo//q+1)//10**6,'d')
              +'.'+str((l.lo//q+1)%10**6).zfill(6))
    print('PASS.',len(data),'forward bounds and',len(INVERSE),'inverse brackets, with direct physical checks.')


if __name__=='__main__':
    main()
