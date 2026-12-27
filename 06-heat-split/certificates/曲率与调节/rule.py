"""Sharp uniform interpolation fraction. Python 3.10+, standard library.
Example: python -B rule.py 1 2 7 --band 1/3
--band bounds |k(1-1/s)| in the AMTD proposal, default 2 (physical domain).
Every printed lower endpoint is a permitted step. Never round it upward.
"""
from fractions import Fraction as Q
from pathlib import Path
import sys,argparse
if not __debug__:raise RuntimeError("Enable assertions")

def moment(u,N=36):
    # Integrate (1-t) exp(ut) and t(1-t)exp(ut) on the unit interval.
    assert isinstance(u,Q) and 0<=u<=2
    if u==0:return Q(1,3),Q(1,3)
    c=Q(1)
    A=B=Q(0)
    for j in range(N+1):
        A+=c/((j+1)*(j+2))
        B+=c/((j+2)*(j+3))
        c=c*u/(j+1)
    tail=c/(1-u/(N+2))
    return B/(A+tail), (B+tail)/A

def sharp(k,band=Q(2),digits=14):
    k,band=map(Q,(k,band))
    if not 0<band<=2 or k<=0:raise ValueError("Need k>0 and 0<band<=2")
    def sign(t):
        if t==0:return 1
        if t==1:return -1
        beta=(1-t)/t
        u=k if k<=band else k*band/(k+(k-band)*beta)
        target=beta*(k+2)/(k*(k+1))
        for N in [24,40,60,100]:
            lo,hi=moment(u,N)
            if target>hi:return 1
            if target<lo:return -1
        raise ArithmeticError("Refine the Taylor bound")
    L,H=0,10**digits
    scale=H
    while H-L>1:
        M=(H+L)//2
        if sign(Q(M,scale))==1:L=M
        else:H=M
    l,h=Q(L,scale),Q(H,scale)
    assert 0<l<h<1 and sign(l)==1 and sign(h)==-1
    return l,h

def fmt(x,d):
    b=x*10**d
    assert b.denominator==1
    return '0.'+str(b.numerator).zfill(d)

def table(values,band):
    d=14
    print("k_max   band   alpha_lower       alpha_upper")
    for k in values:
        l,h=sharp(k,band,d)
        print(f"{str(k):>5} {str(band):>6}  {fmt(l,d)}  {fmt(h,d)}")

def demo():
    sys.path.insert(0,str(Path(__file__).resolve().parent))
    from plant import root,net,pt
    q=root(False)
    v0=net(pt(0),False)[0]
    def gain(t,exact):
        return 10**6*(net(t,exact)[0]/v0-1)
    for name,band in (("all physical proposals",Q(2)),("narrow band",Q(27,100))):
        a,b=sharp(7,band)
        assert 7*q.hi/(1-q.hi)<band
        g=gain(q*a,True)
        assert g.lo>a*gain(q,False).hi
        print(name,"step",fmt(a,14),"ppm",g.show(8),"guaranteed at least",(a*gain(q,False)).show(8))

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("k",nargs="*",type=Q)
    parser.add_argument("--band",type=Q)
    arg=parser.parse_args()
    ks=arg.k or list(map(Q,["1/2","1","2","3","4","7","10","50"]))
    for b in ([arg.band] if arg.band else [Q(2),Q(1,3)]):table(ks,b)
    if not (arg.k or arg.band):demo()
    print("PASS. Rational enclosures. Use the lower step, with the original nominal equipment.")
