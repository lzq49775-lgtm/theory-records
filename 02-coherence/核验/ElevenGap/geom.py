"""Exact scalar and matrix checks for the 11-state pair certificate."""
from pathlib import Path
import sys
from fractions import Fraction as F
from functools import lru_cache
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent/"DominanceLower"))
from verify import S,Box,box,PI,trig,tangent,need

BETA=25
CAP=F("33.570")
# n: lower T,d, ell (chosen), lower w,c, upper m_v
TAB={6:(32620,12390,680,1588,960,-10500),
     7:(32384,13375,-213,833,945,-10160),
     8:(32810,14310,-915,352,921,-9700)}

def sq(x):return Box(max((x*x).lo,0),(x*x).hi)
def pos(x):return Box(max(0,x.lo),max(0,x.hi))
@lru_cache(None)
def tr(k,n):
    a,b=trig((k%n)*PI/n)
    return (a,b) if (k//n)%2==0 else (-a,-b)
@lru_cache(None)
def regular(n):
    l=2*tr(1,n)[0]/box(n).sqrt()
    y=box(BETA).sqrt()*l/2
    U,V=tangent(box(BETA),y/(1+y*y).sqrt(),box(0))
    return U,V,n*l*U,(n*l*U+n*sq(l)*V)/tr(2,n)[0]
@lru_cache(None)
def supports(beta,gamma):
    return [tangent(box(beta),box(k)/1000,box(gamma))
            for k in range(320,801,10)]
def angular(n,beta,goal,trace=False):
    eta=PI/n;s1=tr(1,n)[0];s2=tr(2,n)[0]
    gamma=F(3,2)*(F(1,2)-F(1,n)) if trace else F(0)
    need(gamma<=F(5,8))
    uv=supports(beta,gamma)
    work=[Box(eta.lo,(PI.hi+1)//2)]
    count=[0,0,0]
    while work:
        h=work.pop();s,c=trig(h)
        z=trig(h-eta)[0]
        m=pos(z*trig(2*eta-h)[0]/(s1*s2))
        y=((1+m)*PI/h).sqrt()
        if (trace or n not in TAB) and any((u*y+2*v*s-box(goal)*c).lo>0 for u,v in uv):
            count[0]+=1
            continue
        if not trace and n in TAB and c.lo>0:
            T,d,ell,*_=[box(i)/1000 for i in TAB[n]]
            U,V,_,_=regular(n)
            p=m/(1+m);a=1-p
            w=sq(z/s1);m1=s*z/s1
            b=w+ell*m1
            e=w-m1/s2
            zz=p+a*e
            F0=U*(PI/h).sqrt()/c/a.sqrt()
            aa=3*F0/(8*sq(a))-5*sq(1-e)
            bb=F0/(2*a)-d*(1-b)-10*zz*(1-e)
            cc=F0+2*V*s/c-T-d*(p+a*b)-5*sq(zz)
            if aa.lo>0 and cc.lo>0 and (4*aa*cc-sq(pos(-bb))).lo>0:
                count[1]+=1
                continue
        if not trace and n in TAB and any((u*y+2*v*s-box(goal)*c).lo>0 for u,v in uv):
            count[0]+=1
            continue
        if not trace and n==11 and (h-eta).lo>=0 and (3*eta-h).lo>=0:
            gap=min(sq(z).lo,sq(trig(3*eta-h)[0]).lo)
            if gap>0:
                D=box(goal)*c
                a0=max([0]+[(sq(u)*(PI/h)/sq(D-2*v*s)).lo for u,v in uv if (D-2*v*s).lo>0])
                if a0>S: count[2]+=1;continue
                c2=pos(1-sq(s)*(1-Box(a0,a0))/Box(gap,gap)).sqrt()
                L=2*box(n).sqrt()*s2*c2
                if any((u*L+4*v*sq(s)-2*box(goal)*s*c).lo>0 for u,v in uv):
                    count[2]+=1
                    continue
        need(h.hi-h.lo>10**10,n,beta,goal,h,h.lo/S)
        mid=(h.lo+h.hi)//2
        work.extend((Box(h.lo,mid),Box(mid,h.hi)))
    return count

def checks():
    need(11*F('1.29')+25/F('1.29')<CAP)
    need(11*F('1.35')+25/F('1.35')<CAP)
    need(4*F(1,8)*F(2,21)>F(2,15)**2)
    need(F("1.35")**2*8+F("12.2")-F("16.046")*F("1.35")<F("3.413")*F(3,2))
    need(F(10)+2*F(3,2)+F(3,2)**2-2*F("1.29")**2 < (10+F(3,2))**2/11)
    need((8-160/(37*F('1.29')**2))**2>27 and 8-160/(37*F('1.29')**2)>0)
    need(F('32.384')-8*F('.301')**2>11*(F('1.29')+F('1.35')))
    need(F('.301')**2*(CAP**2+625)<200)
    need((CAP+8)**2*F('.301')**2/8<25)
    need(F(1428,10000)<F(2**38//7,2**38))
    need((F('32.384')+F('13.375')*(10/CAP)**2)>CAP)
    # theta=3/2. Certified M - 2 rho^2 <= (8 rho^2 + beta - T rho) * 2/3.
    for beta,target in [(F(122,10), F("16.046"))]:
        print("Trace",beta,target,[angular(n,beta,target,True) for n in range(3,12)],flush=True)
    for n in range(3,12):
        print("Angle",n,angular(n,BETA,CAP),flush=True)

if __name__=='__main__':checks()
