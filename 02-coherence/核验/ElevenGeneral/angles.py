"""Exact checks for uneven radii. Float operations only propose rational supports."""
import sys, math
from pathlib import Path
from fractions import Fraction as F
from functools import lru_cache
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent/'DominanceLower'))
from verify import S,PI,Box,box,need,atanh,trig

# n: (relative radial error, exterior Euclidean norm), both in 1/1000.
CASES={2:(80,80),3:(80,80),4:(80,80),5:(40,40),6:(16,16),7:(10,10),
       8:(10,10),9:(25,25),10:(60,80),11:(100,0)}

def pos(a):return Box(max(a.lo,0),max(a.hi,0))
def sq(a):return Box(max(0,(a*a).lo),(a*a).hi)
def split(h):
    m=(h.lo+h.hi)//2
    need(h.lo<m<h.hi)
    return Box(h.lo,m),Box(m,h.hi)
def upper(v):return F((v.hi*10**6+S-1)//S,10**6)
@lru_cache(None)
def support(j,b,e): 
    x=box(j)/10**6
    Fp=1/(1-x*x)-e
    F0=2*atanh(x/(1+(1-x*x).sqrt()))-e*x
    return 2*(b*Fp).sqrt(),2*(F0-x*Fp)
def tangent(l,b,e):
    # H(l) >= U*l + V by using a tangent of atanh(x)-e*x.
    h=b*((l.lo+l.hi)/(4*S))**2
    x=math.sqrt(2*h/max(1.e-15,1-e+h+math.sqrt((1-e+h)**2+4*h*e)))
    return support(max(1,min(970000,round(x*10**6))),b,e)

def cycle(n,b,e,T,D):
    # e=0: the scalar lower bound evaluated at E/L_min.
    # e=1: Jensen on k equal chords of length L_min/k.
    count=0
    for k in range(3,n+1):
        eta=PI/k
        den=trig(eta)[0]*trig(2*eta)[0]
        q=1-(n-k)*(1-D)**2/n
        work=[Box(eta.lo,(PI.hi+1)//2)]
        while work:
            h=work.pop()
            sn,cs=trig(h)
            d=pos(trig(h-eta)[0]*trig(2*eta-h)[0]/den)
            a=box(q)/(1+d)
            N=PI/h if e==0 else box(k)
            L=2*sn*(a*PI/h).sqrt()
            l=L/N
            U,V=tangent(l,b,e)
            if (U*L+V*N-2*box(T)*a*sn*cs).lo>0:
                count+=1
            else:
                need(h.hi-h.lo>S//10**11,'cycle',n,b,e,k,h)
                work.extend(split(h))
    return count

# In the last three sizes use mass compensation L and angular slope d.
SPECIAL={(9,12):(22640,771,805),(9,17):(27225,909,1067),
         (9,24):(32795,1066,1440),(10,15):(26150,740,717),(11,15):(26250,647,550)}

def rows(n):
    # The slope and curvature candidates come from the equal-radius calculation.
    if n<=4:yield 15,0,F(261,10),F(0),F(0)
    if n>=10:yield 15,0,F(SPECIAL[n,15][0],1000),F(0),F(0)
    if 5<=n<=9:
        for row in (ROOT.parent/'ElevenState'/'circle.txt').read_text(encoding='ascii').splitlines():
            k,b,e,T,w,c,_,_=map(int,row.split())
            if k==n:
                if n==9 and e==0:T=SPECIAL[n,b][0]
                yield b,e,F(T,1000),F(w,1000),F(c,1000)

def angle_path(n,b,e,T,w,c,D,v):
    # H(sqrt(alpha)*l0) is concave in alpha. Test its two endpoints.
    amin,amax=(1-D)**2,(1+D)**2
    mass=n>=9 and e==0
    if mass:
        _,L,d=SPECIAL[n,b]
        L,d=box(L)/1000,box(d)/1000
        need((d*PI/n-L*box(1-amin)).lo>0)
        # Nonpositive winding, using H(l)>=2*sqrt(b)*l.
        q=(box(b)/n).sqrt()
        need((4*q*box(1-D)/PI-box(T*amax)/n+2*q*box(1+D)).lo>0)
    # Bound max[-G+c*(t-w)_+^2]. Exact tangent of H, tangent of sin(2t).
    def rough(a):
        def fun(t):
            y=b*a*math.sin(t)**2/n
            x=math.sqrt(2*y/max(1.e-14,1-e+y+math.sqrt((1-e+y)**2+4*e*y)))
            return T*a*math.sin(2*t)/n+c*max(t-w,0)**2-2*(math.atanh(x)-e*x)-2*y/max(x,1.e-12)
        return max(fun(math.pi*j/2048) for j in range(1025))
    angular=n==7 and b==15 and e==0
    M=F(math.ceil(max(rough(float(amin)),rough(float(amax)))*10000)+3,10000)
    need(M>0 and T>0 and w>=0 and c>=0 and w*n<3 and b>0 and e in (0,1))
    count=0
    for a in (amin,amax):
        rad=(box(a)/n).sqrt()
        work=[Box(0,(PI.hi+1)//2)]
        while work:
            h=work.pop()
            m=Box((h.lo+h.hi)//2,(h.lo+h.hi)//2)
            sn,cs=trig(m)
            A,B=tangent(2*rad*sn,b,e)
            # Interpolation at both endpoints. sin(2t)'s tangent remains
            # above it up to pi/2. Restrict all estimates to the true interval.
            ok=True
            for x in [h.lo,h.hi]:
                t=Box(x,x)
                g=A*2*rad*trig(t)[0]+B-box(T*a)/n*(2*sn*cs+2*(cs*cs-sn*sn)*(t-m))
                ok &= (g+M-box(c)*sq(pos(t-w))).lo>0
                if angular:
                    eps=t-PI/7
                    # T0=24.190, L=1.197, d=1.94, quadratic coefficient 4.
                    G=A*2*rad*trig(t)[0]+B-box(2419)*a/700*(2*sn*cs+2*(cs*cs-sn*sn)*(t-m))
                    ok &= (G+box(1197)*(a-1)/1000-box(194)/100*eps-4*sq(eps)).lo>0
                if mass:ok &= (g+L*(a-1)-d*(t-PI/n)).lo>0
            if ok:count+=1
            else:
                need(h.hi-h.lo>S//10**11,'path',n,b,e,a,h)
                work.extend(split(h))
    # Projection of the sum of the unit directions.
    U=box(n*D)+box(n*(11-n)).sqrt()*v
    P=F(0)
    for k in range(1,n):
        loss=box(0)
        if w>0:
            base=trig((k+1)*box(w))[0]/trig(box(w))[0]
            W=sum(min(i,k+1-i)**2 for i in range(1,k+1))
            loss=box(c)*sq(pos(base-(n-1-k)-U))/(4*W)
        P=max(P,upper(k*box(M)-loss))
    if angular:
        need(D<=F(1,100) and T>=F(2419,100) and P<=F(69,100))
        need(225*amin/7>v*v*(225+F(2443,100)**2))
        need(F(38,100)**2>F(1,7) and F(1614,1000)*F(24,100)<F(63,100)**2)
        need(F(63,100)+F(1197,1000)*(1-amin)<1)
        # Non-positive winding, at T0+.24, and the reverse steps.
        z=(box(15)/7).sqrt()
        need((4*z*box(1-D)/PI-box(F(2443,100)*amax)/7+2*z*box(1+D)).lo>0)
        need((box(194)/100*PI/7-box(1197)/1000*(1-amin)-box(8)/10).lo>0)
        need((PI/7-(box(6)/100).sqrt()-box(1)/5).lo>0)
        need((4*z*box(1-D)*trig(box(1)/5)[0]-1).lo>0)
        need(F(194,100)**2*F(3,7)<F(1614,1000))
        need(F(1614,1000)*F(24,100)>(F(69,100)-F(73,1000))**2)
        need(F(1197,1000)*3*max(1-amin,amax-1)<F(73,1000))
        need(6*amax/7<F(88,100))
    return count,P

def coefficients(n,D,v,verbose=False):
    out=[[],[]]
    need(0<D<1 and 0<=v<1)
    for b,e,T,w,c in rows(n):
        if n<9 or e!=0:cy=cycle(n,b,e,T,D)
        else:cy='mass'
        ct,P=angle_path(n,b,e,T,w,c,D,v)
        m2=(1-D)**2/n
        need(b*b*m2>v*v*(b*b+T*T))
        R=b*m2-v*upper(box(m2*(b*b+T*T)).sqrt())
        out[e].append((T,F(b),R,P))
        if verbose:print('support',n,b,e,'cycle',cy,'path',ct,'P',P,flush=True)
    return out
if __name__=='__main__':
    for n,(D,v) in CASES.items():
        coefficients(n,F(D,1000),F(v,1000),True)
    print('PASS cycle and path inequalities')
