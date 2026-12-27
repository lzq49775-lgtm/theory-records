"""Angular and cut certificates for an eigenfunction whose nonzero moduli are equal."""
import math
from fractions import Fraction as F
from functools import lru_cache
from constants import ROOT, box, S, PI, trig, need, Box, sq, pos, bisect
from verify import atanh
def rows():
    for line in (ROOT/'circle.txt').read_text(encoding='ascii').splitlines():
        n,b,g,*rest=map(int,line.split())
        T,w,c,M,d=[F(i,1000) for i in rest]
        need(5<=n<=10 and g in (0,1) and min(b,T,w,c,M,d)>0 and n*w<3)
        yield n,b,g,T,w,c,M,d
def path(n,b,g,T,w,c,M,d):
    """Upper bound the negative cost of every open path."""
    best=0
    for m in range(1,n):
        L=trig(box(w)*(m+1))[0]/trig(box(w))[0]
        W=sum(min(i,m+1-i)**2 for i in range(1,m+1))
        cand=m*box(M)-box(c)*sq(pos(L-(n-1-m)))/(4*W)
        best=max(best,cand.hi)
    return F((best*10000+S-1)//S,10000)
@lru_cache(None)
def lower(n,b,g,j):
    """Tangent A sin(t)+B to H composed with chord length."""
    x=box(j)/1000000
    D=1/(1-sq(x))-g
    y=x/(1+(1-sq(x)).sqrt())
    return 4*(D*b/n).sqrt(),2*(2*atanh(y)-g*x-x*D)
def angle(n,b,g,T,w,c,M,d):
    w,c,M,d,T=[box(x) for x in (w,c,M,d,T)]
    eta=PI/n
    work=[Box(0,(PI.hi+1)//2)]
    total=0
    while work:
        z=work.pop()
        t=Box((z.lo+z.hi)//2,(z.lo+z.hi)//2)
        width=Box(0,1+(z.hi-z.lo)//2)
        # Guess x with a float. The exact interval tangent below accepts or rejects it.
        h=b*math.sin(t.lo/S)**2/n
        x=math.sqrt(2*h/(1-g+h+math.sqrt((1-g+h)**2+4*h*g)))
        a,b0=lower(n,b,g,max(1,min(999999,round(x*1000000))))
        s,k=trig(t)
        s2=2*s*k
        k2=sq(k)-sq(s)
        def bound(sign,D,E):
            # H(l) + sign*T*sin(2t)/n - D*t + E
            center=a*s+b0+sign*T*s2/n-D*t+E
            slope=a*k+sign*2*T*k2/n-D
            return (center-(sq(slope).sqrt()*width)-(a+4*T/n)*sq(width)/2).lo
        tang=bound(-1,d,d*eta)
        quadratic=bound(-1,box(0),M-c*sq(pos(z-w)))
        rev=(z.hi <= (6*b/(sq(PI)*T)).lo or bound(1,0,-(n-1)*M)>0 or bound(1,2*T/n,0)>0)
        if tang>0 and quadratic>0 and rev:
            total+=1
        else:
            need(z.hi-z.lo>S//10**10,n,b,g,z,tang,quadratic,rev)
            work.extend(bisect(z))
    return total
if __name__=='__main__':
    for row in rows():
        print(*row[:3],angle(*row),path(*row),flush=True)

@lru_cache(None)
def gap(D):
    # D integer in units of 1e-3. Inverse compression is evaluated in dimension 8.
    scale=10**5
    lo,hi=scale,8*scale-1
    while hi-lo>1:
        m=(hi+lo)//2
        if 1000*scale*(8*scale-m+49*m) > (8000+D)*m*(8*scale-m):
            hi=m
        else:lo=m
    t=F(hi,scale)
    need(1<t<8 and 1/t+49/(8-t)>8+F(D,1000),D,t)
    det=t*((8-t)/7)**7
    lo,hi=0,scale
    while hi-lo>1:
        h=(lo+hi)//2
        if h*h*(8*scale-2*h)**6*det.denominator < det.numerator*scale**8*6**6:
            lo=h
        else:hi=h
    h=F(lo,scale)
    need(0<h<1 and h*h*((8-2*h)/6)**6<det)
    return t,h
def cover(n):
    lines=[[] for _ in range(2)]
    for row in rows():
        k,b,g,T,*_=row
        if k==n:lines[g].append((T,F(b),path(*row)))
    a,b=2-F(4,n),2+F(4,n)
    k=F(n*(11-n),11)
    work=[(F(0),F(n),F(0),F(1),F(1),F(135,100))]
    cnt=[0,0]
    while work:
        C,H,u,w,r,R=work.pop()
        u2=u*u
        h=4*sum(u2**i/(2*i-1) for i in range(1,7))
        # Lower envelopes at the endpoints cannot be convexified across
        # different supports. Use a single support for the entire box.
        def pair(T0,B0,P0,T1,B1,P1):
            z0,z1=B0/n-P0*w,B1/n-P1*w
            d=a*z1+(b-a)*z0+(b-2)*h
            return (a*B1+(b-a)*B0-min(C*d,H*d)+max(
                 (11*b-8)*p*p-(a*T1+(b-a)*T0)*p for p in (r,R)))/4
        out=min(beta+max(11*p*p-T*p for p in (r,R))-
                min(C*(beta/n-P*w+h),H*(beta/n-P*w+h))
                for T,beta,P in lines[0])
        if out<0:
            cnt[0]+=1
            continue
        D=min(pair(*i,*j) for i in lines[0] for j in lines[1])
        if D<0:
            cnt[0]+=1
            continue
        if D<5:
            idx=math.ceil(1000*D)
            t,m=gap(idx)
            if H*(1+H*H*w*w/(k*m*m))<=k/t:
                cnt[1]+=1
                continue
        need(max(H-C,w-u,R-r)>F(1,10**7),n,C,H,u,w,r,R,D,out)
        if H-C>=max(w-u,2*(R-r)):
            work.extend([(C,(C+H)/2,u,w,r,R),((C+H)/2,H,u,w,r,R)])
        elif w-u>=2*(R-r):
            work.extend([(C,H,u,(u+w)/2,r,R),(C,H,(u+w)/2,w,r,R)])
        else:
            work.extend([(C,H,u,w,r,(r+R)/2),(C,H,u,w,(r+R)/2,R)])
    print("circle",n,*cnt,flush=True)
if __name__=='__main__':
    for n in range(5,11):cover(n)
    print("PASS circle and zero, arbitrary phases")
