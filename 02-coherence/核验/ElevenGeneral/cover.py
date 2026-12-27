"""Three-variable rational covering for uneven moduli and small exterior readouts."""
from angles import coefficients, CASES, F, need
from math import isqrt, ceil
from functools import lru_cache
import sys
def sqrt_up(z):
    p=10**8
    q=F(isqrt(p*p*z.numerator//z.denominator)+1,p)
    need(q*q>z)
    return q

@lru_cache(None)
def gap(u):
    delta=F(u,10000)
    def root(d):
        # larger root of 1/t+(d-1)^2/(d-t)=d+delta
        t=((2+delta)+sqrt_up((2+delta)**2-4*(1+delta/d)))/(2*(1+delta/d))
        need(1<t<d and 1/t+(d-1)**2/(d-t)>d+delta)
        return t
    t=root(10)
    det=t*((10-t)/9)**9
    lo,hi,p=0,10**6,10**6
    while hi-lo>1:
        m=(lo+hi)//2
        if m*m*(10*p-2*m)**8*det.denominator<det.numerator*8**8*p**10:lo=m
        else:hi=m
    h=F(lo,p)
    need(0<h<1 and h*h*((10-2*h)/8)**8<det)
    return root(8),h*h

def cover(n,D,v,rows):
    a,b=2-F(4,n),2+F(4,n)
    k=F(n*(11-n),11)
    m=(1-D)/sqrt_up(F(n))
    need(m>v)
    J=1/(m-v)**2
    k0=sqrt_up(1/k) if n<11 else None
    missing=F(77,n)*v*v
    work=[(F(0),F(ceil(J)) if n<11 else F(0),F(0),F(1),F(1),F(27,20))]
    results=[0]*4
    while work:
        C,H,u,w,r,R=work.pop()
        mid=(u+w)/2
        h=4*sum(mid**(2*i)/(2*i-1) for i in range(1,7))
        slope=8*sum(i*mid**(2*i-1)/(2*i-1) for i in range(1,7))
        U=[h+slope*(x-mid) for x in (u,w)]
        V=[b*cost-8*(2*mid*x-mid*mid) for x,cost in zip((u,w),U)]
        # V is the tangent to b*H0(u^2)-8*u^2, also convex.
        def sup(T,beta,z,P):
            s0=T*r-beta;s1=T*R-beta
            return (s0-v*v*max(0,s0),s1-v*v*max(0,s1),z-P*u,z-P*w)
        first,second=[[sup(*row) for row in block] for block in rows]
        if n==7:
            W=1-v*v-F(38,100)*v*H-F(88,100)*H*w
            if W>0:
                need(any(T>=F(2419,100) and beta==15 for T,beta,_,_ in rows[0]))
                x0=F(2419,100)
                z0=15*(1-D)**2/7-v*(1-D)*sqrt_up((225+x0*x0)/7)
                x=sup(x0,F(15),z0,F(73,1000))
                loss=F(1614,1000)*(H*w)**2/(4*W)
                first.append((x[0]-loss,x[1]-loss,x[2],x[3]))
        def bad_entropy(x):
            f=min(x[2]+U[0],x[3]+U[1])
            return max(11*r*r-x[0],11*R*R-x[1])-min(C*f,H*f)
        if min(map(bad_entropy,first))<0:
            results[0]+=1;continue
        if not second:
            need(any(z>P*P/16 and max(11*r*r-(T*r-beta)*(1-v*v),
                   11*R*R-(T*R-beta)*(1-v*v))<0 and T>beta
                   for T,beta,z,P in rows[0]),n,C,H,u,w,r,R)
            results[0]+=1;continue
        def dbound(x,y):
            f=min((b-a)*x[2]+a*y[2]+V[0],(b-a)*x[3]+a*y[3]+V[1])
            return (max((11*b-8)*r*r-(b-a)*x[0]-a*y[0],
                       (11*b-8)*R*R-(b-a)*x[1]-a*y[1])-min(C*f,H*f))/4
        delta=min(dbound(x,y) for x in first for y in second)
        if delta<0:
            results[1]+=1;continue
        c=H/k
        l=H*w*k0
        # Ordered Schur test, s=2. Use 1.155 as an upper bound on 2/sqrt(3).
        if l*l<=3 and 4*(1-c)-4*(c-F(1,8)+F(1155,1000)*l)>delta:
            results[2]+=1;continue
        if c<1 and delta<6:
            t,p=gap(ceil(delta*10000))
            if c*(1+l*l/p)*t<=1-missing:
                results[3]+=1;continue
        need(max(H-C,w-u,R-r)>F(1,10**6),'failed',n,C,H,u,w,r,R,delta)
        if H-C>=max(w-u,2*(R-r)):
            work.extend([(C,(C+H)/2,u,w,r,R),((C+H)/2,H,u,w,r,R)])
        elif w-u>=2*(R-r):
            work.extend([(C,H,u,mid,r,R),(C,H,mid,w,r,R)])
        else:
            work.extend([(C,H,u,w,r,(r+R)/2),(C,H,u,w,(r+R)/2,R)])
    print('certified n, radial tolerance, exterior norm:',n,D,v,'boxes',*results,flush=True)
if __name__=='__main__':
    need(F(1155,1000)**2>F(4,3) and (1-F(2,7))**2>F(1,2))
    for n in (list(map(int,sys.argv[1:])) or list(CASES)):
        D,v=[F(x,1000) for x in CASES[n]]
        rows=coefficients(n,D,v,True)
        cover(n,D,v,rows)
    print('PASS unequal amplitudes')
