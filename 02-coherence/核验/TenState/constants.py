"""Exact interval checks for the minimising readout cycle. Python >= 3.10."""
from pathlib import Path
import sys

from fractions import Fraction as Q0
from functools import lru_cache
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent/"DominanceLower"))
from verify import S,Box,box,PI,trig,tangent,need
table={n:[box(int(x))/1000 for x in line.split()] for n,line in
       enumerate((ROOT/"table.txt").read_text(encoding="ascii").splitlines(),5)}
ell={5:10940,6:875,7:-6505,8:-12496}
def sq(x):
    s=x*x
    return Box(max(0,s.lo),s.hi)
def part(t):
    return Box(max(0,t.lo),max(0,t.hi))
def split(x):
    mid=(x.lo+x.hi)//2
    need(x.hi-mid>=1 and mid-x.lo>=1,x)
    return Box(x.lo,mid),Box(mid,x.hi)
@lru_cache(None)
def tr(j,n):
    j=j%(2*n)
    a,b=trig(PI*(j%n)/n)
    return (a,b) if j<n else (-a,-b)
def support(x):
    return tangent(box(14),x,box(0))
@lru_cache(None)
def regular(n):
    s,c=tr(1,n)
    L=2*s/box(n).sqrt()
    y=box(14).sqrt()*L/2
    U,V=support(y/(1+y*y).sqrt())
    return U,V,n*L*U,(n*L*U+4*s*s*V)/(2*s*c)
def triangle_cert(n,h):
    # G >= B/sqrt(1-p)+W, H=(1-p)*hh. Check G>=T+d(P+ell H)+5(P-H/s2)^2.
    eta=PI/n
    s,c=trig(h)
    U,V,L,G=regular(n)
    T,d=table[n][:2]
    B=U*(PI/h).sqrt()/c
    W=2*V*s/c
    hh=s*trig(h-eta)[0]/tr(1,n)[0]
    e=box(ell[n])/10000
    # Taylor lower polynomial for 1/sqrt(1-p) at the left endpoint.
    w=sq(trig(h-eta)[0]/tr(1,n)[0])
    g=w+e*hh
    z=w-hh/tr(2,n)[0]

    m=part(trig(h-eta)[0]*trig(2*eta-h)[0]/(tr(1,n)[0]*tr(2,n)[0]))
    p=m/(1+m)
    y=(1-p).sqrt()
    zz=p+z*(1-p)
    a=3*B/(8*sq(1-p)*y)-5*sq(1-z)
    b=B/(2*(1-p)*y)-d*(1-g)-10*zz*(1-z)
    c=B/y+W-T-d*(p+g*(1-p))-5*sq(zz)
    return a.lo>0 and c.lo>0 and (4*a*c-sq(part(-b))).lo>0
def geometry(n):
    eta=PI/n
    sn,cs=trig(eta)
    den=sn*tr(2,n)[0]
    UV=[support(box(i)/100) for i in [38,45,51,55,59,62,66,70,74,78,80]]
    if n in table: UV.append(regular(n)[:2])
    work=[Box(eta.lo,(PI.hi+1)//2)]
    passes=0
    while work:
        h=work.pop()
        si,co=trig(h)
        s1=trig(h-eta)[0]
        s2=trig(2*eta-h)[0]
        d=part(s1*s2/den)
        z=((PI/h)*(1+d)).sqrt()
        if max((u*z+2*v*si-24*co).lo for u,v in UV)>0:
            passes+=1
            continue
        # An n=10 cycle near the second harmonic would have too much perimeter.
        if n==10 and h.lo>55*S//100 and h.hi<67*S//100:
            minw=min(sq(trig(j*eta-h)[0]).lo for j in range(1,11) if j!=2)
            need(minw>0)
            amin=max(sq(u*(PI/h).sqrt()/(24*co-2*v*si)).lo for u,v in UV)
            ck2=part(1-sq(si)*(1-Box(amin,amin))/Box(minw,minw))
            length=2*box(n).sqrt()*tr(2,n)[0]*ck2.sqrt()
            if max((u*length+4*v*sq(si)-48*si*co).lo for u,v in UV)>0:
                passes+=1
                continue
        if n in table and co.lo>0 and triangle_cert(n,h):
            passes+=1
            continue
        need(h.hi-h.lo>10**8,n,h)
        work.extend(split(h))
    print("angle cover",n,passes)




def fourier(n):
    T,d,w,wr,C,p2,A,m2,mv,q,j,s=table[n]
    r=1/box(n).sqrt()
    sn,cs=tr(1,n)
    s2,c2=tr(2,n)
    tau=box(n-1)/(2*n)
    U,V,L,G=regular(n)
    need((G-T).lo>0 and (s-s2).lo>0 and (s2-s+box(1)/1000).lo>0)
    K=range(2,n)
    H=range(3,n)
    W={}
    for k in K:
        a=sq(tr(k-1,n)[0]/sn)
        h=tr(k-1,n)[0]*tr(k,n)[0]/sn
        W[k]=a+box(ell[n])/10000*h
        need(W[k].lo>0)
        if k==2:
            need((W[k]-w).lo>0)
        else:
            need((W[k]-wr).lo>0)
    need((C*C-sum(r*r/W[k] for k in H)).lo>0)
    # Linear and quadratic coefficients. Endpoints suffice by convexity.
    for t in (T,box(24)):
        for c in (box(9)/10,box(1)):
            grad=U+4*V*r*sn*c
            X,Y=grad*sn-t*r*c*s2,grad*cs-t*r*c*c2
            pp={k:r*(X*tr(k-1,n)[1]/tr(k-1,n)[0]+Y) for k in K}
            need((sq(p2)-sq(pp[2])).lo>0 and
                 (sq(A)-sum(sq(pp[k])/W[k] for k in H)).lo>0,n,t,c,pp)
        mk={k:t*(tr(2*k,n)[0]-s2)-4*V*(sq(tr(k,n)[0])-sq(sn))+L/(box(19)/10)
            for k in range(2,n+1)}
        need((mv-mk[n]).lo>0 and (m2-mk[2]).lo>0)
        # The Hermitian matrix Q has zero real part. Its imaginary entries
        # are accumulated by expanding e_j and e_(j+1) in Fourier coordinates.
        Q={}
        for k in K:
            for l in K:
                tot=box(0)
                for i in range(n):
                    coeff=box(n-1-2*i)/(2*n*n)
                    # V*(e_j-e_(j+1))^* (e_j-e_(j+1))
                    sinpart=(tr(2*(l-k)*i,n)[0]+tr(2*(l-k)*(i+1),n)[0]
                        -tr(2*((l-k)*i+l),n)[0]-tr(2*((l-k)*i-k),n)[0])
                    cospart=tr(2*((l-k)*i+l),n)[1]-tr(2*((l-k)*i-k),n)[1]
                    tot+=coeff*(V*sinpart+t*cospart/2)
                Q[k,l]=tot
        need((j*j-4*sum(sq(Q[2,k])/W[k] for k in H)).lo>0)
        # Real block representation of q*W - tau*diag(mk) - Q.
        rows=[(phase,k) for phase in (0,1) for k in H]
        mat=[[q*W[k]-tau*mk[k] if (ph,k)==(ph2,l) else
              (box(0) if ph==ph2 else (1-2*ph)*Q[k,l]) for ph2,l in rows]
             for ph,k in rows]
        while mat:
            need(mat[0][0].lo>0,n,t,mat[0][0])
            mat=[[mat[i][j]-mat[i][0]*mat[0][j]/mat[0][0] for j in range(1,len(mat))]
                 for i in range(1,len(mat))]
    if n==7:
        # Bound every length. Then dominate the two-by-two transverse
        # Gram matrix by diag(g/2.1,g/0.85) on both sides of the origin.
        bound=2*r*(sn+((24-T)/d*sum(sq(tr(k,n)[0])/W[k] for k in K)).sqrt())
        need(bound.hi<625*S//1000)
        g=U*n*sq(s2)/(box(125)/100)
        mm=g/(box(21)/10)
        nn=g/(box(85)/100)
        mn=box(0)
        for i in range(1,n):
            x,y=tr(2*i+1,n)
            x,y=x-sn,y-cs
            mm-=sq(x)*n/i
            nn-=sq(y)*n/i
            mn+=x*y*n/i
        need(mm.lo>0 and nn.lo>0 and (mm*nn-sq(mn)).lo>0)
        print("transverse Gram check",n)
    # Initial box: x,z,R,v do not reach its upper faces.
    for bound,e in [
                    (305,d*305**2/10**6+5*box(305**4)/10**12),
                    (250,d*250**2/10**6*(1+box(n)/(10-n))),
                    (330,d*330**2/10**6),
                    (430,d*w*430**2/10**6)]:
        need((T+e-24).lo>0,n,bound,e)
    print("Fourier and Hermitian checks",n)

def extension():
    # d=(a-mu)/length. Check H(length)/length - 24*area/length >= D(mu)*d.
    # length cannot exceed sqrt(2). Nonpositive D candidates need only the elementary |area| <= mu * length.
    # Exact integers, scale B, with the right-hand side of the squared inequality kept unrounded.
    B=10**6
    UV=[(u.lo*B//S,v.lo*B//S) for u,v in [support(box(x)/100) for x in range(1,81,4)]]
    work=[(0,305000,0,B,0,1414214)]
    count=0
    while work:
        m,M,d,D,l,L=work.pop()
        Dsup=max(0,7200000-7*m-48*m*m//B)
        a=max(u*B+v*l for u,v in UV)-Dsup*D
        # area^2/L^2=(1-d^2)*((2mu+d L)^2-L^2)/4
        rhs=(B*B-d*d)*max(0,(2*M*B+D*L)**2-(l*B)**2)
        if a>0 and (a*B)**2>144*rhs:
            count+=1
            continue
        i=max(range(3),key=lambda j:[5*(M-m),D-d,L-l][j])
        lo=[m,d,l][i];hi=[M,D,L][i]
        need(hi-lo>1,m,M,d,D,l,L)
        a=[m,M,d,D,l,L];b=a.copy()
        a[2*i+1]=b[2*i]=(lo+hi)//2
        work.extend([a,b])
    print("extension cover",count)
if __name__=="__main__":
    need(sorted(table)==[5,6,7,8])
    t,h=Q0(293,100),Q0(299,1000)
    need(1/t+64/(9-t)>9+Q0(188,100))
    need(t*((9-t)/8)**8>h*h*((9-2*h)/7)**7)
    need(1/t>Q0(341,1000) and h*h>Q0(89,1000))
    need(Q0(23073,1000)-5*Q0(305,1000)**2>Q0(226,10))
    need((24*Q0(305,1000))**2<56)
    need(Q0(306,1000)**2*(24**2+196)<8*14)
    for row in table.values():
        need(row[0].lo>=23073*S//1000 and row[1].lo>0 and row[2].lo>0)
        need(row[3].lo>0 and row[4].lo>0 and row[5].lo>0 and row[6].lo>0)
        need(row[8].hi<0 and row[10].lo>0)
    for n in range(3,11):geometry(n)
    for n in table:fourier(n)
    extension()
    print("PASS geometry, Fourier and extension")
