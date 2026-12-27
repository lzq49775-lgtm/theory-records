from pathlib import Path
import sys
from fractions import Fraction as F
from functools import lru_cache
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent/"DominanceLower"))
from verify import S,Box,box,PI,trig,tangent,need
table={n:[box(int(x))/1000 for x in line.split()] for n,line in
       enumerate((ROOT/"table.txt").read_text(encoding="ascii").splitlines(),6)}
cap=box(37073)/1000
def sq(x):
    v=x*x
    return Box(max(v.lo,0),v.hi)
def pos(x):return Box(max(0,x.lo),max(0,x.hi))
def bisect(h):
    m=(h.lo+h.hi)//2
    need(h.lo<m<h.hi,h)
    return Box(h.lo,m),Box(m,h.hi)
@lru_cache(None)
def tr(k,n):
    a,b=trig((k%n)*PI/n)
    return (a,b) if k%(2*n)<n else (-a,-b)
@lru_cache(None)
def regular(n):
    l=2*tr(1,n)[0]/box(n).sqrt()
    y=box(30).sqrt()*l/2
    U,V=tangent(box(30),y/(1+y*y).sqrt(),box(0))
    return U,V,n*l*U,(n*l*U+n*sq(l)*V)/tr(2,n)[0]
@lru_cache(None)
def tangents(beta,gamma):
    return [tangent(box(beta),box(i)/1000,box(gamma))
            for i in [450,500,520,540,560,582,600,621,642,660,680,700,725,750,775,800]]
def angle(n,beta,T,cut=False,trace=False):
    eta=PI/n
    sn=tr(1,n)[0]
    denominator=sn*tr(2,n)[0]
    gamma=F(86,100)*(F(1,2)-F(1,n)) if trace else F(0)
    need(gamma<=F(36,100))
    supports=tangents(beta,gamma)
    work=[Box(eta.lo,(PI.hi+1)//2)]
    size=0
    while work:
        h=work.pop()
        s,c=trig(h)
        z=trig(h-eta)[0]
        m=pos(z*trig(2*eta-h)[0]/denominator)
        y=((1+m)*PI/h).sqrt()
        if any((u*y+2*v*s-box(T)*c).lo>0 for u,v in supports):
            size+=1
            continue
        if cut and n in table and c.lo>0:
            # t >= T0 + d*(P+ell*D) + 5*(v^2+Z^2)^2
            # P=p+a*w, D=a*m1; v^2+Z^2 <= P-D/s2
            t,d,ell,*_=table[n]
            U,V,_,_=regular(n)
            p=m/(1+m);a=1-p
            w=sq(z/sn);m1=s*z/sn
            b=w+ell*m1
            e=w-m1/tr(2,n)[0]
            zz=p+a*e
            B=U*(PI/h).sqrt()/c
            F0=B/a.sqrt()
            aa=3*F0/(8*sq(a))-5*sq(1-e)
            bb=F0/(2*a)-d*(1-b)-10*zz*(1-e)
            cc=F0+2*V*s/c-t-d*(p+a*b)-5*sq(zz)
            if aa.lo>0 and cc.lo>0 and (4*aa*cc-sq(pos(-bb))).lo>0:
                size+=1
                continue
        need(h.hi-h.lo>10**10,n,beta,T,h)
        work.extend(bisect(h))
    return size
def spectral():
    g,t,h=F(95,100),F(4075,1000),F(1413,10000)
    need(1/t+81/(10-t)>10+F(372,100)/g)
    need(t*((10-t)/9)**9>h*h*((10-2*h)/8)**8)
    need(g/t>F(233,1000) and (g*h)**2>F(18,1000))
    need(F(271,1000)**2*(38**2+30**2)<8*30)
    need(F(36080,1000)-18*F(271,1000)**2>11*F(290,100))
    need(sorted(table)==[6,7,8])
    need(11*F(135,100)+30/F(135,100)<F(37073,1000))
    need(11*F(155,100)+42/F(155,100)<F(442,10))
    for a,b,beta,T in [(135,145,22,2646),(145,155,F(55,2),3024)]:
        for rho in [F(a,100),F(b,100)]:
            need((11-2*F(86,100))*rho*rho+beta-T*rho/100<F(372,100)*F(86,100))
        print("trace",a,b,[angle(n,beta,F(T,100),trace=True) for n in range(3,12)],flush=True)
    print("high",[angle(n,42,F(442,10)) for n in range(3,12)],flush=True)
    print("localization",[angle(n,30,F(37073,1000),cut=True) for n in range(3,12)],flush=True)
if __name__=="__main__": spectral()
def matrices(n):
    T,d,l,wr,C,A,mv,q,s=table[n]
    r=1/box(n).sqrt()
    U,V,L,t0=regular(n)
    sn,cs=tr(1,n);s2,c2=tr(2,n)
    tau=box(n-1)/(2*n)
    K=range(2,n)
    W={k:sq(tr(k-1,n)[0]/sn)+l*tr(k-1,n)[0]*tr(k,n)[0]/sn for k in K}
    need((t0-T).lo>0 and (s-s2).lo>0 and T.lo>=36080*S//1000 and mv.hi<0 and q.lo>=0)
    need(min((w-wr).lo for w in W.values())>0 and wr.lo>0 and d.lo>0)
    need((sq(C)-sum(r*r/W[k] for k in K)).lo>0 and C.lo>0 and A.lo>0)
    need((T+d*sq(box(27)/100)-cap).lo>0 and (1-sq(box(94)/100)-(cap-T)/d*max(box(1),1/wr,key=lambda h:h.hi)).lo>0)
    for t in (T,cap):
        for c in (box(94)/100,box(1)):
            grad=U+4*V*r*sn*c
            X,Y=grad*sn-t*r*c*s2,grad*cs-t*r*c*c2
            pp={k:r*(X*tr(k-1,n)[1]/tr(k-1,n)[0]+Y) for k in K}
            need((sq(A)-sum(sq(pp[k])/W[k] for k in K)).lo>0,n,t,c)
        mk={k:t*(tr(2*k,n)[0]-s2)-4*V*(sq(tr(k,n)[0])-sq(sn))+L/(box(194)/100)
            for k in range(2,n+1)}
        need((mv-mk[n]).lo>0,n,t)
        Q={}
        for k in K:
            for h in K:
                tot=box(0)
                for i in range(n):
                    coeff=box(n-1-2*i)/(2*n*n)
                    sinpart=(tr(2*(h-k)*i,n)[0]+tr(2*(h-k)*(i+1),n)[0]
                        -tr(2*((h-k)*i+h),n)[0]-tr(2*((h-k)*i-k),n)[0])
                    cospart=tr(2*((h-k)*i+h),n)[1]-tr(2*((h-k)*i-k),n)[1]
                    tot+=coeff*(V*sinpart+t*cospart/2)
                Q[k,h]=tot
        # q*W-tau*diag(mk)-Q on all frequencies 2,...,n-1.
        rows=[(phase,k) for phase in (0,1) for k in K]
        mat=[[q*W[k]-tau*mk[k] if (ph,k)==(ph2,h) else
              (box(0) if ph==ph2 else (1-2*ph)*Q[k,h]) for ph2,h in rows]
             for ph,k in rows]
        while mat:
            need(mat[0][0].lo>0,n,t,mat[0][0])
            mat=[[mat[i][j]-mat[i][0]*mat[0][j]/mat[0][0] for j in range(1,len(mat))]
                 for i in range(1,len(mat))]
    print("Full residual Fourier matrix PASS",n)
if __name__=="__main__":
    for n in table:matrices(n)
    from verify import atanh
    for r0,c0 in [(F(1),F(4,5)),(F(29,20),F(1,100))]:
        sn,cs=tr(1,7)
        R=box(r0)
        y=14*atanh(R*sn/cs/(1-box(c0)/7))/(11*R*tr(2,7)[0])
        need(y.hi<S)
        print("7+4 example: rho",r0,"C",c0,"gap ratio",11*c0/28,
              "Y in 1e-9 units",y.lo*10**9//S,y.hi*10**9//S+1)
    print("PASS high coherence and boundary examples")
