"""Proof checker for the Fourier and cut matrices. Requires python-flint."""
import json
from pathlib import Path
from functools import lru_cache
from flint import arb_mat as M, acb_mat as Z, acb as C, arb as A, ctx
from geometry import PI,checkrow,tab,raw,constants,cap,rhos,B,require
from fractions import Fraction as F
ctx.prec=384
DIM=19
def floor_at(rho):return A(336)/1000-A(18)/100*(rho-A(5)/4)
LB=A(899)/1000
def aa(x):return A(x.numerator)/x.denominator
def grid(r):
    # Upper envelope of the supporting lines of the polynomial cost.
    slopes=[];intercepts=[]
    for j in range(r+1):
        u=F(j,r)
        slopes.append(sum(8*i*u**(2*i-1)/(2*i-1) for i in range(1,5)))
        intercepts.append(-4*sum(u**(2*i) for i in range(1,5)))
    xs=[F(0)]+[(intercepts[i]-intercepts[i+1])/(slopes[i+1]-slopes[i]) for i in range(r)]+[F(1)]
    for i,x in enumerate(xs):
        if i:require(x>xs[i-1])
        yield aa(x),aa(max(m*x+h for m,h in zip(slopes,intercepts)))
def basis(i):
    return Z([[int(j==i) for j in range(DIM)]])
def prod(x,y):
    H=x.conjugate().transpose()*y
    return (H+H.transpose())/2
def norm(x):return prod(x,x).real
def total(v):return sum(v,M(DIM,DIM))
def rot(h):return C(h.cos(),h.sin())
@lru_cache(None)
def setup(n,low,length):
    e=PI/n; r=A(n).sqrt()
    T,d,ell,cm,width=tab[n]
    cm,width=A(low)/1000,A(length)/1000
    h=basis(0)
    pairs=[basis(j)+C(0,1)*basis(j+1) for j in range(1,DIM,2)]
    outside=pairs[n-2:]
    z0=-sum(outside,Z(1,DIM))/r
    coeff=[z0,h]+pairs[:n-2]
    y=[sum((coeff[k]*rot(2*k*j*e) for k in range(n)),Z(1,DIM))/r for j in range(n)]
    delta=[y[(i+1)%n]-y[i] for i in range(n)]
    edge=[delta[i]*rot(-(2*i+1)*e)*C(0,-1) for i in range(n)]
    v=total(norm(q) for q in outside)
    mass=v+total(norm(q) for q in coeff)
    W=[(((k-1)*e).sin()/e.sin())**2+ell*(k*e).sin()*((k-1)*e).sin()/e.sin() for k in range(2,n)]
    P=v+norm(z0)+total(W[i]*norm(a) for i,a in enumerate(coeff[2:]))
    l,U,V=constants(n)
    L=n*l*U
    local=[V*norm(dx)+U/(2*width)*norm(Z(f.imag)) for dx,f in zip(delta,edge)]
    area=[prod(y[i],y[(i+1)%n]).imag for i in range(n)]
    linear=[U*prod(h,f-l*h).real for f in edge]
    # single-start potential, with the mean subtracted
    def weight(xs):return total((n-1-2*i)*q/(2*n) for i,q in enumerate(xs))
    D0=total(local)+L*(norm(h)+cm/(1+cm)*(mass-norm(h)))
    DA=total(area)
    return h,z0,coeff[2],y[0],outside[0],outside[1],v,mass,P,D0,DA,weight(local),weight(area),weight(linear)
def pd(M0,*key):
    # Symmetric matrix by construction. The true characteristic polynomial
    # of -M0 has only real roots. Positive coefficients exclude all x>=0.
    poly=(-M0).charpoly()
    require(poly.degree()==DIM and len(list(poly))==DIM+1 and all(x>0 for x in poly),'nonpositive or undecided',key)
def verify(row):
    data,ints=row
    require(all(type(i)==int for i in data+ints))
    n,vl,vh,ml,mh,tl,th,aug,r,low,length=data
    checkrow(n,th,low,length)
    require(0<low<1000 and length>0)
    require(aug in [0,1] and n in tab and 0<=vl<vh<=320 and 0<=ml<=mh<=vh and (aug or ml==0) and raw[n][0]<=tl<th<=32150 and 2<=r<=100)
    a,b,m,g,t0,t1=[A(i)/1000 for i in data[1:7]]
    T,d,ell,cm,width=tab[n]
    cm,width=A(low)/1000,A(length)/1000
    L,U,V=constants(n)
    k=A((n+aug)*(11-n-aug))/11
    f,z0,z2,z,w,o,v,N,P,D0,DA,PL,PA,PX=setup(n,low,length)
    it=iter(A(i)/10**8 for i in ints)
    lam,eta,p,q,s,j,dn,dp=[next(it) for _ in range(8)]
    require(lam>(cap+eta)**2*(b*b-m*m)/8 and eta+T>0)
    vv=v-aug*norm(o)
    cov=A(n).sqrt()*z0+aug*o
    count=0
    for typ in ([1,2,3] if aug else [0]):
        u=z if typ<=1 else o
        W=prod(u,w)
        for sign in (-1,1):
            shift=C(p,sign*q)*z0+C(s,sign*j)*z2.conjugate()
            for active in (0,1):
                for x,cost in grid(r):

                    weights=[next(it) for _ in range(5+3*aug)]
                    require(all(wt>=0 for wt in weights))
                    if typ==3:
                        theta=C(next(it),next(it))
                        require(abs(theta)<1)
                    val=B*norm(u)+lam*norm(w)-((B+lam)+sign*x*(B-lam))*W.real
                    val+=(cost+sign*x*(dp if active else dn))*N
                    val-=2*prod(shift,(1-sign*x)*u-(1+sign*x)*w).real
                    extra=[v-b*b*N,a*a*N-v,norm(w)-g*g*N]
                    if aug:extra+=[norm(w)-norm(o),m*m*N-norm(o),norm(o)-g*g*N]
                    val+=total(y*mat for y,mat in zip(weights[2:],extra))
                    for t in (t0,t1):
                        D=D0-t*DA
                        H=val+(sign*eta-(2*t+eta)*x)*W.imag
                        H+=weights[0]*(d*P-(t-T)*N)+weights[1]*D
                        for c in ([cm,A(1)] if typ!=2 and x>0 else [A(1)]):
                            part=H
                            if typ!=2:
                                pot=PL-t*PA+PX/c-D*(n-1)/(2*n)
                                if typ==3:
                                    pot+=t*prod(z,o).imag-V*norm(z-o)-U*prod(theta*f,z-o).real/c
                                part=part-2*x*pot
                            for rho in (rhos if active else [rhos[0]]):
                                alpha=active*(1/k+LB*x/k.sqrt())/floor_at(rho)
                                RHS=(11*rho*rho+B-t*rho)*N-(B-lam+eta*rho)*vv
                                RHS-=2*prod(shift,C(1,-sign*rho)*cov).real
                                pd(part-alpha*RHS,data,typ,sign,active,x,c,rho,t)
                                count+=1
    require(next(it,None) is None)
    return count
def coverage(data):
    require(len(data)>0)
    for n in tab:
        boxes=[r[0] for r in data if r[0][0]==n]
        def segments(i,j,L,U):
            cut=sorted({L,U}|{b[q] for b in boxes for q in (i,j) if L<b[q]<U})
            return zip(cut,cut[1:])
        for x,y in segments(1,2,0,320):
            for t,u in segments(5,6,raw[n][0],32150):
                for p,q in segments(3,4,0,y):
                    require(any(l<=x and y<=h and g<=t and u<=k and a<=p and min(q,h)<=b
                           for _,l,h,a,b,g,k,_,_,_,_ in boxes),'uncovered',n,x,y,p,q,t,u)
def run():
    data=json.loads(Path(__file__).with_name('matrices.json').read_text())
    coverage(data);count=0
    for r in data:
        m=verify(r)
        print(*r[0],m,flush=True)
        count+=m
    print('PASS continuous cover,',len(data),'boxes,',count,'positive matrices at',ctx.prec,'bits')
if __name__=='__main__':run()



