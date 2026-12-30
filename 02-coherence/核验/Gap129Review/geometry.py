"""Independent checks via Bernstein polynomials and real Fourier polarization."""
import sys
from functools import lru_cache
from itertools import product
from math import comb
from pathlib import Path
from fractions import Fraction as F
ROOT=Path(__file__).resolve().parent
SRC=ROOT.parent/'ElevenGap'
sys.path.insert(0,str(ROOT.parent/'ElevenReview'))
from bounds import iv, q, sin, cos, pi, sn, cs, S, I, uv, bernstein5, check, positive

cap=q(3357,100)
table={
    6:(32620,12390,680,1588,960,-10500),
    7:(32384,13375,-213,833,945,-10160),
    8:(32810,14310,-915,352,921,-9700)
}
def data():
    rows=iter([list(map(int,line.split())) for line in
              (SRC/'params.txt').read_text(encoding='ascii').splitlines()])
    result={}
    for n in table:
        head=next(rows)
        check(len(head)==9 and head[:7]==[n,*table[n]])
        tail=[next(rows) for j in range(n)]
        check(all(len(row)==9 and row[0]==i for i,row in enumerate(tail)))
        result[n]=(head,tail)
    check(next(rows,None) is None)
    return result

def scalars():
    a,b,C=F('1.29'),F('1.35'),F('33.57')
    for x in (a,b):
        check(11*x+25/x<C)
        check((8*x*x+F('12.2')-F('16.046')*x)*2/3<F('3.413'))
    check((10+3+F(9,4)-2*a*a)*11<F(23,2)**2)
    check(8-160/(37*a*a)>0 and (8-160/(37*a*a))**2>27)
    check(4*F(1,8)*F(2,21)>F(2,15)**2)
    v=F('.301')
    check(F('32.384')-15*v*v>11*(a+b))
    check((625+C*C)*v*v<200 and (C+8)**2*v*v<200)
    check(F('32.384')+F('13.375')*(10/C)**2>C)
    check(F('.1428')<F(2**38//7,2**38))
    check(F('.3')**2*4<7*F('.23')**2)
    print('PASS scalar inequalities')

@lru_cache(None)
def regular(n):
    y=5*sn(1,n)/iv(n).sqrt()
    return uv(y/(1+y.sq()).sqrt(),25)

def localize(n,s,c,b,k,m):
    # t minus T+d(P+ell D)+5(P-D/s_1)^2, multiplied by sqrt(a)*cos(h).
    # The parameter is sqrt(a*(1+m)) in [0,1].
    U,V=regular(n)
    T,d,ell=(q(x,1000) for x in table[n][:3])
    D=1/(1+m).sqrt()
    w=(k/sn(1,n)).sq()
    f=s*k/sn(1,n)
    A=1-w-ell*f
    B=1-w+f/sn(2,n)
    c0=U*b
    c1=D*(2*V*s-(T+d+5)*c)
    c3=D*D.sq()*c*(d*A+10*B)
    c5=-5*D*D.sq().sq()*c*B.sq()
    return bernstein5([10*c0.a+2*i*c1.a+comb(i,3)*c3.a+10*comb(i,5)*c5.a
                       for i in range(6)])

def angles(n,trace):
    eta=pi/n
    gamma=F(3,2)*(F(1,2)-F(1,n)) if trace else F(0)
    check(0<=gamma<=F(5,8))
    weights=[uv(q(j,1000),F('12.2') if trace else 25,gamma)
             for j in range(315,826,10)]
    target=q(16046,1000) if trace else cap
    count=[0,0,0]
    jobs=[(eta.a,(pi/2).b)]
    while jobs:
        l,r=jobs.pop()
        h=I(l,r)
        s,c,k=sin(h),cos(h),sin(h-eta)
        m=(k*sin(2*eta-h)/(sn(1,n)*sn(2,n))).pos()
        b=(pi/h).sqrt()
        if not trace and n in table and c.a>0 and localize(n,s,c,b,k,m):
            count[1]+=1
            continue
        Y=b*(1+m).sqrt()
        if any((U*Y+2*V*s-target*c).a>0 for U,V in weights):
            count[0]+=1
            continue
        if n==11 and not trace and (3*eta-h).a>=0 and (h-eta).a>=0:
            gap=min(k.sq().a,sin(3*eta-h).sq().a)
            if gap>0:
                low=max([0]+[(U*b/(target*c-2*V*s)).sq().a
                             for U,V in weights if (target*c-2*V*s).a>0])
                if low>S:
                    count[2]+=1
                    continue
                L=2*iv(n).sqrt()*sn(2,n)*(1-s.sq()*I(S-low,S-low)/I(gap,gap)).pos().sqrt()
                if any((U*L-(2*target*s*c-4*V*s.sq()).pos()).a>0 for U,V in weights):
                    count[2]+=1
                    continue
        check(r-l>2**13,n,h,trace)
        mid=(r+l)//2
        jobs.extend(((l,mid),(mid,r)))
    return count

def pd(mat):
    # Real symmetric midpoint less the row sums of the interval radii.
    # Test the integer lower matrix via fraction-free leading minors.
    a=[]
    for i,row in enumerate(mat):
        b=[]
        e=0
        for j,x in enumerate(row):
            y=mat[j][i]
            l,h=max(x.a,y.a),min(x.b,y.b)
            check(l<=h)
            e+=h-l
            b.append(h+l)
        b[i]-=e
        a.append(b)
    prev=1
    while a:
        pivot=a[0][0]
        check(pivot>0,'nonpositive principal minor')
        def quotient(i,j):
            z,rem=divmod(a[i][j]*pivot-a[0][j]*a[i][0],prev)
            check(rem==0)
            return z
        ran=range(1,len(a))
        a=[[quotient(i,j) for j in ran] for i in ran]
        prev=pivot

def sub(a,b):return a[0]-b[0],a[1]-b[1]
def dot(a,b):return a[0]*b[0]+a[1]*b[1]
def cross(a,b):return a[0]*b[1]-a[1]*b[0]

def forms(n,head,tail):
    T,d,ell,w,cm,mv=(q(x,1000) for x in head[1:7])
    C,sp=(q(x,100000) for x in head[7:])
    r=1/iv(n).sqrt()
    U,V=regular(n)
    h,s=sn(1,n),sn(2,n)
    L=2*n*r*h*U
    positive(d,w,C,-mv,sp-s,L+4*h.sq()*V-T*s,T+d*q(3,10).sq()-cap)
    for mult in [1,1/w]:
        positive(1-cm.sq()-(cap-T)*mult/d)
    K=range(2,n)
    W={k:(sn(k-1,n)/h).sq()+ell*sn(k,n)*sn(k-1,n)/h for k in K}
    positive(*(W[k]-w for k in K),C-sum(r.sq()/W[k] for k in K))
    width=q({6:626,7:601,8:529}[n],1000)
    edge=2*r*(h+((cap-T)/d*sum(sn(k,n).sq()/W[k] for k in K)).sqrt())
    positive(width-edge)
    if n==7:
        radius2=(cap-T)/d-q(1428,10000).sq()
        edge=2*r*(h+(radius2*sum(sn(k,n).sq()/W[k] for k in K)).sqrt())
        positive(q(57,100)-edge,q(574,1000).sq()-C,q(782,1000)-sp)
    def vector(k,phase):
        return [(r*cs(2*k*i,n),r*sn(2*k*i,n)) if not phase else
                (-r*sn(2*k*i,n),r*cs(2*k*i,n)) for i in range(n+1)]
    base=vector(1,0)
    basis=[(k,vector(k,phase)) for k in K for phase in (0,1)]
    tangent=[(-sn(2*i+1,n),cs(2*i+1,n)) for i in range(n)]
    def delta(v,i):return sub(v[i+1],v[i])
    def along(v,i):return dot(tangent[i],delta(v,i))
    def across(v,i):return cross(tangent[i],delta(v,i))
    for t in (T,cap):
        M={k:t*(sn(2*k,n)-s)-4*V*(sn(k,n).sq()-h.sq())+L/(1+cm)
           for k in range(2,n+1)}
        positive(mv-M[n])
        def bilinear(a,b,i):
            return V*dot(delta(a,i),delta(b,i))-t*(cross(a[i],b[i+1])+cross(b[i],a[i+1]))/2
        def validate(weights,tau,bound,extra):
            def matrix(k,a,l,b):
                z=sum(weights[i]*bilinear(a,b,i) for i in range(n))
                diag=bound*W[k]-tau*M[k] if a is b else iv(0)
                return diag-z+extra(a,b)
            pd([[matrix(k,a,l,b) for l,b in basis] for k,a in basis])
        def linear(v,weights,c):
            return sum(weights[i]*(U*along(v,i)+2*c*bilinear(base,v,i)) for i in range(n))
        for j,row in enumerate(tail):
            lo,hi,P,E,Q,sh,shu,st=(q(x,100000) for x in row[1:])
            D=sum(r.sq()*sn(j*(k-1),n).sq()/W[k] for k in K)
            check(lo.b<=D.a and D.b<=hi.a and sh.b<=sn(j,n).sq().a and
                  sn(j,n).sq().b<=shu.a and sn(2*j,n).b<=st.a)
            weights=[q(int(i<j)*n-j,n) for i in range(n)]
            tau=q((n-j)%n,n)
            def penalty(a,b):
                if j==0:return iv(0)
                return U*sum(across(a,i)*across(b,i) for i in range(j,n))/(2*width)
            validate(weights,tau,Q,penalty)
            for c in (cm,iv(1)):
                norm=inner=iv(0)
                for k,v in basis:
                    proj=(dot(v[0],(1,0))+dot(v[j],(cs(2*j,n),sn(2*j,n))))/2
                    z=-linear(v,weights,c)
                    norm+=z.sq()/W[k]
                    inner+=z*proj/W[k]
                positive(P-norm,E-inner)
        if n==7:
            tau=q(n-1,2*n)
            weights=[tau-q(i,n) for i in range(n)]
            for sign in (-1,1):
                aweights=[sign*x for x in weights]
                def extra(a,b):
                    return U*sum((tau-aweights[i])*across(a,i)*across(b,i)
                                 for i in range(n))/q(114,100)
                validate(aweights,tau,q(9,10),extra)
                for c in (cm,iv(1)):
                    A=sum(linear(v,aweights,c).sq()/W[k] for k,v in basis)
                    positive(q(285,100).sq()-A)
    print('PASS real Fourier forms',n,'positive matrices',2*n+4*(n==7),flush=True)

if __name__=='__main__':
    scalars()
    for n in range(3,12):
        print('angles',n,angles(n,True),angles(n,False),flush=True)
    for n,(head,tail) in data().items():
        forms(n,head,tail)
    print('PASS angular, pair and transverse constants')
