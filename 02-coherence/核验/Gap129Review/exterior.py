"""Independent interval checks of both cuts, using Young bounds for square roots."""
from hints import tree
from geometry import q, iv, check, positive, cap, S, I
from collections import Counter
B=1<<38
def point(x):return I(x,x)
def low(x):return point(x.a)
def high(x):return point(x.b)
def dyad(x):return q(x,B)
def line(a,b,t):
    # sqrt(a+b*x) <= (a+b*x+h^2)/(2*h).
    h=high((a+b*t).sqrt())
    positive(h)
    return [(a+h.sq()+j*b)/(2*h) for j in (0,1)]

N=7
T,d,w,C,A,mv,Q,s=(q(i,1000) for i in (32384,13375,833,574,2850,-10160,900,782))
rho=q(129,100)
r=1/iv(N).sqrt()
tau=q(3,7)
base=11*rho.sq()+25
den=8+q(80,37)-q(3413,1000)

def contract(lo,hi):
    # A smaller box preserving the feasible region. Entries use 2^-72 units.
    if any(a>b for a,b in zip(lo,hi)):return
    l,h=list(lo),list(hi)
    h[1]=min(h[1],(point(h[0])*q(4,7).sqrt()).b)
    l[0]=max(l[0],(point(l[1])*q(7,4).sqrt()).a)
    if l[1]>h[1] or l[0]>h[0]:return
    v=point(h[0])
    def clamp(x):return max(l[1],min(h[1],x))
    y=v*r
    Z=I(clamp(y.a),clamp(y.b))
    m=(iv(7).sqrt()*Z+(3*(4*v.sq()-7*Z.sq())).pos().sqrt())/4
    h[3]=min(h[3],h[0],m.b)
    l[3]=max(l[3],l[0]//2)
    l[0]=max(l[0],l[3])
    if any(a>b for a,b in zip(l,h)):return
    return l,h

def start(l,h):
    v,z,R=(point(x) for x in l[:3])
    u=v.sq()+z.sq()
    return max((T+d*(u+R.sq())+5*u.sq()).a,
               ((base-(25-(cap*v).sq()/8)*point(h[0]).sq())/rho).a)

def evaluate(lo,hi,l,h,tstart,witness,stats):
    check(len(witness)==36)
    check(all(a<=b<=c<=d for a,b,c,d in zip(l,lo,hi,h)))
    check(tstart<=start(l,h))
    vl,zl,_,ml=map(point,l)
    vu,Z,R,mu=map(point,h)
    c=low((1-vu.sq()-Z.sq()-R.sq()/w).pos().sqrt())
    positive(c-q(945,1000),vu-q(1428,10000))
    bottom=point(tstart)
    check((cap-bottom).a>0)
    least=S
    for k in range(6):
        tl=bottom+(cap-bottom)*k/6
        th=bottom+(cap-bottom)*(k+1)/6
        P=high((tau*((th-T)*s+mv*(vl.sq()+zl.sq()))+Q*R.sq()).pos())
        ext,o,*rest=witness[6*k:6*k+6]
        J,x,y,y2=map(dyad,rest)
        check(ext in (0,1) and 19<=o<=32)
        positive(J,x,1-x,y,1-y,tl-o)
        if ext:
            positive(y2,1-y2)
            v=high((vu.sq()-ml.sq()).pos().sqrt())
            v0=low((vl.sq()-mu.sq()).pos().sqrt())
            M=point(min(v.b,mu.b))
        else:
            v,v0,M=vu,vl,mu
        stats['extended' if ext else 'plain']+=1
        kappa=q((N+ext)*(11-N-ext),11)
        lam=(o*v).sq()/8
        credit=25-lam+(o-th)*rho
        positive(credit,25-lam,200-v.sq()*(625+cap.sq()))
        target=(base-tl*rho-credit*v0.sq()).pos()
        f0=(25+lam).sq()+(th-o).sq()
        f1=(25-lam).sq()+(th+o).sq()
        favg=line(f0,f1,x)
        xavg=line(0,iv(1),x)
        common=[]
        for i in (0,1):
            inv=(24/kappa+32*xavg[i]/(3*kappa).sqrt())/den
            loss=J.sq()+M.sq()*(f0+i*f1)+2*J*M*favg[i]
            common.append(lam*M.sq()-loss/100-target*inv)
        def bound(j,u):
            return r*c if (j-u*cap*r*Z).a>=0 else r+C*R
        m=bound(J,2)
        rootZ=line(J.sq(),(2*cap*m).sq(),y)
        rootR=line((J*C).sq(),(2*A).sq(),y)
        if ext:
            D=low((10-cap*mu).pos())
            a=bound(D,1)
            psi=D*r*c-P-Z*r*(D.sq()+(cap*a).sq()).sqrt()-R*((D*C).sq()+A.sq()).sqrt()
            pa=(D*mu-psi).pos()
        for flag,t in enumerate((y,y2) if ext else (y,)):
            absx=line(0,iv(1),t)
            for i in (0,1):
                entropy=4*i+4*t*(2*i-t)/3+4*t.sq()*(3*i-2*t)/5
                value=J*ml-2*pa*absx[i] if flag else (
                    J*r*c-2*P*absx[i]-Z*r*rootZ[i]-R*rootR[i])
                gap=common[i]+entropy+value
                positive(gap)
                least=min(least,gap.a)
    return least

def cover():
    stats=Counter()
    best=S
    roots=([dyad(B//7).a,0,0,0],[q(x,100).b for x in (30,23,30,30)])
    jobs=[roots]
    for op,args in tree('exterior'):
        stats[op]+=1
        lo,hi=jobs.pop()
        box=contract(lo,hi)
        if box:lo,hi=box
        if op=='S':
            j,m=args
            check(0<=j<4)
            cut=dyad(m).a
            a,b=lo.copy(),hi.copy()
            a[j]=max(a[j],cut)
            b[j]=min(b[j],cut)
            jobs.extend(((a,hi),(lo,b)))
        elif op=='X':
            check(not box or start(lo,hi)>=cap.b)
        else:
            check(op=='A')
            if box:
                l0=[dyad(x).a for x in args[:9]]
                best=min(best,evaluate(lo,hi,l0[:4],l0[4:8],l0[8],args[9:],stats))
            else:stats['empty']+=1
    check(not jobs and stats['X']+stats['A']==stats['S']+1)
    check(stats['extended']+stats['plain']==6*(stats['A']-stats['empty']))
    print('PASS exterior 2^-72 units',best,dict(stats))

if __name__=='__main__':cover()
