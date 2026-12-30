"""Verify a closed cover using the signed-pair tree only for splits and witnesses."""
from collections import Counter
from geometry import q, iv, check, positive, cap, S, I, data
from exterior import B, dyad, low, high, point
from hints import tree

def roots():
    hints=set()
    cuts=[0,B//10,B//7,(3*B+9)//10]
    for n,offsets in [(6,[8,3,-8]),(7,[8,0,0]),(8,[0,-8,-8])]:
        for v,(vl,vh) in enumerate(zip(cuts,cuts[1:])):
            bands=[(1290,1300),(1300,1350)] if n==7 and v<2 else [(1290,1350)]
            for lo,hi in bands:
                for j in range(n):
                    for o in (0,1):
                        hints.add((n,lo,hi,vl,vh,j,o,offsets[v]))
    return hints

def minpoly(A,L,v):
    # (a*t^2-b*t)/S with a=A.a, b=L.b. Exact floor in 2^-72 units.
    a,b=A.a,L.b
    if a>0 and 2*a*v.a<=b*S<=2*a*v.b:
        return -(b*b)//(4*a)
    return min(x*(a*x-b*S)//(S*S) for x in (v.a,v.b))

def prepare(row,head,tail):
    n,lo,hi,vl,vh,j,o,eta=row
    T,d,_,w,cm,mv=(q(x,1000) for x in head[1:7])
    C,s=(q(x,100000) for x in head[7:])
    D,Du,P,E,Q,sh,shu,st=(q(x,100000) for x in tail[j][1:])
    rho,U=q(lo,1000),q(hi,1000)
    delta=(8*U.sq()+q(122,10)-q(16046,1000)*U)*2/3
    den=8+q(80,37)-delta
    r=1/iv(n).sqrt()
    k=q(n*(11-n),11)
    L=11-n
    chi=q(int(j>0)+o,2).sqrt()
    tau=q(n-j,n) if j else iv(0)
    h0=11*rho.sq()+25-T*rho
    a0=24/k/den
    a1=32*chi/(3*k).sqrt()/den
    Tspan=I(T.a,cap.b)
    TC=I((T*cm).a,cap.b)
    rweight=r/(1+cm)
    positive(w,den,T-11*(rho+U)-8*q(301,1000).sq(),T+eta)
    check(abs(eta)<=8 and vh<=q(301,1000).a*B//S)
    def evaluate(v,y,h,hints):
        check(0<=h.a<S and y.a>=0 and y.a+h.a<=S)
        check(len(hints)==8 or (len(hints)==4 and n==7 and eta==0 and vl>=B//7))
        yl,yh,hl,hh=low(y),high(y),low(h),high(h)
        ql=low(yl.sq()/(1-hl.sq()))
        qu=high(yh/(1+hl))
        if h.b<S:qu=point(min(qu.b,(yh.sq()/(1-hh.sq())).b))
        entropy=4*sum((ql,ql.sq()/3,ql.sq()*ql/5,ql.sq().sq()/7))
        lam=((cap+eta)*v).sq()/8
        credit=25-lam+eta*rho
        F0=(25+lam).sq()+eta*eta
        F2=(25-lam).sq()+(2*cap+eta).sq()
        F1=625-lam.sq()-eta*(2*Tspan+eta)
        if o:
            cross=point(max(abs(F1.a),abs(F1.b)))
            fl=((1+hh.sq())*F0/2+cross*hh*yh+F2*yh.sq()/2).sqrt()
            fq=(1+hh)*((25-lam).sq()+eta*eta+F2*qu)/2+cross*yh
        else:
            fl=(F0+F2*qu).sqrt()
            fq=(25-lam).sq()+eta*eta+F2*qu
        u=low(v).sq()
        H=1-hh.sq()
        b=cap*r*y*Du.sqrt()
        least=S
        for k0 in range(0,len(hints),4):
            J,p,g,x=map(dyad,hints[k0:k0+4])
            check(J.a>0 and min(p.a,g.a,x.a)>=0)
            alpha=high(a0+a1*yh) if k0==0 else iv(0)
            lv=J*fl/50
            lz=r*((1-H*sh)*J.sq()+2*J*y*TC*r*st+4*(y*cap*r).sq()*shu).pos().sqrt()
            if x.a:
                check(o==0)
                a=(q(L-1,1)/(L-n*x.sq())).sqrt()
                lz+=lv*(iv(n).sqrt()-n*x*a)/L
                lv*=a
            lz=lz.pos()
            lr=((C-H*D)*J.sq()+2*J*y*E+y.sq()*P).pos().sqrt()
            base=entropy+J*r-J.sq()/100-alpha*h0-5*p*u.sq()
            base-=(p+tau*s*y-alpha*rho).pos()*(cap-T)
            z0=p*(d+10*u)-J*rweight-tau*y*mv
            Av=z0+alpha*credit-fq/100-L*g
            Az=z0+n*g
            Ar=p*d-J*rweight/w-y*Q
            positive(Az,Ar)
            # Eliminate Z and then R, with the mixed term -2*b*Z*R.
            rest=Ar-b.sq()/Az
            positive(rest)
            residual=base-lz.sq()/(4*Az)-(lr+b*lz/Az).sq()/(4*rest)
            gap=residual.a+minpoly(Av,lv,v)
            check(gap>0,row,v,y,h,k0,gap)
            least=min(least,gap)
        return least
    return T,d,evaluate

def cover():
    tables=data()
    required=roots()
    jobs=[]
    count={n:Counter() for n in tables}
    best={n:S for n in tables}
    for op,args in tree('paired'):
        if op=='R':
            check(not jobs and tuple(args) in required,args)
            required.remove(tuple(args))
            n,_,_,vl,vh,*_=args
            T,d,evaluate=prepare(args,*tables[n])
            jobs=[([vl,0,0],[vh,B,B])]
        else:
            l,h=jobs.pop()
            if op=='X':
                check(l[1]+l[2]>B or (T+d*dyad(l[0]).sq()-cap).a>=0)
            else:
                h[1]=min(h[1],B-l[2])
                h[2]=min(h[2],B-l[1])
                check(all(a<=b for a,b in zip(l,h)))
                if op=='S':
                    i,m=args
                    check(0<=i<3 and l[i]<m<h[i])
                    a,b=l.copy(),h.copy()
                    a[i]=b[i]=m
                    jobs.extend(((a,h),(l,b)))
                else:
                    check(op=='A')
                    v,y,h=(I(dyad(a).a,dyad(b).b) for a,b in zip(l,h))
                    best[n]=min(best[n],evaluate(v,y,h,args))
                    count[n]['plans']+=len(args)//4
        count[n][op]+=1
    check(not jobs and not required)
    for n,c in count.items():
        check(c['A']+c['X']==c['S']+c['R'])
        print('PASS pairs',n,'2^-72 units',best[n],dict(c),flush=True)

if __name__=='__main__':cover()
