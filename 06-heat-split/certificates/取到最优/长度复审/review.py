"""Independent AMTD check. Python 3.10+, standard library, asserts required."""
from decimal import Decimal as D, getcontext
from fractions import Fraction as F
from functools import cache
from collections import Counter

if not __debug__:
    raise RuntimeError("Use python without -O")
getcontext().prec=54
S=10**52                       # directed nominal recurrence
B=10**13                       # continuous inequalities
P=10**22                       # printed brackets
counts=Counter()

def proposal(d,j,cast):
    # Only proposes the winning index and q. No floating-point acceptance.
    def stat(q):
        r=1-q
        a,b=q**d,(-r)**d
        A=(1+q)*(1-a)/2
        A1=(1-a-d*(1+q)*a/q)/2
        f=r*((1-b)/(1+r)-(1+q)*(a-b)/2)
        f1=-f/r+r*((1-b)/(1+r)**2+d*b/(r*(1+r))
            -(a-b+(1+q)*d*(a/q+b/r))/2)
        p=(d*r-A+r*f)/(1+r)
        p1=(p-d-A1-f+r*f1)/(1+r)
        h=1-(1+q)*a/(2*q)
        h1=-(d*q+d-1)*a/(2*q*q)
        y=1-(1/((j+1)*p))**cast('.5')
        for _ in range(8):
            y+=(1-(1+j*(1-y))*y**j-j/(2*p))/(j*(j+1)*(1-y)*y**(j-1))
        M=(2*p*(1-y**j)-j*h)/(j*(h+r/(2*q))+p*(1-y)/y)
        v=(1-M/(2*j*y**(j+1)))/((j+1)*(1-y))
        J=(h+M*(h+r/(2*q))-v)/p
        return (1+M)*h1-M/(2*q*q)-J*p1,M
    x,y=cast('.45'),cast('.59')
    a=stat(x)[0]
    for _ in range(13):
        b,m=stat(y)
        if abs(b)<cast('1e-40') or x==y or b==a:break
        x,y,a=y,y-b*(y-x)/(b-a),b
    return m,y

def best(n,total):
    return max((proposal(n-(j+1)*total,j,float)[0],j) for j in (2,4,6,8,10))[1]

def stages(d,x):
    # Directed intervals for q^i, h_i, f_i and their derivatives, scale S.
    assert 0<x<S
    r=S-x
    a=b=prev_lo=prev_hi=S
    c=e=u=w=p=P0=t=T=0
    for i in range(1,d+1):
        g,k=a*x//S,-(-b*x//S)
        h,H=S-(k+b+1)//2,S-(a+g)//2
        l,L=-((i*b+(i-1)*prev_hi+1)//2),-((i*a+(i-1)*prev_lo)//2)
        u,w=c-H+r*(l-w)//S,e-h-(-r*(L-u)//S)
        c,e=r*(h-e)//S,-(-r*(H-c)//S)
        p,P0,t,T=p+c,P0+e,t+u,T+w
        prev_lo,prev_hi,a,b=a,b,g,k
        yield ((p,P0),(h,H),(t,T),(l,L))

def plant(d,x):
    for row in stages(d,x):
        pass
    return row

@cache
def outer(x):
    return [None]+[(row[0][1],row[1][0]) for row in stages(1360,x*S//1000)]

def endpoint(d,j,x):
    A=plant(d,x)
    p,P0=A[0]
    def match(y):return 2*(S**(j+1)-y**j*(S+j*(S-y)))
    rhs=j*S**(j+2)
    a,b=0,S
    while b-a>1:
        y=(a+b)//2
        if p*match(y)>rhs:a=y
        else:b=y
    b+=10**6
    assert 0<a<b<S and p*match(a)>rhs>P0*match(b)
    return A+((a,b),(x,x))

def params(j,L,R):
    # p,h,p',h',y are all decreasing in x. Every operation below is rational.
    (p,H),(h,K),(t,T),(l,U),(y,Y),(x,X)=(
        (F(b[0],S),F(a[1],S)) for a,b in zip(L,R))
    x,X=X,x
    assert p>0 and h>0 and t<=T<0 and l<=U<=0 and 0<y<=Y<1 and F(2,5)<x<=X<F(3,5)
    u,V=h+(1-X)/(2*X),K+(1-x)/(2*x)
    m=(2*p*(1-Y**j)-j*K)/(j*V+H*(1-y)/y)
    M=(2*H*(1-y**j)-j*h)/(j*u+p*(1-Y)/Y)
    v=(1-M/(2*j*y**(j+1)))/((j+1)*(1-y))
    w=(1-m/(2*j*Y**(j+1)))/((j+1)*(1-Y))
    a,b=(h+m*u-w)/H,(K+M*V-v)/p
    assert 1<m<=M<2*j and 0<v<=w<8*m/3 and 0<a<=b
    return (1+M)*l-M/(2*x*x)-a*T,(1+m)*U-m/(2*X*X)-b*t,(m,M,v,w,a,b)

@cache
def contact(d,j):
    _,x=proposal(d,j,D)
    q=int(x*S)
    l,r=endpoint(d,j,q-10**19),endpoint(d,j,q+10**19)
    assert params(j,l,l)[1]<0<params(j,r,r)[0]
    bounds=params(j,l,r)[2]
    digits=int(P*bounds[0])
    assert digits<P*bounds[0]<=P*bounds[1]<digits+1
    data=tuple(int(z*B)+i%2 for i,z in enumerate(bounds))
    counts['contacts']+=1
    return digits,q,r[4][0],l[4][1],data



CUT=B*9831//10000

def bracket(t,full,m,v):
    # Pairs (t,t) or (t-1,t). Accept only exact signs on a positive c_t.
    a=t-int(full)
    if m>=(a+t)*B:return B,B
    def sign(s):
        h=B*B-(t+1)*v*(B-s)
        return s**(a+1)*(a*(h+(t-a)*v*(B-s))*B**(t-a)
                         +t*s**(t-a)*h)-m*B**(t+2)
    lo,hi=0.,1.
    z=v/B
    for _ in range(48):
        y=(lo+hi)*.5
        if y**(a+1)*(a*(1-(a+1)*z*(1-y))+t*y**(t-a)*(1-(t+1)*z*(1-y)))<m/B:
            lo=y
        else:hi=y
    l=int(lo*B)-1
    r=l+3
    assert 0<l<r<=B and sign(l)<=0<=sign(r) and B*B>(t+1)*v*(B-l)
    return l,r

def upper(t,full,m,v,l,r):
    # Sum two outward-bounded numerators before division by t.
    a=t-int(full)
    terms=sum((v*r**k*(B+k*(B-r))-B**2*l**k)*B**(t-k) for k in (a,t))
    Z=B**(t+1)
    return -(-((2*(B-v)*Z+terms)*r-m*(B-r)*Z)//(t*r*Z))

@cache
def cap(k,m,v,start,skip=0,side=0):
    # k=0 certifies all finite receiving lengths at once.
    assert 8*m>3*v>=0 and k%2==0 and start>0
    J=start
    if k:
        assert not side and k>=2 and skip<k
        J=max(J,upper(k,1,m,v,*bracket(k,1,m,v)))
    t=2
    while (not k or t<k) and t*J<2*B and t*J*v<B*B:
        if t!=skip:
            l,r=bracket(t,0,m,v)
            if side<0:l,r=min(l,CUT),min(r,CUT)
            if side>0:l,r=max(l,CUT),max(r,CUT)
            J=max(J,upper(t,0,m,v,l,r))
        t+=2
    return J

def seam(m,v,w,J):
    s=F(CUT,B)
    assert 0<v<=w and F(B,w)-(1-s)*(2+s)/(1+s)>F(23,100)
    u=F(B,v)
    assert B*(u/2-u**2/6+u**3/24)<m*(1-s)/(2*s)+J*F(23,200)/(1-s)
    n=-m*(1-s)/(2*s)
    for i in range(2*B//J+2):
        f=B*(1-s**(i+1))-v*(1-(1+(i+1)*(1-s))*s**(i+1))-m*(1-s)/(2*s)
        assert n<J*((i+1)//2) and n+f<J*(i+1)
        n=f

# Published partition data, all weights exact per mille.
SHORT=((625,950),(638,875),(667,800),(700,700),(739,600),(776,500),
       (815,400),(855,300),(890,200),(900,100))
LONG=((642,950),(661,880),(689,800),(716,710),(742,630),(770,550),
      (801,460),(832,380),(864,290),(900,200),(940,100),(950,50))

def scalar(l,r,m,M,v,a,b):
    assert 100<=l<r<=950 and 0<a<=b
    # Square only when the right side of 2*sqrt(...) > R is positive.
    c=(B+m)*l-1000*b
    R=2*l*v*(1000+r)-(m*l+2*c)*(1000-r)
    assert c>0 and (R<=0 or R*R<8*m*c*l*(1000-r)**2)
    large=(B+M)*(1000+r)*10**9
    small=a*l*l*(1000-r)*min(l,500)
    k=(large//small).bit_length()
    assert 2**k*l>1000 and small*2**k>large
    assert 5*(m*(1000-r)*2**k+2*r*((B+m)*(2**k-1)-v*2**k))>7*b*k*r*2**k
    counts['q pieces']+=1

def check(d,k,n,j,sharp=False,side=0):
    z,q,y,Y,(m,M,v,w,h,H)=contact(n,j)
    assert 37<=d<=1360 and (not sharp or d==n) and (not side or sharp)
    assert 8*m>3*w>0 and m>B and j%2==0 and j>=2
    if side:
        assert (Y*B<CUT*S if side<0 else y*B>CUT*S)
        seam(m,v,w,h)
    if sharp:
        assert h>cap(k,m,v,h-1,j,side)
        a,b=h,H
    else:
        a=b=cap(k,m,v,3*h//4)
        (p,U),(g,G),(t,T),(e,E)=plant(d,q)
        x=F(q,S)
        W=F((B+m)*g-a*U,S)+m*(1-x)/(2*x)-w
        L=F((B+m)*e-a*T,S)-m/(2*x*x)
        R=F((B+m)*E-a*t,S)-m/(2*x*x)
        assert 8*m*W>max(L*L,R*R),(d,k,n,j)
    assert 9*m>2*w+d*b
    end=600 if n<=257 else 620
    l=100
    for r in (200,300,400,500,end):
        scalar(l,r,m,M,w,a,b)
        l=r
    for r,f in SHORT if n<=257 else LONG:
        u=v*f//1000
        A=cap(k,m,u,h)
        scalar(l,r,m,M,u,A,A)
        p,g=outer(l)[d]
        assert 2*l*((B+m)*g-u*S-A*p)+m*(1000-l)*S>0
        # W' lower bound, q^d and q^(d-2) from directed powers.
        X,Y=power(r)[d],power(r)[d-2]
        assert (A*((d*10**6-(2000-l)**2)*S-d*X*(2000-l)**2)
                -(B+M)*d*Y*(2000-l)**2)*2*l*l>M*10**6*S*(2000-l)**2
        l=r
    A=cap(k,m,0,1 if k else h)
    assert 4*A<B+m and d*(1000-l)*A<960*(B+m)
    counts['families']+=1
    return z

@cache
def power(r):
    a=[S]
    for _ in range(1360):
        a.append(-(-a[-1]*r//1000))
    return a

def show(z):
    return f'{z//P}.{z%P:022d}'

def virtual(z):
    x=592773345*S//10**9
    (p,U),(h,H),_,_=plant(1331,x)
    def point(j,s):
        return (2*(1-s**j)/j,(1-s)/(j*s),2*(1-(1+j*(1-s))*s**j)/j)
    g,c,a=point(8,F('0.98237755'))
    f,b,t=point(10,F('0.983863945'))
    assert 0<a<F(S,U)<=F(S,p)<t<1
    weights=[(t-F(S,u))/(t-a) for u in (p,U)]
    gs=[w*g+(1-w)*f for w in weights]
    cs=[w*c+(1-w)*b for w in weights]
    E=S*F(S-x,2*x)
    low=(min(gs)-F(H,p))/(max(cs)+(H+E)/p)
    high=(max(gs)-F(h,U))/(min(cs)+(h+E)/U)
    i=int(P*low)
    assert i<P*low<=P*high<i+1 and i-z-1>13*P//10**9
    print('Virtual mixture',show(i),'gap >',show(i-z-1))

def summary(label,rows):
    keys=list(rows)
    assert all(rows[a][1]+1<rows[b][1] for a,b in zip(keys,keys[1:]))
    start=keys[0]
    for n in keys:
        if n==keys[-1] or rows[n+1][0]!=rows[n][0]:
            j=rows[n][0]
            print(f'{label} {start:4}..{n:4}    R={j+1:2}    {show(rows[start][1])} .. {show(rows[n][1])}',flush=True)
            start=n+1

def main():
    print('Gain brackets: displayed value < gain < displayed value + 1e-22.')
    I,T={},{}
    for n in range(37,1352):
        j=best(n,False)
        z=check(n,0,n,j,True,int(n==1331))
        if n==1331:
            small=check(n,0,n,8,True,-1)
            assert small+1<z
            print('n=1331 smaller contact',show(small))
            virtual(z)
        I[n]=j,z
    summary('n',I)
    for N in range(40,1361):
        j=best(N,True)
        n=N-j-1
        z=contact(n,j)[0]
        assert 37<=n<=1350 and j+1<=n
        # Every odd/even pair of shorter receiving lengths independently.
        covers=[]
        for k in range(2,j+1,2):
            d=N-k+1
            covers.append((d,k))
            if (N,k)==(676,8):
                a=check(d,k,d,k-2,True)
                assert a+1<z
                print('N=676 competitor',show(a),'gap >',show(z-a-1))
            else:
                check(d,k,n,j)
        if I[n][0]!=j:
            covers.extend(((n,j+2),(n-2,N)))
            assert check(n,j+2,n,j,True)==z
            assert n>=39 and I[n-2][1]+1<z<I[n][1]-1
        else:
            covers.append((n,N))
            assert I[n][1]==z
        for k in range(1,N):
            assert any(N-k<=d and k<=t for d,t in covers)
        counts['budget receiver lengths']+=N-1
        if N<=67:assert (n,j,z)==(N-3,*I[N-3])
        else:assert z+1<I[min(N-3,1351)][1]
        T[N]=j,z
    summary('N',T)
    print('T68',show(T[68][1]),'I65',show(I[65][1]))
    print('T_N=I_(N-3) for 40..67, T_N<I_(N-3) for 68..1360')
    print('PASS',len(I),'per branch,',len(T),'total,',dict(counts))

if __name__=='__main__':
    main()

