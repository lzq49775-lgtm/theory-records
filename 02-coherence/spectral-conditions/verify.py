"""Fourth moment certificates. Ball arithmetic for supports and polynomial coefficients."""
from flint import arb as R, ctx
from itertools import combinations_with_replacement,product
from collections import Counter
from functools import lru_cache
import json
from pathlib import Path
ctx.prec=192
PI=R.pi()
def need(b,*args):
    if not b:raise ArithmeticError(args)
def read(x):
    need(type(x)==int)
    return R(x)/10**10
def params(n,stage,L,H,cut):
    e=PI/n
    lo=R(L)/1000 if L else e
    hi=R(H)/1000 if H<2000 else PI/2
    need(0<=L<H<=2000 and (not L or lo>e) and lo<hi and (H==2000 or hi<PI/2))
    m=n+(n<11)
    A=[(2*k*e).sin() for k in range(n)]+[R(0)]*(m-n)
    E=[4*(k*e).sin()**2 for k in range(n)]+[R(0)]*(m-n)
    g=[[R(-1)]+[R(0)]*(n-1)+[R(11-n)/n]*(m-n)]
    if L:g.append([y-2*lo.tan()*x for x,y in zip(A,E)])
    if H<2000:g.append([2*hi.tan()*x-y for x,y in zip(A,E)])
    if cut:
        need(n<11 and abs(cut)==36)
        g.append([R(cut)/100-(int(j==n) if cut>0 else -int(j==n)) for j in range(m)])
    return lo,hi,A,E,g
def support(l2,b,d):
    need(l2>0)
    s=(b*l2+d*l2*l2)/4
    g=R(4*d)/121
    x=(2*s/(1+s+((1+s)**2+4*g*s).sqrt())).sqrt()
    need(x>0 and x<1)
    value=2*((1+g)*x.atanh()-g*x)+2*s/x
    slope=(b+2*d*l2)*l2.sqrt()/x
    U=2*value/l2.sqrt()-slope
    V=(l2.sqrt()*slope-value)/l2
    need(U>0 and V>0)
    return U,V
@lru_cache(None)
def angle(n,L,H,j,k):
    lo,hi=params(n,0,L,H,0)[:2]
    h=(lo+(hi-lo)*j/(2**k)).union(lo+(hi-lo)*(j+1)/(2**k))
    e=PI/n
    w=((h-e).sin()*(2*e-h).sin()/(e.sin()*(2*e).sin())).max(R(0))
    return (PI/h).sqrt(),h.sin(),h.cos(),(2*h).sin(),1/(1+w)
def plane(n,L,H,plane,b,d):
    l2,f,x,y=map(read,plane[:4])
    U,V=support(l2,b,d)
    todo=[(0,0)];leaves=0
    while todo:
        j,k=todo.pop()
        w,s,c,t,M=angle(n,L,H,j,k)
        p=(f*c-2*V*s).upper()
        q=((x*t+4*y*s*s)*c).upper()
        u=M.upper()
        need(u>0)
        # max over sqrt(a) in [0,sqrt(u)] of p sqrt(a) + q a^(3/2)
        good=U*w>u.sqrt()*(p+q*u)
        if not q>=0 and not p<=0 and not p+3*q*u>=0:
            good=good and q<0 and p>0 and (-27*q)*(U*w)**2>4*p**3
        if good:leaves+=1
        else:
            need(k<42,'failed plane',n,L,H,plane[:4],j,k)
            todo.extend([(2*j,k+1),(2*j+1,k+1)])
    return leaves
def check(row):
    header,gs,planes,mon,sym=row
    n,stage,L,H,cut,eta0=header
    need(3<=n<=11 and stage in [0,1] and 0<=eta0<=stage*10**10)
    b,d,P=(17,0,R(30)) if not stage else (13,36,R(234)/5)
    Vmax=R(33)/200
    eta=read(eta0)
    lo,hi,A,E,g=params(n,stage,L,H,cut)
    m=len(A)
    pairs=list(combinations_with_replacement(range(m),2))
    index={v:i for i,v in enumerate(pairs)}
    def pair(i,j):return index[tuple(sorted([i,j]))]
    count=Counter(tuple(sorted([i,j,k,(i+j-k)%n])) for i,j,k in product(range(n),repeat=3))
    polys=list(count)
    need(len(gs)==len(g) and len(planes)>0)
    C=[R(0) for k in pairs];leaves=0
    sums=[sum(t[4+j] for t in planes) for j in range(m)]
    need(min(sums)>0)
    for t in planes:
        need(len(t)==4+m and min(t[4:])>=0)
        leaves+=plane(n,L,H,t,b,d)
        _,f,x,y=map(read,t[:4])
        for j,z in enumerate(t[4:]):
            if z==0:continue
            for i,(r,s) in enumerate(zip(A,E)):
                C[pair(i,j)]+=R(z)/sums[j]*(f+x*r+y*s-11-b)/P
    shift=(1-eta)/11+(Vmax if stage==0 else -eta*Vmax-R(1)/400)
    for i in range(m):
        for j in range(m):C[pair(i,j)]+=shift
    if n<11:C[pair(n,n)]-=1-eta
    for co,weights in zip(g,gs):
        need(len(weights)==m and min(weights)>=0)
        for j,z in enumerate(weights):
            for i,r in enumerate(co):C[pair(i,j)]-=read(z)*r
    ss=Counter()
    for l,a,b,d,z in mon:ss[l]+=z
    if eta0<10**10:need(all(ss[l]>0 for l in range(len(count))))
    for l,a,b,d,z in mon:
        need(0<=l<len(polys) and z>0 and 0<=a<len(C) and 0<=b<len(C))
        need(tuple(sorted(pairs[a]+pairs[b]))==polys[l])
        t=R(2)**(R(d)/2)
        u=(1-eta)*count[polys[l]]*z/(2*n*ss[l])
        C[a]-=u*t;C[b]-=u/t
    for a,b,i,d,z in sym:
        need(z>=0 and min(a,b,i)>=0 and max(a,b,i)<len(C))
        need(sorted(pairs[a]+pairs[b])==sorted(pairs[i]*2))
        t=R(2)**(R(d)/2)
        C[a]-=read(z)*t/2;C[b]-=read(z)/(2*t);C[i]+=read(z)
    need(all(v>0 for v in C),'quartic coefficient',header,min(float(v) for v in C))
    return leaves,min(int(float(v)*10**7) for v in C)
def cover(data):
    for stage in [0,1]:
        for n in range(3,12):
            for side in (-36,36):
                boxes=sorted((h[2],h[3]) for h,*_ in data if h[:2]==[n,stage] and h[4] in (0,side))
                x=0
                for y,z in boxes:
                    need(y<=x,'hole',n,stage,side,x)
                    x=max(x,z)
                need(x==2000,n,stage,side)
def run():
    data=json.loads(Path(__file__).with_name('cert.json').read_text())
    cover(data);leaves=planes=0
    for row in data:
        k,v=check(row)
        leaves+=k;planes+=len(row[2])
        print(*row[0][:5],len(row[2]),k,flush=True)
    print('PASS',len(data),'rows',planes,'planes',leaves,'subintervals at',ctx.prec,'bits')
if __name__=='__main__':run()
