"""Alternate Bernstein test for the angular planes and direct four-index expansion."""
from itertools import product,combinations_with_replacement
from flint import arb as A, ctx
from pathlib import Path
from functools import lru_cache
from collections import Counter
import json
ctx.prec=224
PI=A.pi()
def test(x,*msg):
    if not x:raise ArithmeticError(msg)
def unit(x):return A(x)/10000000000
@lru_cache(None)
def arc(n,L,R,j,k):
    a=PI/n if not L else A(L)/1000
    b=PI/2 if R==2000 else A(R)/1000
    h=(a+(b-a)*j/2**k).union(a+(b-a)*(j+1)/2**k)
    s=h.sin();c=h.cos();e=PI/n
    y=((2*h-3*e).cos()-e.cos())/(e.cos()-(3*e).cos())
    t=1/(1+y.max(A(0))).sqrt()
    return s,c,t,(PI/h).sqrt()
def positive(a,b,c,d,h):
    # de Casteljau subdivision in normalized square-root mass
    if min(a.lower(),b.lower(),c.lower(),d.lower())>0:return True
    if h==0 or not a>0 or not d>0:return False
    u=(a+b)/2;v=(b+c)/2;w=(c+d)/2
    r=(u+v)/2;q=(v+w)/2;t=(r+q)/2
    return positive(a,u,r,t,h-1) and positive(t,q,w,d,h-1)
def supports(n,stage,L,R,data):
    cnt=0
    for line in data:
        ell,f,x,y=map(unit,line[:4])
        b,d=(13,36) if stage else (17,0)
        g=A(4*d)/121
        w=ell*(b+d*ell)/4
        if d:
            r=(((1+w)**2+4*g*w).sqrt()-1-w)/(2*g)
        else:r=w/(1+w)
        v=r.sqrt();l=ell.sqrt()
        F=(1+g)*((1+v)/(1-v)).log()/2-g*v
        # Same tangent, eliminating H' by hand
        U=(4*F-d*ell**2/v)/l
        V=((b*ell+3*d*ell**2)/(2*v)-2*F)/ell
        test(U>0 and V>0)
        todo=[(0,0)]
        while todo:
            j,k=todo.pop()
            s,c,t,W=arc(n,L,R,j,k)
            a=U*W;z=t*(2*V*s-f*c)
            last=-t**3*c*(2*x*s*c+4*y*s**2)
            if positive(a,a+z/3,a+2*z/3,a+z+last,8):cnt+=1
            else:
                test(k<39,n,L,R,line[:4])
                todo.extend([(2*j,k+1),(2*j+1,k+1)])
    return cnt
@lru_cache(None)
def words(n):
    # Enumerate the two positive and the two negative Fourier frequencies.
    count=Counter()
    for i,j,k,l in product(range(n),repeat=4):
        if (i+j-k-l)%n==0:count[tuple(sorted([i,j,k,l]))]+=1
    return count
def polynomial(data):
    (n,s,L,R,lim,eta),multipliers,planes,mon,sym=data
    m=n+(n<11);p=unit(eta)
    D=A(234)/5 if s else A(30)
    p4=words(n);atoms=list(p4)
    pairs=list(combinations_with_replacement(range(m),2))
    h={key:-(1-p)*number/n for key,number in p4.items()}
    def add(seq,v):
        k=tuple(sorted(seq))
        h[k]=h.get(k,A(0))+v
    if n<11:add([n]*4,p-1)
    for i,j in product(range(m),repeat=2):
        e=PI*i/n
        a=(2*e).sin() if i<n else A(0)
        b=2-2*(2*e).cos() if i<n else A(0)
        g=[A((11-n if i==n else 0)-(n if i==0 else 0))/n]
        if L:g.append(b-2*a*(A(L)/1000).tan())
        if R!=2000:g.append(2*a*(A(R)/1000).tan()-b)
        if lim:g.append((A(36)/100-int(i==n))*(1 if lim>0 else -1))
        f=sum(line[j+4]*(unit(line[1])+unit(line[2])*a+unit(line[3])*b) for line in planes)
        f/=sum(line[j+4] for line in planes)
        cost=(f-(24 if s else 28))/D+(1-p)/11
        cost+=A(33)/200 if not s else -A(33)/200*p-A(1)/400
        add([i,i,j,j],cost-sum(z*unit(w[j]) for z,w in zip(g,multipliers)))
    rem={l:-(1-p)*w/n for l,w in enumerate(p4.values())}
    by=Counter()
    for l,i,j,d,w in mon:by[l]+=w
    for l,i,j,d,w in mon:
        c=(1-p)*p4[atoms[l]]*w/(n*by[l])
        r=A(2).sqrt()**d
        add(pairs[i]*2,-r*c/2);add(pairs[j]*2,-c/(2*r))
        add(pairs[i]+pairs[j],c)
        rem[l]+=c
    for i,j,k,d,w in sym:
        r=A(2).sqrt()**d
        add(pairs[i]*2,-r*unit(w)/2);add(pairs[j]*2,-unit(w)/(2*r))
        add(pairs[i]+pairs[j],unit(w))
    test(all(0 in v for v in rem.values()))
    for k,v in h.items():
        if k[0]==k[1] and k[2]==k[3]:
            test(v>A(1)/10**6,'coefficient',k,v)
        else:
            test(0 in v and abs(v)<A(1)/10**40,'odd word',k,v)
if __name__=='__main__':
    data=json.loads(Path(__file__).with_name('cert.json').read_text())
    for row in data:polynomial(row)
    print('PASS direct four-index expansion, every even coefficient > 1e-6',flush=True)
    cnt=0
    for row in data:cnt+=supports(*row[0][:4],row[2])
    print('PASS Bernstein recheck',cnt,'angular boxes',ctx.prec,'bits')