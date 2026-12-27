from functools import lru_cache
from collections import Counter

S = 1 << 144
D = 1 << 64

@lru_cache(None)
def exp_bounds(z):
    assert 0 <= z <= 128*S
    lo = S - (z+D-1)//D
    hi = -((-S*S*D)//(S*D+z))
    for _ in range(64):
        lo, hi = lo*lo//S, -((-hi*hi)//S)
    return lo, hi

class J:
    def __init__(self, l, u):
        assert type(l) == type(u) == int and l <= u
        self.l, self.u = l, u
    def __add__(self, o):
        o = num(o)
        return J(self.l+o.l, self.u+o.u)
    __radd__ = __add__
    def __neg__(self):
        return J(-self.u, -self.l)
    def __sub__(self, o):
        return self+(-o)
    def __rsub__(self, o):
        return (-self)+o
    def __mul__(self, o):
        if type(o)==int and o>=0: return J(self.l*o,self.u*o)
        a,b,c,d = self.l,self.u,num(o).l,num(o).u
        z=(a*c,a*d,b*c,b*d)
        return J(min(z)//S,-((-max(z))//S))
    __rmul__=__mul__
    def __truediv__(self, o):
        o=num(o)
        assert o.l>0
        return self*J(S*S//o.u, -((-S*S)//o.l))
    def E(self):
        return J(exp_bounds(self.u)[0],exp_bounds(self.l)[1])
    def has0(self):
        return self.l<=0<=self.u
    def two(self):
        m=(self.l+self.u)//2
        assert self.l<m<self.u
        return J(self.l,m),J(m,self.u)

def num(k):
    return J(k*S,k*S) if type(k)==int else k

def mode(l,w,sgn):
    p=(l/2).E()
    v=(l*w/2).E()
    c=1-p
    d=sgn*(1+p-2*v)
    f=2*c*d/l
    k=p*d+sgn*c*(2*w*v-p)-f
    return f,k,2*c*v

def rational(m,n):
    return J(m*S//n,-((-m*S)//n))

a,b,w,s = num(1), num(16), rational(1,4), num(4)
A = mode(a,w,-1)[0]
B = mode(b,w,1)[0]
assert min(A.l,B.l)>0
x,y = (a*s/b).E(),s.E()
M = (x-y)*A*B / ((1+x)*A+(1+y)*B)
assert M.l*1000000>27478*S

def prune(a,b,w,s):
    if a.l>=b.u: return 'order'
    B,kb,db=mode(b,w,1)
    if 1000*B.u<=26*S or kb.l>=0: return 'B'
    A,ka,da=mode(a,w,-1)
    if 1000*A.u<=13*S or ka.u<=0: return 'A'
    r=a/b
    r=J(r.l,min(r.u,S))
    y=s.E()
    x=(r*s).E()
    if not (r*x*(1+y)-y*(1+x)).has0(): return 'time'
    if x.u<=y.l: return 'xy'
    A=J(max(A.l,13*S//1000),A.u)
    B=J(max(B.l,26*S//1000),B.u)
    z=J(max(0,x.l-y.u),x.u-y.l)
    if (1000*z*A*B - 13*((1+x)*A+(1+y)*B)).u<=0: return 'value'
    if not ((1+x)*db*A*A-(1+y)*da*B*B).has0(): return 'switch'
    h=r*s*x*(A+B)
    if not (ka*B*z-A*h).has0(): return 'slow'
    if not ((1+x)*kb*A*z+(1+y)*B*h).has0(): return 'fast'
    if all(i*S<l.l*j and l.u*j<k*S for l,(i,k,j) in
            zip((a,b,w,s),((780,794,1000),(1455,1472,100),(264,267,1000),(367,372,100)))):
        return 'local'
    return ''

todo=[(J(S//64,80*S),J(S//8,80*S),J(S//64,S//2),J(S,16*S))]
stats=Counter()
while todo:
    box=todo.pop()
    why=prune(*box)
    if why:
        stats[why]+=1
        continue
    idx=max(range(4),key=lambda i:(box[i].u-box[i].l)*S//box[i].l)
    todo.extend(box[:idx]+(p,)+box[idx+1:] for p in box[idx].two())
    stats['split']+=1
    assert stats['split']<2000000
assert sum(stats.values())==2*stats['split']+1 and stats['local']>0
print(sum(stats.values()),stats)

R=range(4)
zero=num(0)

class Jet:
    def __init__(self,t,d,h):
        self.t=t
        self.d=list(d)
        self.h=[list(row) for row in h]
    def __add__(self,o):
        if type(o)==int: return Jet(self.t+o,self.d,self.h)
        return Jet(self.t+o.t,[self.d[i]+o.d[i] for i in R],
                   [[self.h[i][j]+o.h[i][j] for j in R] for i in R])
    __radd__=__add__
    def __neg__(self): return self*(-1)
    def __sub__(self,o): return self+(-o)
    def __rsub__(self,o): return (-self)+o
    def __mul__(self,o):
        if type(o)==int:
            return Jet(self.t*o,[x*o for x in self.d],[[x*o for x in row] for row in self.h])
        return Jet(self.t*o.t,[self.t*o.d[i]+self.d[i]*o.t for i in R],
                   [[self.t*o.h[i][j]+self.d[i]*o.d[j]+self.d[j]*o.d[i]+self.h[i][j]*o.t
                     for j in R] for i in R])
    __rmul__=__mul__
    def fun(self,f,d1,d2):
        return Jet(f,[d1*x for x in self.d],
                   [[d1*self.h[i][j]+d2*self.d[i]*self.d[j] for j in R] for i in R])
    def E(self):
        t=self.t.E()
        return self.fun(t,-t,t)
    def inv(self):
        r=num(1)/self.t
        return self.fun(r,-r*r,2*r*r*r)
    def __truediv__(self,o):
        if type(o)==int:
            return Jet(self.t/o,[x/o for x in self.d],[[x/o for x in row] for row in self.h])
        return self*o.inv()

def positive(box, mu=False):
    a,b,w,s=(Jet(v,[num(int(i==j)) for j in R],[[zero]*4 for _ in R]) for i,v in enumerate(box))
    def response(l):
        p=(l/2).E()
        v=(l*w/2).E()
        return 2*(1-p)*(1+p-2*v)/l
    A,B=-response(a),response(b)
    x,y=(a*s/b).E(),s.E()
    assert min(A.t.l,B.t.l,(x.t-y.t).l)>0
    Ai,Bi=A.inv(),B.inv()
    h=(Bi+(Ai+Bi)*(1+y)/(x-y)).h
    order=(0,1,3,2)
    h=[[h[i][j] for j in order] for i in order]
    for k in R:
        if h[k][k].l<=0:
            assert not mu
            return False
        for i in range(k+1,4):
            for j in range(k+1,4):
                h[i][j]=h[i][j]-h[i][k]*h[k][j]/h[k][k]
    return num(1)/h[3][3] if mu else True

local0=tuple(J(m*S//k,-((-n*S)//k)) for m,n,k in
             ((780,794,1000),(1455,1472,100),(264,267,1000),(367,372,100)))
todo=[(local0,0)]
ok=Counter()
while todo:
    box,depth=todo.pop()
    if positive(box):
        ok[depth]+=1
    else:
        assert depth<18
        i=depth%4
        for part in box[i].two():
            todo.append((box[:i]+(part,)+box[i+1:],depth+1))
print('positive',ok)

# This last step alone uses four root enclosures from verify.txt.
def bound(m):
    return J(m*S//10**32, -((-(m+1)*S)//10**32))

pt=tuple(map(bound,(78666009575642003636235334871904,
                    1463212889203983562208968489683436,
                    26569294879249698468997882771118,
                    369609187781913128115776872915669)))
a,b,w,s=pt
A=mode(a,w,-1)[0]
B=mode(b,w,1)[0]
x,y=(a*s/b).E(),s.E()
M=(x-y)*A*B / ((1+x)*A+(1+y)*B)
P=num(2)/(1-w)
mu=positive(pt,True)/(M*M)
ca=a*(a*(1+w)/2).E()/2
cb=b*(b*(1+w)/2).E()/2
gamma=M*M*((1+y)*ca/(A*A)-(1+x)*cb/(B*B))/(x-y)
C=2*gamma/((1+2*gamma*mu)*P*P*P)
for k in [M,P,mu,gamma,C]:
    print(k.l*10**16//S,-((-k.u*10**16)//S))
