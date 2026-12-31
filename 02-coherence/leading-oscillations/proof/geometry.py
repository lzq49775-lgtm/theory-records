"""Interval localization of the minimum-cost cycle, using FLINT ball arithmetic."""
from flint import arb as A, ctx
from fractions import Fraction as F
ctx.prec=384
PI=A.pi()
B=23
cap=A(32150)/1000
rhos=(A(125)/100,A(135)/100)
raw={9:(31845,13600,-1400,860,525),6:(30985,11960,570,944,679),7:(30844,12880,-300,925,645),8:(31308,13760,-990,883,590)}
tab={i:tuple(A(x)/1000 for x in row) for i,row in raw.items()}
def require(b,*args):
    if not b:raise ArithmeticError(args)
def pos(x):return x.max(A(0))
def sq(x):return abs(x)**2
def support(l):
    z=A(B).sqrt()*l/2
    return 4*z.asinh()/l,2*(z*(1+z*z).sqrt()-z.asinh())/(l*l)
def constants(n):
    e=PI/n
    l=2*e.sin()/A(n).sqrt()
    return l,*support(l)
def checkrow(n,hi=32150,low=None,length=None):
    T,d,ell,c,width=tab[n]
    if low is not None:c,width=A(low)/1000,A(length)/1000
    e=PI/n
    U=0
    P=(A(hi)/1000-T)/d
    require(P<A(32)**2/10000,n,'outer radius')
    for k in range(2,n):
        h=((k-1)*e).sin()
        W=(h/e.sin())**2+ell*h*(k*e).sin()/e.sin()
        require(W>0 and 1-P/W>c*c,n,k,W)
        U+=(k*e).sin()**2/W
    require(1-P>c*c and width>2*(e.sin()+(P*U).sqrt())/A(n).sqrt(),n,'edge')
def angular(n):
    e=PI/n
    s=e.sin()
    def cover(h):
        c=h.cos();z=h.sin()
        m=pos((h-e).sin()*(2*e-h).sin()/(s*(2*e).sin()))
        if not (z>0 and h>0):return 0
        a=1/(1+m)
        if not a>0:return 0
        l=2*z*(a*h/PI).sqrt()
        if not l>0:return 0
        U,V=support(l.mid())
        p=U*(PI/h).sqrt()
        if p/a.sqrt()+2*V*z>cap*c:return 1
        if n in tab and c>0:
            T,d,ell,_,_=tab[n]
            w=((h-e).sin()/s)**2+ell*z*(h-e).sin()/s
            G=p/(a.sqrt()*c)
            b0=G+2*V*z/c-T-d*(1-a+a*w)
            b1=G/(2*a)-d*(1-w)
            b2=3*G/(8*a*a)
            if b0>0 and b2>0 and 4*b0*b2>sq(pos(-b1)):return 2
        if h>e and h<3*e:
            gap=sq((h-e).sin()).min(sq((3*e-h).sin()))
            D=cap*c-2*V*z
            if gap>0 and D>0:
                amin=sq(p/D)
                if amin>1:return 1
                y=1-sq(z)*(1-amin)/gap
                if y>0 and U*2*(A(n)*y).sqrt()*(2*e).sin()/a+4*V*sq(z)>2*cap*z*c:return 3
        return 0
    counts=[0]*4
    todo=[(0,0)]
    while todo:
        j,k=todo.pop()
        x=e+(PI/2-e)*j/(1<<k)
        y=e+(PI/2-e)*(j+1)/(1<<k)
        case=cover(x.union(y))
        if case:counts[case]+=1
        else:
            require(k<46,'uncovered',n,x,y)
            todo.extend(((2*j,k+1),(2*j+1,k+1)))
    print("cycle",n,"discard / localize / second harmonic",counts[1:],flush=True)
def run():
    for r in [F(125,100),F(135,100)]:require(11*r+B/r<=F(32150,1000))
    for n in tab:checkrow(n)
    for n in range(3,12):angular(n)
    print('PASS all lengths and angles')
if __name__=='__main__':run()




