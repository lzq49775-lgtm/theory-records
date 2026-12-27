"""Exact spot checks for the complex signs. The general proof is in README.md."""
import sympy as sp
from sympy import Matrix, I, Rational as Q, re, im, expand, diag, zeros, ones
from random import Random

def same(a,b):
    diff=expand(a-b)
    if diff!=0:
        raise ArithmeticError(diff)

def bilinear(x,H,y):
    return expand((x.H*H*y)[0])

def schur(seed):
    random=Random(seed)
    d=10
    bb=[Q(5,4),Q(-5,4)]+[Q(random.randrange(-5,5),3) for _ in range(8)]
    aa=[1,1]+[Q(random.randrange(4,10),4) for _ in range(8)]
    def entry(i,j):
        if i>j: return 0
        if i==j: return aa[i]+I*bb[i]
        return Q(random.randrange(-4,5),50)+I*Q(random.randrange(-4,5),50)
    A=Matrix(d,d,entry)
    B,K=(A+A.H)/2,(A-A.H)/2
    # B is positive by strict row diagonal dominance.
    u=[Q(random.randrange(5),17) for _ in range(d-1)]
    r=sum(x*x for x in u)
    f=Matrix([2*x/(1+r) for x in u]+[(1-r)/(1+r)])
    same((f.T*f)[0],1)
    p=[x*x for x in f]
    G=Matrix(d,d,lambda i,j:sp.sign(j-i)*f[i]*f[j])
    L=diag(*(I*b/a for a,b in zip(aa,bb)))
    v=G*f
    w=K*f
    c=bilinear(f,B,f)
    W=sum(b*b*t/a for a,b,t in zip(aa,bb,p))
    same(3*(v.T*v)[0],1-sum(x**3 for x in p))
    same(re((G.H*K).trace()),c-sum(a*t for a,t in zip(aa,p)))
    for i in range(d):
        same((G.H*B)[i,i],-f[i]*sp.conjugate(w[i])-I*bb[i]*p[i])
    same((G.H*B*G).trace(),c-sum(a*x*x for a,x in zip(aa,p))-2*re((v.H*w)[0]))
    s=sp.Symbol('s',real=True)
    X=L-s*G
    y=2*re((X.H*K).trace())-(X.H*B*X).trace()-sum(b*b/a for a,b in zip(aa,bb))
    z=2*s*(sum(a*t for a,t in zip(aa,p))-c+W)-s*s*(c-sum(a*t*t for a,t in zip(aa,p)))
    same(y,z+2*s*re(((s*v-L*f).H*w)[0]))

def cuts(seed):
    # Doubly balanced, bidirectional, not reversible. The vector need not be a mode.
    r=Random(seed)
    n=11
    Q0=ones(n,n)-n*sp.eye(n)
    for _ in range(7):
        cycle=r.sample(range(n),r.randrange(3,n))
        for i,j in zip(cycle,cycle[1:]+cycle[:1]):
            Q0[i,j]+=2
            Q0[i,i]-=2
    z=Matrix([r.randrange(-3,4)+I*r.randrange(-3,4) for _ in range(n)])
    T=Q(2419,100)
    b=15
    y=-Q0*z
    same(sum(Q0*ones(n,1)),0)
    for k in range(1,n+1):
        val=re(sum(sp.conjugate((b+I*T)*z[i])*y[i] for i in range(k)))
        rhs=0
        for i in range(k):
            for j in range(i+1,n):
                q=(Q0[i,j]+Q0[j,i])/2
                J=Q0[i,j]-Q0[j,i]
                p=z[i].conjugate()*z[j]
                if j<k:
                    rhs+=q*b*abs(z[i]-z[j])**2-T*J*im(p)
                else:
                    rhs+=q*b*abs(z[i])**2-Q0[i,j]*(b*re(p)+T*im(p))
        same(val,rhs)
    for i in range(n):
        same(sum(Q0.row(i)),0)
        same(sum(Q0.col(i)),0)

if __name__=="__main__":
    print('SymPy',sp.__version__)
    for seed in (75,131,482):
        schur(seed)
        cuts(seed)
    print('PASS 3 exact complex Schur checks as polynomials in s, 33 exact cut checks')
