"""Small independent rational checks for the compensated donor lemmas and run DP."""
from fractions import Fraction as F
from itertools import product
from math import factorial
import finite

if not __debug__:
    raise RuntimeError("Run without -O")

def donor(q,z):
    # Direct recurrence for a low-reference unit rise.
    t=(1-q)/(1+q)
    T,b,p=F(0),F(0),F(0)
    for i,u in enumerate(z):
        r=(1-q)*u
        low=r/(t+(1-t)*r/2)
        if i==0:
            # nominal outlet = r/low, also valid in the passive limit
            V=t+(1-t)*r/2
            mu=low/2
        else:
            V=T+r*(1-T)
            mu=mu+low*(1-mu)
        b=r*((T+V)/2-b)
        p+=b
        T=V
    return (T-t)/(1-t),mu,p

def compensation(q,w):
    e,j=w[0],sum(w[1:])
    return q/2 if e and j<=1 else q if not e and j==1 else F(0)

def check_weights():
    count=0
    for n in range(2,6):
        for q in [F(1,7),F(3,8),F(4,5)]:
            words=list(product([0,1],repeat=n))
            table={w:donor(q,w) for w in words}
            # Rational version of gamma using sqrt((1+q)*A/(nu*q))=1/3.
            nu=F(2,3)
            A=nu*q/(9*(1+q))
            gamma=nu*q*4/9
            for z in product([F(0),F(1,4),F(2,3),F(1)],repeat=n):
                h,mu,p=donor(q,z)
                total=H=U=P=C=improved=F(0)
                for w in words:
                    weight=F(1)
                    for v,b in zip(z,w):
                        weight*=v if b else 1-v
                    if not weight: continue
                    total+=weight
                    hw,uw,pw=table[w]
                    H+=weight*hw
                    U+=weight*uw
                    P+=weight*pw
                    charge=nu*compensation(q,w)
                    C+=weight*charge
                    if sum(w)==0: charge=(n-1)*A
                    if w[0]==0 and sum(w)==1: charge=gamma
                    improved+=weight*charge
                assert total==1 and H==h and p<=P
                assert 0<=nu*(mu-U)<=min(C,improved)
                count+=1
    print("Exact donor recurrence, ordinary and refined compensation:",count)

def check_runs():
    # Reconstruct each elementary polynomial by sampling direct thermal balances
    # and computing Newton forward differences. No use of the run recurrence.
    count=tests=0
    for n in range(4,9):
        D=n+2
        l,r=F(1,6),F(2,3)
        nodes=[l+(r-l)*i/D for i in range(D+1)]
        base=6
        # Bernstein coefficients from Newton coefficients in u=(q-l)/(r-l).
        # basis[j][k] = Bernstein coefficient of binom(D*u,j)
        from math import comb
        basis=[]
        poly=[F(1)]
        for j in range(D+1):
            basis.append([sum(poly[t]*comb(k,t)/comb(D,t) for t in range(min(j,k)+1)) for k in range(D+1)])
            poly=[(D*x-j*y)/(j+1) for x,y in zip([F(0)]+poly,poly+[F(0)])]
        target={}
        for w in product([0,1],repeat=n):
            if not sum(w):continue
            values=[2*q*donor(q,w)[2] for q in nodes]
            diff=[]
            while values:
                diff.append(values[0])
                values=[b-a for a,b in zip(values,values[1:])]
            for k in range(D+1):
                coef=sum(diff[j]*basis[j][k] for j in range(D+1))
                key=w[0],sum(w),k
                target[key]=max(target.get(key,coef),coef)
            count+=1
        programs=[finite.runs(n,e) for e in (0,1)]
        scale=factorial(D)*base**D
        for k,row in enumerate(finite.rows(n,l,r)):
            for e in (0,1):
                P=finite.maxscores(n,e,programs[e],row)
                assert set(P)==set(range(1,n+e))
                for m,score in P.items():
                    assert target.pop((e,m,k))*scale==score
                    tests+=1
        assert not target
    print("Direct thermal words and Bernstein maxima:",count,tests)

if __name__=="__main__":
    check_weights()
    check_runs()
    print("PASS. Finite diagnostics supplement the analytic proof.")
