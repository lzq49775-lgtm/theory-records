"""Independent Hessian proof and rational constants for the outlet bound.
Python 3.10+ standard library only. Does not call hessian.py or read its log.

Uses jets of products N,D, the quotient rule, and coefficients in the
tensor Bernstein basis after an affine change to unit boxes.
"""
from fractions import Fraction as F
from math import comb, prod
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Keep assertions enabled.")


def constants():
    # z/2 < .1735. Below the letter b denotes the upper bound for log(sqrt(2)).
    b=F(347,1000)
    t=F(1,3)
    assert t+t**3/3+t**5/(5*(1-t*t))<b
    assert 2-2/F(1415,1000)<F(59,100) and F(1415,1000)**2>2
    assert 2*(F(1415,1000)-1)==F(83,100)
    y=b/2
    low=F(1,6)/(1+y*y/(6*(1-y*y/20)))**3
    assert low>F('.164') and F(1,2)+b/6<F('.558')
    assert 1+b/2+b*b/12<F('1.184') and 1-b/2+F('.082')*b*b>F('.836')
    assert (2+b*b/6)/12<F('.169')
    for m,n,j,k,J,K in [(F(1),F('1.184'),80,160,100,198),
                        (F('.836'),F(1),66,132,84,167)]:
        assert m*F('.164')>F(k,1000) and n/6<F(K,1000)
        assert m*F('.082')>F(j,1000) and n/12<F(J,1000)
    a=F('.442')
    assert a*(1-a/2)/(1+F('.59')*a)>F('.273')
    assert 1-F('.5')-F('.59')*F('.5')**2/2>0  # increasing on [.442,.5]
    assert F('.082')*F('.836')>F('.068')
    # Avoid any rounded square roots in (9).
    u,v=F('.355'),F('.443')
    assert 4*u*v>(1/(72*F('.0088'))-u-v)**2
    p=F('.38')
    assert 1-F(2,7)*p*b*F('.558')>F('.978')
    assert F('.5')*(1-F(5,7)*F('.5'))<F('.322')
    assert F('.558')*(1-F(5,7)*F('.558'))<F('.336')
    assert F(2,7)*p/2*(F('.328')-p*(F('.169')+F('.4')*(F('.322')+F('.336')/F('.978'))))>F('.0088')
    assert F(1,1000)**3/(27*100)>F(1,10**13)
    print("PASS. Rational slack, low-outlet exclusion and eigenvalue floor.")


zero=(0,0,0,0,0)


class P(dict):
    def __add__(self,other):
        res=P(self)
        for key,value in pol(other).items():
            res[key]=res.get(key,0)+value
            if not res[key]:
                del res[key]
        return res
    __radd__=__add__

    def __neg__(self):
        return P({k:-a for k,a in self.items()})

    def __sub__(self,other):
        return self+-pol(other)

    def __mul__(self,other):
        other=pol(other)
        res=P()
        for k,a in self.items():
            for h,b in other.items():
                j=tuple(t+u for t,u in zip(k,h))
                res[j]=res.get(j,0)+a*b
                if not res[j]:
                    del res[j]
        return res
    __rmul__=__mul__

    def divide(self,den):
        assert len(den)==1
        (v,a),=den.items()
        assert a==1
        assert all(all(i>=j for i,j in zip(k,v)) for k in self)
        return P({tuple(i-j for i,j in zip(k,v)):a for k,a in self.items()})


def pol(a):
    if isinstance(a,P):
        return a
    assert isinstance(a,int)
    return P({zero:a}) if a else P()


x,l,A,j,k=[P({tuple(int(n==i) for n in range(5)):1}) for i in range(5)]


def polynomials(s):
    # first coordinate log x, second coordinate log lambda.
    # A_1 = s x j, A_11 = s x(k-j).
    g=s*l*x
    N=s*A*(1+l)*(1+g)
    D=1+l+g*A
    Nu=s*A*(l+g+2*l*g)
    Nx=(1+l)*(x*j*(1+g)+l*x*A)
    Nuu=s*A*(l+g+4*l*g)
    Nxu=l*x*(j*(1+g)+(1+l)*s*x*j+(1+2*l)*A)
    Nxx=(1+l)*(x*(k-j)*(1+g)+2*s*l*x*x*j+l*x*A)
    Du=l+g*A
    Dx=g*A+l*x*x*j
    Dxx=Dx+l*x*x*k

    def q(nab,na,nb,dab,da,db):
        return D*D*nab-D*(da*nb+db*na+N*dab)+2*N*da*db

    B=q(Nxx,Nx,Nx,Dxx,Dx,Dx).divide(x)
    C=q(Nxu,Nx,Nu,Dx,Dx,Du).divide(l*x)
    E=q(Nuu,Nu,Nu,Du,Du,Du).divide(l*x)
    return E,B*E-l*C*C,B+l*E

@lru_cache(None)
def change(a,b,r,n,j):
    # Bernstein coefficient j of [a+(b−a)t]^r in degree n.
    tot=sum(F(comb(r,h)*a**(r-h)*(b-a)**h*comb(j,h),comb(n,h))
            for h in range(min(j,r)+1))
    return tot/1000**r


def limits(poly,box):
    degrees=tuple(max(indices[t] for indices in poly) for t in range(5))
    terms=poly
    for i,(a,b) in enumerate(box):
        new={}
        n=degrees[i]
        for indices,val in terms.items():
            r=indices[i]
            for j in range(n+1):
                out=indices[:i]+(j,)+indices[i+1:]
                new[out]=new.get(out,0)+val*change(a,b,r,n,j)
        terms=new
    count=prod(n+1 for n in degrees)
    assert len(terms)==count
    return count,min(terms.values()),max(terms.values())


def main():
    constants()
    for s in (1,-1):
        box=([(0,590),(0,1000),(442,500),(80,100),(160,198)] if s==1 else
             [(0,830),(0,1000),(500,558),(66,84),(132,167)])
        m=(F(61659,250000),F(184977,12500000 if s==1 else 15625000),
           F(11531229969,1250000000) if s==1 else F(530659,62500))
        for i,poly in enumerate(polynomials(s)):
            n,a,b=limits(poly,box)
            assert n==(48,2016,480)[i]
            assert (a if i<2 else b)==m[i],(s,i,a,b)
            assert (a>0 if i==0 else a>F(1,1000) if i==1 else b<100)
            print("branch",s,("h22","det","trace")[i],n,"min",a,"max",b)
    print("PASS. All 5088 exact coefficients, independent product/quotient derivatives, both signs.")


if __name__=="__main__":
    main()
