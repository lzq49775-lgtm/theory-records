"""Conservative thresholds in the proof of (19) for n >= 10**36.
Only checks rational inequalities. No enumeration of network sizes.
"""
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError("Use python without -O")

N=10**36
E=F(1,10**6)
assert N*E**6==1
K,L=F('.17157'),F('.17158')
V,W=F('.882'),F('.883')
assert (3-K)**2>8>(3-L)**2
assert V**3<4*K<4*L<W**3

# E1, all 0<e<=E. Divide out positive powers of e from differences.
assert W+4*E**2<2
assert (1-2*E**4)*2/(1+E)>1
assert 3+2*E**3+E**4<4
assert E**5<3/(1+3*E)
assert (1+2*E**5)/(2*K)+2<5
assert 1+3*E<2 and 1+E<2
assert 4+1+30*E<6 and 5+4+40*E<10
assert 2/V<3 and 4*E<2
assert (W+E**2)*W*(1+6*E)/2<F('.4')
assert 12-1-12*E-36*E**2>10
# C_R/(e^5/2) <= (1+6e)/[(1-.5e^3)(1-e^2/V)]
assert (1+7*E)*(E**2/2+E/V)<1
assert (1+6*E)*E<V
M=5*10**11
assert (2*V/3)*(1-10*E)>M*E**2
assert F('.99997')*32*K/27>F('.2')

# E2, E3, E4, E5, E6
assert F('.99997')*K/(K+F(1,N))>F('.999969')
assert F('.99997')-1/(K*N)>F('.999969')
r,R=F('.495'),F('.505')
for u in (r,R):
    assert 27*u/(4*(1+u)**3)<F('.999969')
assert F('.999969')*(1+F('.000063')/2)>1
assert 8*K-F(4,3)>F('.039') and 8*L<F('1.4')
assert F('.000031')*F('1.4')/F('.039')<F('.002')
assert 3*(F(1,3)-F('.002'))**2+F('.039')>(1+3*F('.002'))*2*L
t=F('.00004')
q=(1-t)/(1+t)
assert q>F('.9999')
assert F('.99997')*K>F('.4')**2
S=4*10**17
assert S**2==F('.4')**2*N
assert 2*K/t>8500 and 4*K/(1+3*t)>F('.6')
assert F(1,8500)+1/(F('.6')*N)<F('.00012')
x,X=F('.491'),F('.509')
assert max(x*(F('1.00012')-x),X*(F('1.00012')-X))<F('.99997')/4
assert x/X>F('.96')
assert F('1.96')<1/X<1/((1-t)*x)<F('2.05')
assert F('.00012')/x<F('.00025') and x-F('.00025')>F('.49')
assert F('.00053')/F('.49')<F('.0011')
assert F('.9989')*F('.9999')>F('.998')
assert 1/(1+F('.998')*S)<F('.0001')
y,Y=F('1.30'),F('1.53')
for k in (y,Y):
    assert k/(K*(1+k)*(2+k))<F('.9989')
assert 2*K*(1+y)*F('.9989')>F('.788')
assert 2*L*(1+Y)/(1-t)<F('.869')
assert Y/(1-t)<F('1.531')<1+q
assert F('1.531')/(1-F('1.531')*t)<F('1.532')
assert F('1.532')*t<F('.00007')
assert F('.0011')*F('.869')<F('.001')
assert q*(1+q)/12>F('.15')
assert F('.15')*F('.23')**2*F('.13')>F('.001')
assert y/2-F('.23')/2==F('.535')
assert (1-F('1.531')*t)*(1+q)*F('.1')>F('.199')
assert F('1.99')*F('.199')**2*y/F('3.531')**3>F('.001')

# E7 and signs of admissible variations.
assert F('.96')*F('.998')-F(1,8500)>F('.95')
assert F('.788')-F('.00007')>F('.787')
assert F('2.05')*(1+F(1,M))<F('2.06')
assert 1/(F('.95')*2*K)<4
assert (1-F(3,S))/(2*L)>F('2.8')
assert (1+F(1,M))/((1-F('.00007')/F('.788'))*2*K*F('.9989'))<3
assert F('.999')-3*t>F('.99')
assert (1/(1-t)+F(1,M))/F('.998')<F('1.01')
assert F('.99')*q/2>F('.4')
assert 18/(F('.39')**3*10**18)<F('.2')
assert 1-F('1.531')*t>F('.999')
assert F('.212')*(t+F('.5'))<F('.107')
assert F('.212')/F('.9')<F('.236')
assert min(F('.499')-3*F('.107'),F('.999')-3*F('.236'))-F('2.02')/S>F('.17')
assert 4*t*(3*F('.0001')+F('2.02')/S)<F('.001')

# Exclusion of a receiver with all ratios equal to one.
assert F(27,32)*F('.99')**2*F('.2')>F('.16')>4*t
assert 9*t<8
assert 1+1/R>F('2.98') and 1+(1+F(1,M))/r<F('3.021')
assert F('.000063')/(1-F('.000063'))<F('.000064')
assert 2*F('.99993')*(1-F('.000063'))>F('1.999')
assert F('3.021')/F('1.999')+F(1,M)<F('1.52')
assert r*F('1.96')*F('.99993')*F('1.49')>F('1.44')
assert R*F('2.05')*F('1.52')<F('1.58')
assert F('1.48')*F('2.8')*F('1.44')*F('.2')/2>F('.596')
assert F('.99')/F('1.58')>F('.626')>F('1.5')*F('.404')
print("PASS. Rational inequalities for the two-parameter formula at n >= 10^36.")
print("Analytic proof required. No claim of a first threshold or of exact rounding at this n.")

# Independent verification of the two-rise witness in the adjacent review.
# Interpolate these polynomial inequalities on a tensor-product grid. The
# degree bounds are 22 and 5. Positive Bernstein coefficients certify the
# whole rectangle. No network, symbolic package, or external file is used.
from math import comb
from functools import lru_cache

@lru_cache(None)
def matrix(n):
    # Bernstein coefficients of binomial(n*x,r), r=0,...,n
    cols=[]
    poly=[F(1)]
    for r in range(n+1):
        cols.append([sum(c*F(comb(i,j),comb(n,j))
                         for j,c in enumerate(poly) if j<=i)
                     for i in range(n+1)])
        new=[F(0)]*(r+2)
        for i,c in enumerate(poly):
            new[i]-=c*r/(r+1)
            new[i+1]+=c*n/(r+1)
        poly=new
    return cols

def bern(row):
    # Values at x=i/n -> forward differences -> Bernstein coefficients.
    cols=matrix(len(row)-1)
    diffs=[]
    while row:
        diffs.append(row[0])
        row=[b-a for a,b in zip(row,row[1:])]
    return [sum(c*d for c,d in zip(col,diffs)) for col in zip(*cols)]

def polys(X,U):
    e=2*X/43
    beta=F(7,8)
    a=F(7,10)
    v=beta+(2*U-1)*e**2
    x=(v-e**2)*beta*e
    Ad=1+3*e/2
    An=1-v*e**4-3*e**6-2*e**5*Ad
    B=4*a*(1+a*e/2)
    C=(1+a)*(1+(2-e/2)*a)
    lo=(v+e**2)*beta**2*(1-2*x/3)
    hi=lo+(v+e**2)*beta**2*x*x/4
    Dn=(B-e*C)*Ad+hi*C*An
    Dd=(1-e/2)*(B*An-2*e**7*C*Ad)
    Zd=v*(1-beta*e**3)
    h=F('.57624')-F('.4')*e**2
    gap=(2*beta*(1-x/2)*Dd-(e**2+h)*Dn)*Zd-h*beta*Dd
    return An,lo*An-2*e*Ad,B-hi*e**6*C,B-2*e*C,Dd,gap

def review():
    assert 10**8*F(2,43)**6>1
    values=[[polys(F(i,22),F(j,5)) for j in range(6)] for i in range(23)]
    for p in range(6):
        first=[bern([value[p] for value in row]) for row in values]
        assert min(min(bern(col)) for col in zip(*first))>0
    print("PASS. n >= 10^8 witness. Six polynomials, 828 positive Bernstein coefficients.")

review()
