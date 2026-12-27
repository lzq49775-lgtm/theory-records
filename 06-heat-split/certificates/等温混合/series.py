"""Exact series for the common supporting tangent. Requires SymPy >= 1.12.
The analytic and optimization arguments appear in 方差估计.md.
No numerical root finding is used here.
"""
import sympy as S
if not __debug__: raise RuntimeError('Do not disable assertions')
z,R = S.symbols("z R",positive=True)
r=R/(1+R)

# M(z)=z/(exp(z)-1).
m=1-z/2+z**2/12-z**4/720+z**6/30240
k=R*m
L=z+m
l,h,j,f=[S.diff(L,z,q) for q in range(1,5)]
assert S.series(m*(S.exp(z)-1)-z,z,0,8).removeO()==0
# 1/F(1+x) = 1/r + d[1] x + ... + d[4] x^4 + ...
d=[None,-l, l+k*h/2, -l-k*h-k**2*j/6, l+3*k*h/2+k*k*j/2+k**3*f/24]
v=[None]
def cut(p,n):
    return sum(S.factor(S.diff(p,z,t).subs(z,0)/S.factorial(t))*z**t for t in range(n+1))
for i in range(1,5):
    v.append(cut(-d[i]-r*sum(v[t]*d[i-t] for t in range(1,i)),4-i))

# F(1+x) = r + r^2 [L'(z)x - Bx^2/2 + Cx^3/6 + Dx^4/24] + O(x^5)
B,C,D=-2*v[2],6*v[3],24*v[4]
A,J,T=[S.factor(B.coeff(z,i)) for i in range(3)]
c,b=[S.factor(C.coeff(z,i)) for i in range(2)]
a,e=S.Rational(1,6),-S.Rational(1,180)
p2=S.factor(-a*J/(2*A)+c*a*a/(6*A**2))
E=r*a*a/(2*A)
E4=S.factor(r*((p2*p2+2*a*e+2*a*p2*J/A+a*a*((J/A)**2-T/A))/(2*A)+
    (-3*c*a*a*p2+b*a**3-3*c*a**3*J/A)/(6*A**3)+(c**2/(8*A**5)+D/(24*A**4))*a**4))
xc=S.factor(a/A)
x2=S.factor(-p2/A-a*J/A**2+c*a*a/(2*A**3))
w1=S.factor(-x2/(2*xc))
R0=S.sqrt(6)
def root(expr):return S.radsimp(S.factor(expr).subs(R,R0)).expand().collect(R0)
r2=root(-S.diff(E4,R)/S.diff(E,R,2))

# Check the implicit tangency equation and intercept using truncated polynomials.
x1=xc
x3=S.factor((e-J*x2-T*x1+c*x1*x2+b*x1**2/2+D*x1**3/6)/A)
# Stationarity coefficients of (F'-p)/r^2, for p/r^2=1/2+p2*z^2+O(z^4).
for v0 in [a-A*x1, -p2-A*x2-J*x1+c*x1**2/2,
           e-A*x3-J*x2-T*x1+c*x1*x2+b*x1**2/2+D*x1**3/6]:
    assert S.cancel(v0)==0
# Coefficients of [F(1+x)-F(1)-px]/r at the stationary x.
f2=a*x1-A*x1**2/2
f3=-p2*x1-J*x1**2/2+c*x1**3/6
f4=(a-A*x1)*x3-p2*x2+e*x1-A*x2**2/2-J*x1*x2-T*x1**2/2+c*x1**2*x2/2+b*x1**3/6+D*x1**4/24
for v0 in [r*f2-E,f3,r*f4-E4]:
    assert S.cancel(v0)==0
P=9*R**8+166*R**7+1569*R**6+8676*R**5+29140*R**4+59568*R**3+71604*R**2+45792*R+12096
assert S.cancel(E4+R*P/(2880*(R**2+4*R+6)**5))==0
assert root(S.diff(E,R))==0 and root(S.diff(E,R,2))<0
for value,target in [
    (E,(R0-2)/48),(E4,(1154-519*R0)/184320),
    (p2,(2*R0-1)/192),(x1,(2*R0-3)/12),
    (x2,(23-7*R0)/192),(w1,(3-5*R0)/96),(r2,(12+R0)/480)]:
    assert S.simplify(root(value)-target)==0
for name,expr in [('G2',S.factor(E)),('G4',E4),('p2',p2),('u1',x1),
                  ('u2',x2),('receiver weight shift',w1),('rho shift',r2)]:
    print(name,expr,'at sqrt6',root(expr))
print("PASS. Formal coefficients through degree 4, contact, weight and optimal-parameter shifts.")
