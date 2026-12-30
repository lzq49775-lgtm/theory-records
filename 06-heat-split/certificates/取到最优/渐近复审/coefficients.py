"""Exact coefficient checks for the asymptotic referee report. SymPy only.
No imports from the source project. No searches over finite network sizes.
"""
import sympy as s
from sympy import Rational as Q
if not __debug__:
    raise RuntimeError("Use python without -O")

def eq(a, b):
    assert s.simplify(a-b)==0, (a,b)
def jet(f, x, n=2):
    return [s.simplify(s.diff(f,x,k).subs(x,1)) for k in range(n+1)]
w = s.sqrt(2)
K = 3-2*w
A = 4-1/(2*K)
chi = s.simplify(80*K*A/243)
eq(chi,(920-640*w)/243)
a,al,t = s.symbols('a al t',positive=True)
fa = 2*a*(1+t*a)/((1+a)*(1+(2-t)*a))
fa0 = fa.subs(t,0)
L = (1+3*t)*(al*t+(1-al)*fa)/(2*al)
L1 = s.diff(L,t).subs(t,0)/L.subs(t,0)
L2 = s.diff(L,t,2).subs(t,0)/(2*L.subs(t,0))
base = {a:1/w,al:Q(1,2)}
b = 8-A
m = (3*(b-3)+1-1/w)/2-b*b/8
W = (3-w)/2
eq(fa0.subs(base),2*K)
eq(L1.subs(base),b)
eq(s.diff(L1,a).subs(base),1+K)
eq(s.diff(L1,al).subs(base),2/K)
eq(L2.subs(base)/2-b*b/8,m)
eq((al+(1-al)*2*a/(1+2*a)).subs(base),W)
logR = s.log(2*al*(1-al)*fa0)/2
for x,h in ((a,3*K-1),(al,-4)):
    eq(s.diff(logR,x).subs(base),0)
    eq(s.diff(logR,x,2).subs(base),h)
eq(s.diff(logR,a,al).subs(base),0)
print("PASS. Physical-parameter gradients and Hessian.")

# Exact marginal equation. eta=e/u, h=1/j=e^2/v.
e,u,v,Z = s.symbols('e u v Z',positive=True)
eta = e/u
h = e*e/v
X = Z + eta*Z**2/3 + Q(11,72)*eta**2*Z**3-h*Z/2
y = eta*X
# Numerator needs terms through degree four before division by eta^2.
def trunc(expr, k):
    return s.series(expr,e,0,k+1).removeO().expand()
E = trunc(s.exp(-y),4)
mult = 1+trunc(y-h*y*y/2,4)
eq(trunc(2*(1-mult*E),4),eta**2*Z**2)
eq(trunc(1-E,3),eta*(Z-eta*Z**2/6-eta**2*Z**3/72-h*Z/2))
print("PASS. Scaled matching equation and secant through second order.")

x = s.symbols('x',positive=True)
R = x**(-Q(3,2))/2
F = 2*x*R/(1+R)
G = -x*F*s.sqrt(R*(1+3*R))/(1+R)
G = G/(-G.subs(x,1))
f = jet(F,x,4)
g = jet(G,x,3)
assert f == [Q(2,3),0,-Q(1,3),Q(7,6),-Q(47,12)]
assert g == [-1,-Q(3,10),Q(47,50),-Q(2471,1000)]
print("PASS. f0/f1 derivatives after scaling v=r*x.")

# x=v/r, z=Z/r^2, U=u_0(v)^2/r^2. Use r^3=4*K.
z = x*x*R
U = z*(1+3*R)/(3*A)
curvature = (1+K)**2/(4*(1-3*K))+(1/K+A)**2/4
# n,d are coefficients relative to the leading numerator/denominator.
# n1 and d1 below are divided by u0, n2 and d2 are multiplied by r.
n1 = b/2-z/(6*U)
d1 = (4+R*(b/2+z/(3*U)))/(1+R)
n2 = 4*K*(m*U-b*z/6-z**2/(72*U))-1/(2*x)-x*W/(2*z)
d2 = (4*K*(4*U+R*(m*U+b*z/3+11*z*z/(72*U)))-R/(2*x))/(1+R)
L = F*(n2-d2-4*K*U*d1*(n1-d1)+4*K*U*curvature/(2*(1+R)))
l0,l1,l2 = jet(L,x)
eq(l0,(4594-5333*w)/6885)
eq(l1,(11312-9779*w)/22950)
eq(l2,(-464434+368253*w)/229500)
print("PASS. L(1), L'(1), L''(1):",l0,l1,l2)

p0 = -g[1]/f[2] # p = p0*C
q = s.simplify(-(l1+chi*(f[3]*p0**2/2+g[2]*p0))/f[2])
phi2 = s.simplify(l0+chi*(p0*g[1]+p0**2*f[2]/2))
eq(p0,-Q(9,10))
eq(q,(-21141+12797*w)/7650)
eq(phi2,(8113-7781*w)/6885)

# Denominator Psi*(V-eV'/2). Store the e coefficient divided by C/r,
# and the e^2 coefficient multiplied by r.
psi1 = p0*f[3]+g[2]
D1 = s.simplify(psi1+p0*f[2]/2)
D2 = s.simplify(q*f[3]+l2+chi*(p0**2*f[4]/2+p0*g[3]+p0*psi1/2))
eq(D1,Q(1,25))
eq(D2,(-151828+100201*w)/57375)
# B0 = 2r, B1 is the linear coefficient divided by C.
B1 = s.simplify((Q(1,2)-2*D1)/f[2])
B2 = s.simplify(-(chi*D1*B1+2*D2)/f[2])
eq(B1,-Q(63,50))
eq(B2,(-314604+208018*w)/19125)
eq(B1-2*p0,Q(27,50))
eq((p0+B1)/3+p0/2,-Q(117,100))
beta = (B1-2*p0)*s.sqrt(chi)
constant = s.simplify(B2-2*q-2-(B1-2*p0)*p0*chi/2)
eq(constant,(-76518+43931*w)/6375)
for name,val in (("q",q),("Phi_2",phi2),("beta",beta),("c",constant)):
    print(name,"=",val,"~",s.N(val,20))
print("PASS. Continuous crossing offset. Integer rounding needs the analytic proof.")
