"""Diagnostic only. Solve each real crossing with the original two-atom
expressions and free scaled receiver logarithm X. No project imports.
Requires mpmath. This is not an integer certificate or a proof of optimality.
"""
from mpmath import mp

mp.dps = 150
w = mp.sqrt(2)
kap = 3-2*w
r = (4*kap)**(mp.mpf(1)/3)
ell = 2*r/3
A = 4-1/(2*kap)
B = 15*ell**2/16
tau = mp.sqrt(B/A)
C = 2*ell*mp.sqrt(A*B)/3
chi = C**2/r
p = -9*C/10
q = (-21141+12797*w)/7650
phi2 = (8113-7781*w)/6885
beta = 27*mp.sqrt(chi)/50
c = (-76518+43931*w)/6375

def scaled(e,j,T,a,u,X):
    # Integer j is fixed for each candidate. n varies continuously.
    # Both candidates use the + extension of the vanishing parity term.
    t = u*e
    k = e**-6-2-(j+1 if T else 0)
    Q = (1-t)/(1+t)
    rho = 1-Q
    s = mp.exp(-e*X/(u*j))
    R = 2*t*a/(1+t*a)
    E = Q**k
    pk = k*rho/(1+rho)-Q*(1+Q)*(1-E)/2-Q*rho**3*(1-rho**k)/(2*(1+rho)**2)
    TA = 1-E*(1-R)
    TB = t+(1-t)*R
    PA = (pk+R*(1-E*(1-R/2)))/TA
    PB = R*(t+(1-t)*R/2)/TB
    bA = 1/TA
    bB = 2*a/((1+a)*TB)
    lam = 2*(1-(1+j*(1-s))*s**j)/j
    alpha = (bB-lam*PB)/(bB-bA+lam*(PA-PB))
    P = alpha*PA+(1-alpha)*PB
    gD = (alpha*(TA-t)/((1-t)*TA)+(1-alpha)*R/TB)/P
    CD = 1/((1-t)*P)
    gR = 2*(1-s**j)/j
    CR = (1-s)/(s*j)
    return e**2*(gR-gD)/(CD+CR)

def crossing(j,T):
    e0 = mp.sqrt(r/j)
    a0 = 1/w
    X0 = r*r/2
    start = (1,a0,tau,X0,a0,tau,X0)
    def system(h,*args):
        e = h*e0
        def one(J,a,u,X):
            def target(*vars_):
                return scaled(e,J,T,*vars_)
            y = (a,u,X)
            return (target(*y),*[mp.diff(target,y,d) for d in
                                 ((1,0,0),(0,1,0),(0,0,1))])
        left = one(j-2,*args[:3])
        right = one(j,*args[3:])
        return ((left[0]-right[0])/e**2,*left[1:],*right[1:])
    sol = mp.findroot(system,start,solver='mdnewton',tol=mp.mpf('1e-100'))
    residual = max(map(abs,system(*sol)))
    if residual > mp.mpf('1e-90'):
        raise ArithmeticError(residual)
    e = sol[0]*e0
    gain = scaled(e,j,T,*sol[4:])/e**2
    return e**-6, e, gain, residual

print('Continuous crossings. Numerical stationarity only.')
print('j   (q_obs-q)   (Phi2_obs-Phi2)    (gap-3j-beta*sqrt(j)-c)   max_residual')
for j in (10**6,10**10,10**14,10**18):
    nI,e,g,resI = crossing(j,False)
    nT,_,_,resT = crossing(j,True)
    errors = [j-1-r/e**2-p/e-q, g-ell/e**2+C/e-phi2,
              nT-nI-3*j-beta*mp.sqrt(j)-c]
    print(j, *(mp.nstr(d,10) for d in errors),mp.nstr(max(resI,resT),4))
    if max(map(abs,errors))>50/mp.sqrt(j):
        raise ArithmeticError(errors)
