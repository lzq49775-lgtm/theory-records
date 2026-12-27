"""Finite LP bounds for the joint frontier, plus a numerical three-unit example.

Purely diagnostic floating-point solver. The rigorous checks live in
certificate.py. Python 3.11+, NumPy, SciPy. No network or file writes.
"""
import os
for var in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS",
            "BLIS_NUM_THREADS","NUMEXPR_NUM_THREADS"):
    os.environ[var] = "1"
from math import exp, expm1, log1p, sqrt, fsum
from warnings import filterwarnings
import numpy as np
from scipy.optimize import linprog, brentq, OptimizeWarning

filterwarnings("ignore", message="Unrecognized options.*threads.*", category=OptimizeWarning)


def L(z):
    """L and marginal kernel, avoiding removable singularities."""
    if abs(z) < .002:
        zz = z*z
        return (1+z/2+zz*(1/12+zz*(-1/720+zz/30240)),
                .5+z*(1/6+zz*(-1/180+zz/5040)))
    if z < 0:
        e, t = exp(z), expm1(z)
        return z*e/t, e*(t-z)/(t*t)
    e, t = exp(-z), -expm1(-z)
    return z/t, (t-z*e)/(t*t)


class Unit:
    """delta = b minus nominal log terminal difference ratio. None means infinity."""
    def __init__(self, r, m, delta):
        self.r, self.b = r, -log1p(-r)
        self.delta = delta
        self.sat = delta is None
        if self.sat:
            self.nom, self.cap = 0., r/m
            return
        z = self.b-delta
        self.k = r*L(-z)[0]/(1-r) if delta else self.b
        self.h = self.k-z if delta else 0.
        self.nom = r*r*L(z)[1]
        top = self.b/(-log1p(-m))
        self.cap = (brentq(lambda u:self.power(u)[0]-m*u,1.,top+1e-9)
                    if delta else top)

    def power(self, u):
        if self.sat:
            return min(u,self.r), float(u < self.r)
        e, de = L(self.k/u-self.h)
        f = self.k/(e+self.h)
        return f, (f/u)**2*de

    def x(self, p):
        if self.sat:
            return self.r
        return brentq(lambda t:self.power(t)[1]-p, 1e-11,
                      self.b/sqrt(p)+1., xtol=5e-14)

    def support(self, p, cap=False):
        if self.sat:
            return p*(1-self.r)
        if p == 0 and not cap:
            return self.k/L(self.h)[0]-self.r
        x = self.x(p) if p else self.cap
        if cap:
            x = min(self.cap,x)
        return self.power(x)[0]-self.r-p*(x-1)


def solve_net(terms, pmax, cap=False):
    """Exact common-price problem up to root-finding error, including kinks."""
    terms = [(w,u) for w,u in terms if w > 0]
    def demand(p):
        return fsum(w*(min(u.cap,u.x(p)) if cap else u.x(p))
                    for w,u in terms)-1
    lo = 1e-14
    if demand(lo) <= 0:
        # Saturated donor under a binding cap can return the surplus at price 0.
        assert cap or all(u.sat for w,u in terms)
        p = 0.
    else:
        p = brentq(demand,lo,pmax+1e-9,xtol=1e-14)
    return p,fsum(w*u.support(p,cap) for w,u in terms)


def lp(A, c, g):
    n = len(c)
    out = linprog(c, A_ub=-A, b_ub=np.full(len(A),-g),
                  A_eq=np.ones((1,n)), b_eq=[1.], method="highs-ds",
                  options={"primal_feasibility_tolerance":1e-10,
                           "dual_feasibility_tolerance":1e-10, "threads":1})
    if not out.success:
        raise RuntimeError(out.message)
    return out


def mesh(r,m,g,n):
    """Each price slice is an LP. See README for the convergence argument."""
    b, d = -log1p(-r), -log1p(-m)
    U, star = b/d, b/(b/r-1)
    assert U > star
    M = 1-(b/r)*exp(1-b/r)
    gmax = (1-r)*M
    assert 0 < g < gmax
    pmax, pU = r*r*L(b)[1], m*m*L(d)[1]
    # Refine both the moderate parameter range and the unbounded tail.
    delta = [8.*j/n for j in range(n+1)]
    delta += [8./(1.-j/n) for j in range(1,n)] + [None]
    units = [Unit(r,m,t) for t in delta]
    alpha = np.array([u.nom for u in units])
    prices = np.unique(np.r_[np.linspace(0,pmax,n//2+1), np.linspace(0,pU,n+1), M])
    zs = np.linspace(0,pU,n+1)
    D = np.array([[u.support(p) for u in units] for p in prices])
    E = np.array([[u.support(z,True) for u in units] for z in zs])
    Dmax = np.maximum(D[:,:-1],D[:,1:])
    old_low = g
    # Continuous h, z relaxed to rectangles. Lower bound in exact arithmetic.
    for j,z in enumerate(zs[:-1]):
        Emin = np.where(alpha[1:] >= zs[j+1], E[j+1,1:],
                        np.where(alpha[:-1] <= z, E[j,:-1], 0.))
        lower = lp(Dmax,Emin,g)
        old_low = min(old_low,lower.fun)
    # On the grid, minimize E(z) with unbounded-flow prices separated by cuts.
    upper = g
    witness = None
    for j,z in enumerate(zs):
        A = D
        for it in range(32):
            trial = lp(A,E[j],g)
            if trial.fun >= upper:
                break
            net = [(w,u) for w,u in zip(trial.x, units) if w > 0]
            price, gain = solve_net(net,pmax)
            if gain >= g-4e-10 or it == 31:
                mix = max(0.,(g-gain)/(gmax-gain)) if gain < g else 0.
                # Add a maximizer in case the sampled price constraints
                # permitted a slightly too small true unrestricted gain.
                v = (1-r)/(star-r)
                top = v*E[j,0]+(1-v)*E[j,-1]
                bound = (1-mix)*trial.fun+mix*top
                if bound < upper:
                    upper = bound
                    witness = (z,price,gain,mix,net)
                break
            A = np.vstack([A,[u.support(price) for u in units]])
    return old_low,upper,witness


def main():
    r,m,g = .99,.5,.0044
    print("Floating point diagnostics only. See certificate.py for rigorous results.")
    print("r=.99 m=.5 g=.0044")
    print("n   lower LP/g    upper LP/g   z_grid   free price   g_before_mix   mix")
    for n in (16,32,64,128):
        lo,hi,net = mesh(r,m,g,n)
        assert net is not None and lo <= hi+1e-8 and hi < g
        z,p,gain,mix,terms = net
        print(n,*(f"{t:.11f}" for t in (lo/g,hi/g,z,p,gain,mix)))
    print("Uncorrected final grid candidate: (b - nominal log ratio, weight)")
    for w,u in terms:
        print("inf" if u.sat else u.delta, f"{w:.13g}")
    # Direct independent finite three-unit verification with exact-moment weights.
    b = -log1p(-r)
    units = [Unit(r,m,b-v) for v in (4.605,3.285,-200.)]
    x = [u.x(.14) for u in units]
    B = [u.power(t)[0]-r for u,t in zip(units,x)]
    weights = np.linalg.solve(np.array([[1.,1.,1.],x,B]),[1.,1.,g])
    assert min(weights)>0
    net = list(zip(weights,units))
    pmax = units[0].nom
    p0,gg = solve_net(net,pmax)
    z0,qq = solve_net(net,pmax,True)
    assert abs(gg-g)<1e-12 and qq/gg<.999781
    print(f"Finite witness: p={p0:.10f} z={z0:.10f} g={gg:.12f} q/g={qq/gg:.12f}")
    print("PASS")


if __name__ == "__main__":
    main()
