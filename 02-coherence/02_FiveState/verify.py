"""Run python verify.py. Fraction checks are exact. Spectral tests require NumPy."""
import os
for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[name] = "1"
from fractions import Fraction as F
import math
import numpy as np

def exact():
    # Machin's identity and pairs of successive alternating partial sums.
    def atan_pair(n):
        s = sum((F((-1)**j, (2*j+1)*n**(2*j+1)) for j in range(12)), F(0))
        return s, s + F(1, 25*n**25)
    al, au = atan_pair(5)
    bl, bu = atan_pair(239)
    pl, pu = F("3.1415"), F("3.1416")
    assert pl < 16*al-4*bu < 16*au-4*bl < pu
    a = F(1, 5)
    cl, cu = F(".130901"), F(".130902")
    ql, qu = F(".27527"), F(".27528")
    assert (40*cl-3)**2 < 5 < (40*cu-3)**2
    assert (a-cl)*ql**2 < cl/25 and (a-cu)*qu**2 > cu/25
    assert F(".442") < pl*a/(1-5*cl)-5*qu
    assert pu*a/(1-5*cu)-5*ql < F(".443")
    # Leading and quadratic terms of the polynomial comparison.
    lo = lambda m: 2*a*cl - qu**2 + 2*(a-cu)*ql*m
    hi = lambda m: 2*a*cu - ql**2 + 2*(a-cl)*qu*m
    assert hi(F(".443")) < 0
    assert lo(F(".617")) > 0
    assert lo(F(".442")) > -F(".007")
    assert cl+2*ql*F(".442")-(F(".5")-cl)*F(".442")**2 > F(".3")
    assert cl+2*ql*F(".442")-F(".1")*F(".617")**2 > 14*(a-cl)*qu
    # Cross-check of the older notebook's F' and F'' estimates.
    # F'(a)=-b+(c-a/2)*5q/(a-c).
    assert -F(".442")+(cu-a/2)*5*qu/(a-cu) < F(7,40)
    z = F(11,50)
    assert cl*(cl-z/4)**2 > 11**2 * (z-cl)**5
    assert F(11,100)*(1+F(6,100)*pu) < cl
    assert F(9,20) - 4*F(1,40)*F(11,2) < 0
    # Third moment extremizer with d=20h^2, four entries a+h, one a-4h.
    for h in (F(0),F(1,80),F(1,40),F(3,100),F(1,50)):
        d = 20*h*h
        w = [a+h]*4+[a-4*h]
        assert sum(w)==1 and sum(t*t for t in w)==a+d
        assert sum(t*(t-a)**2 for t in w)==d*(a-3*h)
    print("PASS exact rational checks of both proof routes")

def polygons(rng, c):
    count = neg = narrow = 0
    worst = 0.
    for n in range(3, 31):
        for k in range(120):
            if k < 10:
                z = np.exp(2j*np.pi*np.arange(n)*(k+1)/n)
                if (k+1) % n == 0:
                    continue
            else:
                z = rng.normal(size=n)+1j*rng.normal(size=n)
                if k % 9 == 0:
                    z[1] = z[0]
                if k % 7 == 0:
                    z = z[np.argsort(np.angle(z))]
            z -= z.mean()
            zz = np.roll(z,-1)
            ell = np.abs(zz-z)
            L = ell.sum()
            B = ell@ell
            Q = np.vdot(z,z).real
            w = ell[ell > 0]/L
            x = w@w
            d = x-.2
            tau = w@((w-.2)**2)
            signed = np.vdot(z,zz).imag
            A = abs(signed)
            y = 2*A/L**2
            angle = (w*w)@(1/np.tan(np.pi*w))
            q = 1/(5*math.tan(math.pi/5))
            b = math.pi/5/math.sin(math.pi/5)**2 - 5*q
            assert A*A <= B*(Q-B/4) + 1.e-11*Q*L*L
            assert y <= angle + 1.e-12
            assert angle <= q-b*d-tau+1.e-12
            if 0 <= d <= .025:
                narrow += 1
                assert .175*d-7*d*d <= tau+1.e-12
            assert (x-c)*y*y <= c*x*x+1.e-12
            ratio = A**2/(L**2*Q)
            assert ratio <= c+1.e-12
            worst = max(worst,ratio)
            count += 1
            neg += int(signed < 0)
    print(f"PASS polygons={count}, negative signed area={neg}, narrow range={narrow}, max={worst:.15f}")

def spectra(rng, c):
    count = modes = 0
    max_real = max_pseudo = 0.
    for n in range(3, 16):
        for k in range(45):
            pi = rng.uniform(.1,1,n)
            pi /= pi.sum()
            f = np.zeros((n,n))
            # Positive oriented cycle flows plus a symmetric component.
            for j in range(1 + k%5):
                v = rng.permutation(n)[:n if j==0 else int(rng.integers(3,n+1))]
                f[v,np.roll(v,-1)] += rng.uniform(.2,3.)
            back = rng.uniform(.01,1,(n,n))
            back *= (f+f.T>0) if k%3 else 1
            f += back + back.T
            np.fill_diagonal(f,0)
            assert np.allclose(f.sum(0), f.sum(1))
            G = f/pi[:,None]
            G -= np.diag(G.sum(1))
            assert np.max(np.abs(pi@G)) < 1.e-11
            a, b = f[np.triu_indices(n,1)], f.T[np.triu_indices(n,1)]
            ok = (a+b)>0
            a,b = a[ok],b[ok]
            sigma = (a-b)@np.log(a/b)
            pseudo = 2*((a-b)**2/(a+b)).sum()
            assert sigma > pseudo > 0
            vals,vecs = np.linalg.eig(G)
            count += 1
            for idx,v in enumerate(vals):
                r,om = -v.real,v.imag
                if om < 1.e-8:
                    continue
                z = vecs[:,idx]
                V = pi@(np.abs(z)**2)
                D = .5*(f*np.abs(z[:,None]-z[None,:])**2).sum()
                W = np.imag(np.vdot(z,f@z))
                assert abs(D-r*V) < 1.e-10*max(1,D)
                assert abs(W-om*V) < 1.e-10*max(1,abs(W))
                real = pi.min()*om**2/(r*sigma)
                ps = pi.min()*om**2/(r*pseudo)
                assert real <= ps+1.e-13 and ps <= c+1.e-12
                modes += 1
                max_real,max_pseudo=max(max_real,real),max(max_pseudo,ps)
    print(f"PASS networks={count}, positive-frequency modes={modes}, max real={max_real:.12f}, max pseudo={max_pseudo:.12f}")

def rings(c):
    print("five-state ring, bias=(a-b)/(a+b)")
    print("bias        omega/r         normalized real     normalized pseudo")
    for bias in [.95,.5,.1,.01,.001,.0001,.00001]:
        phi=2*math.pi/5
        # Normalize a+b=1 and use atanh for the logarithm.
        om=bias*math.sin(phi)
        r=1-math.cos(phi)
        sigma=2*bias*math.atanh(bias)
        real=om**2/(5*r*sigma)
        ps=om**2/(5*r*(2*bias**2))
        assert abs(ps-c)<2.e-15 and real<c
        print(f"{bias:8.5f}   {om/r:14.10f}  {real:18.14f}  {ps:18.14f}")
    assert abs(real-c)<5.e-12
    assert max(range(3,500),key=lambda n:math.cos(math.pi/n)**2/n)==5
    print("PASS homogeneous rings n=3,...,499 (first harmonic, weak-driving limit)")

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that assertions are enabled")
    print("NumPy",np.__version__, "seed",20261226)
    rng=np.random.default_rng(20261226)
    c=(3+math.sqrt(5))/40
    exact()
    polygons(rng,c)
    spectra(rng,c)
    rings(c)
