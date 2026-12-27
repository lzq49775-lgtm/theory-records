"""Independent envelope evaluations and two-branch realizations for 过渡.md.
Run python -B transition.py. Uses mpmath 1.3.0 and local check.py, no I/O.
"""
import math
import random
from check import Model, band, bisect_zero, close, fmt, mp, one, sigma, u_star

mp.dps = 85
rng = random.Random(12262026)


def P(lam):
    if lam <= u_star:
        u = u_star
        return mp.sqrt(sigma*lam)/2, u, mp.sqrt(lam/u)
    u = mp.findroot(lambda w: mp.expm1(w)-w-lam,
                    (mp.log1p(lam), mp.log1p(lam)+1))
    return lam*mp.exp(-u), u, one


def Q(s, E):
    if s <= 1/mp.sqrt(2):
        return mp.root(4*s, 3)/3, one, 2*one, mp.root(2*s*s, 3)
    if s <= 1/mp.sqrt(E):
        return s/(1+s*s), one, 1/(s*s), one
    y = E/(s*mp.sqrt(E)+E-1)
    v = 1+(E-1)/(s*mp.sqrt(E))
    return s*E/(2*s*mp.sqrt(E)+E-1), y, v, one


def random_envelopes():
    """Check against unsimplified objective values at nonstationary points."""
    count = 0
    for lam in (mp.mpf("1e-6"), u_star/2, u_star, 2*u_star, 1e6*one):
        val, u, x = P(lam)
        close(val, x*(-mp.expm1(-u))/(1+x*x*u/lam))
        close(val, mp.sqrt(sigma*lam)/2 if lam <= u_star else lam/(1+u+lam))
        for _ in range(4000):
            v = 10**rng.uniform(-5, 3)
            a = rng.random()
            assert a*(-math.expm1(-v))/(1+a*a*v/float(lam)) <= float(val)+2e-15
            count += 1
    for E in (one, mp.mpf("1.07425"), mp.mpf("1.5"), mp.mpf("1.99999")):
        l, r = 1/mp.sqrt(2), 1/mp.sqrt(E)
        close(mp.root(4*l, 3)/3, l/(1+l*l))
        close(r/(1+r*r), r*E/(2*r*mp.sqrt(E)+E-1))
        for s in (mp.mpf(".00001"), l, (l+r)/2, r, 2*one, 10**6*one):
            val, y, v, x = Q(s, E)
            e = E-(E-1)*y
            close(val, s*y*v/x/(1+v))
            close(val, mp.sqrt(x*e*v)/(1+v))
            assert 0 < y <= 1+mp.eps*10 and 1-mp.eps*10 <= v <= 2+mp.eps*10
            for _ in range(4000):
                a = 10**rng.uniform(-6, 0)
                b = rng.random()
                w = 10**rng.uniform(-6, 6)
                ey = float(E)-(float(E)-1)*b
                obj = min(float(s)*b*w/a, math.sqrt(a*ey*w))/(1+w)
                assert obj <= float(val)+2e-15
                count += 1
    print("Raw objective samples below envelopes", count)


def witness(mode, c, D, n, interior):
    f = 1-1/c
    delta = band(mode, c)
    m = Model(mode, c, delta*(1+one/D))
    b = 1-m.a
    close(b, one*D/(2*D+1))
    i, E, _, _ = m.peak()
    assert 1 < E < 2 and i <= n
    if interior:
        parameter = f*n*mp.sqrt(b/2)/(D*mp.sqrt(D))
        envelope, y, v, x = Q(parameter, E)
        upper = mp.sqrt(2*b*D)*envelope
        d0 = x*D
        ell0 = n*y*b*v/d0
        close(upper, f*ell0/(1+v))
        close(f*f*ell0**2/(2*d0), b*v*(E-(E-1)*y))
    else:
        parameter = f*b*n/(D*D)
        envelope, u, x = P(parameter)
        upper, y, d0 = D*envelope, one, x*D
        ell0 = u*d0/f
    # Nominal temperatures and scores of the two actual branches.
    T, md, Pshort = m.donor(i, m.a)
    J = (1-y)/T
    TD = y*m.block(n, one)[0]+J*T
    low = y*m.block(n, m.a)[0]+J
    donor_m = y*m.block(n, m.a)[1]+J*md
    C = y*m.c_block(n)+J*Pshort
    if interior:
        ell = int(mp.floor(ell0))
        while ell > 1 and C*m.block(ell, 1+d0)[1] > m.c_block(ell)*donor_m:
            ell -= 1
        H = C/m.c_block(ell)

        def eq(t):
            return H*m.block(ell, 1+t)[1]-donor_m

        assert eq(0) > 0 >= eq(d0)
        d = d0 if eq(d0) == 0 else bisect_zero(eq, mp.mpf(0), d0)
        close(H*m.block(ell, 1+d)[1], donor_m)
    else:
        ell, d = int(mp.nint(ell0)), d0
        H = C/m.c_block(ell)
    assert 1 <= ell <= n
    assert 0 < d <= D and 0 < y <= 1
    close(H*m.c_block(ell), C)
    xR = b/d
    close(xR+1, m.a+xR*(1+d))
    close(m.ratio(m.a), c)
    assert 1/c-mp.mpf("1e-50") <= m.ratio(1+d) <= 1
    R0 = TD+xR*H*m.block(ell, one)[0]
    R1 = m.a*low+xR*H*(1+d)*m.block(ell, 1+d)[0]
    gain = R1/R0-1
    assert gain <= upper+mp.mpf("1e-40")
    return parameter, ell0-ell, d/d0, upper, gain, upper-gain, gain/upper


def main():
    random_envelopes()
    for mode in ("LMTD", "AMTD"):
        for c in (mp.sqrt(2), mp.mpf("1.01")):
            f = 1-1/c
            Eref = Model(mode, c, band(mode, c)).peak()[1]
            print("\n", mode, " c=", fmt(c), " E(delta)=", fmt(Eref), sep="")
            print("Breakpoints (n/D^2, n/D^1.5, n/D^1.5)",
                  *(fmt(v) for v in (2*u_star/f, mp.sqrt(2)/f, 2/(f*mp.sqrt(Eref)))))
            for interior in (False, True):
                print("interior" if interior else "arbitrary",
                      " D | parameter | ell0-ell | d/d0 | upper | gain | difference | ratio")
                for exponent in (4, 8, 12):
                    D = 10**exponent
                    b = one*D/(2*D+1)
                    if interior:
                        factor = D*mp.sqrt(D)*mp.sqrt(2/b)/f
                        points = (1/mp.root(D, 4), one/4, 1/mp.sqrt(2),
                                  mp.mpf(".83"), 1/mp.sqrt(Eref), 2*one, mp.root(D, 4))
                    else:
                        factor = D**2/(f*b)
                        points = (1/mp.sqrt(D), one/4, u_star, 3*one, mp.sqrt(D))
                    for target in points:
                        n = int(mp.nint(factor*target))
                        values = witness(mode, c, D, n, interior)
                        print(f"1e{exponent}", *(fmt(v, 10) for v in values))
                        if exponent == 12:
                            assert abs(values[-1]-1) < mp.mpf(".001")
    print("\nAll sampled checks passed. Uniform bounded error follows from the proof.")


if __name__ == "__main__":
    main()
