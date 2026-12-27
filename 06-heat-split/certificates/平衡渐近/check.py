"""Reproduce the checks in 平衡渐近.md. Run with python -B check.py.
Requires mpmath 1.3.0. No network access, file writes or device interfaces.
"""
from mpmath import mp

mp.dps = 85
one = mp.mpf(1)
tiny = mp.mpf("1e-50")
u_star = mp.findroot(lambda u: mp.expm1(u) - 2*u, (1, 2))
sigma = (-mp.expm1(-u_star))**2/u_star


def close(a, b, tol=tiny):
    assert abs(a-b) <= tol*max(one, abs(a), abs(b)), (a, b)


def fmt(x, digits=12):
    return mp.nstr(x, digits)


def band(mode, c):
    return mp.log(c) if mode == "LMTD" else 2*(c-1)/(c+1)


class Model:
    def __init__(self, mode, c, k):
        self.mode, self.c, self.k = mode, c, mp.mpf(k)
        self.delta = band(mode, c)
        assert 0 < self.k
        self.a = self.k/(self.k+self.delta)
        self.rho = self.k/(1+self.k)
        self.M = self.rho/(1+self.rho)
        self.q = 1-self.rho
        capped = min(self.k, self.delta)
        self.f = -mp.expm1(-capped) if mode == "LMTD" else 2*capped/(2+capped)

    def thermal(self, s):
        """r(s), F'(s), L'(xi)."""
        s = mp.mpf(s)
        v = self.k*(1/s-1)
        if self.mode == "AMTD" or v == 0:
            L, Lp = 1+v/2, one/2
        else:
            b = -mp.expm1(-v)
            L, Lp = v/b, (b-v*mp.exp(-v))/b**2
        r = self.k/(s*(self.k+L))
        return r, r*r*Lp, Lp

    def alternate_r(self, s):
        """Independent elimination of the terminal-ratio equation."""
        if self.mode == "AMTD":
            return 2*self.k/(self.k+(2+self.k)*s)
        if s == 1:
            return self.rho
        E = mp.expm1(self.k*(one/s-1))
        return E/(E+(1-s))

    def p(self, ell):
        return self.M*ell + (self.rho/2-self.M)*(1-(-self.rho)**ell)/(1+self.rho)

    def chi(self, n):
        return 1 - (1-(1-self.rho/2)*self.q**(n-1))/self.p(n)

    def c_block(self, n):
        """Common hot inlet 1. Sum the score recurrence including its last term."""
        rho, q = self.rho, self.q
        beta = -rho*(1+q)/2
        bn = self.M + beta*q**n + (-self.M-beta)*(-rho)**n
        return self.M*(n-(1+q)*(1-q**n)/(2*rho)+bn)

    def block(self, n, s):
        """Common hot inlet 1. Return outlet and marginal."""
        r, fp, _ = self.thermal(s)
        temp = 1-(1-r)**n
        return temp, temp-n*(1-r)**(n-1)*(r-fp)

    def donor(self, ell, t):
        """One unit rise at t. Return nominal outlet, terminal marginal, nominal score."""
        r, _, lp = self.thermal(t)
        B = 1-self.rho/r
        T = 1-B*self.q**(ell-1)
        m = 1-(1-r*lp)*(1-r)**(ell-1)
        P = (1-B)*self.p(ell) + B*self.rho*mp.fsum(
            self.q**(j-1)*self.p(ell-j) for j in range(1, ell))
        return T, m, P

    def receiver(self, ell, z):
        """One unit rise at 1. Return average gain and terminal marginal."""
        r, fp, _ = self.thermal(z)
        u, j = 1-r/self.rho, ell-1
        T = 1-u*(1-r)**j
        m = T-(r-fp)*((1-r)**j/self.rho+j*u*(1-r)**(j-1))
        return (z*T-1)/(z-1), m

    def peak(self):
        r, _, lp = self.thermal(self.a)
        p, q = 1-r, self.q
        A, B = 1-r*lp, 1-self.rho/r

        def increase(j):
            return A*(1-p)*(p/q)**j-B*(1-q)-A*B*(q-p)*p**j

        lo, hi = -1, 1
        while increase(hi) > 0:
            hi *= 2
        while hi-lo > 1:
            mid = (hi+lo)//2
            if increase(mid) > 0:
                lo = mid
            else:
                hi = mid
        E = (1-A*p**hi)/(1-B*q**hi)
        y = one if E <= 2 else E/(2*(E-1))
        return hi+1, E, y, y*(y+(1-y)*E)

    def constants(self):
        W = self.peak()[-1]
        return (mp.sqrt(sigma*self.f*(1-self.a))/2,
                mp.root(8*self.f*(1-self.a)**2*W/27, 3))

    def direct(self, H, s):
        """Actual stage recursion in flow order. Derivative by independent differentiation."""
        def run(v):
            r = self.alternate_r(v)
            temp = b = C = mp.mpf(0)
            for hot in H:
                old = temp
                temp += r*(hot-old)
                b = r*((old+temp)/2-b)
                C += b
            return temp, C

        s = mp.mpf(s)
        return (*run(s), mp.diff(lambda v: v*run(v)[0], s))

    def ratio(self, s):
        r = self.alternate_r(s)
        return (1-s*r)/(1-r)


def threshold(mode, c):
    lo, hi = mp.mpf(0), band(mode, c)
    for _ in range(210):
        mid = (lo+hi)/2
        if Model(mode, c, mid).peak()[1] > 2:
            lo = mid
        else:
            hi = mid
    m = Model(mode, c, hi)
    ell, E, *_ = m.peak()
    close(E, 2)
    return hi, ell


def check_formulas(m):
    """Compare closed forms with direct recursions and the alternative heat law."""
    peak, E, y, W = m.peak()
    r0, _, lp = m.thermal(m.a)
    A, B, p, q = 1-r0*lp, 1-m.rho/r0, 1-r0, m.q
    close(E, max((1-A*p**i)/(1-B*q**i) for i in range(2*peak+50)))
    close(m.ratio(m.a), m.c)
    close(m.ratio(one), 1)
    for s in (m.a, (m.a+1)/2, one, mp.mpf("1.1"), mp.mpf("1e12")):
        r, fp, _ = m.thermal(s)
        close(m.alternate_r(s), r)
        close(mp.diff(lambda v: v*m.alternate_r(v), s), fp)
        assert 1/m.c-tiny <= m.ratio(s) <= m.c+tiny

    for ell in (1, 2, 3, 9, 31):
        close(m.c_block(ell), m.direct([one]*ell, one)[1])
        for s in (m.a, one, mp.mpf("3.5")):
            T, C, der = m.direct([one]*ell, s)
            T2, der2 = m.block(ell, s)
            close(T, T2)
            close(der, der2)
        for t in (m.a, (m.a+1)/2, one):
            H = [1/m.alternate_r(t)]+[one]*(ell-1)
            T, P, _ = m.direct(H, one)
            T2, ml, P2 = m.donor(ell, t)
            close(T, T2)
            close(P, P2)
            close(ml, m.direct(H, t)[2])
            assert ml/T <= E+tiny
            assert ell*(ml/T-1) <= B/m.rho+tiny
            assert P <= m.M*ell*T+tiny
        for d in map(mp.mpf, ("1e-9", "0.2", "2", "75", "1e7")):
            H = [1/m.rho]+[one]*(ell-1)
            T, _, der = m.direct(H, 1+d)
            h, mu = m.receiver(ell, 1+d)
            close((T*(1+d)-1)/d, h)
            close(der, mu)
            gamma = -mp.log1p(-h)
            assert d*gamma <= m.f*m.p(ell)/m.M+tiny
            assert mu >= h*h/2-tiny
            assert h*h <= sigma*gamma+tiny
    previous = mp.mpf(0)
    for n in range(1, 101):
        chi = m.chi(n)
        assert previous-tiny <= chi <= m.rho*n/(1+m.rho*n)+tiny
        if n <= 2:
            close(chi, 0)
        previous = chi


def bisect_zero(func, lo, hi):
    assert func(lo) > 0 and func(hi) < 0
    for _ in range(215):
        mid = (lo+hi)/2
        if func(mid) > 0:
            lo = mid
        else:
            hi = mid
    return (lo+hi)/2


def family(m, n, interior, direct_check=False):
    assert m.k <= m.delta
    ell_star, E, y, W = m.peak()
    T, md, P = m.donor(ell_star, m.a)
    if not interior:
        y = one
    J = (1-y)/T
    TD = y*m.block(n, one)[0]+1-y
    at, am = m.block(n, m.a)
    low = y*at+J
    donor_m = y*am+J*md
    C = y*m.c_block(n)+J*P
    ell_est = (mp.root(8*(1-m.a)**2*W*n/m.f**2, 3) if interior
               else mp.sqrt((1-m.a)*u_star*n/m.f))
    ell = int(mp.nint(ell_est))
    assert 1 <= ell <= n and ell_star <= n
    H = C/m.c_block(ell)
    if interior:
        def diff(d):
            return H*m.block(ell, 1+d)[1]-donor_m
        d0 = 2*(1-m.a)*n*y/ell
        hi = 2*d0
        while diff(hi) >= 0:
            hi *= 2
        d = bisect_zero(diff, mp.mpf(0), hi)
        close(H*m.block(ell, 1+d)[1], donor_m)
    else:
        d0 = d = m.f*ell/u_star
    x = (1-m.a)/d
    close(x+1, m.a+x*(1+d))
    close(H*m.c_block(ell), C)
    assert 1/m.c <= m.ratio(1+d) < 1
    R0 = TD+x*H*m.block(ell, one)[0]
    R1 = m.a*low+x*H*(1+d)*m.block(ell, 1+d)[0]
    G = R1/R0-1
    coef = m.constants()[int(interior)]
    scaled = G/(mp.root(n, 3) if interior else mp.sqrt(n))
    factor = mp.root(m.chi(n)**2, 3) if interior else m.chi(n)
    assert scaled <= coef*factor+tiny

    if direct_check:
        hot = [y]*n
        hot[-ell_star] += J/m.alternate_r(m.a)
        for i in range(n-ell_star+1, n):
            hot[i] += J
        receiver = [H]*ell
        T2, C2, _ = m.direct(hot, one)
        low2, _, derivative = m.direct(hot, m.a)
        TR, CR, _ = m.direct(receiver, one)
        endR, _, terminal = m.direct(receiver, 1+d)
        close(TD, T2)
        close(C, C2)
        close(C, CR)
        close(derivative, donor_m)
        close(low2, low)
        close(T2+x*TR, R0)
        close(m.a*low2+x*(1+d)*endR, R1)
        if interior:
            close(terminal, derivative)
    return ell, d/d0, G, scaled, scaled/coef


def sparse_example(m):
    """Fixed-n three-atom support. Perturb both sides, solve the matching equation again."""
    n = 14
    t, z = mp.mpf("0.97"), mp.mpf("1.10")
    table = [m.donor(ell, t) for ell in range(1, n+1)]
    def source(temp):
        T, derivative, P = temp
        return derivative/P
    donor_hi, donor_lo = source(table[0]), source(table[-1])
    target = m.receiver(1, z)[1]/m.p(1)
    assert donor_lo < target < donor_hi
    u = (target-donor_lo)/(donor_hi-donor_lo)
    alpha = [u]+[mp.mpf(0)]*(n-2)+[1-u]
    beta = [one]+[mp.mpf(0)]*(n-1)
    Dg = mp.fsum(w*(T-t)/((1-t)*P) for w, (T, _, P) in zip(alpha, table))
    DC = mp.fsum(w*T/((1-t)*P) for w, (T, _, P) in zip(alpha, table))
    Rg = m.receiver(1, z)[0]/m.p(1)
    RC = 1/((z-1)*m.p(1))
    psi = (Rg-Dg)/(DC+RC)
    assert psi > 0
    print(f"Sparse n={n}, t={fmt(t)}, z={fmt(z)}, D(length 1) weight={fmt(u)}")
    print("  limiting gain", fmt(psi, 17))
    previous = mp.inf
    for eps in map(mp.mpf, ("1e-4", "1e-9", "1e-15")):
        da = [(1-eps)*w+eps/n for w in alpha]
        rb = [(1-eps)*w+eps/n for w in beta]
        donor_m = mp.fsum(w*source(v) for w, v in zip(da, table))
        def diff(v):
            return mp.fsum(w*m.receiver(i, v)[1]/m.p(i)
                           for i, w in enumerate(rb, 1))-donor_m
        z1 = bisect_zero(diff, (1+z)/2, 2*z-1)
        def hot_list(rises, ref):
            out, h = mp.mpf(0), []
            for delta in reversed(rises):
                assert delta > 0
                h.append(out+delta/m.alternate_r(ref))
                out += delta
            return h
        HD = hot_list([w/P for w, (_, _, P) in zip(da, table)], t)
        HR = hot_list([w/m.p(i) for i, w in enumerate(rb, 1)], one)
        TD, CD, _ = m.direct(HD, one)
        TR, CR, _ = m.direct(HR, one)
        low, _, md = m.direct(HD, t)
        end, _, mr = m.direct(HR, z1)
        close(CD, 1)
        close(CR, 1)
        close(md, mr)
        x = (1-t)/(z1-1)
        G = (t*low+x*z1*end)/(TD+x*TR)-1
        assert abs(G-psi) < previous and abs(G-psi) < 10*eps
        previous = abs(G-psi)
        print("  eps", fmt(eps), "new z", fmt(z1, 17), "gain", fmt(G, 17))


def all_k(mode, c):
    delta = band(mode, c)
    if mode == "LMTD":
        optimum = mp.findroot(lambda k: 2*mp.expm1(k)-k-delta, delta)
    else:
        optimum = 2*delta/(1+mp.sqrt(1+4*delta))
    K2 = mp.sqrt(sigma*(1-1/c)/8)
    close(K2, Model(mode, c, delta).constants()[0])
    best = Model(mode, c, optimum)
    close(best.peak()[-1], 1)
    K3 = best.constants()[1]
    print("all k: k*", fmt(optimum, 18), "K2", fmt(K2, 18), "K3", fmt(K3, 18))
    # Independently evaluate admissible flows even for k >> delta.
    samples = [delta*i/100 for i in range(1, 101)] + [
        delta/10**9, optimum, delta*(1+mp.mpf("1e-12")), 2*delta, one, 2*one, 1000*one]
    for k in samples:
        m = Model(mode, c, k)
        local2, local3 = m.constants()
        assert local2 <= K2+tiny and local3 <= K3+tiny
        if k <= delta:
            ratio = m.alternate_r(m.a)/m.rho
            assert m.peak()[1] <= ratio**2/(2*ratio-1)+tiny
        else:
            close(m.peak()[-1], 1)
        for frac in (one/5, mp.mpf("0.99999999")):
            u = min(delta, k)*frac
            z = k/(k-u)
            r = m.alternate_r(z)
            exact = -mp.expm1(-u) if mode == "LMTD" else 2*u/(2+u)
            close((z-1)*r/(1-r), exact)
            assert 0 < r*z < 1 and 1/c < m.ratio(z) < 1
            h, mu = m.receiver(9, z)
            assert mu >= h*h/2-tiny
            assert -(z-1)*mp.log1p(-h) <= exact*m.p(9)/m.M+tiny
    print("cross-threshold parameter samples", len(samples), "OK")


def near_threshold(mode, c):
    delta = band(mode, c)
    i, _, _, _ = Model(mode, c, delta).peak()
    print("right limit: D | n=D^2 | ell | added donor weight | G | ratio to bound")
    for power in (4, 8, 12, 16):
        D, n = 10**power, 10**(2*power)
        model = Model(mode, c, delta*(1+one/D))
        t, z = model.a, one+D
        b, E, f0 = 1-t, model.peak()[1], 1-1/c
        ell = int(mp.nint(mp.sqrt(2*D*b*E)/f0))
        T, mu, P = model.donor(i, t)
        low, donor_block_mu = model.block(n, t)
        end, receiver_mu = model.block(ell, z)
        CR = model.c_block(ell)/receiver_mu
        donor_block_score = model.c_block(n)/donor_block_mu
        added = (CR-P/mu)/(donor_block_score-P/mu)
        assert 0 < added < 1
        close(CR, added*donor_block_score+(1-added)*P/mu)
        close(model.ratio(t), c)
        close(model.ratio(z), 1/c)
        x = b/D
        R0 = ((1-added)*T/mu + added*model.block(n, one)[0]/donor_block_mu
              + x*model.block(ell, one)[0]/receiver_mu)
        R1 = t*((1-added)/mu+added*low/donor_block_mu)+x*z*end/receiver_mu
        G = R1/R0-1
        ratio = G/mp.sqrt(D*b*E/2)
        assert 0 < ratio <= model.chi(n)+tiny
        print(f"  1e{power} 1e{2*power}", ell, fmt(added), fmt(G), fmt(ratio))
    assert abs(ratio-1) < mp.mpf(".0001")


def main():
    print("mpmath dps", mp.dps)
    print("u*", fmt(u_star, 20), "sigma", fmt(sigma, 20))
    for mode in ("LMTD", "AMTD"):
        print("\n", mode, sep="")
        for c in (mp.sqrt(2), mp.mpf("1.01")):
            delta = band(mode, c)
            k0, ell = threshold(mode, c)
            print("c", fmt(c), "delta", fmt(delta, 18), "k0", fmt(k0, 18), "ell*", ell)
            all_k(mode, c)
            for k in (delta, delta*mp.mpf("0.8"), delta/10, delta/1000):
                check_formulas(Model(mode, c, k))
        print("direct stage temperatures, derivatives, scores, peaks, finite bounds OK")
        c = mp.sqrt(2)
        near_threshold(mode, c)
        sparse_example(Model(mode, c, ".25"))
        for k in (band(mode, c), mp.mpf(".05")):
            m = Model(mode, c, k)
            ell, E, y, W = m.peak()
            print("k", fmt(k), "a", fmt(m.a), "ell*", ell, "E", fmt(E),
                  "y", fmt(y), "W", fmt(W))
            K2, K3 = m.constants()
            print("K2", fmt(K2, 15), "K3", fmt(K3, 15))
            for interior in (False, True):
                print("interior" if interior else "arbitrary",
                      " n | ell | d/d0 | G | G/n^power | ratio to leading term")
                for power in (3, 6, 9, 12, 18):
                    values = family(m, 10**power, interior, direct_check=power == 3)
                    print(f"  1e{power}", *(fmt(x) for x in values))
                assert abs(values[-1]-1) < mp.mpf(".001")
    print("\nAll sampled checks passed. The universal bounds use the analytic proof.")


if __name__ == "__main__":
    main()
