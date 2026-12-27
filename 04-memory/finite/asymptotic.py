"""Local stationary-point checks of the predicted large-budget asymptotic law."""
import mpmath as mp


def stationary(L):
    mp.mp.dps = 60 + int(L / 2)
    N = mp.exp(L)
    P = N*N
    log2 = mp.log(2)

    def modal(lam, w):
        def lobe(d):
            h = min(1/P, d/2)
            return (P/lam)*mp.expm1(-lam*h)*mp.expm1(-lam*(d-h))
        return lobe(w) - mp.exp(-lam*w)*lobe(1-w)

    def terms(a, z, u, v):
        b = N*z
        w, t = u/b, v/b
        A, B = -modal(a, w), modal(b, w)
        x, y = mp.exp(-a*t), mp.exp(-b*t)
        return A, B, x, y

    def loss(a, z, u, v):
        A, B, x, y = terms(a, z, u, v)
        D = (1+x)/B + (1+y)/A
        return 9*N*(mp.mpf(1)/3-(x-y)/D)

    def gradient(*values):
        return tuple(mp.diff(loss, values, tuple(int(i == j) for j in range(4)))
                     for i in range(4))

    initial = (L-log2, 2*L+log2, L+2*log2, L+2*log2)
    sol = tuple(mp.findroot(gradient, initial, tol=mp.mpf("1e-35"), maxsteps=30))
    a, z, u, v = sol
    b, w, t = z*N, u/(z*N), v/(z*N)
    assert 0 < a < b and 2/P < w < 1-2/P and t > 0
    A, B, x, y = terms(*sol)
    assert 0 < A < 1 and 0 < B < 1
    p = B*(1+y)/(A*(1+x)+B*(1+y))
    left, right = (1-p)*B-p*A, p*A*x-(1-p)*B*y
    assert min(left, right) > 0 and abs(left-right) < mp.mpf("1e-45")
    assert abs(a*x*(1+y)-b*y*(1+x)) < mp.mpf("1e-24")
    assert max(map(abs, gradient(*sol))) < mp.mpf("1e-24")
    return a-L, z-2*L, u-L, v-L, loss(*sol)-4*L


if __name__ == "__main__":
    print("mpmath", mp.__version__)
    print("L = log(sqrt(P)). Local stationary checks, not certified global values.")
    print(" L   a-L          z-2L          u-L           v-L          9*N*gap-4L")
    for level in (4, 8, 16, 32, 64, 128):
        vals = stationary(level)
        print(f"{level:3d}", *(f"{float(x):13.8f}" for x in vals), flush=True)
    c = mp.log(2)
    targets = (-c, c, 2*c, 2*c, 4+2*c)
    print("lim", *(f"{float(x):13.8f}" for x in targets))
    assert max(abs(v-w) for v, w in zip(vals, targets)) < mp.mpf(".05")
    print("Each gradient max norm < 1e-24. Signed margins positive, mismatch < 1e-45.")
