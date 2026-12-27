"""Sharp global gain under a branchwise cold outlet floor.

Python 3.10+, standard library. Uses the sibling fixed-grid arithmetic
in 等温界/verify.py. Decimal only proposes intervals. Each proposal must
pass independent integer tests, including every log and stationary point.
"""
from decimal import Decimal as D, localcontext
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path

spec = spec_from_file_location("grid", Path(__file__).resolve().parents[1]/"等温界"/"verify.py")
grid = module_from_spec(spec)
spec.loader.exec_module(grid)
Q, I, iv, check = grid.Q, grid.I, grid.iv, grid.check


def exp(y):
    t = grid.exp(y/32)
    for _ in range(5):
        t = t*t
    return t


def log(y):
    def endpoint(n, sign):
        z = iv(str((D(n)/D(Q)).ln())) + sign*iv("1e-95")
        return I(z.lo, z.lo) if sign < 0 else I(z.hi, z.hi)
    l, u = endpoint(y.lo, -1), endpoint(y.hi, 1)
    check(exp(l).hi < y.lo and exp(u).lo > y.hi, "log bracket")
    return I(l.lo, u.hi)


def candidate(delta):
    # Bisection only suggests a center. Failure of a guess is detected below.
    lo, hi = D(1), D(24)
    for _ in range(215):
        b = (lo+hi)/2
        x = b.exp()-1
        h = (1+delta*x).ln()
        if delta*b*(1+h) > h*(h+(1+delta*x)/(1+x)):
            lo = b
        else:
            hi = b
    return iv(str((lo+hi)/2)) + I(-Q//10**60, Q//10**60)


def sign_change(B, func):
    check(func(I(B.lo, B.lo)).lo > 0 and func(I(B.hi, B.hi)).hi < 0, "stationary signs")


def transition():
    b = iv("1.274510419457473674464444034076008824412211080556350281368748")+I(0, Q//10**60)

    def free_sign(b):
        a = 1/exp(b)
        t = b/(1-a)
        return (t-1)*(1-a*t) - (exp(t-1)-t)

    sign_change(b, free_sign)
    x = exp(b)-1
    a, k = 1/(1+x), b/x
    h = 1-k
    check(a.hi < iv("0.30").lo and h.hi < iv("0.51").lo, "analytic proof constants")
    delta = (exp(h)-1)/x
    g = (1-(b+k)/exp(b+k-1))/x
    s = b/(b+k-1)
    w = a/(s-1+a)
    # One-sided quadratic departure C*(alpha-alpha_c)^2.
    m = h/(exp(h)-1)
    mp = (1-m-h)/(exp(h)-1)
    kp = (1-k-b)/x
    ph = ((1-a)*m+a+(a+h)*(1+h)*mp)/((1+h)*(1+h))
    hb, hd = delta*(1+x)/exp(h), x/exp(h)
    Fb = kp + a*(m+h)/(1+h) - ph*hb
    bd = ph*hd/Fb
    htotal = hd + hb*bd
    coeff = k*(kp*bd + htotal)/2
    check(bd.hi < 0 < min(htotal.lo, coeff.lo), "transition derivatives")
    for name, z in [("alpha_c", 1-delta), ("r_c", 1-a), ("h_c", h), ("gain %", 100*g),
                    ("receiver weight", w), ("receiver rate", s),
                    ("quadratic coefficient (fraction)", coeff)]:
        print(name, z)
    return 1-delta


def peak(alpha, critical):
    delta = 1-iv(str(alpha))
    check(iv(str(alpha)).lo > critical.hi and delta.lo > 0, "high floor")
    B = candidate(1-alpha)

    def active_sign(b):
        x = exp(b)-1
        h = log(1+delta*x)
        return delta*b*(1+h) - h*(h+(1+delta*x)/(1+x))

    sign_change(B, active_sign)
    x = exp(B)-1
    h = log(1+delta*x)
    k, r = B/x, x/(1+x)
    check(h.lo > 0 and (1-k-h).lo > 0, "strictly binding")
    g = (h-delta*B)/(B+x*h)
    s = B/(B-h)
    w = (1-r)/(s-r)
    # Check the original chord expression, including the denominator r.
    f = s*(1-1/exp(B/s))
    error = g-(1-r)/r*(f-r)/(s-r)
    check(error.lo <= 0 <= error.hi and error.mag() < Q//10**48, "original chord")
    check(0 < w.lo < w.hi < Q and s.lo > Q and g.lo > 0, "physical ranges")
    return r, g, w, s


def run():
    critical = transition()
    prev_r, prev_g = iv(0), iv(1)
    for a in ("0.745", "0.75", "0.80", "0.85", "0.90", "0.95", "0.97", "0.98",
              "0.99", "0.995", "0.999", "0.9999", "0.99999", "0.999999", "0.999999999999"):
        r, g, w, s = peak(D(a), critical)
        check(prev_r.hi < r.lo and prev_g.lo > g.hi, "table monotonicity")
        prev_r, prev_g = r, g
        print("\nalpha", a, "\nr", r, "\ngain %", 100*g, "\nreceiver weight", w, "\nreceiver rate", s)
    print("\nInverse thresholds (target in % of nominal heat, floor as a fraction)")
    for target, guess in [
        ("6", "0.89741366215280220614084002043777931095"),
        ("5", "0.94104083720101945307510183710823645335"),
        ("4", "0.96649554909260507254698030324044309723"),
        ("3", "0.98254541349286593568941062845135316151"),
        ("2", "0.99252935709023815835330425890905511736"),
        ("1", "0.99808830854866651602059269826106122474"),
        ("0.5", "0.99948671430900611579807867223822971795"),
        ("0.1", "0.99997453502196172219901142854196066532"),
    ]:
        l, u = D(guess)-D("1e-37"), D(guess)+D("1e-37")
        check((100*peak(l, critical)[1]-iv(target)).lo > 0, "inverse lower")
        check((100*peak(u, critical)[1]-iv(target)).hi < 0, "inverse upper")
        print(target, I(iv(str(l)).lo, iv(str(u)).hi))
    print("PASS. Globality and uniqueness use the analytic proof in README.md.")


if __name__ == "__main__":
    with localcontext() as ctx:
        ctx.prec = 115
        run()
