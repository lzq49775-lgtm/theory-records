"""Independent floor audit. Standard library, exact Fraction arithmetic, no exp().

Root search uses r directly. Its only transcendental operation is log by
a rational atanh series. No code is imported from the project.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
import re


def require(test, label):
    if not test:
        raise ArithmeticError(label)


@dataclass(frozen=True)
class Box:
    l: F
    u: F

    def __post_init__(self):
        require(self.l <= self.u and type(self.l) is type(self.u) is F, 'interval')

    def __neg__(self):
        return Box(-self.u, -self.l)

    def __add__(self, other):
        y = box(other)
        return Box(self.l + y.l, self.u + y.u)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        y = box(other)
        p = (self.l*y.l, self.l*y.u, self.u*y.l, self.u*y.u)
        return Box(min(p), max(p))

    __rmul__ = __mul__

    def __truediv__(self, other):
        y = box(other)
        require(y.l*y.u > 0, 'interval divisor')
        return self * Box(1/y.u, 1/y.l)

    def __rtruediv__(self, other):
        return box(other) / self


def box(x):
    return x if isinstance(x, Box) else Box(F(x), F(x))


B = 1 << 352
N = 116
require(2*B*9 < 8*(2*N+1)*3**(2*N+1), 'series tail below 1/B')


def log12(y):
    """1 <= y <= 2. Enclose 2*atanh(z) with 0 <= z <= 1/3."""
    require(1 <= y <= 2, 'reduction')
    z = (y-1)/(y+1)
    p, q = z.numerator, z.denominator
    low, high = B*p//q, -(-B*p//q)
    pp, qq = p*p, q*q
    l = u = 0
    for j in range(1, 2*N, 2):
        l += low//j
        u += -(-high//j)
        low = low*pp//qq
        high = -(-high*pp//qq)
    return Box(F(2*l, B), F(2*u+1, B))


LOG2 = log12(F(2))


@lru_cache(maxsize=16384)
def logpt(y):
    require(y > 0, 'log input')
    if y < 1:
        return -logpt(1/y)
    n = y.numerator.bit_length()-y.denominator.bit_length()
    n -= int(y < (1 << n))
    return n * LOG2 + log12(y/(1 << n))


def ln(y):
    v = box(y)
    return Box(logpt(v.l).l, logpt(v.u).u)


def free_signal(r):
    b = -ln(1-r)
    d = b/r - 1
    H = b-d
    return ln(1+d+d*H) - d


def signal(r, alpha):
    a, q = 1-r, 1-alpha*r
    b, h = -ln(a), ln(q/a)
    return (1-alpha)*b - h*(q+h)/(1+h)


def bracket(fn, lo, hi, bits=210):
    require(fn(lo).l > 0 and fn(hi).u < 0, 'initial signs')
    for _ in range(bits):
        m = (lo+hi)/2
        f = fn(m)
        if f.l > 0:
            lo = m
        elif f.u < 0:
            hi = m
        else:
            raise ArithmeticError('uncertain sign')
    require(fn(lo).l > 0 and fn(hi).u < 0, 'final signs')
    return Box(lo, hi)


def plateau():
    r = bracket(free_signal, F(7, 10), F(4, 5))
    a, b = 1-r, -ln(1-r)
    d = b/r-1
    H = b-d
    E = 1+d+d*H  # exp(d) at the stationary point only
    alpha = (1-1/E)/r
    s = b/d
    weight = a/(s-r)
    gain = weight*(s*alpha-1)
    h, delta, q, k = H, 1-alpha, 1/E, 1-H
    # Differentiate W in the (r,delta) coordinates, not Phi in (b,delta).
    J = (q+2*h+h*h)/((1+h)*(1+h))
    hr, hd = delta/(a*q), r/q
    Wr = delta/a + alpha*h/(1+h) - J*hr
    Wd = b - r*h/(1+h) - J*hd
    rd = -Wd/Wr
    dh, dk = hd + hr*rd, (r-b)/(r*r)*rd
    C = k*(dh+dk)/2
    require(Wr.u < 0 and rd.u < 0 and min(dh.l, dk.l, C.l) > 0, 'critical curvature')
    return alpha, r, h, 100*gain, weight, s, C


@lru_cache(maxsize=128)
def active(alpha):
    require(CRITICAL.u < alpha < 1, 'active alpha')
    r = bracket(lambda t: signal(t, alpha), F(7, 10), 1-F(1, 2**36))
    b, c = -ln(1-r), -ln(1-alpha*r)
    require((c-b/r+1).l > 0, 'active before free contact')
    s = b/c
    weight = (1-r)/(s-r)
    gain = weight * (s*alpha-1)
    require(0 < weight.l <= weight.u < 1 and s.l > 1 and gain.l > 0, 'active geometry')
    return r, 100*gain, weight, s


def floor_digits(y, digits):
    return (y*10**digits)//1


def dec(n, digits):
    sign = '-' if n < 0 else ''
    i, j = divmod(abs(n), 10**digits)
    return f'{sign}{i}.{j:0{digits}d}'


def display(z, digits=16):
    return '['+dec(floor_digits(z.l, digits), digits)+', '+dec(-floor_digits(-z.u, digits), digits)+']'


def witness(alpha, target):
    # All parameters in the printout are exact. N0 and nu are normalized.
    # Compute a rational receiver rate safely below b/c at the rounded r.
    peak_r = active(alpha)[0]
    r = F(floor_digits(peak_r.l, 12), 10**12)
    a = 1-r
    b, c = -ln(a), -ln(1-alpha*r)
    s = F(floor_digits((b/c).l, 12)-1, 10**12)
    w = a/(s-r)
    require(0 < w < 1 and 0 < r < 1 < s and (1-w)*r + w*s == 1, 'flow')
    N0 = nu = 10**14
    hot_end = 1-r/nu
    K = r*ln(hot_end/a)/(hot_end-a)
    z = K*(1/s-F(1, nu))
    require(z.l > c.u > 0 and nu > s, 'receiver outlet')
    # Donor B=a exp(-N0), K=r*N0/(a-B)>r*N0/a, F(r)>r-r*a/N0.
    # Receiver R(s)>1-exp(-z)>alpha*r. No numerical exp needed.
    floor_pct = 100*(w*(alpha*s-1) - (1-w)*a/N0)
    require(floor_pct > target, 'finite witness')
    return dec(floor_digits(r, 12), 12), dec(floor_digits(s, 12), 12), dec(floor_digits(floor_pct, 14), 14)


def validate_shown(z, printed):
    n = F(1, 2*10**8)
    expect = F(printed.rstrip('%'))
    require(expect-n < z.l and z.u < expect+n, ('table rounding', printed))


def compare_saved(block, results):
    intervals = re.findall(r'\[([0-9.]+), ([0-9.]+)\]', block)
    require(len(intervals) == len(results), 'archive length')
    for (l, u), result in zip(intervals, results):
        require(F(l) < result.l <= result.u < F(u), ('archived enclosure', l, u))


def main():
    global CRITICAL
    folder = Path(__file__).resolve().parents[1] / '保底极值'
    text = (folder/'README.md').read_text(encoding='utf-8')
    raw = (folder/'certify.txt').read_text(encoding='utf-8')
    tables = [[s.strip() for s in row.strip('|').split('|')] for row in text.splitlines()
              if row.startswith('| ') and row.rstrip().endswith('|') and re.search(r'\d', row)]
    fw = [row for row in tables if len(row)==4]
    inv = [row for row in tables if len(row)==2]
    require(len(fw) == 14 and len(inv) == 8, 'published table sizes')
    fixed = plateau()
    CRITICAL = fixed[0]
    print('Root in r by bisection, dyadic atanh logs only. Units of gain are percentage points.')
    print('alpha_c', display(CRITICAL, 30), 'C', display(fixed[-1], 30))
    print('Forward table: alpha, r, G (%), weight')
    for i, (label, *shown) in enumerate(fw):
        if i == 0:
            values = fixed[1], fixed[3], fixed[4]
        else:
            a = F(label.rstrip('%'))/100
            values = active(a)[:3]
        for z, row in zip(values, shown):
            validate_shown(z, row)
        print('plateau' if not i else label, *(display(z, 12) for z in values))
    saved, inverse = raw.split('Inverse thresholds')
    blocks = saved.strip().split('\n\n')
    require(len(blocks) == 16, 'saved peaks')
    compare_saved(blocks[0], fixed)
    for block in blocks[1:]:
        compare_saved(block, active(F(block.split()[1])))
    print('PASS 14 displayed rows and 67 archived enclosures (7 + 15*4).')
    archived = {F(t): (F(lo), F(hi)) for t,lo,hi in
                re.findall(r'(?m)^([0-9.]+) \[([0-9.]+), ([0-9.]+)\]', inverse)}
    require(len(archived)==8, 'inverse archive')
    print('Inverse table: target (%), sufficient floor (%), G at sufficient floor (%), G one step below (%)')
    print('Witness per lower step: r, s, rigorous lower bound for the finite gain (%)')
    for t, label in inv:
        target = F(t.rstrip('%'))
        high = F(label.rstrip('%'))/100
        low = high-F(1, 10**8)
        left, right = archived[target]
        require(low < left < right < high and right-left == F(2, 10**37), 'inverse rounding')
        require(active(left)[1].l > target > active(right)[1].u, 'narrow inverse bracket')
        g_high, g_low = active(high)[1], active(low)[1]
        require(g_high.u < target < g_low.l, 'inverse grid test')
        print(t, label, display(g_high), display(g_low))
        print('  witness', *witness(low, target))
    print('PASS 8 narrow brackets, 16 neighboring grid values and 8 finite witnesses.')


if __name__ == '__main__':
    main()
