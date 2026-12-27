"""Supplementary cross-check with mpmath 1.3.0. No imports from verify.py."""
from mpmath import iv

iv.dps = 40
R = iv.mpf
C = R('0.4')
R0 = R('0.31')
D = 1-iv.sqrt(1-C)


def higher(x, y):
    return R([max(x.a, y.a), max(x.b, y.b)])


def supports(n):
    yield "small", 12, 0, 577, R(21)
    yield "high", R('21.62'), 0, 680 if n == 6 else 606, R('12.6') + R('21.62')/R('1.26')
    trace = [
        ('10.5', '17.05', '800 769 678 593 519 456 435 658'),
        ('13', '19.285', '800 799 713 631 557 492 437 598'),
        ('15', '20.97', '780 800 730 656 582 517 461 558'),
    ]
    for j, (b, goal, xs) in enumerate(trace, 1):
        gamma = R('.45')*(n-2)/n
        yield f'trace{j}', R(b), gamma, int(xs.split()[n-3]), R(goal)
    rho, beta, gap = R('1.22'), R('20.4'), R('.15')
    var = C*(10-n)/10 * (1-iv.sqrt(n)*R0/3)**2
    yield "radial", beta, 0, 594, 10*rho + beta*(1-gap*var)/rho + R('.003')


def check(n, label, beta, gamma, x_int, goal):
    x = R(x_int)/1000
    g = iv.ln((1+x)/(1-x))/(2*x)-gamma
    fp = 1/(1-x*x)-gamma
    a = 2*g*iv.sqrt(beta/fp)
    b = beta*(1-g/fp)/(2*x)
    eta = iv.pi/n
    # Split in normalized angular coordinate rather than in radians.
    stack = [(0, 1)]
    count = 0
    while stack:
        l, den = stack.pop()
        h = eta + R([l, l+1])/den*(iv.pi/2-eta)
        sn, cs = iv.sin(h), iv.cos(h)
        d = higher(R(0), (iv.cos(2*h-3*eta)-iv.cos(eta))/(iv.cos(eta)-iv.cos(3*eta)))
        p = iv.sqrt(iv.pi/h)
        if label == "radial":
            t = R0*p/2
            z = 2*t*(t+iv.sqrt(1+t*t))
            residual = []
            for u in (d, R(1), z):
                w = p*iv.sqrt(1+u)
                l_adj = higher(w-D*u/R0, (1-D)*w)
                e_adj = higher(1-C*u, 1-C)
                residual.append(a*l_adj + 2*b*sn*e_adj - goal*cs)
        else:
            residual = [a*p*iv.sqrt(1+d) + 2*b*sn - goal*cs]
        if all(r.a > 0 for r in residual):
            count += 1
        elif den > 10**9:
            raise ArithmeticError(n, label, h, residual)
        else:
            stack.extend([(2*l, 2*den), (2*l+1, 2*den)])
    return count


if __name__ == '__main__':
    total = leaves = 0
    for n in range(3, 11):
        for args in supports(n):
            if args[0] == 'small' and n == 10:
                continue
            leaves += check(n, *args)
            total += 1
    print(f'PASS {total} angle checks over {leaves} interval leaves')
