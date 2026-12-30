"""Independent binary64 checks for r=.99 and m=.5. No interval guarantees."""
from math import exp, expm1, fsum, log

r, m, K0 = .99, .5, .44
a, b = 1-r, -log(1-r)
U = b/(-log(1-m))
A = m*U-r
KU = A/(U-r)


def L(u):
    if abs(u) < .01:
        return (1+u/2+u*u/12-u**4/720+u**6/30240,
                .5+u/6-u**3/180+u**5/5040,
                1/6-u*u/60+u**4/1008)
    if u < 0:
        e, d = exp(u), expm1(u)
        return u*e/d, e*(d-u)/d**2, e*((u-2)*e+u+2)/d**3
    e, d = exp(-u), -expm1(-u)
    return u/d, (d-u*e)/d**2, e*(u-2+(u+2)*e)/d**3


def root(f, left, right):
    assert f(left) > 0 > f(right)
    for _ in range(64):
        mid = (left+right)/2
        if f(mid) > 0:
            left = mid
        else:
            right = mid
    return (left+right)/2


def base(x):
    t = b/x
    return -x*expm1(-t), 1-(1+t)*exp(-t), -t*t*exp(-t)/x


_, pU, dd = base(U)


def unit(xi):
    k = r/a*L(-xi)[0]
    h = k-xi

    def f(x):
        l, dl, ddl = L(k/x-h)
        q = k/(h+l)
        s = q/x
        p = s*s*dl
        return q, p, 2*s*(p-s)*dl/x - s*s*k*ddl/x**2

    return h, f


def details(xi,p):
    h, f = unit(xi)
    x = root(lambda u:f(u)[1]-p,1,2*U)
    q, _, ddx = f(x)
    S = (q-r)/(x-r)
    return S, (S-p)/((x-r)*(-ddx)), h, f, x


def triple(xi, p, K):
    S, _, h, f, x = details(xi,p)
    X = root(lambda u:base(u)[1]-p,1,3*U)
    S0 = (base(X)[0]-r)/(X-r)
    assert S0 < K < S and f(x)[0] > m*x
    t = (K-S0)/(S-S0)
    w0, w = a*(1-t)/(X-r), a*t/(x-r)
    u = x + (X-U)*w0/w
    assert f(u)[0] > m*u and w+w0 < 1
    assert abs(w0*(X-r)+w*(x-r)-a) < 1e-15
    assert abs(w0*(U-r)+w*(u-r)-a) < 1e-15
    loss = fsum([w0*(base(X)[0]-base(U)[0]),w*(f(x)[0]-f(u)[0])])/a
    return loss, h, x, u


def slope(xi):
    if unit(xi)[1](1)[1] <= pU:
        return 0.
    return details(xi,pU)[0]


if __name__ == "__main__":
    xi = root(lambda z:unit(z)[0]-9.42449348,0,b)
    loss, h, x, u = triple(xi, .1357388094, K0)
    print(f"test point: ratio={1-loss/K0:.15f}   x={x:.10f}   capped-allocation x={u:.10f}")
    assert abs(1-loss/K0-.9995057613894227)<1e-12

    # Locate a peak, without asserting that the grid certifies a global maximum.
    step = (b+4)/512
    j = max(range(1,512), key=lambda j:slope(b-step*j))
    left, right = b-step*(j+1), b-step*(j-1)
    for _ in range(65):
        l, u = (2*left+right)/3, (left+2*right)/3
        if slope(l)>slope(u):
            right = u
        else:
            left = l
    xi = (left+right)/2
    Ke, beta, h, _, x = details(xi,pU)
    C = 2/(27*(-dd)*(U-r)*(Ke-KU)*beta*beta)
    assert .4705495475 < Ke < .4705495477
    print(f"sampled maximum: Ke={Ke:.12f} h={h:.8f} beta={beta:.8f} C={C:.8f}")
    print("D      candidate loss / D^3     ratio to C")
    for D in (.01,.003,.001,.0003,.0001):
        loss = triple(xi,pU-2*D/(3*beta),Ke-D)[0]
        print(f"{D:.4f}   {loss/D**3:14.8f}      {loss/(D**3*C):11.8f}")
    assert abs(loss/(D**3*C)-1)<.02
