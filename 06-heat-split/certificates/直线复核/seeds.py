"""Optional high precision numerical seeds. No proof step imports this file."""
import mpmath as M

M.mp.dps = 102
e = M.exp
r = M.mpf(".99")
m = M.mpf(".1")
b = M.log(100)
U = b/M.log(M.mpf(10)/9)
A = m*U-r


def P(t): return 1-(1+t)/e(t)
def S0(t): return 1-b/e(t)/(b-r*t)
def D(t): return A*t/(b-r*t)
def N(t): return t/M.expm1(t)
def lam(v): return D(v)/(S0(v)-P(v))


def branches(a,t):
    h = a+99*N(-a)
    k = h-a
    def F(x): return k/(h+N(h-k/x))
    x = k/(h-t)
    return h,k,F,x


def cap(a,t,v):
    h,k,F,x = branches(a,t)
    q = M.findroot(lambda q:q+m*N(q)-(1-m)*h,24)
    c = k/(h-q)
    return m*c-r-lam(v)*(F(x)-r-P(v)*(x-r))


def stationary(f,x0):
    return M.findroot(lambda a,t,z:(f(a,t,z),M.diff(lambda x:f(x,t,z),a),
                                   M.diff(lambda x:f(a,x,z),t)),x0)


if __name__=="__main__":
    a,t,v = stationary(cap,(-2.11889828,7.4892563,.06244551578))
    for x in (a,t,v,S0(v),lam(v),P(v)): print(x)
    def residual(a,t,K):
        h,k,F,x = branches(a,t)
        p = M.diff(F,x)
        d = M.findroot(lambda d:P(d)-p,.06244)
        X = b/d
        S = (F(x)-r)/(x-r)
        w = (K-S0(d))/(S-S0(d))
        y = x+(X-U)*(1-w)*(x-r)/(w*(X-r))
        return (1-w)*D(d)+w*(F(y)-r)/(x-r)-lam(v)*(K-P(v))
    a,t,K = stationary(residual,('-2.118898055194764458','7.489256501106718234','.05058072095349744211'))
    for x in (a,t,K): print(x)

