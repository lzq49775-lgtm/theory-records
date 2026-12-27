"""Cross-check forward cooling rates by independent piecewise-constant linear programs."""
import os
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
import numpy as np
from scipy.optimize import linprog
from fixed import schedule
from cooling import design


def validate(P, rates, fractions, t):
    data = schedule(P, rates, fractions, t)
    lam, p = np.asarray(rates), np.asarray(fractions)
    # The two control vectors have free values on every cell. The mesh
    # contains all knots from the proposed solution. Use Gauss quadrature
    # to evaluate the physics instead of integrating a slope analytically.
    edges = sorted(set(np.linspace(0., 1., 65)).union(
        z for key in ('A', 'B') for window in data[key] for z in window))
    dx = np.diff(edges)
    s = 1-(np.asarray(edges[1:])+np.asarray(edges[:-1]))*.5
    nodes, weights = np.polynomial.legendre.leggauss(10)
    E = np.exp(-lam[:, None, None]*(s[:, None]+dx[:, None]*nodes*.5))
    K = (E@weights)*dx*.5
    g, h = p@K, (p*np.exp(-lam*t))@K
    nil = np.zeros_like(dx)
    opt = linprog(np.r_[nil,nil,-1], A_ub=[np.r_[-g,g,1],np.r_[h,-h,1]],
        b_ub=[0,0], A_eq=[np.r_[dx,nil,0],np.r_[nil,dx,0]], b_eq=[1,1],
        bounds=[(0,P)]*(2*len(dx))+[(None,None)], method='highs',
        options={'primal_feasibility_tolerance':1.e-10,
                 'dual_feasibility_tolerance':1.e-10})
    if not opt.success:
        raise ArithmeticError(opt.message)
    return abs(data['margin']+opt.fun)


def run():
    errors, dual, pair = [], [], []
    for P in (1.2,1.5,2.,3.,4.,8.,16.):
        for n in (2,3,5,12):
            rates = np.geomspace(.7,17,n)
            weights = np.arange(1,n+1,dtype=float)
            weights /= weights.sum()
            for t in (.07,.25,.6):
                errors.append(validate(P, rates, weights, t))
        for a,b in ((1,16),(.4,20),(.78666009575642,14.6321288920398),(2,3)):
            R = {k:float(v) for k,v in design(P,a,b).items()}
            S = {k:float(v) for k,v in design(P/(P-1),a,b).items()}
            dual.append(max(abs(R['margin']-(P-1)*S['margin']),abs(R['u']-S['w']),
                            abs(R['w']-S['u']),abs(R['p']-S['p'])))
            t, p = R['t'], R['p']
            Z = schedule(P,[a,b],[p,1-p],t)
            pair.append(max(abs(R[k]-Z[k]) for k in ('margin','u','w')))
            errors.append(validate(P,[a,b],[p,1-p],t))
    for tag,e in (("LP",errors), ("complement",dual), ("fixed v. design",pair)):
        print(f"{tag}: {len(e)} checks, max abs discrepancy {max(e):.4g}")
        if not max(e)<1.e-9:
            raise AssertionError(tag)
    fixed = []
    for P in (1.25,2,4,10):
        for prob in (.05,.2,.5,.7,.95):
            vals = design(P,1,16,slow=prob)
            T = float(vals['t'])
            cap = float(vals['margin'])
            for t in (T, .95*T, 1.05*T):
                q = schedule(P,[1,16],[prob,1-prob],t)
                if t!=T and q['margin']>=cap:
                    raise AssertionError("delay stationarity")
                if t==T:
                    fixed.append(max(abs(q[k]-float(vals[k])) for k in ('margin','u','w')))
    if max(fixed)>1.e-9:
        raise AssertionError("fixed samples")
    print(f"Fixed weights: {len(fixed)} checks, max abs discrepancy {max(fixed):.4g}")
    small = design(4,1,'1e80',25)['u']
    large = design(4,1,'1e80',110)['u']
    if abs(small/large-1) > 1.e-24:
        raise AssertionError("extreme ratio")
    print("Extreme ratio 1e80, 25 v. 110 digits: PASS")
    ref = design(2, ".78666009575642", "14.6321288920398")
    print('P=2, separately prescribed (rounded) optimal rates', ref['margin'])
    if abs(float(ref['margin'])-.027961852062543692)>1.e-15:
        raise AssertionError("P=2")
    for P in (1.25,1.5,2,3,4,5,10,100):
        R = design(P,1,16)
        print("P,a,b,m,p,u,w,t", *[f"{float(x):.12g}" for x in
              (P,1,16,R['margin'],R['p'],R['u'],R['w'],R['t'])])


if __name__ == "__main__":
    run()
