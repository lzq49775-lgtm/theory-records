"""Find candidate dual polynomials and matched-atom supports. Certification lives in verify.py."""
import os
for key in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS","NUMEXPR_NUM_THREADS","BLIS_NUM_THREADS"):
    os.environ[key] = "1"
import json, warnings
from pathlib import Path
import numpy as np
from numpy.polynomial.chebyshev import chebvander, chebval
from scipy.fft import dct
from scipy.optimize import linprog, OptimizeWarning

def solve(k,b,prefix,steps=2048):
    n = 2*k
    s = .5+b/(n*n)
    def g(x):
        return np.maximum((x-s)*(x+s),0)**1.5
    baseline = dct(g(1+.5*np.cos(np.pi*np.arange(k+1)/k)),type=1)/k
    baseline[[0,-1]] *= .5
    denom = 2**29
    idx = np.unique(np.rint(.5*denom*(1-np.cos(np.pi*np.arange(steps+1)/steps))).astype('int64'))
    target = np.array([29/18,7/6,1.,1.] if prefix else [1.,0.])
    for iteration in range(3):
        z = .5+idx/denom
        V = chebvander(2*z-2,k)
        H = np.stack([z**j for j in range(4)] if prefix else [z**3,z*z*(1-z)], axis=1)
        A = np.block([[V,H],[-V,H]])
        y = (g(z)-chebval(2*z-2,baseline))*n**3
        with warnings.catch_warnings():
            warnings.filterwarnings("ignore",category=OptimizeWarning,message="Unrecognized options.*")
            sol = linprog(np.r_[np.zeros(k+1),target],-A,-np.r_[y,-y],bounds=(None,None),
                        method='highs-ds',options=dict(threads=1,dual_feasibility_tolerance=1.e-9,
                        primal_feasibility_tolerance=1.e-9))
        if not sol.success:
            raise RuntimeError(sol.message)
        atoms = np.nonzero(-sol.ineqlin.marginals>0)[0]
        if iteration==2:
            break
        active = np.unique(atoms % len(z))
        # Refine each active gap independently, including the two endpoints.
        left = idx[np.maximum(active-1,0)]
        right = idx[np.minimum(active+1,len(z)-1)]
        extra = np.rint(np.linspace(left,right,13)).astype('int64')
        idx = np.unique(np.r_[idx,extra.flatten()])
    data = dict(k=k,b=b,prefix=prefix,denom=denom,
                support=[[int(idx[j%len(z)]), (1 if j<len(z) else -1)] for j in atoms],
                p=(baseline+sol.x[:k+1]/n**3).tolist(),h=(sol.x[k+1:]/n**3).tolist())
    return data,sol.fun/n**3

if __name__ == '__main__':
    rows=[]
    for k in [4,8,16,32]:
        for b in [-4,0,4,16]:
            for prefix in [False,True]:
                row, approx=solve(k,b,prefix,steps=max(256,k*32))
                print(k,b,'four' if prefix else 'D',len(row["support"])-k-1,approx,approx*k**3*(8 if prefix else 4),flush=True)
                rows.append(row)
    Path(__file__).with_name("candidates.json").write_text(json.dumps(rows,indent=1),encoding="utf-8")

