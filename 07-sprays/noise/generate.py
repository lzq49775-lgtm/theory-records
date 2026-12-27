"""Find candidate supports and coefficients, not used by the exact verifier."""
import json
import os
from pathlib import Path
import warnings

for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS",
            "NUMEXPR_NUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[key] = "1"

import numpy as np
from numpy.polynomial.chebyshev import chebvander
from scipy.optimize import OptimizeWarning, linprog

ROOT = Path(__file__).resolve().parent
DEN = 2**27
C = np.array([29, -16, 11, -16])/29

def search(k, digits, kind, grid=768, refinements=2):
    eps = 10.**(-digits)
    idx = np.unique(np.rint(0.5*DEN*(1-np.cos(np.pi*np.arange(grid+1)/grid))).astype("int64"))
    scale = 1024.
    for step in range(refinements+1):
        z = .5+idx/DEN
        T = chebvander(2*z-2,k)
        B = T[:, :4]
        H = T[:,4:] if kind=="cheb" else (z[:,None]/1.5)**np.arange(4,k+1)
        y = (29./18.)*((z-.5)*(z+.5))**1.5
        A = np.block([[B,B,H,-H],[-B,B,-H,H]])
        c = np.r_[np.zeros(4), C, eps*np.ones(2*(k-3))]
        bounds = [(None,None)]*8+[(0,None)]*(2*(k-3))
        with warnings.catch_warnings():
            warnings.filterwarnings("ignore",category=OptimizeWarning,message="Unrecognized options.*")
            sol=linprog(c,-A,-np.r_[y,-y]*scale,bounds=bounds,method="highs-ds",
                options=dict(threads=1,dual_feasibility_tolerance=1e-10,primal_feasibility_tolerance=1e-10))
        if not sol.success:
            raise RuntimeError(sol.message)
        mass=-sol.ineqlin.marginals
        atoms=np.nonzero(mass>0)[0]
        if step==refinements:
            break
        active=np.unique(atoms%len(z))
        left=idx[np.maximum(active-1,0)]
        right=idx[np.minimum(active+1,len(z)-1)]
        idx=np.unique(np.r_[idx,np.rint(np.linspace(left,right,9)).astype("int64").flatten()])
    h=sol.x[4:8]/scale
    a=np.r_[sol.x[:4],sol.x[8:8+k-3]-sol.x[8+k-3:]]/scale
    support=[[int(idx[j%len(z)]),1 if j<len(z) else -1,float(mass[j])] for j in atoms]
    return dict(k=k,digits=digits,kind=kind,support=support,h=h.tolist(),a=a.tolist()),sol.fun/scale

if __name__=="__main__":
    rows=[]
    for digits in [3,4,6]:
        for k in [4,8,16,32]:
            for kind in ["power","cheb"]:
                row,approx=search(k,digits,kind)
                print(digits,k,kind,approx*1e6,len(row["support"])-8,
                    [i for i,x in enumerate(row["a"]) if i>=4 and x],flush=True)
                rows.append(row)
    (ROOT/"candidates.json").write_text(json.dumps(rows,indent=1)+"\n",encoding="utf-8")


