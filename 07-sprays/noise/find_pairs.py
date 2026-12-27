"""Generate all-order power witnesses. Recheck with infinite.py."""
from generate import ROOT, C, np, chebvander, linprog, OptimizeWarning, warnings, json
from itertools import combinations
from infinite import all_power

def order_atoms(data):
    # Put a well-conditioned set of four nodes first for exact prior repair.
    T=chebvander(np.array([i/500.-2 for i,w in data]),3)
    first=max(combinations(range(len(data)),4),key=lambda I: abs(np.linalg.det(T[list(I)])))
    return [data[i] for i in first]+[a for i,a in enumerate(data) if i not in first]

def search(digits):
    grid=np.arange(500,1401)
    z=grid/1000
    eps=10.**(-digits)
    k=int(np.ceil(np.log(2/eps)/np.log(15/14)))
    B=chebvander(2*z-2,3).T
    A=np.block([[B,0*B],[0*B,B]])
    H=(z[None,:]/1.5)**np.arange(4,k+1)[:,None]
    D=np.block([[H,-H],[-H,H]])
    y=(29./18.)*((z-.5)*(z+.5))**1.5
    scale=100
    for safety in (.9999,.997,.98,.95,.9,.8):
        with warnings.catch_warnings():
            warnings.filterwarnings("ignore",category=OptimizeWarning,message="Unrecognized options.*")
            sol=linprog(np.r_[-y,y],D,np.full(len(D),2*safety*eps*scale),
                        A,np.r_[C,C]*scale,method='highs-ds',
                        options=dict(threads=1,dual_feasibility_tolerance=1e-8,
                                     primal_feasibility_tolerance=1e-9))
        if not sol.success:
            continue
        row=dict(digits=digits)
        for v,key in zip(np.split(sol.x,2),("plus","minus")):
            row[key]=order_atoms([[int(i),round(float(w)*1e16/scale)] for i,w in zip(grid,v) if w>0])
        try:
            lo,*_=all_power(row)
        except ValueError:
            continue
        print(digits,safety,float(lo*10**6),flush=True)
        return row
    raise ValueError("no certified pair for "+str(digits))

if __name__=="__main__":
    rows=[search(d) for d in (3,4,6,9)]
    (ROOT/"pairs.json").write_text(json.dumps(rows,indent=1)+"\n",encoding="utf-8")
