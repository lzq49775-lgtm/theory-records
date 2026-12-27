"""End-to-end tests for the optional accuracy route and its lower bounds."""
from fractions import Fraction as F
from collections import Counter
from math import floor,ceil
from test_plan import sample,oracle
from certified import solve
from check_certified import verify
from check_plan import read
from pathlib import Path
import sys,copy,json

HERE = Path(__file__).resolve().parent


def main(quick=False):
    for fun in (lambda x:floor(x),lambda x:max(0,ceil(x)-1)):
        for i in range(132):
            for j in range(131):
                x,y = F(i,9),F(j,11)
                assert 0 <= fun(x+y)-fun(x)-fun(y) <= 1
    a,b = read(HERE/"residue.json"), read(HERE/"residue_answer.json")
    assert verify(a,b) == (11,11) and F(b["base_lower_bound"]) == 7
    assert json.loads(json.dumps(solve(a,"1/100"))) == b
    for k in range(5):
        fake = copy.deepcopy(b)
        if k==0: fake["multipliers"][-1]=None
        if k==1: fake["multipliers"][-1][0]="-3"
        if k==2: fake["floor_lower_bound"]="12"
        if k==3: fake["dual"]["assignment"][0][0]+=1_000_000
        if k==4: fake["flow"][0][0]="-1"
        try:verify(a,fake)
        except ValueError:continue
        raise AssertionError("accepted corrupt evidence")
    print("PASS. 34584 scalar pairs. Residue example 7 -> 11. Five bad certificates rejected.")
    fallback=dict(supply=[236,370,98,81,42,174],demand=[171,93,161,537,24,15],fee=[1]*6)
    out=solve(fallback,F(1,100))
    assert out["route"]=="tiered" and "tiered" in out["candidate_costs"]
    print("Tiered fallback",verify(fallback,out),out["candidate_costs"],flush=True)
    totals=Counter()
    worst=0
    example=None
    for idx,(a,b,f,kind) in enumerate(sample(quick)):
        u=7 if idx%13==0 else 1
        v=11 if idx%5==0 else 1
        data=dict(supply=[str(F(x,u)) for x in a],demand=[str(F(x,u)) for x in b],
                  fee=[str(F(x,v)) for x in f])
        out=solve(data,"1/100")
        L,U=verify(data,out)
        opt=F(oracle.exact(a,b,f),v)
        assert F(out["base_lower_bound"])<=L<=opt<=U
        assert opt==U==0 or U < F(151,100)*opt
        if L and U/L>worst:
            worst=U/L
            example=data
        totals["tests"]+=1
        totals[out["route"]]+=1
        totals["bound raised"]+=L>F(out["base_lower_bound"])
        totals["new proofs of optimality"]+=L==U and L>F(out["base_lower_bound"])
        totals["proved optimal"]+=L==U
        totals["reached optimum"]+=U==opt
        totals["zero"]+=not opt
        totals["strict witness"]+=any(w and w[1] for w in out["multipliers"])
    print("Totals",dict(totals))
    print("Largest nonzero cost / verified lower bound",worst,example)
    print("PASS. All lower bounds and returned matrices checked against exact optima.")


if __name__=="__main__":
    main("--quick" in sys.argv)
