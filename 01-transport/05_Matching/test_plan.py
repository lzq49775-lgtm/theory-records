"""Finite exact-oracle tests, positive/negative certificate tests and the 3/2 family."""
import copy,json
from pathlib import Path
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations_with_replacement
import joint_check as oracle
from plan import solve_instance
from check_plan import check,read

HERE=Path(__file__).resolve().parent
def sample(quick):
    for t in range(1,5 if quick else 8):
        for n in range(1,min(t,3)+1):
            for m in range(1,min(t,3)+1):
                for a in oracle.stress.allocations(t,n):
                    for b in oracle.stress.small(t,m):
                        for f in combinations_with_replacement((0,1,6,9),n):
                            yield a,b,f[::-1],"grid"
    for n in (2,3,4):
        for m in (2,3,4):
            for a,b,f in oracle.cases(8 if quick else 180,n,m,"random",147*n+999*m):
                yield a,b,f,"random"

def main(quick=False):
    request=read(HERE/"example.json")
    response=read(HERE/"example_answer.json")
    assert check(request,response)==(15,15)
    assert solve_instance(**request)["flow"]==response["flow"]
    for mode in range(5):
        bad=copy.deepcopy(response)
        if mode==0:bad["lower_bound"]="16"
        if mode==1:bad["flow"][0][0]="-1"
        if mode==2:bad["dual"]["prefix"][-1][1][0]=1
        if mode==3:bad["dual"]["assignment"][0][0]=10**25
        if mode==4:bad["optimal"]=False
        try:check(request,bad)
        except ValueError:continue
        raise AssertionError("incorrect certificate accepted")
    for bad in [([1],[2],[2]),([1],[1],[-1]),([0],[0],[0]),([1],[1],[1,2]),([],[],[])]:
        try:solve_instance(*bad)
        except ValueError:continue
        raise AssertionError("bad instance")
    print("PASS example, five corrupted certificates and five invalid inputs.")
    stats={k:Counter() for k in ("grid","random")}
    worst=Q(1)
    for idx,(a,b,f,kind) in enumerate(sample(quick)):
        u=7 if idx%13==0 else 1
        v=11 if idx%5==0 else 1
        data=dict(supply=[str(Q(x,u)) for x in a],demand=[str(Q(x,u)) for x in b],fee=[str(Q(x,v)) for x in f])
        result=solve_instance(**data)
        L,H=check(data,result)
        optimum=Q(oracle.exact(a,b,f),v)
        assert L<=optimum<=H
        cost={k:Q(x) for k,x in result["candidate_costs"].items()}
        assert H==min(cost.values())
        if optimum:
            worst=max(worst,H/optimum)
            assert H/optimum<Q("1.893570")
        else:assert H==L==0
        c=stats[kind]
        c["total"]+=1
        c["optimum_reached"]+=H==optimum
        c["certified"]+=H==L
        c["zero"]+=H==0
        c["above_fee_sum"]+=L>Q(sum(f),v)
        c["lower_than_bases"]+=H<min(cost[str(k)] for k in (6,7,8,11))
        c["certified_bad_plan"]+=L==H and H!=optimum
    for k,c in stats.items():print(k,dict(c))
    print("Observed worst cost/optimum (nonzero only)",worst)
    for n in ((2,5,8) if quick else (2,3,5,8,16,32,64)):
        data=dict(supply=[n+1]*n,demand=[n]*n+[1]*n,fee=[1]*n)
        r=solve_instance(**data)
        a,b=check(data,r)
        assert a==b==2*n
        assert all(Q(r["candidate_costs"][str(k)])==3*n-1 for k in (6,7,8,11))
        print("family n",n,"grouped",3*n-1,"closest",2*n,"lower",a)
    print("PASS. Feasibility, exact optimal costs, dual certificates, and the previous 3/2 family.")
if __name__=="__main__":
    import sys
    main("--quick" in sys.argv)
