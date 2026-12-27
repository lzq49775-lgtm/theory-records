"""Balanced row-fixed-charge transportation. Exact joint choice for bases 7 and 11."""
from fractions import Fraction
from pfct import solve,check,cost

def solve_joint(supply,demand,fee):
    a,b,f=(tuple(map(Fraction,vec)) for vec in (supply,demand,fee))
    first=solve(a,b,f,7)
    second=solve(a,b,f,11)
    val,flow=min((first,second),key=lambda sol:sol[0])
    check(a,b,flow)
    if cost(f,flow)!=val:
        raise ArithmeticError("support cost mismatch")
    return val,flow

if __name__=="__main__":
    import json,sys
    if len(sys.argv)>1:
        from pathlib import Path
        data=json.loads(Path(sys.argv[1]).read_text(encoding="utf-8-sig"),parse_float=str)
    else:
        data=dict(supply=[3,3,4,2],demand=[1,2,2,7],fee=[7,7,7,1])
    val,x=solve_joint(**data)
    print(json.dumps(dict(cost=str(val),flow=[list(map(str,row)) for row in x]),indent=2))
