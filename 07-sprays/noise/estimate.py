"""Compute an outward interval for one input with the certified uniform error bound."""
import argparse
import json
from verify import ROOT, Q, C, require, out, lower, upper, readings

def demo(k,kind):
    nodes=[Q(1,2),Q(1),Q(3,2)]
    vals=[readings(z,k,kind) for z in nodes]
    obs=[sum(Q(w,29)*v[j] for w,v in zip((18,9,2),vals)) for j in range(4,k+1)]
    return obs

def interval(row,obs):
    k=row["k"]
    require(len(obs)==k-3,"expected readings j=4,...,k")
    eps=Q(1,10**row["digits"])
    minval=Q(0) if row["kind"]=="power" else Q(-1)
    require(all(minval-eps<=x<=1+eps for x in obs),"reading outside possible range")
    hi,_,_=upper(row,lower(row))
    f=sum(Q(a)*v for a,v in zip(row["a"],C+obs))
    low=max(Q(0),f-hi)
    high=min(Q(1),f+hi)
    require(low<=high,"inconsistent input")
    return low,high,hi

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kind",choices=["power","cheb"],default="cheb")
    parser.add_argument("--k",type=int,choices=[4,8,16,32],default=32)
    parser.add_argument("--digits",type=int,choices=[3,4,6],default=3,help="epsilon=10^(-digits)")
    parser.add_argument("--input",type=argparse.FileType("r",encoding="utf8"),
                        help="JSON list j=4,...,k. Omit to use three-size example.")
    args=parser.parse_args()
    rows=json.loads((ROOT/"candidates.json").read_text(encoding="utf8"))
    row,=[r for r in rows if (r["k"],r["digits"],r["kind"])==(args.k,args.digits,args.kind)]
    if args.input:
        raw=json.load(args.input,parse_float=str)
        require(type(raw)==list and all(type(x) in (str,int) for x in raw),"expected a list of decimals or fractions")
        obs=list(map(Q,raw))
    else:
        print("Demo: number weights (18,9,2)/29 at z=0.5,1,1.5")
        obs=demo(args.k,args.kind)
    low,high,err=interval(row,obs)
    print("Assuming the exact prior, support, front, and stated noise model, F lies in")
    print("["+out(low,False,12)+", "+out(high,True,12)+"]")
    print("Uniform absolute error bound (ppm):",out(err*10**6,True,9))
    print("Input feasibility is not certified.")

if __name__=="__main__":
    main()
