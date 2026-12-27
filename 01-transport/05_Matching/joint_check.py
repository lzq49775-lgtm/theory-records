"""Second exact oracle. Enumerate allocations of a whole row; no forest recurrence."""
import sys, json, csv, hashlib, argparse, random, time, multiprocessing as mp
from itertools import combinations_with_replacement
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path
import pfct,stress,joint

@lru_cache(maxsize=50000)
def possibilities(t,b):
    if len(b)==1:
        return ((t,),) if 0<=t<=b[0] else ()
    return tuple((u,)+r for u in range(max(0,t-sum(b[1:])),min(t,b[0])+1)
                 for r in possibilities(t-u,b[1:]))

@lru_cache(maxsize=50000)
def row_oracle(a,b):
    # Keep all degree vectors rather than dominance-pruning.
    if len(a)==1:
        assert sum(b)==a[0]
        return frozenset([(len(b),)])
    seen=set()
    for x in possibilities(a[0],b):
        rem=tuple(sorted(y-v for y,v in zip(b,x) if y>v))
        u=sum(c>0 for c in x)
        seen.update((u,)+d for d in row_oracle(a[1:],rem))
    return frozenset(seen)

def exact(a,b,f):
    all_d=row_oracle(a,tuple(sorted(b)))
    e=min(sum(x*v for x,v in zip(d,f)) for d in all_d)
    keep=stress.degrees(a,tuple(sorted(b)))
    assert set(keep)<=all_d
    assert e==min(sum(x*v for x,v in zip(d,f)) for d in keep)
    return e

def cases(t,n,m,kind,seed):
    if kind=="grid":
        costs=tuple(combinations_with_replacement((0,1,7,8,11,12,78),n))
        for a in stress.allocations(t,n):
            for b in stress.small(t,m):
                for f in costs:
                    yield a,b,f[::-1]
    else:
        rng=random.Random(seed)
        for it in range(t):
            s=rng.randint(max(n,m),17)
            def comp(k):
                parts=[0]+sorted(rng.sample(range(1,s),k-1))+[s]
                return tuple(v-u for u,v in zip(parts,parts[1:]))
            x=rng.choice([7,11,13])
            picks=[0,1,x-1,x,x+1,x*x-1,x*x+1,7*11,13**11,13**12]
            f=tuple(rng.choice(picks) for _ in range(n))
            yield comp(n),comp(m),f

def worker(task):
    t,n,m,kind,seed=task
    total=equal=zero=beats7=beats11=disagree=0
    worst=(0,1,[])
    first7=first11=None
    for a,b,f in cases(*task):
        opt=exact(a,b,f)
        v7=pfct.solve(a,b,f,7)[0]
        v11=pfct.solve(a,b,f,11)[0]
        v,x=joint.solve_joint(a,b,f)
        assert v==min(v7,v11) and opt<=v
        assert all(s==sum(r) for s,r in zip(a,x))
        assert all(s==sum(r) for s,r in zip(b,zip(*x)))
        assert all(c>=0 for r in x for c in r)
        assert sum(price for r,price in zip(x,f) for c in r if c>0)==v
        if opt:
            assert v*10**6<1933769*opt
            assert v7*10**6<1935423*opt
            if v*worst[1]>opt*worst[0]:worst=int(v),opt,[a,b,f]
            equal+=v==opt
        else:
            assert v==0
            zero+=1
        if v<v7 and first7 is None:first7=[a,b,f,int(v7),int(v11),opt]
        if v<v11 and first11 is None:first11=[a,b,f,int(v7),int(v11),opt]
        beats7+=v<v7
        beats11+=v<v11
        disagree+=v7!=v11
        total+=1
    return dict(kind=kind,param=t,n=n,m=m,seed=seed,tests=total,zero=zero,positive_exact=equal,
                beats7=beats7,beats11=beats11,disagree=disagree,worst=json.dumps(worst),
                first7=json.dumps(first7),first11=json.dumps(first11))

def lower_bound():
    vals=[]
    for n in (2,3,5,10,20,40,64):
        p=n+1
        a=[p]*n
        b=[1]*n+[p-1]*n
        f=[1]*n
        v,x=joint.solve_joint(a,b,f)
        assert v==3*n-1
        vals.append([n,int(v),2*n])
    return vals

def log_bounds():
    for q,m,lo in [(7,22,Q(194591,10**5)),(11,34,Q(2397895,10**6))]:
        y=Q(q-1,q+1)
        assert 2*sum(y**(2*j+1)/(2*j+1) for j in range(m+1))>lo
    for T,p,u,v,h in [(244600887,59200000,2930200000,2626400000,64577),
                      (2150387765,380000000,27110000000,24580000000,66231)]:
        assert 10**6*(T-p)>h*max(u-p,T+v)
    z,x=joint.solve_joint(["1/3","2/3"],["2/9","7/9"],["5/2","2/3"])
    assert z==Q(exact((3,6),(2,7),(15,4)),6)
    for bad in [([0],[0],[1]),([1],[1],[-1]),([2],[3],[1]),([1],[1],[])]:
        try:joint.solve_joint(*bad)
        except ValueError:continue
        raise AssertionError("invalid input accepted")

def main():
    p=argparse.ArgumentParser()
    p.add_argument("out")
    p.add_argument("--max-total",type=int,default=8)
    p.add_argument("--random",type=int,default=25)
    p.add_argument("-j",type=int,default=2)
    args=p.parse_args()
    assert __debug__
    start=time.monotonic()
    log_bounds()
    tasks=[(t,n,m,"grid",0) for t in range(1,args.max_total+1)
           for n in range(1,min(t,3)+1) for m in range(1,min(t,3)+1)]
    if args.random:
        tasks+=[(args.random,n,m,"seed",82010+i*100+n*10+m)
               for n,m in [(3,5),(4,4),(4,5),(5,4),(5,5)] for i in range(20)]
    path=Path(args.out)
    rows=[]
    with path.open("x",newline="") as f,mp.Pool(args.j) as pool:
        for i,r in enumerate(pool.imap(worker,tasks),1):
            if i==1:
                w=csv.DictWriter(f,fieldnames=list(r))
                w.writeheader()
            w.writerow(r)
            rows.append(r)
            if i%20==0:print(i,len(tasks),round(time.monotonic()-start,2),flush=True)
    md=dict(args=vars(args),jobs=len(rows),python=sys.version.split()[0],
          lower_examples=lower_bound(),elapsed=time.monotonic()-start,
          sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
          scripts={k:hashlib.sha256(Path(__file__).with_name(k).read_bytes()).hexdigest()
                   for k in ["pfct.py","stress.py","joint.py","joint_check.py"]})
    for key in ["tests","zero","positive_exact","beats7","beats11","disagree"]:
        md[key]=sum(r[key] for r in rows)
    md["worst"]=max((json.loads(r["worst"]) for r in rows),key=lambda x:Q(*x[:2]))
    for key in ["first7","first11"]:
        md[key]=next((json.loads(r[key]) for r in rows if r[key]!="null"),None)
    path.with_suffix(".json").write_text(json.dumps(md,indent=2)+"\n")
    print(json.dumps(md))

if __name__=="__main__":main()
