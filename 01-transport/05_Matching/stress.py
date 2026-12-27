"""Independent exact small-instance tests of balanced PFCT-S. Standard library only."""
import argparse,csv,hashlib,json,math,sys,time
from functools import lru_cache
from itertools import combinations_with_replacement,combinations,product,permutations
from pathlib import Path
from fractions import Fraction as Q
import multiprocessing as mp
import random
import pfct

@lru_cache(maxsize=35000)
def degrees(a,b):
    """Enumerate the nondominated degree vectors of forest supports by leaf removal.
    Each recursive call decreases the number of active rows plus active columns.
    """
    if not b: return ((0,)*len(a),)
    s=set()
    for i,x in enumerate(a):
        if x==0: continue
        for j,y in enumerate(b):
            if j and y==b[j-1]:continue
            aa=list(a)
            bb=list(b)
            v=min(x,y)
            aa[i]-=v
            bb[j]-=v
            for d in degrees(tuple(aa),tuple(sorted(z for z in bb if z))):
                s.add(d[:i]+(d[i]+1,)+d[i+1:])
    keep=[]
    for v in sorted(s,key=lambda r:(sum(r),r)):
        if not any(all(x<=y for x,y in zip(u,v)) for u in keep): keep.append(v)
    return tuple(keep)

def allocations(total,n):
    if n==1:
        yield (total,)
    else:
        for i in range(1,total-n+2):
            for other in allocations(total-i,n-1): yield (i,)+other

def small(total,m):
    return [b for b in allocations(total,m) if tuple(sorted(b))==b]

def pool_brute(a,b):
    """No monotonic order assumption and no DP. Inject a subset into remaining slots."""
    for d in range(len(b)+1):
        for p in combinations(range(len(b)),d):
            cap=sum(b[j] for j in p)
            others=list(set(range(len(b)))-set(p))
            for r in range(min(len(others),len(a))+1):
                for s in combinations(a,r):
                    if cap+sum(s)<sum(a):continue
                    if any(all(x<=b[j] for x,j in zip(s,js)) for js in permutations(others,r)):
                        return d
    raise ArithmeticError("bad brute-force problem")

def compare_pool(mx=8):
    count=0
    for t in range(1,mx+1):
        for a in (a for p in range(1,t+1) for n in range(1,min(p,4)+1) for a in small(p,n)):
            for b in (b for m in range(1,min(t,4)+1) for b in small(t,m)):
                pairs,pool=pfct.choose(a,b,range(len(a)))
                assert len(pool)==pool_brute(a,b),(a,b,pairs,pool)
                assert len(set(j for i,j in pairs)|set(pool))==len(pool)+len(pairs)
                assert len(set(i for i,j in pairs))==len(pairs)
                assert all(a[i]<=b[j] for i,j in pairs)
                assert sum(a[i] for i,j in pairs)+sum(b[j] for j in pool)>=sum(a)
                count+=1
    return count

def example(a,b,f,base):
    opt,deg=min((sum(x*y for x,y in zip(d,f)),d) for d in degrees(a,tuple(sorted(b))))
    e=[0]
    pi=[0]
    pref=[0]
    for s in sorted(b,reverse=True):pref.append(pref[-1]+s)
    for i,v in enumerate(deg,1):
        e.append(e[-1]+v)
        pi.append(next(j for j,z in enumerate(pref) if z>=sum(a[:i])))
    fb=f+(0,)
    D=sum((fb[i-1]-fb[i])*(2*e[i]-i-pi[i]) for i in range(1,len(a)+1))
    best,first,nph=None,None,0
    for obj,x,log,groups in pfct.candidates(a,b,f,base,True):
        if first is None:
            first=obj
            assert obj<=2*opt-D-max(f),(a,b,f,obj,opt,D)
        assert obj>=opt,(a,b,f,deg,obj,opt)
        nph+=1
        best=obj if best is None else min(best,obj)
        used=0
        ws=[]
        for i0,i,d,extra,p in log:
            r=e[i]-i
            beta=e[i]-pi[i]
            assert d<=2*i0+2*r-(e[i0]-i0)+beta,(a,b,f,log,i,deg,pi,"partial")
            assert d<=i0+2*r+beta+used,(a,b,f,log,i,deg,pi,"rematch")
            w=max(0,d-1)
            i00=log[len(ws)-1][0] if ws else 0
            assert w<=i0+2*r+beta+sum(ws),(a,b,f,log,i,deg,pi,"weak")
            assert w<=i00+3*(r+beta)+sum(ws)+sum(ws[:-1]),(a,b,f,log,i,deg,pi,"strong")
            ws.append(w)
            used+=d
    if base==7:
        assert 1000*best<=1937*opt,(a,b,f,best,opt)
    if base==11:
        assert 1000*best<=1945*opt,(a,b,f,best,opt)
    if base==18:
        assert 1000*best<=1974*opt,(a,b,f,best,opt)
    return opt,first,best,nph-1

def worker(task):
    typ,total,n,m,base,seed=task
    costs=(0,1,2,base,base+1,base*base+1)
    rng=random.Random(seed)
    def gen():
        if typ=="all":
            fs=tuple(tuple(reversed(f)) for f in combinations_with_replacement(costs,n))
            for a in allocations(total,n):
                for b in small(total,m):
                    for f in fs:yield a,b,f
        else:
            for _ in range(total):
                t=rng.randint(max(m,n),max(m,n)+13)
                def rand_alloc(r):
                    bp=[0]+sorted(rng.sample(range(1,t),r-1))+[t]
                    return tuple(y-x for x,y in zip(bp,bp[1:]))
                f=tuple(sorted((rng.choice((0,1,2,3,base-1,base,base+1,base**2-1,base**2+1,base**6)) for i in range(n)),reverse=True))
                yield rand_alloc(n),rand_alloc(m),f
    count=equal=saved=zero=phases=0
    ratios=[(0,1,()) for _ in range(2)]
    for a,b,f in gen():
        opt,g,best,ng=example(a,b,f,base)
        count+=1
        phases+=ng
        if not opt:
            zero+=1
            continue
        saved+=(g>best)
        equal+=(opt==best)
        for j,cost in enumerate((g,best)):
            u,v,_=ratios[j]
            if cost*v>u*opt:ratios[j]=(cost,opt,(a,b,f))
    return dict(kind=typ,total_or_count=total,n=n,m=m,base=base,seed=seed,tests=count,
                zero=zero,positive_exact=equal,strictly_improved=saved,phases=phases,
                greedy=json.dumps(ratios[0]),algorithm=json.dumps(ratios[1]))

def public_checks():
    for a,b,f in (
       (["1/3","2/3"],["5/9","4/9"],["1/7",0]),
       ([4,1,2],[2,5],[0,0,0]),
       ([1,3,4],[1,2,5],[0,10**70,Q(1,10**40)]),
       ([3,12,2,1],[1,2,12,3],[0,Q(2,3),18,2]),
       ([1],[1],[0])):
        opt,x=pfct.solve(a,b,f)
        pfct.check(tuple(map(Q,a)),tuple(map(Q,b)),x)
        assert pfct.cost(list(map(Q,f)),x)==opt
    for a,b,f in (([0],[0],[1]),([1],[1],[-1]),([3],[2],[1]),([1],[1],[])):
        try: pfct.solve(a,b,f)
        except ValueError:continue
        raise ArithmeticError("bad input accepted")

def main():
    p=argparse.ArgumentParser()
    p.add_argument("out")
    p.add_argument("--max-total",type=int,default=10)
    p.add_argument("--base",type=int,default=7)
    p.add_argument("--random",type=int,default=20)
    p.add_argument("-j",type=int,default=2)
    args=p.parse_args()
    assert __debug__
    start=time.monotonic()
    public_checks()
    pools=compare_pool()
    tasks=[("all",t,n,m,args.base,0) for t in range(args.max_total,1,-1) for n in range(min(4,t),1,-1) for m in range(min(4,t),1,-1)]
    if args.random:
        tasks.extend(("seed",args.random,n,m,args.base,41000+100*i+10*n+m)
                     for i in range(12) for n,m in ((4,4),(4,5),(5,4),(5,5)))
    rows=[]
    path=Path(args.out)
    with path.open("x",newline="") as f,mp.Pool(args.j) as pool:
        for i,r in enumerate(pool.imap(worker,tasks),1):
            if i==1:
                writer=csv.DictWriter(f,fieldnames=list(r))
                writer.writeheader()
            writer.writerow(r)
            rows.append(r)
            if i%10==0 or i==len(tasks): print(i,len(tasks),round(time.monotonic()-start,2),flush=True)
    meta={"args":vars(args),"jobs":len(tasks),"elapsed":time.monotonic()-start,"python":sys.version.split()[0],
          "pool_cross_checks":pools,"sha256":hashlib.sha256(path.read_bytes()).hexdigest(),
          "scripts":{k:hashlib.sha256(Path(__file__).with_name(k).read_bytes()).hexdigest() for k in ["pfct.py","stress.py"]}}
    for name in ["tests","zero","positive_exact","strictly_improved","phases"]:meta[name]=sum(r[name] for r in rows)
    for name in ["algorithm","greedy"]:
        meta[name]=max((json.loads(r[name]) for r in rows),key=lambda v:Q(v[0],v[1]))
    path.with_suffix(".json").write_text(json.dumps(meta,indent=2)+"\n")
    print(json.dumps(meta))

if __name__=="__main__": main()
