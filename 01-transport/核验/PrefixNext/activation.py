"""Reference algorithm for balanced PFCT-S. No external dependencies.

Indices of tiers increase from the most expensive tier. In a block of L tiers
the special release date L means "never". A column with release date l may
hold one entire row of tier h<l and its remaining capacity can be used at l.

The polynomial degree depends on the requested guarantee. For small examples
use solve() with the default fixed parameters. No practical scaling is claimed.
"""
from fractions import Fraction as Q
from itertools import groupby
from math import ceil,lcm

def guarantee(rho=Q(3,2),width=24,tau=Q(1,48)):
    rho,tau=Q(rho),Q(tau)
    if not (rho>1 and tau>0 and type(width) is int and width>=1):
        raise ValueError("rho>1, integer width>=1 and tau>0 required")
    return 2-1/(2*rho)+(Q(1,width)+tau)/(rho-1)

def parameters(epsilon):
    eps=Q(epsilon)
    if not 0<eps<1:
        raise ValueError("epsilon must be in (0,1)")
    params=1+eps,ceil(4/eps**2),eps**2/4
    assert guarantee(*params)<Q(3,2)+eps
    return params

def bucket(x,split):
    """Positive dyadic band, split equal subdivisions. Exact on integer input."""
    if not x:
        return (-1,0)
    assert x>0
    e=x.bit_length()-1
    return e, (x*split)>>e

def prefix_slack(c,a,h,release,match,L):
    """Return available mass minus required mass at each block tier."""
    return tuple(sum(x for j,x in enumerate(c) if release[j]<=t)
                 +sum(a[i] for i,j in enumerate(match) if j>=0 and h[i]<=t<release[j])
                 -sum(a[i] for i,r in enumerate(h) if r<=t)
                 for t in range(L))

def repair(c,a,h,release,match,L,expensive,stats=None):
    """Accelerate a single column per deficient cheap tier. Return None if
    the representative need not be repairable by one such move."""
    rel=list(release)
    mat=list(match)
    owner={j:i for i,j in enumerate(mat) if j>=0}
    for t in range(L):
        deficit=-prefix_slack(c,a,h,rel,mat,L)[t]
        if deficit<=0:
            continue
        if t<expensive:
            return None
        gains=[(x-(a[owner[j]] if j in owner and h[owner[j]]<=t else 0),j)
               for j,x in enumerate(c) if rel[j]>t]
        gain,j=max(gains,default=(0,-1))
        if gain<deficit:
            return None
        if j in owner and h[owner[j]]>=t:
            mat[owner.pop(j)]=-1
        rel[j]=t
        if stats is not None:
            stats["advances"]=stats.get("advances",0)+1
    assert min(prefix_slack(c,a,h,rel,mat,L))>=0
    assert all(j<0 or (h[i]<rel[j] and a[i]<=c[j]) for i,j in enumerate(mat))
    return tuple(rel),tuple(mat)

def plan(c,a,h,prices,expensive,cap,stats=None):
    """Find a block plan. c and a are strictly positive integers.
    Only plans with at most cap activations at expensive tiers are kept.
    The caller supplies a cap known to include the proof's comparator."""
    n,m,L=len(a),len(c),len(prices)
    assert n and m and L and min(a)>0 and min(c)>0 and sum(a)<=sum(c)
    assert len(h)==n and min(h)>=0 and max(h)<L
    assert 0<=expensive<=L and cap>=0
    events=sorted([(-x,0,j) for j,x in enumerate(c)]+[(-x,1,i) for i,x in enumerate(a)])
    split=2*m*len(events)
    # Each value stores the exact path and exact integral. Storing entire
    # histories instead of predecessor pointers trades space for clarity.
    # open, inactive, exact-expensive count, area, release, match, price paid.
    root=((0,)*(L+1),(0,)*L,0,(0,)*L,(-1,)*m,(-1,)*n,0)
    live={():root}
    for pos,(v,side,idx) in enumerate(events):
        gap=(events[pos+1][0] if pos+1<len(events) else 0)-v
        nxt={}
        for avail,inactive,paid_count,area,rel,mat,cost in live.values():
            if side==0:
                actions=range(L+1)
            else:
                actions=[-1]+[l for l in range(h[idx]+1,L+1) if avail[l]>0]
            for l in actions:
                a1=list(avail)
                n1=list(inactive)
                num=paid_count
                r1,m1,price=rel,mat,cost
                if side==0:
                    num+=int(l<expensive)
                    if num>cap:
                        continue
                    r1=rel[:idx]+(l,)+rel[idx+1:]
                    a1[l]+=1
                    for t in range(l):
                        n1[t]+=1
                    if l<L:
                        price+=prices[l]
                elif l>=0:
                    j=next(j for j in range(m) if rel[j]==l and j not in mat)
                    m1=mat[:idx]+(j,)+mat[idx+1:]
                    a1[l]-=1
                    for t in range(h[idx],l):
                        n1[t]-=1
                a1,n1=tuple(a1),tuple(n1)
                assert min(n1)>=0
                w=tuple(old+gap*cnt for old,cnt in zip(area,n1))
                key=a1,n1,num,w[:expensive],tuple(bucket(x,split) for x in w[expensive:])
                prev=nxt.get(key)
                if prev is not None:
                    if stats is not None and prev[3]!=w:
                        stats["unequal_merges"]=stats.get("unequal_merges",0)+1
                    if prev[-1]<=price:
                        continue
                nxt[key]=(a1,n1,num,w,r1,m1,price)
        live=nxt
        if stats is not None:
            stats["peak"]=max(stats.get("peak",0),len(live))
    best=None
    for _,_,_,w,rel,mat,cost in live.values():
        if best is not None and cost>=best[0]:
            continue
        if stats is not None:
            slack=prefix_slack(c,a,h,rel,mat,L)
            assert w==tuple(sum(c)-sum(x for x,u in zip(a,h) if u<=t)-slack[t]
                            for t in range(L))
        fixed=repair(c,a,h,rel,mat,L,expensive,stats)
        if fixed is not None:
            r1,m1=fixed
            price=sum(prices[l] for l in r1 if l<L)
            if best is None or price<best[0]:
                best=(price,r1,m1)
    if best is None:
        raise ValueError("No plan survived. The expensive-tier cap may be too small.")
    return best

def fill(a,rem,rows,cols,x):
    at=0
    for i in rows:
        left=a[i]
        while left:
            while at<len(cols) and rem[cols[at]]==0:
                at+=1
            if at==len(cols):
                raise ArithmeticError("Insufficient released capacity")
            j=cols[at]
            take=min(left,rem[j])
            rem[j]-=take
            left-=take
            x[i][j]+=take

def cost(f,x):
    return sum(f[i]*sum(z>0 for z in row) for i,row in enumerate(x))

def layouts(f,rho,width):
    """Distinct blocks of nonempty tiers over all integer shifts."""
    p=Q(1)
    e=0
    levels=[]
    for i in sorted((i for i,v in enumerate(f) if v),key=lambda i:(f[i],-i)):
        while p<f[i]:
            p*=rho
            e+=1
        levels.append((e,i,p))
    levels.reverse()
    seen=set()
    for s in range(width):
        layout=tuple(tuple(group) for _,group in groupby(levels,key=lambda z:(z[0]-s)//width))
        if layout not in seen:
            seen.add(layout)
            yield layout

def scale(*arrays):
    parsed=[tuple(Q(x) for x in row) for row in arrays]
    k=lcm(*(v.denominator for row in parsed for v in row))
    return k,[tuple(int(v*k) for v in row) for row in parsed]

def solve(supply,demand,fee,rho=Q(3,2),width=24,tau=Q(1,48),stats=None):
    """Return (exact rational cost, flow matrix) in input order."""
    rho,tau=Q(rho),Q(tau)
    guarantee(rho,width,tau)
    mass,(a,b)=scale(supply,demand)
    money,(f,)=scale(fee)
    n,m=len(a),len(b)
    if not (n and m and n==len(f) and min(a)>0 and min(b)>0 and sum(a)==sum(b)
            and min(f)>=0):
        raise ValueError("positive balanced marginals and nonnegative row fees required")
    order=sorted(range(n),key=lambda i:(-f[i],i))
    cols=sorted(range(m),key=lambda j:(-b[j],j))
    zero=[i for i in order if f[i]==0]
    best=[[0]*m for _ in range(n)]
    fill(a,list(b),order,cols,best)
    val=G=cost(f,best)
    for layout in layouts(f,rho,width):
        x=[[0]*m for _ in range(n)]
        rem=list(b)
        done=0
        for block in layout:
            ids=tuple(i for _,i,_ in block)
            prices=tuple(dict.fromkeys(p for _,_,p in block))
            tiers=tuple(prices.index(p) for _,_,p in block)
            exp=sum(p>=tau*G for p in prices)
            js=tuple(j for j in range(m) if rem[j]>0)
            c=tuple(rem[j] for j in js)
            aa=tuple(a[i] for i in ids)
            price,rel,mat=plan(c,aa,tiers,prices,exp,ceil(rho/tau),stats)
            for i,j in zip(ids,mat):
                if j>=0:
                    x[i][js[j]]=a[i]
                    rem[js[j]]-=a[i]
            available=[js[j] for j in sorted(range(len(js)),key=lambda j:(rel[j],-c[j],j))
                       if rel[j]<len(prices)]
            fill(a,rem,[i for i,j in zip(ids,mat) if j<0],available,x)
            assert sum(f[i]*(sum(z>0 for z in x[i])-1) for i in ids)<=price
            done+=len(ids)
            assert sum(0<r<q for r,q in zip(rem,b))<=done
        fill(a,rem,zero,cols,x)
        assert not any(rem) and tuple(map(sum,x))==a and tuple(map(sum,zip(*x)))==b
        if cost(f,x)<val:
            val,best=cost(f,x),x
    return Q(val,money),[[Q(v,mass) for v in row] for row in best]

if __name__=="__main__":
    print("guarantee",guarantee())
    print("epsilon=1/10",parameters(Q(1,10)),guarantee(*parameters(Q(1,10))))
    val,x=solve([3,2],[1,2,2],[7,1])
    print("value",val)
    for row in x:
        print(*row)
