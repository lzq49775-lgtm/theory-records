"""Independent PFCT-S block DP and proof audits. No imports from the target."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import ceil
from random import Random


def direct(c,a,h,L,ell,mat):
    v = list(c)
    assert len(set(mat)-{-1}) == sum(j>=0 for j in mat)
    for i,j in enumerate(mat):
        if j>=0:
            v[j] -= a[i]
            assert v[j]>=0
    W = tuple(sum(x for x,l in zip(v,ell) if l>t) for t in range(L))
    T = tuple(sum(v)-sum(x for x,k,j in zip(a,h,mat) if j<0 and k<=t) for t in range(L))
    return tuple(v),W,T


def recover(c,a,h,u,ell,mat,cnt):
    L,m = len(u),len(c)
    v,W,T = direct(c,a,h,L,ell,mat)
    assert all(m*(w-z)<=w for w,z in zip(W,T))
    rel = list(ell)
    moved = []
    for t in range(L):
        wait = [j for j,l in enumerate(rel) if l>t]
        if sum(v[j] for j in wait)>T[t]:
            j = max(wait,key=lambda j:v[j])
            assert not moved or moved[-1][1]<=t
            assert m*v[j]>=W[t] and v[j]>0
            for s in range(t,rel[j]):
                assert W[s]-v[j]<=T[s]
            moved.append((t,rel[j]))
            rel[j] = t
            cnt["advance"] += 1
            if j in mat and h[mat.index(j)]>t:
                cnt["late_owner_advanced"] += 1
        assert sum(l<=t for l in rel)<=1+sum(l<=t for l in ell)
    cnt["several_advances"] += int(len(moved)>1)
    left = list(v)
    crossing = actual = 0
    for t in range(L):
        for i,k in enumerate(h):
            if k!=t or mat[i]>=0:
                continue
            need = a[i]
            while need:
                valid = [(l,-c[j],j) for j,l in enumerate(rel) if l<=t and left[j]]
                l,_,j = min(valid)
                q = min(need,left[j])
                need -= q
                left[j] -= q
                if need:
                    crossing += 1
                    actual += u[t]
        assert crossing<=max(0,sum(l<=t for l in rel)-1)
        assert crossing<=sum(l<=t for l in ell)
    assert actual<=sum(u[l] for l in ell if l<L)
    assert sum(left)==sum(c)-sum(a)
    assert sum(0<x<y for x,y in zip(left,c))<=len(a)
    cnt["replayed"] += 1
    cnt["late_reserved"] += int(any(j>=0 and h[i]>rel[j] for i,j in enumerate(mat)))
    return tuple(rel),actual


def bucket(x,scale,J):
    if not scale:
        assert not x
        return (0,0)
    return (scale,(J*x)//scale)


def plan(c,a,h,u,kind,cnt,strict=False):
    m,n,L = len(c),len(a),len(u)
    N = n+m
    gap0 = sum(c)-sum(a)
    events = sorted([(z,1,-j) for j,z in enumerate(c)]+[(z,0,-i) for i,z in enumerate(a)], reverse=True)
    zero = (0,)*L
    base = (gap0,)*L
    J = (4 if kind=='dual' else 1)*m*N
    # W and T are retained separately even for signed keys, for a direct diagnostic only.
    live = {None: ((0,)*(L+1), (-1,)*m, (-1,)*n, zero,base,zero,base,base,0)}
    for k,(x,side,y) in enumerate(events):
        idx = -y
        delta = x-(events[k+1][0] if k+1<N else 0)
        nxt = {}
        for o,rel,mat,W,T,P,Qmax,V,price in live.values():
            actions = list(range(L+1)) if side else [-1]+[l for l,b in enumerate(o) if b and (not strict or l>h[idx])]
            for l in actions:
                avail = list(o)
                r,q,p = rel,mat,price
                if side:
                    avail[l] += 1
                    r = rel[:idx]+(l,)+rel[idx+1:]
                    if l<L:
                        p += u[l]
                elif l>=0:
                    j = next(j for j in range(m) if r[j]==l and j not in mat)
                    assert c[j]>=a[idx]
                    q = mat[:idx]+(j,)+mat[idx+1:]
                    avail[l] -= 1
                b = tuple(avail)
                incW = tuple(delta*sum(b[t+1:]) for t in range(L))
                incT = tuple(x if not side and l<0 and h[idx]>t else 0 for t in range(L))
                ww = tuple(w+z for w,z in zip(W,incW))
                tt = tuple(w+z for w,z in zip(T,incT))
                pp = tuple(max(v,z) for v,z in zip(P,incW))
                qq = tuple(max(v,z) for v,z in zip(Qmax,incT))
                vv = tuple(max(v,abs(s-t)) for v,s,t in zip(V,incW,incT))
                if kind=="dual":
                    key = b,tuple(bucket(w,v,J) for w,v in zip(ww,pp)),tuple(bucket(w,v,J) for w,v in zip(tt,qq))
                else:
                    key = b,tuple(bucket(w-z,v,J) for w,z,v in zip(ww,tt,vv))
                old = nxt.get(key)
                if old:
                    if kind=="dual":
                        for s,t in zip(old[3]+old[4],ww+tt):
                            assert J*max(s,t)<=(J+1)*min(s,t)
                    else:
                        for s,t,w,z,v in zip(old[3],old[4],ww,tt,vv):
                            assert J*abs((s-t)-(w-z))<=v
                    cnt["unequal_merges"] += int((old[3],old[4]) != (ww,tt))
                    if old[-1]<=p:
                        continue
                nxt[key] = b,r,q,ww,tt,pp,qq,vv,p
        cnt["states"] += len(nxt)
        live = nxt
    best = None
    for _,r,q,W,T,_,_,V,p in live.values():
        v,w,z = direct(c,a,h,L,r,q)
        assert (W,T)==(w,z)
        assert all(y<=max(s,t) for y,s,t in zip(V,W,T))
        ok = (all(m*s<=(m+1)*t for s,t in zip(W,T)) if kind=="dual" else all(m*(s-t)<=s for s,t in zip(W,T)))
        if ok:
            repaired,extra = recover(c,a,h,u,r,q,cnt)
            if best is None or p<best[0]:
                best = (p,r,q,repaired,extra)
    assert best is not None
    cnt["chosen_repairs"] += int(best[1]!=best[3])
    cnt["blocks"] += 1
    return best


def oracle(c,a,h,u,strict):
    L,m,n = len(u),len(c),len(a)
    best = sum((u[0],)*m)
    for s in range(min(m,n)+1):
        for I in combinations(range(n),s):
            for C in permutations(range(m),s):
                left = list(c)
                for i,j in zip(I,C):
                    left[j]-=a[i]
                if min(left)<0:
                    continue
                need = tuple(sum(a[i] for i in range(n) if i not in I and h[i]<=t) for t in range(L))
                for rel in product(range(L+1),repeat=m):
                    price = sum(u[l] for l in rel if l<L)
                    if price>=best or (strict and any(h[i]>=rel[j] for i,j in zip(I,C))):
                        continue
                    if all(sum(x for x,l in zip(left,rel) if l<=t)>=y for t,y in enumerate(need)):
                        best = price
    return best


def test_blocks():
    rng = Random(428509)
    counts = {k: Counter() for k in ("dual","signed")}
    for i in range(360):
        L = rng.randrange(1,4)
        n,m = rng.randrange(L,4),rng.randrange(1,4)
        scale = [1,1000,2**120,2**460][i%4]
        c = tuple(scale*rng.randrange(1,5)+rng.randrange(6) for _ in range(m))
        a = tuple(scale*rng.randrange(1,5)+rng.randrange(6) for _ in range(n))
        if sum(c)<sum(a):
            c = c[:-1]+(c[-1]+sum(a)-sum(c),)
        h = tuple(sorted(rng.sample(range(L),L)+[rng.randrange(L) for _ in range(n-L)]))
        u = tuple(3**(L-t-1) for t in range(L))
        for strict in (True,False):
            p = oracle(c,a,h,u,strict)
            for mode,cnt in counts.items():
                result = plan(c,a,h,u,mode,cnt,strict)
                assert result[4]<=result[0]<=p
                cnt["relaxed_below_optimum"] += int(result[0]<p)
    for mode,cnt in counts.items():
        print(mode,dict(cnt),flush=True)


def test_repair():
    cnt = Counter()
    c,a,h,u = (13,5,4),(1,2,7,4),(0,1,1,2),(8,3,1)
    r,q = (2,3,3),(-1,-1,0,-1)
    assert direct(c,a,h,3,r,q)==((6,5,4),(15,15,9),(14,12,8))
    assert recover(c,a,h,u,r,q,cnt)==((0,2,3),1)
    print("two disjoint advances",dict(cnt))
    cnt = Counter()
    for v in product(range(1,5),repeat=3):
        for r in product(range(4),repeat=3):
            for need in product(range(1,4),repeat=3):
                if sum(v)<sum(need):
                    continue
                # Add a matched late row on column zero while keeping residuals unchanged.
                c = (v[0]+2,*v[1:])
                a = (*need,2)
                h,u,q = (0,1,2,2),(5,2,1),(-1,-1,-1,0)
                _,w,z = direct(c,a,h,3,r,q)
                if all(3*(x-y)<=x for x,y in zip(w,z)):
                    recover(c,a,h,u,r,q,cnt)
    print("repair sweep",dict(cnt),flush=True)


def test_period():
    cnt = Counter()
    for d in range(2,160):
        for j in range(1,d):
            eps = min(Q(j,d),Q(1,3))
            rho = 1+eps
            K = ceil(rho*(3+2*eps)/(2*eps**2*(1+2*eps)))
            gamma = rho/(K*(rho-1))
            assert gamma<Q(1,2) and (4*rho-1)/(2*rho-gamma)<=Q(3,2)+eps
            cnt["epsilon"] += 1
    rng = Random(170818)
    for j in range(400):
        rho = rng.choice([Q(3,2), Q(8,7), Q(11,10), Q(2)])
        K = rng.randrange(1,20)
        fees = sorted([rng.randrange(1,20)*2**rng.randrange(600) for _ in range(rng.randrange(1,25))],reverse=True)
        levels = []
        for x in fees:
            if not levels or x*rho<levels[-1]:
                levels.append(x)
            assert x<=levels[-1]<=rho*x
        for p,price in enumerate(levels):
            total = sum(z for s in range(K) for q,z in enumerate(levels)
                        if (q-s)//K>(p-s)//K and q%K==s)
            assert total==sum(levels[p+1:]) and total*(rho-1)<=price
            cnt["price_averages"] += 1
        cnt["vectors"] += 1
    print("period",dict(cnt),flush=True)


if __name__=="__main__":
    assert __debug__
    test_blocks()
    test_repair()
    test_period()
