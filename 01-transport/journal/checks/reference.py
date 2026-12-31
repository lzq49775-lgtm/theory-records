"""Independent discrete reference check. No S3 imports or LP solver."""
from itertools import product
from random import Random
from collections import Counter

tally=Counter()

def plan(rows,cols,allowed,supply,c):
    # Enumerate among all integral choices on the designated cells.
    # Select a lexicographically extreme plan, allowing designated zero cells.
    left=list(c)
    def rec(i):
        if i==len(rows): return tuple(left)
        a=supply[rows[i]]
        js=sorted(allowed[rows[i]])
        for y in range(min(a,left[js[0]]),-1,-1):
            if len(js)==1 and y!=a: continue
            sub={js[0]:y}
            need=a-y
            for j in js[1:]:
                sub[j]=min(need,left[j])
                need-=sub[j]
            # A third cell is used only by a three-cell root with no children.
            if need: continue
            for j,v in sub.items(): left[j]-=v
            ans=rec(i+1)
            if ans is not None: return ans
            for j,v in sub.items(): left[j]+=v
        return None
    out=rec(0)
    assert out is not None
    assert sum(0<out[j]<c[j] for j in cols)<=len(rows)
    return out

def verify(table,p,b,c):
    n,m=len(table),len(c)
    B=range(b,n)
    D=tuple(map(sum,zip(*table)))
    supply=list(map(sum,table))
    rows=[{j for j,v in enumerate(row) if v} for row in table]
    v=list(map(len,rows))
    assert min(D)>0 and min(supply)>0 and all(0<=x<=y for x,y in zip(c,D))
    assert sum(D)-sum(c)==sum(supply[:b]) and sum(0<x<y for x,y in zip(c,D))<=b
    p=tuple(p)+(0,)
    touches=[[i for i in range(n) if j in rows[i]] for j in range(m)]
    def nxt(i,j): return next((k for k in touches[j] if k>i),n)
    first=[w[0] for w in touches]
    d=[sum(first[j]<i for j in rows[i]) for i in range(n)]
    sweeps=[i for i in B if p[i]>p[i+1]]
    U=sum(p[i] for i in B)
    V=sum(p[i]*v[i] for i in B)
    rep=sum(p[i]*d[i] for i in B)
    S={i:sum(x>0 and t<=i for x,t in zip(c,first)) for i in sweeps}
    L=sum((p[i]-p[i+1])*sum(x==0 and t<=i for x,t in zip(c,first)) for i in sweeps)
    Q=sum((p[i]-p[i+1])*S[i] for i in sweeps)
    assert Q==p[b]*sum(t<b for t in first)+V-rep-L
    B0=b*p[b]+L
    g,h=Counter(),Counter()
    negatives=[]
    payers=[[] for i in range(n+1)]
    def offer(rr,expiry,kind):
        if kind!='tree':
            negatives.append(max(sum(p[j] for j in expiry.values())-p[rr[0]],0))
        head=rr[0]
        js=sorted(set().union(*(rows[i] for i in rr)))
        assert set(js)==set(expiry)
        intro={j:first[j] for j in js}
        assert all(intro[j] in rr for j in js)
        if any(c[j]!=D[j] for j in js): return None
        pre=sum(p[i]*(v[i]-1) for i in rr)
        profit=sum(p[intro[j]]-p[expiry[j]] for j in js)-pre
        assert profit==p[head]-sum(p[e] for e in expiry.values())
        if profit<=0: return None
        res=list(c)
        if kind=='tree':
            res=plan(rr,js,rows,supply,c)
            if any(c[j]-res[j]!=sum(table[i][j] for i in rr) for j in js):
                tally['alternative_tree_flow']+=1
        else:
            amt=sum(supply[i] for i in rr)
            for j in sorted(js,key=lambda j:(p[expiry[j]],j)):
                sub=min(amt,res[j])
                res[j]-=sub
                amt-=sub
            assert amt==0
        return tuple(rr),js,profit,tuple(res),{
          i:sum(intro[j]<=i<expiry[j] for j in js) for i in sweeps}
    single={}
    mixed=[]
    for i in B:
        if d[i] or v[i]>2: continue
        ex={j:nxt(i,j) for j in rows[i]}
        rr=[i]
        if v[i]==1:
            j,=rows[i]
            single[i]=offer(rr,ex,'pair')
            g[i]+=1
            h[ex[j]]+=1
            payers[ex[j]].append(i)
            if ex[j]<n and v[ex[j]]==1:
                rr.append(ex[j])
                ex[j]=nxt(rr[-1],j)
        g[i]+=1
        for k in ex.values():
            h[k]+=1
            payers[k].append(i)
        o=offer(rr,ex,'mixed')
        sh=single.get(i)
        if sh: assert o and o[2]>=sh[2]
        if o: mixed.append((o,sh))
    r={i:g[i]-h[i]+v[i]+3*d[i]-3 for i in B}
    R=sum(p[i]*r[i] for i in B)
    trees=[]
    groups={}
    for i in B:
        assert r[i]>=0
        if r[i]:
            assert v[i]<=4*r[i] and d[i]<=2*r[i]
        elif not d[i]:
            groups[i]=[i]
        else:
            assert (v[i],d[i],h[i]) in ((1,1,1),(2,1,2))
            root,=set(payers[i])
            assert root in groups
            groups[root].append(i)
    T=sum(negatives)
    assert 3*sum(p[i] for i in groups)+T>=V-4*R
    tally["negative_profit_credit"]+=int(T>0)
    if 3*sum(p[i] for i in groups)<V-4*R:
        tally["negative_credit_necessary"]+=1
    for rg in groups.values():
        jj=set().union(*(rows[k] for k in rg))
        if len(jj)+len(rg)==5:
            assert len(rg)==3 and len(jj)==2
    declared=set()
    for i,allrows in groups.items():
        js=set().union(*(rows[k] for k in allrows))
        assert sum(v[k] for k in allrows)==len(js)+len(allrows)-1<=4
        assert declared.isdisjoint(js)
        declared.update(js)
        if any(D[j]!=c[j] for j in rows[i]): continue
        # Find earliest external contact by columns, not by child deadline counts.
        stops=[k for j in js for k in touches[j] if k not in allrows]
        assert all(k>=i and r[k]>0 for k in stops)
        missing=[first[j] for j in js if D[j]!=c[j]]
        end=min(stops+missing+[n])
        rr=[k for k in allrows if k<end]
        cols=set().union(*(rows[k] for k in rr))
        if end<n: tally['truncated_by_missing' if end in missing else 'truncated_by_external']+=1
        o=offer(rr,{j:end for j in cols},'tree')
        if o:
            tally['tree_cells_'+str(sum(v[k] for k in rr))]+=1
            trees.append((o,None))
    A=sum(o[2] for o in single.values() if o)
    X=sum(o[2] for o,sh in mixed)
    Z=sum(o[2] for o,sh in trees)
    assert A==sum(sh[2] for o,sh in mixed if sh)
    assert A+X>=3*U-V-3*rep+R+T-2*B0
    assert 3*Z>=V-T-22*R-9*B0
    for family in (mixed,trees):
        usedrow=set()
        usedcol=set()
        for o,sh in family:
            assert usedrow.isdisjoint(o[0]) and usedcol.isdisjoint(o[1])
            usedrow.update(o[0])
            usedcol.update(o[1])
            if sh and sh!=o: tally['nontrivial_projection']+=1
        for i in sweeps:
            prefix=sum(supply[b:i+1])
            assert sum(o[4][i] if sh is None else max(o[4][i],sh[4][i]) for o,sh in family)<=S[i]
            # Test the maximum program at every knot including all option knots.
            knots={0,*c}
            for options in family:
                for o in options:
                    if o: knots.update(o[3])
            for l in knots:
                rhs=S[i]*l+sum(max(x-l,0) for x in c)-prefix
                lhs=0
                for options in family:
                    coef=[0]
                    for o in options:
                        if not o: continue
                        rr,js,_,res,k=o
                        coef.append(k[i]*l-sum(supply[z] for z in rr if z<=i)
                            +sum(max(c[j]-l,0)-max(res[j]-l,0) for j in js))
                    lhs+=max(coef)
                    tally['signed_negative']+=int(min(coef)<0)
                assert lhs<=rhs,(table,p,b,c,family,i,l,lhs,rhs)
                tally['max_tests']+=1
    tally['histories']+=1
    return U,V,Q,A,X,Z

def run():
    assert verify([[1,0,0],[0,1,1]],[1,1],0,(1,1,1))==(2,3,3,1,2,2)
    # All positive-margin binary tables up to 4 by 3, two price schedules,
    # every incoming integral balance meeting the partial-count invariant.
    for n,m in product(range(1,5),range(1,4)):
        atoms=[x for x in product((0,1),repeat=m) if any(x)]
        for t in product(atoms,repeat=n):
            D=tuple(map(sum,zip(*t)))
            if min(D)==0: continue
            prefix=[sum(map(sum,t[:i])) for i in range(n)]
            for c in product(*(range(z+1) for z in D)):
                used=sum(D)-sum(c)
                if used not in prefix: continue
                b=prefix.index(used)
                if sum(0<x<y for x,y in zip(c,D))>b: continue
                for p in ([1]*n,list(range(n,0,-1))):
                    verify(t,p,b,c)
    print("binary histories incl. schedules",tally['histories']-1)
    rng=Random(876011)
    for _ in range(5000):
        n,m=rng.randint(2,10),rng.randint(1,8)
        t=[[0]*m for i in range(n)]
        for row in t:
            for j in rng.sample(range(m),min(m,rng.choice([1,1,1,2,2,3,4]))):
                row[j]=rng.randint(1,7)
        for j in range(m):
            if not any(row[j] for row in t): t[rng.randrange(n)][j]=1
        b=rng.randrange(n)
        p=sorted(rng.choices([1,2,3,5,12,29],k=n),reverse=True)
        c=list(map(sum,zip(*t)))
        rem=sum(map(sum,t[:b]))
        for j in rng.sample(range(m),m):
            used=min(rem,c[j])
            c[j]-=used
            rem-=used
        verify(t,p,b,c)
    for k,v in sorted(tally.items()):
        print(k,v)
        assert v>0
    assert tally["tree_cells_4"] and tally["nontrivial_projection"]
    assert tally['negative_credit_necessary']>0
    print("PASS")
if __name__=="__main__": run()
