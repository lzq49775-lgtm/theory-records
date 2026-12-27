"""Finite, exact tests of PairCredit lemmas. Only Python >=3.10 standard library.
Not a full instance solver. The rounding test starts from known feasible LP points.
"""
from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations, product, accumulate
from random import Random

R=Random(267123)
stats=Counter()
def pos(x): return max(0,x)
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def p1(a): return tuple(accumulate(a))
def value(c,l): return sum(pos(z-l) for z in c)
def sublists(x):
    for k in range(len(x)+1): yield from combinations(x,k)

@dataclass(frozen=True)
class Star:
    rows:tuple
    cols:tuple
    residual:tuple
    k:tuple
    mass:tuple
    profit:int
    @property
    def vertices(self):
        return set(self.rows)|{-j-1 for j in self.cols}

def make(rows,cols,release,c,a,h,u):
    rem=[c[j] for j in cols]
    taken=sum(a[i] for i in rows)
    for j in range(len(cols)):
        z=min(rem[j],taken)
        rem[j]-=z
        taken-=z
    assert taken==0
    k=tuple(len(cols)*int(h[rows[0]]<=t<release) for t in range(len(u)))
    mass=tuple(sum(a[i] for i in rows if h[i]<=t) for t in range(len(u)))
    return Star(tuple(rows),tuple(cols),tuple(rem),k,mass,
                sum((v-w)*q for v,w,q in zip(u,u[1:]+[0],k))-(len(cols)-1)*u[h[rows[0]]])

def w(e,c,t,l):
    return e.k[t]*l-e.mass[t]+sum(pos(c[j]-l)-pos(r-l) for j,r in zip(e.cols,e.residual))
def deriv(e,c,l,right):
    if right:return sum(r<=l<c[j] for j,r in zip(e.cols,e.residual))
    return sum(r<l<=c[j] for j,r in zip(e.cols,e.residual))

def observe(mat,start,end,c,tiers,scale):
    n,m=len(mat),len(c)
    a=list(map(sum,mat))
    b=list(map(sum,zip(*mat)))
    J=[[j for j,v in enumerate(r) if v] for r in mat]
    I=[[i for i in range(n) if mat[i][j]] for j in range(m)]
    v=list(map(len,J))
    d=[sum(I[j][0]!=i for j in J[i]) for i in range(n)]
    g=[sum((I[j][0]==i and v[i]>1) or
           (I[j][0]!=i and I[j][1]==i and v[I[j][0]]==1) for j in J[i]) for i in range(n)]
    z=[2*(k-1)+dd-gg for k,dd,gg in zip(v,d,g)]
    assert min(z)>=0
    if max(a)>10**10:stats['large_mass_blocks']+=1
    ps=list(accumulate(d))
    # Prefix lemma for all acyclic support graphs in the exhaustive family.
    if n==m==3:
        colors=list(range(n+m))
        cycle=False
        for i,cols in enumerate(J):
            for j in cols:
                old,new=colors[i],colors[j+n]
                if old==new: cycle=True
                colors=[new if x==old else x for x in colors]
        if not cycle:
            assert all(x<i+1 for i,x in enumerate(ps))
            stats['forest_prefixes']+=n
    assert sum(b)-sum(c)==sum(a[:start]) and sum(0<c[j]<b[j] for j in range(m))<=start
    L=tiers[-1]+1
    h=[-1]*start+tiers+[L]*(n-end)
    u=[scale*3**(L-1-t) for t in range(L)]
    dv=[x-y for x,y in zip(u,u[1:]+[0])]
    f=[u[h[i]]*F(3*n-i,3*n) if start<=i<end else 0 for i in range(n)]
    chosen=[]
    for i in range(start,end):
        if not all(I[j][0]==i and c[j]==b[j] for j in J[i]):continue
        if v[i] not in (1,2):continue
        rows=[i]
        if v[i]==1:
            hits=I[J[i][0]]
            if len(hits)>1 and hits[1]<end and v[hits[1]]==1:rows.append(hits[1])
        release=min((h[q] for j in J[i] for q in I[j] if q not in rows), default=L)
        e=make(rows,J[i],release,c,a,h,u)
        if e.profit>0:chosen.append(e)
    assert len(set().union(*(e.vertices for e in chosen)))==sum(len(e.vertices) for e in chosen)
    s=[];gone=[];dem=[]
    for t in range(L):
        T=[j for j in range(m) if h[I[j][0]]<=t]
        s.append(sum(c[j]>0 for j in T))
        gone.append(len(T)-s[-1])
        dem.append(sum(a[i] for i in range(start,end) if h[i]<=t))
        active=[j for j in T if c[j] and (h[I[j][0]]<0 or c[j]<b[j] or v[I[j][0]]>1
                                  or (len(I[j])>1 and h[I[j][1]]<=t))]
        reserved=[j for j in T if c[j] and j not in active]
        assert all(v[I[j][0]]==1 and c[j]>=a[I[j][0]] for j in reserved)
        assert sum(c[j] for j in active)+sum(a[I[j][0]] for j in reserved)>=dem[-1]
        assert len(active)<=2*sum(v[:start])+sum(g[i] for i in range(start,end) if h[i]<=t)
        for l in {0,*c,*(r for e in chosen for r in e.residual)}:
            assert sum(pos(w(e,c,t,l)) for e in chosen)<=s[-1]*l+value(c,l)-dem[-1]
            stats['lp_comparator_checks']+=1
        # Check via sorted capacities, with no slopes or threshold formulas.
        for subset in sublists(chosen):
            cap=list(c)
            for e in subset:
                for j,r in zip(e.cols,e.residual): cap[j]=r
            q=s[-1]-sum(e.k[t] for e in subset)
            assert q>=0 and sum(sorted(cap,reverse=True)[:q])>=dem[-1]-sum(e.mass[t] for e in subset)
            stats['subset_prefixes']+=1
        stats['exhausted_prefixes']+=bool(gone[-1])
    assert dot(dv,s)==u[0]*(sum(v[:start])-sum(d[:start]))+sum(u[h[i]]*(v[i]-d[i]) for i in range(start,end))-dot(dv,gone)
    assert sum(e.profit for e in chosen)>=sum(f)-dot(f,d)-5*dot(f,z)-start*u[0]-dot(dv,gone)
    stats['comparator_blocks']+=1

def exhaust():
    for bits in product(range(2),repeat=9):
        mat=[bits[3*i:3*i+3] for i in range(3)]
        b=list(map(sum,zip(*mat)))
        if not all(b) or not all(map(sum,mat)):continue
        stats['binary_supports']+=1
        for start in range(3):
            for end in range(start+1,4):
                for c in product(*(range(q+1) for q in b)):
                    if sum(b)-sum(c)!=sum(map(sum,mat[:start])) or sum(0<v<q for v,q in zip(c,b))>start:continue
                    for cuts in product(range(2),repeat=end-start-1):
                        observe(mat,start,end,c,list(accumulate((0,)+cuts)),1)
    for _ in range(900):
        n,m=R.randint(2,8),R.randint(2,10)
        V=10**R.choice([0,1,18,49])
        mat=[[0]*m for i in range(n)]
        for i in range(n):mat[i][R.randrange(m)]=V+R.randrange(5)
        for j in range(m):mat[R.randrange(n)][j]+=2*V+R.randrange(9)
        b=list(map(sum,zip(*mat)))
        start=R.randrange(n)
        end=R.randint(start+1,n)
        used=sum(map(sum,mat[:start]))
        c=list(b)
        for j in R.sample(range(m),m):
            v=min(used,c[j]); c[j]-=v; used-=v
        observe(mat,start,end,c,list(accumulate([0]+[R.randrange(2) for _ in range(end-start-1)])),R.randint(1,10))


def dependency(indices,columns):
    """A first linear dependence on a given subset of columns."""
    echelon={}
    for i in indices:
        col=list(map(F,columns[i]))
        co={i:F(1)}
        for j in range(len(col)):
            if not col[j]:continue
            if j not in echelon:
                t=col[j]
                echelon[j]=([z/t for z in col],{k:v/t for k,v in co.items()})
                break
            row,rep=echelon[j]; t=col[j]
            for k,v in rep.items():co[k]=co.get(k,0)-t*v
            col=[x-t*y for x,y in zip(col,row)]
        else:return {k:v for k,v in co.items() if v}
    return None

def rounding(c,a,h,u,s,E,x,p,J):
    n=len(E)
    ids=list(range(n))
    L=len(u)
    dv=[x-y for x,y in zip(u,u[1:]+[0])]
    Q=dot(s,dv)
    y=[p*f for f in x]
    W=[e.profit for e in E]
    K0=[];pivots=[];threshold={0,*c,*(r for e in E for r in e.residual)}
    assert all(e.profit>0 for e in E)
    pred=[list(W)]; charge=list(W)
    calc=lambda row,v:dot(row,v)
    pi=calc(W,x)
    den=max(c)
    seen=defaultdict(list)
    verts=[e.vertices for e in E]
    for i,v in enumerate(verts):
        for j in v:seen[j].append(i)
    assert all(sum(x[i] for i in g)<=1 for g in seen.values())
    for t in range(L):
        kk=[e.k[t] for e in E]
        assert dot(kk,x)<=s[t]
        k0=dot(kk,y); K0.append(k0);pred.append(kk)
        mass=sum(v for v,r in zip(a,h) if r<=t)
        funcs={}
        for l in threshold:
            sig=s[t]*l+value(c,l)-mass
            wt=[w(e,c,t,l) for e in E]
            assert dot(x,list(map(pos,wt)))<=sig
            funcs[l]=sig-dot(wt,y)
            stats['signed_negative']+=sum(v<0 for v in wt)
        cur=[]
        for j in range(J+1):
            eta=k0*j/J
            l=min(threshold,key=lambda l:(funcs[l]+eta*l,l))
            cur.append((eta,l))
            pred.extend(([pos(w(e,c,t,l)) for e in E],[deriv(e,c,l,True) for e in E],[deriv(e,c,l,False) for e in E]))
            stats['zero_pivot']+=l==0
            stats['tied_pivot']+=c.count(l)>1
        assert all(l>=q for (_,l),(_,q) in zip(cur,cur[1:]))
        pivots.append(cur)
        smallest=cur[-1][1]
        assert sum(z>smallest for z in c)*(1-p)<=s[t]
        for i,e in enumerate(E):charge[i]+=dv[t]*sum(c[j]>smallest for j in e.cols)
    assert dot(charge,x)<=(1+1/(1-p))*Q
    r=len(pred)
    assert r==1+L*(1+3*(J+1))
    basis=list(zip(*pred))
    adj=defaultdict(dict)
    for g in seen.values():
        for i,j in combinations(g,2):adj[i][j]=adj[j][i]=min(charge[i],charge[j])
    phi=lambda v:sum(q*v[i]*v[j] for i in ids for j,q in adj[i].items() if j<i)
    init=phi(y)
    assert init<=3*p*p*dot(charge,x)/2
    old=[dot(row,y) for row in pred]
    while True:
        independent=[]; covered=set()
        for i in ids:
            if 0<y[i]<1 and not (covered & verts[i]):
                independent.append(i);covered.update(verts[i])
                if len(independent)>r:break
        if len(independent)<=r:break
        coeff=dependency(independent,basis)
        assert coeff
        slope=sum(d*sum(q*y[j] for j,q in adj[i].items()) for i,d in coeff.items())
        if slope>0:coeff={k:-v for k,v in coeff.items()}
        step=min(((1-y[i]) if d>0 else -y[i])/d for i,d in coeff.items())
        for i,d in coeff.items():y[i]+=step*d;assert 0<=y[i]<=1
        stats['null_moves']+=1
    assert old==[dot(row,y) for row in pred]
    assert phi(y)<=init
    used=set();keep=[]
    for i in sorted(ids,key=lambda j:-charge[j]):
        if y[i]==1:
            if not (used&verts[i]):
                keep.append(i);used.update(verts[i])
            else:stats['integer_conflicts']+=1
    stats['retained']+=len(keep)
    stats['discarded_fractional']+=sum(0<q<1 for q in y)
    v=list(y)
    for i in keep:v[i]-=1
    assert min(v)>=0
    assert dot(v,charge)<=12*r*u[0]+phi(y)
    alpha=3*p*p*(1+1/(1-p))/2
    assert dot(v,charge)<=12*r*u[0]+alpha*Q
    cap=list(c)
    stars=[]
    for i in keep:
        e=E[i];stars.append(e)
        for j,b in zip(e.cols,e.residual):cap[j]=b
    extra=0
    residual_ids=[i for i in sorted(range(len(a)),key=h.__getitem__) if i not in used]
    csr=list(sorted(cap,reverse=True)); ptr=0
    delta=p/J
    for t in range(L):
        subset=[a[i] for i in residual_ids if h[i]<=t]
        kdrop=dot(v,[e.k[t] for e in E])
        eta,l=next(pair for pair in pivots[t] if pair[0]>=kdrop)
        minimum=pivots[t][-1][1]
        assert 0<=eta-kdrop<=delta*s[t]
        B=delta*s[t]+dot(v,[sum(c[j]>minimum for j in e.cols) for e in E])
        count=s[t]-sum(e.k[t] for e in stars)
        assert count>=0 and count*l+value(cap,l)>=sum(subset)
        if l>0:assert count<=sum(z>=l for z in cap)
        assert count+B>=sum(z>l for z in cap)
        for l2 in threshold:
            assert (count+B)*l2+value(cap,l2)>=sum(subset)
            stats['all_threshold_tests']+=1
        for i in residual_ids:
            if h[i]!=t:continue
            amount=a[i]
            degree=0
            while amount:
                while not csr[ptr]:ptr+=1
                z=min(csr[ptr],amount)
                amount-=z;csr[ptr]-=z;degree+=1
            extra+=degree-1
        assert extra<=count+B
    assert sum(0<x<q for x,q in zip(cap,c))<=len(stars)
    # Refill from scratch to get the actual final block cost by tier.
    spent=sum(u[h[i]] for i in range(len(a)))
    spent+=sum(u[h[e.rows[0]]] for e in stars if len(e.cols)==2 and e.residual[1]<c[e.cols[1]])
    cs=sorted(cap,reverse=True);ptr=0
    for i in residual_ids:
        amount=a[i];degree=0
        while amount:
            while not cs[ptr]:ptr+=1
            z=min(cs[ptr],amount)
            amount-=z;cs[ptr]-=z;degree+=1
        spent+=u[h[i]]*(degree-1)
    base=sum(u[t] for t in h)
    assert spent<=base+(1+delta)*Q-p*pi+dot(v,charge)
    assert spent<=base+(1+delta+alpha)*Q-p*pi+12*r*u[0]
    stats['rounding_blocks']+=1


def synthesize(n,L,seed,p,J):
    # Build multiple legal disjoint three-vertex packings, then average them.
    rand=Random(seed)
    c=[]; a=[]; h=[]; plan=[]
    hist=[0]*L
    u=[4**(L-t) for t in range(L)]
    for q in range(n):
        i,j=len(a),len(c)
        t=rand.randrange(L)
        form=rand.randrange(3)
        b=rand.choice((3,3,4,5))
        slack=int(rand.randrange(3)>0)
        v=rand.randint(t,L-1)
        if form==0:
            c.extend((b,3));cols=(j,j+1)
            a.append(b+3-slack);h.append(t);rows=(i,)
        elif form==1:
            c.append(b);cols=(j,)
            a.extend((1,b-1-slack));h.extend((t,v));rows=(i,i+1)
        else:
            c.append(b);cols=(j,)
            a.append(b-slack);h.append(t);rows=(i,)
        hist[t]+=len(cols)
        release=L
        if slack and rand.randrange(3):
            base_t=h[rows[-1]]
            release=rand.randint(base_t,L-1)
            a.append(1);h.append(release)
        plan.append((rows,cols,release))
    def permute(keys):
        groups=defaultdict(list)
        for i,k in enumerate(keys):groups[k].append(i)
        return {i:j for g in groups.values() for i,j in zip(g,rand.sample(g,len(g)))}
    freq=Counter()
    for _ in range(3):
        row=permute(zip(a,h));col=permute(c)
        for rows,cols,l in plan:
            e=make(tuple(row[i] for i in rows),tuple(col[j] for j in cols),l,c,a,h,u)
            if e.profit>0:freq[e]+=1
    assert sum(a)<=sum(c)
    order=list(freq);rand.shuffle(order)
    x=[F(freq[e],3) for e in order]
    rounding(c,a,h,u,p1(hist),order,x,p,J)

def ratio():
    p=F(1,13);J=1000;rho=F(100001,100000);K=10**10;tau=F(1,10**26)
    assert (1+2*rho)*p<=1-p
    xi=rho/(K*(rho-1))
    a=2*(rho-1)+2*xi+2*tau*rho/(rho-1)
    r=1+K*(1+3*(J+1))
    alpha=3*p*p*(1+1/(1-p))/2
    delta=p/J
    x0=(1+delta+alpha)*rho-1+(1+delta+alpha+p)*xi+24*r*tau*rho/(rho-1)
    bound=(3-2*p+(1-p)*a+x0)/(2-p)
    assert bound==F(3025924591582326390027300273,2031250000000000000000000000)
    assert bound<F(1489686,1000000)
    print('a',a,'alpha',alpha,'x0',x0,'r',r,'bound',bound,float(bound))

if __name__=='__main__':
    ratio()
    exhaust()
    for seed in range(45):
        synthesize(92 if seed%4 else 125, 1+seed%3,seed,[F(1,13),F(1,3),F(3,4),F(5,6)][seed%4],1+seed%3)
    print(dict(stats))
    for k in ('null_moves','integer_conflicts','retained','signed_negative','zero_pivot','tied_pivot','exhausted_prefixes'):
        assert stats[k]>0
