"""Rational test of the recovery interface. No search over theorem parameters.
Two parallel labels are different outcomes for the same reserved cell.
The error bound here is for the specified local law, not for all packings.
"""
from fractions import Fraction as Q

def pos(x):
    return max(x,0)

def fixture(scale, unit, prices, split, verbose=False):
    # 16 equal balances, 9 half-column offers in tier 0, two unreserved rows
    # in tier 1, and a free row.  Prices are actual fees in these examples.
    b=[6*scale]*16
    a=[3*scale]*9+[split*scale,(24-split)*scale,45*scale]
    f=[prices[0]*unit]*9+[prices[1]*unit]*2+[Q(0)]
    assert sum(a)==sum(b) and min(a+b)>0
    u=[f[0],f[9]]
    delta=[u[0]-u[1],u[1]]
    prefixes=[9,11]
    quota=[6,10]
    alpha=Q(7,6)
    # A label reserves (i,i) and expires after the second tier.
    row=[0,0]+list(range(1,9))
    y=[Q(1,4)]*2+[Q(1,3)]*7+[Q(1,6)]
    assert len(row)==len(y) and sum(y)==3
    def hinges(c,l):
        return sum(pos(v-l) for v in c)
    def W(i,l):
        return l-a[i]+pos(b[i]-l)-pos(b[i]-a[i]-l)
    knots=sorted({0,*b,*(b[i]-a[i] for i in row)})
    def phi(t,l):
        return quota[t]*l+hinges(b,l)-sum(a[:prefixes[t]])-sum(
            p*W(i,l) for i,p in zip(row,y))
    def phi3(t,l):
        return phi(t,l)+3*alpha*l
    # Fixed statistics are chosen on the full vector, with its early loss.
    selected_cuts=[]
    v=[]
    for t in range(2):
        assert sum(y)<=quota[t] and all(phi(t,l)>=0 for l in knots)
        assert all(W(i,l)>=0 for i in row for l in knots)
        l=min(knots,key=lambda h:phi3(t,h))
        assert l==6*scale
        k=knots.index(l)
        slope_l=(phi3(t,l)-phi3(t,knots[k-1]))/(l-knots[k-1])
        slope_r=(phi3(t,l+scale)-phi3(t,l))/scale
        assert slope_l<0<slope_r
        z=slope_r/(slope_r-slope_l)
        assert z==[Q(1,2),Q(21,26)][t]
        def m(x): return Q(x>l)+z*(x==l)
        D=[m(b[i])-m(b[i]-a[i]) for i in row]
        H=[1-d for d in D]
        assert quota[t]+3*alpha-sum(map(m,b))-sum(p*h for p,h in zip(y,H))==0
        Z=[W(i,l)-l*h for i,h in zip(row,H)]
        selected_cuts.append((l,z,D,H))
        v.append(Z)
    v.append([sum(delta[t]*selected_cuts[t][2][k] for t in range(2)) for k in range(len(y))])
    assert all(len(set(vec))==1 for vec in v) and v[2][0]>0
    # Every statistic is a multiple of total occupancy. The first component
    # has outcomes A, B, empty. Merge B into A, then use pairwise transfers.
    # The final component (row 8) is removed early by construction.
    p=y.copy()
    early=p[-1]
    p[-1]=Q(0)
    p[0]+=p[1]
    p[1]=Q(0)
    before=sum(p)
    assert before==Q(17,6)
    steps=0
    while True:
        free=[j for j,w in enumerate(p) if 0<w<1]
        if len(free)<=1:break
        j,k=free[:2]
        h=min(1-p[j],p[k])
        p[j]+=h
        p[k]-=h
        steps+=1
        assert sum(p)==before and all(0<=q<=1 for q in p)
        assert all(sum((x-y0)*z for x,y0,z in zip(p,y,vec))==-early*vec[-1] for vec in v)
    k,=free
    assert p[k]==Q(5,6) and y[k]!=p[k]
    I=[int(x==1) for x in p]
    eta=[Q(0) for x in y]
    eta[-1]=early
    eta[k]=p[k]
    assert sum(I)==2 and sum(eta)<=alpha
    assert all(sum((x-i-h)*z for x,i,h,z in zip(y,I,eta,vec))==0 for vec in v)
    assert sum((y[j]-I[j])*v[2][j] for j in range(len(y)))!=(early+y[k])*v[2][k]
    # Build the physical matrix. Do not round or sort balances again by tier.
    matrix=[[Q(0) for c in b] for x in a]
    c=b[:]
    fixed=set()
    for i,binary in zip(row,I):
        if binary:
            assert i not in fixed
            fixed.add(i)
            matrix[i][i]=a[i]
            c[i]-=a[i]
    order=sorted(range(len(c)),key=lambda j:-c[j])
    bound=[]
    for t,(l,z,D,H) in enumerate(selected_cuts):
        q=quota[t]+3*alpha-sum(p*h for p,h in zip(y,H))-sum(i*d for i,d in zip(I,D))
        assert q==sum((x>l)+z*(x==l) for x in c)
        left=sum(a[:prefixes[t]])-sum(a[i] for i in fixed)
        assert q*l+hinges(c,l)-left==phi3(t,l)+sum(e*z0 for e,z0 in zip(eta,v[t]))
        assert all(q*h+hinges(c,h)>=left for h in knots)
        ceiling=-(-q.numerator//q.denominator)
        assert sum(c[j] for j in order[:ceiling])>=left
        bound.append(q)
    j=0
    for i,amount in enumerate(a):
        if i in fixed:continue
        while amount:
            col=order[j]
            take=min(c[col],amount)
            assert take>0
            matrix[i][col]+=take
            c[col]-=take
            amount-=take
            if not c[col]:j+=1
    assert list(map(sum,matrix))==a and list(map(sum,zip(*matrix)))==b and not any(c)
    assert min(map(min,matrix))>=0
    cells=[sum(q>0 for q in r) for r in matrix]
    for end,h in zip(prefixes,bound):
        assert sum(cells[:end])-end<=h
    cost=sum(q*p for q,p in zip(cells,f))
    first=sum(f)
    quota_cost=sum(d*q for d,q in zip(delta,quota))
    charged=first+sum(d*q for d,q in zip(delta,bound))
    assert charged==first+quota_cost+3*alpha*u[0]-sum(y)*u[0]+sum(e*g for e,g in zip(eta,v[2]))
    assert cost<=charged<=first+quota_cost-sum(y)*u[0]+6*alpha*u[0]
    if verbose:
        print("positive knots",*(x[0] for x in selected_cuts),"interpolation",*(x[1] for x in selected_cuts))
        print("transfers",steps,"old, final unresolved",y[k],p[k],"q",*bound)
        print("paid cells per row",cells[:-1],"free cells",cells[-1],"cost",cost,"quota bound",charged)
        for i,r in enumerate(matrix):
            print("row",i,*(str(j)+"="+str(x) for j,x in enumerate(r) if x))
    return cost

def lost_trees(L):
    # Four disjoint 3-column trees of mass 1/4 each, all removed.
    # This tests the error-vector implication, not the peeling rule.
    c=[L]*13+[L-1]*12
    a=3*(L-1)
    def F(l):
        return sum(pos(x-l) for x in c)
    def W(l):
        return 3*l-a+3*pos(L-1-l)
    def sigma(l):
        return 12*l+F(l)-4*a
    knots=(0,L-1,L)
    assert all(4*pos(W(l))<=sigma(l) for l in knots)
    # Main mass sum = 1, quota = 12. At l=L all D_e vanish.
    assert min(knots,key=lambda l:sigma(l)-W(l)+3*l)==L
    z=Q(12,13)
    assert 12+3-3-13*z==0 and W(L)-3*L==-a
    assert 12*L-4*a==sigma(L)-W(L)+3*L-a
    assert 11*L<4*a<=12*L
    # Replacing 3 alpha by 2 alpha would leave only 11 columns.
    assert sum(sorted(c,reverse=True)[:11])<4*a
    left=[0]*4
    rest=list(c)
    j=0
    for i in range(4):
        while left[i]<a:
            v=min(rest[j],a-left[i])
            left[i]+=v
            rest[j]-=v
            if not rest[j]:j+=1
    assert left==[a]*4 and j==11 and 0<rest[j]<L
    assert sum(rest)==sum(c)-4*a  # one free row takes this slack
    return Q(a,L)

if __name__=="__main__":
    for L in (13,100,10**30):
        assert lost_trees(L)==3-Q(3,L)
    print("PASS lost trees: 3 alpha succeeds, 2 alpha fails at three scales")
    fixture(Q(1),Q(1),(4,1),13,True)
    n=0
    for scale in (Q(1),Q(17,35),Q(31,10**60+7)):
        for price in ((4,1),(7,5),(1007,3)):
            for split in range(1,24):
                fixture(scale,Q(19,23),price,split)
                n+=1
    print("PASS",n,"scaled recoveries, parallel outcomes, strict interpolation, stale-marginal rejection")
