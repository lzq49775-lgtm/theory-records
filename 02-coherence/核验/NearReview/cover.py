"""Independent rational cover. All comparisons (including spectra) are exact."""
from geometry import F, check, inputs, CASES, interv, steps
from math import isqrt,ceil
from itertools import product
from functools import cache

def up(x):
    m=1<<34
    q=F(1+isqrt(x.numerator*m*m//x.denominator),m)
    check(q*q>x)
    return q

def all_rho(data):
    # These rows need no dominance or high-rho theorem.
    print('n M*1e9 P lower_Y scaled_cut_discriminant_slack*1e6')
    for n in (2,3,4,10,11):
        d,v=(F(q,1000) for q in CASES[n])
        [(b,e,T,w,c,P)]=data[n]
        check(b==15 and e==0)
        if n in (3,4):
            w,c,P=F('.36'),F(8),F('4.48')
        M,_,_=steps(n,b,e,T,w,c,P,d,v)
        check(T-b>11 and 4*b>T*T*v*v)
        if n==11:
            print(n,M*10**9,P,(T-b)/11,'no_cut')
            continue
        m=(interv((1-d)**2/n)).root()
        check(b*m.low()>v*up(b*b+T*T) and m.low()>v)
        gap=4*(m.low()-v)**2*(4*b-T*T*m.high()*v)-P*P
        check(gap>0,n,gap)
        print(n,M*10**9,P,(T-b)/11,(10**6*gap)//1)
    print('PASS any eigenmode, all rho >= 1, n=2,3,4,10,11')

def root(d,x):
    # First dyadic t with 1/t+(d-1)^2/(d-t)>d+x.
    p=1<<25
    l,h=p,d*p
    while h-l>1:
        a=(l+h)//2
        if d*(a-p)**2*x.denominator > x.numerator*a*(d*p-a):
            h=a
        else:
            l=a
    t=F(h,p)
    check(1<t<d and 1/t+(d-1)**2/(d-t)>d+x)
    return t

@cache
def roots(x):
    t=root(10,x)
    return root(8,x),t*((10-t)/9)**9

def spectral(C,u,gamma,kappa,miss,delta):
    if delta<0:
        return 1
    c=C/kappa
    l2=C*C*u*u/kappa
    # Apply the ordered-Schur estimate to A/gamma, without rounding l.
    if l2<=3*gamma**2 and F(9,2)*gamma-8*c-delta>0:
        if 3*(F(9,2)*gamma-8*c-delta)**2>64*l2:
            return 2
    if delta>8*gamma or c>=gamma*(1-miss):
        return None
    t,det=roots(delta/gamma)
    if t*c>=gamma*(1-miss):
        return None
    # Solve the cut test for p=h^2 and propose an h slightly above sqrt(p).
    p=t*c*l2/((gamma*(1-miss)-t*c)*gamma**2)
    if p>=1:
        return None
    h=up(p)
    if 0<h<1 and h*h*((10-2*h)/8)**8<det:
        check(t*c*(1+l2/(h*gamma)**2)<gamma*(1-miss))
        return 3
    return None

def support_row(n,d,v,b,T,P):
    m2=(1-d)**2/n
    check(b*b*m2>v*v*(b*b+T*T))
    return T,b,b*m2-v*up(m2*(b*b+T*T)),P

@cache
def polynomial(mid):
    # H(u) and its derivative from eight nonnegative terms.
    A=4*sum(mid**(2*j)/(2*j-1) for j in range(1,9))
    B=8*sum(j*mid**(2*j-1)/(2*j-1) for j in range(1,9))
    return A,B

def verify(n,params,gamma=F(1)):
    check(0<gamma<=1 and 5<=n<=9)
    d,v=(F(x,1000) for x in CASES[n])
    k=F(n*(11-n),11)
    pe=F(77,n)*v*v
    check(pe<1 and F(25,49)>F(1,2))
    a=2-F(4,n)
    B=2+F(4,n)
    rows=[[],[]]
    for b,e,T,w,c,P in params:
        rows[e].append(support_row(n,d,v,b,T,P))
    base=support_row(7,d,v,15,F('24.19'),F('.073')) if n==7 else None
    if n==7:
        check(any((b,e)==(15,0) for b,e,*_ in params))
    m=(1-d)/up(F(n))
    check(m>v)
    Cmax=F(ceil(1/(m-v)**2))
    todo=[((F(0),Cmax),(F(0),F(1)),(F(1),F(27,20)))]
    leaves=[0]*4
    while todo:
        domain=todo.pop()
        Cs,U,R=domain
        C,u=Cs[1],U[1]
        middle=sum(U)/2
        val,sl=polynomial(middle)
        # Two different convex tangent inequalities, kept together only at corners.
        X=[val+sl*(w-middle) for w in U]
        Y=[B*pay-8*middle*(2*w-middle) for w,pay in zip(U,X)]
        def local(row,loss=F(0)):
            t,b,z,P=row
            A=[min(t*r-b,(1-v*v)*(t*r-b))-loss for r in R]
            return A,[z-P*w for w in U]
        xrows=[local(s) for s in rows[0]]
        if base:
            L=1-v*v-F('.38')*v*C-F('.88')*C*u
            if L>0:
                loss=F('1.614')*(C*u)**2/(4*L)
                xrows.append(local(base,loss))
        def worst(outer,inner):
            return max(outer)-min(y*x for x in Cs for y in inner)
        def ent(x):
            return worst([11*r*r-f for r,f in zip(R,x[0])],
                         [t+y for t,y in zip(X,x[1])])
        if any(ent(s)<0 for s in xrows):
            leaves[0]+=1
            continue
        def joint(x,y):
            outer=[(11*B-8)*r*r-(B-a)*s-a*t for r,s,t in zip(R,x[0],y[0])]
            inner=[p+(B-a)*s+a*t for p,s,t in zip(Y,x[1],y[1])]
            return worst(outer,inner)/4
        yrows=[local(s) for s in rows[1]]
        delta=min(joint(x,y) for x,y in product(xrows,yrows))
        reason=spectral(C,u,gamma,k,pe,delta)
        if reason:
            leaves[reason]+=1
            continue
        widths=[(hi-lo)*wt for (lo,hi),wt in zip(domain,(2,3,5))]
        j=max(range(3),key=widths.__getitem__)
        check(widths[j]>F(1,1<<20),'open',n,gamma,domain,delta)
        lo,hi=domain[j]
        for piece in [(lo,(lo+hi)/2),((lo+hi)/2,hi)]:
            todo.append(domain[:j]+(piece,)+domain[j+1:])
    print('gamma',gamma,'n',n,'leaves',*leaves,'total',sum(leaves),flush=True)
    return leaves

if __name__=="__main__":
    data=inputs()
    all_rho(data)
    for n in range(5,10):
        verify(n,data[n])
    print('PASS low-rho exclusion')
    check(F('.92')**2 > 10*F('.08')**2)
    for n,(d,v) in CASES.items():
        check(8*d**2>=n*100 and (v>=10 or n==11) and (1000-d)**2>n*v*v)
    for n,g in zip(range(5,10), ('.95','.975','.999','.99','.95')):
        verify(n,data[n],F(g))
    print('PASS strengthened gap estimates at 1 <= rho <= 1.35')
