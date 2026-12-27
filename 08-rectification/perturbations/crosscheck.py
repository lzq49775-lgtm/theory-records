"""Independent check of a six-rod bridge, Python standard library, no external code."""
from fractions import Fraction as F
from itertools import product
from math import floor,ceil

BASE=(20,3,3,2,100,2)
EDGES=((0,1,"A"),(1,3,"A"),(3,4,"C"),(1,2,"C"),(0,2,"B"),(2,4,"C"))
WORST=(0,0,2,2,0,2)
ZERO=(0,)*7


class Poly(dict):
    """Exact multivariate sparse polynomials. No multiaffinity assumed."""
    def __init__(self,x):
        if isinstance(x,int):
            x={ZERO:x} if x else {}
        super().__init__((k,v) for k,v in x.items() if v)
    def __add__(self,x):
        m=dict(self)
        for k,v in Poly(x).items():m[k]=m.get(k,0)+v
        return Poly(m)
    __radd__=__add__
    def __mul__(self,x):
        m={}
        for k,v in Poly(x).items():
            for j,u in self.items():
                ij=tuple(a+b for a,b in zip(j,k))
                m[ij]=m.get(ij,0)+v*u
        return Poly(m)
    __rmul__=__mul__
    def __sub__(self,x):return self+(-1)*x
    def __rsub__(self,x):return x+(-1)*self


def degree(poly):
    return tuple(max((idx[i] for idx in poly),default=0) for i in range(7))


def reduced(w,Q,k):
    """Q=200q. Unknowns at nodes 1,2,3 are T1,K_C(T2),T3.
    Eliminate the two leaves first and evaluate the cut at terminal 4.
    k=0 denotes the forward experiment. Other k are reverse extensions.
    """
    a,b,c,d,e,f=w
    rev=bool(k)
    r,k,L,l,H=(64,k,600,13000+Q,0) if rev else (1,64,0,0,25800)
    M=d+e+f
    N=b+k*c
    j=e*l+f*H-200*d*(r-1)
    t=c*(200*(k-1)+H)
    v=a*L+200*d*(r-1)
    P=(a+b+r*d)*M-r*d*d
    m=v*M+d*j
    D=P*N-b*b*M
    X=m*N+b*M*t
    Y=r*d*(v*N+b*t)+j*((a+b+r*d)*N-b*b)
    Z=b*m+P*t
    I=((t+f*H)*D-k*c*Z-f*Y)*(-1 if rev else 1)
    J=(a*(L*D-X)+e*(l*D-Y))*(1 if rev else -1)
    assert I==J
    return D,X,Y,Z,I


def symbolic():
    a,b,c,d,e,f,Q=[Poly({tuple(int(i==j) for i in range(7)):1}) for j in range(7)]
    laws=[reduced((a,b,c,d,e,f),Q,k) for k in (0,1,64)]
    for k,row in zip((0,1,64),laws):
        assert all(max(degree(x))<=1 for x in row)
        if k==0: assert all(degree(x)[6]==0 for x in row)
        assert degree(row[0])[6]==0
        print('k',k,'terms in D,X,Y,Z,I:',*(len(x) for x in row))
    fwd= laws[0]
    assert laws[1][3]-200*laws[1][0]==laws[2][3]-200*laws[2][0]
    for r in laws[1:]:
        ab=fwd[4]*r[0]
        cd=fwd[0]*r[4]
        assert max(degree(ab))<=2 and max(degree(cd))<=2
        assert degree(ab)[6]==0 and degree(cd)[6]<=1
        for x in (ab*(13000+Q),cd*25800,cd*(25600+Q)):
            assert max(degree(x))<=2


def weights(idxs):return tuple((19+x)*y for x,y in zip(idxs,BASE))


def state(w,Q,k):
    D,x,y,z,I=reduced(w,Q,k)
    assert min(D,I)>0
    t=(F(x,200*D),F(y+63*200*D,64*200*D),F(z,200*D))
    assert 1<t[1]<2
    if k:assert 2<t[0]<3 and 0<t[2]<2
    else:assert 0<t[0]<1 and 2<t[2]<3
    return t,F(I,200*D)


def direct(w,Q,rev,t):
    # Original integrated conductivity. No assumed extension on any edge.
    law={"A":(1,1,1),"B":(1,64,F(Q,200)),"C":(1,64,64)}
    def K(material,x):
        return sum(v*max(0,min(1,x-i)) for i,v in enumerate(law[material]))
    T=(3*int(rev),*t,3*int(not rev))
    net=[0]*5
    for g,(i,j,m) in zip(w,EDGES):
        f=g*(K(m,T[j])-K(m,T[i]))
        net[i]+=f
        net[j]-=f
    assert net[1:4]==[0,0,0] and net[0]==-net[4]
    return abs(net[0])


def check_box():
    ranges={k:[[] for _ in range(3)] for k in (0,1,64)}
    branches={1:0,64:0}
    for idx in product([0,2],repeat=6):
        w=weights(idx)
        for Q in (198,202):
            results={}
            for k in (0,1,64):
                t,I=state(w,Q,k)
                results[k]=(t,I)
                for a,x in zip(ranges[k],t):a.append(x)
            assert (results[1][0][-1]>1)==(results[64][0][-1]>1)
            k=64 if results[1][0][-1]>1 else 1
            branches[k]+=1
            for j in (0,k):
                t,I=results[j]
                assert I==direct(w,Q,j!=0,t)
    def out(v):
        a,b=floor(min(v)*10**10),ceil(max(v)*10**10)
        def show(n):return f'{n//10**10}.{n%10**10:010d}'
        return f'[{show(a)}, {show(b)}]'
    for k,rows in ranges.items():
        print('Temperature enclosure k=',k,' '.join(out(v) for v in rows))
    print('Physical branches at 128 vertices:',branches)


def tensor(values):
    # For any quadratic on [0,1] its controls, doubled, are
    # 2*p(0), 4*p(1/2) - p(0) - p(1), 2*p(1).
    # Tensor application in seven directions, no corner products.
    for axis in range(7):
        step=3**axis
        for block in range(0,len(values),3*step):
            for j in range(block,block+step):
                a,b,c=values[j],values[j+step],values[j+2*step]
                values[j],values[j+step],values[j+2*step]=2*a,4*b-a-c,2*c
    return values


def comparison(k,low,r,g):
    # Evaluate true power-basis expressions at 3^7 different grid points.
    absolute,relative=[],[]
    coordinates=list(product(range(3),repeat=7))
    for ix in coordinates:
        w=weights(ix[:6])
        Q=low+ix[-1]
        D,_,_,_,I=reduced(w,Q,0)
        E,_,_,_,J=reduced(w,Q,k)
        A=I*E
        B=J*D
        Snum=25800 if low==198 else 25600+Q
        Sden=13000+Q
        absolute.append(A*r.denominator-B*r.numerator)
        relative.append(A*Sden*g.denominator-B*Snum*g.numerator)
    for name,values in (('R',absolute),('R/S',relative)):
        controls=tensor(values)
        assert len(controls)==2187 and min(controls)>=0
        zeros=[q for q,v in zip(coordinates,controls) if v==0]
        assert zeros==([WORST+(2,)] if k==1 and low==200 else [])
        print(f'k={k}, 200q in [{low},{low+2}], {name}: zeros={len(zeros)}, min positive scaled control={min(x for x in controls if x>0)}')


def series(q):
    """Verify all cells of an optimal path and the attaining chain."""
    m=max(q,F(1))
    S=(128+m)/(65+q)
    h=m/(q*S)
    l=(q*S-m)/64
    points=[(0,3),(1,3-h),(1+l,2),(2,2-(1-l)/S),(1+l+S,1),(3,0)]
    law={'A':(1,1,1),'B':(1,64,q),'C':(1,64,64)}
    labels=('A' if q>1 else 'B','B','B','C','C')
    for (x,y),(X,Y),tag in zip(points,points[1:],labels):
        i,j=int(x),int(Y)
        assert 0<=i<=2 and 0<=j<=2 and x<X<=i+1 and Y<y<=j+1
        for name,p in law.items():
            gap=S*p[j]*(y-Y)-p[i]*(X-x)
            assert gap>=0 and (name!=tag or gap==0)
    spans=[(0,1,'A'),(1,3,'B'),(3,5,'C')] if q>1 else [(0,3,'B'),(3,5,'C')]
    for i,j,tag in spans:
        x,y=points[i]
        X,Y=points[j]
        def integral(a,b):return sum(k*max(0,min(b,h+1)-max(a,h)) for h,k in enumerate(law[tag]))
        w=1/integral(Y,y)
        assert w*integral(x,X)==S and w*integral(Y,y)==1
    return S


def main():
    symbolic()
    check_box()
    for t in range(9900,10101):series(F(t,10000))
    print('SP path and integrated attaining chain at 201 rational q values pass.')
    w=weights(WORST)
    tf,f=state(w,202,0)
    tr,r=state(w,202,1)
    assert tr[-1]<1
    assert f==direct(w,202,False,tf) and r==direct(w,202,True,tr)
    ratio=f/r
    factor=ratio/series(F(101,100))
    assert ratio==F(4497403723426560,2300239254973573)
    assert factor==F(4241051711191246080,4239340946916295039)
    print('Scaled weights:',w)
    print('Forward physical temperatures:',*tf)
    print('Reverse physical temperatures:',*tr)
    print('Currents after undoing x20:',f/20,r/20)
    print('R:',ratio,'R/S:',factor)
    for k in (1,64):
        for low in (198,200):
            comparison(k,low,ratio,factor)
    print('PASS: 17496 independently interpolated controls, two shared-corner zeros.')


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    main()
