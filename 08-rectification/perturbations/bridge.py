"""Seven-dimensional exact certificate. Run python -S -B bridge.py."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product

BASE = (20, 3, 3, 2, 100, 2)
EDGES = [(0,1,'A'),(1,3,'A'),(3,4,'C'),(1,2,'C'),(0,2,'B'),(2,4,'C')]
CORNERS = tuple(product(range(2), repeat=6))
ACTIVE = (0,0,1,1,0,1)


def need(ok, reason):
    if not ok:
        raise ArithmeticError(reason)


def det(M):
    (a,b,c),(d,e,f),(g,h,i) = M
    return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)


def solve(M, rhs):
    D = det(M)
    need(D > 0, "singular matrix or wrong orientation")
    return D, [det([[rhs[i] if j == k else value for j,value in enumerate(row)]
                    for i,row in enumerate(M)]) for k in range(3)]


def states(w, p, k):
    # Weights are multiplied by 20, q=p/100. Forward coordinate 2 is K_C(u2).
    a,b,c,d,e,f=w
    D,(u,X,h)=solve([[a+b+d,-d,-b],[-d,d+e+f,0],[-b,0,b+64*c]], [0,129*f,192*c])
    need(0<u<D and D<X<65*D and 2*D<h<3*D, "forward cell")
    # Reverse right-hand side / solution numerators multiplied by 100.
    E,(x,y,z)=solve([[a+b+64*d,-64*d,-b],[-64*d,64*(d+e+f),0],[-b,0,b+k*c]],
                    [300*a,e*(p+12800)+6300*f,100*(k-1)*c])
    need(200*E<x<300*E and 100*E<y<200*E and 0<z<200*E, "reverse cell")
    return D,u,X,h,E,x,y,z


def endpoints(w,p,k):
    D,u,X,h,E,x,y,z=states(w,p,k)
    a,b,c,d,e,f=w
    U=a*u+e*X
    V=a*(300*E-x)+e*((12800+p)*E-64*y)
    need(U>0 and V>0, "positive currents")
    return D,100*U,E,V


def direct(w,p):
    # Validate a physical witness with the original nonlinear rod law.
    D,u,X,h,E,x,y,z=states(w,p,1)
    if z>100*E:
        D,u,X,h,E,x,y,z=states(w,p,64)
        need(z>100*E,"reverse branch")
    forward=[0,Q(u,D),Q(X+63*D,64*D),Q(h,D),3]
    reverse=[3,Q(x,100*E),Q(y,100*E),Q(z,100*E),0]
    def net(state):
        out=[0]*5
        for (i,j,m),weight in zip(EDGES,w):
            def K(t):
                law={'A':(1,1,1),'B':(1,64,Q(p,100)),'C':(1,64,64)}[m]
                return sum(l*min(1,max(0,t-s)) for s,l in enumerate(law))
            flux=weight*(K(state[i])-K(state[j]))
            out[i]+=flux
            out[j]-=flux
        need(out[1:4]==[0,0,0] and out[0]==-out[4],"witness physical balance")
        return abs(out[0])
    return net(forward)/net(reverse)


def weights(bits):
    return tuple(w*(19+2*b) for w,b in zip(BASE,bits))


def certificate():
    target=direct(weights(ACTIVE),101)
    need(target>Q(19551895,10**7)>Q(12900,6599), "absolute comparison")
    factor=target/Q(12901,6601)
    print("Worst R =",target,"~",float(target))
    print("Minimum R/S =",factor,"~",float(factor))
    print("Attained at scaled weights",weights(ACTIVE),"with q=101/100")
    print("Nominal geometry",BASE,"with q=1:",float(direct(BASE,100)))
    for k in [1,64]:
        for low in [99,100]:
            # Tensor Bernstein products. Equal positive denominators per
            # multi-index cancel; retain unnormalised signed controls.
            values = {(b,p): endpoints(weights(b),p,k)
                      for b in CORNERS for p in (low,low+1)}
            ab=defaultdict(int)
            rel=defaultdict(int)
            for i,j in product(CORNERS,repeat=2):
                r=tuple(x+y for x,y in zip(i,j))
                for p in (low,low+1):
                    D,U,_,_=values[i,p]
                    _,_,E,V=values[j,p]
                    ab[r+(p,)] += target.denominator*U*E-target.numerator*D*V
                    for s in (low,low+1):
                        N=12900 if low==99 else 12800+s
                        rel[r+(p+s,)] += factor.denominator*U*E*(6500+s)-factor.numerator*D*V*N
            for name,tab,n in [('R',ab,2*3**6),('R/S',rel,3**7)]:
                need(len(tab)==n and min(tab.values())>=0, (k,low,name,min(tab.values()),min(tab,key=tab.get)))
                zeros=[key for key,v in tab.items() if v==0]
                expected=[tuple(2*z for z in ACTIVE)+(101 if name=="R" else 202,)] if (k,low)==(1,100) else []
                need(zeros==expected, (name,zeros))
                print(f"k={k:2}, q=[{low},{low+1}]/100, {name:3}: {n} controls, {len(zeros)} zero, rest positive")
    print('PASS: sharp simultaneous lower bounds with independent geometry and material errors.')


if __name__=='__main__':
    certificate()

