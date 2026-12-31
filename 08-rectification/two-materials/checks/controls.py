"""Independent absorbing-wall and failed direct-routing checks. Exact arithmetic only."""
from fractions import Fraction as Q
from math import comb
from itertools import product
from verify import overlap,physical,optimal
from pair import laws
if not __debug__: raise SystemExit("enable assertions")

def images(d,B,h):
    # Remove the wall value of min(f,r)/(f+r) from every leaf.
    # Only interior endpoints at depth d contribute to the correction.
    def C(k): return comb(d,k) if 0<=k<=d else 0
    w=1/(1+h**B)
    correction=0
    radius=d//(2*B)+2
    for k in range(d+1):
        if abs(2*k-d)>=B: continue
        count=sum(C(k+2*j*B)-C(k+B+2*j*B) for j in range(-radius,radius+1))
        assert count>=0
        correction+=count*(min(h**k,h**(d-k))-w*(h**k+h**(d-k)))
    return 2*w+correction/(1+h)**d

def without_first_rod(n,j,even,t,z,a,x,y):
    m=2*n+1+int(even)
    table=laws(n,even,t,z)
    target=x/y
    inc=2*a if even and j==n else a
    for row in table:
        # Direct P to J in the left orientation.
        rate=row[j-1]*x/(row[m-j]*y+sum(row[j:m-j]))
        assert rate<target
        # Direct P to M in the reversed table.
        rev=row[::-1]
        rate=(rev[j-1]*x+rev[j]*inc)/(rev[m-j]*y)
        assert rate>target

def prior_example():
    # Fixed revision, Chapter 08, core/paper/fixed.tex (two laws on three bands).
    # Map the original widths 3,8,1 to unit bands by preserving every primitive.
    rows=[[Q(3),Q(8),Q(1)],[Q(48),Q(8),Q(160)]]
    old=[(0,12),(Q(3,2),Q(45,4)),(11,11),(Q(23,10),11),(3,Q(15,2)),(11,5),(12,0)]
    def phi(x):
        return Q(x,3) if x<=3 else 1+Q(x-3,8) if x<=11 else 2+x-11
    V=[(phi(x),phi(y)) for x,y in old]
    def K(x,b):
        if b==0: return x
        return 16*min(x,3)+min(max(x-3,0),8)+160*max(x-11,0)
    features=[(0,1,0,380),(0,2,0,264),(1,2,1,76),(1,3,0,304),
              (3,4,1,304),(4,5,0,304),(5,6,1,304),(2,6,1,340)]
    edges=[(u,v,k,Q(f,K(old[v][0],k)-K(old[u][0],k))) for u,v,k,f in features]
    # Move the hot terminal into slot one without changing incidence.
    V[1],V[6]=V[6],V[1]
    remap=lambda v:{1:6,6:1}.get(v,v)
    edges=[(remap(u),remap(v),k,w) for u,v,k,w in edges]
    f,r=physical((rows,V,edges))
    S,_=optimal(rows)
    assert (f,r,S)==(644,214,3) and f/r/S==Q(322,321)
    print("Prior two-law strict example: S=3, currents (644,214), gain=322/321")

def run():
    prior_example()
    cnt=0
    for h,B,d in product([Q(11,8),Q(6,5),Q(9,5)],(1,2,3,5,19),(1,2,3,4,13,32,201)):
        F,E=overlap(d,B,h)
        assert F+E==images(d,B,h)
        cnt+=1
    print("PASS",cnt,"image counts vs stopped recursion, both walls, ties and early hits")
    neg=0
    for n,even in product(range(1,6),[False,True]):
        for j in range(1,n+1):
            for x,y in [(Q(1,8),Q(1,2)),(Q(1,3),Q(1,3)),(Q(1,2),Q(1,5))]:
                without_first_rod(n,j,even,Q(7,5),Q(1,10**9),Q(1,256),x,y)
                neg+=2
    print("PASS",neg,"failed direct connections, checking both rows on each connection")
    for n in (1,2):
        z=Q(1,40960*22**201)
        t=Q(7,5)
        span=t/z**n
        e=274 if n==1 else 549
        assert 10**e<span<10**(e+1)
        print(f"m={2*n+1} table span in (10^{e},10^{e+1})")
if __name__=="__main__": run()
