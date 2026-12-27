"""Exact spectral / entropy certificate, only Python standard library.
Usage: python -B verify_witness.py [witness.csv centres.csv].
The input centres are untrusted trial values.
"""
import csv, math, sys
from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256

def check(ok, why):
    if not ok: raise ArithmeticError(why)
def show(q,digits=12,up=False):
    S=10**digits
    t=math.ceil(q*S) if up else math.floor(q*S)
    return ("-" if t<0 else "")+str(abs(t)//S)+"."+str(abs(t)%S).zfill(digits)
def bound(a,b):
    return "["+show(a)+", "+show(b,up=True)+"]"
def log_ratio(a,b):
    k=(a//b).bit_length()-1
    def log_one(x):
        check(0<=x<=F(1,3),'log reduction')
        n=30
        lo=sum(2*x**(2*j+1)/(2*j+1) for j in range(n))
        return lo,lo+2*x**(2*n+1)/((2*n+1)*(1-x*x))
    g,h=log_one(F(a-2**k*b,a+2**k*b))
    c,d=log_one(F(1,3))
    return g+k*c,h+k*d

def read_graph(path):
    with path.open(newline="",encoding="utf-8-sig") as f:
        rows=list(csv.reader(f))
    check(rows.pop(0)==['i','j','kij','kji'],'rate columns')
    E=[tuple(map(int,r)) for r in rows]
    n=1+max(j for i,j,a,b in E)
    Q=[[0]*n for _ in range(n)]
    lo=hi=F(0)
    for i,j,a,b in E:
        check(0<=i<j<n and a>0 and b>0 and not Q[i][j],"edge")
        Q[i][j]=a;Q[j][i]=b
        x,y=log_ratio(max(a,b),min(a,b))
        lo+=abs(a-b)*x/n;hi+=abs(a-b)*y/n
    seen={0}
    for _ in range(n):
        seen.update({j for j in range(n) if any(Q[i][j] for i in seen)})
    check(len(seen)==n,"connectivity")
    for i in range(n):Q[i][i]=-sum(Q[i])
    check(all(sum(r)==0 for r in Q) and all(sum(c)==0 for c in zip(*Q)),"uniform law")
    print("Rates SHA256",sha256(path.read_bytes()).hexdigest())
    print("states",n,"edges",len(E),"maximum degree",max(sum(x>0 for x in row) for row in Q),
          "maximum rate",max(max(row) for row in Q))
    return Q,lo,hi
def charpoly(Q):
    # Newton identities for det(zI-Q). Descending coefficients.
    n=len(Q);P=[[int(i==j) for j in range(n)] for i in range(n)]
    coeff=[1];tr=[0]
    cols=[[(j,v) for j,v in enumerate(c) if v] for c in zip(*Q)]
    for k in range(1,n+1):
        P=[[sum(r[j]*v for j,v in c) for c in cols] for r in P]
        tr.append(sum(P[i][i] for i in range(n)))
        v=-sum(tr[k-i]*coeff[i] for i in range(k))
        check(v%k==0,"integer Newton identity")
        coeff.append(v//k)
    check(coeff[-1]==0 and coeff[-2]!=0,"simple stationary eigenvalue")
    return coeff
def disk(poly,z):
    # Exact Taylor shift of B^n det((u+center)/B I - Q). Gaussian integers.
    x,y,r=z
    B=math.lcm(x.denominator,y.denominator,r.denominator)
    a,b,R=map(int,(B*x,B*y,B*r))
    check(R>0,'empty radius')
    terms=[(1,0)]
    for k,c in enumerate(poly[1:],1):
        prev=terms
        terms=[(c*B**k,0)]+prev
        for j,(s,t) in enumerate(prev):
            p,q=terms[j]
            terms[j]=(p+a*s-b*t,q+a*t+b*s)
    lower=R*max(map(abs,terms[1]))
    upper=sum((abs(u)+abs(v))*R**j for j,(u,v) in enumerate(terms) if j!=1)
    check(lower>upper,("Rouche disk",z))
    return F(upper,lower)

def certify(a,b):
    Q,sl,sh=read_graph(a)
    c=charpoly(Q)
    print("det(zI-Q) descending coefficients",c)
    with b.open(encoding="utf-8-sig",newline="") as f:
        rows=list(csv.reader(f))
    check(rows.pop(0)==['real','imag','radius'],"centre columns")
    data=[tuple(F(v) for v in r) for r in rows]
    check(len(data)==len(Q),"root count")
    margins=[]
    for i,z in enumerate(data):
        margins.append(disk(c,z))
        x,y,r=z
        for X,Y,R in data[:i]:
            check((x-X)**2+(y-Y)**2>(r+R)**2,"disjointness")
        check((x,-y,r) in data,"conjugate pairing")
    zero=[z for z in data if z[0]**2+z[1]**2<z[2]**2]
    check(len(zero)==1,"stationary root enclosure")
    other=[z for z in data if z not in zero]
    x,y,d=max(other,key=lambda z:(z[0],z[1]))
    check(y>d and -x>d,"leading pair")
    rival=[z for z in other if z not in [(x,y,d),(x,-y,d)]]
    gl,gh=-x-d,-x+d
    wl,wh=y-d,y+d
    rl,rh=min(-X-r for X,Y,r in rival),min(-X+r for X,Y,r in rival)
    check(rl>gh and wl>gh,"strict dominance and coherence")
    L,U=sl*gl/wh**2,sh*gh/wl**2
    check(0<L<=U<1,"strict cost violation")
    print("simple, disjoint Rouche disks",len(data),"worst ratio <=",show(max(margins),up=True))
    for s,u,v in [("decay",gl,gh),("frequency",wl,wh),("rival decay",rl,rh),
                  ("spectral separation",rl-gh,rh-gl),("entropy",sl,sh),
                  ("coherence",wl/gh,wh/gl),("cost",L,U)]:
        print(s,bound(u,v))
    print("PASS: uniform, connected, bidirectional, strictly dominant, omega > r, sigma*r < omega^2")
if __name__=="__main__":
    base=Path(__file__).resolve().parent
    key=sys.argv[1:] or ["witness.csv","centres.csv"]
    check(len(key)==2,"expected two paths")
    certify(*(base/s for s in key))
