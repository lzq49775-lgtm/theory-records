"""Independent exact replay of the archived enclosures by the convexity test.
No import from sharp.py and no floating point.
"""
from fractions import Fraction as F
from pathlib import Path
import csv, re
if not __debug__: raise RuntimeError("Run Python without -O")
HERE=Path(__file__).resolve().parent

def scores(n,i,scale):
    # Twice J=h/r and twice P=p/r, and their derivatives.
    # Common denominator scale**j at step j. 2J_1=1, J_j=1+q*J_(j-1).
    r=scale-i
    power=1
    J,Jp,B,Bp,P,Pp=1,0,0,0,0,0
    for j in range(1,n+1):
        if j>1:
            J,Jp=2*power+i*J,scale*J+i*Jp
        B,Bp=r*(J-B),-scale*(J-B)+r*(Jp-Bp)
        P,Pp=scale*P+B,scale*Pp+Bp
        power*=scale
    return F(J*scale,2*power),F(Jp*scale,2*power),F(P,2*power),F(Pp,2*power)

def check(n,m,qi,yi,lo,hi):
    q=F(qi,10**44)
    y=F(yi,10**44)
    assert 0<q<1 and 0<y<1 and 0<lo<hi and hi-lo<=F(2,10**20)
    assert 2<=m<n and m%2==0
    J,dJ,P,dP=scores(n,qi,10**44)
    assert P>0
    assert (2*(1-y**m)-lo*(1-y)/y)*P > m*((1+lo)*J+lo/(2*q))
    a=hi
    M0=(2*(1-y**m)-a*(1-y)/y)/m
    M=F((M0*10**30)//1+1,10**30)
    assert F(2,n)<M and (n<=4 or n*M<=4+6*a)
    for j in range(2,n,2):
        if 2<=j*M or a>=2*j: continue
        assert (1+a/2-j*M/2)**(j+1)<(j+1)**(j+1)*(a/(2*j))**j
    v=(1+a)*J+a/(2*q)-M*P
    dv=(1+a)*dJ-a/(2*q*q)-M*dP
    assert 2*a*(v-F(2,10**22))>dv**2
    return True

if __name__=="__main__":
    with (HERE/'witness.csv').open(newline='',encoding='utf8') as f:
        rows=[tuple(map(int,r)) for r in list(csv.reader(f))[1:]]
    rec=re.findall(r'^\s*(\d+)\s+(\d+)\s+\[([\d.]+), ([\d.]+)\]',(HERE/'sharp.txt').read_text(encoding='utf-8-sig'),flags=re.M)
    assert len(rows)==len(rec)>0
    last=0
    for (n,m,i,j),(N,M,l,h) in zip(rows,rec):
        assert (n,m)==(int(N),int(M)) and n>last
        assert check(n,m,i,j,F(l),F(h))
        last=n
    print(f'PASS. {len(rows)} enclosures checked by value and derivative. Largest length {last}.')
    print('All residuals F - (dF)^2/(2a) exceed 2 / 10^22.')
