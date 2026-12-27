"""Minimum total size at an attained interior optimum for nine AMTD targets.
All inputs and sign tests are rational. Uses extended.py, threshold.py and
the independently certified arbitrary-redistribution counts from budget.py.
"""
from fractions import Fraction as F
from math import lcm
from pathlib import Path
import csv,sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/"有限长度精确解"))
import budget
import extended
from threshold import positive,q,upper
from plant39 import duty
if not __debug__: raise RuntimeError("Run without -O")
# target, donor length, receiver length, q*10^4, y*10^4, -log10(eps).
DATA=[(F(1,100),3,1,860,1460,2),(F(3,100),4,1,1420,2470,2),
      (F(1,20),4,2,1920,3280,2),(F(1,10),5,2,2360,4030,3),
      (F(1,4),9,2,3340,5640,3),(F(1,3),9,3,3571,6321,4),
      (F(1,2),14,3,4112,7090,3),(F(3,4),23,3,4558,7752,3),
      (F(1),36,3,4847,8215,4)]
# For each target M specify max n excluded by the equal-cap result,
# and J (0.0001 units) for the remaining R=1 and R=2 cases.
EXCLUDE={F(1,4):(7,2501,None),F(1,3):(8,1787,4717),
         F(1,2):(13,858,None),F(3,4):(22,180,2704)}

def pair(n,k,M,v,J,lo=F(0),hi=F(1)):
    base=lcm(M.denominator,v.denominator,J.denominator)
    a,w,j=int(base*M),int(base*v),int(base*J)
    assert 8*a>=3*w>=0
    if k==1:
        assert w==0
        p=q*(j-base+base*q)+a*(1-q)
    else:
        assert k==2
        p=2*q*j+base*(-2*q+q**2+q**3)+2*w*q*(1-q)*(1-q)*(1+q)+a*(1-q)
    positive(p,0,1,1)
    extended.certify_piece(n,M,v,J,lo,hi,False,M,J)

def smaller():
    # The first four cross-check against the weaker unrestricted target.
    records={m:(n+k,t) for m,n,k,weak,t,y in budget.DATA}
    for M,n,k,*_ in DATA[:4]:
        cnt,t=records[M]
        assert n+k==cnt
        budget.exclude(M,cnt-1,F(t,100))
    # Near the next four thresholds the only remaining pairs have k<=2.
    archive={n:row for n,*row in extended.entries()}
    for M,n,k,*_ in DATA[4:8]:
        cap,j1,j2=EXCLUDE[M]
        N=n+k-1
        assert N==cap+3
        # All smaller-cap pairs by the sharp equal-cap calculation.
        args=archive[cap]
        x,y,v=args
        parts=extended.points(cap,F(x//10**30,10**6))
        ref=extended.ref
        m,_,_=ref.contact(cap,x,y,ref.runs(cap,1)[1,cap],parts[1][0])
        assert m.hi()<M
        extended.verify(cap,*args)
        pair(N-1,1,M,F(0),F(j1,10000))
        if j2:
            pair(N-2,2,M,F(0),F(j2,10000))
        else:
            w,j,u={F(1,4):(30,390,534),F(1,2):(10,340,376)}[M]
            pair(N-2,2,M,F(w,100),F(j,1000),hi=F(45,100))
            pair(N-2,2,M,F(0),F(u,1000),lo=F(45,100))
    assert DATA[-1][0]==1 and sum(DATA[-1][1:3])==39
    upper()

def check_witness(M,n,k,Q,Y,u):
    eps=F(1,10**u)
    g,_,_,diff,rows=budget.witness(n,k,k==3,F(Q,10000),F(Y,10000),eps)
    # Recheck directly by differentiating each balance, using plant39.duty.
    plant=[];info=[]
    for tag,length in [('D',n),('R',k)]:
        chosen=[a for a in rows if a[0]==tag]
        x,w=chosen[0][2:4]
        assert len(chosen)==length and all(a[2:4]==(x,w) for a in chosen)
        data=[a[4:] for a in chosen]
        V,c,m0,z=duty(data,x)
        U,_,m1,z1=duty(data,w)
        assert min(z,z1)>0
        info.append([x,w,V,U,c,m0,m1])
        plant.extend([(M,)+r for r in chosen])
    D,R=info
    assert D[4]==R[4] and D[0]+R[0]==D[1]+R[1]
    assert D[5]<R[5] and diff==R[6]-D[6]<0
    assert g==(D[3]+R[3])/(D[2]+R[2])-1>M
    print(f"{str(M):>5}   {n+k:3}  {n:2} + {k}    {float(g):.10f}    {float(R[5]-D[5]):.8f}    {float(diff):.8f}")
    return plant
if __name__=="__main__":
    smaller()
    print("target  min   D + R    feasible gain   initial slope  final slope")
    plants=[x for case in DATA for x in check_witness(*case)]
    path=Path(__file__).with_name("crossings.csv")
    header=['target','side','stage','nominal','comparison','H','v','K']
    if '--write' in sys.argv:
        with path.open("w",encoding="ascii",newline="") as fd:
            out=csv.writer(fd)
            out.writerow(header)
            out.writerows(plants)
    with path.open(encoding='ascii',newline='') as fd:
        assert list(csv.reader(fd))==[header]+[[str(u) for u in r] for r in plants]
    print('PASS. Nine minimal counts. Strict interior optima follow from the derivative brackets.')
