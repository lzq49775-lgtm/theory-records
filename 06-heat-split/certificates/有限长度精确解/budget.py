"""Minimal total stage counts for specified feasible AMTD gains.
Use Python 3.10+ without -O. Upper tests are exact rational certificates.
The lower tests solve each finite plant directly from its thermal balances.
The optional --write replaces the two generated example tables here.
"""
from fractions import Fraction as F
from pathlib import Path
import csv, sys
import sharp
if not __debug__: raise RuntimeError("Run without -O")
HERE=Path(__file__).resolve().parent

# (threshold, D length, R length, weak initial R stage?, q and y as percentages)
# These short near-optimal parameters only propose a witness / a split.
DATA=[
    (F(1,100), 3,1,False, 7,10),
    (F(3,100), 4,1,False,12,17),
    (F(1,20), 4,2,False,14,19),
    (F(1,10), 5,2,False,19,26),
    (F(1,4), 8,2,False,27,38),
    (F(1,3), 8,3,True,29,44),
    (F(1,2), 11,3,True,33,50),
    (F(3,4), 17,3,True,37,57),
    (F(1), 25,3,True,40,63),
    (F(2), 69,5,True,44,76),
]
def capped_k(a,k):
    # Bound the all-strong A_k candidate by enclosing its maximizer.
    if a>=2*k-1:
        A=F(0)
    else:
        l,h=F(0),F(1)
        for _ in range(90):
            y=(l+h)/2
            if y**k*(k-1+k*y)<a: l=y
            else: h=y
        assert l**k*(k-1+k*l)<=a<=h**k*(k-1+k*h)
        A=F(2,k)*(1-(1+l)*l**(k-1)/2-a*(1-h)/(2*h))
    cap=max([A]+[sharp.cap(a,m) for m in range(2,k,2)])
    U=10**23
    return F(-((-cap.numerator*U)//cap.denominator),U)

def exclude(a,total,q):
    # A network with at most total stages uses at most total on any pair.
    count=0
    for k in range(1,total):
        n=total-k
        if n<=2: continue
        upper=capped_k(a,k)
        if upper<=F(2,n): continue
        count+=sharp.positive_split(sharp.donor_poly(n,a,upper),q)
    return count

def plant(x,low,u,rises):
    assert len(u)==len(rises) and min(rises)>0
    out=[]; col=F(0)
    for b,inc in zip(u,rises):
        v=4*x
        K=2*x/(1/b-F(1,4))
        H=col+inc*(low+b)/(2*b)
        out.append((H,v,K))
        col+=inc
    return out

def duty(stages,w):
    # Uses only (H,v,K,w). The score, two terminal gaps and true derivative
    # are recovered directly from the resulting temperatures.
    col=p=f=V=m=F(0)
    gaps=[]
    for H,v,K in stages:
        Q=(H-col)/(1/K+1/(2*v)+1/(2*w))
        after=col+Q/w
        A=H-after
        B=H-Q/v-col
        assert min(H,v,K,w,Q,A,B)>0 and Q==K*(A+B)/2
        gaps.extend([A,B])
        r=(after-col)/(H-col)
        f=r*((after+col)/2-f)
        m=(1-r)*m+r*(after+col)/2
        p+=f
        V+=Q
        col=after
    assert V==col*w and min(p,m)>0
    return V,p,m,min(gaps)

def witness(n,k,weak,q,y,e):
    # e controls strictness. Both trains have positive, prescribed low rises.
    t=(1-q)/(1+q)
    d=2*y/(1-y)
    x=(1-t)/d
    assert min(x,t)>0 and 1+x==t+x*(1+d)
    D=plant(F(1),t,[t*(1-e)]*n,[F(1)]+[e]*(n-1))
    R=plant(x,F(1),[e if weak else 1-e]+[1-e]*(k-1),[F(1)]+[e]*(k-1))
    V,p,md,S=duty(D,F(1))
    V1,_,md1,T=duty(D,t)
    scale=p/duty(R,x)[1]
    R=[(h*scale,v,K) for h,v,K in R]
    U,c,mr,H=duty(R,x)
    U1,_,mr1,J=duty(R,x*(1+d))
    assert c==p
    rows=[]
    for tag,stages,nom,final in [('D',D,F(1),t),('R',R,x,x*(1+d))]:
        for i,(h,v,K) in enumerate(stages,1):
            rows.append((tag,i,nom,final,h,v,K))
    gain=(V1+U1)/(V+U)-1
    if gain>0: assert md<mr
    return gain, min(S,T,H,J),max(w[4] for w in rows),mr1-md1,rows

def table(name,header,rows):
    path=HERE/name
    if "--write" in sys.argv:
        with path.open('w',encoding="utf-8",newline="") as f:
            w=csv.writer(f)
            w.writerow(header)
            w.writerows(rows)
    with path.open(encoding="utf-8",newline="") as f:
        assert list(csv.reader(f))==[header]+[[str(s) for s in row] for row in rows]

def main():
    allrows=[]; summaries=[]
    print("target G   total   D + R    e       achieved G   min end gap   max hot inlet  signs")
    for a,n,k,weak,Q,Y in DATA:
        N=n+k
        q,y=F(Q,100),F(Y,100)
        signs=exclude(a,N-1,q)
        for e in (F(1,10**i) for i in range(1,10)):
            gain,gap,hot,diff,rows=witness(n,k,weak,q,y,e)
            if gain>a: break
        assert gain>a and gap>0
        print(f"{str(a):>8} {N:6}  {n:2} + {k} {str(e):>8} {float(gain):16.11f}  {float(gap):.5g}     {float(hot):12.6g} {signs:7d}")
        allrows.extend([(a,)+row for row in rows])
        summaries.append((a,N,n,k,int(weak),q,y,e,gain,gap,hot,diff,signs))
    table('plants.csv',['target','side','stage','nominal','endpoint','hot_inlet','v','K'],allrows)
    table('budgets.csv',['target','total','D','R','weak_first','q','y','epsilon','G','minimum_endpoint_gap','maximum_hot_inlet','final_mR_minus_mD','strict_donor_signs'],summaries)
    print("PASS. All smaller total counts excluded and all finite equal-score witnesses verified.")
if __name__=="__main__":
    main()
