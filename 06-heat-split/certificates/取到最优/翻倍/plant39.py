"""Exact finite 36+3-stage counterexample. Solve heat balance and
differentiate it in the physical units, without any envelope functions.
The CSV contains exact fractions, including the scaled hot inlets.
"""
from pathlib import Path
from fractions import Fraction as F
import csv,sys
if not __debug__: raise RuntimeError('Use plain Python, without -O')

def plant(x,low,u,rises):
    cold=F(0)
    out=[]
    for ui,lift in zip(u,rises,strict=True):
        hot=cold+lift*(low+ui)/(2*ui)
        out.append((hot,4*x,2*x/(1/ui-F(1,4))))
        cold+=lift
    return out

def duty(data,w):
    cold=dcold=sumQ=sumD=f=c=F(0)
    gaps=[]
    for hot,v,K in data:
        A=1/K+1/(2*w)+1/(2*v)
        Q=(hot-cold)/A
        dQ=(Q/(2*w*w)-dcold)/A
        new=cold+Q/w
        dnew=dcold+dQ/w-Q/(w*w)
        B=hot-new
        C=hot-Q/v-cold
        assert min(hot,v,K,w,Q,B,C)>0 and Q==K*(B+C)/2
        r=(new-cold)/(hot-cold)
        assert 0<r<1
        f=r*((new+cold)/2-f)
        c+=f
        sumQ+=Q
        sumD+=dQ
        cold,dcold=new,dnew
        gaps.extend([B,C])
    assert sumQ==w*cold and sumD==cold+w*dcold
    return sumQ,c,sumD,min(gaps)

def solve(n,q,y,e,delta):
    t=(1-q)/(1+q)
    d=2*y/(1-y)
    x=(1-t)/d
    assert 1+x==t+x*(1+d) and min(t,d,x)>0
    D=plant(F(1),t,[t*(1-e)]*n,[F(1)]+[e]*(n-1))
    V,p,md,g0=duty(D,F(1))
    V1,_,md1,g1=duty(D,t)
    def make(h):
        R=plant(x,F(1),[delta,1-delta,1-delta],[F(1),delta,h])
        return R
    def slope(h):
        R=make(h)
        return p*duty(R,x*(1+d))[2]-md1*duty(R,x)[1]
    z=delta
    u=slope(z)
    v=slope(F(1))
    assert v!=u
    h=z-u*(1-z)/(v-u)
    assert h>0 
    R=make(h)
    scale=p/duty(R,x)[1]
    R=[(hh*scale,kv,K) for hh,kv,K in R]
    U,c,mr,S=duty(R,x)
    U1,_,mr1,T=duty(R,x*(1+d))
    assert c==p and md1==mr1
    g=(U1+V1)/(U+V)-1
    return h,g,min(S,T,g0,g1),max(hot for hot,_,_ in D+R),(F(1),t,D),(x,x*(1+d),R)

def certify():
    e=F(1,1000)
    h,g,gap,hot,D,R=solve(36,F(12,25),F(41,50),e,e)
    assert F('1.00107681')<g<F('1.00107682')
    assert gap>F(5,10**7) and hot<6050
    rows=[]
    for tag,(x,w,data) in [('D',D),('R',R)]:
        for i,row in enumerate(data,1):
            rows.append([tag,i,x,w,*row])
    path=Path(__file__).with_name("plant39.csv")
    header=['side','stage','nominal','endpoint','H','v','K']
    if '--write' in sys.argv:
        with path.open("w",encoding="ascii",newline="") as fp:
            out=csv.writer(fp)
            out.writerow(header)
            out.writerows(rows)
    with path.open('r',encoding='ascii',newline='') as fp:
        reader=csv.reader(fp)
        assert next(reader)==header
        data=list(reader)
    assert len(data)==39 and data==[[str(u) for u in row] for row in rows]
    x0=x1=U0=U1=0
    c0=[];m1=[];gaps=[]
    for side,count in [('D',36),('R',3)]:
        table=[r for r in data if r[0]==side]
        xx={F(r[2]) for r in table}; ww={F(r[3]) for r in table}
        assert len(table)==count and len(xx)==len(ww)==1
        x=xx.pop();w=ww.pop()
        stages=[tuple(map(F,r[4:])) for r in table]
        V,c,m,S=duty(stages,x)
        V1,_,m2,T=duty(stages,w)
        x0+=x;x1+=w;U0+=V;U1+=V1
        c0.append(c);m1.append(m2);gaps.extend([S,T])
        print(side,'rate',str(x),'to',str(w),'m_initial',float(m),'m_final',float(m2))
    assert m1[0]==m1[1] and c0[0]==c0[1] and min(gaps)>0
    assert x0==x1 and U1>2*U0>0 and U1/U0-1==g
    scale=10**24
    k=(g*scale)//1
    def dec(i):return str(i//scale)+'.'+str(i%scale).zfill(24)
    print('Common nominal half-score',float(c0[0]),'common final marginal',float(m1[0]))
    print('Ratio of last receiving rise to first',float(h))
    print('Duty at initial and optimum',float(U0),float(U1))
    print('G in ['+dec(k)+', '+dec(k+1)+']')
    print('Smallest endpoint gap',float(gap),'largest hot inlet',float(hot))
    print('PASS. Strictly feasible, equal initial scores, conserved total rate, equal final derivatives, duty more than doubles.')
if __name__=='__main__':certify()
