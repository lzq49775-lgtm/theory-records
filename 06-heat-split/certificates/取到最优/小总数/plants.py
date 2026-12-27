"""Nine rational, fixed AMTD pairs with a prescribed exact interior optimum.
Use small.py first. The plant calculations below start from H,v,K.
"""
from fractions import Fraction as F
from pathlib import Path
import csv
import small

if not __debug__:
    raise RuntimeError('Run without -O')


def train(x,low,lifts,e):
    u = low*(1-e)
    v = 4*x
    K = 2*x/(1/u-F(1,4))
    cold = F(0)
    out = []
    for lift in lifts:
        H = cold+lift*(low+u)/(2*u)
        out.append((H,v,K))
        cold += lift
    return out


def evaluate(stages,w):
    theta = dtheta = V = marginal = score = f = F(0)
    gaps = []
    for H,v,K in stages:
        A = 1/K+1/(2*w)+1/(2*v)
        Q = (H-theta)/A
        dQ = (Q/(2*w*w)-dtheta)/A
        after = theta+Q/w
        dtheta += dQ/w-Q/(w*w)
        hot = H-Q/v
        assert min(H,v,K,w,Q,H-after,hot-theta)>0
        assert Q==K*(H-after+hot-theta)/2
        gaps.extend([H-after,hot-theta])
        r = (after-theta)/(H-theta)
        f = r*((after+theta)/2-f)
        score += f
        V += Q
        marginal += dQ
        theta = after
    assert V==w*theta and marginal==theta+w*dtheta
    return V,score,marginal,min(gaps)


def plant(n,k,x,y,e,table=None):
    t = (1-x)/(1+x)
    d = 2*y/(1-y)
    u,w = (1-t)/d,(1-t)*(1+d)/d
    assert min(t,d,u,w)>0 and 1+u==t+w
    R = train(u,F(1),[F(1)]+[e]*(k-1),e)
    c,m = evaluate(R,u)[1],evaluate(R,w)[2]
    def donor(z):
        return train(F(1),t,[F(1)]+[e]*(n-2)+[z],e)
    def diff(z):
        D = donor(z)
        return evaluate(D,F(1))[1]*m-evaluate(D,t)[2]*c
    a,b = diff(e),diff(F(1))
    assert a>0>b
    h = e+(1-e)*a/(a-b)
    D = donor(h)
    V,p,m0,g0 = evaluate(D,F(1))
    V1,_,m1,g1 = evaluate(D,t)
    scale = p/c
    R = [(H*scale,v,K) for H,v,K in R]
    U,pR,z0,g2 = evaluate(R,u)
    U1,_,z1,g3 = evaluate(R,w)
    assert p==pR>0 and m0<z0 and m1==z1
    if table is not None:
        table.append(['side','stage','nominal','optimum','H','v','K'])
        for tag,x0,w0,stages in [('D',1,t,D),('R',u,w,R)]:
            for i,(H,v,K) in enumerate(stages,1):
                table.append([tag,i,x0,w0,H,v,K])
    return ((V1+U1)/(V+U)-1,min(g0,g1,g2,g3),
            max(H for H,_,_ in D+R),h)


def main():
    print('D R   G (e=1e-5)   min gap     max H     fine G, truncated to 32 decimal places')
    for row in small.rows():
        n,k,a,c,J0 = row
        i,_ = small.pair(*row)
        x = F(a,small.XS)
        root = small.ybox(n,k,x)[0]
        for digits in (5,42):
            den = 10**digits
            e = F(1,den)
            y = F(int(root*den)-100,den)
            gain,gap,hot,h = plant(n,k,x,y,e)
            assert 0<gain<F(i+1,small.S) and gap>0 and hot<10 and 0<h<1
            if digits==5:
                coarse = f'{float(gain):.10f}   {float(gap):.3e}   {float(hot):.4f}'
            else:
                assert int(gain*small.S)==i
                print(f'{n} {k}   {coarse}    {small.fmt(i)}')
    print('PASS. 18 strict rational plants. Equal nominal scores and exact common final marginals.')
    print('All nine fine gains are within 1e-32 of the sharp suprema.')
    table = []
    G,gap,hot,h = plant(6,2,F('.27'),F('.4594'),F('0.0001'),table)
    assert F('0.1500145790')<G<F('0.1500145791') and gap>F('0.000000005') and hot<F('2.347')
    with Path(__file__).with_name('eight.csv').open(encoding='ascii') as fp:
        assert list(csv.reader(fp))==[[str(u) for u in row] for row in table]
    print('PASS. eight.csv has a strict 6+2 optimum with 0.1500145790 < G < 0.1500145791.')

if __name__=='__main__':
    main()
