"""Polynomial certificates, moment identities and numerical stress tests.
No external data or solver required. Uses Python fractions for exact polynomial
constants and NumPy for sample-based cross-checking.
"""
import itertools,math,json,time
from fractions import Fraction as F
from pathlib import Path
import numpy as np
from compact import (Batch,compress_hour,expand_hour,MODES,COST,RAW,SPLIT,NODES,
                     OMEGA,AMP,parse_header,header,choose,span_bounds)
from logger import encode as encode_power,certificate,reconstruct,encode_hour,decode_hour
from bounds import h,rate,finite,ordinary,atoms,centre,radius,exact_mean,summarize

def mul(a,b):
    r=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):r[i+j]+=x*y
    return r

def bernstein(coeff,l=F(2,5),r=F(6,5)):
    # Transform to a polynomial in t=(E-l)/(r-l) then to Bernstein form.
    n=len(coeff)-1
    c=[sum(coeff[i]*math.comb(i,j)*l**(i-j)*(r-l)**j for i in range(j,n+1)) for j in range(n+1)]
    return [sum(c[j]*math.comb(k,j)/math.comb(n,j) for j in range(k+1)) for k in range(n+1)]

def certify(B,limit,depth=0):
    if max(B)<=limit:return 1,depth
    if depth>=30 or min(B)>limit:raise ValueError('Rational enclosure failed')
    left,right=[B[0]],[B[-1]]
    while len(B)>1:
        B=[(a+b)/2 for a,b in zip(B,B[1:])]
        left.append(B[0]);right.append(B[-1])
    a,d=certify(left,limit,depth+1); b,g=certify(right[::-1],limit,depth+1)
    return a+b,max(d,g)

def exact_constants():
    rows=[]
    for m in [1,2,3]:
        nodes=[F(str(v)) for v in NODES[m]]
        product=[F(0),F(1)]
        for x in nodes:product=mul(product,[-x,F(1)])
        W=F(str(OMEGA[m])); A=F(str(AMP[m]))
        count,depth,families=0,0,0
        for s in [-1,1]:
            c,d=certify(bernstein([s*x for x in product]),W)
            count+=c;depth=max(depth,d);families+=1
        for signs in itertools.product([-1,1],repeat=m):
            poly=[F(0)]*(m+1)
            for x,s in zip(nodes,signs):
                q=[F(0),F(s)]
                for y in nodes:
                    if x!=y:q=mul(q,[-y/(x-y),1/(x-y)])
                poly=[a+b for a,b in zip(poly,q)]
            c,d=certify(bernstein(poly),A)
            count+=c;depth=max(depth,d);families+=1
        rows.append(dict(m=m,degree=m+1,omega=str(W),amplitude=str(A),
                  signed_polynomials=families,subintervals=count,max_depth=depth))
    return rows

def verify_moments():
    worst=0.;count=0
    # Every multiset (permutation-invariant) with 2..10 entries on this grid.
    for n in range(2,11):
        z=np.array(list(itertools.combinations_with_replacement([-300,-5,0,100,255,700,1050],n)),dtype='int16')
        count+=len(z)
        rec=summarize(z,10)
        low,high=atoms(rec)
        for rule in [low,high]:
            assert np.all(sum(rule.count)==n)
            for x,w in zip(rule.t,rule.count):
                assert np.all(np.asarray(w)>=0)
                assert np.all((w==0)|((x>=rec.low/10-2.e-10)&(x<=rec.high/10+2.e-10)))
            for k in (1,2):
                v=sum(w*x**k for x,w in zip(rule.t,rule.count))
                y=np.sum((z/10.)**k,axis=1)
                worst=max(worst,np.max(abs(v-y)/(1+abs(y))))
        for e in (.4,.7,1.2):
            y=exact_mean(z,10,e);l,u=finite(rec,e);l0,u0=ordinary(rec,e)
            assert np.all(l<=y*(1+2.e-10)) and np.all(y<=u*(1+2.e-10))
            assert np.all(l>=l0-y*2.e-10) and np.all(u<=u0+y*2.e-10)
            if n<=4:assert np.allclose(l,u,atol=1.e-11,rtol=1.e-11)
    assert worst<1e-9
    return dict(multisets=count,max_scaled_moment_error=float(worst))

def stress():
    rng=np.random.default_rng(996117)
    n=4200
    # Deliberately include nonphysical, out-of-order extremes to stress the guarantee.
    base=rng.integers(-300,1050,(n,1))
    extent=np.minimum(1050-base,np.ceil(10.**rng.uniform(0,3.2,(n,1))).astype('int64'))
    uniform=base+np.rint(rng.random((n,60))*extent)
    spikes=np.repeat(base,60,axis=1)
    spikes[:,0]+=extent[:,0]
    bipoint=base+extent*(rng.uniform(size=(n,60))<rng.uniform(size=(n,1)))
    edge=np.array([np.full(60,-300),np.full(60,1050),np.full(60,0),
                   np.r_[-300,np.full(59,1050)],np.r_[1050,np.full(59,-300)],
                   np.tile([-300,1050],30),np.arange(60)*21-300])
    z=np.vstack([uniform,spikes,bipoint,edge]).astype('int16')
    q=encode_power(z);cert=certificate(q)
    energies=np.unique(np.r_[np.linspace(.4,1.2,65),rng.uniform(.4,1.2,11),NODES[1],NODES[2],NODES[3]])
    ys={e:rate(np.arange(-300,1051)/10,e)[z+300].mean(axis=1) for e in energies}
    for e,y in ys.items():
        a,b=reconstruct(q,e)
        assert np.all(a<=y*(1+1e-10)) and np.all(b>=y*(1-1e-10))
        assert np.max(radius(a,b)-cert)<=1e-10
    seen=set()
    grid=[]
    for tol in (.0005,.001,.01,.05):
        bt=Batch(z,tol)
        seen.update(int(t) for t in np.unique(bt.tag))
        maxe=0.;maxv=0.
        for e,y in ys.items():
            l,u=bt.query(e)
            maxv=max(maxv,np.max(l/y-1),np.max(1-u/y))
            maxe=max(maxe,np.max(abs(centre(l,u)/y-1)))
            assert np.max(radius(l,u)-bt.cap)<1.e-10
        assert maxe<=tol+1.e-10 and maxv<1.e-10
        # Compare decoded bytes to vectorized tree irrespective of tree depth.
        a,b=bt.query(.793)
        ids=np.union1d(np.arange(0,len(z),71),np.arange(len(z)-len(edge),len(z)))
        for j in ids:
            pkt=compress_hour(z[j],tol)
            assert len(pkt)==bt.size[j]
            lo,hi=expand_hour(pkt,.793)
            assert np.allclose((lo,hi),(a[j],b[j]),rtol=1.e-10,atol=1.e-14)
        grid.append(dict(tolerance=tol,windows=len(z),E_values=len(energies),max_relative_error=float(maxe),
                         largest_floating_point_miss=float(maxv),byte_roundtrips=len(ids)))
    assert {RAW,SPLIT,0,1,3,6}.issubset(seen)
    for i in range(0,len(z),191):
        b=encode_hour(z[i]);l,u=decode_hour(b,.843)
        y=exact_mean(z[i],10,.843)
        assert l<=y*(1+1e-11) and u>=y*(1-1e-11)
    return grid,sorted(seen)

def headers():
    # Integer enumeration of all legal extrema pairs.
    count=1351*1352//2
    c=np.arange(count,dtype='int64')
    b=np.floor((np.sqrt(1+8*c)-1)/2).astype('int64')
    a=c-b*(b+1)//2
    assert np.all((a>=0)&(b>=a)&(b<=1350))
    assert np.array_equal(c,b*(b+1)//2+a)
    for tag in range(10):
        for i in range(0,count,263):
            data=header(tag,a[i]-300,b[i]-300)
            assert parse_header(data)==(tag,a[i]-300,b[i]-300)
    assert parse_header(header(RAW))[0]==RAW and parse_header(header(SPLIT))[0]==SPLIT
    for fn in [lambda:compress_hour([0]*59),lambda:compress_hour([2000]*60),
               lambda:compress_hour([0]*60,0),lambda:expand_hour(b''),
               lambda:expand_hour(b'\xff\xff\xff'),lambda:expand_hour(header(1,0,0)),
               lambda:expand_hour(header(0,0,0),1.3),lambda:expand_hour(header(0,0,0)+b'x')]:
        try:fn()
        except ValueError:continue
        raise AssertionError('Invalid record accepted')
    return count

def main():
    tic=time.perf_counter()
    a=exact_constants(); print('exact intervals',a)
    c=headers();print('extrema pairs',c)
    b=verify_moments(); print('moment check',b)
    d,e=stress();print('stress',d,'modes',e)
    path=Path(__file__).resolve().parents[1]/'checks'
    path.mkdir(exist_ok=True)
    (path/'theory.json').write_text(json.dumps(dict(rational_certificates=a,extrema_pairs=c,
                moment_verification=b,synthetic_stress=d,modes=e,seed=996117),indent=2)+'\n',encoding='utf8')
    print('PASS in',round(time.perf_counter()-tic,2),'s')
if __name__=='__main__':main()
