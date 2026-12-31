"""A second verifier using only the CSV files, independently of the generators.
Optional argument: path to a separate, unmodified FC1 data directory.
"""
import csv,sys
from pathlib import Path
from fractions import Fraction as Q
from itertools import product
here=Path(__file__).resolve().parents[1]/'evidence'
if not __debug__: raise RuntimeError("run with assertions")
def rows(name,folder=here):
    with (folder/(name+'.csv')).open(encoding='utf-8-sig',newline='') as f:
        return list(csv.DictReader(f))
def check(z):
    span=z['span']
    def data(name):return [r for r in rows(name) if r['span']==span]
    H,t,c,S=map(Q,(span,z['t'],z['c'],z['S']))
    m=int(z['m'])
    L=2+c
    # Locate both band boundaries directly and use segmented midpoints.
    divs=[Q(1),1+c] if m==3 else [Q(1),L/2,1+c]
    laws={'C':[H]+[1]*(m-2)+[H/t],'D':[H/t]+[1]*(m-2)+[H]}
    if m==3:laws['U']=[1,H,1]
    else:laws.update(A=[1,H,H/t,1],B=[1,H/t,H,1])
    def band(x):return sum(a<x for a in divs)
    def interval(b,x,y,tau):
        assert 0<=x<y<=L
        coords=sorted({x,y}|{d+dt for d in divs for dt in (-tau,0,tau) if x<d+dt<y})
        p=q=Q(0)
        for a,d in zip(coords,coords[1:]):
            i=(d+a)/2
            v=[laws[b][band(r)] for r in (i-tau,i,i+tau)]
            p+=(d-a)*min(v);q+=(d-a)*max(v)
        return p,q
    scales=data('transitions')
    assert len(scales)==2
    node={v['node']:(Q(v['u']),Q(v['v'])) for v in data('states')}
    rods={r['link']:r for r in data('rods')}
    # Chains in the two reduced graphs, explicitly specified as vertex walks.
    walks=(['OP','PJH','Ojp','pH','PMmp'] if m==3 else
           ['OP','PJH','Ojp','pH','PM','MZm','mp','OM','mH'])
    assert sorted(rods)==sorted(a+b for walk in walks for a,b in zip(walk,walk[1:]))
    # Check equality of both components on the exhibited nominal series path.
    u,v=0,L
    for a in data('chains'):
        x,y,w=map(Q,(a['u_end'],a['v_end'],a['weight']))
        for b in laws:
            f=interval(b,u,x,0)[0]*w
            r=interval(b,y,v,0)[0]*w
            assert f<=S*r
            if b==a['law']:assert f==S and r==1
        assert not any(u<d<x or y<d<v for d in divs)
        u,v=x,y
    assert u==L and v==0
    for a in scales:
        tau,s=Q(a['tau']),Q(a['s'])
        pct=[Q(a[n])/100 for n in ('gamma_pct','kappa_pct','xi_pct')]
        assert pct in ([0,0,0],[Q(1,20),Q(1,100),Q(1,100)])
        g,k,w=pct
        low=(1-k)*(1-w)
        high=(1+k)*(1+w)
        u,v=0,L
        # Check segment-wise inequalities on integrated worst-case functions.
        for seg in data('paths'):
            x,y=Q(seg['end_u']),Q(seg['end_v'])
            assert not any(u<r<x or y<r<v for d in divs for r in (d-tau,d+tau))
            assert Q(seg['A'])*(x-u)==s*(v-y)
            assert max(interval(b,u,x,tau)[1]/interval(b,y,v,tau)[0] for b in laws)==s
            u,v=x,y
        assert u==L and v==Q(a['remainder'])>0
        assert Q(a['SP_bound'])==s*high/low
        for side,name in enumerate(('F','R')):
            arcs={r['link']:tuple(map(Q,[r['I'],r['L'],r['U']]))
                  for r in data('links') if r['gamma_pct']==a['gamma_pct'] and r['bias']==name}
            assert len(arcs)==len(walks)
            for walk in walks:
                parts=[]
                for A,B in zip(walk,walk[1:]):
                    r=rods[A+B]; mul=Q(r['weight'])
                    x,y=sorted([node[A][side],node[B][side]])
                    p,q=interval(r['law'],x,y,tau)
                    I=Q(r[('forward','reverse')[side]])
                    assert I==mul*interval(r['law'],x,y,0)[0]
                    parts.append((I,mul*p*low*(1-g),mul*q*high*(1+g)))
                assert len({t[0] for t in parts})==1
                assert arcs[walk[0]+walk[-1]]==(parts[0][0],min(t[1] for t in parts),max(t[2] for t in parts))
            inside='Pp' if m==3 else 'PpMm'
            cuts={}
            for bit in product((0,1),repeat=len(inside)):
                D={'O'}|{i for i,j in zip(inside,bit) if j}
                # Cut as nominal net flow plus signed deviations from nominal.
                total=Q(z[name])
                for (i,j),val in arcs.items():
                    sign=(i in D)-(j in D)
                    if sign:
                        error=[sign*(q-val[0]) for q in val[1:]]
                        total+=(min,max)[side](error)
                cuts[''.join(sorted(D))]=total
            key=a['cut_'+name]
            assert cuts[key]==(min,max)[side](cuts.values())==Q(a[('F_low','R_high')[side]])
        assert Q(a['gain_floor'])==Q(a['F_low'])/Q(a['R_high'])/Q(a['SP_bound'])>1
    if len(sys.argv)==2:
        folder=Path(sys.argv[1])
        ident=('three-' if m==3 else 'four-')+span
        def old(file):return [v for v in rows(file,folder) if v['device']==ident]
        assert {v['node']:(Q(v['u']),Q(v['v'])) for v in old('nodes')}==node
        assert {v['tail']+v['head']:(v['law'],v['weight'],v['f'],v['r']) for v in old('rods')}=={
            p:(r['law'],r['weight'],r['forward'],r['reverse']) for p,r in rods.items()}
        r,=old('summary')
        for a,b in zip('H W S F R gain Cf Cr box510 box511'.split(),
                       'span W S F R g CF CR errors510 errors511'.split()):
            assert Q(r[a])==Q(z[b])
    print('PASS span',span, 'path segments',len(data('paths')),'reduced chains',len(walks))
if __name__=='__main__':
    tables=rows('cases')
    assert {r['span'] for r in tables}=={'64','62','2000','2048'} and len(tables)==4
    for z in tables:check(z)
    if len(sys.argv)==2:print('PASS independent comparison with FC1 nodes, rods, rates, optima and error bounds')
    print('PASS independent midpoint integrals, equality paths, transition paths and directional cuts')

