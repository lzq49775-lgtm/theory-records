"""Exact upper paths and directional cuts. The input denotes an entire class
of continuous laws, without a prescribed ramp. Python standard library only.
"""
from cases import Q, root, table, examples, write, product
from itertools import accumulate
if not __debug__:raise RuntimeError("assertions required")

def grid(cuts,K,tau):
    assert tau>0 and all(2*tau<b-a for a,b in zip(cuts,cuts[1:]))
    lines=[Q(0),*(u+v for u in cuts[1:-1] for v in (-tau,tau)),cuts[-1]]
    bounds=[]
    for a,b in zip(lines,lines[1:]):
        rows={}
        for law,r in K.items():
            pool=[e for e,l,h in zip(r,cuts,cuts[1:]) if min(h,b)>max(l,a)]
            rows[law]=min(pool),max(pool)
        bounds.append(rows)
    return lines,bounds

def path(cuts,K,tau,s):
    gridlines,zone=grid(cuts,K,tau)
    u=Q(0);v=L=cuts[-1]
    rows=[]
    while v>0 and u<L:
        i=sum(x<=u for x in gridlines)-1
        j=sum(x<v for x in gridlines)-1
        A=max(Q(zone[i][b][1])/zone[j][b][0] for b in K)
        step=min(gridlines[i+1]-u,(v-gridlines[j])*s/A)
        assert step>0
        u+=step;v-=step*A/s
        rows.append((i,j,A,u,v))
    return rows

def backwards(cuts,K,tau,s):
    # Independently walk inverse graph from (L,0). A positive leftover x
    # means the forward path hits the bottom too soon. Grid indexing by
    # parity instead of intersections.
    widths=[]
    for i,(a,b) in enumerate(zip(cuts,cuts[1:])):
        if i:widths.append(2*tau)
        widths.append(b-a-tau*(int(i>0)+int(i<len(cuts)-2)))
    coords=list(accumulate(widths,initial=Q(0)))
    X=coords[-1]
    for j,h in enumerate(widths):
        def blocked(r,l):return r[l//2:l//2+1+(l%2)]
        coeff=[max(Q(max(blocked(r,i)))/min(blocked(r,j)) for r in K.values()) for i in range(len(widths))]
        # dx/dv = -s/A. Integrate A dx, subtract s*h, and invert.
        area=sum(c*max(0,min(X,b)-a) for c,a,b in zip(coeff,coords,coords[1:]))-s*h
        if area<0:return 1
        X=Q(0)
        for c,w in zip(coeff,widths):
            dx=min(w,area/c)
            X+=dx;area-=c*dx
        assert area==0
    return -1 if X>0 else 0

def extrema(cuts,K,T,edges,tau,side,err,contract=True,symmetric=False):
    # Every nominal signed current in these graphs is positive.
    # New parameters are pulled back to the original temperature coordinate.
    gw,kk,ww=err
    low=Q((100-gw)*(100-kk)*(100-ww),10**6)
    high=Q((100+gw)*(100+kk)*(100+ww),10**6)
    arcs={}
    for name,b,w,f,r in edges:
        x,y=sorted(T[n][side] for n in name)
        nominal=(f,r)[side]
        down=up=Q(0)
        for a,z,k in zip(cuts,cuts[1:],K[b]):
            overlap=max(0,min(z,y)-max(a,x))
            if not overlap:continue
            for corner,adj in [(a,-1),(z,1)]:
                if corner in (0,cuts[-1]):continue
                hi=min(y,z,corner+tau)
                lo=max(x,a,corner-tau)
                width=max(0,hi-lo)
                other=K[b][cuts.index(a)+adj]
                down+=w*width*(abs(k-other) if symmetric else max(0,k-other))
                up+=w*width*(abs(k-other) if symmetric else max(0,other-k))
        arcs[name]=(nominal,low*(nominal-down),high*(nominal+up))
        if not symmetric:assert 0<arcs[name][1]<=nominal<=arcs[name][2]
    interior=set(T)-{'O','H'}
    if contract:
        # Reduce only vertices with exactly one incoming and one outgoing link.
        for node in sorted(tuple(interior)):
            inc=[a for a in arcs if a[1]==node]
            out=[a for a in arcs if a[0]==node]
            if len(inc)==len(out)==1:
                a,b=inc[0],out[0]
                i,l,h=arcs.pop(a)
                j,r,t=arcs.pop(b)
                name=a[0]+b[1]
                assert i==j and name not in arcs
                arcs[name]=i,min(l,r),max(h,t)
                interior.remove(node)
    if contract:assert interior==(set("Pp") if len(cuts)==4 else set("PMmp"))
    results=[]
    for flags in product((0,1),repeat=len(interior)):
        group={'O'}|{z for z,f in zip(sorted(interior),flags) if f}
        nominal=pessimistic=0
        for (p,q),(i,l,h) in arcs.items():
            if p in group and q not in group:
                nominal+=i;pessimistic+=(h if side else l)
            if q in group and p not in group:
                nominal-=i;pessimistic-=(l if side else h)
        results.append((pessimistic,''.join(sorted(group)),nominal))
    assert len({v[-1] for v in results})==1
    return (max if side else min)(results),arcs

def verify():
    paths=[];summary=[];links=[]
    trials=[(0,Q(1,2000),Q(5),Q(497,100),Q(157,16000),1261,1009),
            (2,Q(1,2000),Q(5),Q(49,10),Q(10171,961000),1260,1006),
            (1,Q(1,5000),Q(17),Q(33,2),Q(5168321,87040000),1592,1092),
            (3,Q(1,5000),Q(75,4),Q(37,2),Q(1000919,25000000),1684,1153)]
    devices=examples()
    for case,tau,s,failed,rem,sm,combo in trials:
        z,E,_,T=devices[case]
        m,H,t,c,a,x,y,W,S,F,R=z[:11]
        cuts,K=table(m,H,t,c)
        # Independent step-only cross-check including all three tolerances.
        (p0,_,_),_=extrema(cuts,K,T,E,0,0,(5,1,1))
        (q0,_,_),_=extrema(cuts,K,T,E,0,1,(5,1,1))
        assert p0/(q0*S)*Q(99,101)**2 == z[-1]
        cert=path(cuts,K,tau,s)
        assert cert[-1][-2:]==(cuts[-1],rem) and rem>0 and backwards(cuts,K,tau,s)==1
        paths.extend((H,*v) for v in cert)
        bad=path(cuts,K,tau,failed)
        assert bad[-1][-1]==0 and bad[-1][-2]<cuts[-1] and backwards(cuts,K,tau,failed)==-1
        print('span',H,'tau',tau,'s',s,'remainder',rem,'failed path test',failed)
        for err in ((0,0,0),(5,1,1)):
            gw,kk,ww=err
            sp=s*Q((100+kk)*(100+ww),(100-kk)*(100-ww))
            (lo,U,f0),A=extrema(cuts,K,T,E,tau,0,err)
            (hi,V,r0),B=extrema(cuts,K,T,E,tau,1,err)
            assert (F,R)==(f0,r0)
            assert 0<lo<=F and hi>=R
            floor=lo/(hi*sp)
            assert floor>Q(combo if gw else sm,1000)>1
            if gw:
                u,v={64:(1148818,218659),62:(1139822,217683),
                     2048:(3059923,158337),2000:(3569283,158527)}[H]
                assert lo>Q(u,10**5) and hi<Q(v,10**5)
            if H in (62,2000):
                target=(64,15) if m==3 else (2048,24)
                assert H*Q(100+kk,100-kk)<target[0] and W*Q(100+gw,100-gw)<target[1]
            summary.append((H,tau,s,rem,gw,kk,ww,lo,U,hi,V,sp,floor))
            for kind,M in zip("FR",(A,B)):
                for pair,(v,l,h) in sorted(M.items()):links.append((H,gw,kind,pair,v,l,h))
            print('   errors',err,'cut sets',U,V,'F lower',float(lo),'R upper',float(hi),'gain lower',float(floor))
        # A deliberately less precise bound: both signs charged on both sides.
        (a1,_,_),_=extrema(cuts,K,T,E,tau,0,(0,0,0),False,True)
        (a2,_,_),_=extrema(cuts,K,T,E,tau,1,(0,0,0),False,True)
        if H==64:
            assert a1/a2/s==Q(44764800831,37739795573)
        if H==2000:
            assert a1/a2/s==Q(7338517105904982318648,4879156652739368206861)
        if m==3:
            # Continuous negative control. Put both linear ramps of C in the
            # middle interval. D is its reflection. The equal bilayer beats S.
            inc=(H+c/2+(H-1)*tau/2)/(H/t+c/2+(H/t-1)*tau/2)
            assert S<inc<s
            # Both actual values can exceed nominal in a downward window.
            # Raise both plateaus by 1%, and join them on the middle third.
            def ramp(x):
                p=min(Q(1),max(Q(0),(3*x/tau+1)/2))
                return Q(101,100)*((1-p)*H+p)
            left,right=ramp(-tau/2),ramp(tau/2)
            assert left>H and right>1 and left<=Q(101,100)*H and right<=Q(101,100)
            print('   same-sign deviations at half-window offsets',left-H,right-1)
            print('   smoothed bilayer',inc,'> nominal S',S)
        try:grid(cuts,K,c)
        except AssertionError:pass
        else:raise AssertionError('overlapping collars accepted')
    write('paths','span,i,j,A,end_u,end_v',paths)
    write('transitions','span,tau,s,remainder,gamma_pct,kappa_pct,xi_pct,F_low,cut_F,R_high,cut_R,SP_bound,gain_floor',summary)
    write('links','span,gamma_pct,bias,link,I,L,U',links)
    print('PASS exact envelope paths in two directions, directional chain bounds and all separating cuts')
if __name__=='__main__':verify()
