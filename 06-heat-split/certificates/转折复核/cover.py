"""Independent global exclusion at the proposed transition. Standard library only."""
from collections import Counter
from transition import Slab, G, E, T, A, ka, kb, seg, num, pt, exp, r, b, dU, kernel


def taylor(proof,e,t):
    # All Taylor functions are evaluated without the feasibility cuts.
    second = max(e.width(),t.width())<=G//40
    jets = proof.gap(A.axis(e,0,second=second),A.axis(t,1,second=second))
    if jets is None: return
    u,v = e.mid(),t.mid()
    a,b0 = (A.axis(u,0),A.axis(v,1)) if second else (u,v)
    mids = proof.gap(a,b0)
    if mids is None: return
    x,y = e-u,t-v
    s,w = pt(x.scale()),pt(y.scale())
    method = "mean"
    for f,m in zip(jets,mids):
        if f.c.l>0: continue
        lo = m.c if second else m
        if (lo+f.d[0]*x+f.d[1]*y).l>0: continue
        if not second: return
        xx,xy,yy = f.Q
        if xx.l>0 and (4*xx*yy-xy*xy).l>0:
            err = pt(0)
        else:
            err = pt(min(0,xx.l))*s*s-pt(xy.scale())*s*w+pt(min(0,yy.l))*w*w
        if (lo+m.d[0]*x+m.d[1]*y+err).l<=0: return
        method = "quadratic"
    return method


def cover():
    proof = Slab(seg(ka,kb))
    ebox,tbox = seg("-4.75","1"),seg("-.75","7.25")
    threshold = num(".4125")
    assert ebox.l < -b.h and tbox.l < -dU.h
    assert (r*exp(-pt(ebox.h))).h < threshold.l
    n = kernel(pt(ebox.l))
    assert (r*n/(n+pt(tbox.h))).h < threshold.l
    todo = [(ebox,tbox,0)]
    splits = area = depth = 0
    count = Counter()
    while todo:
        e,t,k = todo.pop()
        depth = max(depth,k)
        reason = None
        if E.l<=e.l and e.h<=E.h and T.l<=t.l and t.h<=T.h:
            reason = "local"
        else:
            out = proof.gap(e,t,clip=True)
            if isinstance(out,str): reason = out
            elif out and max(e.width(),t.width())<G//8:
                reason = taylor(proof,e,t)
        if reason:
            count[reason] += 1
            area += e.width()*t.width()
            continue
        if k>=78:
            raise ArithmeticError((e.show(18),t.show(18),count))
        # Split a longest side exactly; the two sons share the midpoint.
        i = 0 if e.width()>=t.width() else 1
        p = (e,t)[i]
        mid = p.mid()
        assert p.l<mid.l<p.h
        for half in (seg(pt(p.l),mid),seg(mid,pt(p.h))):
            todo.append((e,half,k+1) if i else (half,t,k+1))
        splits += 1
        if splits%5000==0: print("splits",splits,"depth",depth,flush=True)
    assert area==ebox.width()*tbox.width() and sum(count.values())==splits+1
    print("exact area",area//(G*G),"splits",splits,"depth",depth)
    print("closed boxes",dict(sorted(count.items())))


if __name__=="__main__":
    cover()

