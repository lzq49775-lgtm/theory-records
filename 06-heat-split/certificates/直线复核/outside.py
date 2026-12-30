"""Separate proof outside the local square. Closed rectangles throughout."""
from collections import Counter
from line import Line, E, T, b, r, dU, kernel, exp, num, seg, pt, G, A


def centered_bound(model,e,t):
    jets = model.gap(A.axis(e,0),A.axis(t,1))
    if jets is None: return False
    a,b0 = e.mid(),t.mid()
    values = model.gap(a,b0)
    if values is None: return False
    return all((f+q.d[0]*(e-a)+q.d[1]*(t-b0)).l>0 for f,q in zip(values,jets))


def cover():
    proof = Line()
    ebox,tbox = seg("-4.75","2.25"),seg("-.25","27.75")
    assert ebox.l < -b.h and tbox.l < -dU.h
    n = kernel(pt(ebox.l))
    assert (r*exp(-pt(ebox.h))).h < proof.theta.l
    assert (r*n/(n+pt(tbox.h))).h < proof.theta.l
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
            elif out and max(e.width(),t.width())<G//8 and centered_bound(proof,e,t):
                reason = "mean"
        if reason:
            count[reason] += 1
            area += e.width()*t.width()
            continue
        if k>=74:
            raise ArithmeticError((e.show(18),t.show(18),count))
        i = int(e.width()<t.width())
        p = (e,t)[i]
        mid = p.mid()
        assert p.l<mid.l<p.h
        for half in (seg(pt(p.l),mid),seg(mid,pt(p.h))):
            todo.append((e,half,k+1) if i else (half,t,k+1))
        splits += 1
        if splits%5000==0: print("splits",splits,"depth",depth,flush=True)
    assert area==ebox.width()*tbox.width()==196*G*G and sum(count.values())==splits+1
    print("exact area",area//(G*G),"splits",splits,"depth",depth)
    print("closed boxes",dict(sorted(count.items())))


if __name__=="__main__":
    cover()

