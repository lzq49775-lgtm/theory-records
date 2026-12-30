"""Illustrative trials for the cold-outlet paper. Standard library. No certification."""
from math import isfinite
from pathlib import Path
from direct import Model
import csv, sys

def data():
    c=Model(.99,.5)
    kb=.40856853317771456
    ke=.470549547561
    for K in [.405+i*.0001 for i in range(36)]+[kb]+[kb+i*(ke-kb)/128 for i in range(1,128)]+[ke,.475]:
        pair=c.two(K)
        W=pair
        z=None
        if kb<K<ke:
            trial,z=c.optimize(K,20)
            if z is None or not (trial<pair and isfinite(trial)):
                trial,z=c.optimize(K,43)
            assert z is not None and trial<pair and isfinite(trial), (K,trial,pair)
            w,free,floor=z.flows(K)
            for x in (free,floor):
                assert abs(sum(a*b for a,b in zip(w,x))-1)<1e-12
            assert floor[1]<z.cap
            W=trial
        row=[K,1e4*(K-pair),1e4*(K-W),z.p if z else 0,z.h if z else 0]
        yield ['%.13g'%v for v in row]

if __name__=='__main__':
    rows=list(data())
    loss=[float(q[2]) for q in rows[36:]]
    assert all(a>b or a==b==0 for a,b in zip(loss,loss[1:]))
    widths=[float(q[0]) for q in rows[36:]]
    slopes=[(d-b)/(c-a) for a,b,c,d in zip(widths,loss,widths[1:],loss[1:])]
    assert all(a<b for a,b in zip(slopes,slopes[1:]))
    path=Path(__file__).with_suffix('.csv')
    with path.open('w',newline='',encoding='utf-8') as f:
        writer=csv.writer(f,lineterminator='\n')
        writer.writerow(['K','loss2_ppm','trial_loss_ppm','price_if_trial','h_if_trial'])
        writer.writerows(rows)
    print('Diagnostic data only.',len(rows),'rows,',len(loss)-3,'three-unit samples.')
    print('Switch',rows[36], 'last sample',rows[-3])
