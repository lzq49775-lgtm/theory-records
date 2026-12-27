import unittest
import json
from copy import deepcopy
from verify import ROOT,Q,C,readings,lower,upper,residual_floor
from infinite import integral,all_power
from estimate import demo,interval
from polynomial import bern,certify

ROWS=json.loads((ROOT/"candidates.json").read_text(encoding="utf8"))
PAIRS=json.loads((ROOT/"pairs.json").read_text(encoding="utf8"))

class Test(unittest.TestCase):
    def test_demo(self):
        nodes=[Q(1,2),Q(1),Q(3,2)]
        for z,w in zip(nodes,(18,9,2)):
            self.assertEqual(readings(z,4,"cheb")[:4],readings(z,4,"power")[:4])
        for j in range(4):
            self.assertEqual(sum(Q(w,29)*readings(z,4,"power")[j]
                                 for z,w in zip(nodes,(18,9,2))),C[j])
        for r in ROWS:
            if r["k"]!=8:
                continue
            obs=demo(8,r["kind"])
            eps=Q(1,10**r["digits"])
            for d in (-1,1):
                y=[v+d*eps*(1 if a>=0 else -1) for v,a in zip(obs,r["a"][4:])]
                lo,hi,_=interval(r,y)
                for s in (-1,1):
                    actual=sum(Q(s*w,29)*residual_floor(z,s) for z,w in zip(nodes,(18,9,2)))
                    self.assertLessEqual(lo,actual)
                    self.assertGreaterEqual(hi,actual)

    def test_integral(self):
        lo,hi=integral()
        self.assertTrue(Q("0.00423564863516042")<lo<hi<Q("0.00423564863516043"))

    def test_missing_node(self):
        r=deepcopy(ROWS[-1])
        r["support"].pop()
        with self.assertRaises(ValueError):
            lower(r)

    def test_corrupt_upper(self):
        r=deepcopy(ROWS[0])
        r["a"][0]+=1
        with self.assertRaisesRegex(ValueError,"invalid envelope"):
            upper(r,lower(r))

    def test_subgrid_violation(self):
        c=Q(855,2048)
        p=[c*c-Q(1,1<<40),-2*c,Q(1)]
        self.assertTrue(all(sum(a*Q(i,1024)**j for j,a in enumerate(p))>0 for i in range(1025)))
        with self.assertRaisesRegex(ValueError,"invalid envelope"):
            certify([bern(p)])

    def test_smaller_error_fails(self):
        row=deepcopy(PAIRS[0])
        row["digits"]+=1
        with self.assertRaisesRegex(ValueError,"incompatible readings"):
            all_power(row)

    def test_headline_ratios(self):
        power={}
        for r in PAIRS:
            power[r["digits"]]=all_power(r)[0]
        cheb={r["digits"]:upper(r,lower(r))[0] for r in ROWS if r["kind"]=="cheb" and r["k"]==32}
        self.assertGreater(power[9]/cheb[3],Q("15.65"))
        self.assertGreater(power[6]/cheb[6],Q("135.57"))
        self.assertGreater(power[3]/cheb[3],202)

if __name__=="__main__":
    unittest.main(verbosity=2)
