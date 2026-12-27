"""Sanity and rejection tests for the exact verifier. Uses only the standard library."""
import copy
import json
import unittest
from verify import ROOT, Q, bern, split, certify, lower, upper

def value(c,x):
    return sum(x**j*y for j,y in enumerate(c))

def bern_value(c,x):
    from math import comb
    n=len(c)-1
    return sum(w*comb(n,j)*x**j*(1-x)**(n-j) for j,w in enumerate(c))

class TestCertificates(unittest.TestCase):
    def test_basis_and_split(self):
        p=[Q(1,7),Q(-3,5),Q(4,11),Q(8,3)]
        t=Q(7,19)
        b=bern(p)
        left,right=split(b,t)
        for v,a,h in [(b,Q(0),Q(1)),(left,Q(0),t),(right,t,1-t)]:
            scale=v[0]/value(p,a)
            self.assertGreater(scale,0)
            for j in range(5):
                x=Q(j,4)
                self.assertEqual(bern_value(v,x),scale*value(p,a+h*x))

    def test_subgrid_violation(self):
        # Negative excursion strictly between two grid points separated by 1/1024.
        c=Q(731,2048)
        p=[c*c-Q(1,1<<40),-2*c,Q(1)]
        self.assertTrue(all(value(p,Q(j,1024))>0 for j in range(1025)))
        with self.assertRaisesRegex(ValueError,"invalid envelope"):
            certify([bern(p)])

    def test_damaged_support(self):
        row=copy.deepcopy(json.loads((ROOT/'candidates.json').read_text())[0])
        row['support'].pop()
        with self.assertRaises(ValueError):
            lower(row)

    def test_damaged_envelope(self):
        row=copy.deepcopy(json.loads((ROOT/'candidates.json').read_text())[0])
        lo=lower(row)
        row['p'][0]-=1
        with self.assertRaisesRegex(ValueError,"invalid envelope"):
            upper(row,lo)

if __name__=="__main__":
    unittest.main(verbosity=2)
