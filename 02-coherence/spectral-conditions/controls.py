"""Strict secondary constants, an obstruction to replacing dominance, and damaged inputs."""
from fractions import Fraction as Q
from pathlib import Path
from copy import deepcopy
import json
import verify as v
from sector import A
def check(b):
    if not b:raise ArithmeticError
def constants():
    # If B dominates h times the identity on centered vectors, use X >= hV.
    h=Q(9997,10000);e=1-h
    d=Q(13,12000);a=h-Q(9,10)
    check(Q(18,11)<Q(32,25)**2)
    check(Q(9,8)*d>e*(Q(1,11)+Q(32,25)*Q(41,100)))
    check(Q(33,200)<Q(41,100)**2)
    A0=Q(9,16)*a*a-e*h*Q(32,5)
    B0=Q(9,8)*a*d-e*(Q(1,2)+h*(Q(1,11)+Q(8,125)))
    C0=Q(9,16)*d*d
    check(A0>0 and 4*A0*C0>B0**2)
    check(Q(130,100)/400==d*3)
    print('PASS gap quadratic, negative discriminant',B0**2-4*A0*C0)
def ring():
    # Seven biased sites and four resting sites, coupled by a uniform refresh.
    # Add eps*(11^-1 11^T-I) with eps=1/10.
    e=A.pi()/7
    eps=A(1)/10
    u=(1-eps)/(1-(2*e).cos())
    v=1/(2*e).sin()
    q=2*eps/11
    Y=7*v*((u+v+q)/(u-v+q)).log()/11
    W=A(1)/7-A(1)/11
    check(u>v and Y<A(964)/1000 and eps*W<A(9)/10*W-A(13)/12000)
    print('PASS nonleading normal control, rho=1, gap=1/10, Y',Y.str(18))
def negative():
    data=json.loads(Path(__file__).with_name('cert.json').read_text())
    def reject(call,arg):
        try:call(arg)
        except ArithmeticError:return
        raise ArithmeticError('negative control accepted')
    reject(v.cover,[r for r in data if r[0][0]!=7])
    row=deepcopy(next(r for r in data if r[3]))
    row[3]=[]
    reject(v.check,row)
    row=deepcopy(data[0])
    row[2][0][1]+=10**13
    reject(v.check,row)
    print('PASS missing length, omitted monomials and invalid support rejected')
if __name__=='__main__':constants();ring();negative()
