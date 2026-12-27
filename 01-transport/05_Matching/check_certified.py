"""Independent feasibility, prefix multiplier and assignment-dual checker.

No solver imports. Unproved algorithm tags or epsilon claims are not trusted.
"""
import sys
from math import floor,ceil
from fractions import Fraction as Q
from check_plan import check as check_base, read, require


def verify(data, answer):
    prior, cost = Q(answer["base_lower_bound"]), Q(answer["cost"])
    base = dict(answer, lower_bound=str(prior), optimal=prior==cost,
                cost_over_lower_bound=str(cost/prior) if prior else None)
    require(check_base(data,base)==(prior,cost), "base check")
    a,b,f=([Q(t) for t in data[k]] for k in ("supply","demand","fee"))
    idx = sorted(range(len(a)), key=lambda i:-f[i])
    mu = answer["multipliers"]
    require(len(mu)==len(a), "multiplier count")
    value = 0
    for p, token in enumerate(mu,1):
        bonus = 0
        if token is not None:
            v,strict = token
            v = Q(v)
            require(v>0 and type(strict) is bool, "positive scale and side")
            fun = (lambda x:ceil(v*x)-1) if strict else (lambda x:floor(v*x))
            bonus = sum(fun(a[i]) for i in idx[:p])-sum(map(fun,b))
            require(bonus>=0, "weak scale")
        step = f[idx[p-1]] - (f[idx[p]] if p<len(a) else 0)
        value += step*(p+bonus)
    require(value==Q(answer["floor_lower_bound"]), "prefix arithmetic")
    lower = max(value,prior)
    require(0<=lower<=cost and Q(answer["lower_bound"])==lower, "lower bound")
    require(answer["optimal"] is (lower==cost), "optimality")
    require((cost==lower==0 and answer["cost_over_lower_bound"] is None)
            or (lower>0 and Q(answer["cost_over_lower_bound"])==cost/lower), "ratio")
    return lower,cost


if __name__ == "__main__":
    if len(sys.argv)!=3:
        raise SystemExit("usage: check_certified.py instance.json answer.json")
    l,u = verify(read(sys.argv[1]),read(sys.argv[2]))
    print("PASS. Lower bound",l,"feasible cost",u,"proved optimal" if l==u else "gap remains")
