"""Optional generation of proposals only. All guarantees use finite.py separately."""
from mpmath import mp
from pathlib import Path
import csv
mp.dps = 80
def propose(n):
    def p(q):
        r=1-q
        return n*r/(1+r)-q*(1+q)*(1-q**n)/2-q*r**3/(2*(1+r)**2)*(1-(-r)**n)
    def h(v):
        return 1-(1+v)*v**(n-1)/2
    def U(v):
        return (1+v)*(1-v**n)/(2*v)
    def f(q,s):
        return (p(q)*(1-s**2)-h(q))/(U(q)+p(q)*(1-s)/(2*s))
    def nu(q,s):
        return (1-f(q,s)/(4*s**3))/(3*(1-s))
    def J(q,s):
        return 1-s*s-f(q,s)*(1-s)/(2*s)-nu(q,s)*(1-3*s**2+2*s**3)
    def equations(q,s):
        return p(q)*(1-3*s**2+2*s**3)-1,mp.diff(lambda v:h(v)+f(q,s)*U(v)-p(v)*J(q,s),q)
    q,s=mp.findroot(equations,(.45-1/n,.88-2/n))
    return n,*(int(mp.floor(z*10**36)) for z in (q,s,nu(q,s)))
if __name__=='__main__':
    with Path(__file__).with_name('contacts.csv').open('w',newline='',encoding='ascii') as f:
        out=csv.writer(f)
        out.writerow(['n','q_times_1e36','s_times_1e36','nu_times_1e36'])
        for n in range(4,33):
            out.writerow(propose(n))

