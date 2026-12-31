"""Independent rational checks of Sections 4.3 and 4.4. No imports from the proof."""
from fractions import Fraction as F
from math import isqrt
def need(b):
    if not b:raise ArithmeticError
def run():
    # From the ordered identity c + (2/sqrt(3)) l >= gamma sum p_j^2.
    # Mixing factor used in the revised large-weight proof.
    u=F(7,2); theta=F(7,9); L=F(899,1000)
    gamma=F(999,1000); threshold=F(33,50)
    need(theta==u/(u+1) and 0<theta<1)
    need(4*theta**2<3*L**2<4)
    bound=gamma*theta*threshold**2
    need(bound==F(3384612,10000000)>F(42,125))
    # Without the factor, the two generic coefficient comparisons cannot work.
    need(gamma*threshold**2>bound and not 4<=3*L**2)
    print('large branch, theta',theta,'coefficient square margin',L**2-4*theta**2/3)
    print('large branch floor',bound,'surplus over 0.336',bound-F(42,125))
    # Independent non-logarithmic estimates for the small branch.
    h=F(27,20); B=F(141,100)
    y=(h-1)/(h+1)
    log_hi=2*sum(y**j/j for j in (1,3,5,7,9))+2*y**11/(11*(1-y*y))
    need(u*u/100+2*B*((h-1)/h-log_hi)>0)
    need(1-B/h**2>F(11,50))
    # exp(2.38) >= (1+2.38/128)^128 > 10
    need((1+F(119,6400))**128>10)
    need((u*threshold-1)/(u*threshold+1)<F(2,5))
    need((u*(1-2/u)-1)/(u*(1-2/u)+1)==F(1,5))
    need(F(11,50)*(1-u/10)**2>B/24)
    def m(x):return F(561,1000)-F(9,50)*x
    need(m(F(5,4))==F(42,125) and m(F(27,20))==F(159,500))
    min_slack=1
    for i in range(1250,1350):
        a=F(i,1000); b=a+F(1,1000)
        # Solve c*t^2 - (10*c-80)*t + 10 = 0 for the larger root.
        C=10+(8000*b*b+12200-16046*b)*F(2,2997)
        p=C.numerator; q=C.denominator; R=10*p-80*q
        j=(R*10000+isqrt(10**8*(R*R-40*p*q)))//(2*p)+1
        t=F(j,10000)
        f=lambda z: 1/z+81/(10-z)
        need(1<t<10 and f(t)>C>=f(t-F(1,10000)))
        v=1+F(49,40)*(m(a)/theta/gamma-F(1,10))
        need(1<v<=B)
        slack=t*((10-t)/9)**9*h**20/(2*v**10)-1
        need(slack>0)
        min_slack=min(min_slack,slack)
    print('100 reciprocal thresholds by discriminant, minimum relative determinant surplus >',
          int(min_slack*10**9),'/ 10^9')
    print('PASS independent rational checks of both branches')
if __name__=='__main__':run()
