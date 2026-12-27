"""Rational enclosures for C*, x*, rho_5, rho_6. No numerical-library assumptions."""
from fractions import Fraction as F
from math import isqrt
import json

def arctan_small(x,n):
    assert F(0)<x<F(1) and n%2==0
    lo=sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(n))
    return lo,lo+x**(2*n+1)/(2*n+1)

def atanh(x,n=180):
    assert F(0)<x<F(1)
    # Series with tail bounded by a geometric series. Accumulate by Horner.
    s=F(0)
    for j in reversed(range(n)):
        s=F(1,2*j+1)+x*x*s
    return x*s,x*s+x**(2*n+1)/((2*n+1)*(1-x*x))

def rootint(x,digits=50):
    k=10**digits
    assert x>0
    a=isqrt(int(x*k*k))
    return F(a,k),F(a+1,k)

def decimal(x,digits):
    # Finite decimals only, no conversion via binary floating point.
    scaled=x*10**digits
    assert scaled.denominator==1
    a,b=divmod(scaled.numerator,10**digits)
    return str(a)+"."+str(b).rjust(digits,"0")

def outward(l,h,digits):
    s=10**digits
    assert 0<l<h
    return [decimal(F(int(l*s),s),digits),decimal(F(int(h*s)+1,s),digits)]

def main():
    assert __debug__
    a,b=arctan_small(F(1,5),32)
    c,d=arctan_small(F(1,239),12)
    pl,ph=16*a-4*d,16*b-4*c
    assert 3<pl<ph<F(22,7)
    xl=F("0.79638835586029933362679118171350")
    xh=xl+F(1,10**32)
    assert 2*(1-xl*xl)*atanh(xl)[0]>xl
    assert 2*(1-xh*xh)*atanh(xh)[1]<xh
    # Derivative of x*(1-x^2) is negative on the isolated interval.
    assert 3*xl*xl>1
    low,high=2*xh*(1-xh*xh)/ph,2*xl*(1-xl*xl)/pl
    res=dict(pi=outward(pl,ph,40),x_star=outward(xl,xh,32),
             C_star=outward(low,high,30),inverse_C=outward(1/high,1/low,28),
             liminf=outward(F(4,3)*xl*xl*low,F(4,3)*xh*xh*high,28))
    # m(x) = x / ((1-x^2) atanh x). At h=pi/n, use exact cos(2h)
    # and monotone interval expressions for sin(2h) and tan(h).
    for n,rl in [(5,F("0.4150703335007217")),(6,F("1.0128729460906479"))]:
        rh=rl+F(1,10**16)
        if n==5:
            l,u=rootint(F(5))
            cl,ch=(l-1)/4,(u-1)/4
        else:
            cl=ch=F(1,2)
        sl=rootint(1-ch*ch)[0]
        sh=rootint(1-cl*cl)[1]
        tanl=sl/(1+ch)
        tanh=sh/(1+cl)
        Bl=cl+n*sl/(2*ph)
        Bh=ch+n*sh/(2*pl)
        assert 1<Bl<Bh<2
        x=rl*tanh
        assert x/((1-x*x)*atanh(x,72)[0])<Bl
        x=rh*tanl
        assert x/((1-x*x)*atanh(x,72)[1])>Bh
        res["rho_"+str(n)]=[decimal(rl,16),decimal(rh,16)]
    print(json.dumps(res,indent=2))

if __name__=="__main__":main()
