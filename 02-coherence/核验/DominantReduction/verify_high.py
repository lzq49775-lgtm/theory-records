"""Uniform slow-mode certificate on the high coherence range."""
from verify_reduction import (box, trig, atanh, tangent, Box, PI, need, bisect,
    S,Z,Q,isqrt,updiv,up_root,check_cut,lru_cache,spectral)
from itertools import product
# H upper bound, d,D upper bounds, T, C,C', A,A' upper bounds.
LEVEL = {
    6:(548,193,193,2760,657,730,647,1000,0),
    7:(486,204,219,2784,637,712,591,878,136),
    17:(469,160,170,2760,637,712,579,900,0)
}
RHO=Q(115,100)
BETA=19
T0=10*RHO+BETA/RHO
X0=[None,None,None,[800],[800],[753],[665,680],[582,600,620],[508,545,600],[445,520,601],[392,480,580,650,750]]
@lru_cache(None)
def supp(k):
    return [tangent(box(BETA),box(x)/1000,box(0)) for x in X0[k]]
def cover(k,status):
    eta=PI/k
    den=trig(eta)[0]*trig(2*eta)[0]
    ranges=[Box(eta.lo,(PI.hi+1)//2)]
    count=0
    while ranges:
        h=ranges.pop()
        sn,cs=trig(h)
        l=trig(h-eta)[0]
        r=trig(2*eta-h)[0]
        x=l*r/den
        d=Box(max(0,x.lo),max(0,x.hi))
        y=((PI/h)*(1+d)).sqrt()
        target=[Q(276,10),Q(2784,100),T0][status]
        if any((u*y+2*v*sn-box(target)*cs).lo>0 for u,v in supp(k)):
            count+=1
            continue
        ix=17 if status==1 and k==7 else k
        if status>0 and ix in LEVEL and h.hi<=S*LEVEL[ix][0]//1000:
            # G<=target implies a>lower.  Force two mass inequalities.
            _,d0,D0,*_=LEVEL[ix]
            def works(u,v):
                lower=u*(PI/h).sqrt()/(box(target)*cs-2*v*sn)
                delta=1-lower*lower
                return ((box(d0*d0)/10**6-delta).lo>0 and
                    ((r*r-l*l)*(box(D0*D0)/10**6)-sn*sn*delta+l*l).lo>0)
            if any(works(u,v) for u,v in supp(k)):
                count+=1
                continue
        need(h.hi-h.lo>S//10**12,"cover",k,status,h)
        ranges.extend(bisect(h))
    return count

def trig_mod(k,n):
    # any integer times pi/n
    j=k%(2*n)
    if j>=n:
        s,c=trig(PI*(j-n)/n)
        return -s,-c
    return trig(PI*j/n)
def nonnegative_sq(x):
    a=x*x
    return Box(max(a.lo,0),a.hi)
def frequency(ixx):
    n=ixx%10
    H,d,D,t,c,c2,a,a2,pad=LEVEL[ixx]
    H,d,D,T=box(H)/1000,box(d)/1000,box(D)/1000,box(t)/100
    eta=PI/n
    R=1/box(n).sqrt()
    s,ceta=trig(eta)
    L=2*R*s
    g=2*(BETA*(1+BETA*L*L/4)).sqrt()
    U=g*s-T*R*2*s*ceta
    V=g*ceta-T*R*(ceta*ceta-s*s)
    need(U.hi<0)
    y=box(BETA).sqrt()*L/2
    xx=y/(1+y*y).sqrt()
    uu,vv=tangent(box(BETA),xx,box(0))
    need(((n-1)*(uu*L+vv*L*L-T*R*R*2*s*ceta)+box(pad)/1000).lo>0)
    need(((T*T+4*vv*vv).sqrt()-2*vv).hi<211*S//10)
    u0=(1-D*D).sqrt()
    need((u0*R-(box(c)/1000)*d).lo>S//5)
    need((2*R*R*s*s-2*(1-u0)).lo>0,n)
    # The two choices of weight for the zero harmonic.
    for mode in [0,1]:
        W=[(trig(H)[0]/trig(PI*k/n-H)[0]) for k in range(2,n)]
        W=[w*w for w in W]+[box(10-n)/10 if mode==0 else box(1)]
        C,Ca=(c,a) if mode==0 else (c2,a2)
        need((box(C*C)/10**6-sum(W)/n).lo>0,n,mode,sum(W)/n)
        # Parseval with the finite Fourier transform of the path-edge indicator.
        weights=[]
        for f in range(1,n):
            sn,cs=trig_mod(f,n)
            weights.append(4*W[f-1]*nonnegative_sq(U*cs+V*sn)/n)
        trig_table=[[(trig_mod(2*f*j,n)) for j in range(n)] for f in range(1,n)]
        for ix in product([0,1],repeat=n):
            val=box(0)
            for w,row in zip(weights,trig_table):
                z0,z1=box(0),box(0)
                for flag,(sn,cs) in zip(ix,row):
                    if flag:
                        z0+=sn
                        z1+=cs
                val+=w*(nonnegative_sq(z0)+nonnegative_sq(z1))
            need((box(Ca*Ca)/10**4-val).lo>0,n,mode,ix,val,Ca)
        if mode==0:
            # Non-nearest edges of either sign (skip the reversed neighbour).
            for j in range(2,n-1):
                mid,edge=box(0),box(0)
                for k,w in zip(range(2,n+1),W):
                    sn,cs=trig_mod(k*j,n)
                    mid+=w*nonnegative_sq(cs)
                    edge+=w*nonnegative_sq(sn)
                sn,cs=trig_mod(j,n)
                cs=nonnegative_sq(cs).sqrt()
                loss=d
                length=2*(R*sn*u0-loss*(edge/n).sqrt())
                M=R*cs+loss*(mid/n).sqrt()
                # One tangent suffices for all chords.
                a1,a2c=tangent(box(BETA),box(78)/100,box(0))
                need((a1+a2c*length-T*M).lo>0,n,j,length,M)
    print("PASS transformed path and all chords",n)


def scalar(ixx):
    n=ixx%10
    H,d,D,t,c,c2,a,a2,pad=LEVEL[ixx]
    d,D=d*Z//1000,D*Z//1000
    t=t*Z//100
    b=BETA*Z
    R=int(RHO*Z)
    def mp(v,w):
        q=isqrt(Z*Z-D*D)
        y=up_root(max(0,d*d-v*v))
        m=isqrt(q*q//n)-updiv(min(d*c,y*c2),1000)
        P=updiv(min(d*a,y*a2),100)+updiv(211*(2*(Z-q)-v*v//Z),10)+pad*Z//1000
        return m,P
    need(RHO*RHO*10<BETA and 10*Q(126,100)**2<BETA)
    need(10*(Q(126,100)+RHO)<Q(t,Z))
    cnt,h=check_cut(n,100,0,0,d,(t,b,R,mp))
    print("PASS high cut",ixx,cnt,h)

if __name__=="__main__":
    spectral()
    for status in range(3):
        print("screen leaves",status,[cover(k,status) for k in range(3,11)])
    for ix in LEVEL:
        frequency(ix)
        scalar(ix)
    print("PASS rho >= 1.15")
