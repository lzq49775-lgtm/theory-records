"""Verify the simultaneous pair support matrix and write outward bounds."""
from geom import *
SCALE=100000
def up(a):return -((-box(a).hi*SCALE)//S)
def low(a):return box(a).lo*SCALE//S
def matrices(n):
    T,d,ell,w,cm,mv=[box(i)/1000 for i in TAB[n]]
    cap=box(CAP)
    U,V,L,t0=regular(n)
    r=1/box(n).sqrt();sn,cs=tr(1,n);s,c2=tr(2,n)
    K=range(2,n)
    W={k:sq(tr(k-1,n)[0]/sn)+ell*tr(k-1,n)[0]*tr(k,n)[0]/sn for k in K}
    need((t0-T).lo>0,min((W[k]-w).lo for k in K)>0)
    need((1-sq(cm)-(cap-T)/d/min(w,box(1),key=lambda x:x.lo)).lo>0)
    need((T+d*sq(box(30)/100)-cap).lo>0)
    mk=lambda t,k:t*(tr(2*k,n)[0]-s)-4*V*(sq(tr(k,n)[0])-sq(sn))+L/(1+cm)
    need((mv-mk(T,n)).lo>0,n,mv,mk(T,n))
    def p(t,c,k):
        g=U+4*V*r*sn*c
        X=g*sn-t*r*c*s;Y=g*cs-t*r*c*c2
        return r*(X*tr(k-1,n)[1]/tr(k-1,n)[0]+Y)
    C=sum(r*r/W[k] for k in K)
    width=box({6:626,7:601,8:529}[n])/1000
    R2=(cap-T)/d
    edge=2*r*(sn+(R2*sum(sq(tr(k,n)[0])/W[k] for k in K)).sqrt())
    need((width-edge).lo>0)
    def transverse(i,k,ph):
        return 2*r*tr(k,n)[0]*tr((k-1)*(2*i+1),n)[ph]
    print('Fourier',n,'C^2 upper',up(C),'sine upper',up(s),flush=True)
    out=[[n,*TAB[n],up(C),up(s)]]
    for j in range(n):
        def trig0(k):return tr(2*j*(k-1),n)
        D=sum(r*r*sq(tr(j*(k-1),n)[0])/W[k] for k in K)
        F0=[];G0=[];matrices=[]
        for t in (T,cap):
            for c in (cm,box(1)):
                F0.append(up(4*sum(sq(p(t,c,k)*tr(j*(k-1),n)[0])/W[k] for k in K)))
                G0.append(up(-r*sum(p(t,c,k)*trig0(k)[0]/W[k] for k in K)))
            Q={}
            for k in K:
                for h in K:
                    re=im=box(0)
                    for i in range(n):
                        wt=box((int(i<j)*n-j))/(n*n)
                        z=(h-k)*i
                        sz,cz=tr(2*z,n);snxt,cnxt=tr(2*(z+h-k),n)
                        sa,ca=tr(2*(z+h),n);sb,cb=tr(2*(z-k),n)
                        re+=wt*(V*(cz+cnxt-ca-cb)-t*(sa-sb)/2)
                        im+=wt*(V*(sz+snxt-sa-sb)+t*(ca-cb)/2)
                    Q[k,h]=(re,im)
            rows=[(phase,k) for phase in (0,1) for k in K]
            mat=[[Q[k,h][0] if ph==ph2 else (2*ph-1)*Q[k,h][1] for ph2,h in rows] for ph,k in rows]
            if j>0:
                for a,(ph,k) in enumerate(rows):
                    for b,(ph2,h) in enumerate(rows):
                        Dmat=sum(transverse(i,k,ph)*transverse(i,h,ph2) for i in range(j,n))
                        mat[a][b]-=U*Dmat/(2*width)
            diag=[(W[k],mk(t,k)*((n-j)%n)/n) for ph,k in rows]
            matrices.append((mat,diag))
        def passes(q):
            Q=box(q)/SCALE
            for arr,diag in matrices:
                mat=[[(w*Q-m if i==k else box(0))-u for k,u in enumerate(row)] for i,(row,(w,m)) in enumerate(zip(arr,diag))]
                while mat:
                    if mat[0][0].lo<=0:return False
                    mat=[[mat[i][k]-mat[i][0]*mat[0][k]/mat[0][0] for k in range(1,len(mat))] for i in range(1,len(mat))]
            return True
        l,h=-2*SCALE,40*SCALE
        while h-l>1:
            m=(h+l)//2
            if passes(m):h=m
            else:l=m
        need(passes(h))
        sh=sq(tr(j,n)[0]);st=tr(2*j,n)[0]
        out.append([j, low(D),up(D),max(F0),max(G0),h,low(sh),up(sh),up(st)])
    return out
if __name__=='__main__':
    data=sum([matrices(n) for n in TAB],[])
    (ROOT/'params.txt').write_text(''.join(' '.join(map(str,row))+'\n' for row in data),encoding='ascii')
    print('Pair matrices PASS')


