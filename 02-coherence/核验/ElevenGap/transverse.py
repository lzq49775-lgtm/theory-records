from geom import *
def check():
    n=7
    T,d,ell,w,cm,mv=[box(i)/1000 for i in TAB[n]]
    cap=box(CAP)
    U,V,L,t0=regular(n)
    r=1/box(n).sqrt();sn,cs=tr(1,n);s,c2=tr(2,n)
    K=range(2,n)
    W={k:sq(tr(k-1,n)[0]/sn)+ell*tr(k-1,n)[0]*tr(k,n)[0]/sn for k in K}
    tau=box(3)/7
    # Dyadic boundary v >= floor(2^38/7)/2^38 > .1428.
    width=box(57)/100
    R2=(cap-T)/d-sq(box(1428)/10000)
    edge=2*r*(sn+(R2*sum(sq(tr(k,n)[0])/W[k] for k in K)).sqrt())
    need((width-edge).lo>0)
    need((sq(box(574)/1000)-sum(sq(r)/W[k] for k in K)).lo>0)
    need((box(782)/1000-s).lo>0)
    for t in (T,cap):
        for c in (cm,box(1)):
            G=U+4*V*r*sn*c
            X=G*sn-t*r*c*s;Y=G*cs-t*r*c*c2
            p={k:r*(X*tr(k-1,n)[1]/tr(k-1,n)[0]+Y) for k in K}
            need((sq(box(285)/100)-sum(sq(p[k])/W[k] for k in K)).lo>0)
        mk={k:t*(tr(2*k,n)[0]-s)-4*V*(sq(tr(k,n)[0])-sq(sn))+L/(1+cm) for k in K}
        Q={}
        for k in K:
            for h in K:
                tot=box(0)
                for i in range(n):
                    wt=box(n-1-2*i)/(2*n*n)
                    z=(h-k)*i
                    a=tr(2*z,n)[0]+tr(2*(z+h-k),n)[0]-tr(2*(z+h),n)[0]-tr(2*(z-k),n)[0]
                    b=tr(2*(z+h),n)[1]-tr(2*(z-k),n)[1]
                    tot+=wt*(V*a+t*b/2)
                Q[k,h]=tot
        def transverse(i,k,ph):
            return 2*r*tr(k,n)[0]*tr((k-1)*(2*i+1),n)[ph]
        rows=[(ph,k) for ph in (0,1) for k in K]
        M=[]
        for ph,k in rows:
            a=[]
            for ph2,h in rows:
                x=(2*ph-1)*Q[k,h] if ph!=ph2 else box(0)
                D=sum(transverse(i,k,ph)*transverse(i,h,ph2)*i/n for i in range(n))
                y=box(0)
                if ph==ph2 and k==h:y=box(9)/10*W[k]-tau*mk[k]
                a.append(y-x+U*D/(2*width))
            M.append(a)
        while M:
            need(M[0][0].lo>0,t,M[0][0])
            M=[[M[i][j]-M[i][0]*M[0][j]/M[0][0] for j in range(1,len(M))] for i in range(1,len(M))]
    print('PASS transverse 7: edge <= .57, C=.574, A=2.85, q=.9')
if __name__=='__main__':check()
