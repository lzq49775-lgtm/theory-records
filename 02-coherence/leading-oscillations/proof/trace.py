"""Independent angular certificates for the trace estimates used here."""
from geometry import PI,A,pos,require
def test(n,beta,T):
    e=PI/n
    gam=A(3)/2*(A(1)/2-A(1)/n)
    supports=[]
    for j in range(32,81):
        x=A(j)/100
        F=x.atanh()-gam*x
        d=1/(1-x*x)-gam
        l=2*x*(d/beta).sqrt()
        supports.append((4*F/l,2*(x*d-F)/l**2))
    todo=[(0,0)]
    count=0
    while todo:
        j,k=todo.pop()
        a=e+(PI/2-e)*j/(1<<k)
        b=e+(PI/2-e)*(j+1)/(1<<k)
        h=a.union(b)
        w=pos((h-e).sin()*(2*e-h).sin()/(e.sin()*(2*e).sin()))
        p=((1+w)*PI/h).sqrt()
        s=h.sin(); c=h.cos()
        if any(U*p+2*V*s>T*c for U,V in supports):
            count+=1
        else:
            require(k<48,n,j,k)
            todo.extend([(2*j,k+1),(2*j+1,k+1)])
    return count
if __name__=='__main__':
    for b,t in [(122,16046),(85,12950)]:
        print('beta x 10',b,'T x 1000',t,'leaves by n = 3 to 11')
        print(*[test(n,A(b)/10,A(t)/1000) for n in range(3,12)])
    print('PASS trace supports')