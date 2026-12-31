"""Alternate PD proof by integer enclosures and downward Schur elimination."""
import verify
from geometry import require
def pd(M,*key):
    # Both input entries enclose the same symmetric matrix entry.
    n=M.nrows()
    scale=1<<60
    h=[[0]*n for _ in range(n)]
    for i in range(n):
        for j in range(i+1):
            x=scale*M[i,j]
            a=int(x.mid().floor().unique_fmpz())
            require(abs(x-a)<2 and abs(scale*M[j,i]-a)<2)
            h[j][i]=h[i][j]=a
        h[i][i]-=2*n
    for i in range(n):
        p=h[i][i]
        require(p>0,'nonpositive pivot',i,key)
        for j in range(i+1,n):
            for k in range(i+1,j+1):
                h[j][k]-=h[j][i]*h[k][i]//p
            h[j][j]-=n-i-1
if __name__=='__main__':
    verify.pd=pd
    print('Integer Schur test, denominator 2^60')
    verify.run()