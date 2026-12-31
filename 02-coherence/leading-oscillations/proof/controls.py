"""Independent algebraic-root replay, invalid inputs and an arbitrary-mode control."""
from geometry import A,PI,require
from flint import fmpz_mat
from pathlib import Path
import json,witness
def control():
    n=10
    rho=A(5)/4
    # Add a complete-graph generator of gap eps to a seven-state ring.
    eps=A(1)/10000
    e=PI/7
    a=(1-eps)/(1-(2*e).cos())
    b=rho/(2*e).sin()
    Y=7*b*((a+b)/(a-b)).log()/(n*rho**2)
    require(a>b and Y<1 and Y>A(997)/1000)
    print('nonleading control, N=10, rho=5/4, gap=1/10000, upper bound Y',Y.str(18))
def check22():
    obj=json.loads(Path(__file__).with_name('net22.json').read_text())
    n=obj['N']
    Q=[[0]*n for i in range(n)]
    for i,j,a,b in obj['rates']:Q[i][j]=a;Q[j][i]=b
    for i,row in enumerate(Q):row[i]=-sum(row)
    require(all(sum(x)==0 for x in zip(*Q)))
    roots=fmpz_mat(Q).charpoly().complex_roots()
    require(len(roots)==n and all(k==1 for z,k in roots))
    roots=sorted([z for z,k in roots],key=lambda z:float(-z.real))
    require(roots[0]==0 and all(-z.real>12623 for z in roots[3:]))
    sigma=sum(Q[i][j]*(A(Q[i][j])/Q[j][i]).log() for i in range(n) for j in range(n) if Q[i][j]>0)/n
    r=-roots[1].real; w=abs(roots[1].imag)
    require(w/r>A(5)/4 and sigma*r<w*w)
    print('FLINT independent full polynomial isolation, Y',(sigma*r/(w*w)).str(18),'rho',(w/r).str(18))
    for z in roots[1:]:
        require(any(abs(10**6*z-complex(x,y))<1000 for x,y in obj['centers']))
    edges=obj['rates'];edges[0][2]+=1
    try:witness.rates(n,edges)
    except ArithmeticError:print('unbalanced rate rejected')
    else:raise ArithmeticError
    obj['centers'][0][0]+=10000
    obj['centers'][1][0]+=10000
    try:witness.disks(witness.polynomial(Q),obj['centers'])
    except ArithmeticError:print('incorrect conjugate disks rejected')
    else:raise ArithmeticError
if __name__=='__main__':control();check22();print('PASS controls')