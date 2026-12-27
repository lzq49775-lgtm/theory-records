"""Continuous heat-spreading envelope and rigorous bounds. See the paper for proof."""
import numpy as np
import pandas as pd
from scipy.integrate import quad
from scipy.optimize import brentq
from pathlib import Path
OUT=Path(__file__).resolve().parent/'out'
V=1.5*np.sqrt(5/12)
def kernel(x,y):
    # u=.5, y=1/b, stable for very large y
    return 2/3+2/3*np.exp(-(.5-x)*y)*(1+np.exp(-2*x*y))*(1-np.exp(-.25*y))*(1+np.exp(-.75*y))/(1-np.exp(-2*y))
def derivative(x,y):
    """Log derivative of g-c w.r.t. y."""
    def L(w): return np.exp(-w)/(1+np.exp(-w))
    return x-.5-2*x*L(2*x*y)+.25*np.exp(-.25*y)/(1-np.exp(-.25*y))-.75*L(.75*y)-2*np.exp(-2*y)/(1-np.exp(-2*y))
def M(x):
    if x>=.5: return 2.
    if x<.4 or derivative(x,10)<=0: return kernel(x,10)
    y=brentq(lambda y:derivative(x,y),10,256)
    return kernel(x,y)
def H(x): return min(2.,2/M(x))
def F(x): return min(1-2*x/3,2*(1-x))
def step(s,k=2.):
    z=V/(1+(k-1)*s)
    I=2*s-2*s*s/3
    L=z/(I/k+1.25-I)
    C=4/3 if s==.5 else M(s)
    W=1/(z*max(2,k*C))
    return z,L,W,min(L,W)
def main():
    OUT.mkdir(exist_ok=True)
    s=brentq(lambda x:kernel(x,10)-1,.4,.49)
    switch=brentq(lambda x:derivative(x,10),.44,.5)
    x=np.arange(512)/1024
    y=np.geomspace(10,250,3000)
    gap=max(abs(kernel(x[:,None],y).max(axis=1)-np.array([M(j) for j in x])))
    assert gap<1e-6
    def integ(fun):
        return quad(fun,0,1,points=[s,switch,.5],epsabs=1e-12,epsrel=1e-12)[0]
    A=integ(H)
    B=integ(lambda x:F(x)/H(x))
    assert A*A*B<=V*V
    q=A/(2*V)
    SL=V/(2*A*B)
    cols=['name','cut','mean','h_left','h_right','liquid','vapor','Q']
    rows=[['shape_opt',s,V,2*V/A,V/A,SL,q,q]]
    for name,s0 in [('step_opt',s),('B',27/64),('P',.5)]:
        z,l,w,Q=step(s0)
        rows.append([name,s0,V,2*z,z,l,w,Q])
    tab=pd.DataFrame(rows,columns=cols)
    tab.to_csv(OUT/'theorem.csv',index=False)
    print('A, B, breakpoint, switch, envelope sweep error',A,B,s,switch,gap)
    print(tab)
    assert abs(step(s)[-1]-(1+s)/(2*V))<1e-10
    # Independent search over all step ratios and cuts in the nontrivial range.
    k=np.linspace(1,2,1001)
    qs=[]
    for j in np.linspace(0,.5,5001):
        z=V/(1+(k-1)*j)
        I=2*j-2*j*j/3
        C=M(j) if j<.5 else 4/3
        qs.append((j,max(np.minimum(z/(I/k+1.25-I),1/(z*np.maximum(2,k*C))))))
    x0,q0=max(qs,key=lambda v:v[1])
    assert 0<=step(s)[-1]-q0<1e-4
    print('Grid two-level optimum',x0,q0)
    df=[]
    for val in (np.arange(4096)+.5)/4096:
        df.append([val,M(val),V*H(val)/A,(2 if val<s else 1)*V/(1+s),
                   (2 if val<27/64 else 1)*V/(1+27/64),(2 if val<.5 else 1)*V/1.5])
    pd.DataFrame(df,columns=['x','M','opt','step','B','P']).to_csv(OUT/'theorem_profile.csv',index=False)
    pd.DataFrame(qs,columns=['s','best_Q']).to_csv(OUT/'step_search.csv',index=False)
if __name__=='__main__': main()
