"""Redraw all figures from parameters and exact checks."""
from cases import root,examples,family,Q,benchmark
from transitions import path,table
import os
os.environ['MPLCONFIGDIR']=str(root/'work'/'mpl')
import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle,FancyArrowPatch,Polygon
from math import log10
mpl.rcParams.update({"font.family":"DejaVu Sans","font.size":10,"pdf.fonttype":42,
 "axes.spines.top":False,"axes.spines.right":False,"axes.labelsize":10,
 "xtick.labelsize":9,"ytick.labelsize":9,"mathtext.fontset":"dejavusans"})
ink='#132f43';blue='#265590';teal='#007467';red='#b24c23';grey='#486172';g='#d2dde0';purple='#754389'
palette={'A':blue,'B':purple,'C':teal,'D':red,'U':blue}
def save(fig,title):
    fig.savefig(root/'paper'/(title+'.pdf'),metadata={"Title":title,"Author":None,"CreationDate":None,"Creator":"figures.py"})
    plt.close(fig)
def words(ax,x,y,s,color=ink,size=10,bold=False,ha='center',**kw):
    ax.text(x,y,s,fontsize=size,color=color,ha=ha,va='center',weight='bold' if bold else 'normal',**kw)
def node(ax,x,y,s,term=False):
    ax.scatter(x,y,s=267,facecolors=ink if term else 'white',edgecolor=ink,zorder=5,linewidth=1.15)
    words(ax,x,y,s,'white' if term else ink,zorder=6)
def line(ax,x,y,X,Y,l,dx,dy):
    ax.plot([x,X],[y,Y],color=palette[l],lw=2,ls='--' if l in 'DB' else '-',solid_capstyle='round')
    words(ax,(x+X)/2+dx,(y+Y)/2+dy,l,palette[l],size=10,bold=True)
def devices():
    fig,axes=plt.subplots(1,2,figsize=(8.2,3.84))
    fig.subplots_adjust(left=.01,right=.99,top=.99,bottom=.01,wspace=.10)
    for ax,(z,edges,_,_),title in zip(axes,examples()[:2],['a    Nine rods     •     Γ = 64','b    Twelve rods     •     Γ = 2048']):
        four=z[0]==4
        ax.axis('off');ax.set_xlim(-.55,7.55);ax.set_ylim(-2.65,5.65)
        words(ax,-.47,5.28,title,ink,11,True,ha='left')
        pos={'O':(0,2),'H':(7,2),'P':(3.5,4.35),'p':(3.5,-.35),'M':(3.5,3.23),'m':(3.5,.77),'J':(5.65,4.35),'j':(1.35,-.35)}
        if four:pos['Z']=(3.5,2)
        labelpos={'OP':(-.20,.27),'pH':(.20,-.27),'PJ':(0,.28),'jp':(0,-.28),
              'JH':(.30,.18),'Oj':(-.30,-.18),'PM':(.31,0),'mp':(-.31,0),
              'Mm':(.32,0),'MZ':(.32,0),'Zm':(-.32,0),'OM':(-.08,-.32),'mH':(.08,.32)}
        for pair,k,*_ in edges:line(ax,*pos[pair[0]],*pos[pair[1]],k,*labelpos[pair])
        for n,(x,y) in pos.items():node(ax,x,y,n,n in ('O','H'))
        ax.plot([-.3,7.3],[-1,-1],c=g,lw=.9)
        words(ax,-.37,-1.40,'Optimal chain',grey,9,True,ha='left')
        words(ax,7.35,-1.40,'S = 16' if four else 'S = 10255/2063',grey,9,True,ha='right')
        laws='CABD' if four else 'CD'
        for i,L in enumerate(laws):
            line(ax,i*7/len(laws),-2.27,(i+1)*7/len(laws),-2.27,L,0,.29)
        for i in range(1,len(laws)):ax.scatter(7*i/len(laws),-2.27,s=32,c=ink,zorder=3)
        node(ax,0,-2.27,'O',True);node(ax,7,-2.27,'H',True)
    save(fig,'devices')

def cost():
    fig,axs=plt.subplots(1,2,figsize=(8.2,3.08))
    fig.subplots_adjust(left=.08,bottom=.21,top=.84,right=.98,wspace=.34)
    for m,ax in zip((3,4),axs):
        ax.set_xscale('log')
        ax.set_title(('a    Nine rods, three bands' if m==3 else 'b    Twelve rods, four bands'),loc='left',fontsize=10.8,color=ink,weight='bold',pad=10)
        rows=[family(m,Q(i,8))[0] for i in range(16,65)]
        xx=[float(r[1]) for r in rows]
        ax.set_ylim(.84,3.15);ax.set_yticks([1,1.5,2,2.5,3])
        ax.set_xlim(xx[0]*.8,xx[-1]*1.27)
        ax.grid(axis='y',color=g,lw=.7)
        ax.axhline(3,color=grey,ls=':',lw=1.1)
        ax.axhline(1,color=ink,lw=.8)
        for j,col,style in [(11,teal,'-'),(-1,red,'--')]:
            ax.plot(xx,[float(r[j]) for r in rows],color=col,lw=2,ls=style)
            ax.scatter([xx[i] for i in (0,8,16,32,48)],[float(rows[i][j]) for i in (0,8,16,32,48)],c=col,s=17,zorder=4)
        ax.set_xlabel('Conductivity span Γ',color=ink)
        ax.spines['left'].set_color(grey);ax.spines['bottom'].set_color(grey)
        ax.tick_params(colors=grey,which='both')
        if m==3:
            ax.set_ylabel('Gain over the chain',color=ink)
            words(ax,90,2.82,'Sharp ceiling',grey,9,ha='left')
            words(ax,1000,2.01,'Nominal',teal,9,True)
            words(ax,2200,1.16,'Error bound',red,9,True)
        else:
            words(ax,75000,2.86,'Nominal',teal,9,True)
            words(ax,8e5,1.44,'Error bound',red,9,True)
    save(fig,'cost')

def transitions():
    fig,(a,b)=plt.subplots(1,2,figsize=(8.2,2.78))
    fig.subplots_adjust(left=.06,right=.98,bottom=.19,top=.79,wspace=.28)
    a.set_xlim(-1.65,1.65);a.set_ylim(-.35,1.42)
    a.set_title('a    Allowed transition at a jump',fontsize=10.5,loc='left',weight='bold',color=ink,pad=12)
    a.axvspan(-1,1,ymin=.16,ymax=.84,color='#edf0f0',zorder=-2)
    a.fill_between([-1,0],[0,0],[1,1],color='#f7dfce')
    a.fill_between([0,1],[0,0],[1,1],color='#c8e8e0')
    a.plot([-1.7,0,0,1.7],[1,1,0,0],lw=1.15,color=grey,ls='--')
    a.plot([-1.7,-1,-.6,-.13,.24,.5,1,1.7],[1,1,.84,.2,.48,.31,0,0],lw=2,c=ink)
    a.set_xticks([-1,0,1],['$b-τ$','$b$','$b+τ$'])
    a.set_yticks([0,1],['low','high'])
    words(a,-.54,.19,'loss',red,9,True)
    words(a,.52,.81,'gain',teal,9,True)
    b.set_title('b    Comparison path near the exit',fontsize=10.5,loc='left',weight='bold',color=ink,pad=12)
    z=examples()[0][0]
    cuts,K=table(3,z[1],z[2],z[3])
    L=cuts[-1]
    for s,c,tag in [(5,teal,'5'),(Q(497,100),red,'4.97')]:
        pts=[(0,L)]+[row[-2:] for row in path(cuts,K,Q(1,2000),Q(s))]
        b.plot([float(L-x) for x,y in pts],[float(y) for x,y in pts],c=c,lw=2)
        b.scatter(float(L-pts[-1][0]),float(pts[-1][1]),c=c,s=22,clip_on=False,zorder=3)
    b.set_xlim(.04,-.002);b.set_ylim(-.002,.055)
    b.set_xticks([.04,.02,0]);b.set_yticks([0,.025,.05]);b.set_xlabel('Distance to hot end  $L-u$',color=ink,labelpad=2)
    words(b,.011,.042,'$s=5$',teal,10,True)
    words(b,.029,.011,'$s=4.97$',red,10,True)
    b.text(.03,.55,'$v$',ha='left',va='top',transform=b.transAxes,color=ink)
    for ax in (a,b):
        ax.spines['bottom'].set_color(grey);ax.spines['left'].set_color(grey);ax.tick_params(colors=grey)
    save(fig,'windows')

def stage():
    fig,ax=plt.subplots(figsize=(8.2,2.72))
    fig.subplots_adjust(left=.005,right=.995,top=.99,bottom=.01)
    ax.axis('off');ax.set_xlim(-.35,16.1);ax.set_ylim(-.15,5.5)
    def arrow(a,b,col=ink):
        ax.add_patch(FancyArrowPatch(a,b,arrowstyle='-|>',color=col,mutation_scale=11,lw=1.5,shrinkA=4,shrinkB=5))
    def point(a,s,dy=.5):
        ax.scatter(*a,s=45,zorder=3,c=ink)
        words(ax,a[0],a[1]+dy,s,size=10)
    root=(2.3,2.6)
    arrow((.55,2.6),root)
    point((.55,2.6),'$M_{j-1}$',-.54);point(root,'',0)
    words(ax,1.42,3.06,'$(1,1)$',size=9)
    for high,h,xtra in [(True,3.75,1),(False,1.45,-1)]:
        col=teal if high else red
        tip=(3.65,h);arrow(root,tip,col);point(tip,'')
        for z in (-1,1):
            arrow(tip,(4.92,h+.49*z),col)
            words(ax,5.22,h+.49*z,'⋯',grey,13)
        point((5.98,h),'')
        arrow((5.98,h),(7.6,h),col);arrow((7.6,h),(9.35,h),col)
        point((7.6,h),'$Z$' if high else '$W$',.55*xtra)
        point((9.35,h),'$J_j$' if high else '$M_j$',.56*xtra)
        arrow((9.35,h),(14.94,h),col)
        point((14.94,h),'H' if high else 'next link',.56*xtra)
        words(ax,12.12,h+.43*xtra,'$(1-\\sigma,E)$' if high else '$(g_j,1)$',col,10,True)
        words(ax,6.05,h+.62*xtra,'$f\\geq r$' if high else '$f<r$',col,9,True)
    arrow((10.8,2.62),(9.35,1.45),blue)
    point((10.8,2.62),'',0)
    words(ax,11.20,2.65,'O',blue,10,True)
    words(ax,12.49,2.65,'$(g_j-\\sigma,E)$',blue,10)
    words(ax,3.05,5.01,'Division',ink,10,True)
    words(ax,7.66,5.01,'Leaf routes',ink,10,True)
    words(ax,12.70,5.01,'Collected currents',ink,10,True)
    words(ax,8.37,1.88,'$(\\sigma,1-E)$',red,9)
    save(fig,'stage')

if __name__=="__main__":
    devices();cost();transitions();stage()
