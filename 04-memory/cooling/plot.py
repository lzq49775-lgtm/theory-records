"""Regenerate the illustration from the equations in Cooling.tex."""
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from cooling import design
import csv

here = Path(__file__).resolve().parent
vals = design(4, 1, 16)
p, t, m, u, w = (float(vals[k]) for k in ('p', 't', 'margin', 'u', 'w'))
A = [(0.,.25-u),(1-u,1.)]
B = [(1-w-.25,1-w)]
def bath(x, segments):
    return 1-sum(4*np.clip(x-a,0,b-a) for a,b in segments)
def gap(t):
    def modal(rate):
        def integral(parts):
            return sum(4*(np.exp(-rate*(1-b))-np.exp(-rate*(1-a)))/rate for a,b in parts)
        return (integral(A)-integral(B))*np.exp(-rate*t)
    return p*modal(1)+(1-p)*modal(16)
knots = sorted(set(x for pair in A+B for x in pair))
with (here/'program.csv').open('w',newline='',encoding='ascii') as f:
    out=csv.writer(f)
    out.writerow(['forward_time','bath_A','bath_B'])
    for x in knots:
        out.writerow([f'{z:.12f}' for z in (x,bath(x,A),bath(x,B))])
assert abs(gap(0)-m)<1e-14 and abs(gap(t)+m)<1e-14
plt.rcParams.update({'font.family':'DejaVu Sans','font.size':9,'axes.spines.right':False,
    'axes.spines.top':False,'axes.edgecolor':'#91a3ae','axes.linewidth':.7,
    'xtick.color':'#385266','ytick.color':'#385266','axes.labelcolor':'#22364a',
    'pdf.fonttype':42,'pdf.compression':6})
ink, blue, copper = '#17334c','#007870','#b04b21'
fig, (l,r) = plt.subplots(1,2,figsize=(7.35,2.68))
fig.subplots_adjust(left=.074,right=.983,bottom=.205,top=.81,wspace=.35)
for ax, label in [(l,'a   Bath temperatures'),(r,'b   Sample temperature difference')]:
    ax.set_title(label,color=ink,weight='bold',loc='left',fontsize=10,pad=10)
    ax.grid(axis='y',color='#e0e8ec',lw=.6)
    ax.set_axisbelow(True)
    ax.tick_params(length=3)
x=np.array(knots)
l.plot(x,bath(x,A),lw=2.2,color=blue)
l.plot(x,bath(x,B),lw=2.2,color=copper,ls=(0,(4,1.3)))
l.text(.27,.414,'Bath A',color=blue,weight='bold')
l.text(.29,.875,'Bath B',color=copper,weight='bold')
l.set(xlim=(0,1),ylim=(-.04,1.04),xlabel='Time from start of preparation',yticks=[0,.25,.5,.75,1])
x=np.linspace(0,1,901)
r.axhline(0,color='#96a8b1',lw=.8)
r.plot(x,100*gap(x),lw=2.2,color=ink)
r.vlines(t,-100*m,0,color=copper,ls=':',lw=1)
r.scatter([0,t],[100*m,-100*m],s=28,color=[blue,copper],zorder=5,clip_on=False)
r.annotate('+4.544%',(0,100*m),xytext=(8,-5),textcoords='offset points',color=blue,weight='bold')
r.annotate('−4.544%',(t,-100*m),xytext=(21,-7),textcoords='offset points',color=copper,weight='bold')
r.text(t+.023,.53,'Delay 0.2222',color=ink)
r.set(xlim=(0,1),ylim=(-5.75,5.4),xlabel='Time from end of preparation',yticks=[-4,-2,0,2,4])
r.set_ylabel('Gap (% of bath span)',labelpad=3)
fig.savefig(here/'protocol.pdf',metadata={'CreationDate':None,'ModDate':None})
fig.savefig(here/'protocol.png',dpi=190)
