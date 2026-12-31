"""Draw the two actual wiring diagrams from the archived edge lists."""
from pathlib import Path
import json, os
base=Path(__file__).resolve().parents[1]
os.environ["MPLCONFIGDIR"]=str(base/"work"/"mplcache")
import matplotlib
matplotlib.use("Agg")
from matplotlib import pyplot as plt
matplotlib.rcParams.update({"font.size":10,"pdf.fonttype":42,"font.family":"DejaVu Sans"})
cases=json.loads((base/"data"/"devices.json").read_text())
fig,axes=plt.subplots(1,2,figsize=(8.2,3.22))
fig.subplots_adjust(left=.01,right=.99,bottom=.03,top=.91,wspace=.06)
xy=dict(O=(0,2),P=(3.5,4.2),J=(5.5,4.2),H=(7,2),p=(3.5,-.2),j=(1.5,-.2),
        M=(3.5,3.07),m=(3.5,.93),Z=(3.5,2))
ink="#18374E"
colors={'C':'#046A66','D':'#AD4415','A':'#1B5394','B':'#80418D','U':'#1B5394'}
for ax,name,title in zip(axes,['three-64','four-2048'],['a    Three bands, nine rods','b    Four bands, twelve rods']):
    d=cases[name]
    ax.set_xlim(-.45,7.45);ax.set_ylim(-.7,4.85)
    ax.set_title(title,color=ink,weight="bold",loc="left",fontsize=11)
    ax.axis("off")
    for a,b,k,w in d["rods"]:
        x,y=xy[a];u,v=xy[b]
        ax.plot([x,u],[y,v],color=colors[k],linewidth=2.15,
                ls="--" if k in ('D','B') else "-", zorder=1)
        if x==u:
            dx=.36 if y>2 else -.36
            dy=0
        elif y==v:
            dx=0;dy=.25 if y>2 else -.25
        elif x==0:
            dx=-.25 if v>3 else -.32;dy=.29 if v>3 else -.18
        else:
            dx=.25 if y<1 else .32;dy=-.29 if y<1 else .18
        if (a,b)==("m","H"): dx=-.11;dy=.32
        if (a,b)==("O","M"): dx=.11;dy=-.32
        ax.text((x+u)/2+dx,(y+v)/2+dy,k,ha="center",va="center",weight="bold",
                color=colors[k],fontsize=10,zorder=2)
    for k in d["states"]:
        x,y=xy[k];isend=k in ("O","H")
        ax.scatter(x,y,color=ink if isend else "white",s=300,ec=ink,lw=1.25,zorder=3)
        ax.text(x,y,k,ha="center",va="center",color="white" if isend else ink,zorder=4,fontsize=10)
fig.savefig(base/"paper"/"networks.pdf",metadata={"Title":"Wiring and material labels","Author":None,
            "Creator":"draw.py","CreationDate":None})

