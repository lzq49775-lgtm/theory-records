"""Draw network and exact-solve samples. The line segments are for display."""
import matplotlib as mpl
mpl.use("Agg")
from matplotlib import pyplot as plt
from matplotlib import font_manager as fm
from pathlib import Path
from fractions import Fraction as Q
from bridge import BASE, EDGES, ACTIVE, weights, direct
from ladder import ladder,bound
import csv

HERE=Path(__file__).resolve().parent
font=next((name for name in ['Microsoft YaHei','Noto Sans CJK SC','SimHei','Source Han Sans CN'] if any(f.name==name for f in fm.fontManager.ttflist)),None)
if not font:raise RuntimeError('Install a Chinese sans-serif font first')
ink='#122d42'
teal='#00766f'
orange='#a1441e'
purple='#5c50a3'
slate='#445c70'
mpl.rcParams.update({'font.family':font,'axes.unicode_minus':False,'text.color':ink,'axes.labelcolor':ink,'xtick.color':slate,'ytick.color':slate,'font.size':12})
fig=plt.figure(figsize=(14,6.75),facecolor='#ffffff')
fig.text(.047,.90,'材料参数变化时，六杆桥能否保持优势？',fontsize=23,weight='bold')
fig.text(.047,.84,'每个工况均与相同材料表下重新优化的串并联网络比较。整流比越高越好。',color=slate,fontsize=13)
l=fig.add_axes([.045,.22,.39,.49])
l.axis('off'); l.set_xlim(-.4,4.4);l.set_ylim(-.37,2.6)
fig.text(.047,.738,'A    六杆桥的连接与名义几何系数',weight='bold',fontsize=14)
pts=[(0,1),(1.68,2.02),(1.68,0),(2.83,2.02),(4,1)]
off=[(-.03,.21),(0,.24),(.09,.23),(.02,0),(-.1,-.18),(.1,-.2)]
for ((i,j,m),v,(dx,dy)) in zip(EDGES,BASE,off):
    x,y=pts[i];u,w=pts[j]; c={'A':slate,'B':orange,'C':teal}[m]
    l.plot([x,u],[y,w],color=c,lw=3.3)
    l.text((x+u)/2+dx,(y+w)/2+dy,m+' · '+str(v),color=c,ha='center',va='center',fontsize=12,weight='bold',
           bbox=dict(fc='white',ec='none',pad=2))
for i,(x,y) in enumerate(pts):
    l.scatter(x,y,s=680,facecolor=ink if i in (0,4) else '#ffffff',edgecolor=ink,lw=1.6,zorder=5)
    l.text(x,y,str(i),weight='bold',color='white' if i in (0,4) else ink,ha='center',va='center',zorder=6)
fig.text(.05,.163,'节点 0 与 4 对调冷热端，内部节点满足热平衡。',color=slate,fontsize=11)
fig.text(.05,.105,'杆上标注材料和截面积与长度之比。',color=slate,fontsize=11)
fig.text(.49,.738,'B    相对最佳串并联的整流比增幅（%）',weight='bold',fontsize=14)
F,network=ladder()
rows=[]
for i in range(51):
    q=1+Q(i,5000)
    lo,hi=bound(network,q)
    best=(128+q)/(65+q)
    def pct(v):return float(100*(v/best-1))
    rows.append((i/50,pct(F/((lo+hi)/2)),pct(direct(BASE,100*q)),pct(direct(weights(ACTIVE),100*q))))
with (HERE/'figure.csv').open('w',encoding='utf-8',newline='') as f:
    out=csv.writer(f)
    out.writerow(['increase_pct','ladder_adv_pct','nominal_bridge_adv_pct','fixed_corner_adv_pct'])
    out.writerows(rows)
x,a,b,c=zip(*rows)
r=fig.add_axes([.535,.25,.408,.39])
r.spines[['top','right','left','bottom']].set_visible(False)
r.grid(axis='y',color='#dce4e9',lw=.8)
r.set_axisbelow(True)
r.axhline(0,color=ink,lw=1)
r.plot(x,a,color=purple,lw=2.6,label='原 852 杆')
r.plot(x,b,color=teal,lw=2.6,label='六杆名义值')
r.plot(x,c,color=orange,lw=2.6,label='六杆指定角点')
r.axvline(.69112441455,ymax=.39,color=purple,ls=':',lw=1.2)
r.scatter([.69112441455],[0],color=purple,zorder=4,s=30)
r.text(.59,-.057,'0.6911%',color=purple,fontsize=11,ha='center')
r.scatter([1],[c[-1]],s=40,color=orange,zorder=5,clip_on=False)
r.text(.982,c[-1]+.021,'+0.04035%',color=orange,ha='right',fontsize=11,weight='bold')
r.set(xlim=(0,1),ylim=(-.15,.36),yticks=[-.1,0,.1,.2,.3])
r.tick_params(length=0,pad=8,labelsize=11)
r.legend(loc='lower left',bbox_to_anchor=(-.05,.985),ncol=3,frameon=False,fontsize=10.5,columnspacing=1.1,handlelength=1.8)
r.set_xlabel('材料 B 高温段导热率增幅（%）',labelpad=8,fontsize=11.5)
fig.text(.49,.074,'指定角点的几何固定。全域最小值由独立整数证书给出。',color=slate,fontsize=10.5)
fig.savefig(HERE/'六杆桥.png',dpi=128)

