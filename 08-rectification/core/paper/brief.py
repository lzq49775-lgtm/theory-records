"""Illustrated Chinese reading guide. Requires ReportLab and a Chinese font.

On Windows the default is Microsoft YaHei. Override ZH_REGULAR and ZH_BOLD
with paths to suitable embeddable CJK TrueType fonts when needed.
"""
import os
from pathlib import Path
from reportlab.lib.pagesizes import A4
from reportlab.lib.colors import HexColor
from reportlab.pdfgen import canvas
from reportlab.pdfbase import pdfmetrics as fm
from reportlab.pdfbase.ttfonts import TTFont
from figures import HERE, NAVY, TEAL, GOLD, GRAY, LIGHT, WHITE, path, label, bridge
from structure import oneunit, curveplot
from count import draw
from stair import plot
from profiles import profile

ROOT=HERE.parent
TARGET=ROOT/"output"/"pdf"/"reading-guide-zh.pdf"
TARGET.parent.mkdir(exist_ok=True,parents=True)
FONT=Path(os.environ.get("WINDIR","C:/Windows"))/"Fonts"
REG="CJK"
BOLD="CJKB"
fm.registerFont(TTFont(REG,os.environ.get("ZH_REGULAR",str(FONT/"msyh.ttc"))))
fm.registerFont(TTFont(BOLD,os.environ.get("ZH_BOLD",str(FONT/"msyhbd.ttc"))))
W,H=A4
L=46.5
R=W-L
C=W/2
BOX="#EAF5F3"
INK="#1D3348"
SOFT="#566A7B"
MIST="#EFF3F6"
COPPER="#A54C22"
c=canvas.Canvas(str(TARGET),pagesize=A4,invariant=1)
c.setTitle("被动热整流的拓扑增益与最少杆数")
c.setAuthor("热传导理论研究稿")
c.setSubject("六页中文导读与复现索引")
c.setPageCompression(1)
def txt(x,t,s,size=11,color=INK,font=REG,at="left",limit=None):
    width=fm.stringWidth(s,font,size)
    if font in (REG,BOLD):
        bad={a for a in s if ord(a) not in fm.getFont(font).face.charToGlyph}
        if bad:
            raise ValueError(str(bad))
    if limit and width>limit+.01:
        print("width",round(width-limit,2),s)
    a=x-width if at=="right" else x-width/2 if at=="center" else x
    if a<L-2 or a+width>R+2:
        print("margin",a,a+width,s)
    label(c,x,H-t,s,size,color,font,at)
    return width

def line(t,x=L,r=R,clr=LIGHT,wd=.6):
    path(c,[(x,H-t),(r,H-t)],clr,wd)

def fill(x,t,w,h,color):
    c.setFillColor(HexColor(color))
    c.rect(x,H-t-h,w,h,stroke=0,fill=1)

def head(i,kicker,title,subtitle):
    c.setLineCap(1)
    c.setLineJoin(1)
    key=f"part{i}"
    c.bookmarkPage(key)
    c.addOutlineEntry(title,key)
    txt(L,36,"能动理论研究    /    被动热整流",9,TEAL,BOLD)
    txt(R,36,f"中文导读     {i:02d}   /   06",9,SOFT,REG,"right")
    line(48,clr=TEAL,wd=1.1)
    txt(L,77,kicker,10.5,TEAL,BOLD)
    txt(L-1,115,title,23,NAVY,BOLD)
    txt(L,142,subtitle,11,SOFT)
    line(791)
    txt(L,810,"傅里叶热传导     /     理论研究稿     /     2026 年 12 月",8.5,SOFT)
    txt(R,810,f"{i:02d}",10,TEAL,BOLD,"right")

def section(t,name,right=""):
    txt(L,t,name,14,NAVY,BOLD)
    if right:
        txt(R,t-1,right,9,TEAL,REG,"right")

def para(t,*rows,size=11.1,lead=19,x=L,clr=INK,width=R-L):
    for i,s in enumerate(rows):
        txt(x,t+i*lead,s,size,clr,REG,limit=width)

def band(t,top,text,h=66):
    fill(L,t,R-L,h,BOX)
    fill(L,t,2.8,h,TEAL)
    txt(L+14,t+24,top,12.5,TEAL,BOLD,limit=R-L-24)
    txt(L+14,t+46,text,10.6,INK,REG,limit=R-L-24)

def link(x,t,s,url,size=10.1):
    wd=txt(x,t,s,size,TEAL)
    c.linkURL(url,(x,H-t-3,x+wd,H-t+size+2),relative=0,thickness=0)

def page_one():
    head(1,"主结论   /   网络结构的作用","同样的材料，换一种接法能提高多少？",
         "把冷热端互换，求两次稳态热流绝对值中较大者与较小者之比。比值越大，整流越强。")
    section(184,"先求出串并联网络的最优值","正文第 1–5 节")
    para(210,
         "给定一组材料，把温度范围划成 m 段。每种材料在各段内的导热率均为正常数。",
         "一根杆使用一种材料，截面积与长度之比可以任取正值，冷热端互换时保持不变。",
         "记 S 为任意串并联网络的最优整流比，G 为所有有限接法的整流比上确界。")
    fill(L,271,R-L,94,BOX)
    txt(C,303,"m 为偶数时，跨材料表的 G / S 上确界恰好等于 m − 1",15.2,TEAL,BOLD,"center")
    txt(C,330,"2 段最多 1 倍          4 段最多 3 倍          6 段最多 5 倍",12.4,NAVY,BOLD,"center")
    txt(C,351,"先用同一张材料表比较两类接法，再对材料表取上确界。",9.8,SOFT,REG,"center")
    section(401,"怎样逼近这个上界？","正文第 6–8 节")
    para(428,
         "选两种材料和等宽的温区，在主路旁接入成对的支路。每对支路保留主路的正反向热流，",
         "同时增加较多的正向热流和很少的反向热流。固定温区数，让下图的 t 增大即可逼近上界。")
    txt(L,477,"单元内的热流分配",10,TEAL,BOLD)
    txt(L+257,477,"实际构造的整流比除以 S",10,TEAL,BOLD)
    oneunit(c,L+2,H-640,1.03)
    curveplot(c,L+247,H-640,1.04)
    para(668,
         "图中 t 是该构造的 S。取 t = 10,000，四温区网络达到 2.99441 倍，六温区达到",
         "4.98266 倍。每个圆点都由逐杆积分和节点热平衡复算。",size=10.6,clr=SOFT,lead=17.5)
    band(710,"结论适用于温区数给定、材料对比度不限的模型",
         "逼近极限需要很大的导热率跨度。奇数 m 的通用上界为 m，三温区的最佳常数仍待确定。",64)
    c.showPage()

def page_two():
    head(2,"最少杆数   /   一个可以手算的例子","六根杆达到最优，五根最多能做到多少？",
         "对任意 m ≥ 2，至多 2m − 2 根杆串联就能达到 S。有些材料表少一根也不行。")
    section(184,"两种材料，四个温区","正文第 9–13 节")
    para(209,"冷端温度取 0，热端取 9。四个温区宽度依次为 6、1、1、1。两行导热率分别为")
    txt(C,237,"U = (1, 1/4, 4, 1/4)                   V = (1, 4, 1/4, 4)",13.8,TEAL,BOLD,"center")
    draw(c,L+3,H-405,1.08)
    para(421,
         "左图给出导热率，纵轴采用对数刻度。右图的 u、v 是同一节点在正反两次实验中的温度。",
         "沿折线依次用 U、V、U、V、U、V，取各杆面积与长度之比为 4、4、4/7、2/3、2/3、2/3。",
         "中间深蓝段两种材料均可用，这里将它并入第三根 U 杆。",size=10.5,lead=17.8,clr=SOFT)
    line(479)
    for j,(upper,cap) in enumerate([("8/3","六根串联达到全局最优"),("≤ 128/53","五根以内任意接法"),("≥ 9.43%","少一根的相对损失")]):
        x=L+(j+.5)*(R-L)/3
        txt(x,516,upper,20,TEAL if j!=1 else COPPER,BOLD,"center")
        txt(x,540,cap,10.2,INK,REG,"center")
    line(561)
    section(595,"任意改接也补不回来","Lean 定理  Bands.five_rods")
    para(622,
         "两条导热率曲线逐点取大的积分为 18，逐点取小的积分为 27/4。两者相除给出",
         "全局上界 8/3。上面的六根杆逐根都能传递正向 8/3、反向 1 的热流，因此达到上界。",
         "若只用五根，沿温度变化跨过某些温区时必有额外损失。把每根杆的非负损失用节点",
         "热平衡加总，得到更小的上界 (8/3) × 18 / (18 + 15/8) = 128/53。")
    band(710,"相对损失至少为 5/53",
         "128/53 是五根以内的已证上界。五根杆的精确最优值仍待确定。",64)
    c.showPage()


def page_budget():
    head(3,"杆数与性能   /   固定导热率对比度","少用一半的杆，整流比至少损失两成",
         "换一组容易复制的材料。两种材料的导热率都只取 1/5、1、5，温区数量可以变化。")
    section(182,"能达到原性能的 95% 吗？","正文第 12 节，定理 5")
    para(209,
         "第一段温区宽 3n，两种材料的导热率都为 1。后面 n 段各宽 1，材料 U 依次取 1/5、5、",
         "1/5、5，材料 V 与它交替取相反的高低值。2n 根串联就能达到全局最优整流比 5/2。",
         "若少 k 根，且 0 ≤ k ≤ n，任意接法都不能超过 10n / (4n + k)。所以只用 n 根时，",
         "整流比最多为 2。要达到最优值的 95%，至少要保留原杆数的 17/19，根数向上取整。")
    section(314,"为什么多一根杆有时没有收益？","图中 n = 10，横轴为可用杆数")
    txt(L,342,"整流比",10,INK,BOLD)
    txt(L+96,342,"●  串并联可达最优值",10,TEAL,BOLD)
    txt(L+251,342,"○  任意接法的已证上界",10,COPPER,BOLD)
    plot(c,L+1,H-512,1.095)
    para(534,
        "虚线标出 5/2 的 95%，即 2.375。任意接法至少需要 18 根。串并联在 18 根和 19 根时",
        "都只能达到 2.35，因此必须用满 20 根。折线连接的是整数点。",size=10.45,clr=SOFT,lead=17.8)
    line(570)
    section(603,"相邻两个预算共用一条最优串联链","Lean 定理  Bands.plateau")
    para(630,
        "当 k 是不超过 n 的非负偶数时，给 2n − k 根或再多给一根，串并联最优值都等于",
        "5/2 − 3k / (4n)。证明先数出两种材料各至少要用几根，再逐根构造出达到上界的链。",
        "例如 n 为偶数且只用 n 根时，串并联最优值为 7/4，任意接法的最优值介于 7/4 和 2 之间。")
    band(703,"用五个温区复算这一规律",
         "运行 python short.py --n 4 --rods 5 可查看最优串联链的每个节点温度、材料和几何系数。",68)
    c.showPage()


def page_exact():
    head(4,"全局最优   /   平滑导热率也能精确求解","允许任意接法，每多一根杆能提高多少？",
         "换一组材料。低温区宽 23n，两种材料的导热率都为 1。外侧有 n 段，每段交替指定高、低值。")
    section(181,"同一套杆件，可以用两组不同的材料","正文第 12 节，定理 6")
    txt(L+2,208,"分段常数 · 每段宽 3",10.6,TEAL,BOLD)
    txt(L+258,208,"连续可微 · 每段宽 1",10.6,TEAL,BOLD)
    profile(c,L+3,H-369,1.08)
    para(392,
        "横轴是超过低温区上限的温差，纵轴是导热率。左图高、低值为 3 和 1/3。右图低值为 1，",
        "高值随段内温度 t 从 1 升到 16 再降至 1，函数为 1 + 240t²(1 − t)²。两图中，每一段",
        "低导热率的积分都为 1，高导热率的积分都为 9。图中 n = 4。",size=10.65,lead=17.5,clr=SOFT)
    line(453)
    section(486,"每个杆数上限都有精确答案","任意接法与最优串联链相等")
    para(512,
        "最多用 p 根杆。令 j 为 p 除以 2 向下取整与 n 的较小值，s 为 (n − p) 除以 2 向上取整，",
        "负数按 0 计。两组材料都能用相同的材料顺序和几何系数达到下式。",size=10.8)
    fill(L,546,R-L,44,BOX)
    txt(C,574,"最优整流比  =  1 + j / (3n + s)",16,TEAL,BOLD,"center")
    para(615,
        "取 n = 4 时，四根和五根的最优值均为 7/6，六根和七根为 5/4，八根为 4/3。",
        "在平滑材料中，四根串联取 V、U、V、U，几何系数为 1、1、1、1/93。最后一根的正向",
        "热流为 (112 − 7/2) / 93 = 7/6，反向为 93 / 93 = 1。任意桥接也不能超过这个比值。",size=10.7,lead=18)
    band(694,"这一组材料把杆数减半，精确损失 12.5%（n 为偶数）",
         "用 python curve.py --n 4 --smooth --curve 可复核各个杆数对应的最优值。",76)
    c.showPage()


def page_three():
    head(5,"固定材料   /   收紧文献中的数值上界","同一组基准，最优整流比还剩多大范围？",
         "两种温区划分共用三行导热率  A = (1, 1, 1)，B = (1, 64, 1)，C = (1, 64, 64)。")
    section(182,"与 Lv 预印本附录 C 的两个证书比较","正文第 18–20 节")
    cols=[L+5,L+91,L+183,L+257,R-2]
    fill(L,200,R-L,28,MIST)
    for j,s in enumerate(["温区宽度","原上界约值","最优 S","新证得的 G 区间","上界降幅"]):
        txt(cols[j],219,s,9.7,GRAY,BOLD,"right" if j==4 else "left")
    for i,row in enumerate([["16，1，4","6.494861","4","(4.5061974, 4.512316]","30.52%"],
                            ["1，1，1","2.290317","43/22","(1.9608977, 1.9612224]","14.37%"]]):
        for j,s in enumerate(row):
            txt(cols[j],249+33*i,s,10.5,TEAL if j>=3 else INK,BOLD if j>=3 else REG,"right" if j==4 else "left")
        line(261+33*i)
    para(315,
        "降幅按原文给出的精确分数计算。G 是有限网络的上确界。理想接触的三维连续体",
        "也可得到相同区间，所需的弱形式与细杆极限推导见正文第 22–24 节。",size=10.4,clr=SOFT,lead=17)
    section(370,"上下界分别怎么证明？")
    para(397,
        "每组下界各用一个 428 节点、852 根杆的网络作证，逐杆检验两次实验共用的几何系数。",
        "上界用两个分片三次函数控制所有接法。将温度平面划成三角形后，分别做 167,094 次",
        "和 144,990 次整数矩阵检查。区间宽度除以下端，分别小于 0.1358% 和 0.0166%。")
    line(459)
    section(494,"更小的装置能否稳定超过串并联？","正文第 21 节")
    bridge(c,L+2,H-647,1.0)
    txt(L+112,662,"三种材料组成的五节点六杆桥",9.8,SOFT,REG,"center")
    para(526,
        "把第一组材料的跳变平滑为连续可微的过渡，",
        "允许导热率逐点偏差和各杆几何系数偏差均达",
        "±1%，正反两次实验使用同一个装置。",
        "该六杆桥的整流比仍大于 4.1559。任何串并联",
        "方案以及只用其中两种材料的任意网络，整流比",
        "都不超过 404/99，约为 4.08081。",size=10.65,x=L+239,lead=20,width=R-L-239)
    band(703,"这组对照只检验模型内的误差",
         "平滑过渡后的结果与上表的分段常数基准分开计算。模型未计入对流、辐射或实验噪声。",68)
    c.showPage()

def page_four():
    head(6,"复核路径   /   阅读和运行","哪些结论有 Lean 证明？",
         "图模型的关键定理可以重放。证明范围以每个声明中的假设和结论为准。")
    section(182,"按问题查找证明","正文第 25 节")
    for i,(file,name,desc) in enumerate([
        ("Sharp.lean","Bands.sharp_even","偶数温区的最优倍数"),
        ("RodSharp.lean","Bands.sharp_rods","统一杆数上界及其必要性"),
        ("HalfBudget.lean","Bands.Pattern.missing","杆数不足时的严格损失"),
        ("AllBudgets.lean","Bands.Alternating.all_budgets","全部杆数的精确解"),
        ("SmoothCurve.lean","Bands.Quintic.exact_curve","平滑材料最优曲线"),
        ("Conductivity.lean","Bands.Quintic.certified","导热率范围和连续可微性"),
        ("Results.lean","benchmark_critical / equal","两组数值区间"),
        ("Robust.lean","Smooth.robust","平滑六杆桥的误差界")]):
        t=209+23*i
        txt(L,t,desc,10.6)
        txt(L+175,t,file,10,SOFT,"Helvetica")
        txt(L+283,t,name,10,TEAL,"Courier")
        line(t+9)
    section(403,"运行复现包","完整命令及依赖见 README.md")
    para(430,"解压后进入 DiodeBounds 目录。前三行只需 Python 3.10 或更高版本，采用整数或分数。",size=10.6)
    for i,(cmd,cap) in enumerate([
        ("python curve.py --smooth --curve","查看平滑材料的全局最优值"),
        ("python series.py examples/alternating.json","复算六杆方案和节点温度"),
        ("python check.py","复核证书、重建网络并运行全部测试"),
        ("python replay.py --core","重放结构定理和误差证明"),
        ("python replay.py","重放所有模块并检查公理依赖")]):
        t=459+23*i
        txt(L,t,cmd,9.55,TEAL,"Courier")
        txt(L+283,t,cap,10.45,INK)
    para(572,"后两行需要 Lean 4.19.0 和同版本的 mathlib 缓存。完整复核会花较长时间。",size=10.2,clr=SOFT)
    line(589)
    section(621,"研究边界与文献归属")
    para(648,
        "Lv 给出了与几何无关的积分上界、特定条件下的双层最优性，以及这里沿用的双温度",
        "矩阵检验。本文考察固定材料表时改变连接方式的收益、最少杆数和两个基准的更紧区间。",
        "Lean 从杆的积分定律与热平衡出发。连续体极限、第 21 节误差算例的积分解释、文献优先权",
        "及工程实现均需独立审阅。研究稿尚未同行评议。",size=10.75,lead=18.8)
    link(L,742,"Lv（2026），Research Square 预印本 v1，附录 C   ↗","https://doi.org/10.21203/rs.3.rs-11058050/v1")
    link(L,764,"Shih 等（2015），双段热整流器的最大整流比   ↗","https://doi.org/10.1038/srep12677")
    c.showPage()

if __name__=="__main__":
    for page in [page_one,page_two,page_budget,page_exact,page_three,page_four]:
        page()
    c.save()
    print(TARGET)

