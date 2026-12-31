"""Build the one-page Chinese guide. Text here is the editable source.
Set JOURNAL_FONT to a local regular Noto Sans SC TTF when needed.
"""
import os
from pathlib import Path
import pymupdf as pdf
root=Path(__file__).resolve().parents[1]
src=Path(os.environ.get("JOURNAL_FONT",Path(os.environ.get("WINDIR","."))/"Fonts"/"Noto Sans SC.ttf"))
if not src.exists():raise SystemExit("Set JOURNAL_FONT to a regular Noto Sans SC TTF.")
font=pdf.Font(fontfile=str(src))
doc=pdf.open()
page=doc.new_page(width=595.2756,height=841.8898)
page.insert_font(fontname='guide',fontfile=str(src))
def rgb(h):return tuple(x/255 for x in bytes.fromhex(h))
navy=rgb("132F43");green=rgb("00695F");grey=rgb("455C68")
tint=rgb("E9F4F2")
def text(x,y,s,size=10.1,c=navy):
    assert x+font.text_length(s,fontsize=size)<559, s
    assert all(font.has_glyph(ord(u)) for u in s)
    page.insert_text((x,y),s,fontname="guide",fontsize=size,color=c)
def rule(y):page.draw_line((42,y),(553,y),color=rgb("9FB4BB"),width=.55)
def lines(y,*args):
    for s in args:
        text(42,y,s);y+=16
text(42,43,'热传导研究   /   第 08 章                                       J1.1     期刊论文候选稿    ·    中文导读',10,green)
rule(54)
text(42,88,'同一组材料，改变接线能提高多少热整流比？',20)
text(42,111,'Thermal rectification beyond series and parallel',11.5,grey)
lines(137,'比较量  g  是有限网络的整流比除以同一材料库上任意有限串并联网络的上确界 S。整流比取两次',
      '对换端温后较大热流与较小热流之比。各杆的材料和截面积与长度之比保持不变。见第 2 至 4 页。')
text(42,185,'01    上确界与最低材料种数     /     定理 1，第 3、12 至 17 页，附录 B',12.1,green)
lines(207,'对 m 个公共温区的正阶梯表，先固定表分别优化网络与串并联，再跨表取比值的上确界。结果为',
      '不超过 m 的最大奇数。m 至少为 3 时，任一固定正表均有严格间隙，逼近只需且至少需两种材料。',
      '构造可令 S 从上方趋于 1。每个实例有限，截断树须检查实际分流。材料跨度与杆数可能很大。')
text(42,272,'02    小型设计及保守下界     /     定理 2、3，第 5 至 11 页，附录 A',12.1,green)
page.draw_rect((42,284,553,307),color=None,fill=tint)
xs=[51,129,197,269,344,422,497]
for i,row in enumerate([
    ['温区 / 杆数','标称跨度','标称 S','标称 g','仅误差','仅过渡','两者同时'],
    ['3 / 9','64','10255/2063','1.3337','1.029','1.261','1.009'],
    ['3 / 9','62','9625/1937','1.3291','1.025','1.260','1.006'],
    ['4 / 12','2048','16','2.0112','1.323','1.592','1.092'],
    ['4 / 12','2000','18','2.0276','1.341','1.684','1.153']]):
    for x,item in zip(xs,row): text(x,300+i*21,item,9.3,green if i==0 or (i in (2,4) and x==497) else navy)
rule(395)
lines(415,'后四列均为 g 的严格下界。每个设计分别使用三种或四种材料。跨度取全库最大与最小导热率之比。',
      '每杆截面积与长度之比可变 ±5%，各平台导热率及各带宽可变 ±1%，可同时发生。每个内分界两侧',
      '标称半宽各为 1/2000（三带）或 1/5000（四带），随带宽缩放。任意连续无过冲连接下重算 S 上界。',
      '标称 62、2000 两行在联合误差下实际材料跨度仍小于 64、2048，实际几何系数跨度小于 15、24。',
      '只有 2048 这一行属于所列十二杆族。九杆族趋于 2，十二杆族趋于 3，后者的 S 同时增长。')
text(42,517,'03    连续化能保留什么     /     引理 2、3，第 8 至 10、18、21 页',12.1,green)
lines(539,'新证据按杆积分、串链取界并枚举割，用比较路径约束全部串并联。平台误差可使窗口两侧同向偏高。',
      '固定阶梯表令窗口收窄，S 和任一给定有限图的整流比分别收敛。跨不同材料库，允许跨度和斜率',
      '增长时，两条正光滑且乘积恒定的材料曲线也能给出任意大增益。未证明任意图最优值与极限可交换。')
text(42,606,'04    证据边界与版本     /     第 19、23 至 24 页及 REPRODUCE.md',12.1,green)
lines(628,'J1.1 整合已公开 U1.1 的锐值与 FC1 的小网络，新增连续过渡、联合误差保证与光滑推论。早期公开',
      '日期及权利不变。Lean 重放覆盖先前上界和相关构造。精细间隙、连续化与误差定理以书面证明为准。',
      '有理数程序复算全部杆和割。独立检查见 checks/crosscheck.py。原始分数和路径见 evidence 目录。',
      '理想稳态模型未含接触热阻、滞回、散热或有用功率下限。未证明有限跨度最优或最少杆数，亦无',
      '工程实测或节能率推论。Lv 附录 C 已有双温场联合检验，本文研究同表全串并联对照下的有限图。')
rule(725)
text(42,749,'推荐入口    paper/article.pdf     ·     图与表  第 5、7、9、10 页     ·     首发记录与许可  NOTICE.md',9.8,grey)
text(42,775,'AI 辅助研究、编程与写作     /     未经同行评议     /     维护账号 lzq49775-lgtm 不代表论文署名',9.7,green)
doc.set_metadata({'title':'同表热整流的锐值与有限设计  |  J1.1 中文导读'})
doc.subset_fonts()
doc.save(str(root/'guide.pdf'),garbage=4,deflate=True,no_new_id=True)

