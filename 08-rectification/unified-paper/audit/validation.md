# 复核边界与重放记录 · U1.1

## 论文包本身

在解包根目录运行。数字程序只使用 Python 3 标准库。核查环境为 Python 3.13.5、PyMuPDF 1.28.0、Matplotlib 3.10.6、Tectonic 0.17.0 及已备妥的本机 TeX 缓存。请保留断言。`draw.py` 会写入相对目录 `paper` 下的三张图，建议在副本重绘。

~~~text
python -B -S checks/exact.py
python -B checks/paper_check.py
python -B -c "from pathlib import Path; Path('build').mkdir(exist_ok=True)"
python -B checks/draw.py
tectonic --only-cached --keep-logs --outdir build paper/article.tex
python -B checks/paper_check.py build/article.pdf
pdftoppm -png -scale-to 825 build/article.pdf build/up
~~~

前两条命令分别生成数值与 PDF 检查输出。若缺少本地 TeX 缓存，可在有对应依赖的 XeLaTeX 环境从 `paper` 目录编译两次。Tectonic 已实编，替代环境未实测。重编时间、字体、PDF 后端可能改变文件散列及抽取字数。

|检查|重放结果和边界|
|---|---|
|基准八杆|逐段重积分，五个内部点的两次残差均为零。四个比较单元和取等链给出 $S=3$。两端为 $(644,214)$，并联热流 $0,1/2,1,2$ 覆盖阈值。将 12 杆的乘子减一后在 1 号点产生 $(-32,-40)$ 残差。|
|首次触壁计数|从全部二项路径扣去先前每个首次触壁事件及其全部延伸。与 TM1 的逐层递推和镜像计数方法分开实现。$d=201,B=19$ 每树 3557 个分支状态、202 个叶状态。两组见证均落入稿件的有理开区间。此计数只重建合并尺寸和端流，逐杆检查另见下表。|
|停树与代价|$h=11/8,B=1,d=45$ 得 $16/19$，不满足本稿的充分条件。进一步，原表首级从 $J_1$ 到 $H$ 的两种原函数差比都严格超过 $t$，而目标为 $h<t$。对 3 至 12 温区的 30 张表逐列求和核对。该控制只针对固定端点的直接并联。图 3 的全部点核过公式，有理数下界和整数预算输出到文本。未生成极端预算对应的巨图。|
|版面与链接|U1 已逐页检查 14 页渲染。U1.1 重看第 1、4、9、10、14 页。除页脚外，其余 9 页的 144 dpi 渲染像素与 U1 相同，单独放大查看三张矢量图，修改处重看。16 个书签，9 条著录全部引用，正文 11 个编号公式，10 个唯一外部目标，嵌入字体 29 个对象。最终 TeX 日志无未定义引用、漏字及超框警告。系统 Fontconfig 启动时提示缺省配置未找到，已核实实际 PDF 的嵌入字体和渲染。程序验证链接目标与源码一致，不保证远端一直可用。|

## 与公开实现的独立比对

以下命令在 [v1.4.0 命名发布包](https://github.com/lzq49775-lgtm/theory-records/releases/tag/v1.4.0) 的解包根执行，旧材料不在 U1.1 包内。U1 制作阶段对同版本本地副本运行四个程序，逐一核对入口文件与发布 ZIP 相同。发布附件 `theory-records-v1.4.0.zip` 的 SHA-256 为 `bc4ca4b9a90d890115a254a1523c05be954d02af2fe66410117f3c1271a04d8f`。

~~~text
python -B -S 08-rectification/two-materials/checks/replay.py
python -B -S 08-rectification/two-materials/checks/controls.py
python -B -S 08-rectification/odd-bands/checks/stopping.py
python -B -S 08-rectification/odd-bands/checks/overlap.py
~~~

|实际重放|随 U1 沿用的核对结果|
|---|---|
|TM1 replay|162 项精确串联路径比对，逐杆图核验，三带 7928 点 15453 杆、五带 15854 点 30905 杆。增益显示值分别为 2.066854752119 和 3.359539295231，区间用有理数判断。另含图破坏和非法输入对照。|
|TM1 controls|105 组镜像与停树递推比对，180 次直接接线失败检查。两跨度分别在 $(10^{274},10^{275})$ 和 $(10^{549},10^{550})$。|
|r4 stopping|270 组枚举与吸收递推比对。末级直连条件在等号时用单杆，左右邻域一侧双杆可行、另一侧拒绝。r4 参数不用于 U1.1 的两行封闭。|
|r4 overlap|147030 条有理割线，拒绝接缝平移过大的负对照。全称命题来自第 5 节的书面证明。|

## 形式化覆盖

此轮没有新增 Lean 命题，也没有以程序抽查替代一般结论。对下列两份既有 Lean 4.19.0 清洁重编记录，逐模块用先前记录的 SHA-256 和 v1.4.0 命名包中的 Lean 源文件比对。r4 为 41/41，TM1 为 34/34，计数有共享模块。本轮未重编 Lean。公理检查分别覆盖 29 和 22 个指定声明，仅出现 `propext`、`Classical.choice` 和 `Quot.sound`。公理检查不能说明所有书面推导均已形式化。

- [r4 主结论](https://github.com/lzq49775-lgtm/theory-records/blob/347499b15b14dd1dad15261b35f61180f64f5195/08-rectification/odd-bands/lean/OddSharp.lean) 覆盖三行表的一般奇数上确界。[OddOverlap](https://github.com/lzq49775-lgtm/theory-records/blob/347499b15b14dd1dad15261b35f61180f64f5195/08-rectification/odd-bands/lean/OddOverlap.lean) 只查接缝、节省与增量的局部式。
- [TM1 DualSharp](https://github.com/lzq49775-lgtm/theory-records/blob/72baeb98084f04a41f289d63fdb94929bc20a517/08-rectification/two-materials/lean/DualSharp.lean) 的 `witness`、`sharp` 处理奇数两材料实际有限图与受限上确界。`DualMinimum.lean` 处理单行互易。Lean 构造允许两侧分流余量不同，行有公共因子，短接头可用严格混合。其存在性证明没有逐项认证正文所有具体参数与图例。
- 固定表严格间隙的全局拼接、显式奇数分母、近一基准下的两行偶数加强、逐叶参数、杆数与对比度预算、提前停止和算例均按文稿证明或精确证书审查。

如需核查旧证明，可在已配 Lean 4.19.0 和对应已编译 Mathlib 的 v1.4.0 副本执行。两项使用各自脚本的临时输出目录。

~~~text
python -B -S 08-rectification/odd-bands/lean/replay.py --base . --packages .lake/packages --lean lean
python -B -S 08-rectification/two-materials/lean/replay.py --base . --packages .lake/packages --lean lean
~~~

本版未重复收录运行日志。旧版复算所需的研究源码在本次完整发布包内保留，外部编译器、数学库和缓存须另备。
