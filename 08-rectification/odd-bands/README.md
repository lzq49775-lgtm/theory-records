# 奇数温区锐值与固定材料表的严格间隙

[12 页英文研究稿](paper/odd.pdf) · [TeX 源码](paper/odd.tex) · [一般构造与偶数推论](proof.md) · [主定理 Lean 源码](lean/OddSharp.lean) · [固定表严格间隙](contrast.md) · [公理检查入口](lean/OddAudit.lean) · [权利与署名](../../RIGHTS.md)

固定一张材料表，记任意有限网络的整流比上确界为 $G$，同表串并联最优值为 $S$。在各自表内求 $G/S$，再跨表取上确界。对每个正整数 $m$，结果为

$$
 C_m=\sup_{\rm table}G/S=2\lfloor(m-1)/2\rfloor+1.
$$

模型采用理想接触和稳态傅里叶导热。材料在共同的正宽温区内取有限正常数，每根杆在两次偏置中共用一个正几何乘子。允许有限连通无自环图和重边。构造允许杆数、材料对比度及乘子跨度随精度增长。

## 证明范围

| 内容 | 读者可以检查的证据 |
|---|---|
| 一般奇数下界和全部正温区数的锐值 | [OddSharp.lean](lean/OddSharp.lean) 的 `Diode.Odd.witness` 给出三行材料、等宽温区和任意正误差下的有限图见证。`cap`、`sharp`、`formula` 处理同表与跨表两层上确界，`odd` 和 `five` 给出奇数式和 $C_5=5$。该主结论在上述模型中有完整 Lean 证明 |
| 有限图与既有结果 | [ThreeFinite.lean](../three-bands/review/ThreeFinite.lean) 的 `network_iff`、`rates_eq` 连接原可行集与有限连通无自环图。[统一上界](../core/NetworkLimit.lean)和[偶数构造](../core/Sharp.lean)为先前成果 |
| 精确分母、显式参数和规模 | [本版修订的书面构造](proof.md)给出特定族的分母等式、提前停止和充分规模估计。上述 Lean 存在性证明只需 $1\le S\le t$，没有形式化这些更具体的结论 |
| 固定表严格间隙 | [全称论证](contrast.md)采用条带重叠与整表反向次序。仅 [OddOverlap.lean](lean/OddOverlap.lean) 的 `seam`、`savings`、`update` 形式化了接缝、双向节省及单条带更新。图上求和与全局拼接依赖书面证明 |

记 $p=C_m$，$A_{ij}=\max_b k_{bi}/k_{bj}$，$H=\max_{i,j}\sqrt{A_{ij}A_{ji}}$，$K=\max(2,H)$。固定表的书面上界为 $G/S\le p-(p-1)/(2K)$。故 $m\ge3$ 时每张固定表均有严格间隙。若 $0<\varepsilon<(p-1)/4$ 且 $G/S\ge p-\varepsilon$，则 $H\ge(p-1)/(2\varepsilon)$。固定对比度下的最优值和实际装置性能仍未确定。三行稿公开时留下的最少材料问题见后续[两行补充 TM1](../two-materials/)。

英文稿定理 1 的锐值公式已有完整 Lean 证明。对奇数的形式化见证给出 $1\le S<1+\varepsilon$。严格下端点来自正文的分母论证和 $S=1$ 时 $G=1$ 的结论。附录将中央温区细分，给出 $m=2n+2$、$n\ge1$ 时三行单位带、相邻列不成比例且 $S\downarrow1$ 的逼近族。此偶数加强结论属于书面证明。它和旧版两材料偶数锐值的假设不同。

## 提前停树的适用条件

证明中的 $F,E$ 必须按实际停止后的叶集计算。要用末级补流比大于 1 的充分条件，须有 $F+E<1-2a$。完整树的深度估计不能直接代入截断树。若各级复用同一棵剪枝树，叶深在 1 至 $d$ 之间，且 $z$ 不超过[证明](proof.md)规定的尺度，则在给定节点间用直接并联杆实现末级补流的充要条件为

$$F+\lambda E\le1-2a,\qquad \lambda=\frac{1-z^n+a(t+1)z^n}{t(1-z^n)}.$$

这里 $\lambda$ 为材料 B 的比率。等号时一根 B 杆足够。深度 100、分支次数差首次达 1 就停止的算例中，补流比 $7/8$ 仍高于 $\lambda$，可以用 B 和 C 实现。固定 $h,H_0$ 的吸收边界规则下，$F+E$ 随深度增加趋于 $2/(1+h^{H_0})$。这些结论来自书面证明与有理数核验。固定表七例均有 $F+E\le6/7<127/128=1-2a$。对数对比度的充分代价按文中指定的 $z$ 等号值估计，继续任意减小 $z$ 未必保持该代价。

## 从本版取得全部旧证明

使用 [v1.3.0 发布包](https://github.com/lzq49775-lgtm/theory-records/releases/tag/v1.3.0)中的 `theory-records-v1.3.0.zip`。以下命令均从解压后的仓库根目录执行。Python 3.10 或更新版本，保留断言。先校验原包，再在该独立副本内准备 Lean 4.19.0 和对应 [Mathlib](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b)。已有依赖时可跳过两条 Lake 命令。

~~~sh
python -B verify_manifest.py
lake update
lake exe cache get
python -B -S 08-rectification/odd-bands/lean/replay.py --base . --packages .lake/packages --lean lean
~~~

最后一条须显式传入三项路径。`--lean` 也可使用 4.19.0 可执行文件的绝对路径。脚本在临时目录从源码重编 31 个既有模块和 10 个本次模块。预期为 `axiom checks: 29` 和 `PASS 41 modules`，公理仅见 `propext`、`Classical.choice`、`Quot.sound`。29 项中包括四项旧声明。请勿为清洁复算启用 `--dev`。

**Git 检出**　脚本对带 `.git` 的基线目录要求精确的 [v1.1.0 提交](https://github.com/lzq49775-lgtm/theory-records/tree/583dacc6e8848dacb10fdeb5f1a47c3d7dd364b9/08-rectification)。本版 `core` 与 `three-bands` 目录和该提交逐字节相同。若当前为 v1.3.0 检出，可直接从本版导出旧源码到一个新的空目录，无需切换分支。准备好依赖后执行以下命令。

~~~sh
git archive --format=zip --output=odd-deps.zip v1.3.0 08-rectification/core 08-rectification/three-bands
python -m zipfile -e odd-deps.zip odd-deps
python -B -S 08-rectification/odd-bands/lean/replay.py --base odd-deps --packages .lake/packages --lean lean
~~~

**可选的证明敏感性检查**　在单独的解压副本、空的构建目录中给上述 Lean 重放命令加上 `--dev`，再运行 `python -B -S 08-rectification/odd-bands/lean/negative.py --packages .lake/packages --lean lean`。测试在临时文件中分别修改镜像材料、旁路系数和接缝假设。原件应通过，三种变体应被拒绝。拒绝只反映当前证明对改动的敏感性。

## 有理数复算

~~~sh
python -B -S 08-rectification/odd-bands/checks/stopping.py
python -B -S 08-rectification/odd-bands/checks/replay.py
python -B -S 08-rectification/odd-bands/checks/series.py
python -B -S 08-rectification/odd-bands/checks/overlap.py
python -B -S 08-rectification/odd-bands/checks/even.py
~~~

- [停树边界](checks/stopping.py)比较 270 组叶枚举与吸收递推，核查等号、两侧扰动及低于 B 比率的拒绝例。9,000 层仅核参数界。
- [原算例](checks/replay.py)按深度选参数。深度 171 时有 12,706 个节点、25,417 根杆，$3.101<\mathcal R/S<3.102$。程序以有理数积分、核对两向守恒、连通性及分母，并独立递推端流。
- [同表七个深度](checks/series.py)固定 $z=1/(5\cdot2^{916})$。深度 301 时有 22,846 个节点、45,697 根杆，$3.423<\mathcal R/S<3.424$。这个区间只约束一张具体图，可给出该表 $G/S$ 的下界。导热率跨度在 $10^{553}$ 与 $10^{554}$ 之间。
- [割线检查](checks/overlap.py)核对 147,030 个有理数样本并拒绝一次过大的接缝平移。[分项数表](audit/overlap.txt)便于逐组复算。全称不等式的证明见正文。
- [偶数重建](checks/even.py)对 4、6、8、12 个温区核对两向端流不变、相邻列不成比例及 $S=7/5$。另附[原算例数表](audit/exact.txt)、[固定表扫描](audit/series.txt)与[偶数重建结果](audit/even.txt)。

## 稿件核验

英文稿 *Sharp topology gains in passive thermal rectification* 的式（2）是锐值公式，式（3）是固定表严格间隙。使用 PyMuPDF 时可从仓库根目录运行 `python -B 08-rectification/odd-bands/checks/pdfcheck.py` 核对页数、文字范围、嵌入字体和外链结构。在单独副本中新建空目录 `pdf-build`，用已配好 TeX 资源的 Tectonic 0.17.0 执行 `tectonic --only-cached --outdir pdf-build 08-rectification/odd-bands/paper/odd.tex`。创建时间及字体环境会影响 PDF 字节。

## 来源与引用

[旧版第 08 章](https://github.com/lzq49775-lgtm/theory-records/tree/583dacc6e8848dacb10fdeb5f1a47c3d7dd364b9/08-rectification)给出上界、偶数锐性、三温区分流、镜像与有限化。[v1.2.0](https://github.com/lzq49775-lgtm/theory-records/tree/v1.2.0/08-rectification/odd-bands)已公开一般奇数书面证明和原有限算例。关于几何无关包络、双层、多材料问题及两温度试函数，参见 C. Lv, [Research Square v1，附录 C](https://doi.org/10.21203/rs.3.rs-11058050/v1)，[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)。本补充在有限杆图上按原函数两点差求和。

引用请标明第 08 章、具体声明或书面命题、所用算例、版本和完整提交，并另列所用先例。维护者 [lzq49775-lgtm](https://github.com/lzq49775-lgtm)。新增原创 Python 和 Lean 源码采用 [BSD-3-Clause](../../LICENSES/BSD-3-Clause.txt)，新增原创文字与自制表格采用 [CC BY 4.0](../../LICENSES/CC-BY-4.0.txt)。既有模块保持原条款。研究使用 AI 辅助，未经外部同行评议。
