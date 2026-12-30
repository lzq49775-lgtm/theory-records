# 从局部半边际到同一个确定匹配

[主定理 Fixing.signed](FixSigned.lean)给出一个匹配和一个共同的非负删除向量。它允许有符号统计量。对非负统计量，[Fixing.from_six](FixSigned.lean)给出 [《三分之四》式 (B)](../局部取整/三分之四.md) 所需的同时单侧误差界，常数沿用[消边变式](../消边Lean/README.md)的改进。**本包把小型三度子实例可分为六个匹配作为显式图论前提。** 其余部分已从有限有理分数解连接到确定匹配，没有预设半边际分布、局部电路、变量着色或仿射性。

这是存在性证明。Lean 未验证全算法的运行时间、位长或最终运输费用。下面分别说明图论前提、概率模型和计算范围。

## 1　主定理的输入与输出

边标签类型 $E$ 有限，顶点类型 $V$ 可任意大。两者带可判定相等。一个标签指向含 1 至 3 个顶点的非空集合，允许重边。输入边集为 $s\subseteq E$。给定有理数 $x_e\ge0$，每个顶点的入射和至多 1。给定一个有限顶点集，使每条输入边至少含该集合的一个顶点。记该集合大小为 $n$。另给整数 $D\ge2$ 和任意 $r$ 项有理统计量 $w_{je}$。

[Colorable](FixRegular.lean) 要求对每个 $u\subseteq s$，若 $|u|\le D$，且其每个非孤立顶点的度数恰为三，就存在一个从 $E$ 到六色的映射，每色在 $u$ 中的边组成匹配。允许有空色。不同 $u$ 可采用不同着色，图外标签的颜色无关紧要。这里不假设整个输入图可六着色。

记

$$
  L=(3D)^{21D^2},\qquad
  C=rL(DL)^2,\qquad
  A(n,r,D)= C+\frac{6n}{D}+\frac{5r}{2}.
$$

源码中的函数依次为 [radius、charge](FixBridge.lean) 和 [allowance](FixCombined.lean)。在上述前提下，存在一个匹配 $S\subseteq s$ 及对所有统计量固定不变的有理向量 $\delta$，满足

$$
 \delta_e\ge0\quad(e\in s),\qquad
 \sum_{e\in s}\delta_e\le A(n,r,D),
 \qquad
 \frac12\sum_{e\in s}x_e w_{je}-\sum_{e\in S}w_{je}
   =\sum_{e\in s}\delta_e w_{je}\quad(1\le j\le r).
$$

因此若 $0\le w_{je}\le M_j$ 且 $M_j\ge0$，则上式中的差值同时落入 $[0,A(n,r,D)M_j]$。有符号统计量只使用等式。$\delta$ 对给定的一组统计量共同有效，增加或更换统计量时可能改变。该等式不蕴含逐边向量等式 $\mathbf{1}_S=x/2-\delta$。

与底稿常数的比较只需整数幂的单调性。若 $R_0=3D^2+4D$，$J_0=(3D)^{3DR_0+2}$，则 $7D\le R_0$，$L\le DL\le J_0$。于是 $C\le rJ_0^3$，并有
$$
 A(n,r,D)\le r(15D+J_0^3)+\left\lceil30n/D\right\rceil.
$$
这项换算是纸面推论。形式化定理直接使用较小的有理上界 $A(n,r,D)$。

[FixSigned.lean](FixSigned.lean) 可通过下列调用接入上层证明。参数顺序与文件一致。

```lean
import FixSigned

-- Arbitrary signed weights, common deletion vector
-- obtain ⟨S,hS,hm,δ,hδ,hA,heq⟩ := Fixing.signed hs w rows hr hd hcol

-- Nonnegative weights bounded by M
-- exact Fixing.from_six hs w M hw rows hr hd hcol
```

## 2　小分量怎样只剩六色前提

[layered3](FixTight.lean) 按原[消边证明](../消边Lean/PeelBound.lean)保留最后核心的度数证书。先删与高度顶点相接的所有在场边，接着选中心并传播。最终核心满足每个顶点度数至多三。压缩、截断和批次上界均沿用已核验的构造。

[core_half](FixHalf.lean) 在至多 $D$ 条边的剩余集合中按边数归纳，证明任意可行 $z$ 均有精确边际 $z_e/2$ 的有理匹配分布。

1. 若有度一或度二顶点，取其最大权重入射边。使用 [closed_mass](../消边Lean/PeelCore.lean) 得到闭冲突质量至多 2。删除该边，递归构造分布后按空闲概率放回。
2. 否则所有活跃顶点恰有三条入射边。若所有 $z_e\ge1/3$，由容量得每条边都恰为 $1/3$。含空边集的情形也成立。在六个匹配中等概率抽一个，每条边边际均为 $1/6$。
3. 其余情形令 $\mu=\min_e z_e<1/3$，置 $y_e=(z_e-\mu)/(1-3\mu)$。在任意活跃顶点都正好减去 $3\mu$，故 $y$ 可行，且取最小权重的边变成零。删去一条这样的边，递归取得边际 $y/2$ 的分布，再以概率 $3\mu$ 取均匀六色分布、概率 $1-3\mu$ 取该递归分布。所得边际恰为 $z/2$。见 [residual_feas、mix_half](FixRegular.lean)。

这一步只依赖三度性质。边可以含少于三个顶点。外部六色证明需要核对具体超图类别，例如行列二色且每条边混色的实例。颜色的存在本身未在本包证明。

## 3　实际构造局部乘积分布

[partition](FixBlocks.lean) 把核心拆成互不冲突、各含至多 $D$ 条边的块，每块共用一个边标签作为变量，非核心边各取自身。每个变量直接服务至多 $D$ 个输出。

[seed](FixSeed.lean) 把各块的有限匹配分布推送为独立坐标。统一字母表取 $E$ 的有限子集。任何无效输入符号都解码为空集。因此全赋值匹配性在随后改动变量分布时仍成立。它覆盖了初始概率为零的赋值。

[build](FixBuild.lean) 依照 [消边时序](../消边Lean/PeelColor.lean) 逆归纳。对当前边 $e$，已插入边的选择不读取 $e$ 的坐标，这一点由严格递减的时序依赖证明。由此前闭邻界和并集界，空闲概率 $a_e\ge z_e/2$。把尚未使用的坐标改为成功概率 $c_e$ 的硬币，取 $c_e a_e=z_e/2$。若 $a_e=0$ 则可取 $c_e=0$。[独立性](FixIndependent.lean) 和[放回公式](FixToss.lean)证明旧边际不变、新边际精确，同时整个匹配在所有输入上合法。

[Sim.read_bounds](FixBridge.lean) 将递减时刻路径对应到实际成员判定函数。最多 $7D$ 批，每批至多 $3D$ 个时刻。每条输出至多读取 $L$ 个变量，每个变量至多影响 $DL$ 条输出。此处已经把生成器与可达性计数相连。

## 4　适用于任意有限乘积分布的确定化引理

[round_match](FixRound.lean) 可以独立使用。设 $I$ 是有限变量集，字母表有限，每个变量有有理概率向量，使用乘积分布。输出是从所有赋值到匹配的映射。对于边 $e\in s$，成员判定只读 $R_e\subseteq I$，满足 $|R_e|\le R$。任一变量被至多 $T$ 个这样的集合读取，且 $RT>0$。有 $r$ 个非负统计量，其中第 $j$ 项每边至多为 $M_j$。则存在一个确定匹配，各项相对原期望的损失同时落在

$$
 [0,\ rRT^2 M_j].
$$

若输入没有任何实际依赖，可直接取 $R=T=1$ 作为有效上界。输出可在某一赋值结果上删边，允许这一操作的依据是匹配对取子集封闭。

| 证明步骤 | 关键核验 |
|---|---|
| [局部期望](FixProduct.lean) | 用两个独立赋值交换读取集合内的坐标，证明该集合上的分布相同就有相同的输出期望。 |
| [联合仿射](FixAffine.lean) | 若同一颜色在每个 $R_e$ 中至多出现一次，同时改变该色全部概率，任一统计量的变化为概率向量变化的线性函数。 |
| [单色消元](FixSupport.lean) | 当前颜色含 $k$ 个变量，每个变量各加一条归一化等式，总计 $k+r$ 行。利用 [basis_compress](../消边Lean/PeelCompress.lean) 消除相关列，至多剩下 $k+r$ 列。每个变量至少保留一列，故至多 $r$ 个变量仍有多个支撑状态。 |
| [逐色冻结](FixPalette.lean) | 两个共同影响某一输出的变量不得同色。贪心至多使用 $RT$ 色，前面已处理的坐标不会改变，最后至多 $rRT$ 个变量未确定。 |
| [共同删除](FixRemainder.lean) | 删去读取任何未确定变量的输出，至多 $rRT^2$ 条。其他输出在最终乘积分布的所有正概率赋值上恒定。选取一个正概率赋值即可得到合法匹配。 |

[remainder](FixRemainder.lean) 对任意有符号统计量均保留精确的共同误差表示。设 $b$ 是压缩后的边集，$a$ 是消边阶段保留的边集，$U\subseteq a$ 是最后删去的输出。$y_e$ 表示逐色调整结束后边 $e$ 的入选概率。于是主定理使用

$$
 \delta_e=\mathbf{1}_{e\in b\setminus a}\frac{z_e}{2}
            +\mathbf{1}_{e\in U}y_e.
$$

[removed_sum 与 removed_bound](FixSigned.lean) 分别验证加权等式和总质量。前一项来自消边阶段的损失 $12n/D+5r$ 再乘 $1/2$。后一项不超过 $|U|\le rL(DL)^2$。两阶段都以同一组统计量为约束，因此统计量有正有负时也不必逐个取绝对值估算。

## 5　与已有工作和底稿的关系

[Harris 第 2 节引理 2.1](https://arxiv.org/pdf/1807.07645#page=7) 已按适当着色并行处理局部变量，控制局部函数之和的期望。[Faour 等](https://arxiv.org/abs/2209.11651) 研究基于两点函数势的局部确定化。[Grandoni、Ravi 和 Singh 第 3 节](https://people.idsia.ch/~grandoni/Pubblicazioni/GRS09esa.pdf#page=8) 已在多目标二分图匹配中使用迭代松弛和分解。这里直接检验多个有理期望逐色精确保留、删除有限个输出后得到同一个非负误差向量的推导。上述查阅不支持对任何单项技术作首创断言。

- [Fixing.from_small](FixCombined.lean) 直接使用上一包的 $7D$ 批消边结构，保留了小分量半边际的外部前提。
- [Fixing.signed 与 Fixing.from_six](FixSigned.lean) 采用带核心度数的加强接口，前者允许有符号统计量，后者专用于单侧界。两者均只留下上文所述的局部六色前提。
- [消边包说明](../消边Lean/README.md) 记录的是第一阶段当时的范围。本包已补足它列出的若干后续步骤，原包未改动。

**计算范围。** 形式化使用有限和、存在性选择和统一字母表。所有概率运算在有理数上完成。直接展开赋值空间和 $E$ 的幂集可能呈指数增长。若另行实现局部高效算法，应只枚举被读取坐标和其有效状态，并在压缩时保持活动状态表的大小可控。本包没有形式化这个复杂度论证，没有验证原稿的运输 LP、容量可行性或费用合并。

## 6　独立重放

在本目录执行

```powershell
python -X utf8 check.py
```

环境为 Python 3.10 以上、Lean 4.19.0、上级仓库已有 Mathlib v4.19.0 依赖缓存。本机默认使用 HeatLean419，也可设环境变量 `LEAN` 指向 Lean 4.19.0 可执行文件的绝对路径。

[check.py](check.py) 只读引用同级[消边包](../消边Lean/README.md)的源码。在本目录下新建一次性构建目录，重编全部依赖和本包源码，逐条追加 `#print axioms`。每次 Lean 调用使用 `-j2 -DwarningAsError=true`。默认同时进行至多两个独立模块的编译，可加 `--jobs 1` 串行运行。加 `--log` 会在全部通过后刷新 [verification.txt](verification.txt)。开发缓存 `tmp/` 与中断重放留下的 `rebuild-*/` 均在本目录的 Git 忽略列表中。正式重放始终使用全新临时目录，不读取已有构建产物。

日志记录审计指令追加前每个文件与脚本的 SHA-256，检查全部命名定理的公理只来自 `propext`、`Classical.choice`、`Quot.sound`。本次重放通过 169 条定理，包括本包 17 份源码、74 条定理及前一包 14 份源码、95 条定理。

对照底稿的 SHA-256 为 `8b2306d84c0e51eb905c808a92e7b3e7ebc52cfcca05c39e59f1c72c94ea5951`。底稿后续编辑不影响本包重放。
