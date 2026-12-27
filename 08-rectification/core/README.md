# 被动热整流的拓扑增益与最少杆数

换用相同的材料，给一维导热杆增加支路，能比最好的串并联装置强多少？如果只能用有限根杆，又会损失多少？本项目研究稳态傅里叶热传导，包含解析证明、Lean 4 证明、可重算的有理数证书和装置生成器。

- [中文导读，6 页](output/pdf/reading-guide-zh.pdf) 第 1 页给出最优倍数，第 2–4 页对照三组不同的杆数问题，第 5 页给出两个固定基准，第 6 页列出证明入口。
- [英文研究稿，33 页](output/pdf/thermal-rectification.pdf) 的第 2、10、12、18 节分别陈述主要结果，第 25 节列出形式化范围。
- [English reproduction notes](REPRODUCING.md) give the file formats, search commands and verification procedure.

## 研究对象与结论

冷热端互换，记两次稳态端点热流的绝对值为 `f,r>0`。整流比为 `R = max(f,r)/min(f,r)`。一根杆只用一种材料，两次实验共用同一个正几何系数 `w = 截面积/长度`。每次沿杆积分导热率，内部节点满足热平衡。网络有限，允许并联边，几何系数可独立选取。结果未加入固定热流、体积、接触热阻或传热损失等额外设计约束。

对同一张材料表，`S` 是所有两端串并联网络的最优整流比，`G` 是任意有限接法的整流比上确界。表中各材料在共同的 `m` 个温区内分段取正常数。温区数与杆数是两个独立量。

**最佳统一倍数。** 对任何表都有 `G/S ≤ 2 floor((m−1)/2)+1`。偶数 `m ≥ 2` 时，先对同一张表求比，再对材料表取上确界，结果恰为 `m−1`。只用两种材料、等宽温区就能任意逼近它。该构造在 `m=2n` 时让导热率跨度达到 `t^(6(n−1)+1)`，因而不能直接视作可制造装置的增益。一般奇数情形的最佳常数仍待确定。

**杆数上限。** `m ≥ 2` 时，至多 `2m−2` 根串联杆就能达到 `S`。即使只有两种材料且导热率对比度任意接近 1，这个统一杆数也不能再降。下列三组算例的材料不同。

| 模型 | 正文 | 结论 |
| --- | --- | --- |
| 温区宽度 `6,1,1,1`，导热率取 `1,1/4,4` | 第 10–13 节 | 六根串联达到 `8/3`。五根以内任意接法都不超过 `128/53`，相对损失至少 `5/53`。五根的精确最优值尚未确定。 |
| 首段宽 `3n`，其后 `n` 段宽 1，交替取 `1/5,5` | 定理 5 | `2n` 根可达 `5/2`。只有 `n` 根时任意接法至多为 2。要保留 95% 性能，杆数 `p` 必须满足 `19p ≥ 34n`。 |
| 首段宽 `23n`，其后交替高低，两种材料的每段积分分别为 1 和 9 | 定理 6 | 所有杆数上限都有精确解，且串联达到任意接法的最优值。既有阶梯材料，也有导热率在 `[1,16]` 的连续可微材料。 |

定理 6 还适用于更一般的材料。设第一段 `[0,A]` 两材料导热率均为 1，之后有 `n ≥ 1` 段，段内两材料高低关系固定，相邻段交替。每段低值积分为 `l>0`，高值积分为 `l+D`，`D>0`。充分条件为 `A > n(l+5D/2)`。给定正整数杆数上限 `p`，令 `j = min(floor(p/2),n)`，`s = max(0,ceil((n−p)/2))`，则

$$
G_p=S_p=1+\frac{Dj}{A+nl+Ds}.
$$

例如，连续可微算例取 `n=4`，杆数上限为 5。四根串联，材料依次为 `V,U,V,U`，几何系数为 `1,1,1,1/93`，已达到任意接法的上限 `7/6`。六根可达 `5/4`。见英文稿第 19 页。

## 收紧两个文献基准

两组基准都取 `A=(1,1,1)`、`B=(1,64,1)`、`C=(1,64,64)`。原上界取自 [Lv 的 2026 年预印本 v1，附录 C](https://doi.org/10.21203/rs.3.rs-11058050/v1)。文中已有积分上界、特定条件下的双层最优性、材料多样性例子和双温度矩阵检验。本项目沿用其中的矩阵检验构造新的证书。

| 温区宽度 | 原证书给出的上界 | 精确 S | 本项目有限网络 G 的区间 | 上界降幅 |
| --- | --- | --- | --- | --- |
| `16,1,4` | `8093408603/1246125000` | `4` | `4.5061974 < G ≤ 4.512316` | 30.5248% |
| `1,1,1` | `22903144597/9999990000` | `43/22` | `1.9608977 < G ≤ 1.9612224` | 14.3689% |

降幅按原证书的精确分数计算。原文讨论连续体。有限网络的上下界由 Lean 检查，向完美接触三维连续体的推论另见第 22–24 节的书面证明。两组区间都没有断言取到上确界。相对区间宽度按下端点计算，分别小于 0.1358% 和 0.0166%。

## 最快的复算方法

在解压后的 `DiodeBounds` 目录执行。以下命令只需 Python 3.10 或更高版本的标准库。写文件的示例请使用尚不存在的目标名。

```sh
python tools/integrity.py
python curve.py --n 4 --smooth --curve
python curve.py --n 4 --rods 5 --smooth --output smooth.json
python curve.py --check smooth.json
python check.py
```

`check.py` 逐项复算上下界、重建两组 852 杆网络、核对误差算例、运行 44 项测试并重新生成六个大规模 Lean 文件作字节比较。`--record` 会替换包内的参考日志，普通复核无需使用。`tools/integrity.py` 核对随包文件的 SHA-256，适合在重新生成文件前运行。新增的临时输出不影响核对。

### 从自己的材料表生成最优串联链

```sh
python series.py examples/critical.json
python series.py examples/alternating.json --output chain.json
python series.py examples/alternating.json --check chain.json
```

输入文件格式如下。温区从冷到热排列。宽度和导热率必须为正。建议用整数或带引号的十进制数、分数。

```json
{"widths":[6,1,1,1],"laws":{"U":[1,"1/4",4,"1/4"],"V":[1,4,"1/4",4]}}
```

`S` 给出串并联最优值。`points` 中每项为节点或温区交点的两次温度 `[u,v]`。`rods` 每项依次为起点索引、终点索引、材料、几何系数，索引从 0 起。中间交点可以位于一根杆内部。`strips` 给出条带与参照温区，`network_upper` 是任意接法的通用上界，可能比专门优化的三次证书宽。第 9 节的最少杆数算法由 Python 的第二种动态规划方法复核。

### 从分段线性数据检查定理 6

[不等宽温区的材料表](profiles/linear.json)同时给出两种材料在每个网格节点的导热率。`widths` 依次给出小区间宽度。`ends=[1,3,5,7]` 表示第 1、3、5、7 个小区间之后是各温区的右端点。首段宽 24，共同导热率为 2，外侧三段分别宽 1、2、3。在原单位下每段低值积分为 4，高值积分为 8。把导热率一起除以 2 就回到定理 6 的单位首段。脚本按原单位给出截面积与长度之比。

```sh
python integrals.py profiles/linear.json --curve
python integrals.py profiles/linear.json --rods 3 --output linear-chain.json
python integrals.py profiles/linear.json --check linear-chain.json
```

三根杆选 `X,Y,X`，系数为 `1/4,1/4,1/52`，任意接法最优值为 `16/15`。六根杆达到 `6/5`。`integrals.py` 逐段检查正性、高低顺序、积分与首段宽度。遇到不满足充分条件的材料表时会说明原因，此时定理 6 无法给出结论。阶梯表也可使用该程序，将 `interpolation` 设为 `step`，每个小区间填一个导热率。未提供 `ends` 时默认每个小区间自成一个温区。

### 复算其他构造

```sh
python budget.py
python budget.py --n 10 --R 5/2 --c 2 --rods 10
python short.py --n 4 --rods 5
python cascade.py --n 3 --t 10000 --output cascade-demo.json
python cascade.py --check cascade-demo.json
python tools/compare.py
```

`budget.py` 计算缺杆上界。`short.py` 在 `n ≤ 2 floor(p/2) ≤ 2n` 内给出定理 5 的串并联精确解，`global_cap` 仅是任意接法的上界。`curve.py` 用于定理 6。`cascade.py` 的 `n` 是总温区数的一半，其余三个脚本的 `n` 是首段之后的温区数。

## Lean 证明重放

精确版本为 Lean 4.19.0 和 mathlib v4.19.0。包中含 `lean-toolchain`、`lakefile.toml`、`lake-manifest.json`。首次拉取依赖与缓存需要联网。有兼容缓存时可直接指定路径。

```sh
lake exe cache get
python replay.py --core
python replay.py --benchmarks
python replay.py
```

三种重放范围任选一种。`--core` 检查 84 个结构与误差模块。`--benchmarks` 检查含数值证书的 71 个模块。无参数时检查全部 107 个模块，每次从新的 `tmp/lean-*` 目录开始，单进程逐个文件编译，不复用本项目的旧 `.olean`。本机本轮全量重放耗时 2,093.5 秒，约 35 分钟，未计安装和下载时间。大型三次证书编译期间，单个 Lean 进程的驻留内存曾超过 6 GB。已有工具和缓存时也可运行 `python replay.py --lean "完整的 lean 可执行文件路径" --packages "已有的 .lake/packages 路径"`。

| 要检查的断言 | 文件和声明，省略 `Diode.` |
| --- | --- |
| 分段常数表的串联最优性 | [Optimiser.lean](Optimiser.lean) · `Bands.Table.sharp` |
| 任意温区数上界与偶数最优倍数 | [NetworkLimit.lean](NetworkLimit.lean) · `Bands.Table.limit`， [Sharp.lean](Sharp.lean) · `Bands.sharp_even` |
| 统一最少杆数与弱对比度 | [RodSharp.lean](RodSharp.lean) · `Bands.sharp_rods`、`Bands.weak_contrast` |
| 缺杆损失与串并联平台 | [HalfBudget.lean](HalfBudget.lean) · `Bands.Pattern.missing`、`Bands.near_full`， [Plateau.lean](Plateau.lean) · `Bands.plateau` |
| 每个杆数的任意接法精确解 | [AllBudgets.lean](AllBudgets.lean) · `Bands.Alternating.all_budgets` |
| 阶梯与连续可微材料 | [GraphCurve.lean](GraphCurve.lean)、[SmoothCurve.lean](SmoothCurve.lean)、[Conductivity.lean](Conductivity.lean) |
| 两组精确区间 | [Results.lean](Results.lean) · `benchmark_critical`、`benchmark_equal` |
| 六杆桥的误差界 | [Robust.lean](Robust.lean) · `Smooth.robust` |

完整日志见 [evidence/full.txt](evidence/full.txt)，另有 [主审计](evidence/audit.txt)、[杆数审计](evidence/size-audit.txt)和[整条曲线审计](evidence/curve-audit.txt)。本轮 107 个模块均通过。三次审计共检查了 114 项不同声明的公理依赖，其中两项不依赖任何公理。允许的标准公理仅为 `propext`、`Classical.choice`、`Quot.sound`。

## 如何使用这些结果

主线可围绕“固定材料后，允许任意网络比最优串并联结构多获得多少整流”展开。偶数倍数给出理论极限，定理 6 说明平滑材料和有限杆数下何时串联已足够，两组基准则可用于交叉核查。对关注器件设计的读者，还应报告导热率跨度、绝对热流和制造约束。

Lean 从杆的积分定律和可接受的热平衡状态出发。一般图的解存在唯一性、从导热率解释通用积分假设、连续体弱形式和细杆极限均有书面论证。第 12 节的显式连续可微材料在 Lean 中验证了导数和取值界。第 21 节误差算例的点态误差到积分误差这一步保留为书面说明。文献优先权、期刊分区、工程可实现性和审稿结果不在形式化证明范围内。本研究稿未经同行评议。

