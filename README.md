# 热输运、随机热力学与组合优化

**Theory records in thermal transport, stochastic thermodynamics and optimization**

[中英文阅读与复算 · Reading guide](READING.md) · [贡献与公开记录](PRIORITY.md) · [v1.10.0 引用格式](CITATION.cff) · [权利与署名](RIGHTS.md) · [v1.10.0 发布页](https://github.com/lzq49775-lgtm/theory-records/releases/tag/v1.10.0)

This collection publishes research drafts, mathematical arguments, Lean sources and computational certificates. Each chapter states its assumptions, relation to earlier work and verification limits. The collection is maintained by [lzq49775-lgtm](https://github.com/lzq49775-lgtm). The drafts used AI assistance and have not undergone external peer review.

## v1.10.0 新增结果

| 推荐入口 · Start here | 英文论文 · Paper | 中文导读与核验 · Reproduce |
|---|---|---|
| 08　热整流 J1.1 | [Thermal rectification beyond series and parallel](08-rectification/journal/paper/article.pdf) | [一页导读](08-rectification/journal/guide.pdf) · [证书与复算](08-rectification/journal/REPRODUCE.md) |
| 01　运输 J1.1 | [A deterministic approximation below four thirds for pure fixed-charge transportation with source fees](01-transport/journal/paper/PFCT-S.pdf) | [一页导读](01-transport/journal/paper/guide-zh.pdf) · [算法与复算](01-transport/journal/README.md) |
| 02　十八态局部补充 L1 · v1.9.0 | [An 18-state Markov oscillator at a strict local minimum of dissipation cost](02-coherence/local-minimum/paper/main.pdf) | [说明与复算](02-coherence/local-minimum/README.md) · [区间证书](02-coherence/local-minimum/proof/enclosures.json) |

**热整流的新增结论。** 在每个内分界的指定窄窗内允许任意连续无过冲过渡。每根杆截面积与长度之比允许偏离 5% 以内，平台导热率和各温区宽度各允许偏离 1% 以内。以同一实际材料库重新优化串并联分母后，标称跨度 62 和 2000 的两个设计在联合扰动下，增益仍分别严格大于 1.006 和 1.153，实际导热率跨度分别小于 64 和 2048。定理 3 与[有理数证书](08-rectification/journal/evidence/transitions.csv)给出条件和估计。第 8 节另证固定表的窄窗极限及跨材料库的光滑两材料推论。这里研究理想稳态热流比，未测量节能率。

**运输的合稿与补证。** 定理 1 沿用 [S5](01-transport/quantitative-improvement/) 的确定性费用上界 $(4/3-10^{-7})\mathrm{OPT}$。适用完全二分图上的平衡可分流运输，供需为正有理数，每个正单元只付所属行的非负有理固定费。新稿集中给出算法和中间证明，新增[配额计费](01-transport/journal/checks/charges.py)、[联合命中](01-transport/journal/checks/hits.py)、[实物恢复](01-transport/journal/checks/recover.py)和[边界测试](01-transport/journal/checks/boundaries.py)。固定参数下的复杂度保证不代表实际可部署速度。14 条 Lean 声明沿用 S5，覆盖局部和条件结论。

**Reading the two manuscripts.** The heat paper adds continuous transition bounds and a stability argument. The transport paper assembles the earlier S5 guarantee with detailed constructions and new finite checks. The L1 local minimum remains above one. See the [bilingual guide](READING.md) for hypotheses, proof coverage and reproducible commands.

## [v1.9.0](https://github.com/lzq49775-lgtm/theory-records/releases/tag/v1.9.0) 新增结果

**十八态马尔可夫振荡的严格局部极小。** [第 02 章 L1 · 英文稿定理 1](02-coherence/local-minimum/paper/main.pdf)在均匀稳态、双向支持的不可约链中，固定所选振荡模态的衰减率 $r=1$。相干比 $\rho\ge1$ 且允许并列主导时，存在耗散代价 $1.01713290820<Y_*<1.01713290821$ 的严格局部极小点。证明给出的充分半径为 $10^{-40}$，按全部 306 个有向速率的欧氏距离计算。允许全部 123 对缺边一起开启。

**这个值高于 1。** 原问题要求 $Y<1$，最少态数的范围仍为 11 至 19。L1 既未给出满足该条件的十八态例，也未排除其他十八态网络。[复算说明](02-coherence/local-minimum/)区分书面证明、区间证书和有理数检查。

[English paper](02-coherence/local-minimum/paper/main.pdf) · [Interval data](02-coherence/local-minimum/proof/enclosures.json) · [Reproduce the checks](02-coherence/local-minimum/replay.py) · [Scope and sources](02-coherence/local-minimum/NOTICE.md)

## [v1.8.0](https://github.com/lzq49775-lgtm/theory-records/releases/tag/v1.8.0) 新增结果

**纯源端固定费运输的确定性近似保证。** [第 01 章 S5 英文预印稿](01-transport/quantitative-improvement/paper/PFCTS-S5.pdf)的定理 1 给出 $C\le(4/3-10^{-7})\mathrm{OPT}$。模型要求完整二分图、正有理供需精确平衡、允许分流。每个正单元只收一次所属行的非负有理固定费，无按量费用。

[方法与复算](01-transport/quantitative-improvement/)说明如何对中选后撤销的方案计费，并利用五顶点小树的三行两列结构。比较的是理论近似上界与 $4/3$ 的差值。[S4.1](01-transport/strict-improvement/) 的保证差值为 $2^{-166}$。S5 在固定参数下有强多项式算术操作数和多项式位成本，常数极大。未运行定理参数下的完整求解器，不能据此推断实际成本降幅或速度提升。

[参数证书及证明范围](01-transport/quantitative-improvement/Certificate.md) · [14 条辅助 Lean 声明](01-transport/quantitative-improvement/proof/Priced.lean) · [S3 原求解器及其单独保证](01-transport/joint-comparison/)

## [v1.7.0](https://github.com/lzq49775-lgtm/theory-records/releases/tag/v1.7.0) 新增结果

**有限导热率跨度下，改变接法能提高多少整流比？**　[第 08 章 FC1 英文稿](08-rectification/finite-contrast/paper/article.pdf)比较固定杆网与同表任意有限串并联装置的最优整流比。标称跨度 64 的三材料九杆例增益为 $216084809/162018745>4/3$。跨度 2000 的四材料十二杆例增益超过 2.027。

[误差界与复算](08-rectification/finite-contrast/)允许各杆几何系数变化 5%、每项导热率和每个温区宽度变化 1%，两次换向共用变化后的参数，串并联基准随表重新优化。选标称跨度 62 和 2000 时，实际跨度分别低于 64 和 2048，增益仍分别大于 1.025 和 1.341。结论限于理想稳态模型，未证明给定跨度下全局最优，也没有实测性能或节能率结论。

[总体理论 U1.1](08-rectification/unified-paper/paper/article.pdf) · [有限跨度设计与接线](08-rectification/finite-contrast/paper/networks.pdf) · [数据表](08-rectification/finite-contrast/data/summary.csv) · [可复算范围](08-rectification/finite-contrast/audit/validation.md)

## [v1.6.0](https://github.com/lzq49775-lgtm/theory-records/releases/tag/v1.6.0) 新增结果

**按供给行收取固定费的运输问题。** [第 01 章英文预印稿 S4.1](01-transport/strict-improvement/paper/PFCTS-S4.1.pdf)给出确定性近似保证 $C\le(4/3-2^{-166})\mathrm{OPT}$。模型要求完整二分图、正有理供需精确平衡、可分流，每个正单元只付所属行一次非负有理固定费，无按量费用。

[算法与复算](01-transport/strict-improvement/)说明三类候选的费用比较和两阶段删除。固定常数下算术运算次数强多项式、位成本多项式，常数极大。23 条辅助 Lean 声明与有限算例只验证部分步骤。定理规模的完整求解器尚未实现，[旧版 S3 软件](01-transport/joint-comparison/)不适用这一新保证。

## [v1.5.0](https://github.com/lzq49775-lgtm/theory-records/releases/tag/v1.5.0) 新增结果

**十一态中能有几对合格的振荡根？**　[第 02 章补充 S4.1](02-coherence/spectral-conditions/)证明，在均匀稳态、双向支持的不可约链中，满足 $\rho\ge1$ 和 $Y\le1$ 的共轭对至多一对，重根也按重数计。四次矩不等式给出对称部分的谱隙上限和弱主导所需的非正规性下限。另给出严格主导问题的整数跳率归约。门槛 1 的原整数界仍为 11 至 19。证据包括书面推导和可重放的区间证书。

**热整流的同表增益能有多大？**　[第 08 章统一英文稿 U1.1](08-rectification/unified-paper/paper/article.pdf)汇集奇偶两类证明。新增八杆并联漏热阈值、单步停树的直接旁路障碍、首次触壁计数和三幅图。$m\ge3$ 时，跨表上确界是至多为 $m$ 的最大奇数，每张固定正表都与它有严格间隙。[复算与历史版本](08-rectification/unified-paper/)区分已有 Lean 证明、书面推导和有限实例。

## [v1.4.0](https://github.com/lzq49775-lgtm/theory-records/releases/tag/v1.4.0) 新增结果

**热整流最少需要几种材料？**　[两材料补充 TM1](08-rectification/two-materials/)给出答案。对 $m\ge3$ 个温区，两种材料足以逼近跨表锐值 $2\lfloor(m-1)/2\rfloor+1$，单材料始终互易。可同时要求等宽、逐列乘积恒定以及任意给定的 $1<S<1+\delta$。精度改变时可以更换材料表。

[九页英文稿](08-rectification/two-materials/paper/two.pdf) · [中文推导](08-rectification/two-materials/proof.md) · [奇数受限上确界的 Lean 证明](08-rectification/two-materials/lean/DualSharp.lean) · [复算与证据范围](08-rectification/two-materials/) · [逐文件许可](RIGHTS.md)

偶数的同条件加强和精确分母采用书面证明与有理数检查。五温区、30,905 根杆的单图增益在 3.359 与 3.360 之间，所用材料跨度超过 $10^{549}$。固定装置没有取到跨表上确界。

## [v1.3.0](https://github.com/lzq49775-lgtm/theory-records/releases/tag/v1.3.0) 新增结果

- **热整流**　[12 页英文稿](08-rectification/odd-bands/paper/odd.pdf)与[复算入口](08-rectification/odd-bands/)给出全部正温区数的锐值 $C_m=2\lfloor(m-1)/2\rfloor+1$ 的完整 Lean 证明。[固定表严格间隙](08-rectification/odd-bands/contrast.md)由书面论证给出，三个局部式有 Lean 证明。提前停树需按实际叶集核验。五温区固定表的具体图增益约为 3.423497。
- **PFCT-S**　[16 页英文稿](01-transport/joint-comparison/paper/PFCTS.pdf)给出 $4/3+\varepsilon$ 的全局费用估计，算术次数上界为 $g(H)(1+n+m)^{13}$。[求解器、测试与 23 条 Lean 声明](01-transport/joint-comparison/)分别覆盖实现、有限算例和部分代数步骤。参数因子很大。
- **主导振荡**　均匀稳态、双向支持的有限不可约跳跃链中，[十一态谱间隙与 22 态整数例](02-coherence/leading-oscillations/)把相干比门槛 $5/4$、$Y<1$ 时的最少态数限定在 **12 至 22**。下界结合了[英文稿](02-coherence/leading-oscillations/paper/main.pdf)的书面论证、矩阵证书与早期排除结果。原门槛 1 的范围仍为 11 至 19。

[贡献与证据范围](PRIORITY.md) · [逐文件许可](RIGHTS.md) · [校验清单](SHA256SUMS)

## [v1.2.0](https://github.com/lzq49775-lgtm/theory-records/releases/tag/v1.2.0) 新增结果

- **奇数温区的同表拓扑增益**　[书面证明](08-rectification/odd-bands/proof.md)给出一般奇数下界。结合既有上界，对奇数 $m\ge3$ 有 $C_m=m$，其中新覆盖的情形为 $m\ge5$。这是先在同表比较、再跨表取的上确界。[五温区有限算例](08-rectification/odd-bands/)的增益约为 3.101135688852。
- **PFCT-S 联合比较引理**　[联合费用不等式](01-transport/joint-comparison/Transfer.md)适用于允许含环的比较支撑。[枚举与 11 条 Lean 声明](01-transport/joint-comparison/)核对有限实例和部分代数步骤。费用推论有明确前提，该版只给出了条件推论，全局估计见本版新增稿件。
- **十一态链的弱主导条件**　[有序 Schur 行列式判据](02-coherence/ordered-determinant/)给出分段方向下界，能排除旧方法的一项障碍例。该版未改变原门槛下的整数界。

[新增文件与许可](RIGHTS.md) · [贡献记录](PRIORITY.md) · [清单](SHA256SUMS)

## [v1.1.0](https://github.com/lzq49775-lgtm/theory-records/releases/tag/v1.1.0) 新增结果

- **固定费用运输**　[27 页研究稿](01-transport/05_Matching/output/pdf/TieredTransport.pdf)及[六色引理与装填证明](01-transport/05_Matching/六色Lean/)把混色匹配、统计量控制和容量恢复连在一起。完整算法的复杂度与全局估计仍需结合书面证明阅读。
- **振荡模态**　[十一态链的排除证书](02-coherence/核验/ElevenGap/)把任意读数下的相干比门槛降至 1.29。结论要求均匀稳态、双向支持和归一化熵产不超过 1。
- **换热分流**　[串联台数与最优结构](06-heat-split/certificates/取到最优/一般长度/)和[约束冷出口温升的逆流网络](06-heat-split/output/pdf/BranchFrontier.pdf)采用不同的换热模型。后者还给出了[初始直线段消失的临界值](06-heat-split/certificates/临界下限/)。
- **热整流**　[三温区证明](08-rectification/three-bands/proof.md)首次纳入带版本号的发布包。同一材料表内比较任意有限网络与串并联最优值，再跨表取上确界，得到 $C_3=3$。

[版本与证据范围](PRIORITY.md) · [学术引用与权利声明](RIGHTS.md) · [校验清单](SHA256SUMS)

## 研究目录

各章给出命题、推导、先例和复核入口。下表中的最优值只在相应模型和目标下成立。标题链接通往各章，最右列可直接查看关键证据。

| 研究问题 | 本版收录的主要结果 | 证据入口 |
|---|---|---|
| [01　固定费用运输](01-transport/) | [S5 定量改进](01-transport/quantitative-improvement/)、[S4.1 严格界](01-transport/strict-improvement/)、[S3 全局估计](01-transport/joint-comparison/)和早期算法 | [合稿 J1.1](01-transport/journal/) · [S5 英文稿](01-transport/quantitative-improvement/paper/PFCTS-S5.pdf) · [S4.1 英文稿](01-transport/strict-improvement/paper/PFCTS-S4.1.pdf) · [S3 英文稿](01-transport/joint-comparison/paper/PFCTS.pdf) · [旧联合证明](01-transport/05_Matching/independent/proof.md) · [候选定理](01-transport/05_Matching/局部取整/三分之四.md) |
| [02　振荡相干比与熵产](02-coherence/) | 有限双向马尔可夫网络的归一化熵产极值、取等分类、主导模态反例及[十一态方向判据](02-coherence/ordered-determinant/) | [全相干比推导](02-coherence/07_Coherence/全相干比精确解.md) · [十八态局部极小](02-coherence/local-minimum/) · [门槛 1 的必要条件](02-coherence/spectral-conditions/) · [主导性](02-coherence/08_Dominance/README.md) · [十一态排除与 22 态见证](02-coherence/leading-oscillations/) |
| [03　二维对流](03-convection/) | 自由滑移、有限正 Prandtl 数下的双壁估计与有限 Rayleigh 数修正 | [标量优化与归约](03-convection/核验/Convection/README.md) |
| [04　热记忆反超](04-memory/) | 不限历史、有限时间限速、两浴单调冷却三种制备条件的极值 | [基础定理](04-memory/base/Optimum.lean) · [单调冷却](04-memory/cooling/README.md) |
| [05　热脉冲测量](05-pulses/) | 两次读数的峰温估计，以及有偏置和漂移时恢复周期峰谷温差的极小极大界 | [峰温](05-pulses/peak/Article.tex) · [峰谷温差](05-pulses/cycle/paper/Swing.tex) |
| [06　换热分流](06-heat-split/) | 公开温度递推判据的四台反例、修正边际、损失上界和等出口问题 | [论文](06-heat-split/output/pdf/Allocation.pdf) · [等出口论文](06-heat-split/output/pdf/EqualOutlets.pdf) |
| [07　蒸发喷雾](07-sprays/) | 粒径矩与剩余液量的交叉、移动前沿误差阶、带噪观测的可辨识性 | [交叉证明](07-sprays/theory.md) · [噪声界](07-sprays/noise/定理与证明.md) |
| [08　被动热整流](08-rectification/) | [最少材料数](08-rectification/two-materials/)、[锐值及固定表间隙](08-rectification/odd-bands/)、杆数下界与扰动下的比较 | [合稿 J1.1](08-rectification/journal/) · [统一英文稿](08-rectification/unified-paper/paper/article.pdf) · [有限跨度与误差界](08-rectification/finite-contrast/) · [复算](08-rectification/unified-paper/) · [三温区定理](08-rectification/three-bands/) · [中文导读](08-rectification/core/output/pdf/reading-guide-zh.pdf) · [锐值与间隙](08-rectification/odd-bands/paper/odd.pdf) · [早期英文稿](08-rectification/core/output/pdf/thermal-rectification.pdf) · [扰动](08-rectification/perturbations/) |
| [09　光伏热暴露](09-exposure/) | Arrhenius 连续能量查询的误差保证、编码和反例 | [理论推导](09-exposure/theory.md) · [记录格式](09-exposure/packet.md) |
| [10　多孔芯压力约束](10-wick/) | 不确定热载荷下的供液、排汽和相对损失界 | [连续模型](10-wick/output/pdf/Bounds.pdf) · [离散模型](10-wick/discrete.md) |

## 已经公开的两项证明

下列项目保留原始发布版本和 BSD-3-Clause 许可。这里仅提供固定提交链接。

- [时滞牛顿冷却下的同步换浴全局最优性](https://github.com/lzq49775-lgtm/mpemba-optimality-lean/tree/bffc24bd176b35132fd2c11c43613c6e6e894ac7) · [Santos 的模型和猜想](https://doi.org/10.3390/e28121359)
- [两个 Milnor 环面的根方向热核积分恒等式](https://github.com/lzq49775-lgtm/milnor-heat-lean/tree/76c2c2150bc8d932382a1d75aa6f07e6a1bc760b) · [Mohades 的问题 6.2](https://arxiv.org/html/2611.29403v1#S6)

## 如何使用本记录

1. 先阅读对应章节的模型与证据边界。论文中的文献、字母、公式和编号以各篇为单位。部分内容只抽取了理论章节，沿用原稿编号。
2. 在各章指定目录运行示例，保留 Python 断言。Lean 源码以各章配置为准，使用独立模块搜索路径。书面推导、有限算例、区间证书和 Lean 的覆盖范围各不相同。没有对全库作一次统一的从零形式验证。
3. [SHA256SUMS](SHA256SUMS) 记录本版本内除清单自身外的文件。解压发布包后可在根目录运行 `python -B verify_manifest.py`。v1.10.0 清单列出 1,325 个文件。该命令只核对文件内容。
4. 引用时请列出具体章节、版本、提交和相关原始文献。v1.10.0 两份 J1.1 稿件增量的[首次公开提交](https://github.com/lzq49775-lgtm/theory-records/commit/07e23270498bdd3410425a7cbdbca2c89ca5f90c)与[版本树](https://github.com/lzq49775-lgtm/theory-records/tree/v1.10.0)分列于版本记录。以下示例仅用于第 08 章首版内容 “lzq49775-lgtm (maintainer), Theory records in thermal transport, stochastic thermodynamics and optimization, §08, v1.0.0, 2026, [versioned source](https://github.com/lzq49775-lgtm/theory-records/tree/v1.0.0/08-rectification)”。

公开版包含数学构造及可检验的理论算例。实测原始数据、制造文件和内部审阅材料不在本次发布范围。**新增源码、研究文字按清单分别采用 BSD-3-Clause 和 CC BY 4.0。** 旧版与第三方材料保留原有权利边界。详见[权利声明](RIGHTS.md)。
