# 研究贡献与公开版本记录

**Research disclosures and provenance** · [lzq49775-lgtm](https://github.com/lzq49775-lgtm) · [首版 v1.0.0](https://github.com/lzq49775-lgtm/theory-records/releases/tag/v1.0.0) · 2026-12-27

本表记录本合集公开了哪些可检验的研究主张。[GitHub 首版发布记录](https://api.github.com/repos/lzq49775-lgtm/theory-records/releases/tags/v1.0.0) 的 `published_at` 仅适用于 v1.0.0。后续补充另列，引用时请注明具体提交。各项研究的贡献以原文给定的假设、目标和证明为准。部分稿件提出的是待复核命题。记录维护者不据此代替论文作者署名。

## v1.10.0 新增公开记录

本次增量的[首次公开提交 `07e23270498bdd3410425a7cbdbca2c89ca5f90c`](https://github.com/lzq49775-lgtm/theory-records/commit/07e23270498bdd3410425a7cbdbca2c89ca5f90c)对应的 GitHub 仓库 `pushed_at` 为 **2026-12-31 08:45:26 UTC**。时间由公开推送后读取的仓库和分支头确定，仅适用于下列增量。U1.1、FC1、S5 及更早版本保留原有首发时间、证明归属和许可。第 02 章 L1 仍按 v1.9.0 引用。

[版本树](https://github.com/lzq49775-lgtm/theory-records/tree/v1.10.0) · [标签提交](https://api.github.com/repos/lzq49775-lgtm/theory-records/git/ref/tags/v1.10.0) · [相对 v1.9.0 的变化](https://github.com/lzq49775-lgtm/theory-records/compare/v1.9.0...v1.10.0) · [发布页](https://github.com/lzq49775-lgtm/theory-records/releases/tag/v1.10.0)

版本提交补入首次推送记录、正式引用和校验清单。发布包的 UTC 上线时间见 [GitHub Release 记录](https://api.github.com/repos/lzq49775-lgtm/theory-records/releases/tags/v1.10.0)中的 `published_at`。

### 第 08 章 · 热整流 J1.1

[Thermal rectification beyond series and parallel](08-rectification/journal/paper/article.pdf) · [中文导读](08-rectification/journal/guide.pdf) · [证明与复算](08-rectification/journal/REPRODUCE.md) · [来源](08-rectification/journal/NOTICE.md)

- 新增第 5 节、附录 A.2 的过渡包络、方向割与实际库串并联上界，及第 8 节的稳定性和光滑推论。定理 3 每个内分界两侧在标称温度坐标中各取 $1/2000$（九杆）或 $1/5000$（十二杆）。每个窗口内连续连接相邻实际平台，不得超出其值域，窗口外保持平台。两侧半窗分别随相邻温区宽度缩放。
- 标称 62 与 2000 的单窗全宽分别约占标称端温差的 0.04559% 与 0.01778%。每根杆截面积与长度之比的相对误差不超过 5%，每个平台导热率及各带宽相对误差各不超过 1%，允许同时发生。保持两向同一几何，每种材料共用同一实际定律。以实际库重新优化分母，最优数值可以保持不变。两例的增益分别严格大于 1.006 和 1.153，实际导热率跨度小于 64 和 2048，几何系数跨度小于 15 和 24。图 1 的标称 64、2048 与摘要所举无扰动例 64、2000 各有其参数。
- 引理 3 固定一张表，让窗口收窄。任一给定有限图的整流比与全串并联上确界分别收敛。未将一般图上确界与此极限交换。对任意 $M>1$、$\delta>0$，可另选两条正光滑恒积定律与有限图，达到 $g>M$ 和 $1<S<1+\delta$。不同目标可用不同材料和网络，无统一跨度、斜率或最小过渡宽度预算。
- [r4](08-rectification/odd-bands/)、[TM1](08-rectification/two-materials/)、[U1.1](08-rectification/unified-paper/)和 [FC1](08-rectification/finite-contrast/) 的旧结果及上游 Lean 源码保留原始披露。[75 条模块记录](08-rectification/journal/evidence/modules.tsv)包含共用输入。r4 和 TM1 的审计分别列 29、22 项，均为既有证明。连续过渡、精细间隙、定量误差和稳定性依赖书面证明，有限算例可作有理数复算。没有固定跨度最优或实测性能结论。

### 第 01 章 · PFCT-S J1.1

[A deterministic approximation below four thirds for pure fixed-charge transportation with source fees](01-transport/journal/paper/PFCT-S.pdf) · [中文导读](01-transport/journal/paper/guide-zh.pdf) · [算法与复算](01-transport/journal/README.md) · [来源](01-transport/journal/RIGHTS.md)

- 定理 1、式（47）的理论保证及 14 条 [Lean 辅助声明](01-transport/journal/proof/Priced.lean)均沿用 [S5](01-transport/quantitative-improvement/)。在完整二分图、正有理供需精确平衡、可分流、各正单元仅按行收非负有理固定费时，保证为 $(4/3-10^{-7})\mathrm{OPT}$。此稿补足构造、概率转移、恢复细节及算例，未再降低该常数。
- 第 7 节引理 2 的配额调整适用配对、混合和可用投影。按所给规则，利润损失和配额预算增量合计为删除质量乘首层价格。第 11.3 节例子的原配额 $(2,4,5)$ 已足够。补偿规则提供充分上界，不表示最小需要。树可能稍后引入新列，损失在第 10–11 节另行处理。第 11.2 节恢复表的费用为 42。
- 四项新增有限检查与四项既有检查可本地重放。算法、恢复和复杂度的通用论证见正文。固定参数下算术与比较次数强多项式、总位成本多项式，常数极大。没有完整定理规模的求解器实测，不能据此推定实际节省。较早 [S4.1](01-transport/strict-improvement/) 和 [S3](01-transport/joint-comparison/) 的结论和实现各有自身范围。

两稿均使用 AI 辅助，未经外部同行评议。首次公开记录只针对本次新增或修订的内容。请按[分文件权利与引用说明](RIGHTS.md)区分合集维护者与论文贡献者。

## v1.9.0 新增公开记录

本次增量的[首次公开提交 `3d78ba67895a794f3f6c6c117bdd54c36dc47e90`](https://github.com/lzq49775-lgtm/theory-records/commit/3d78ba67895a794f3f6c6c117bdd54c36dc47e90)对应的 GitHub 仓库 `pushed_at` 为 **2026-12-31 08:23:27 UTC**。时间由公开推送后读取的仓库和分支头确定，仅适用于下列增量。第 02 章早期版本、S3.1 与 S4.1 的公开记录及既有声明沿用原版本。

[版本树](https://github.com/lzq49775-lgtm/theory-records/tree/v1.9.0) · [标签提交](https://api.github.com/repos/lzq49775-lgtm/theory-records/git/ref/tags/v1.9.0) · [相对 v1.8.0 的变化](https://github.com/lzq49775-lgtm/theory-records/compare/v1.8.0...v1.9.0) · [发布页](https://github.com/lzq49775-lgtm/theory-records/releases/tag/v1.9.0)

版本提交补入首次推送记录、正式引用和校验清单。发布包的 UTC 上线时间见 [GitHub Release 记录](https://api.github.com/repos/lzq49775-lgtm/theory-records/releases/tags/v1.9.0)中的 `published_at`。

### 第 02 章 · 十八态局部证书 L1

[An 18-state Markov oscillator at a strict local minimum of dissipation cost](02-coherence/local-minimum/paper/main.pdf) · [定理 1 与复算](02-coherence/local-minimum/) · [数值证书](02-coherence/local-minimum/proof/enclosures.json) · [阅读入口](READING.md)

- 研究对象为固定标号、均匀稳态、双向支持的十八态不可约生成元。取 $r=1$、$\rho\ge1$，允许并列主导。第 2–3 节用 82 维方程定位精确点。十进制文件给出盒中心，压缩映射证书给出盒内真零点的存在唯一性。
- 定理 1 在 $D_k\le10^{-40}$ 时给出 $Y-Y_*\ge (D_k^2+(\rho-1)^2)/20000+0.0008 Z$，其中 $D_k$ 计入所有 306 个归一化有向速率，$Z\ge0$ 见式（28）。第 4–6 节允许三重根的可行分裂和缺边同时开启。第 7 节构造严格主导的全支撑逼近族。
- 两条区间复算共用中心与 Arb。第二条改用另一种平稳根移位、行列式插值与 Hurwitz 子式复验。扰动解析、有限余项和逼近族仍依赖书面证明，未作端到端形式化。
- $1.01713290820<Y_*<1.01713290821$。该结果没有断言全局最优或排除其他十八态例。[原问题](02-coherence/08_Dominance/)要求 $Y<1$，上下界仍为 11 和 19。[十一态必要条件](02-coherence/spectral-conditions/)和[更高相干比门槛的结论](02-coherence/leading-oscillations/)保留各自的公开记录。

本记录只标明本项目的公开范围。研究和整理使用 AI 辅助，未经外部同行评议。参见[来源与贡献](02-coherence/local-minimum/NOTICE.md)及[引用和权利说明](RIGHTS.md)。

## v1.8.0 新增公开记录

本次增量的[首次公开提交 `84d48ff735611ec003c898693103ce3038d4a7ca`](https://github.com/lzq49775-lgtm/theory-records/commit/84d48ff735611ec003c898693103ce3038d4a7ca)对应的 GitHub 仓库 `pushed_at` 为 **2026-12-31 07:58:38 UTC**。时间由公开推送后读取的仓库和分支头确定，仅适用于下列增量。第 01 章早期版本、S3、S4.1 的公开记录及既有声明沿用原版本。

[版本树](https://github.com/lzq49775-lgtm/theory-records/tree/v1.8.0) · [标签提交](https://api.github.com/repos/lzq49775-lgtm/theory-records/git/ref/tags/v1.8.0) · [相对 v1.7.0 的变化](https://github.com/lzq49775-lgtm/theory-records/compare/v1.7.0...v1.8.0) · [发布页](https://github.com/lzq49775-lgtm/theory-records/releases/tag/v1.8.0)

版本提交补入首次推送记录、正式引用和校验清单。发布包的 UTC 上线时间见 [GitHub Release 记录](https://api.github.com/repos/lzq49775-lgtm/theory-records/releases/tags/v1.8.0)中的 `published_at`。

### 第 01 章 · PFCT-S S5

[Priced cancellations in fixed-charge transportation with source fees](01-transport/quantitative-improvement/paper/PFCTS-S5.pdf) · [定理、程序与复算](01-transport/quantitative-improvement/) · [证明依赖表](01-transport/quantitative-improvement/Certificate.md)

- 定理 1 对完整二分图上的平衡、可分流运输给出确定性费用上界 $(4/3-10^{-7})\mathrm{OPT}$。供需为正有理数。各正单元只付所属行一次非负有理固定费，无按量费。未涵盖一般弧费、禁配边、单边容量或最小运量约束。
- 第 3–4 节以负利润修正四单元树的根价比较。第 7–9 节给出同时启用各列的配对和混合方案的删除价，用压缩支撑上的指派与列价格分位数控制小副本。插入结束后才撤销被命中的中选主项。一个主项被两列命中只计一次。
- 第 10 节利用五顶点树的三行两列结构排除 21 团，为早期删除后保留的树标签取得 $x/4$ 的边际。该比例不推广至任意五元系统。第 11–12 节用同一候选内的公共删除向量恢复费用，合并同一入口的三个费用界，分块改进量为 $2^{-23}$。移位并计入误差后，与 $4/3$ 的保证差值仍大于 $10^{-7}$。
- 第 13 节在固定参数下论证强多项式算术次数及多项式位成本。局部检查与 14 条 Lean 辅助声明只覆盖指定的条件和代数步骤。未提供定理常数下完整求解器的实测结果。[S4.1](01-transport/strict-improvement/) 的 $2^{-166}$ 差值和 [S3](01-transport/joint-comparison/) 的求解器保留其原适用范围。

## v1.7.0 新增公开记录

本次增量的[首次公开提交 `e2caddeef7f3e65f378dc73ece9f30e3cc0d3a26`](https://github.com/lzq49775-lgtm/theory-records/commit/e2caddeef7f3e65f378dc73ece9f30e3cc0d3a26)对应的 GitHub 仓库 `pushed_at` 为 **2026-12-31 07:44:51 UTC**。时间由公开推送后读取的仓库和分支头确定，仅适用于下列增量。第 08 章早期版本、TM1、U1.1 的公开记录及既有声明沿用原版本。

[版本树](https://github.com/lzq49775-lgtm/theory-records/tree/v1.7.0) · [标签提交](https://api.github.com/repos/lzq49775-lgtm/theory-records/git/ref/tags/v1.7.0) · [相对 v1.6.0 的变化](https://github.com/lzq49775-lgtm/theory-records/compare/v1.6.0...v1.7.0) · [发布页](https://github.com/lzq49775-lgtm/theory-records/releases/tag/v1.7.0)

版本提交补入首次推送记录、正式引用和校验清单。发布包的 UTC 上线时间见 [GitHub Release 记录](https://api.github.com/repos/lzq49775-lgtm/theory-records/releases/tags/v1.7.0)中的 `published_at`。

### 第 08 章 · FC1 有限导热率跨度下的拓扑增益

[英文稿](08-rectification/finite-contrast/paper/article.pdf) · [设计、证书与重放](08-rectification/finite-contrast/) · [来源对照](08-rectification/finite-contrast/audit/sources.md)

- 引理 1 对每张标称表用比较曲线与等号链求任意有限串并联的精确最优值。三材料九杆例在标称跨度 64 上超过该分母的 $4/3$ 倍，四材料十二杆例在标称跨度 2000 上超过 2.027 倍。
- 定理 1 给出固定杆数随材料表变化的两族。四温区族从 $\Gamma=2048$ 起，损失 $3-g$ 严格小于 $(9/2)(8/\Gamma)^{1/4}$，渐近常数由式 (5) 及其证明给出。固定表上界沿用 [U1.1 定理 2](08-rectification/unified-paper/paper/article.pdf)。九杆三温区族趋于二。
- 定理 2 和第 5.1 节用串联收缩与割比较控制联合误差。每杆几何乘子、每项导热率和各温区宽度的相对偏差分别至多 5%、1%、1%，换向时共用参数。标称 62 与 2000 的设计可同时保持实际跨度低于 64 与 2048、几何跨度低于 15 与 24、重优化分母后的增益高于 1.025 与 1.341。
- 证据包括书面推导、整系数判号、独立代数消元和 12 个合成设计的有理数证书。有限扰动测试只检验实例。未作全篇 Lean 形式化，未确定固定预算最优值或给出工程性能结论。AI 辅助，未经外部同行评议。此前模型、锐值和材料数的公开时间不变。

## v1.6.0 新增公开记录

本次增量的[首次公开提交 `a85d30da4eaadad5e8563e4520866fee91cf5d06`](https://github.com/lzq49775-lgtm/theory-records/commit/a85d30da4eaadad5e8563e4520866fee91cf5d06)对应的 GitHub 仓库 `pushed_at` 为 **2026-12-31 07:25:29 UTC**。时间由公开推送后读取的仓库和分支头确定，仅适用于下列增量。第 01 章 S3 的公开记录及既有声明沿用原版本。

[版本树](https://github.com/lzq49775-lgtm/theory-records/tree/v1.6.0) · [标签提交](https://api.github.com/repos/lzq49775-lgtm/theory-records/git/ref/tags/v1.6.0) · [相对 v1.5.0 的变化](https://github.com/lzq49775-lgtm/theory-records/compare/v1.5.0...v1.6.0) · [发布页](https://github.com/lzq49775-lgtm/theory-records/releases/tag/v1.6.0)

版本提交补入首次推送记录、正式引用和校验清单。发布包的 UTC 上线时间见 [GitHub Release 记录](https://api.github.com/repos/lzq49775-lgtm/theory-records/releases/tags/v1.6.0)中的 `published_at`。

[第 01 章 PFCT-S S4.1](01-transport/strict-improvement/)在完整、平衡、可分流、仅按行收取固定费的有理模型中，给出 $4/3-2^{-166}$ 的确定性理论保证。相较 [S3](01-transport/joint-comparison/)，本次保留计数余量，加入小树、可选投影的装填约束、分档集中与修复、投影插入，最后将同一块入口下三种候选的费用界加权。早期删除和末次删除使用不同的费用界。

第 12 节是严格改进的全局推导，第 13 节分析算术次数和位复杂度。新稿的 16 加 7 条 Lean 声明覆盖辅助不等式和条件推论。构造、确定化与复杂度证明仍需阅读正文。此前的 23 条 S3 声明和 S3 求解器均维持原范围。本次没有公布定理参数下的完整求解器、运行性能或最优近似比结论。

## v1.5.0 新增公开记录

本次增量的[首次公开提交 `a90bc05d372676e82689c51d174e4beb34b4427b`](https://github.com/lzq49775-lgtm/theory-records/commit/a90bc05d372676e82689c51d174e4beb34b4427b)对应的 GitHub 仓库 `pushed_at` 为 **2026-12-31 07:10:11 UTC**。时间由公开推送后读取的仓库和分支头确定，仅适用于下列增量。第 08 章既有定理的原始时间保留在各自版本。

[版本树](https://github.com/lzq49775-lgtm/theory-records/tree/v1.5.0) · [标签提交](https://api.github.com/repos/lzq49775-lgtm/theory-records/git/ref/tags/v1.5.0) · [相对 v1.4.0 的变化](https://github.com/lzq49775-lgtm/theory-records/compare/v1.4.0...v1.5.0) · [发布页](https://github.com/lzq49775-lgtm/theory-records/releases/tag/v1.5.0)

版本提交补入首次推送记录、正式引用和校验清单。发布包的 UTC 上线时间见 [GitHub Release 记录](https://api.github.com/repos/lzq49775-lgtm/theory-records/releases/tags/v1.5.0)中的 `published_at`。

- [第 02 章 S4.1](02-coherence/spectral-conditions/)在原门槛 1 上给出十一态全谱中合格共轭对的唯一性、四次矩必要条件及弱主导的非正规性下限。命题 3 在任意有限态数上处理严格主导例的整数化。没有消除所有并列，也没有缩小原整数区间。两条复核路径共享系数表和 FLINT，第二遍依赖第一遍的覆盖、符号和配对检查，数学归约见正文。早期 [S3.1](02-coherence/leading-oscillations/) 的门槛 $5/4$ 结果独立保留。
- [第 08 章 U1.1](08-rectification/unified-paper/)整合同表比较与两材料逼近，新增八杆并联漏热阈值、第一层停树时指定直连旁路的不可行性、首次触壁复算和图 1 至 3。上界、偶数锐性、三带例、一般奇数、固定表间隙和两材料结果分别沿用[原版本时间与贡献记录](08-rectification/unified-paper/NOTICE.md)。没有新增 Lean 声明。五带有限例只为该表的最优增益提供下界。

## v1.4.0 新增公开记录

本次增量的[首次公开提交 `e481991118d9a7004c6a5c332fb637033c42583b`](https://github.com/lzq49775-lgtm/theory-records/commit/e481991118d9a7004c6a5c332fb637033c42583b)对应的 GitHub 仓库 `pushed_at` 为 **2026-12-31 06:46:12 UTC**。时间由公开推送后读取的仓库和分支头确定，仅适用于下列增量。三材料奇数构造的完整形式化和固定表间隙已于 v1.3.0 公开。

[版本树](https://github.com/lzq49775-lgtm/theory-records/tree/v1.4.0) · [标签提交](https://api.github.com/repos/lzq49775-lgtm/theory-records/git/ref/tags/v1.4.0) · [相对 v1.3.0 的变化](https://github.com/lzq49775-lgtm/theory-records/compare/v1.3.0...v1.4.0) · [发布页](https://github.com/lzq49775-lgtm/theory-records/releases/tag/v1.4.0)

版本提交补入首次推送记录、正式引用和校验清单。发布包的 UTC 上线时间见 [GitHub Release 记录](https://api.github.com/repos/lzq49775-lgtm/theory-records/releases/tags/v1.4.0)中的 `published_at`。

[TM1 · 两种材料足以逼近拓扑增益锐值](08-rectification/two-materials/)将 v1.3.0 中的奇数三材料构造降至两种，给出逐列乘积恒定的等宽正表及任意正窗口 $1<S<1+\delta$ 下的同表有限图。单材料互易排除单行逼近 $m\ge3$ 的锐值。这里的最少性允许随精度选择表，不涉及固定材料库中任意删行。

- [奇数上确界与见证](08-rectification/two-materials/lean/DualSharp.lean)、[单行互易与上界](08-rectification/two-materials/lean/DualMinimum.lean)有 Lean 证明。34 个模块含 22 个旧模块和 12 个新增模块，[22 项新声明](08-rectification/two-materials/lean/DualAudit.lean)通过公理依赖核验。
- [定理 1 的偶数加强、命题 2 的精确分母](08-rectification/two-materials/paper/two.pdf)和显式杆数估计由书面证明给出。两个深度 201 的有限例仅提供单图严格区间。既有上界、偶数锐性、三温区及三材料记录的作者、来源与时间按原版本保留。

本研究使用 AI 辅助，未经外部同行评议或工程验证。学术引用和标准许可范围见[权利声明](RIGHTS.md)。

## v1.3.0 新增公开记录

本次增量的[首次公开提交 `db8201dc87aac2c518545f5e831ede5e8875c263`](https://github.com/lzq49775-lgtm/theory-records/commit/db8201dc87aac2c518545f5e831ede5e8875c263)对应的 GitHub 仓库 `pushed_at` 为 **2026-12-31 06:22:08 UTC**。时间由公开推送后读取的仓库和分支头确定，仅适用于下列增量。一般奇数的书面下界和 PFCT-S 联合比较引理已于 v1.2.0 公开。

[版本树](https://github.com/lzq49775-lgtm/theory-records/tree/v1.3.0) · [标签提交](https://api.github.com/repos/lzq49775-lgtm/theory-records/git/ref/tags/v1.3.0) · [相对 v1.2.0 的变化](https://github.com/lzq49775-lgtm/theory-records/compare/v1.2.0...v1.3.0) · [发布页](https://github.com/lzq49775-lgtm/theory-records/releases/tag/v1.3.0)

版本提交补入首次推送记录、正式引用和校验清单。发布包的 UTC 上线时间见 [GitHub Release 记录](https://api.github.com/repos/lzq49775-lgtm/theory-records/releases/tags/v1.3.0)中的 `published_at`。

| 章节 | 学术增量 | 核验与限制 |
|---|---|---|
| [08 热整流](08-rectification/odd-bands/) | 在 v1.2.0 奇数书面证明上补全两层上确界的 Lean 证明，另给固定表严格间隙、近互易偶数推论和英文稿 | 41 个模块，29 项公理检查。固定表加强界只有三个局部式形式化，提前停树的直连条件和近互易偶数推论为书面证明。七个深度共用一张五温区表，深度 301 的 $3.423<\mathcal R/S<3.424$ 只给出该表 $G/S$ 的下界 |
| [01 固定费用运输](01-transport/joint-comparison/) | 在 v1.2.0 联合引理上补充取整、支出网格、局部精确分支、全局估计、输入规模的统一指数及英文稿 | 300 个全参数小例、54 个双变量装填问题和 126 次带符号匹配测试。23 条 Lean 声明含旧版 11 条。以块入口余额定义局部分割列，另核对 303 个投影森林、2,424 种入口历史和超长有理数输出。全局算法及复杂度依赖书面证明。未实跑非平凡全参数大块 |
| [02 主导振荡](02-coherence/leading-oscillations/) | 十一态均匀稳态不可约双向链，$1.25\le\rho\le1.35$、$Y\le1$ 下证明 $g<0.999$。结合既有高段、十态排除及新增 [22 态证书](02-coherence/leading-oscillations/proof/net22.json)，在 $Y<1$、门槛 $5/4$ 下最少态数为 12 至 22 之间 | 论文归约与 47 个盒的 14,316 个矩阵，两种正定性检验共享组装和初始球区间。另用独立特征多项式和圆盘估计交叉核对全部 21 个非零根。没有端到端形式化，原门槛 1 的区间不变 |

上述研究使用 AI 辅助，未经外部同行评议。引用请区分已公开的引理与本次新增证明，并注明[许可及原始来源](RIGHTS.md)。以下版本记录按各自公开时的证据范围阅读。

## v1.2.0 新增公开记录

三项补充在本公开仓库的首次推送时间为 **2026-12-31 05:40:17 UTC**（北京时间 13:40:17）。GitHub 在此次推送后返回的仓库字段 `pushed_at` 与 `main` 分支头对应[成果提交 `f5a341fdc660dce70e474655ed535d8ec97fbd1c`](https://github.com/lzq49775-lgtm/theory-records/commit/f5a341fdc660dce70e474655ed535d8ec97fbd1c)。该时间只记录本仓库的公开行为。各项先例和旧版结果保留原始日期。

[版本树](https://github.com/lzq49775-lgtm/theory-records/tree/v1.2.0) · [版本提交](https://github.com/lzq49775-lgtm/theory-records/commit/v1.2.0) · [相对 v1.1.0 的文件变化](https://github.com/lzq49775-lgtm/theory-records/compare/v1.1.0...v1.2.0) · [发布页](https://github.com/lzq49775-lgtm/theory-records/releases/tag/v1.2.0)

版本提交补入上述时间、引用元数据和校验清单。发布包的实际上线时间和对应提交分别以 [GitHub Release 记录](https://api.github.com/repos/lzq49775-lgtm/theory-records/releases/tags/v1.2.0)中的 `published_at` 及[标签指向](https://api.github.com/repos/lzq49775-lgtm/theory-records/git/ref/tags/v1.2.0)为准。

| 章节 | 学术增量 | 核验范围 |
|---|---|---|
| [08 奇数温区](08-rectification/odd-bands/) | 三行材料的精确串并联分母、有限树级联下界、规模估计。结合旧上界可得奇数 $m\ge5$ 的 $C_m=m$ | 一般命题依据书面证明。独立重放有理数程序，五温区有限例满足 $3.101<\mathcal R/S<3.102$。没有新增一般奇数的 Lean 证明 |
| [01 PFCT-S](01-transport/joint-comparison/) | 允许比较支撑含环的联合逐行比较、子集容量论证与条件费用推论 | 21,834 个历史、84,830 次子集前缀检查、三个负对照。Lean 4.19.0 重编 11 条声明并核对公理。一般组合论证和费用前提不能由这些检查单独推出 |
| [02 有序行列式](02-coherence/ordered-determinant/) | 在十一态、双向支持、不可约、均匀稳态和归一化熵产约束下给出弱主导的方向必要条件 | 重放单点和十一个区间的有理数检验及旧方法障碍例。矩阵论证依赖书面推导。未更改整数界 |

[逐文件权利声明](RIGHTS.md)列出开放范围和先例。维护者 lzq49775-lgtm。三项研究均使用 AI 辅助，未经外部同行评议。以下历史记录按当时的版本阅读。第 08 章旧记录中的奇数未定范围由本次书面结果更新。

## v1.1.0 收录范围

[发布记录](https://github.com/lzq49775-lgtm/theory-records/releases/tag/v1.1.0) · [与首版比较](https://github.com/lzq49775-lgtm/theory-records/compare/v1.0.0...v1.1.0) · [权利与引用](RIGHTS.md)

| 章节 | 增量 | 复核边界 |
|---|---|---|
| [01](01-transport/) | 混色六色引理、共同匹配与前缀装填 | 联合重建 48 份 Lean 文件，核对 276 条定理声明及公理依赖。完整算法复杂度仍需书面论证 |
| [02](02-coherence/) | 十一态任意读数的主导性排除，新增相干比区间 [1.29, 1.35] | 重跑整数区间证书。更高区间与更少状态数使用已有证明 |
| [06](06-heat-split/) | 串联长度转折、逆流网络的双端结构和最低温升临界值 | 重跑临界点及两种切换形态的分离证书。其余推导与各配套输出单独列示 |
| [08](08-rectification/three-bands/) | 三温区拓扑增益上确界 | [先前单独提交](https://github.com/lzq49775-lgtm/theory-records/commit/f33a9a7eb1a8be49af07721ebd04984dbf2f514c)原样纳入 |

重建和数值复算均针对表内所列范围。未对全库做统一形式验证。后续引用请同时注明相应章节中列出的原始来源。

## 首版之后的补充

**2026-12-27 · 第 08 章 · [三温区同表拓扑增益](08-rectification/three-bands/) · [提交历史](https://github.com/lzq49775-lgtm/theory-records/commits/main/08-rectification/three-bands/)**

首版的[统一上界](08-rectification/core/NetworkLimit.lean)在三个温区给出 $G/S\le 3$。[补充证明](08-rectification/three-bands/proof.md)以有限二叉树分流和镜像闭合构造逼近该界的网络，从而确定跨表上确界 [$C_3=3$](08-rectification/three-bands/ThreeSup.lean)。每次比较都在同一材料表上进行，分母为该表的串并联最优值。[独立复核](08-rectification/three-bands/review/)补证有限连通无自环化保持双向端流，并以显式双杆和比较曲线核对本族分母。

该结果解决原稿所列奇数温区问题中的 $m=3$。奇数 $m\ge 5$ 仍未定。这里未证明单表或单台装置达到三倍。适用范围、已有结果及复核限度见[研究说明](08-rectification/three-bands/audit.md)。本补充沿用[署名、引用与权利声明](RIGHTS.md)，未经外部同行评议或实验验证。

## 首版 v1.0.0 的可检验主张与先例

| 章节 | 本版公开的内容 | 既有基础及适用边界 |
|---|---|---|
| [01　固定费用运输](01-transport/) | 最小可容重配和跨组计数证明，以及分层、三点星取整的不同构造。正最优时，已实现的双基数算法保证小于 1.933769。对任意固定正有理精度的 $4/3+\varepsilon$ 是另一份[候选证明](01-transport/05_Matching/局部取整/三分之四.md) | [Liang 等](https://doi.org/10.1016/j.jcss.2026.103830)的 2 近似与公开问题仅在相同模型下比较。局部消边有独立形式化，整个新比值仍依赖纸笔证明 |
| [02　有限链](02-coherence/) | 以最小稳态概率和衰减率归一的全相干比最小熵产、共享读数下的环长竞争和取等条件。另给十九态严格主导反例 | [Ma 等](https://arxiv.org/abs/2611.38858)及章内所引单环、固定读数工作为比较基础。反例最少态数未完全解决 |
| [03　对流](03-convection/) | 从双壁联合约束得到系数约 0.2466728574 及有限参数修正 | 沿用[有限 Prandtl 数的指数](https://arxiv.org/pdf/2612.03184v2)。系数锐性限于所定义的标量问题 |
| [04　热记忆](04-memory/) | 正指数混合的端点谱极值，有限制备最优谱与限速损失，两浴分别单调时的 $3-2\sqrt2$ 上确界 | 沿用 [Santos](https://doi.org/10.3390/e28121359) 的幅度指标。区分核、制备时长和两种限速口径 |
| [05　热脉冲](05-pulses/) | 峰温恢复的选时规律、半占空比极限、漂移与误差下的峰谷差最坏风险和最短记录 | 加速变换有[已有出处](https://people.mpim-bonn.mpg.de/zagier/files/exp-math-9/fulltext.pdf)。测量保证依赖同端口、正谱及误差预算 |
| [06　换热分流](06-heat-split/) | 三加一反例、累计递推、方向错误与损失界，以及等冷出口时的最优判据和约束下的增量 | 对照[论文式（18）](https://doi.org/10.1016/j.compchemeng.2014.03.020)与更早三台显式式。反例和定量结论针对指定稳态模型 |
| [07　喷雾](07-sprays/) | 交叉的严格界、最小粒径耗尽邻域的尺度、有限阶与噪声下矩信息的极限 | 采用共同平方直径律。误差比较取决于直接测得哪一组矩和相应误差预算 |
| [08　热整流](08-rectification/) | 固定材料后比较全部接法与串并联，求跨材料表的偶数温区最佳倍数和最少杆数。给出两组基准区间与独立扰动分析 | [Lv 附录 C](https://doi.org/10.21203/rs.3.rs-11058050/v1)是基准及检验方法来源。候选网络属于理想导热模型 |
| [09　热暴露](09-exposure/) | 用对数矩母函数和量化区间为连续活化能查询给出逐记录保证，列出同摘要反例与两类编码 | 误差相对于已采集数字读数。插值余项依[标准公式](https://dlmf.nist.gov/3.3) |
| [10　多孔芯](10-wick/) | 热载荷族的保证容量及取等形状、体积和对比度受限下的特例，以及取标定端点的相对损失判据 | 相关压力预算参见 [Zhang 等](https://doi.org/10.1016/j.ijheatmasstransfer.2021.121241)。维数和边界条件改变时须重新论证 |

[已先行发布的时滞换浴证明](https://github.com/lzq49775-lgtm/mpemba-optimality-lean/tree/bffc24bd176b35132fd2c11c43613c6e6e894ac7)与 [Milnor 热核积分证明](https://github.com/lzq49775-lgtm/milnor-heat-lean/tree/76c2c2150bc8d932382a1d75aa6f07e6a1bc760b)沿用原仓库的历史和许可。此合集未重置其首次公开日期。

## 如何定位首版与后续补充

[首版标签](https://github.com/lzq49775-lgtm/theory-records/tree/v1.0.0)与[首版清单](https://github.com/lzq49775-lgtm/theory-records/blob/v1.0.0/SHA256SUMS)只涵盖首版内容。核对后续补充时，请保留完整提交 SHA 和同一提交下的[文件清单](SHA256SUMS)。公开时间、作者归属及专利权是不同问题。本记录没有主张对已知方法、数学概念或独立成果的排他权。

The release documents specific disclosures and their provenance. It makes no claim to worldwide priority by virtue of the timestamp alone. Please cite the exact commit, the relevant chapter and prior work. See [rights and attribution](RIGHTS.md).
