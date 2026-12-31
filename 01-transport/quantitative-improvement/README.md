# PFCT-S S5 · 按撤销概率计算费用

**Priced cancellations in fixed-charge transportation with source fees**

[英文稿 PDF](paper/PFCTS-S5.pdf) · [Typst 源文](paper/main.typ) · [参数证书和依赖矩阵](Certificate.md) · [一键核验](replay.py)

**定理 1**　在纯源端固定费运输模型 PFCT-S 中，本文给出确定性近似算法和书面证明，费用至多为
$$
 (4/3-10^{-7})\,\mathrm{OPT}.
$$
适用于完整二分图，供需为正有理数且精确平衡，允许分流，无按量费用，每个正单元仅收所属行一次非负有理固定费。没有加入新的结构假设。

**相对先前成果**　v1.1.0 和公开 S3 的旧保证趋近 $4/3$。严格改进稿 S4.1 的改进量为 $2^{-166}$。S5 将理论上界与 $4/3$ 的保证差值增至 $10^{-7}$，参数 $H$ 从 $2^{172}$ 降为 $2^{29}$。此处比较的是保证差值，无法据此推断实际费用降幅或运行加速。主要变化来自改动取整、修复和比较证明。旧求解程序没有本稿的保证。

**证据边界**　固定常数下算术操作数强多项式、二进制位成本多项式。依然不能拿这个保证推断实用速度。例如 $W=(1+1/H)^{2H^2}$ 的显式约分分母就有 16,717,361,816,799,281,153 位。本包检查参数、局部概率分布、参考表、部分代数证明及 PDF。没有按定理参数实现完整大规模求解器，也未将整篇证明形式化。没有外部同行评审或最佳逼近比结论。

## 如何复算

在本版仓库或解压包中进入 `01-transport/quantitative-improvement/`。使用 Python 3.11 或以上，保持断言开启。可先在仓库根目录运行 `python -B verify_manifest.py` 核对包括子清单在内的文件。

~~~text
python -B replay.py
python -B replay.py --lean --paper
~~~

第一条只需标准库，核对[本目录清单](sha256.json)登记的 11 项文件，并运行四份 Python 检查。第二条还需 Lean 4.19.0 及匹配的已编译 Mathlib、Python 包 typst 0.15.2 与 PyMuPDF 1.28.0。将 LEAN 指向完整可执行路径或使 lean 在 PATH 中可用，将 LEAN_PATH 设为编译后的库及其依赖的绝对路径列表，使用本机分隔符。文稿使用 Libertinus Serif 和 Arial。工具版本、字体和操作系统可能影响排版和 PDF 字节。

默认重放不改动快照，Lean 临时输入写入系统临时目录。需要单独重编时运行以下命令。

~~~text
python -B paper/build.py --output rebuilt
~~~

## 证明中哪些损失可以消除

1. **让小投影只在中选时撤销低价主方案。** 第 7–9 节证明，对于各列同时启用的配对或混合方案，删除一个单位计划质量，利润损失与容量补偿之和等于起始价。树的删除另行估计。按列价格分位数决定丢弃副本或允许它命中便宜主方案，省去整列价格分档与超额修复。只对权重 $x_e<4\delta$ 的小副本支付该项。保留的小副本中选概率为 $\delta x_e$。等全部副本完成插入，再统一撤销被命中的中选主项。两列同时命中同一主项只计一次。总损失降为按 $\delta^2$ 计。撤销概率在确定化前结算。
2. **让负利润承担第四个单元的成本。** 第 3–4 节把同一项负利润在两份比较式中的作用对齐，将根价比较从 $V/4$ 提高到带显式修正项的 $V/3$。省略修正会失败。
3. **利用五顶点树的行列构成。** 第 10 节证明此处的五元组恰有三行两列，排除了 21 团。在早期删除后，对保留下来的小树标签，取整边际从 $x/20$ 升至 $x/4$。原混合主项的 $x/2$ 不变，一般三元匹配仍有半系数障碍。
4. **只合并同一入口下的费用上界。** 第 11–12 节用一个共同删除向量恢复实配额及真正费用，再作移位平均。最终 $4/3-B$ 约为 $1.09275182\times10^{-7}$，定理只保留 $10^{-7}$。

## 可复核证据

| 文件 | 核验范围 |
|---|---|
| [parameters.py](checks/parameters.py) | 两套插入率、收费常数、15 个代数坐标的费用恒等式、四种结构组合、位数与严格改进余量 |
| [reference.py](checks/reference.py) | 80,793 组历史，720,510 条切点测试。22 组去掉负利润修正即破坏新根价估计 |
| [cores.py](checks/cores.py) | 264 组具有三行两列结构的正则系统，以及去掉该限制后形成 21 团的负对照 |
| [law.py](checks/law.py) | 两种投影率、同时命中、同价边界、确定化和容量补偿。两个 24 组局部模型各有 95 次概率转移 |
| [Priced.lean](proof/Priced.lean) | 14 条局部及条件命题，包括精确删除价格、双命中、两次准备、加权费用和最终有理数比较 |
| [build.py](paper/build.py) | 20 页、7 个 HTTPS 外链、零编译警告、正文边界与散列 |

运行输出可在本地生成。核验程序使用局部模型和辅助不等式，组树、支撑指派、有限核着色、一般概率律、同一入口下的实际装填和复杂度证明仍需阅读论文。law.py 仅在零切点下核对五项统计量。测试中的有限模型检查局部接口。投影概率在转移中可以改变，脚本保留指定的统计量。完整论证、前提对应关系及尚需人工核查的步骤见 [Certificate.md](Certificate.md)。

## 前置工作与来源

模型见 [Liang 等，JCSS 162 (2026), 103830](https://doi.org/10.1016/j.jcss.2026.103830)。沿用 [v1.1.0](https://github.com/lzq49775-lgtm/theory-records/tree/583dacc6e8848dacb10fdeb5f1a47c3d7dd364b9/01-transport/05_Matching) 和 [S3](https://github.com/lzq49775-lgtm/theory-records/blob/347499b15b14dd1dad15261b35f61180f64f5195/01-transport/joint-comparison/paper/main.typ) 的历史、网格、移位与恢复框架，以及 S4.1 的受保护投影和小树比较。[S4.1 的 Typst 源稿](https://github.com/lzq49775-lgtm/theory-records/blob/db5c8309ba81d7a581297ec6bc2cb964857d3a8e/01-transport/strict-improvement/paper/main.typ)散列为 8867857b3287234b0be93c719ad2146d2e358360a057533ce741fd16f15cf125。本稿重述全部必需的专门论证，重放无需旧目录。仓库内可直接参阅 [S3](../joint-comparison/paper/main.typ) 与 [S4.1](../strict-improvement/paper/main.typ)。引用资料、第三方字体、软件及已有文件保留原有权利。

## English summary

This supplement proves a deterministic factor of $4/3-10^{-7}$ for complete, splittable, balanced transportation with nonnegative source-dependent fixed charges. It replaces price-band concentration with a column quantile and delayed cancellation. A sharper root comparison and a rank-five local law supply additional gain. The constants remain far beyond practical enumeration. The replay checks mathematical interfaces, with no end-to-end performance claim.

## 贡献与许可

引用时请写明第 01 章 S5、*Priced cancellations in fixed-charge transportation with source fees*、定理 1、所用引理和版本提交，保留 S3、S4.1 与原模型出处。研究与编写使用 AI 辅助，未经外部同行评议。维护账号 lzq49775-lgtm 仅标识合集维护者。

© 2026 各相应权利人。新写及改编的 Python 和 Lean 源码用 [BSD-3-Clause](../../LICENSES/BSD-3-Clause.txt)，原创文稿、排版和说明用 [CC BY 4.0](../../LICENSES/CC-BY-4.0.txt)。reference.py、构建与重放程序从项目 S4.1 修改，保留[原版本许可与来源](https://github.com/lzq49775-lgtm/theory-records/blob/db5c8309ba81d7a581297ec6bc2cb964857d3a8e/RIGHTS.md)。第三方软件、字体、资料和旧版内容仍适用各自原条款。参见[逐文件范围](../../RIGHTS.md)及[公开记录](../../PRIORITY.md)。
