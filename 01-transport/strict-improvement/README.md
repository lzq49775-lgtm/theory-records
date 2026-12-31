# PFCT-S S4.1 · 严格低于 4/3 的确定性近似

[英文研究稿 PDF](paper/PFCTS-S4.1.pdf) · [Typst 源稿](paper/main.typ) · [算法、核验与边界](Algorithm.md) · [重放入口](replay.py)

**研究结论**　在完整二分图、正有理供需精确平衡、允许分流、无按量费用、每个正单元只收所属行一次非负有理固定费的 PFCT-S 上，定理 1 给出确定性算法及纸面证明，费用至多为

$$
\left(\frac43-2^{-166}\right)\mathrm{OPT}.
$$

**相对 v1.1.0 与已公开的 S3**　早期分析得到趋近于 $4/3$ 的上界。本稿为双行单列预留增加单行投影，压缩分数解后在空闲端点补入部分投影，另从零松弛行构造最多四个单元的小树。用同一入口上的三项费用估计得到固定正改进。S3 的程序不实现新算法。本稿及核验程序不需要载入 S3 文件。

**本次修订**　S4.1 保留 S4 的定理和算法。正文明确轻列修复费用的上界、早期与末次删除的不同计费方式，并用一个非负线性组合替换原来的三个分支。三个候选方案各自完整装运，只对不等式加权。最终改进量仍只取 $2^{-166}$，约 $1.07\times10^{-50}$。

**局限**　算术次数在固定常数下强多项式，二进制位成本多项式。常数极大，未实现定理参数下的完整求解器。23 条 Lean 定理及有限算例仅覆盖所列步骤。研究稿没有外部同行评审、最佳逼近比或实际运行性能结论。

## 复算

在本目录使用 Python 3.11 或以上版本，开启断言。默认命令只读取本目录，Lean 的临时输入写入系统临时目录。

~~~text
python -B replay.py
python -B replay.py --lean --paper
~~~

第一条只需标准库，核对本目录 [SHA-256 清单](sha256.json) 的 12 个文件并运行四份检查。运行结果直接显示。可在独立副本中加 `--record` 保存输出。第二条还需 Lean 4.19.0、同版本的已编译 Mathlib 及依赖、Python 包 typst 0.15.2 和 PyMuPDF 1.28.0。将 LEAN 设为可执行程序的完整路径，或将 lean 放入 PATH。将 LEAN_PATH 设为相应编译库的绝对路径列表，用本机路径分隔符连接。字体为 Libertinus Serif 及 Arial。工具版本与字体差异可能改变 PDF 的字节和页面布局。

本版根目录已含 [Lean 工具链](../../lean-toolchain) 和 Mathlib 依赖配置。备齐 Lean 4.19.0 与对应 Mathlib 后，也可从发布包根目录运行 `lake env python -B 01-transport/strict-improvement/replay.py --lean --paper`。所需 Python 排版依赖见上文。旧程序在[已公开的 S3 目录](../joint-comparison/)，无需将它复制到此处。

单独重编可用下列命令。结果写入 rebuilt 子目录，原 PDF 不动。

~~~text
python -B paper/build.py --output rebuilt
~~~

## 证据与适用范围

| 项目 | 数据及检验内容 |
|---|---|
| [参考表与历史](checks/reference.py) | 80,793 组，含二值支撑穷举、两种收费序列、实际入口余额和固定种子的较大整数例。核对 720,510 条最大值约束 |
| [压力检验](checks/stress.py) | 支撑斜率、临时超载 11/8、删除 3/4 质量、精确投影插入、混合匹配障碍及有理常数 |
| [删除与费用](checks/deletions.py) | 五环例使最终边际升为 7/8。另查零修复费、旧分支的 15 倍充分条件、逐项费用尺度 |
| [线性组合](checks/credit.py) | 独立解出三个权重。在 14 个基向量上核验块不等式的完整线性恒等式，检查两个破坏证书的负对照 |
| [Gain.lean](proof/Gain.lean) | 16 条定理，包括全切点支撑线、加权比较、余量展开和条件块费用上界 |
| [Deletion.lean](proof/Deletion.lean) | 7 条定理，包括分开计费、共同统计量、删除预算、精确最终余量及旧分支回归 |
| [文稿检查](paper/build.py) | 19 页、7 条外链、零编译警告，含正文边界与公式排版检查 |

每次运行只计自身结果。枚举次数与 Lean 声明数都不代替一般证明。完整论证见英文稿，逐步骤的形式化范围与待人工阅读部分列在 [Algorithm.md](Algorithm.md)。

## 来源与版本

- 模型见 [Liang 等，JCSS 162 (2026), 103830](https://doi.org/10.1016/j.jcss.2026.103830)。
- 早期记录为 [theory-records v1.1.0，01-transport/05_Matching](https://github.com/lzq49775-lgtm/theory-records/tree/583dacc6e8848dacb10fdeb5f1a47c3d7dd364b9/01-transport/05_Matching)。
- [已公开 S3，v1.3.0 原稿](https://github.com/lzq49775-lgtm/theory-records/blob/347499b15b14dd1dad15261b35f61180f64f5195/01-transport/joint-comparison/paper/main.typ) 的 SHA-256 为 30fad3c9e4fd78d823ee2db715bece08de2e87b5a4e5e5a2e495f9aa3862a320。本稿沿用其历史不变量、移位、配额网格、匹配核心和带符号恢复，并在本文重述所需证明。运行本包不依赖这一版本。
- 仅包含本补充研究的稿件、核验源文件及相应记录。旧成果、引用文献、字体和第三方依赖各自保留原有权利。

## English summary

The paper gives a deterministic approximation strictly below four thirds for balanced, splittable source-fee transportation on complete networks. S4.1 keeps the theorem unchanged, gives a single weighted proof for the global comparison and separates the two kinds of deletions during deterministic rounding. The guarantee is theoretical. The supplied software checks selected arguments and finite examples. It does not implement the full algorithm at the theorem parameters.

## 版本与学术引用

引用 *Below four thirds for transportation with source-dependent fixed charges* 时，请注明第 01 章、S4.1、定理 1 和实际用到的引理、版号、提交及原始来源。三份上界的加权比较见第 12 节，删除的两项开销见第 9.2 节，共用统计量见第 10 节。新的 23 条辅助声明与 S3 的 23 条分别计数。导读和本目录清单按公开文件整理，七项运行输出可自行重现。

研究使用 AI 辅助，未经外部同行评议。新增原创 Python、Lean 采用 [BSD-3-Clause](../../LICENSES/BSD-3-Clause.txt)，新增论文文字、排版源稿和说明采用 [CC BY 4.0](../../LICENSES/CC-BY-4.0.txt)。[逐文件许可及署名](../../RIGHTS.md) · [版本与贡献](../../PRIORITY.md)。
