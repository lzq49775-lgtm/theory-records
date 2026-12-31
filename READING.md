# 研究阅读与复算 · Reading and reproducing the results

**以下研究使用 AI 辅助，未经外部同行评议。** 本页按研究问题列出论文、证据和适用范围。版本链接定位所列稿件，早期结论的披露日期见[公开记录](PRIORITY.md)。

**These AI-assisted research drafts have not undergone external peer review.** Each link identifies a manuscript or check. See the [disclosure history](PRIORITY.md) for the earlier results each paper builds on.

## 02　十八态局部极小 · An 18-state local minimum

[An 18-state Markov oscillator at a strict local minimum of dissipation cost · L1, Theorem 1, p. 1](02-coherence/local-minimum/paper/main.pdf) · [中心 · Center](02-coherence/local-minimum/proof/boundary_center.json) · [区间表 · Enclosures](02-coherence/local-minimum/proof/enclosures.json) · [复算 · Replay](02-coherence/local-minimum/README.md)

取不可约、均匀稳态、双向支持的连续时间链。将生成元按所选振荡模态的衰减率归一至 $r=1$。当 $\rho\ge1$ 且允许并列主导时，L1 确认一个严格局部极小点。其值 $1.01713290820<Y_*<1.01713290821$ 高于原问题要求的门槛。第 7 节的全支撑族从上方逼近。

For an irreducible chain with uniform stationarity and bidirectional support, fix the selected decay rate at $r=1$. The bound holds for weakly leading modes with $\rho\ge1$ within Euclidean distance $10^{-40}$ in all 306 directed rates, even if all 123 missing pairs open. This sufficient radius gives no global bound. The local minimum $1.01713290820<Y_*<1.01713290821$ exceeds one. The proof combines analysis with two interval checks sharing Arb and the input center.

## 08　材料表固定后，接法能提高多少整流比？ · Thermal rectification

[统一论文 U1.1 · Theorems 1–2, pp. 2, 5](08-rectification/unified-paper/paper/article.pdf) · [有限跨度 FC1 · Theorems 1–2, pp. 5–7](08-rectification/finite-contrast/paper/article.pdf) · [12 个设计 · Designs](08-rectification/finite-contrast/data/summary.csv)

在同一材料表内比较任意有限杆网与最优串并联接法。遍历材料表后，增益上确界为不超过温区数的最大奇数。温区数至少为三时，每张固定正表都留有严格间隙。FC1 给出九杆和十二杆例，扰动后重新优化同表分母。

For each library, compare finite networks with the best series–parallel device. Across libraries the sharp factor is the largest odd integer at most the number of bands. Every fixed positive table falls short for three or more bands. FC1 reoptimizes the benchmark after perturbations. Its guarantees concern steady heat-rate ratios, without a claim of energy savings.

[锐值的完整 Lean 证明 · Formal proof of the sharp factor](08-rectification/odd-bands/lean/OddSharp.lean) · [两材料的证明范围 · Two-law scope](08-rectification/two-materials/README.md) · [固定表间隙 · Written proof](08-rectification/odd-bands/contrast.md) · [误差界与检查 · Error bounds and checks](08-rectification/finite-contrast/audit/validation.md)

## 01　按供给行收费的运输 · Fixed-charge transportation

[Priced cancellations in fixed-charge transportation with source fees · S5, Theorem 1, p. 1](01-transport/quantitative-improvement/paper/PFCTS-S5.pdf) · [参数与证明依赖 · Certificate](01-transport/quantitative-improvement/Certificate.md) · [复算 · Replay](01-transport/quantitative-improvement/README.md)

完整二分图上正有理供需精确平衡，可分流，每个正单元只收一次所在行的非负有理固定费。S5 给出的确定性费用上界为 $(4/3-10^{-7})\mathrm{OPT}$。固定参数下算术次数强多项式，位成本多项式。14 条 Lean 声明验证辅助步骤。

S5 assumes complete adjacency, balanced positive rational margins and divisible flows. Each used cell incurs only its row’s nonnegative rational fee. The deterministic cost bound $(4/3-10^{-7})\mathrm{OPT}$ improves the theoretical guarantee in [S4.1](01-transport/strict-improvement/README.md). The constants are enormous. The [14 Lean lemmas](01-transport/quantitative-improvement/proof/Priced.lean) cover selected steps. The [S3 solver](01-transport/joint-comparison/README.md) has its own guarantee. No practical speed or cost improvement has been measured here.

## 02　主导振荡至少需要多少状态？ · Leading Markov oscillations

[十一态必要条件 · S4.1, Theorems 1–2 and Proposition 3, pp. 1–2](02-coherence/spectral-conditions/paper/main.pdf) · [74 条证书 · Certificates](02-coherence/spectral-conditions/cert.json) · [联合复算 · Joint checks](02-coherence/spectral-conditions/README.md)

有限不可约跳跃链的稳态均匀，边支持双向。目标根为 $-r+i\omega$，$\rho=\omega/r$，$Y=\sigma r/\omega^2$，其中 $\omega>0$，$\sigma$ 为稳态熵产率。要求振荡对主导且 $Y<1$ 时，门槛 $\rho\ge1$ 的最少态数仍在 11 至 19 之间。[较高门槛研究 S3.1](02-coherence/leading-oscillations/paper/main.pdf)针对 $\rho\ge5/4$，另有[22 态整数见证](02-coherence/leading-oscillations/proof/witness.md)。

For irreducible chains with uniform stationarity and bidirectional support, at most one conjugate pair on eleven states can satisfy $\rho\ge1$ and $Y\le1$, counting multiplicities. The minimum size for leading pairs with $\rho\ge1$ and $Y<1$ remains open between 11 and 19. The 22-state example belongs to the higher threshold. For S4.1, run the two certificate checks together in the supplied order.

## 复算与版本 · Checks and versions

解压版本包后，在下列相对目录执行。保留 Python 断言。命令核验证书和计算步骤，书面论证见论文。

Run these commands in the indicated directories of the release archive with Python assertions enabled. They check the supplied evidence. The articles give the general arguments.

| 目录 · Directory | 命令 · Command | 依赖 · Requirements |
|---|---|---|
| 仓库根目录 · Repository root | `python -B verify_manifest.py` | Python |
| [振荡 L1 · Local minimum](02-coherence/local-minimum/) | `python -B replay.py` | Python 3.10+ · python-flint 0.9.0 |
| [U1.1](08-rectification/unified-paper/) | `python -B -S checks/exact.py` | Python |
| [FC1](08-rectification/finite-contrast/) | `python -B -S checks/replay.py`<br>`python -B -S checks/polynomial.py` | Python 3.10+ |
| [PFCT-S S5](01-transport/quantitative-improvement/) | `python -B replay.py` | Python 3.11+ |
| [振荡 S4.1 · Oscillations](02-coherence/spectral-conditions/) | `python -B replay.py` | Python 3.10+ · python-flint 0.9.0 |
| [振荡 S3.1 · Higher threshold](02-coherence/leading-oscillations/) | `python -B replay.py` | Python 3.10+ · python-flint 0.9.0 |

| 版本 · Release | 本版收录 · Included work | 该批首次公开提交 · First public commit of this increment |
|---|---|---|
| [v1.9.0](https://github.com/lzq49775-lgtm/theory-records/releases/tag/v1.9.0) | 02 · L1 | [`3d78ba67`](https://github.com/lzq49775-lgtm/theory-records/commit/3d78ba67895a794f3f6c6c117bdd54c36dc47e90) |
| [v1.8.0](https://github.com/lzq49775-lgtm/theory-records/releases/tag/v1.8.0) | 01 · S5 | [`84d48ff7`](https://github.com/lzq49775-lgtm/theory-records/commit/84d48ff735611ec003c898693103ce3038d4a7ca) |
| [v1.7.0](https://github.com/lzq49775-lgtm/theory-records/releases/tag/v1.7.0) | 08 · FC1 | [`e2caddee`](https://github.com/lzq49775-lgtm/theory-records/commit/e2caddeef7f3e65f378dc73ece9f30e3cc0d3a26) |
| [v1.6.0](https://github.com/lzq49775-lgtm/theory-records/releases/tag/v1.6.0) | 01 · S4.1 | [`a85d30da`](https://github.com/lzq49775-lgtm/theory-records/commit/a85d30da4eaadad5e8563e4520866fee91cf5d06) |
| [v1.5.0](https://github.com/lzq49775-lgtm/theory-records/releases/tag/v1.5.0) | 08 · U1.1 / 02 · S4.1 | [`a90bc05d`](https://github.com/lzq49775-lgtm/theory-records/commit/a90bc05d372676e82689c51d174e4beb34b4427b) |
| [v1.4.0](https://github.com/lzq49775-lgtm/theory-records/releases/tag/v1.4.0) | 08 · TM1 | [`e4819911`](https://github.com/lzq49775-lgtm/theory-records/commit/e481991118d9a7004c6a5c332fb637033c42583b) |
| [v1.3.0](https://github.com/lzq49775-lgtm/theory-records/releases/tag/v1.3.0) | 01 · S3 / 02 · S3.1 / 08 · r4 | [`db8201dc`](https://github.com/lzq49775-lgtm/theory-records/commit/db8201dc87aac2c518545f5e831ede5e8875c263) |

引用请列明论文题名、章号、定理或设计、所用版本及提交，并保留实际贡献者与先例。维护账号仅标识合集维护者。

Cite the paper, chapter, theorem or design, version and commit. Credit the original contributors and sources. The account identifies the collection maintainer. See [CITATION.cff](CITATION.cff) and [分文件许可 · File-level rights](RIGHTS.md).