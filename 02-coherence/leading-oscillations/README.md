# 十一态主导振荡的谱间隙与二十二态整数例

[15 页英文稿](paper/main.pdf) · [Typst 源码](paper/main.typ) · [来源和界限](sources.md) · [严格主导的整数例](proof/witness.md) · [许可和引用](../../RIGHTS.md)

后向行生成元 $Q$ 表示有限不可约连续时间跳跃链，行和与列和均为零，支持双向。稳态均匀，熵产率 $\sigma$ 按无向边计一次并使用自然对数。对非实特征值 $-r+i\omega$，令 $\rho=|\omega|/r$、$Y=\sigma r/\omega^2$，以 $g$ 表示全部非零谱点的最小衰减率除以 $r$。

**定理 1**　在十一态、$\rho\ge 5/4$ 且 $Y\le1$ 时，$g<0.999$。弱主导要求 $g=1$，允许并列、重根或 Jordan 块。严格主导还要求指定共轭对简单，其余非零谱的衰减率均大于 $r$。在 $Y<1$ 时两种最少态数满足

$$12\le N_{\rm w}(5/4)\le N_{\rm s}(5/4)\le22.$$

[27 边整数网络](proof/net22.json)给出严格主导例，$1.25021957<\rho<1.25021993$、$0.99910521<Y<0.99910564$，最慢竞争衰减率与 $r$ 的比值在 $(1.00018825,1.00018858)$。门槛 1 的最少态数区间仍为 11 至 19。没有确定最小值，也没有证明弱、严格主导的最小值相等。

## 证明分工

| 范围 | 证据 |
|---|---|
| $1.25\le\rho\le1.35$ 的十一态排除 | 第 3–7 节的循环几何、迹预算、有序行列式及跨割二次型归约。[角度](proof/trace.py)、[100 段有理比较](proof/tilt.py)和[环长与几何](proof/geometry.py)检查其常数与连续区间 |
| 矩阵系数和符号 | [有理数证书](proof/matrices.json)覆盖 47 个盒。对 14,316 个实对称矩阵，[特征多项式判据](proof/verify.py)和[整数 Schur 消元](proof/integer.py)分别证明正定。两者共用归约、组装和 384 位初始球区间 |
| 高段和更小网络 | 直接使用本版保留的 [ElevenState](../核验/ElevenState/README.md) 在 $\rho\ge1.35$ 的 $g<0.95$ 与 [TenState](../核验/TenState/README.md) 的十态及以下排除。旧的 [19 态例](../08_Dominance/README.md)适用于门槛 1 |
| 严格上界 | 第 8 节和[整数核验](proof/witness.py)检查平衡、连通性、对数区间和全部 21 个非零根的互不相交圆盘 |
| 负对照与数值诊断 | [独立根隔离及错误输入](proof/controls.py)、[100 个平衡网络与逐矩阵标量对照](proof/audit.py)。浮点诊断只用于查错 |

这是书面证明与可复算证书的组合。程序核验有限证书，连续归约由人工阅读论文审查。没有端到端 Lean 证明。第 9 节的探索性搜索不提供排除依据。

本仓库首次公开的英文稿为 S3.1。[第 4.4 节的修订说明](Correction.md)针对先前未发布的草稿。大权重分支将原不等式整体乘以 $7/9$，得到 $0.3384612>0.336$。[独立有理数检查](proof/coefficients.py)复算两个分支及全部 100 个区间。

## 重放

从本目录执行，保留断言。实测 Python 3.13.5、python-flint 0.9.0，附加诊断使用 NumPy 2.3.3。单独运行整数例只需 Python 3.10 或更新版本的标准库。

~~~sh
python -B proof/witness.py
python -B replay.py
python -B replay.py --audit
~~~

第二条命令同时执行两种正定性检查和整数例。第三条再执行数值诊断，预期末行为 `PASS all requested checks`。旧版有序行列式单项判据在本版的[原路径](../ordered-determinant/)，可执行 `python -B ../ordered-determinant/determinant.py`。旧依赖见[第 02 章](../README.md)，以上命令不调用搜索程序或优化器。可在单独副本内用 Typst 0.15.1 运行 `typst compile paper/main.typ paper/main.pdf`。时间戳和字体版本会影响 PDF 字节。

## 学术引用

引用请写明 *How small can a leading low-dissipation Markov oscillator be?* 定理 1、所用区间或表 2 的整数例、版本、完整提交和原始来源。参照 [Newton，命题 4](https://doi.org/10.5281/zenodo.25101246)及 [v1.1.0 第 02 章](https://github.com/lzq49775-lgtm/theory-records/tree/583dacc6e8848dacb10fdeb5f1a47c3d7dd364b9/02-coherence)。维护者 [lzq49775-lgtm](https://github.com/lzq49775-lgtm)。新增原创 Python 采用 [BSD-3-Clause](../../LICENSES/BSD-3-Clause.txt)，新增原创文字、自制表格、排版源稿及证书中的原创编排采用 [CC BY 4.0](../../LICENSES/CC-BY-4.0.txt)。历史记录、第三方材料与内嵌字体保留原有权利。研究使用 AI 辅助，未经外部同行评议。
