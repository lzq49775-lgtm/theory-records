# L1　来源、引用与权利边界

建议引用题名 *An 18-state Markov oscillator at a strict local minimum of dissipation cost*，注明 L1、定理 1、具体文件及所用公开版本的提交号。引用精确证书时可附文件 SHA-256。公开时间以正式发布记录为准。本说明不指定个人作者、机构、首创时间或权属顺序。

## 来源

- [Newton，命题 4](https://doi.org/10.5281/zenodo.25101246) 给出原问题。[Theory Records v1.1.0 第 02 章](https://github.com/lzq49775-lgtm/theory-records/tree/583dacc6e8848dacb10fdeb5f1a47c3d7dd364b9/02-coherence) 的 `08_Dominance` 与 `核验/TenState` 给出本说明引用的状态数上下界。本次沿用模型和整数范围。
- 本项目此前数值探索给出十八态支持和起始猜测。L1 以重新定位的 82 维中心为输入，独立检验方程和全部局部证书。探索程序、旧算例和外部审阅材料不属于本包。
- [Gu](https://doi.org/10.1103/zxw1-zdb7) 用模态均匀性因子讨论耗散与相干。[Burke 与 Overton](https://doi.org/10.1137/S0363012900367655) 研究多项式谱横坐标的变分分析。两者是背景文献。区间运算采用 [Arb](https://doi.org/10.1109/TC.2017.2690633)，通过 [python-flint](https://pypi.org/project/python-flint/0.9.0/) 调用。排版使用 [Typst](https://pypi.org/project/typst/0.15.2/) 及内置字体。
- 推导、代码、复验、写作和排版使用 AI 辅助。材料未经外部同行评议。

## 许可范围

© 2026 各相应权利人。限于 L1 新增、依法可授权的自有内容。程序 `replay.py` 和 `proof/*.py` 采用 [BSD-3-Clause](https://spdx.org/licenses/BSD-3-Clause.html)。本说明、README、英文数学说明及其 Typst 源文中的自有文字与编排采用 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)。再利用请按相应许可保留声明、注明来源和修改情况。

`proof/*.json` 记录本次计算的数值事实，对数学事实和方法本身不主张排他权。旧版材料适用其[原权利声明](https://github.com/lzq49775-lgtm/theory-records/blob/583dacc6e8848dacb10fdeb5f1a47c3d7dd364b9/RIGHTS.md)。第三方作品、软件、字体（含 PDF 内嵌子集）及其商标保留原有权利，不在本次授权范围内。