# 原文核查与适用范围

复核基准日为 2026-12-31。文献检索覆盖 thermal rectification、steady Fourier conduction、optimal bilayer、multi-segment、geometry-independent、material diversity、contact area、topology 和 network 等组合，继以 DOI 或原题定位。下列序号对应英文稿第 14 页。只依赖可定位的原文或公开摘要，不作穷尽检索或独创性鉴定。

|来源和核见范围|原问题与本文的确切区别|
|---|---|
|[1] Shih 等，2015，[期刊原文](https://www.nature.com/articles/srep12677)，摘要及线性模型|双段且导热率随温度线性时，绝对整流比的理想限值为三。本文的 $C_3$ 使用三段温区、任意有限图及同表串并联的比值。两个三没有推导关系。|
|[2] Du 等，2023，[出版页](https://iopscience.iop.org/article/10.1088/1674-1056/acc78c)，摘要|研究多段中材料与几何非对称性。本文串并联类本身允许任意有限分段和自由几何，比较总热流。|
|[3] Wang、Zheng 与 Wang，2025，[出版页](https://iopscience.iop.org/article/10.1088/1361-648X/ae05e0)，摘要|该文从双段正反界面匹配讨论优化。两种材料仍可以用于很多杆。本文第 4 节的比较曲线同时控制全部串并联，并且给出最优链。|
|[4] Chenyang Lv，2026-09-17，[Research Square v1](https://doi.org/10.21203/rs.3.rs-11058050/v1)，[公开 PDF](https://assets-eu.researchsquare.com/files/rs-11058050/v1_covered_261361c7-f881-49a0-9318-87ccbbf59bbb.pdf) 定理 3.1、4.1，命题 5.1，附录 C 式 (41)–(42)|缩放积分包络控制绝对比值。双材料的充分条件依赖归一化原函数匹配温度。三种材料在一给定库内胜过其任意两种子库。本文允许跨表选择两行，且分母允许用全部行。附录 C 在三角剖分上作双场局部矩阵检验，是本文检验方法的直接先例。本文第 5 节对杆端状态的原函数割线求和，只证明有限图结论。按预印本 v1 引用。|
|[8] Vozel 与 Kitanovski，2025，[原文首页及摘要](https://pmc.ncbi.nlm.nih.gov/articles/PMC12630040/)|宏观界面形貌及接触热阻的数值分析。本文节点等温、无接触温降。|
|[9] Guo 等，2026，[出版页摘要与引言](https://www.sciencedirect.com/science/article/pii/S0017931026007519)，[DOI](https://doi.org/10.1016/j.ijheatmasstransfer.2026.129075)|接触面随热膨胀变化的薄壁装置，有限元考虑接触热阻。本文几何不随偏置变化，不能把几何变化造成的效应计入拓扑因子。|

## 最接近的双材料充分条件

Lv 式 (13)–(15) 以 $P_b=K_b/K_b(L)$、$P_1(\tau)+P_2(\tau)=1$ 定义匹配温度，要求导热率比在两侧由同一阈值分隔，可交换两行。本文第 7 页先证明 $1<\tau<L-1$。第一带的 $I/D$ 为 $t z^n$，最后一带为 $z^n/t$。若 $n\ge2$，倒数第二带为 $z^{n-2}/t$，由 $tz<1$ 严格大于第一带。若 $n=1$，奇偶两种倒数第二带都是 $1/(tz)$，仍严格大于第一带。两种方向均不满足充分条件。失去充分条件本身不能证明非串并联优势，真正的下界来自第 8–10 页的守恒构造。

## 项目既有工作

- [5] [固定基线](https://github.com/lzq49775-lgtm/theory-records/tree/583dacc6e8848dacb10fdeb5f1a47c3d7dd364b9/08-rectification) 中 `core/paper/fixed.tex` 的 “Two materials on three bands” 给出原始八杆温度和流量。U1.1 以重算的几何乘子和温度作输入，核出双向热流守恒及容许漏热。`core/NetworkLimit.lean` 和 `core/CountBands.lean` 给原上界。`core/Sharp.lean`、`core/paper/design.tex`、`three-bands/ThreeSup.lean` 及 `three-bands/review/ThreeFinite.lean` 分别定位偶数、三带和有限化。
- [6] [r4](https://github.com/lzq49775-lgtm/theory-records/tree/347499b15b14dd1dad15261b35f61180f64f5195/08-rectification/odd-bands) 第 4 节末级直连试验为三材料表所用。固定表间隙证明见第 6、7 节与 `contrast.md`。U1.1 第 5 节重写全证，第 7 节说明三行、两行截断条件的不同。
- [7] [TM1](https://github.com/lzq49775-lgtm/theory-records/tree/72baeb98084f04a41f289d63fdb94929bc20a517/08-rectification/two-materials) 的定理 1、命题 2、表 2 对应 U1.1 的两行限制、附录 A 和第 12 页有限例。首次日期见 [NOTICE](../NOTICE.md)。
