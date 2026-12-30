# 十一态任意读数的主导性排除与跨割配对

**定理。** 有限不可约的十一态连续时间跳跃链满足双向支持，后向生成元 $Q$ 的行和、列和均为零。设 $Qz=(-r+\mathrm i\omega)z$，$r,\omega>0$，稳态熵产率 $\sigma$ 用自然对数，按无向边计一次。令
$$
 \rho=\omega/r,\qquad Y=\sigma r/\omega^2,\qquad
 g=\min_{\lambda\in\operatorname{spec}(-Q)\setminus\{0\}}\operatorname{Re}\lambda/r .
$$
则
$$
 \boxed{ \rho\ge 1.29,\quad Y\le1 \quad\Longrightarrow\quad g<1. }
$$

不限制任何振幅、相位或拓扑，允许衰减率并列和非平凡 Jordan 块。更慢的非零模态可以是实模态。新证段为 $1.29\le\rho\le1.35$。更高段直接引用[十一态原证明](../ElevenState/High.md)和复审（内部记录未收录），该处另有较强的 $g<.95$。结合十态独立复审（内部记录未收录），若要求指定振荡在全部非零谱中弱主导或严格主导，则相干比至少 1.29 的 $Y\le1$ 例至少需要 **12 态**。没有证明 12 态足够，也没有证明 1.29 最优。单就本结果而言，$1\le\rho<1.29$ 的十一态一般排除仍未解决。未改变[已有全范围](../../08_Dominance/README.md)的 $11\le N_{\min}\le19$。

## 新证段采用的论证

1. [谱与定位](Spectral.md)用二阶幂迹限制 Schur 对角衰减率的调和和，得到对实际电流方向呈仿射的跨割逆交通量上界。按环扣除矩阵迹时把辅助参数的允许上限从 .36 扩至 .625。按最小费用面积比选环，只余六至八点，另用第二谐波排除十一点环。
2. [配对与几何](Pairs.md)把跨割有符号偏置按流守恒配成两点零均值分布。若两边共享一个端点，反对称部分在割向量上的作用有 $1/\sqrt2$ 折减。若两个外端不同，它们共享外部振幅的平方和。两个内端用同一段势差及同一组傅里叶系数，能保留振幅、势差之间的交叉项。
3. [区间证书](Certificate.md)说明如何把环外总范数、两边权重不平衡度及成对平均绝对偏置以外的变量化为一元和二元二次式。对七点环、较大外部范数及负上界的剩余情形，使用[带横向余量的增广割](Exterior.md)。所有初始分区共端点，适用于 $Y=1$。

[低相干比方向判据与方法限制](Directions.md)另证，若 $1\le\rho<1.29$ 仍有十一态弱主导违反，则在 $r=1$ 归一化下，对任意单位向量 $f\perp\mathbf1$ 必须有 $f^*Bf+4\|Kf\|/(3\sqrt3)>.32-.11(\rho-1)$。一条带定向外部流的非主导链说明，仅靠不使用主导性、总熵产上限的全局仿射迹上界与文中逐方向 Schur 放松，即使遍历全部方向，也不能排除 $\rho=1$。

## 离线复算

在本目录运行以下命令，需 Python 3.10 以上及支持有符号 128 位整数的 GCC 或 Clang。复算只依赖本目录、[区间函数](../DominanceLower/verify.py)和[二进区间原语](../TenState/interval.hpp)。无需第三方 Python 包、网络或远端机器。

~~~powershell
python -B -X utf8 replay.py
python -B -X utf8 directions.py
~~~

[统一重放](replay.py)将源文件复制到本目录新建的临时子树，重新生成全部常数并在将 CRLF 归一为 LF 后逐字节比对 [params.txt](params.txt)，依次编译、运行两个程序。结果见[日志](certificate.txt)。也可以先依次运行 [geom.py](geom.py)、[matrices.py](matrices.py) 和 [transverse.py](transverse.py)，再按 [paired.cpp](paired.cpp) 和 [exterior.cpp](exterior.cpp) 文件头命令编译、运行。后两程序要一起使用。只运行第一项不能推出完整命题。此处重放覆盖新证段，前置高相干比和十态结果的复算命令见各自目录。

| 范围 | 严格通过的终止盒 |
|---|---:|
| 六点环的配对 | 6,685 |
| 七点环的配对 | 78,429 |
| 八点环的配对 | 79,398 |
| 七点环较大外部范数的负上界补充 | 16,444 |

[独立复审](../Gap129Review/README.md)指出了初稿势差权重上界的方向问题。当前稿和上述计数均已按正边起点为 0、负边起点为 $j$，$j>0$ 时系数 $(n-j)/n$ 的修订版重放。复审另用 72 位二进小数区间复核主证书。小相干比补充由 [directions.py](directions.py) 单独检查，见[补充日志](directions.txt)。

程序内浮点数只用于提议参数和平方根初值。接受使用区间下界和整数平方检查。不同工具链可能改变分盒数量。最小余量以 $2^{-38}$ 为单位，不能当成 $1-g$ 或 $Y-1$。手工推导与有限区间证书尚未端到端形式化。

## 查新和边界

先读[逐篇先例核验](../../README.md#与已知结果的关系)、[十九态及十态结果](../../08_Dominance/README.md)、[十态几何和双割](../TenState/README.md)、十态复审（内部记录未收录）、[十一态前证](../ElevenState/README.md)、[近圆周分析](../ElevenGeneral/README.md)和[近圆周复审](../NearReview/README.md)。再以 dissipation coherence、uniform stationary、dominant mode、minimum states、additive reversibilization、Schur、nonnormality、edge expansion 等通用词交叉检索公开材料。

- [Newton 命题 4](https://zenodo.org/records/25101246/files/Spectral_Counterexamples_to_Dissipation_Coherence_Bounds_in_Uniform_Stationary_Markov_Networks.pdf#page=5)的谱口径、[He 的固定读数对偶](https://worldresearchstate.com/research/papers/WRS-P009253/v/1/paper.pdf)均依上述本地逐篇核验采用。本次工具未直接载入这两个 PDF。固定读数取环支撑和一般最少态数问题已有先例。
- [Gu 的模态均匀性因子](https://arxiv.org/abs/2606.05498)、[Shiraishi 的一般稳态反例](https://arxiv.org/abs/2609.34352)、[Mehta 与 Schulman 的割与实部谱隙](https://arxiv.org/abs/1909.12497)、[OU 过程的矩阵耗散分解](https://arxiv.org/abs/2606.07263)属于相关背景。这里将矩阵迹作为辅助量，跳跃链熵产始终由真实跃迁率计算。
- 本地原稿中已有最小几何环、Schur 顺序估计、端点势及增广割。这里着重保留跨割正负配对的两端相合信息、二阶幂迹约束及配对内端间的整段势差。检索有限，未由阴性结果断言优先权。没有上传工作稿。


