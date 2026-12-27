# 十态排除与均匀稳态主导反例的十一态下界

设 $Q$ 是有限不可约连续时间跳跃链的后向生成元，双向支持，行和及列和均为零。稳态均匀。对每条无向边只计一次，用自然对数和 $k_B=1$ 计算
$$
 \sigma=\frac1N\sum_{i<j:k_{ij}>0}
 (k_{ij}-k_{ji})\log(k_{ij}/k_{ji}).
$$
令 $-r+\mathrm i\omega$ 是一个非实本征值，$r,\omega>0$。定义
$$
 \rho=\omega/r,\qquad Y=\sigma r/\omega^2,\qquad
 g=\min_{\lambda\in\operatorname{spec}(-Q)\setminus\{0\}}\operatorname{Re}\lambda/r .
$$
弱主导即 $g=1$，允许实部并列和非平凡 Jordan 块。

**定理。** 若 $N\le10$、$\rho\ge1$ 且 $Y<1$，则 $g<1$。因此要求弱主导或严格主导时，结合[十九态整数见证](../../08_Dominance/README.md)，最少态数满足
$$
 \boxed{11\le N_{\min}\le19.}
$$
该结论没有判定 11 至 18 态。去掉主导性时仍有[十态反例](../AllRangeReview/Graph.md)，其余谱含更慢实根。本证明不要求所选读数能被特定实验观测到。

## 证明路线

1. [前稿](../DominanceLower/README.md)第 2–4 节的 small 与 high 支撑排除 $N\le9$ 和十态 $\rho\ge1.26$。三条 trace 支撑给出十态的非正规性预算。结合[已有跨割谱引理](../DominantReduction/README.md)第 2 节，弱主导会强制任意割满足下述三次不等式。本次没有用前稿排除 $\rho\ge1.15$ 的分段结论。
2. 在全部状态上选一个使边代价与有向面积之比最小的几何环，允许它包含图上不存在的边。以最小比值 $t$ 作支撑高度后，环上每条边的代价都恰为某一对顶点势之差。因此能把所有内部边的贡献归结到跨割端点。详见[最小环、傅里叶预算和顶点势](Geometry.md)。
3. 对同一个端点同时估计振幅与势差，保留第一谐波以外各频率的不同代价。七态环还要扣除弦长相对于切向投影的横向余量。仅分开取最小振幅和最大势差会损失两者间的相位关系。
4. 先以最小环为割内集合。外部读数集中过强时，可以把势延拓到一个最大振幅外点，再对扩大的集合取割。两种割的逐边证明共用一组标量界。[两种割的矛盾与区间覆盖](Cuts.md)处理所有剩余参数。覆盖对象是归一化后的连续变量，图和转移速率均未离散化。

## 所用谱引理和数值前提

以下只处理 $N=10$，缩放时间使 $r=1$，反设 $Y<1$、$g=1$、$1\le\rho<1.26$。每条存在的边任选方向，令
$$
 b_e=(k_{ij}+k_{ji})/2,\qquad J_e=k_{ij}-k_{ji},\qquad u_e=J_e/(2b_e).
$$
取任意非平凡割，割内有 $m$ 点。定义
$$
 \kappa=m(10-m)/10,\qquad
 C=\sum_{\partial} b_e,\qquad q=C^{-1}\sum_{\partial}b_e u_e^2 .
$$
这里 $q$ 为跨割偏置的均方，$0\le q<1$。所用引理为
$$
 \boxed{ C\left(1+\frac{C^2 q}{\kappa\,p_*}\right)>\alpha\kappa,\qquad
          p_*=.089,\quad \alpha=.341. } \tag{1}
$$
为便于检查，概述依赖。限制到常数正交补，写 $A=-Q=B+K$ 为正定自伴部分与反自伴部分之和，谱为 $a_j+\mathrm i b_j$。前稿将守恒电流按环分解，在各环扣除常数投影，以三条支撑证明
$$
 \operatorname{tr}K^* B^{-1}K-\sum_j b_j^2/a_j<1.88 .
$$
跨割谱引理同时考察 $A$ 和 $A^{-1}$ 的 Schur 三角表示，给出 $Z=B+K^*B^{-1}K\succ\alpha I$ 及 $B$ 最小两个本征值之积大于 $p_*$。本次复核所需的参数为 $t_*=2.93,h_*=.299$，满足
$$
 1/t_*+64/(9-t_*)>9+1.88,\qquad
 t_*((9-t_*)/8)^8>h_*^2((9-2h_*)/7)^7,
 \qquad 1/t_*>\alpha,\quad h_*^2>p_*.
$$
以中心化示性函数 $f$ 测试，$\|f\|^2=\kappa,\ f^*Bf=C$。跨割净流为零，故 $Kf$ 在两侧分别零和，每侧的绝对值和至多 $C\sqrt q$，两侧合计 $\|Kf\|^2\le C^2q$。若 $Kf\ne0$，取其单位方向 $w$。由 $B$ 在 $f/\sqrt\kappa$ 和任意 $y$ 上的二阶 Gram 行列式至少为 $p_*|w^*y|^2$，可得 $w^*B^{-1}w\le C/(\kappa p_*)$。将这些界代入 $f^*Zf>\alpha\kappa$ 得 (1)。$Kf=0$ 时直接成立。

## 重放

从本目录运行。Python 3.10 以上只用标准库。C++ 需要支持有符号 128 位整数的 GCC 或 Clang。下列 PowerShell 命令中最后一行运行本地刚编译的证书。

~~~powershell
python -B ../DominanceLower/verify.py
python -B constants.py
g++ -std=c++17 -O3 -Wall -Wextra cover.cpp -o cover.exe
./cover.exe
~~~

[前置标量检查](../DominanceLower/verify.py) · [几何与矩阵检查](constants.py) · [常数表](table.txt) · [区间原语](interval.hpp) · [双割检查](cover.cpp) · 本次记录

第一项连带检查前稿的 radial 部分，本证明只依赖其中 small、high、trace1–3。几何脚本从前置程序导入分母 $10^{22}$ 的整数区间和初等函数界。双割程序使用分母 $2^{38}$ 的整数区间。浮点运算用于猜测切点，平方根猜测均经整数平方夹紧。每个接受分支均再用有向舍入区间检查。任何无法判定的分支必须继续拆分或使程序报错。无随机搜索或浮点容差充当证明。记录中的 margin units 是终止区间切线余量的保守下界，不能当作 $Y-1$ 的下界。这是手证与有限区间检查，尚未经独立同行评议或端到端形式化。

## 与先例的关系

- [Newton 的公开记录](https://doi.org/10.5281/zenodo.25101246)中的命题 4 和原范围 $5\le N_{\min}\le32$，依照本地逐文核验第 4 节对照。本轮未从网页工具重新打开其 TeX。[Gu](https://arxiv.org/abs/2606.05498)已明确研究读数局域化与模态均匀性。已有固定读数对偶、正多边形结构和单环证例见同一核验的第 1–3 节。
- [无负环与可行顶点势](https://courses.grainger.illinois.edu/cs473/sp2017/notes/G-mincostflow.pdf#page=8)是经典事实。[Mehta、Schulman](https://arxiv.org/abs/1909.12497)讨论双随机矩阵的一般割扩张问题。[Kolchinsky、Ohga、Ito](https://arxiv.org/abs/2304.01714)研究谱扰动与耗散。[Nagayama、Kolchinsky、Ito](https://arxiv.org/abs/2606.07263)研究 OU 模型的非正规代价。相关矩阵估计已在本地谱引理中使用。
- 本轮用公开题名及 Markov networks、uniform stationary、dissipation coherence、dominant eigenvalue、minimum states、nonreversible spectral gap、minimum cost cycles、reduced costs 等通用词检索。已查材料中未见对本问题用紧环势、七点横向投影与增广割联合排除十态的证明。有限检索不能确定优先权。本目录推导只涉及公开题目和本地证明，未上传私稿。
