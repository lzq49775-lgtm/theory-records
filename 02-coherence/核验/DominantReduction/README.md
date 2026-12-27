# 十态的跨割电流、慢谱与相干比排除

记 $Q$ 为有限不可约连续时间跳跃链的后向生成元。要求双向支持，行和、列和均为零，稳态均匀。对非实本征值 $-r+\mathrm i\omega$ 取 $r,\omega>0$，设
$$
 \rho=\omega/r,\qquad Y=\sigma r/\omega^2,\qquad
 g=\frac{\min_{\lambda\in\operatorname{spec}(-Q)\setminus\{0\}}\operatorname{Re}\lambda}{r}.
$$
熵产率 $\sigma$ 以自然对数计，每条无向边计一次。弱主导等价于 $g=1$。有别的共轭对并列、实根并列或 Jordan 块，均允许。

**结果一。** 十态、$Y<1$、$\rho\ge1$ 和弱主导共同推出
$$
 \boxed{1\le\rho<1.15.}
$$
故在 $\rho\ge1.15$ 时，弱主导或严格主导的违反均至少需要 11 态。原[主导排除起点](../DominanceLower/README.md)为 $1.22$。这里没有排除 $1\le\rho<1.15$ 的全部十态链。结合[十九态见证](../../08_Dominance/README.md)，全段仍只能断言 $10\le N_{\min}\le19$。

**结果二。** 在整个 $\rho\ge1$ 上有独立于拓扑的有限误差判据。令 $z$ 为该后向本征向量，$I$ 为任意 $n$ 个状态，按 $\sum_{i\in I}|z_i|^2=1$ 归一化，$v=\|z_{I^c}\|_2$。若 $N=10$、$Y<1$、$v\le0.18$，且在 $I$ 上的读数与某个单位范数正多边形的欧氏距离不超过 $d$，则有下表的严格结论。允许状态重标及共同相位，不作平移。具体地，用 $I=\{i_0,\ldots,i_{n-1}\}$ 的某个排序，距离是 $\big(\sum_j |z_{i_j}-e^{\mathrm i(\theta+2\pi j/n)}/\sqrt n|^2\big)^{1/2}$。无须图上存在这些多边形边。

| $n$ | $d$ | 结论 |
|---|---:|---|
| 5 | 0.100 | $g<0.70$ |
| 6 或 7 | 0.065 | $g<0.99$ |
| 6 或 7 | 0.050 | $g<0.90$ |
| 6 或 7 | 0.015 | $g<0.75$ |
| 8 | 0.080 | $g<0.70$ |

这保证除常数和指定振荡对外另有更慢的本征值。该值属于模去常数、$\operatorname{Re}z,\operatorname{Im}z$ 所张成的不变空间后的商算子。不要求正交补不变，也未证明慢根一定为实数。

**结果三。** 在相同的十态与违反条件下，若 $v\le0.15$，可以完全放开相位。只须逐点检查 $\min_{i\in I}|z_i|\ge m$。

| $n$ | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---:|---:|---:|---:|---:|---:|---:|
| $m$ | .540 | .470 | .400 | .400 | .345 | .300 | .290 |
| 结论 | 不可能 | 不可能 | $g<.70$ | $g<.99$ | $g<.99$ | $g<.70$ | 不可能 |

结果一使用下面的跨割不等式和[傅里叶证明](High.md)，未调用结果二、三的数值结论。相干比落在其余区间的读数仍可直接使用后两项。区间工具与若干已证引理来自[十态前稿](../DominanceLower/README.md)第 2–4 节。本证明未使用前稿第 5–6 节的截断振幅方法，也不需要全相干比锐界的交点论证。

## 1　公开先例和本次增量

[Newton 原稿的最小态数命题](https://zenodo.org/records/25101246/files/Spectral_Counterexamples_to_Dissipation_Coherence_Bounds_in_Uniform_Stationary_Markov_Networks.tex)给出均匀稳态问题及 $5\le N_{\min}\le32$。本次通过公开 TeX 核对。[OpenAlex 的 Newton 正向引用查询](https://api.openalex.org/works?filter=cites:W7250328711)本次返回一条，即 [Goel 第 1 页及表 1](https://hexagonmath.org/pdf/2612.01799v1#page=1)，该文考察有界实信号、功率谱与一周期相关，并使用 32 态例。相关单环和固定读数对偶的先例另见已有逐文对照。

- [Gu](https://arxiv.org/pdf/2606.05498#page=5) 和 [Ma、Zhang、Gu 式 (22)](https://arxiv.org/pdf/2611.38858#page=6) 已处理振幅局域化、包围圆或等模情况。[Shiraishi](https://arxiv.org/abs/2609.34352) 已构造第二本征值与熵产脱钩的例子。
- [Mehta、Schulman](https://arxiv.org/abs/1909.12497) 研究双随机矩阵的割扩张与实部谱隙。[Kolchinsky、Ohga、Ito](https://arxiv.org/pdf/2304.01714#page=2) 研究非平衡谱相对于可逆谱的热力学扰动。[Nagayama、Kolchinsky、Ito 式 (3)–(6)](https://arxiv.org/pdf/2606.07263#page=2) 已用同型的 Schur 迹研究 OU 过程的非正规代价。下文只用该迹辅助约束跳跃链，实际熵产仍逐边计算。

有限检索使用 dissipation coherence、uniform stationary、Markov networks、minimal number of states、dominant mode、additive reversibilization、spectral gap、entropy production、nonreversible 和公开论文题名、DOI、引用索引等。未见这些来源给出下文按跨割偏置变化的三次不等式、把内部开路径代价与割两侧不同的模态乘子配合的排除法，或上述三项定量结论。检索没有证明优先权。未上传私稿。全部结果为手证加标量区间核验，未经过同行评议或端到端形式化。

## 2　把二维压缩行列式用于任意割

缩放时间使 $r=1$。以后用原速率，不除以十。每条无向边选定方向，写
$$
 b_e=(k_{ij}+k_{ji})/2,\qquad J_e=k_{ij}-k_{ji},\qquad
 x_e=J_e/(2b_e),\qquad S=10\sigma=\sum_e4b_e x_e\operatorname{atanh}x_e<10\rho^2 .
$$
不存在的边略去。由[十态前稿第 3 节](../DominanceLower/README.md)的 high 支撑，只需考虑 $1\le\rho<1.26$。在常数的正交补上令
$$
 A=-Q=B+K,\qquad B=B^*>0,\quad K^*=-K,\qquad
 \Delta=\operatorname{tr}(K^*B^{-1}K)-\sum_j b_j^2/a_j ,
$$
这里 $a_j+\mathrm i b_j$ 是 $A$ 的九个本征值，$b_j$ 与边交通量 $b_e$ 按下标区分。前稿第 4 节式 (4) 的推导给 $\Delta<1.88$。这一步只用 $a_j>0$ 和指定对对和式贡献 $2\rho^2$，尚无需 $g=1$。

反设 $g\ge\gamma$。复酉 Schur 基下记 $D_a=\operatorname{diag}(a_j)$，$D_w=\operatorname{diag}((a_j^2+b_j^2)/a_j)$，
$$
 P=D_a^{-1/2} B D_a^{-1/2},\quad
 R=D_w^{1/2}(\operatorname{Re}A^{-1})D_w^{1/2},\quad
 Z=B+K^*B^{-1}K=D_w^{1/2}R^{-1}D_w^{1/2}.
$$
$\operatorname{Re}$ 取自伴部分。沿用前稿的两个单位对角正定矩阵，$\det P=\det R$，$\operatorname{tr}R^{-1}-9\le\Delta/\gamma$。若
$$
 1/t+64/(9-t)>9+1.88/\gamma,\quad 1<t<9,
$$
则 $R$ 的最大本征值小于 $t$，设 $s=(9-t)/8$，前稿的对数支撑给 $\det P\ge t s^8$。具体地，令 $z_*=t/s$、$b_*=(z_*-1-\log z_*)/(z_*+1/z_*-2)$。函数 $\log y+b_*(1/y-1)+(b_*-1)(y-1)$ 在 $(0,z_*]$ 非负，导数乘 $y^2$ 是开口向下的二次式，在 1 处和 $(1,z_*)$ 中各有一个根。把 $R$ 的本征值除以 $s$ 后求和，与 $t,s,\ldots,s$ 比较即可。

设 $0<h<1$ 满足 $t s^8>h^2((9-2h)/7)^7$。若 $P$ 最小两个本征值的几何平均为 $w\le h$，余下七个的和至多为 $9-2w$，故行列式至多 $w^2((9-2w)/7)^7$。这在 $(0,1)$ 上递增，产生矛盾。由 $D_a,D_w\succeq\gamma I$，得到
$$
 Z\succ\alpha I,\qquad \lambda_1(B)\lambda_2(B)>p,
 \qquad \alpha<\gamma/t,\quad p<(\gamma h)^2 . \tag{1}
$$
这里本征值递增排列，$B$ 与 $P^{1/2}D_a P^{1/2}\succeq\gamma P$ 同谱。

| $\gamma$ | $t$ | $h$ | $\alpha$ | $p$ |
|---:|---:|---:|---:|---:|
| 1 | 2.930 | .299 | .341 | .089 |
| .99 | 2.940 | .297 | .336 | .086 |
| .90 | 3.054 | .275 | .294 | .061 |
| .75 | 3.287 | .236 | .228 | .031 |
| .70 | 3.382 | .220 | .206 | .023 |

对任意非空真子集 $I$，令 $n=|I|$、$f=\mathbf1_I-n\mathbf1/10$，$\kappa=\|f\|^2=n(10-n)/10$。用 $C$ 表示跨割交通量，并定义均方根偏置 $u$。
$$
 C=\sum_{e\in\partial I} b_e=f^*B f,\quad
 u^2=\frac{1}{C}\sum_{e\in\partial I} b_e x_e^2,\qquad
 L=\sum_{e\in\partial I} |J_e|/2\le Cu.
$$
将跨割边从 $I$ 指向外部，由守恒 $\sum_{\partial I}J_e=0$。向量 $Kf$ 在割两侧分别由跨割的 $J_e/2$ 按端点求和得到，允许整体符号不同。每侧坐标和为零，绝对值和至多 $L$，故每侧模平方和至多 $L^2/2$。因此 $\|Kf\|^2\le L^2$。

**二维压缩。** 取 $v_0=f/\sqrt\kappa$，若 $Kf\ne0$ 令 $w=Kf/\|Kf\|$。两者为实正交单位向量。任意实向量 $y$ 的二元 Gram 行列式满足
$$
 (v_0^*Bv_0)(y^*By)-|v_0^*By|^2
 \ \ge\ p(\|y\|^2-|v_0^*y|^2)\ \ge\ p|w^*y|^2 .
$$
第一步可在 $B$ 的本征基展开为各二阶子式平方乘本征值对积。故 $w^*B^{-1}w\le C/(\kappa p)$。在 $f$ 上测试 (1) 得到
$$
 \boxed{\quad C\left(1+\frac{C^2u^2}{\kappa p}\right)>\alpha\kappa .\quad} \tag{2}
$$
$Kf=0$ 时直接有 $C>\alpha\kappa$。记等式的唯一正根为 $C_0(u)$，随 $u$ 非增。特别地，弱主导时任意割都有 $C>.179\kappa$，因为 $.179(1+2.5\cdot .179^2/.089)<.341$。若跨割边全部可逆，则 $C>.341\kappa$。恢复单位后这两个下界均须乘 $r$。式 (2) 联合限制了跨割交通量和稳态电流。

## 3　割两侧不同的模态乘子

用 $[z_i,z_j]=\operatorname{Im}(\bar z_i z_j)$，$\ell=|z_i-z_j|$。给定 $\beta,T>0$，定义
$$
 H_\beta(\ell)=\inf_{0<x<1}\left(2\operatorname{atanh}x+\frac{\beta\ell^2}{2x}\right)
 =2(\operatorname{asinh}y+y\sqrt{1+y^2}),\qquad y=\sqrt\beta\,\ell/2.
$$
在 $I$ 内考虑有向代价 $c_{ij}=H_\beta(\ell)-T[z_i,z_j]$。以下假设所有内部简单有向环代价和非负，所有内部简单有向开路径代价和至少 $-P_0$，其中 $P_0\ge0$。注意前一条件只针对 $I$，不涉及跨割环。

设 $v=\|z_{I^c}\|_2$，$m\le\min_{i\in I}|z_i|$，$\lambda=T^2 v^2/8$。记 $\beta_i=\beta$ 在 $I$ 内、$\beta_i=\lambda$ 在外部。由 $Az=(1-\mathrm i\rho)z$，
$$
 \mathcal E=S+\operatorname{Re}\sum_i\overline{(\beta_i+\mathrm iT)z_i}(Az)_i
 = S+(\beta-T\rho)\|z_I\|_2^2+(\lambda-T\rho)v^2 . \tag{3}
$$
按边展开后 $J_e(\beta_i|z_i|^2-\beta_j|z_j|^2)/2$ 全局相消，先做该消去再分组。

**内部。** 按 $J_e>0$ 定向，贡献至少为 $J_e c_{ij}$，零净流边贡献非负。内部流不一定守恒。先扣去所有正流环，剩余无环流分解为源至汇的简单开路径。路径权重和等于内部正散度之和，即内部散度绝对值和的一半，至多 $L$。故内部贡献至少 $-P_0Cu$。

**外部。** 每条边除以 $b_e$ 后至少为 $4x_e^2+\lambda\ell^2-2T x_e[z_i,z_j]$。中点振幅至多 $v/\sqrt2$，故 $|[z_i,z_j]|\le v\ell/\sqrt2$。所取 $\lambda$ 配方后恰使该部分非负。

**跨割。** 令 $i\in I,j\notin I$，下面 $x=x_e$ 可带符号。除熵产外每条边除以 $b_e$ 后等于
$$
 \beta |z_i|^2+\lambda |z_j|^2-
 [\beta+\lambda+(\beta-\lambda)x]\operatorname{Re}(\bar z_i z_j)-2T x[z_i,z_j].
$$
用 $b_e/C$ 加权。令 $a$ 为割内端点 $|z_i|$ 的加权均方根，故 $a\ge m$。混合项绝对值的均值至多 $a v F$，由柯西和 $\sum b_ex_e=0$ 得
$$
 F=\sqrt{(\beta+\lambda)^2+[(\beta-\lambda)^2+4T^2]u^2}.
$$
因 $x\operatorname{atanh}x$ 关于 $x^2$ 凸，跨割熵产至少为 $4Cu\operatorname{atanh}u$。丢弃非负的 $\lambda |z_j|^2$。三组相加给出
$$
 \boxed{\mathcal E\ge C\,B_*(u,v),\qquad
 B_*=4u\operatorname{atanh}u-P_0u+
 \min_{a\ge m}(\beta a^2-a v F).} \tag{4}
$$
右端极小点为 $\max(m,vF/(2\beta))$。本节适用于任意均匀稳态的有限网络和任意非平凡割，状态数十仅在 $S=10\sigma$ 归一化中出现。它使用本征方程的逐点信息，单个全局二次型没有给出 (3) 的外部抵扣。

## 4　证明有限误差判据和无相位判据

本节固定 $\|z_I\|_2=1$，$\beta=14$。各 $n$ 对应的 $T$ 与用于所有内部环的最小振幅下界 $m_b$ 如下。

| $n$ | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---:|---:|---:|---:|---:|---:|---:|
| $T$ | 24 | 24 | 23.63 | 23.07 | 23.28 | 23.80 | 24 |
| $m_b$ | .540 | .470 | .347 | .343 | .312 | .273 | .290 |

**内部环。** 下面列出 [前稿第 2–3 节](../DominanceLower/README.md)的几何支撑以便复核。对正面积的 $k$ 边形定义 $A_C=\sum[z_i,z_j]$、$E_C=\sum\ell^2$、$q_C=\sum_{i\in C}|z_i|^2$、
$$
 h=\arctan(E_C/(2A_C)),\quad a=A_C/\sin(2h),\quad\eta=\pi/k,\quad
 d_k(h)=\max\left(0,\frac{\sin(h-\eta)\sin(2\eta-h)}{\sin(2\eta)\sin\eta}\right).
$$
则 $h\ge\eta$，$a\le q_C/(1+d_k(h))$。在 $\ell_0=2x_0/\sqrt{\beta(1-x_0^2)}$ 处取二次下界 $H_\beta(\ell)\ge U\ell+V\ell^2$，其中
$$
 U=4\operatorname{atanh}(x_0)/\ell_0,\qquad
 V=2[x_0/(1-x_0^2)-\operatorname{atanh}(x_0)]/\ell_0^2.
$$
由 $\sum\ell\ge2\sin h\sqrt{a\pi/h}$，得到
$$
 \frac{\sum H_\beta(\ell)}{A_C}\ge
 \frac{U\sqrt{\pi/(ah)}+2V\sin h}{\cos h}. \tag{5}
$$
代入 $q_C\le1-(n-k)m_b^2$，逐个 $3\le k\le n$ 验证至少一个 $x_0$ 的右端大于 $T$。负或零面积直接成立。对 $k=3,4,5,6,7,8$ 分别用 $x_0=.800,.798,.701,.607,.523,.452$，对 $k=9$ 用 $.392,.510,.590,.660$ 中最有利的一条。

**正多边形附近的开路径。** 在共同相位归零后写 $r_0=1/\sqrt n$、$\eta=\pi/n$、$z_j=e^{2\mathrm ij\eta}(r_0+\xi_j+\mathrm i\zeta_j)$，并记 $\epsilon_j=z_j-r_0e^{2\mathrm ij\eta}$，$\|\epsilon\|\le d$。设
$$
 \ell_j^0=2r_0\sin(j\eta),\qquad
 G_j=H_\beta(\ell_j^0)-T r_0^2\sin(2j\eta),
$$
$$
 U_j=H_\beta'(\ell_j^0)\sin(j\eta)-T r_0\sin(2j\eta),\qquad
 V_j=H_\beta'(\ell_j^0)\cos(j\eta)-T r_0\cos(2j\eta).
$$
由凸性和面积的精确展开，一条从 $i$ 到 $i+j$ 的边代价至少为
$$
 G_j+U_j(\xi_i+\xi_{i+j})+V_j(\zeta_{i+j}-\zeta_i)-T[\epsilon_i,\epsilon_{i+j}]. \tag{6}
$$
程序检查 $G_1>0$，且对所有 $2\le j<n$，
$G_j-\sqrt{2(U_j^2+V_j^2)}d-Td^2/2>0$。所以每条开路径只须考虑沿多边形正向的近邻边。设其中第 $i$ 条近邻边的指示量为 $t_i$，$L_0=\sum t_i$。因 $U_1<0$ 且 $\sum\xi_i=-\|\epsilon\|^2/(2r_0)\le0$，径向系数可减去均值。对指示向量的两个循环平移，用平行四边形恒等式得
$$
 \sum_i(t_i+t_{i-1}-2L_0/n)^2+\sum_i(t_i-t_{i-1})^2
 =4L_0(1-L_0/n)\le n.
$$
故 (6) 的线性损失至多 $a_n d$，其中 $a_n\ge\sqrt n\max(|U_1|,|V_1|)$。$n=5,6,7,8$ 分别可取 $11.70,8.46,8.14,7.77$。二次损失至多 $Td^2$。取 $m=r_0-d$、$P_0=a_n d+Td^2$。

**任意相位的开路径。** 对 $s=(|z_i|^2+|z_j|^2)/2$，中点模平方为 $s-\ell^2/4$。每条边的负代价至多
$$
 J(s)=\max_{0\le y\le1}\left(2T s y\sqrt{1-y^2}-H_\beta(2y\sqrt s)\right).
$$
$J$ 非负、凸、非降。确实，固定 $y$ 时 $H_\beta(2y\sqrt s)$ 的导数正比于 $\sqrt{1/s+\beta y^2}$，故该项关于 $s$ 凹。再用 $J(0)=0$。对给定的最小振幅下界 $m$，令 $s_0=m^2$、$s_1=(1-(n-2)m^2)/2$。沿简单路径，$s\in[s_0,s_1]$，且 $\sum(s-s_0)\le1-nm^2=2(s_1-s_0)$，因为各点入边、出边至多各一次。由割线界，可取
$$ P_0=(n-3)J(s_0)+2J(s_1). $$
程序对 $y$ 使用凹函数的一条上切线。浮点搜索只定位切点，验证用有理区间。

**结论。** 按 (3)，$\mathcal E<24-T-(T-\lambda)v^2$。这里 $10\rho^2-T\rho$ 在 $[1,1.26]$ 的最大值位于左端。程序对结果二、三的每行在 $0\le u<1$ 与指定的 $v$ 区间验证
$$
 B_*>0,\qquad C_0(u)B_*+(T-\lambda)v^2>24-T. \tag{7}
$$
与 (2)–(4) 矛盾，故必有 $g<\gamma$。$T=24$ 的三行只用 $C>0$、$B_*>0$ 及 $T>\lambda$，无需谱隙假设。结果一所需的不同归一化见[高相干部分](High.md)。

## 5　重放和限制

先运行 [前稿证书](../DominanceLower/verify.py)，再在本目录运行以下命令。前两个脚本只依赖标准库及前稿区间原语。后两个是独立实现，需 mpmath 1.3.0。

~~~powershell
python -B ../DominanceLower/verify.py
python -B verify_reduction.py
python -B verify_high.py
python -B recheck.py
python -B recheck_fourier.py
~~~

[第一套割证明](verify_reduction.py) · [高相干证明](verify_high.py) · [直接区间复查](recheck.py) · [复平面梯度复查](recheck_fourier.py) · 运行记录

主程序对角域使用分母 $10^{22}$ 的整数区间和前稿同一组泰勒界。割检验在分母 $10^9$ 的网格向外舍入并递归拆分矩形，$4u\operatorname{atanh}u$ 用前六个正幂级数项下界，在各矩形右端对三次式作整数二分。输出的 margin 是各终止矩形中通过的保守下界再取最小，以 $10^{-9}$ 为单位。不能当作实际最小裕量。复查脚本改用 mpmath 区间直接评估闭式支撑、分数运算消去三次方程正根，以及原平面上各端点梯度对复指数波的投影。两套实现共享数学论证。没有将未通过算例或数值寻优结果用于证明。
