# 十一态主导振荡与近圆周读数的定量排除

**结果。** 在十一态均匀稳态链中，指定振荡满足 $\rho\ge1$ 和 $Y\le1$ 时，若有一组读数的振幅在等模值上下 1% 以内，且余下读数的总欧氏范数至多 0.01，就必有衰减更慢的非零模态。允许这十一点上**每一个读数都非零，振幅两两不同**。相位任意，组内不要求有环边。归一化和依点数而变的较宽界见下。

这是对[恰好等模加零读数](../ElevenState/Circle.md)的定量扩展。还得到对任意振幅有效的[两条谱约束](Spectral.md)，以及对内外熵产联合使用的[环与开路径估计](Angles.md)。没有排除所有十一态链，也没有构造十一态反例。沿用十态复审和[十九态见证](../../08_Dominance/README.md)，全范围的最少态数界仍为 $11\le N_{\min}\le19$。

## 1　条件与数值界

设 $Q$ 为后向生成元，链有限不可约、双向支持、行列和均为零。令 $Qz=(-r+\mathrm i\omega)z$，$r,\omega>0$，$\sum_i |z_i|^2=1$。定义
$$
\sigma=\frac1{11}\sum_{i<j:k_{ij}>0}(k_{ij}-k_{ji})\log(k_{ij}/k_{ji}),\quad
\rho=\omega/r,\quad Y=\sigma r/\omega^2,\quad
g=\min_{\lambda\in\operatorname{spec}(-Q)\setminus\{0\}}\operatorname{Re}\lambda/r.
$$
若存在非空子集 $I$，令 $n=|I|$。取下表的 $D,v$，条件是
$$
 \max_{i\in I}|\sqrt n\,|z_i|-1|\le D,\qquad
 \Big(\sum_{j\notin I}|z_j|^2\Big)^{1/2}\le v . \tag{1}
$$

| $n$ | $D$ | $v$ | 假设 $\rho\ge1,Y\le1$ 下的结论 |
|---:|---:|---:|---|
| 1–4 | .080 | .080 | $g<1$ |
| 5 | .040 | .040 | $g<1$ |
| 6 | .016 | .016 | $g<1$ |
| 7、8 | .010 | .010 | $g<1$ |
| 9 | .025 | .025 | $g<1$ |
| 10 | .060 | .080 | $g<1$ |
| 11 | .100 | 0 | $g<1$ |

$n=1$ 被零质心排除，因为 $.92>\sqrt{10}\cdot .08$。对 $n=2,3,4,10,11$，本证明在 $1\le\rho\le1.35$ 内还排除了满足 (1) 的**任意**非实模态。超出此段只沿用已有高相干比结果，不把后一个结论外推。$n=11$ 时外部范数自动为零。并列和非平凡 Jordan 块都允许。

检查给定 $z$ 时，各 $n$ 只需取振幅最大的 $n$ 点，表中内点振幅下限均严格大于外部范数上限。一个更简洁的必要条件是，任何弱主导违反的读数都满足
$$
\min_{\varnothing\ne I\subseteq[11]}
 \left\|\,|z|-\mathbf1_I/\sqrt{|I|}\,\right\|_2
 >\frac{.01}{\sqrt8}.
$$
若不然，对实现极小值的 $I$，每个内点的相对偏差至多 $.01\sqrt{n/8}$，外部范数至多 $.01/\sqrt 8$，逐行落入上表。此式未主张最优。

## 2　把读数限制化成三个标量

缩放时间使 $r=1$。不除以点数，$S=11\sigma\le11\rho^2$。每条边任取方向，记 $b_e=(k_{ij}+k_{ji})/2,\ x_e=(k_{ij}-k_{ji})/(2b_e)$，$J_e=2b_e x_e$，$\ell_e=|z_i-z_j|$，$[z_i,z_j]=\operatorname{Im}(\bar z_i z_j)$。按内部、跨割和外部分组，分别以下标 $i,c,o$ 表示每组上如下总量的部分和，
$$
 S=\sum 4b_e x_e\operatorname{atanh}x_e,\quad Z=\sum b_e x_e^2,\quad
 \mathcal D=\sum b_e\ell_e^2=1,\quad W=\sum J_e[z_i,z_j]=\rho .
$$
末两式由本征方程和守恒给出。记 $C=\sum_\partial b_e$，$u=\sqrt{Z_c/C}$。当 $n=11$ 取 $C=u=0$。令 $m=(1-D)/\sqrt n$，有 $C\le1/(m-v)^2$。由幂级数和 Jensen，
$$
 S_c\ge C H(u),\qquad H(u)=4\sum_{j=1}^6 u^{2j}/(2j-1).
$$

[角度证明](Angles.md)对每条支撑行 $(\epsilon,\beta,T,P)$ 给出
$$
 S_i-4\epsilon Z_i+\beta\mathcal D_i-T W_i\ge -P C u,\qquad \epsilon\in\{0,1\}.
$$
在 $I$ 上将本征方程乘以 $\overline{(\beta+\mathrm iT)z_i}$，取实部并求和。净流守恒消去 $\sum J_e(\beta_i|z_i|^2-\beta_j|z_j|^2)/2$，其中 $\beta_i=\beta\mathbf1_I(i)$。跨割方向从内到外，得到
$$
 (\beta-T\rho)\|z_I\|^2
 =\beta\mathcal D_i-TW_i+
 \sum_\partial b_e\{\beta |z_i|^2-(1+x_e)
 [\beta\operatorname{Re}(\bar z_i z_j)+T[z_i,z_j]]\}.
$$
程序验证 $\beta m>v\sqrt{\beta^2+T^2}$。所以用 $|z_j|\le v,\ 0<1+x_e<2$ 后，关于内点振幅的二次下界在 $[m,\infty)$ 上非降。由 $\sum_\partial b_e x_e=0$ 得
$$
 \boxed{
 S_i-4\epsilon Z_i\ge s_\epsilon
 :=(T\rho-\beta)-v^2(T\rho-\beta)_+
   +C\{R-Pu\},\quad
 R=\beta m^2-mv\sqrt{\beta^2+T^2}.} \tag{2}
$$
七点时还有[利用角偏差的一行加强](Angles.md)。每行仅用其明示参数。

## 3　熵产与谱的必要条件

在常数的正交补写 $A=-Q=B+K$ 为正定自伴部分和反自伴部分之和，谱为 $a_j+\mathrm i b_j$。记
$$
 M_K=\operatorname{tr} K^*B^{-1}K,\qquad
 \Delta=M_K-\sum_j b_j^2/a_j,\quad
 a=2-4/n,\quad b=2+4/n .
$$
按[已有分组估计第 4 节](../ElevenState/Circle.md)，$M_K\le aZ_i+2Z_c+bZ_o$。该步只用 $\sum J_e(e_i-e_j)=0$ 在每边的 $e_i+e_j$ 上统一减去 $2\mathbf1_I/n$，与振幅相等无关。指定对贡献 $2\rho^2$，用 $4Z_o\le S_o$，$Z_c=Cu^2$ 和 (2)，对每行或每行对得到
$$
\begin{aligned}
0&\le11\rho^2-s_0-CH(u),\\
4\Delta&\le(11b-8)\rho^2-(b-a)s_0-a s_1-C\{bH(u)-8u^2\}. \tag{3}
\end{aligned}
$$
若 $g=1$，应用[谱证明](Spectral.md)第 1、2 节，记 $\kappa=n(11-n)/11,\ c=C/\kappa,\ k=Cu/\sqrt\kappa$。在 $n<11$ 时，
$$
 k^2\le3\ \Longrightarrow\
 \Delta\ge4(1-c)-4(c-1/8+2k/\sqrt3),\qquad
 t_8 c(1+k^2/p_{10})>1-77v^2/n . \tag{4}
$$
第二个式子的参数从 (3) 提供的 $\Delta$ 上界取得。该式允许 $I$ 的中心化示性函数不垂直于指定本征平面。第一式对任意振幅成立。

## 4　覆盖与复验

[程序](cover.py)在 $(C,u,\rho)$ 上覆盖 $[0,\lceil1/(m_- -v)^2\rceil]\times[0,1]\times[1,1.35]$，$m_-$ 为 $m$ 的有理下界，$n=11$ 只取 $C=0$。对 $H(u)$、$bH(u)-8u^2$ 分别在每个盒的 $u$ 中点作下切线，二者均凸。固定支撑行后 (3) 的右端关于 $C,u$ 各自仿射，关于 $\rho$ 凸，在盒子顶点取最大后再对支撑行取最小。七点额外行的损失先统一上界。若无 $\epsilon=1$ 的支撑，仅用第一式，必要时另用 $4u^2-Pu\ge-P^2/16$。其余情形先查 (4) 左式，再以 $\Delta$ 上界向上取整至 $10^{-4}$ 检查右式。尚未判定的盒必须继续细分或报错。所有不等式均覆盖 $Y=1$。

本目录用 Python 3.10 以上标准库，运行以下命令即可同时重放角度与覆盖。

~~~powershell
python -B cover.py
~~~

仅复算七点时用 `python -B cover.py 7`。输入为[前置区间原语](../DominanceLower/verify.py)和[角度参数候选](../ElevenState/circle.txt)，[新区间检查](angles.py)逐行重新验证所用不等式。三角函数与反双曲正切取 $10^{22}$ 分母的整数包围，切点与开路径常数可由浮点猜测，接受步骤用区间或精确分数。所有平方根上界以整数平方复核或由已核区间原语生成。

[重放记录](certificate.txt)末行应为 `PASS unequal amplitudes`。下表列出各类终止盒。小数均为有理数，计数不代表排除域体积或最优裕度。未做端到端形式化或同行评议。

| $n$ | 熵产矛盾 | 负迹上界 | 有序 Schur 估计 | 压缩及行列式 |
|---:|---:|---:|---:|---:|
| 2、3、4、10、11 各自 | 1 | 0 | 0 | 0 |
| 5 | 8 | 0 | 3 | 2 |
| 6 | 57 | 0 | 15 | 30 |
| 7 | 1241 | 0 | 15 | 1136 |
| 8 | 292 | 0 | 3 | 241 |
| 9 | 33 | 0 | 5 | 10 |
