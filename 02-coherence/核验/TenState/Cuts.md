# 两种割的矛盾与区间覆盖

沿用[定理与谱引理](README.md)及[最小环证明](Geometry.md)的记号。下面的 $J$ 是非负实数乘子，带下标的 $J_e$ 是净流。表中常数对应 [table.txt](table.txt)。

## 1　同一端点的振幅与势差

给定 $J>0,\ 0\le u\le U_0\le2$，对环内每个点 $i$，定义
$$
 m_0=r_0 c_-,\qquad e_0=r_0x+C_rR,\qquad
 m_1=\begin{cases}
 m_0 & J\ge 24 r_0 Z U_0,\\
 r_0+e_0 & \text{其余}.
 \end{cases}
$$
有联合下界
$$
\begin{aligned}
 J|z_i|-u|\phi_i| &\ge \Psi(J,u;U_0),\\
 \Psi(J,u;U_0)&=Jm_0-uP_*
 -x\sqrt{J^2 r_0^2+u^2 b_*^2}
 -Zr_0\sqrt{J^2+u^2\,24^2 m_1^2}
 -R\sqrt{J^2 C_r^2+u^2 A_r^2}.
\end{aligned}\tag{9}
$$
证明时把 $i$ 编为 0，记 $y=y_0$，$\delta_0=r_0c_0$。以 $y$ 的单位方向对 $|y+\delta_0|$ 作支撑，并将平移引起的 $t[\delta_0,y]$ 一起估计。两个实线性泛函的方向垂直，故
$$
 J|z_i|-u|\phi_i|\ge J|y|-Zr_0\sqrt{J^2+u^2\,24^2|y|^2}-u|\phi_i^\circ|.
$$
$y=0$ 时该式直接成立。若 $J\ge24 r_0 Z U_0$，前两项合成后对 $|y|$ 单调非降，斜率至多为 $J$。由 $|y|\ge m_0+r_0\sum_{k=2}^{n-1}\operatorname{Re}c_k$，可在 $m_0$ 处减去 $Jr_0\left|\sum_{k=2}^{n-1}\operatorname{Re}c_k\right|$。另一种情形直接用 $|y|\le r_0+e_0$ 控制根号。代入几何证明式 (8)，对第二频率和其余频率分别将实部、虚部作柯西估计，得到 (9)。

在程序中，$m_0$ 向下取界，$Z,x,R,P_*,b_*$ 用上界。第一种情形的单调性对较小的 $m_0$ 仍有效。$m_1$ 按该区间上的最坏值选择，所以整段 $0\le u\le U_0$ 用同一支。

## 2　把割内集合增加一个点

令 $\mu=\max_{j\notin I}|z_j|$，选一个取到最大值的点 $a$。由 $v<.305$，所有从环到 $a$ 的边及其反向均有
$$
 g_{ia},\,g_{ai}\ \ge\ D_\mu(|z_i|-\mu),\qquad
 D_\mu=(7.2-7\mu-48\mu^2)_+ . \tag{10}
$$
首先 $H(l)\ge2\sqrt{14}\,l$，而 $|[z_i,z_a]|\le\mu l$，故这些边的代价非负。对 $|z_i|>\mu$，置 $d'=(|z_i|-\mu)/l$，$0<d'\le1$。由平面三角形面积恒等式，
$$
 4[z_i,z_a]^2/l^2=(1-d'^2)\big((2\mu+d'l)^2-l^2\big).
$$
用几何证明中的 $H(l)/l\ge U+Vl$，在 $0\le\mu\le.305,\ 0\le d'\le1,\ 0\le l\le\sqrt2$ 上用 [constants.py](constants.py) 的 extension 验证
$$
 \max_{U,V}(U+Vl)-D_\mu d'>
 12\sqrt{(1-d'^2)\big((2\mu+d'l)^2-l^2\big)_+}.
$$
此处 $l\le\sqrt2$ 来自全图平方和为 1。程序先查左侧为正再平方，分母 $10^6$，切点 $100x_*=1,5,\ldots,77$。故 (10) 成立，也可把 $D_\mu$ 换成任一 $0\le D\le D_\mu$。

由 (2)，所有
$[\phi_i-g_{ia},\,\phi_i+g_{ai}]$ 的交集非空。可以将 $\phi_a$ 取为交集中最接近零的点。取 $D=D_{\mu_+}$ 的向下舍入值，$\mu_+$ 为 $\mu$ 的上界。由 (9)、(10)，
$$
 |\phi_a|\le P_a=\max(0,D\mu_+-\Psi(D,1;1)).\tag{11}
$$
这里待用的 $D$ 为正，亦可把 (9) 连续延拓到 $J=0$。因而在 $I^+=I\cup\{a\}$ 内所有边仍满足差分约束，原环的势保持不变。证书对每个参数区间任选 $I$ 或 $I^+$ 即可，二者之一产生矛盾便足够。

## 3　跨割逐边展开

用 $F$ 表示选定的割内集合，$m=|F|$，令 $v_F=\|z_{F^c}\|_2$。若 $F=I$，则 $v_F=v$，外部最大振幅为 $\mu$。若 $F=I^+$，则 $v_F=\sqrt{v^2-\mu^2}$，直接以 $v_F$ 上界外部最大振幅。以下分别将 $v_F$ 的下界、上界记为 $v_-,v_+$，外部最大振幅上界记为 $M$。取
$$
 T_o\in\{19,20,22,23\},\qquad \lambda=T_o^2v_+^2/8,\qquad
 (\beta_i,T_i)=\begin{cases}
 (14,t)&i\in F,\\
 (\lambda,T_o)&i\notin F .
 \end{cases}
$$
由本征方程，
$$
 \mathcal E=S+\operatorname{Re}\sum_i\overline{(\beta_i+\mathrm iT_i)z_i}(Az)_i
 =S+14-t\rho-\big(14-\lambda+(T_o-t)\rho\big)v_F^2 .
$$
利用 $S<10\rho^2,\ 1\le\rho<1.26$，且
$t-(t-T_o)v_F^2\ge23.073-5\cdot .305^2>22.6$，右侧的二次上界在 $\rho=1$ 时最大。因此
$$
 \mathcal E<24-t-(14-\lambda+T_o-t)v_F^2.
$$
若 $t_-\le t\le t_+$ 且 $14-\lambda+T_o-t_+\ge0$，就有
$$
 \mathcal E<V_*=\max(0,24-t_--(14-\lambda+T_o-t_+)v_-^2).\tag{12}
$$

逐边展开时，全图先消去每条边的
$J_e(\beta_i|z_i|^2-\beta_j|z_j|^2)/2$
之和，因净流散度为零。然后按内部、外部、跨割三部分合并。

- 内部边按正流方向计，每条正流边对 $\mathcal E$ 贡献至少 $J_e g_{ij}\ge J_e(\phi_i-\phi_j)$，零流边非负。将跨割方向统一由内至外，内部下界按守恒相加即 $-\sum_\partial J_e\phi_i$。
- 外部边除以 $b_e$ 后至少为 $4u_e^2+\lambda l_e^2-2T_o u_e[z_i,z_j]$。由中点估计 $|[z_i,z_j]|\le v_F l_e/\sqrt2$，配方非负。
- 跨割边的 $u_e$ 带符号。记 $X_e=\operatorname{Re}(\bar z_i z_j)$、$Y_e=[z_i,z_j]$，则每条边除以 $b_e$ 后贡献
$$
 4u_e\operatorname{atanh}u_e+14|z_i|^2+\lambda |z_j|^2
 -[(14+\lambda)+(14-\lambda)u_e]X_e
 -[(t-T_o)+(t+T_o)u_e]Y_e .
$$

记 $\mathbb E$ 为权重 $b_e/C$ 的跨割平均，$q=\mathbb E u_e^2$，$\mathbb E u_e=0$。

## 4　先逐边配方，再平均

混合项的系数长度为
$$
 F_e^2=\big(14+\lambda+(14-\lambda)u_e\big)^2+
 \big(t-T_o+(t+T_o)u_e\big)^2.
$$
**保留 $\lambda |z_j|^2$ 的关键。** 外端振幅可能与偏置相关。先在每条边上用
$$
 F_e^2 \ge \frac{4(14T_o+\lambda t)^2}{(14-\lambda)^2+(t+T_o)^2}\ge56\lambda .
$$
第一步在所有实数 $u_e$ 上取最小。第二步清分母，分子差为
$4(14-\lambda)[14T_o^2-\lambda t^2-14\lambda(14-\lambda)]$。它非负，因为 $v_+\le.306$（上限含程序向外舍入），$\lambda=T_o^2v_+^2/8<14$ 且 $.306^2(24^2+196)<8\cdot14$。于是对 $J>0$、$a_i=|z_i|$、$b_j=|z_j|\le M$，
$$
 14a_i^2+\lambda b_j^2-a_i b_j F_e
 \ge J a_i+\lambda b_j^2-\frac{(J+b_j F_e)^2}{56}
 \ge J a_i+\lambda M^2-\frac{(J+M F_e)^2}{56}.
$$
第二步用配方余项对 $b_j\ge0$ 非增。现在可以用 $\mathbb E F_e\le\sqrt{\mathbb E F_e^2}$，且
$$
 \mathbb E F_e^2\le\mathcal F(q)^2=(14+\lambda)^2+(t_+-T_o)^2+
        ((14-\lambda)^2+(t_++T_o)^2)q .
$$
这里用到了零平均偏置以及 $t\ge T_o$。再由幂级数，$4u_e\operatorname{atanh}u_e\ge H_0(u_e^2)$，其中
$H_0(y)=4y+4y^2/3+4y^3/5$。将内部势、外部贡献与逐边配方合并得到
$$
 \frac{\mathcal E}{C}\ge
 \lambda M^2-\frac{(J+M\mathcal F(q))^2}{56}
 +\mathbb E\,h_i(u_e^2),\tag{13}
$$
$$
 h_i(y)=
 \begin{cases}
 H_0(y)+\Psi(J,2\sqrt y;2), & i\in I,\\
 H_0(y)+J\mu_- -2\sqrt y\,P_a, & i=a\text{ 且 } F=I^+ .
 \end{cases}
$$
第二行 $\mu_-$ 是最大外点振幅的下界。两类端点可以有完全不同的偏置分布。

## 5　逐边切线检查

令 $C_0(q)$ 为[谱引理](README.md)式 (1) 取等时的正根，则 $C>C_0(q)$。记
$$
 L_*=\alpha^2\kappa/p_*,\qquad
 Y_*=\alpha\kappa/C_0(q),\qquad
 Y_*^2(Y_*-1)=L_* q .
$$
右边非负，取 $Y_*\ge1$ 的唯一解。它是对 $Y_*\ge1$ 严格递增凸三次函数的反函数，故关于 $q$ 凹。定义
$$
 G(q)=\lambda M^2-\frac{(J+M\mathcal F(q))^2}{56}
             -\frac{V_*}{C_0(q)} .
$$
若对全部允许的跨割分布有 $G(q)+\mathbb E\,h_i(u_e^2)>0$，由 (13) 得 $\mathcal E>CV_*/C_0(q)\ge V_*$，与 (12) 矛盾。

$\mathcal F$ 是正仿射函数的平方根。$G$ 中前两项合成的函数凸，在任意 $q_0\ge0$ 处取下切线。对最后一项任选 $Y_0\ge1$，取 $a_0=Y_0^2(Y_0-1)/L_*$，用
$$
 Y_*(q)\le Y_0+\frac{L_*}{3Y_0^2-2Y_0}(q-a_0).
$$
这两条切线的切点可以不同。记合成的仿射下界为 $L(q)$。每类 $h_i(y)$ 都是凸函数，分别在正点 $y_i$ 作下切线 $l_i(y)$。只需验证每类各自的两个端点
$$
 L(0)+l_i(0)>0,\qquad L(1)+l_i(1)>0. \tag{14}
$$
于是逐边 $L(u_e^2)+l_i(u_e^2)>0$，再平均，用 $\mathbb E L(u_e^2)=L(q)$ 即完成证明。共用的 $L$ 对两类端点相同，局部下切线则可各选切点。此处没有将两个凸函数的逐点较小值当作凸函数。

## 6　有限覆盖如何重放

[cover.cpp](cover.cpp) 的 visit 从
$$
 (v,x,Z,R,\mu)\in [0,.305]\times[0,.43]\times[0,.25]\times[0,.33]\times[0,.305]
$$
出发。$v,x,Z,R$ 的初始上界见几何证明式 (6) 后的说明。置 $N_o=10-n$。每次进入一个盒子先用零均值和最大振幅限制收缩它，
$$
 \sqrt n Z\le\sqrt{N_o}\,v,\quad
 v/\sqrt{N_o}\le \mu\le v,\quad
 \mu\le\frac{\sqrt n}{N_o}Z+
 \sqrt{1-\frac1{N_o}}\sqrt{v^2-\frac n{N_o}Z^2}.
$$
最后一式把外部读数分解为常数部分和零和部分，在最大值坐标用柯西。右边随 $v$ 非降，取盒子上端 $v_+$ 后，它关于 $Z$ 在 $Z=v_+/\sqrt n$ 取最大，所以把这个点截到盒内即可。若收缩后为空，或 (6) 的下界至少 24，直接结束该盒。

其余盒需要 $c_->.9$。将 (6) 的下界到 24 等分六段，给每段的 $t$ 取包围区间 $[t_-,t_+]$。每一段用式 (7) 上界 $P_b$，正系数乘盒上端，负系数乘盒下端。对于七态环，减去 $2.1 x^2$ 时用 $x$ 的下界，把 $1.25 x$ 加到 $b_2$ 上时用上界。依次尝试原割和增广割。只有六段都通过，才接受整个盒子。求不出合适参数时，按坐标宽度选一维对半拆分，两个子盒共用切点，无遗漏。达到深度上限或无法再拆分会报错。

[区间原语](interval.hpp) 用带符号 64 位整数存储分母为 $2^{38}$ 的区间端点。端点绝对值限制在 $2^{62}$ 以下，乘法和除法使用 128 位中间量，除法逐端点向外取整，平方根以整数平方验证上下端。propose 中的浮点计算只猜测 $J,T_o,q_0,Y_0,y_i$，不接受任何盒子。verify 将候选重新视为精确的二进有理数，检查所用切线、两端严格余量和 (12) 的非负系数。

本次重放的有效参数盒数如下。直接由约束排除的空盒不计入。各段独立选择割，允许同一盒中的不同段使用不同的割。

| 环长 | 接受盒数 | 用增广割通过的子段数 |
|---:|---:|---:|
| 5 | 11 | 0 |
| 6 | 32,198 | 96,444 |
| 7 | 279,590 | 977,623 |
| 8 | 23 | 0 |

不同编译器的浮点猜测可能使拆分数量变化，认证只看区间判定。结合[几何筛选](Geometry.md)，每个可能的最小环均产生矛盾，故十态弱主导反设不成立。前置结果已排除九态及以下，[定理](README.md)得证。
