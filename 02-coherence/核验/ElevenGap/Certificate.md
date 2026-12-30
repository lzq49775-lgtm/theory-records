# 配对下界、二次式与区间认证

本节合并[谱约束](Spectral.md)和[配对势差](Pairs.md)。各配对可以有自己的 $J>0$，同一割的节点乘子必须统一。

## 1　改写本征方程

置 $D_m=\lfloor2^{38}/m\rfloor 2^{-38}$。以下三列对应 $v\in[0,D_{10}], [D_{10},D_7], [D_7,.30]$。按表选择 $\eta$。

| $n$ | 低段 | 中段 | 高段 |
|---:|---:|---:|---:|
|6|8|3|−8|
|7|8|0|0|
|8|0|−8|−8|

先令 $[\rho_-,\rho_+]=[1.29,1.35]$，仅 $n=7$ 的低段和中段再按 $1.30$ 拆成两段。取
$$
 \lambda=(\mathcal T+\eta)^2 v^2/8,\qquad
 (\beta_i,T_i)=\begin{cases}(25,t)&i\in I,\\
                              (\lambda,t+\eta)&i\notin I .
                \end{cases}
$$
于是
$$
 \begin{aligned}
 \mathcal E&=S+\operatorname{Re}\sum_i\overline{(\beta_i+\mathrm i T_i)z_i}(Az)_i\\
 &=S+25-t\rho-(25-\lambda+\eta\rho)v^2\\
 &\le V=11\rho_-^2+25-t\rho_--(25-\lambda+\eta\rho_-)v^2 .
 \end{aligned}
$$
最后用 $S\le11\rho^2$ 与 $t+\eta v^2>11(\rho_-+\rho_+)$，凸二次式在左端最大。$V$ 在本节表示总上界，可为负。

全图逐边展开，先由散度为零消去所有 $J_e(\beta_i|z_i|^2-\beta_j|z_j|^2)/2$ 之和。内边按正流方向计，贡献至少 $J_e g_{ij}\ge J_e(\phi_i-\phi_j)$，零流边非负。相加后内部下界为 $-\sum_{\partial I} J_e\phi_i$，按跨割边从内到外取向。外边除以 $b_e$ 后至少为
$$
 4x_e^2+\lambda l_e^2-2(t+\eta)x_e[z_i,z_j]\ge0
$$
因 $|[z_i,z_j]|\le v l_e/\sqrt2$。对跨割边令 $a=|z_i|,\ b=|z_j|,\ x=x_e$，暂用 $a,b$ 记两端振幅。由[逐边展开](../TenState/Cuts.md)第 3 节，除以 $b_e$ 后至少为
$$
 4x\operatorname{atanh}x+25a^2+\lambda b^2-ab F(x),
$$
$$
 \begin{aligned}
 F(x)^2&=(25+\lambda+(25-\lambda)x)^2+(-\eta+(2t+\eta)x)^2
       =F_0+2F_1x+F_2x^2,\\
 F_0&=(25+\lambda)^2+\eta^2,\quad
 F_1=625-\lambda^2-\eta(2t+\eta),\quad F_2=(25-\lambda)^2+(2t+\eta)^2.
 \end{aligned}
$$
对同组两边用相同 $J>0$，有
$$
 25a^2+\lambda b^2-abF(x)\ge
 Ja-\{J^2+2J b F(x)+b^2(F(x)^2-100\lambda)\}/100 .
$$


## 2　同端与异端分别取界

每组用[配对](Pairs.md)中的 $y,h,q,j,o$。记 $L=11-n$，$\mu=\max_{a\notin I}|z_a|$。取 $(f_l,f_q,M)$ 使
$$
 \mathbb E_{\rm group} bF(x)\le f_l M,\qquad
 \mathbb E_{\rm group} b^2(F(x)^2-100\lambda)\le f_q v^2 .
$$

- 若两外端相同，取 $f_l=\sqrt{F_0+F_2 q},\ f_q=F_0-100\lambda+F_2q\ge0,\ M=v$。这里先对 $F^2$ 精确平均消去一次项，再对 $F$ 用柯西。因 $F_0-100\lambda=(25-\lambda)^2+\eta^2\ge0$，二次项可用 $b^2\le v^2$。一次项可用任意 $\mu$ 的上界代替 $v$。由外点均值与零和分量分解，
$$
 \mu\le \frac{\sqrt n}{L}Z+\sqrt{1-1/L}\sqrt{v^2-nZ^2/L}
 \le M=d_\theta v+\left(\frac{\sqrt n}{L}-\frac{n\theta d_\theta}{L}\right)Z,\quad
 d_\theta=\sqrt{\frac{1-1/L}{1-n\theta^2/L}} .
$$
后一式为 $Z/v=\theta$ 处的上切线，$0<\theta<\sqrt{L/n}$，$v=0$ 时也成立。

- 若两外端不同，取 $M=v$，
$$
 f_l^2=\tfrac12(1+h^2)F_0+|F_1|hy+\tfrac12 F_2 y^2,\qquad
 f_q=\tfrac12(1+h)(F_0-100\lambda+F_2q)+|F_1|y .
$$
两外端振幅平方和至多 $v^2$。第一式对两个振幅用柯西，另一个因子为两个带权 $F$ 的平方和的平方根。第二式中任一边的概率不超过 $(1+h)/2$，概率乘 $|x|$ 是 $y/2$，概率乘 $x^2$ 等于另一边概率乘 $q$。

令 $B_J$ 为[配对式 (3)](Pairs.md)右端。每组的总下界为
$$
 G_J=H_0(q)+B_J-J^2/100-Jf_l M/50-f_qv^2/100,\qquad
 \mathcal E/C\ge\mathbb E_{\rm pair}G_J .
$$
因为内部势的跨割贡献除以 $C$ 后正是各组 $-y(\phi_0-\phi_j)$ 的平均，这里保留了两边的相对方向。

## 3　分清上界的符号

若 $V\ge0$，用[谱证明式 (5)](Spectral.md)取每组的
$$
 \alpha=\alpha_{\delta(\rho_+)}(\kappa,\chi y).
$$
则 $1/C\le\mathbb E_{\rm pair}\alpha$。程序在每个参数盒取式右侧的同组系数上界 $\alpha^+$。若对各组均有 $G_J-\alpha^+ V>0$，就有 $\mathcal E/C>V/C$，产生矛盾。

若 $V<0$，改取 $\alpha^+=0$，只需 $G_J>0$。此时不能用逆交通量上界乘负数后维持同一不等号。七点环高段的这一分支单独用[增广割](Exterior.md)封闭。两个符号允许选择不同的 $J$ 和其他证明参数。


## 4　消去 $Z,R$ 并认证整盒

[paired.cpp](paired.cpp) 依次遍历 $n$、相干比段、$v$ 段、偏移 $j$、外端是否相异 $o$，在 $(v,y,h)$ 三维盒内认证。$y,h$ 初始皆在 $[0,1]$。按 $y+h\le1$ 收紧上端，若不可能或 $T+d v_-^2\ge\mathcal T$ 则舍去。每盒取
$$
 q_-=y_-^2/(1-h_-^2),\qquad
 q_+=\min\{y_+/(1+h_-),\ y_+^2/(1-h_+^2)\}.
$$
$h_+=1$ 时略去第二个上界。实际配对总有 $h<1$，$h_-=1$ 的退化盒不会被直接接受。$H_0$ 用 $q_-$，各 $F_2 q$ 用 $q_+$ 并以 $\mathcal T$ 代 $t$ 上界 $F_2$。其余有符号项按区间运算取界。

记 $e_*=\alpha^+\rho_--\pi_j y s_+$，$s_+\ge s$ 取表中上界，$u=v_-^2$。对任意 $p,\gamma\ge0$，由[谱证明式 (6)](Spectral.md)
$$
 e_*(t-T)\ge
 p[(d+10u)(v^2+Z^2)+dR^2-5u^2]-(p-e_*)_+(\mathcal T-T).
$$
这是用 $5(v^2+Z^2)^2\ge10u(v^2+Z^2)-5u^2$ 及 $0<t-T<\mathcal T-T$。再加入非正项 $\gamma(n Z^2-L v^2)$，并用
$$
 c\ge1-\frac{v^2+Z^2+R^2/w}{1+c_{\min}} .
$$
令 $M=m_1 v+m_2 Z$，$a_0=Jr_0/(1+c_{\min})$。代入 $G_J-\alpha^+ V$，下界整理为
$$
 E+A_v v^2-l_v v+A_z Z^2+A_r R^2-2BZR-l_z Z-l_rR
$$
其中
$$
 \begin{aligned}
 E={}&H_0(q_-)-\alpha^+(11\rho_-^2+25-\rho_-T)+Jr_0-J^2/100
       -(p-e_*)_+(\mathcal T-T)-5p u^2,\\
 A_v={}&\alpha^+(25-\lambda+\eta\rho_-)-f_q/100
        -\pi_j y m_v-a_0+p(d+10u)-L\gamma,\\
 A_z={}&-\pi_j y m_v-a_0+p(d+10u)+n\gamma,\\
 A_r={}&-y Q_j-a_0/w+pd,\qquad B=\mathcal T r_0 y\sqrt{D_j},\\
 l_z={}&(L_Z+J f_l m_2/50)_+,\qquad l_r=L_R,\qquad l_v=J f_l m_1/50.
 \end{aligned}
$$
$l_z$ 取正部只会使下界降低。$A_v$ 虽含 $v$，但用整盒的系数下界。其余系数也均按整盒求界。

要求 $A_z,A_r,A_z A_r-B^2$ 三项下端严格正。对全部实数 $Z,R$ 取极小后，只需检验
$$
 E-\frac{A_r l_z^2+A_z l_r^2+2B l_z l_r}{4(A_z A_r-B^2)}
   +\min_{v_-\le v\le v_+}(\underline A_v v^2-\overline l_v v)>0 .
$$
一元二次式查端点。只有开口向上且顶点可能在盒内时才加入顶点值。若未通过则二分，子盒共端点。深度达到上限 46 仍未通过会报错。浮点搜索只在 propose 中给出候选 $J,p,\gamma,\theta$，verify 将候选取整至二进有理数后，用[向外舍入原语](../TenState/interval.hpp)独立重算全部判据。分母 $2^{38}$，乘除中间量有符号 128 位，平方根以整数平方夹验。正、负两种上界分支按第 3 节分别接受。

