# 二阶舍入项与单环近最优性

**独立补充工作稿，2026-12-26。** 以下推导沿用[主稿](../../07_Coherence/定理与证明.md)定理 1 和第 2–3 节，推进独立审查第 5 节的上极限问题。更强的整数最优结果见[主稿扩展](../../07_Coherence/大相干精确解.md)及[切线证明](Tangent.md)。本稿保留了直接给出二阶项的路线，未做形式化或外部同行评审。

## 1. 结论

沿用主稿 $M(\rho)=\sup\chi$，记 $P(\rho)=\rho M(\rho)$。令
$$
t=\rho^{-1},\quad N_0=\pi/\arctan(x_* t),\quad
d_0=\operatorname{dist}(N_0,\mathbb Z),\quad
\lambda_*=\frac{2(3x_*^2-1)}{1-x_*^2}.
$$
则当 $t\downarrow0$ 时
$$
\boxed{\quad
C_*-P(\rho)
=C_* x_*^2 t^2
\left(\frac43+\frac{\lambda_*}{2\pi^2}d_0^2\right)+O(t^{7/3}).
\quad} \tag{S1}
$$
特别地，$\rho^2[C_*-P(\rho)]$ 的下极限与上极限分别为
$$
A_*=\frac43 C_*x_*^2=0.1568181789\ldots,\qquad
A_*+\frac{C_*x_*^2\lambda_*}{8\pi^2}=0.1641707646\ldots .
$$
这是因为 $N_0$ 随 $\rho$ 连续严格增至无穷，能分别取到整数及半整数。最近整数环在 $\rho\chi$ 上距最优值为 $O(t^{7/3})$，此结论不判定每个有限 $\rho$ 的精确最优链，也不要求上确界可达。

## 2. 由三次界近取等推出边的均方误差

考虑任意满足
$$
0\le C_*-\rho\chi\le K_0 t^2 \tag{S2}
$$
的链，其中 $K_0$ 固定。下文大 $O$ 的常数允许依赖 $K_0$，与链的状态数、环数、速率及模态无关。最近整数环已满足这一条件，故取 $K_0$ 足够大即可研究逼近上确界的链。

统一缩放模态和时间，使 $Q=\sum_i |z_i|^2=1$ 与 $S=\sum_{J_e>0}J_e x_e=1$。仍有 $V\ge p$。只对正净流边赋概率 $\nu_e=J_e x_e$。令
$$
L_0=\sqrt{2D},\quad a_e=\ell_e/L_0,\quad q_e=a_e/x_e,\quad
m=\mathbb E_\nu x_e,\quad
\xi=\frac{\pi |W|^3}{2D^2},\qquad
H_0=\sum_{J_e>0}J_e a_e^{4/3}.
$$
$D$ 包括零净流边，所以 $\mathbb E_\nu q_e^2\le1$。对正净流作简单环分解 $J_e=\sum_{c\ni e} j_c$。写 $B=\sum_c j_c A_c\ge |W|$，$A_c$ 为各环的双倍有向面积绝对值，$L_c$ 为周长。对直弦用 Csató 及 Hölder，见主稿第 8 节，得 $2\pi A_c^3\le Q_c(\sum_c\ell_e^{4/3})^3$。因此
$$
\xi^{1/3}\le (2\pi)^{1/3}B/L_0^{4/3}\le H_0
=\mathbb E_\nu x_e^{1/3} q_e^{4/3}\le m^{1/3}. \tag{S3}
$$
由 $W=\omega V,D=rV$ 及 $\sigma=2\mathbb E_\nu g(x_e)$，
$$
\rho\chi=\frac pV\frac{\xi}{\pi\mathbb E_\nu g}
\le\frac m{\pi\mathbb E_\nu g}\le C_* .
$$
最后一步是逐边 $x\le\pi C_*g(x)$。因 $\mathbb E_\nu g\ge1$、$m\le1$ 和 (S2)，有 $\mathbb E_\nu g=O(1)$，并且
$$
p/V=1+O(t^2),\qquad \xi/m=1+O(t^2),\qquad
\mathbb E_\nu[\pi C_* g(x_e)-x_e]=O(t^2).
$$
函数 $\pi C_*g(x)-x$ 在 $x_*$ 处取值和导数均为零，且 $g''\ge2/3$。故
$$
\mathbb E_\nu (x_e-x_*)^2=O(t^2),\qquad m=x_*+O(t).
$$
又 $\xi=\pi D/(2t^3)$，从而 $D\asymp t^3,\ L_0\asymp t^{3/2}$。这里 $\asymp$ 表示两者比值有与链无关的正上下界。

接着用 Hölder 得
$$
1-O(t^2)\le\frac{H_0}{m^{1/3}}
=\mathbb E_\nu (q_e^2)^{1/3}
\big(q_e\sqrt{x_e/m}\big)^{2/3}
\le(\mathbb E_\nu q_e^2)^{1/3}
(\mathbb E_\nu q_e\sqrt{x_e/m})^{2/3}\le1.
$$
因 $\mathbb E_\nu(x_e/m)=1$，这给出 $\mathbb E_\nu(q_e-\sqrt{x_e/m})^2=O(t^2)$，以及 $\mathbb E_\nu q_e^2=1+O(t^2)$。再用 $|\sqrt u-1|\le|u-1|$，得到
$$
\mathbb E_\nu(q_e-1)^2=O(t^2),\quad
T_0:=\mathbb E_\nu q_e=\sum_c j_c L_c/L_0=1+O(t^2). \tag{S4}
$$

## 3. 改用周长作为环权重

略去零周长环，令 $l_c=L_c/L_0=\sum_{e\in c}a_e$。以下用概率 $\mu_c'=j_c l_c/T_0$ 对环求平均，记为 $\mathbb E'$。定义
$$
u_c=\frac{\sum_{e\in c}a_e^{4/3}}{l_c},\qquad
v_c=\frac{(2\pi)^{1/3} A_c}{L_0^{1/3}L_c},\qquad
R_c=\frac{\sum_{e\in c}x_e[(x_e-x_*)^2+(q_e-1)^2]}{l_c}.
$$
直弦几何界给出 $0\le v_c\le u_c$。由 (S3)–(S4) 及环分解，
$$
\mathbb E'(u_c-v_c)=O(t^2),\qquad \mathbb E'R_c=O(t^2),\qquad
\mathbb E'(u_c-x_*^{1/3})^2=O(t^2). \tag{S5}
$$
第三条来自环内按 $a_e/l_c$ 的 Jensen，左端至多为
$$
T_0^{-1}\mathbb E_\nu q_e[(x_e q_e)^{1/3}-x_*^{1/3}]^2 .
$$
对 $0\le q_e\le2$，方括号的绝对值至多为固定常数乘 $|x_e-x_*|+|q_e-1|$，由立方差分解和 $x_*>0$ 立即可见。对 $q_e>2$，含外部 $q_e$ 的整个被积项至多为常数乘 $(q_e-1)^2$。这也涵盖 $x_e$ 很小的边。

设 $d=t^{4/3}$。称满足
$$
u_c-v_c\le d,\qquad R_c\le d,\qquad |u_c-x_*^{1/3}|\le\sqrt d
$$
的环为良好环。由 (S5)，其补集概率为 $O(t^{2/3})$，故小 $t$ 时至少有一个良好环。对任意良好环，$u_c,v_c$ 均有固定正上下界，且
$$
z_c:=A_c^2/L_c^2=\frac{L_0^{2/3}v_c^2}{(2\pi)^{2/3}}\asymp t,
\qquad v_c/u_c=1+O(d). \tag{S6}
$$

## 4. 所有良好环必须经过同一批状态

以下只看一个良好环，略去环脚标，记 $l=\sum_i a_i$、$s=\sum_i x_i$、$n$ 为环长、$E=\sum_i\ell_i^2$。由 $R\le d$ 有 $|l-s|\le\sqrt{s d l}$，从而 $s\asymp l$。由 $x_i\le1$，
$$
\sum_i a_i^2\le2\sum_i x_i^2+2\sum_i x_i^2(q_i-1)^2=O(l).
$$
由中点柯西及 (S6)，$t\lesssim z\le E/L^2=\sum_i a_i^2/l^2\lesssim 1/l$，即 $l=O(t^{-1})$。于是 $d l=O(t^{1/3})=o(1)$。逐项看 $R$ 的定义，得到一致估计
$$
\max_i x_i(x_i-x_*)^2=o(1),\qquad
\max_i |a_i-x_i|^2\le d l=o(1).
$$
故每条边的 $x_i,a_i$ 要么同时趋于零，要么同时趋于 $x_*$，这里指到这两个备选点的最小距离一致趋于零。第二类必出现，否则 $\sum_i x_i(x_i-x_*)^2$ 与 $s$ 同阶，与 $R\le d$ 矛盾。

要排除第一类，需要保留直弦几何证明中的均方信息。写
$$
b_i=(|z_i|^2+|z_{i+1}|^2)/2,\qquad
w_i=\frac{a_i^{4/3}}{\sum_j a_j^{4/3}},\qquad
\sum b_i=Q_c\le1,\qquad\sum w_i=1 .
$$
对直线段的参数平均有 $\langle|z|^{1/2}\rangle\le b_i^{1/4}$。故 Csató 及柯西给出
$$
1-O(d)\le (v/u)^{3/4}
=\frac{(2\pi A^3)^{1/4}}{(\sum\ell_i^{4/3})^{3/4}}
\le\sum_i b_i^{1/4}w_i^{3/4}
\le\left(\sum_i\sqrt{b_iw_i}\right)^{1/2}\le1 .
$$
于是
$$
Q_c\ge1-O(d),\qquad
\sum_i(\sqrt{b_i}-\sqrt{w_i})^2=O(d).
$$
沿任一边 $|\sqrt{b_i}-|z_i||\le\ell_i=L_0a_i$。因 $l=O(t^{-1})$、$a_i$ 一致有界、$ld=o(1)$，
$$
\max_i\left|\sqrt l\,|z_i|-\frac{a_i^{2/3}}{\sqrt u}\right|
=O(\sqrt{ld}+\sqrt l\,L_0)=o(1).
$$
但相邻两状态的 $\sqrt l\,|z_i|$ 之差至多 $\sqrt l\, L_0\max_i a_i=o(1)$。两类边的对应值有固定正间隔，故不能在同一环内共存。于是所有边都属第二类，$x_i,a_i$ 一致接近 $x_*$，$n\asymp l$，且每个环上状态满足 $|z_i|^2\gtrsim1/l\gtrsim t$。

由于每个良好环漏掉的顶点平方和为 $1-Q_c=O(d)=o(t)$，它不能漏掉其他良好环上的任一状态。简单环不重复状态，故所有良好环具有同一状态集合与同一整数长度 $n$。这一结论没有要求它们以相同顺序走过这些状态。

现在 $x_i$ 有固定正下界，$R\le d$ 给出 $\sum_i(a_i-x_*)^2=O(nd)$，故
$$
z_c\le \frac{E}{L^2}=\frac{\sum a_i^2}{l^2}\le\frac{1+O(d)}n.
$$
反向由 (S6)、幂均值和普通等周界，
$$
2\pi A^3=(v/u)^3(\sum\ell_i^{4/3})^3
\ge(1-O(d))L^4/n,\qquad 2\pi A\le L^2 .
$$
相除得 $z_c\ge(1-O(d))/n$，于是 $n\asymp t^{-1}$，且各良好环一致满足
$$
v_c=v_0+O(d),\qquad v_0=\frac{(2\pi)^{1/3}}{L_0^{1/3}\sqrt n}\asymp1 . \tag{S7}
$$

## 5. 从良好环回到全链，再取最近整数

记坏环集合为 $\mathcal B$。由 (S5) 及柯西，
$$
\mathbb E'\big[\mathbf 1_{\mathcal B}|v_c-x_*^{1/3}|\big]
\le O(t^2)+O(t)\sqrt{\mu'(\mathcal B)}=O(t^{4/3}).
$$
由 (S7) 和良好环定义，$|v_0-x_*^{1/3}|=O(\sqrt d)$。又 $\mu'(\mathcal B)=O(t^{2/3})$，于是 $\mathbb E'v_c=v_0+O(t^{4/3})$。将均值按定义还原，并用 (S3) 中 $B/|W|=1+O(t^2)$ 及 (S4)，有
$$
\frac{B}{L_0 T_0}=\frac{1+O(t^{4/3})}{\sqrt n},\qquad
Z=\frac pV\frac{W^2}{L_0^2}=\frac{1+O(t^{4/3})}{n}. \tag{S8}
$$

因为 $s(\pi/n)=\cos^2(\pi/n)/n=1/n+O(t^3)$，$s'(0)>0$，所以
$$
h_Z=\pi/n+O(t^{7/3}),\qquad x_Z:=\rho\tan h_Z=x_n+O(t^{4/3}),
\quad x_n:=\rho\tan(\pi/n).
$$
由 $Z=t(p/V)\xi/\pi$ 及 $m=x_*+O(t)$，知 $x_Z=x_*+O(t)$，故 $x_n=x_*+O(t)$，充分小 $t$ 时该 $n$ 态环可行，且 $n-N_0=O(1)$。

令 $G(x)=x^2/(\pi\operatorname{atanh}x)$。主稿定理 1 及 $G'(x_*)=K'(0)=0$ 给出
$$
\rho\chi\le K(h_Z)G(x_Z)=K(\pi/n)G(x_n)+O(t^{7/3}).
$$
对任意有界的 $\Delta=n-N_0$，按独立审查第 5 节的展开有
$$
K(\pi/n)G(x_n)
=C_*-C_*x_*^2t^2
\left(\frac43+\frac{\lambda_*}{2\pi^2}\Delta^2\right)+O(t^3).
$$
因为 $\Delta^2\ge d_0^2$，这给出 (S1) 所需的上侧估计。取最近整数环给反侧估计。严谨地说，对每个小 $t$ 选择距 $P(\rho)$ 不超过 $t^3$ 的可行链，最近整数环已保证这些链满足某个固定 $K_0$ 的 (S2)，所以所有误差估计可一致用于该序列。证毕。
