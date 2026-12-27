# 大相干比下均匀环精确最优的切线证明

**独立补充工作稿，2026-12-26。** 本证明以[主稿](../../07_Coherence/定理与证明.md)的记号和模型为准。用到的几何结果是直弦情形的加权等周界、通常的多边形等周界和离散 Fourier 展开。以下不需要主稿的非线性联合估计。证明为纸笔推导，保守数值门槛见[显式估计](Explicit.md)，未做 Lean 核验或外部同行评审。

## 1. 命题及依赖

令 $t=1/\rho$，把所有读数缩放到 $Q=\sum_i|z_i|^2=1$。设
$$
G(x)=\frac{x^2}{\pi\operatorname{atanh}x},\quad
C_*=G(x_*)=\max_{0<x<1}G(x),\quad K(h)=h\cot h\cos^2 h .
$$
其中 $x_*\in(0,1)$ 是唯一内点极大值，满足
$\sinh(2u_*)/(2u_*)=2,\ u_*=\operatorname{atanh}x_*$。
对 $h_n=\pi/n$、$x_n=\tan h_n/t<1$，记
$$
P_n(t)= K(h_n)G(x_n).
$$
这是恰有相干比 $1/t$ 的 $n$ 态均匀偏置近邻环、第一谐波的 $\rho\chi$。主稿记 $\chi$ 的全链上确界为 $M(\rho)$。

**命题**　存在 $t_0>0$，使每个 $0<t<t_0$ 有
$$
\boxed{\qquad
\rho M(\rho)=\max_{\substack{n\ge 3\\ \tan(\pi/n)<t}}P_n(t).
\qquad} \tag{T1}
$$
最大值由某个均匀环达到。达到该值的不可约链及模态必须是达到右端最大值的均匀环及第一谐波，允许重标号、整体时间缩放、模态乘非零常数及取共轭。右边实际只需比较连续最大点对应的实数环长两侧的相邻整数，见第 6 节。

对单条简单状态环，按净流方向给每边 $0<x_i<1$。令
$$
A=\left|\sum_i[z_i,z_{i+1}]\right|,\quad \ell_i=|z_{i+1}-z_i|,\quad
L=\sum_i\ell_i,\quad E=\sum_i\ell_i^2,\quad Q_c=\sum_{i\in c}|z_i|^2\le1,
$$
$$
d=\sum_i\frac{\ell_i^2}{2x_i},\qquad
\Sigma=2\sum_i\operatorname{atanh}x_i .
$$
$A$ 是双倍有向面积的绝对值。以 $j_c>0$ 表示正净流环分解权重，则
$$
\sum_c j_c A_c\ge |W|,\qquad
\sum_c j_c d_c\le D=t|W|,\qquad
\sum_c j_c\Sigma_c=\sigma .
$$
第二式保留了零净流边也可能有耗散这一点。因为 $V\ge p$，
$$
\rho\chi=\frac pV\frac{|W|}{t^2\sigma}\le\frac{|W|}{t^2\sigma}. \tag{T2}
$$

以下使用两个标准或已证的几何界，均允许读数自交。

1. 记 $H=\sum\ell_i^{4/3}$、$b_i=(|z_i|^2+|z_{i+1}|^2)/2$、$w_i=\ell_i^{4/3}/H$。当 $L>0$ 时，
$$
(2\pi A^3)^{1/4}
\le\oint |z|^{1/2}\,ds\le H^{3/4}\sum_i b_i^{1/4}w_i^{3/4}
\le H^{3/4} Q_c^{1/4}. \tag{T3}
$$
第一步用 [Csató 定理 1(ii)](https://arxiv.org/pdf/1410.8041#page=3)，按独立审查第 3 节分割非简单折线即可。其余两步是逐弦 Jensen 和 Hölder。
2. 对有 $n$ 步的环，$L^2\ge2n\tan(\pi/n)A$。可由[闭链证明第 3–4 节](../../02_FiveState/README.md)式 (2) 直接得到。用正边权 $p_i=\ell_i/L$，凹减函数 $f(a)=a\cot(\pi a)$ 在 $0$ 处连续延拓，则 $2A/L^2\le\sum p_i f(p_i)\le f(\sum p_i^2)\le f(1/n)$。零长度边可先删除，$A=0$ 单独处理。自然也有 $2\pi A\le L^2$。

## 2. 单环若几乎达到三次界，就必须经过全部大振幅状态

**引理**　任意 $A>0$ 的环满足
$$
\mathcal P:=\frac{A^3}{d^2\Sigma}\le C_*.
$$
若给定常数 $c_0$，且
$$
\mathcal P\ge C_*-c_0t^2,\qquad y:=d/A=t(1+O(t)), \tag{T4}
$$
则其环长 $n$ 及顶点满足
$$
Q_c\ge1-O(t^2),\quad \min_{i\in c}|z_i|^2\gtrsim t,\quad
1/n=x_* t/\pi+O(t^2),\quad x_n=x_*+O(t). \tag{T5}
$$
所有估计在 (T4) 中的常数固定时一致，与状态数和图无关。因而在同一读数集合上，任意两条满足 (T4) 的简单环，充分小 $t$ 时都经过同一状态集合。若第一条环漏掉第二条环的某个状态，便会漏掉至少常数乘 $t$ 的模平方，而它最多只能漏掉 $O(t^2)$。

**证明。** 写
$$
s=\sum_i x_i,\qquad L_0=\sqrt{2d/s},\qquad q_i=\ell_i/(L_0x_i),\qquad
\nu_i=x_i/s,\qquad m=\mathbb E_\nu x_i .
$$
则 $\mathbb E_\nu q_i^2=1$。令 $\xi=\pi A^3/(2d^2s)$。由 (T3) 及 Hölder，
$$
\xi^{1/3}\le\frac{H}{s L_0^{4/3}}
=\mathbb E_\nu x_i^{1/3}q_i^{4/3}\le m^{1/3}.
$$
以 $g(x)=\operatorname{atanh}x/x$ 记，
$$
\mathcal P=\frac{\xi}{\pi\mathbb E_\nu g(x_i)}
\le\frac{m}{\pi\mathbb E_\nu g(x_i)}\le C_*,
$$
最后一步来自逐边 $x\le\pi C_* g(x)$。

满足 (T4) 时，$\mathbb E_\nu g=O(1)$ 因为 $m\le1$，且 $\xi/m=1+O(t^2)$。由于 $\pi C_*g(x)-x$ 在 $x_*$ 处函数值与导数均为零，$g''\ge2/3$，可知
$$
\mathbb E_\nu(x_i-x_*)^2=O(t^2),\qquad m=x_*+O(t).
$$
再利用
$$
1-O(t^2)\le
\mathbb E_\nu (q_i^2)^{1/3}\big(q_i\sqrt{x_i/m}\big)^{2/3}
\le(\mathbb E_\nu q_i\sqrt{x_i/m})^{2/3}\le1,
$$
得到 $\mathbb E_\nu(q_i-\sqrt{x_i/m})^2=O(t^2)$。由 $|\sqrt u-1|\le|u-1|$，
$$
\mathbb E_\nu(q_i-1)^2=O(t^2),\qquad \mathbb E_\nu q_i=1+O(t^2).
$$
后式使用了 $\mathbb E_\nu q_i^2=1$。

由定义有 $L_0^2=4\xi y^3/\pi$，故 $L_0\asymp t^{3/2}$。同时
$$
z_c:=A^2/L^2=\frac{\xi y}{\pi(\mathbb E_\nu q_i)^2}
=x_*t/\pi+O(t^2).
$$
中点柯西给 $A^2\le E(Q_c-E/4)$。因 $E\le L_0^2s$，有 $z_c\le1/[s(\mathbb E_\nu q_i)^2]$，于是 $s=O(t^{-1})$。所以
$$
\sum_i x_i[(x_i-x_*)^2+(q_i-1)^2]=O(t).
$$
令 $a_i=\ell_i/L_0=x_iq_i$。逐项看上式，所有 $x_i$ 到集合 $\{0,x_*\}$ 的距离一致趋零，且 $\max_i|a_i-x_i|=O(\sqrt t)$。必有边趋向 $x_*$，否则 $m=x_*+O(t)$ 不成立。

现在排除趋近零的边。由 $\xi/m=1+O(t^2)$ 和 (T3)，
$$
1-O(t^2)\le \frac{(2\pi A^3)^{1/4}}{H^{3/4}}
\le\sum_i b_i^{1/4}w_i^{3/4}
\le\left(\sum_i\sqrt{b_iw_i}\right)^{1/2}\le Q_c^{1/4}\le1 .
$$
从而 $Q_c=1+O(t^2)$，$\sum_i(\sqrt{b_i}-\sqrt{w_i})^2=O(t^2)$。记 $u=H/(sL_0^{4/3})\to x_*^{1/3}$。因为 $\big|\sqrt{b_i}-|z_i|\big|\le\ell_i$，
$$
\max_i\left|\sqrt s\,|z_i|-\frac{a_i^{2/3}}{\sqrt u}\right|
\le O(\sqrt s\,t)+O(\sqrt s\,L_0)=o(1).
$$
相邻的 $\sqrt s\,|z_i|$ 之差至多 $\sqrt s\,\ell_i=o(1)$。若两类边同时出现，在它们交接处该量就要跨过一个固定正间隔，矛盾。因此各边 $x_i,a_i$ 一致趋于 $x_*$，各点模平方均有 $\gtrsim1/s\gtrsim t$ 的下界。

此时 $s\asymp n$ 且 $\sum_i(a_i-x_*)^2=O(nt^2)$，从而
$$
z_c\le E/L^2=\frac{\sum_i a_i^2}{(\sum_i a_i)^2}
\le\frac{1+O(t^2)}{n}.
$$
反向由 $2\pi A^3\ge (1-O(t^2))H^3\ge(1-O(t^2))L^4/n$ 及 $2\pi A\le L^2$，得 $z_c\ge(1-O(t^2))/n$。与 $z_c=x_*t/\pi+O(t^2)$ 合并即得 (T5)。证毕。

## 3. 固定环长的支撑线

给定 $n\ge7$、$h=\pi/n$、$x_n=\tan h/t<1$。令
$$
u_n=\operatorname{atanh}x_n,\quad s_n=\sinh u_n,\quad
\ell_0=2\sin h/\sqrt n,\quad L_n=n\ell_0,\quad
E_n=n\ell_0^2,\quad A_n=\sin(2h).
$$
这些是 $Q=1$ 的正 $n$ 边形沿边界一周的量。均匀驱动下
$$
d_n=E_n/(2x_n)=t A_n,\qquad
\Sigma_n=2n u_n,\qquad P_n=A_n/(t^2\Sigma_n).
$$
置
$$
\beta=\frac{4s_n^2}{\ell_0^2},\quad
\alpha=\frac{\Sigma_n+\beta d_n}{A_n},\quad
m_n=\frac{\beta d_n}{\Sigma_n}=\frac{\sinh(2u_n)}{2u_n}.
$$
下证若 $m_n\ge5/3$，则**任意同长环**都满足
$$
\boxed{\quad\Sigma+\beta d\ge\alpha A.\quad} \tag{T6}
$$
面积非零时，等号只在原点居中的正 $n$ 边形按边界顺序一周、$Q_c=1$、$x_i=x_n$ 时成立。

首先对每条边，令 $s'=\sqrt\beta\,\ell_i/2$，则
$$
2\operatorname{atanh}x_i+\frac{\beta\ell_i^2}{2x_i}
\ge2\psi(s'),\qquad
\psi(a)=\operatorname{asinh}a+a\sqrt{1+a^2}.
$$
这是对 $0<x_i<1$ 求最小值。若 $s'>0$，唯一最优值为 $x_i=s'/\sqrt{1+s'^2}$，若 $s'=0$ 则左式严格正。注意 $\psi(a)/a$ 在 $a>0$ 严格凸，其二阶导数为
$$
\frac{2}{a^3}\left(\operatorname{asinh}a-\frac{a}{\sqrt{1+a^2}}\right)>0 .
$$
以 $a=s_n$ 的支撑线乘回 $a$，对 $v\ge0$ 得
$$
\psi(s_n v)\ge2u_n v+(s_n\sqrt{1+s_n^2}-u_n)v^2.
$$
取 $v=\ell_i/\ell_0$ 并求和，得到
$$
\frac{\Sigma+\beta d}{\Sigma_n+\beta d_n}
\ge (1-b)\frac{L}{L_n}+b\frac{E}{E_n},\qquad
b=\frac{m_n-1}{m_n+1}\in[1/4,1). \tag{T7}
$$

接着记 $R=A/A_n$。通常多边形等周界给 $L/L_n\ge\sqrt R$，柯西给 $E/E_n\ge R$。故 $0\le R\le1$ 时 (T7) 右端至少为 $R$，$0<R<1$ 时严格。

若 $R\ge1$，还可用以下两条界
$$
\frac{E}{E_n}\ge1+\frac{\tan(3h)}{\tan h}(R-1)\ge1+3(R-1),
\qquad \frac{E}{E_n}\ge R^2 . \tag{T8}
$$
将环取正向，对顶点作酉离散 Fourier 变换，系数记 $\hat z_k$。$A,E,Q_c$ 分别为以 $|\hat z_k|^2$ 加权求和的 $\sin(2kh)$、$2-2\cos(2kh)$、$1$。每个频率都满足
$$
2-2\cos(2kh)-2\tan(3h)\sin(2kh)
=2-\frac{2\cos((2k-3)h)}{\cos(3h)}
\ge2-\frac{2\cos h}{\cos(3h)} .
$$
因为 $n\ge7$，分母为正。右侧为负数，乘 $Q_c\le1$ 再求界只会增加下界。$k=1$ 取等，故 $E-E_n\ge2\tan(3h)(A-A_n)$。用 $E_n=2A_n\tan h$ 即得第一式。再由 $E\ge E_n$ 及中点柯西，
$$
A^2\le E(1-E/4)\le E(1-E_n/4)=E A_n^2/E_n,
$$
这给出第二式。

当 $1\le R\le2$，有 $\sqrt R\ge1+(R-1)/3$，故 (T7) 右端至少为 $1+\big((1-b)/3+3b\big)(R-1)\ge R$，在 $R>1$ 时严格。当 $R\ge2$，同一右端至少为 $(3\sqrt R+R^2)/4>R$，因 $3\sqrt R+R^2-4R=\sqrt R(\sqrt R-1)(R+\sqrt R-3)>0$。这就证明 (T6)。

非零面积取等需 $R=1$ 且 $E=E_n$。前述中点柯西强制 $Q_c=1$ 且取等，故逐步乘 $e^{2ih}$，方向反转时共轭处理。每边 $\ell_i=\ell_0$，逐边最小化给 $x_i=x_n$。这也验证了充分性。

## 4. 若单环突破候选支撑线，它就必须满足引理

考虑 $P_0=C_*+O(t^2)>0$、$m_0=2+O(t)>0$，以及单环的关系
$$
\Sigma+\frac{m_0 d}{P_0t^3}\le \frac{(1+m_0)A}{P_0t^2}. \tag{T9}
$$
正净流环有 $\Sigma>0$，故 $A>0$。写 $r_c=d/(A t)$，则
$$
C_*\ge \mathcal P\ge\frac{P_0}{F(r_c)},\qquad
F(r)=r^2(1+m_0-m_0r),\qquad
0<r_c<\frac{1+m_0}{m_0}.
$$
在此区间 $F$ 于 $r_*=2(1+m_0)/(3m_0)=1+O(t)$ 取最大值 $4(1+m_0)^3/(27m_0^2)=1+O(t^2)$。更精确地，
$$
F(r_*)-F(r)=m_0(r-r_*)^2(r+r_*/2).
$$
因 $F(r_c)\ge P_0/C_*\ge1-O(t^2)$，必有 $r_c=1+O(t)$ 且 $\mathcal P\ge C_*-O(t^2)$。故该环满足 (T4)。

## 5. 从一条候选环到所有环

取 $N_0=\pi/\arctan(x_*t)$ 的最近整数。该环满足 $x_n=x_*+O(t)$，$P_n=C_*-O(t^2)$，因为 $G'(x_*)=0$，$K(h)=1-O(h^2)$。故可固定常数 $c>0$，使充分小 $t$ 时这条可行环的 $P_n$ 严格大于 $P_0=C_*-c t^2>0$。

只需研究 $\rho\chi>P_0$ 的链。以 $m_0=2$ 使用 (T9)，至少一条正净流环严格满足它。事实上若所有环都满足反向弱不等式，乘上 $j_c$ 求和就有
$$
\sigma+\frac{2D}{P_0t^3}\ge \frac{3|W|}{P_0t^2},
$$
因 $D=t|W|$，这与 (T2) 的 $\rho\chi>P_0$ 矛盾。

选取这样一条环，它由第 4 节及第 2 节满足 (T5)。把其长度记为 $n$。对于这个整数，$n\asymp t^{-1}$、$x_n=x_*+O(t)$，所以充分小 $t$ 时
$$
n\ge7,\quad x_n<1,\quad P_n=C_*+O(t^2),\quad m_n=2+O(t)\ge5/3 .
$$
现在固定第 3 节中这个 $n$ 的 $\alpha,\beta$，注意
$$
\alpha=\frac{1+m_n}{P_nt^2},\qquad
\beta=\frac{m_n}{P_nt^3}.
$$

对链中**任何**其他正净流环，假设 $\Sigma+\beta d\le\alpha A$。这是令 $P_0=P_n,m_0=m_n$ 的 (T9)。故它也满足 (T4)，由第 2 节，它和最初选取的环经过同一批状态，长度必为 $n$。这样就能对它使用第 3 节的 (T6)，只可能取等，不能严格小于。故所有正净流环都有 $\Sigma+\beta d\ge\alpha A$，且取等环均为同一长度的正多边形。

加权求和，$\sigma+\beta D\ge\alpha|W|$。结合 (T2)，$\rho\chi\le P_n$，证得 (T1)。此论证并没有把各环的 $d/A$ 直接换成全链的 $t$。正是支撑线中的 $d$ 线性项使不同环之间的误差能在守恒流求和时处理。

若 $\rho\chi$ 达到右侧最大值，则上面每一步均取等，每条正净流环都是原点居中的正 $n$ 边形，$Q_c=1$，且有向面积同号。所有正交通量而零净流的边必须长度为零。固定一个取等环，环外状态的读数全为零，跨出边长度非零，故必须落在另一个取等环上，但后者的读数等模非零，矛盾。不可约性排除环外状态。因为读数互异、每条正净流边都按同一方向同一转角前进，图只含近邻边。由 $V=p$ 知稳态概率均匀。守恒使各边净流相等，$x_i=x_n$ 使各边交通量相等，跃迁率亦均匀。反向的取等由均匀环直接给出。

## 6. 二阶系数与整数选择

设 $\hat h$ 为 $K(h)G(\tan h/t)$ 在 $0<h<\arctan t$ 上的唯一峰值点，$\widehat N=\pi/\hat h$。充分小 $t$ 时由[主稿式 (11)](../../07_Coherence/定理与证明.md)的严格单调性，只需在 $\lfloor\widehat N\rfloor,\lceil\widehat N\rceil$ 中取较大函数值。两者在此极限都可行，且 $\widehat N=N_0+O(t)$，因为最优的 $x$ 等于 $x_*+O(t^2)$。这里用连续峰值相邻整数判定精确最优环，直接取四舍五入只用于渐近公式。

写 $\Delta=n-N_0$。对有界 $\Delta$，由独立审查第 5 节的展开知
$$
P_n=C_*-C_*x_*^2t^2\left(\frac43+\frac{\lambda_*}{2\pi^2}\Delta^2\right)+O(t^3),
\qquad \lambda_*=\frac{2(3x_*^2-1)}{1-x_*^2}.
$$
由 (T1) 及最近整数环的下界可得
$$
C_*-\rho M(\rho)=C_*x_*^2t^2
\left(\frac43+\frac{\lambda_*}{2\pi^2}\operatorname{dist}(N_0,\mathbb Z)^2\right)
+O(t^3).
$$
这也给出与[二阶独立推导](SecondOrder.md)相同的上下极限，并将余项从 $O(t^{7/3})$ 改为 $O(t^3)$。此处的 $O(t^3)$ 没有给出显式常数。[附录](Explicit.md)给出 (T1) 的一个保守充分条件 $\rho\ge10^{50}$。
