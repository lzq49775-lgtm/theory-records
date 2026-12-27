# 不等振幅下的环、开路径与七点角偏差

采用[正文](README.md)记号。[angles.py](angles.py)对每条参数行验证以下推导所需的标量比较，正文第 3 节按行或行对联合使用。参数 $\epsilon=0,1$，定义
$$
 F(x)=\operatorname{atanh}x-\epsilon x,\qquad
 H(\ell)=\inf_{0<x<1}\Big(2F(x)+\frac{\beta\ell^2}{2x}\Big),\qquad
 g_T(i,j)=H(|z_i-z_j|)-T[z_i,z_j].
$$
这里的 $H$ 专指弦长费用。内边沿正净流方向定向，$S_i-4\epsilon Z_i+\beta\mathcal D_i-T W_i$ 每条边的贡献至少为 $J_e g_T(i,j)$，零净流边非负。内部正流可分解成简单环和简单开路径，路径权重和为内部正散度之和，至多 $\frac12\sum_\partial |J_e|\le Cu$。因此只需证明所有简单环总费用非负，每条简单开路径总费用至少为 $-P$。

## 1　由环长和质量得到下界

先处理 $n\le8$ 的两类支撑及 $n=9,\epsilon=1$。取任意 $k$ 点正面积环。非正面积环费用自动非负。记
$$
 A=\sum[z_i,z_j],\quad E=\sum\ell^2,\quad L=\sum\ell,\quad
 \eta=\pi/k,\quad h=\arctan(E/(2A)),\quad a=A/\sin(2h).
$$
[前置几何引理](../DominanceLower/README.md)给出
$$
 h\ge\eta,\quad E=4a\sin^2h,\quad L\ge L_0=2\sin h\sqrt{a\pi/h},\qquad
 a\le a_*=\frac{1-(n-k)(1-D)^2/n}{1+d_k(h)},
$$
$$
 d_k(h)=\left(\frac{\sin(h-\eta)\sin(2\eta-h)}{\sin\eta\sin(2\eta)}\right)_+ .
$$
分子已扣除 $I$ 内未入环的点所占的最小质量。

设 $N=\pi/h$ 当 $\epsilon=0$，$N=k$ 当 $\epsilon=1$。两种情况都有
$$
 \sum H(\ell)\ge N H(L_0/N). \tag{1}
$$
当 $\epsilon=1$，$H$ 非降且凸，因为 $F$ 与透视函数 $\ell^2/x$ 联合给出凸目标。由 Jensen 得 (1)。当 $\epsilon=0$，用[前置引理第 2 节](../DominanceLower/README.md)的二次支撑 $H(\ell)\ge U\ell+V\ell^2$，在 $\ell_*=L_0/N$ 取等，$U,V>0$。因 $N\ell_*^2=E$，相加得到 (1)。

$H(\sqrt y)$ 是关于 $y$ 的仿射函数族的下确界，故凹且在零点为零。因此 (1) 的右端除以 $a$ 后随 $a$ 非增，只需验证 $N H(L_0(a_*)/N)>2T a_*\sin h\cos h$。程序对每个 $3\le k\le n$ 细分 $h\in[\eta,\pi/2]$。从任意 $0<x_0<1$ 的 $F$ 下切线可得
$$
 H(\ell)\ge2\sqrt{\beta F'(x_0)}\,\ell+2(F(x_0)-x_0F'(x_0)). \tag{2}
$$
程序在每个角盒选择一条这样的支撑。此处 (2) 仅用于复核 (1) 右侧的数值。

## 2　角度估计与剩余环长

写 $z_i=R_i e^{\mathrm i\theta_i}/\sqrt n$，$1-D\le R_i\le1+D$。每步取有符号半角 $t\in[-\pi/2,\pi/2]$，$2t=\theta_j-\theta_i\bmod 2\pi$。记
$$
 \alpha=R_i R_j,\quad a_-=(1-D)^2,\quad a_+=(1+D)^2,\qquad
 G_T(t,\alpha)=H(2\sqrt{\alpha/n}\sin |t|)-T\alpha \sin(2t)/n .
$$
实际弦长平方还多 $(R_i-R_j)^2/n$，故 $g_T(i,j)\ge G_T(t,\alpha)$。对固定 $t$，$G_T$ 关于 $\alpha$ 凹，因此下述仿射于 $\alpha$ 的比较只需查 $a_-,a_+$。

程序对所有支撑行验证
$$
 G_T(t,\alpha)\ge-M+c(t-w)_+^2,\qquad 0\le t\le\pi/2 . \tag{3}
$$
对 $n=9,10,11$ 的 $\epsilon=0$ 各行还验证
$$
 G_T(t,\alpha)\ge d(t-\pi/n)-L(\alpha-1),\qquad
 d\pi/n>L(1-a_-),\qquad L,d>0. \tag{4}
$$
取值见程序 SPECIAL，三列分别为 $1000T,1000L,1000d$。两式及后文的 (6) 仅须对正步作角盒检查。对负步，$G_T(-t,\alpha)\ge G_T(t,\alpha)$，所以 (3) 可用 $|t|$，(4) 可用有符号 $t$。角盒内用 (2) 下界 $H$，用中点切线上界 $\sin(2t)$。减去待证右端后得到凹下界，只须核对两个端点。

对 $k$ 点简单环，$\sum t$ 是 $\pi$ 的整数倍。若为正，由算术几何平均及剩余质量，
$$
 \sum(\alpha-1)\le \sum_{\mathrm{环}} R_i^2-k\le(n-k)(1-a_-).
$$
于是 (4) 足以使环费用非负。若绕数非正，置 $q=\sqrt{\beta/n}$，用 $\epsilon=0$ 时的 $H(\ell)\ge2\sqrt\beta\,\ell$。对 $t\ge0$，
$$
 G_T(t,\alpha)\ge -2t\left(T a_+/n-2q(1+D)\right)_+,\qquad
 G_T(-t,\alpha)\ge 8q(1-D)t/\pi .
$$
第一式先用 $\sin(2t)\le2\sin t$，再用 $T\alpha/n-2q\sqrt\alpha$ 在 $[0,a_+]$ 上的凸性。程序查 $4q(1-D)/\pi>T a_+/n-2q(1+D)$，因此负步可抵消正步。这个非正绕数论证也用于下文的七点加强。

## 3　允许质心偏移的开路径

由全图零质心，
$$
 \left|\sum_{i\in I}e^{\mathrm i\theta_i}\right|
 \le U=nD+\sqrt{n(11-n)}\,v .
$$
一条 $k$ 步简单开路径所含 $k+1$ 个单位方向之和的模至多 $n-1-k+U$。按[圆周证明第 3 节](../ElevenState/Circle.md)，在展开相位上取路径中点作为参考。与步长 $2w$ 的等距排列比较投影，每步的角偏差 $2(|t_j|-w)_+$ 在所有点中累计权为 $h_j=\min(j,k+1-j)$。奇数步的中央边按两端各半计算。余弦在 $[0,\pi]$ 非增且为 1-Lipschitz，超过 $\pi$ 的实际角距可先截到 $\pi$ 作为余弦下界。故
$$
 2\sum_{j=1}^k h_j(|t_j|-w)_+
 \ge \frac{\sin((k+1)w)}{\sin w}-(n-1-k)-U.
$$
将 (3) 相加并用柯西，开路径费用至少为 $-P$，其中
$$
 P=\max_{1\le k<n}\left[
 kM-c\frac{\left(\sin((k+1)w)/\sin w-(n-1-k)-U\right)_+^2}
 {4\sum_j h_j^2}\right]_+ . \tag{5}
$$
$w=c=0$ 的行直接取 $(n-1)M$。这是对任意相位的估计。

## 4　七点的角度偏差与面积乘子

在 $n=7$、$D=v=.01$ 时，取 $\beta=15,\epsilon=0$，设
$$
 \eta=\pi/7,\quad T_0=24.190,\quad d=1.94,\quad L=1.197.
$$
程序额外检查
$$
 G_{T_0}(t,\alpha)\ge d(t-\eta)-L(\alpha-1)+4(t-\eta)^2,
 \qquad 0\le t\le\pi/2 . \tag{6}
$$
负步的 $G_{T_0}$ 非负，故对 $t<0$ 可将右端最后一项换成 $.8$，因 $d\eta-L(1-a_-)>.8$。第 2 节的非正绕数论证对 $T_0\le T\le T_0+.24$ 均适用。

在 $I$ 内完全图上选择最大的 $s\in[0,.24]$，使所有简单环的 $g_{T_0+s}$ 总费用非负。$s=0$ 时由第 1 节已认证的 $T=24.193$ 支撑保证，选取最大值可行。下面证明简单开路径的费用下界可取
$$
 -P(s),\qquad P(s)=.073+\sqrt{1.614s}+.88s . \tag{7}
$$

**若 $s=.24$。** 原 $T=24.193$ 的 (5) 给 $P\le.69$。每条开路径的有向面积至多 $6a_+/7<.88$。故将乘子调至 $T_0+.24$，费用至多再损失 $.88\cdot .24$，由 $.073+\sqrt{1.614\cdot .24}>.69$ 得 (7)。

**若 $s<.24$。** 必有一个正面积简单环在 $T_0+s$ 恰好取等。其绕数为正。确实，若绕数非正又有正面积，则至少一条非零步，非正绕数证明中的严格比较使总费用严格为正。记该环面积为 $A$，由 $\sum R_i^2\le7$ 得 $A\le1$，故 $\sum g_{T_0}=sA\le s$。相加 (6) 及其负步版本可见，少于七点时至少有 $(7-k)(d\eta-L(1-a_-))>.8$ 的费用。有任一负步时至少有 $.8$ 的费用。绕数大于 1 时至少有 $d\pi$ 的费用。这三种情况均不可能。于是该环恰好经过全部七点，绕数为 1，且
$$
 4\sum_{j=0}^6(t_j-\eta)^2\le s,\qquad t_j\ge\eta-\sqrt{.24/4}>.2 .
$$
因此沿此顺序展开半角为 $\theta_j/2=j\eta+\delta_j$，其中 $\delta_j$ 为周期七的量。任取两个点，沿连续 $r$ 步求和并利用七步偏差总和为零，得
$$
 d|\delta_j-\delta_i|\le d\sqrt{\frac{r(7-r)}7\frac{s}4}
 \le\sqrt{1.614s}<.63 .
$$

对任一正向半角边，沿该排序跨过 $r\ge1$ 步，故 $t=r\eta+\delta_j-\delta_i$。由 (6)，
$$
 g_{T_0}(i,j)\ge d(\delta_j-\delta_i)-L(\alpha-1). \tag{8}
$$
负向半角边的 $|t|>.2$，因正向排序的每个相邻间隔都超过 $.2$。故其费用至少 $4\sqrt{15/7}(1-D)\sin(.2)>1$，同样满足 (8)。直径可任选符号。

沿任一 $m$ 步简单开路径，(8) 的第一项望远镜相消。每个内点在 $\sum\alpha$ 的算术几何平均界中权重为 1，端点各为 $1/2$，其余为 0，因此
$$
 \sum(\alpha-1)\le\min\{m(a_+-1),(7-m)(1-a_-)\}
 \le 3\max(a_+-1,1-a_-).
$$
乘 $L$ 后小于 $.073$。再加上调整乘子的面积损失至多 $.88s$，即得 (7)。

**消去 $s$。** 在[正文](README.md)式 (2) 用 $T=T_0+s,P=P(s)$。记 $m=(1-D)/\sqrt7<.38$，程序核对 $15m>v\sqrt{15^2+(T_0+.24)^2}$。由于 $\rho\ge1$，且 $T\mapsto\sqrt{15^2+T^2}$ 为 1-Lipschitz，超过 $(T_0,.073)$ 基准下界的部分至少为
$$
 (1-v^2-.38vC-.88Cu)s-Cu\sqrt{1.614s}.
$$
若盒中 $C\le C_+,u\le u_+$，且 $W_*=1-v^2-.38v C_+-.88 C_+u_+>0$，对 $\sqrt s$ 配方，得到一条额外的 $\epsilon=0$ 支撑。它使用 $(T_0,.073)$ 的式 (2)，再减去 $1.614(C_+u_+)^2/(4W_*)$。这一步没有把所有开路径都当成正七边形的相邻边。
