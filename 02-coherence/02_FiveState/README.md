# 五态环常数的证明、取等分类与核验

以下给出闭链离散矩估计及取等分类。有限生成元形式化见[证明说明](../核验/Markov/README.md)。

## 1. 精确命题

设有限不可约连续时间链在每条允许的无向边上都有严格正的正反向速率，稳态概率为 $\pi_i$，$p=\min_i\pi_i$。每条无向边只计算一次，定向令
$$
a_e=\pi_i k_{ij},\qquad b_e=\pi_j k_{ji},\qquad
J_e=a_e-b_e\ge0,\qquad T_e=a_e+b_e>0 .
$$
记真实和伪熵产**率**为
$$
\sigma=\sum_e J_e\log(a_e/b_e),\qquad
\sigma_{\rm ps}=2\sum_e J_e^2/T_e .
$$
用自然对数与 $k_B=1$。取任意非零后向模态 $Gz=(-r+i\omega)z$，$(Gz)_i=\sum_j k_{ij}(z_j-z_i)$，其中 $r,\omega>0$。则
$$
\boxed{\quad p\omega^2\le c\,r\sigma_{\rm ps}< c\,r\sigma,\qquad
 c=\frac{3+\sqrt5}{40}=0.1309016994\ldots\quad}
$$
两边量纲均为时间的负二次方。两种熵产归一化下的最优普适常数相同。伪熵产取等当且仅当链为均匀五态近邻环且选第一谐波的正频率方向，允许状态重标、改变时间单位及模态非零复倍数。真实熵产只在极限中逼近。这里不加高相干条件。

这一结论依赖以下更一般的平面不等式。对任意有限闭链，允许重顶点、边长为零及自交，设
$$
A=\left|\sum_i[z_i,z_{i+1}]\right|,\quad
[u,v]=\operatorname{Im}(\bar u v),\quad
L=\sum_i\ell_i,\quad \ell_i=|z_{i+1}-z_i|,\quad
Q=\sum_i|z_i|^2 .
$$
则 $A^2\le cL^2Q$。其中 $A$ 是有向面积绝对值的**两倍**。若 $A>0$，取等当且仅当闭链是以原点为中心、按边界顺序恰走一圈的正五边形。平移后以顶点均值为原点可使 $Q$ 最小。

## 2. 从几何得到熵产界

写 $V=\sum_i\pi_i|z_i|^2>0$。边 $i\to j$ 对 $\sum_i\pi_i\bar z_i(Gz)_i$ 的实部贡献为
$-T_e\ell_e^2/2 + J_e(|z_j|^2-|z_i|^2)/2$，虚部贡献为 $J_e[z_i,z_j]$。稳态流入等于流出使平方差项相消。因此
$$
rV=\frac12\sum_e T_e\ell_e^2,\qquad
\omega V=\sum_e J_e[z_i,z_j].
$$
在正流有向子图里，从正边出发沿正出流继续直至第一次碰到重复顶点。截出简单环，扣去该环的最小流量，再迭代。每次至少消去一条正边，保持各点守恒。所得 $J_e=\sum_{C\ni e}j_C$，其中 $j_C>0$。简单环不重复状态，故 $Q_C\le V/p$。这里状态可不同而复读数相同。
$$
\omega V\le\sum_C j_C A_C
\le\sqrt{cV/p}\sum_C j_C L_C
=\sqrt{cV/p}\sum_e J_e\ell_e .
$$
最后用柯西不等式
$(\sum_e J_e\ell_e)^2\le(\sum_e J_e^2/T_e)(\sum_e T_e\ell_e^2)=\sigma_{\rm ps} rV$。
对 $u\ge1$，函数 $\log u-2(u-1)/(u+1)$ 在 1 处为零，导数为 $(u-1)^2/[u(u+1)^2]$。因 $\omega>0$ 至少一条边 $J_e>0$，故 $\sigma_{\rm ps}<\sigma$。这给出第 1 节的两重界。整个论证也直接给出对任意复读数的 $W^2\le c\,Q D\sigma_{\rm ps}$，此处 $Q$ 为所有状态的读数平方和，$W$ 与 $D$ 分别为上述二式的右端虚部与正耗散项。可先减去这些读数的算术平均。

## 3. 闭链的两个面积估计

$L=0$ 时结论显然。删除零长边可保持 $A,L$ 并减少或保持 $Q$。先对剩余正边论证，记
$$
B=\sum_i\ell_i^2,\qquad w_i=\ell_i/L,\qquad
x=\sum_i w_i^2=B/L^2,\qquad y=2A/L^2 .
$$
闭合性与三角不等式给出 $0<w_i\le1/2$，故 $\sum_i w_i=1$，$0<x\le1/2$。记 $m_i=(z_i+z_{i+1})/2$，$u_i=z_{i+1}-z_i$。逐边有 $[m_i,u_i]=[z_i,z_{i+1}]$。把所有中点一起旋转 $90^\circ$ 后对拼接向量用柯西，得到
$$
 A^2\le B\sum_i|m_i|^2=B(Q-B/4).\tag{1}
$$
另一方面对 $\alpha,\beta>0$、$\gamma=\alpha+\beta<\pi$ 有
$$
2|[u,v]|\le \cot\alpha\,|u|^2+\cot\beta\,|v|^2-\cot\gamma\,|u+v|^2 .
$$
确实，$P=\cot\alpha-\cot\gamma=\sin\beta/(\sin\alpha\sin\gamma)>0$，交换 $\alpha,\beta$ 得 $R>0$ 且 $PR=1+\cot^2\gamma$。由 $P|u|^2+R|v|^2\ge2\sqrt{PR}|u||v|$，以及
$|[u,v]|+\cot\gamma\,u\cdot v\le\sqrt{1+\cot^2\gamma}\,|u||v|$ 即得。给各边赋角 $\pi w_i$，合并连续两边时把角相加。若至少剩三边，合并角小于 $\pi$，即使合并所得向量为零也能继续。两倍有向面积因合并改变 $[u,v]$。最后两边互为反向、两角互补，余切加权平方和与面积都为零。逆推并取三角不等式有
$$
y\le\sum_i w_i^2\cot(\pi w_i).\tag{2}
$$

## 4. 一条切线与有限矩估计

令 $a=1/5$，$f(t)=t\cot(\pi t)$，$q=f(a)$，$b=-f'(a)=\pi a\csc^2(\pi a)-\cot(\pi a)$。设 $z=\pi t$，则在 $0<t\le1/2$ 上
$$
f''(t)=-\frac{2\pi(\sin z-z\cos z)}{\sin^3 z}\le-2\pi/3<-2 .
$$
因为 $\sin z-z\cos z-\sin^3 z/3$ 在零点取零且导数 $\sin z(z-\sin z\cos z)\ge0$。故 $f(t)+t^2$ 不超过在 $a$ 的切线。用 $w_i$ 为权将此式与 (2) 相加，得到
$$
d=x-a,\quad \tau=\sum_i w_i(w_i-a)^2,\qquad y\le q-bd-\tau .\tag{3}
$$

**离散矩引理。** 当 $0\le d\le 1/40$ 时，任意长度的非负权重满足
$$
\tau\ge \frac7{40}d-7d^2 .\tag{4}
$$
反设不成立。右端至多为 $7/6400$。令 $I=\{i:w_i\ge1/20\}$、$n=|I|$，其余权重总和与平方和为 $t,u$。设 $T=\sum_{i\in I}(w_i-a)^2$。有
$$
u\le t/20,\quad \tau\ge T/20+9t/400,\quad
t\le49/1000,\quad T\le11/500,\quad
T=d+(n-5)/25+2t/5-u .
$$
若 $n\le4$，则 $(1-t)^2\le4x\le9/10$，与 $(951/1000)^2>9/10$ 矛盾。若 $n\ge6$，则 $T\ge1/25$，也矛盾。所以 $n=5$ 且 $d\le T$。

写 $h_i=w_i-a$，$s=\sqrt T$。在 $I$ 中，$\sum h_i=-t,\ \sum h_i^2=T$，每个 $h_i\ge-s$。求和非负式 $(h_i+s)(h_i-s/5)^2$ 可得
$$
\sum_{i\in I}h_i^3\ge-\frac45 T^{3/2}-\frac9{25}Tt .
$$
于是 $\tau\ge T/5-(4/5)T^{3/2}+(9/400-9T/25)t$。括号为正，函数 $v/5-(4/5)v^{3/2}$ 在 $0\le v\le11/500$ 单调递增。代入 $v=d$，再用
$1/40-(4/5)\sqrt d+7d>0$（二次式判别式为负），即与反设矛盾。

## 5. 常数的代数核验

由 $\cos(\pi/5)=(1+\sqrt5)/4$ 知 $c=a\cos^2(\pi/5)$ 及 $(a-c)q^2=ca^2$。可用有理区间
$$
0.13090\le c\le0.13091,\quad
0.27527\le q\le0.27528,\quad
0.442\le b\le0.443 .
$$
由 (3)、(4) 得 $0\le y\le q-md$，其中
$$
m=\begin{cases}
0.443,&d\le0,\\
0.617-7d,&0\le d\le1/40,\\
0.442,&d\ge1/40 .
\end{cases}
$$
$d=0$ 时两支给出相同的乘积 $md$。当 $x\le c$，显然 $(x-c)y^2\le cx^2$。否则展开
$$
cx^2-(x-c)(q-md)^2=d U(m)+d^2 Z(m),\quad
U(m)=2ac-q^2+2(a-c)qm,\quad Z(m)=c+2qm-(x-c)m^2.
$$
第一段 $U(0.443)<0$ 且 $Z>0$。中间段 $U(0.617)>0$，$Z>14(a-c)q$，正好抵消 $m$ 随 $d$ 改变的部分。末段 $U(0.442)>-0.007$，$Z>0.3$，且 $0.3/40>0.007$。这些严格比较直接用上述区间即可。因而
$$
(x-c)y^2\le cx^2
$$
且只有 $d=0$ 才可能取等。代入 $y=2A/L^2$，同 (1) 乘 $c$ 后相加，立即有 $xA^2\le cxL^2Q$。由于 $x>0$，这证明平面不等式。

## 6. 取等刚性和逼近

平面不等式若非退化取等，则 $d=0$、$y=q$，由 (3) 得 $\tau=0$。因此每个正边权皆为 $1/5$。式 (1) 的拼接向量柯西取等说明存在同一非零实常数 $\lambda$ 使 $u_i=i\lambda m_i$，这里等式右侧的 $i$ 是虚数单位。于是顶点逐次乘相同的单位复数 $(1+i\lambda/2)/(1-i\lambda/2)$，形成原点居中的正五边形或五角星。五角星的 $y=\cot(2\pi/5)/5<q$，被排除。被删掉的任何零边若不增加 $Q$，其重复顶点必须为零，但正五边形没有零顶点，所以不能出现。反向或正向正五边形均给取等。

对过程的伪熵产取等，边柯西的两向量 $J_e/\sqrt{T_e}$、$\sqrt{T_e}\ell_e$ 必成正比例。故 $J_e=0$ 当且仅当 $\ell_e=0$。每一个正流简单环都有正周长，且逐环的面积不等式、$pQ_C\le V$ 均须取等。固定一个这样的环，它恰含五个非零模态值，环内每个 $\pi_i=p$，环外模态值全部为零。任何从环内跨出到环外的边长度非零，必须有净流并落在另一个正流环上，但取等正五边形不含零顶点。不可约性由此排除所有环外状态。五个值互异，任何额外弦边也必须有净流，而五边形边界的唯一性排除弦。守恒使环边 $J_e$ 一致，边柯西又使 $T_e$ 一致。结合均匀稳态即得两方向各自恒定的近邻速率。

反过来，设顺、逆向速率为 $k_+>k_->0$，$\phi=2\pi/5$，$z_j=e^{i j\phi}$。记 $\delta=(k_+-k_-)/(k_++k_-)$。直接代入有
$$
p=1/5,\quad r=(k_++k_-)(1-\cos\phi),\qquad
\omega=(k_+-k_-)\sin\phi,
$$
$$
\sigma_{\rm ps}=2(k_++k_-)\delta^2,\quad
\sigma=2(k_++k_-)\delta\,\operatorname{artanh}\delta,\qquad
\frac{p\omega^2}{r\sigma_{\rm ps}}=c,\quad
\frac{p\omega^2}{r\sigma}=c\frac{\delta}{\operatorname{artanh}\delta}\longrightarrow c.
$$
极限是 $\delta\to0^+$，此时 $\omega/r=\delta\cot(\pi/5)\to0$。平衡点分子分母同时为零。附加 $\omega\ge r$ 后何者最优，本文不下结论。
