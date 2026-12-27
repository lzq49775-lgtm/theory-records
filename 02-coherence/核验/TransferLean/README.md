# 相邻环交点转移和正流求和的 Lean 核验

**结论与边界。** [Concrete.lean](Concrete.lean) 的 `RingTransfer.Scalar.scalar_mode` 把[全相干比精确解](../../07_Coherence/全相干比精确解.md)第 3 节的支撑函数、第 7 节的转移、第 2 节的求和及本征模态换算串联起来。它是**带几何和环分解前提的上界及取等必要条件**。在该开区间的任一点，包含两环并列的交点，存在一个固定分支 $a$ 和共同斜率 $b>0$，使
$$
t=r/|\omega|,\qquad
\frac{p\omega^2}{r\sigma}\le\frac{1}{tF_a(t)}.
$$
若取等，则 $V=p$，所有非零读数所在状态的稳态概率为 $p$，所有正流环有同一方向、正面积和同一个分支的标准几何形状，每条环在式 (4) 的下界和共同支撑上都取等，分解后的能量和等于 $D$。交点处固定 $a$ 的存在量词位于环上的全称量词之外。

## 已核验的步骤

1. [Analysis.lean](Analysis.lean) 从 $\psi(y)=\log(y+\sqrt{1+y^2})+y\sqrt{1+y^2}$ 出发证明 $\psi'(y)=2\sqrt{1+y^2}$。弹性 $y\psi'(y)/\psi(y)$ 的导数与
   $$
   (1+2y^2)\operatorname{asinh} y-y\sqrt{1+y^2}
   $$
   同号。该差在 $0$ 为零，导数为 $4y\operatorname{asinh}y>0$。因此对任意 $A,B>0$ 和 $u>v>0$，$A\psi(\sqrt b\,u/2)/(B\psi(\sqrt b\,v/2))$ 在 $b>0$ 上严格递增。有效长度较短时比值严格递减。第 7 节只需要弱单调性。
2. [Tangency.lean](Tangency.lean) 用两正参数 $C,u$ 定义
   $$
   F(t)=\frac C2\log\frac{t+u}{t-u},\quad
   \beta(t)=\frac{Cu}{t^2-u^2},\quad
   H(b)=C\psi\!\left(\sqrt b\sqrt{u/C}\right).
   $$
   对 $t>u,b>0$ 证明 $H(b)\le F(t)+bt$，等号当且仅当 $b=\beta(t)$。证明包含严格极小性、极小值的显式计算和正性。若 $0<v<u<x$ 且 $F_{C,u}(x)=F_{B,v}(x)$，由弹性直接推出 $\beta_{B,v}(x)<\beta_{C,u}(x)$。手稿中的参数对应为 $C=2j/\sin(2H_j)$、$u=\tan H_j$，于是 $2\sqrt{u/C}=2\sin H_j/\sqrt j$。将三角函数代回这一步属记号对照。
3. [Transfer.lean](Transfer.lean) 的通用引理只需支撑式 (5)、比值弱单调性、标准环费用、非标准候选的有效长度方向以及一个交点处的弱互斥。候选使用 $\le$，允许两端的环索引相同。两条支撑不等式已能推出 $\beta$ 非增。若当前候选传到交点，则另一端没有非标准候选。另一端斜率 $\gamma$ 若落在当前斜率和本端交点斜率之间，式 (5) 的严格性导致矛盾。余下情形用
   $$
   \begin{aligned}
   F_j(t)+\beta_j(t)t
     &=H_j(\beta_j(t))\le F_j(x)+\beta_j(t)x,\\
   (\gamma-\beta_j(t))(t-x)&<0
   \end{aligned}
   $$
   直接推出 $F_j(t)+\gamma t<F_j(x)+\gamma x$。这里 $x=t_\times$，$H_j(b)$ 指正环的几何费用 $\mathcal H^j_b$。这一推导省去积分，也无需另一端在当前 $t$ 可行。
4. [Aggregation.lean](Aggregation.lean) 从带符号面积和证明绝对值估计及其取等方向，逐环处理正面积和零面积，再按正权求和。零面积环的熵产严格为正，不能取等。推出 $\sigma\ge |W|F_a(t)>0$ 和 $W^2/(D\sigma)\le1/(tF_a(t))$。此处 $W$ 沿用本地 Lean 中的带符号定义，正文第 2 节的 $W$ 对应 $|W|$。
5. [Modes.lean](Modes.lean) 复用 [Markov.lean](../Markov/Markov.lean) 的 `spectral` 和 `pseudo_mode`，证明 $W=\omega V,D=rV,r>0$ 所需的换算及 $Q=1$ 时的质量取等条件。[Concrete.lean](Concrete.lean) 把前四步接入该换算。

## 仍需从手稿提供的输入

- `Inputs` 规定相邻分支在 $t$ 坐标的区间 $(lo,hi)$ 和共同交点 $x$，其中 $v\le lo<x<hi$ 且 $u<x$。分支按 $t\ge x$ 选 $j=k$、$t\le x$ 选 $l=k+1$，并列时两者可选。交点的存在、唯一性、整数包络上的最优性和这些区间对全部相干比的覆盖另需证明。连续接触点及五态低相干段不在此区间引理中。
- 每条正面积环的几何费用须可写成 $A_0\psi(\sqrt b\,\ell_{\rm eff}/2)$，$A_0,\ell_{\rm eff}>0$。按式 (4) 取 $A_0=1/(\tan h\, Z_C)$。标准环具有对应正环费用。第 4 节对当前非标准候选的有效长度判向、第 5–6 节交点两端的弱互斥是显式前提。几何读数、标准环的真实含义及这些前提对所有读数的成立性尚未从复平面坐标形式化。
- `Decomposition` 要求有限正权、每环非负 $d$、严格正熵产、带符号面积和、能量上界、熵产和及式 (4) 逐环费用下界。它连接同一网络的 $W,D,\sigma$，但未形式化从稳态净流构造简单环分解，也未形式化逐边极小化与 Jensen。零净流边长度为零仍需把总能量取等还原到边上。
- 总定理直接要求有限状态、非负跃迁率、正稳态权重下界、流平衡、归一化非实后向模态等。双向支持在正文用于构造真实熵产分解。不可约性用于第 8 节的网络分类。上述依赖和第 8 节余下的刚性推导、最优环构造及上确界处处达到仍由正文处理。
