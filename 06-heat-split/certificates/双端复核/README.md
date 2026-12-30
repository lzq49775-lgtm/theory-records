# 双端结构的独立复核

[受审稿](../双端结构/README.md) · [两台精确界](../联合边界/README.md) · [支撑斜率与闭包](../联合边界/计算.md) · [形状及无损阈值处的三次渐近](形状.md)

**结论。** 未发现影响受审稿主定理的缺口。设 $0<m<r<1,\ a=1-r,\ 0<g<aM$，且 $Q(g)<g$。在每支一台理想逆流器、名义冷出口等温、运行中仅重分总量固定的冷侧流率的模型内，每个有限支撑闭包极小网络都含 $0,\infty$ 两型。正有限支路若出现，在无约束价下必有 $1<x<c_h$。两参数取小式与有损时 $Q(g)/g$ 的严格单调性均成立。热导、热侧流率和造价在不同设计之间未统一限幅。

* 保留极小网络中**任意一类**正有限支，再重算权重，就得到同值三支极小网络。原网络为这些三支极小网络的凸组合。两个极端的权重各有正下界。
* 若三支能严格优于两支，这种优势恰占一个开区间。区间上 $Q$ 凹，$g-Q(g)$ 严格递减。在无损端附近 $Q$ 严格凹，且损失按到无损阈值距离的三次方趋零。详见[证明与系数](形状.md)。
* 在全部设备和全部可行 $g$ 间，最大绝对损失的上确界可由一条标量方程算出，只有一组两端权重取到闭包最大值。见第 5 节。

## 1　已有工作和查新范围

2026-12-27 UTC 先看原查新（内部记录未收录）、一次复审（内部记录未收录）、[特定参数的唯一性](../三支结构/README.md)及其独立复审（内部记录未收录），再按 parallel heat exchangers、stream splits、changing constraints、isothermal mixing、outlet temperatures、worst-case efficiency loss、price of fairness 查询公开文献。未上传文件、公式或新算例。

- [Jäschke 与 Skogestad，2014，定理 1](https://skoge.folk.ntnu.no/publications/2014/jaschke-hen-paper-cce-morari-issue/impress.pdf#page=3)研究固定系统的边际最优条件。[Bernardino 等，第 2 页](https://skoge.folk.ntnu.no/publications/2022/bernardino_pse2021-2022-HEX-with-changing-constraints/Bernardino_etal_PSE_2021_final.pdf#page=2)的并联案例处理各支冷出口温度上限。
- [Bertsimas、Farias、Trichakis，The Price of Fairness](https://web.mit.edu/dbertsim/www/papers/Fairness/The%20Price%20of%20Fairness.pdf#page=1)已研究施加分配准则的相对效率损失。[Pinelis 的矩集极点结果](https://arxiv.org/abs/1204.0249)可解释三行矩后存在至多三点的极值表示。具体极值支撑必须同时含两端仍依赖换热器模型。
- 本项目已有任意 $g$ 的三支上限、两支精确解、特定点及邻域的唯一三支解。受审稿新增任意有损 $g$ 的强制双端结构、两参数公式与严格递增的最低保留比例。所核公开材料未见同一命题，不能据此断言全球首创。

## 2　接触条件的严格性

记 $D,E$ 的价格项采用 $x-1$，$T=D-ap,\ V=E-az$ 的价格项采用 $x-r$。$p$ 是无约束最优价，$z$ 是任取的受限最优价。由于至少一支严格超限，在 $p>0$ 处的受限总需求严格小于 1，故 $0\le z<p<p_U=f'(U)$。零受限价不能删去。

对给定 $z$，$B_z(y)=\min_{G(\nu)\ge y}\langle E(z)\rangle_\nu$ 凸且非减。若闭包极小网络 $\mu$ 满足 $G(\mu)=g,\ P(\mu)=Q(g)$，则 $\langle E(z)\rangle_\mu=B_z(g)$。严格富余的竞争网络可掺入名义边际为 $z$ 的单台，直到 $G=g$，且不增线性目标。由[变分式第 3 节](../联合边界/计算.md)的单边导数论证，任意内点支撑斜率 $\lambda$ 为正，所有正权类型同时取到
$$
 \min_h [E_h(z)-\lambda D_h(p)]=Q(g)-\lambda g<0 .
$$
严格性来自试用名义边际为 $z$ 的设备，其 $E(z)=0,\ D(p)>0$。$z=0$ 时试用饱和端。基准平移后只保证 $\min_h\Psi_h\le0$，其中 $\Psi_h=V_h(z)-\lambda T_h(p)$，因为 $\Psi_\infty=0$。

若有接收支 $1<x\le c_h$，在 $E(z)$ 中试用 $x$ 给出 $E(z)\ge D(p)+(p-z)(x-1)>D(p)\ge0$，故 $\lambda>1$。记 $\delta=p-z$，由 $\Psi_h\le0$ 得
$$
 \delta(x-r)\le(\lambda-1)T_h(p)<(\lambda-1)(1-p)(x-r),
 \qquad B=(\lambda-1)(1-p)-\delta>0 .
$$
严格号只用了 $F_h(x)<x$，在 $x=c_h$ 时仍有效。

* 有限型 $x<r$ 时 $T_h(p)\le(1-p)(x-r)$，故 $\Psi_h\ge B(r-x)>0$。
* 有限型 $r\le x\le1$ 时 $T_h(p)<0$，故 $\Psi_h\ge(1-\lambda)T_h(p)+\delta(x-r)>0$。在 $x=r$ 用 $F_h(r)<r$。
* 据此和守恒得到 $\infty$ 在支撑中，故 $\min\Psi=0$。对 $x\ge c_h$，令 $\eta=c_h/U,\ X=x_0(p)>U,\ \Delta_h=F_h(x)-F_h(c_h)-p(x-c_h)$，直接相减有
$$
 \Psi_h-\eta\Psi_0=(1-\eta)rB+\lambda(\eta\Delta_0-\Delta_h).
$$
[单支比较第 4 节](../联合边界复核/保留比例下界.md)证明 $\Delta_h\le\eta\Delta_0$，这里只复用其解析部分。固定 $s<m$ 时 $t_s>t_m$，$\partial_h\log\ell_s=I(t_s)/(1+hI(t_s))$ 随 $t_s$ 严增，因此达到 $s$ 的相对倍率 $\ell_m/\ell_s$ 随 $h$ 递减。在 $yc_h$ 处固定 $y\ge1$ 时温升不增，且 $\ell_m/y-h$ 递减。由 $F'_h(yc_h)=s^2L'(\ell_m/y-h)$ 得到边际比较，积分便得所引结果。正有限型 $\eta<1$ 于是 $\Psi_h>0$，包括 $x=c_h$ 时。故严格超限只能来自 $0$ 型。

**若所有接收支均严格超限，须另证。** 这时不能假定 $\lambda>1$。令 $v>u_*$ 满足 $R(v)=g/a$，$H(v)=f(v)-r-(v-r)f'(v)$，$\beta=H(v)/A>0$。由[两台证明式 (6)、(8)](../联合边界/README.md)，
$$
 g-\beta q\le f'(v)\sum_{i\in I}w_i\kappa_i(x_i-r)\le af'(v).
$$
故 $q\ge aA/(v-r)$。$q<g$ 强制 $v>U$，下界正是 $Q_2(g)$。极小网络必须处处取等。第一步的接收支只能是 $0$ 型且 $x=v$。第二步使用
$$
 (1-\ell)T=\sum_{j\notin I}w_j\{a+F_j(x_j)-x_j\}\le a\sum_{j\notin I}w_j .
$$
正价格下有限型响应严格为正，故 $F_j(x_j)<x_j$，包括 $x_j=1$。这排除了不动支路，非接收支只能是 $\infty$ 型。此证也覆盖 $U\le u_*$。

## 3　任留一类有限支就足够

若有有限中间类型，沿用受审稿中的 $S_0,S_i,K=g/a$，记 $Y=Q(g)/a$。两个极端均有正权，故 $\Psi_i=0$ 对每个在用类型成立。取平均得
$$
 Y=z+\lambda(K-p)<K.
$$
有限接收支有 $x_i<c_i$，在 $V_i(z)$ 试用 $x_i$ 后可以加一点流，严格改善。恒温端的 $V_0(z)$ 在 $U<X$ 取到，比试算 $T_0(p)+\delta(X-r)$ 严格小。故
$$
 S_0<K<p+\frac{\delta}{\lambda-1}<S_i
 \qquad\text{对每一类正有限支都成立。} \tag{A}
$$
其中 $S_0<K$ 来自 $K$ 是所有接收支割线斜率的正加权平均。由 $Y<K$ 才能把 $K$ 放在每个 $S_i$ 左侧。

置 $\gamma_i=w_i(x_i-r)/a$，$\gamma_0=w_0(X-r)/a$。对每个有限中间类型 $i$ 取
$$
 t_i=\frac{K-S_0}{S_i-S_0},\qquad \pi_i=\gamma_i/t_i .
$$
由 (A) 有 $0<t_i<1$，由 $\sum_i\gamma_i(S_i-S_0)=K-S_0$ 得 $\sum_i\pi_i=1$。取三支分布
$$
 \mu_i=\frac{a(1-t_i)}{X-r}\delta_0+
        \frac{at_i}{x_i-r}\delta_{h_i}
       +\left(1-\frac{a(1-t_i)}{X-r}-\frac{at_i}{x_i-r}\right)\delta_\infty .
$$
这里 $\delta_h$ 表示单点分布。$\mu=\sum_i\pi_i\mu_i$，每个 $\mu_i$ 仍以 $p$ 平衡且 $G=g$。其线性试算 $\langle E(z)\rangle_{\mu_i}=a[z+\lambda(K-p)]=Q(g)$，所以每个 $\mu_i$ 都达到 $Q(g)$，且 $z$ 也是其受限最优价。这个分解不要求中间类型唯一。

**受限解的两种情况。** 先把恒温端截到 $U$。有限支的倍率应取
$$
 \widehat x=\min\{c_h,\ x+(X-U)w_0/w_h\}.
$$
若未触顶，$z=F'_h(\widehat x)<p<p_U$，饱和端留在 $r$。若触顶，$z=0$ 可行，剩余流量退回饱和端，其倍率在 $[r,1)$。两种分配都有共同支持价格。两参数式中的候选集开，故保留取下确界的写法。$Q<Q_2$ 时存在合法参数取到它。

还可排除三支极小网络恰在两种情况的接合点。若 $x+(X-U)w_0/w_h=c_h$，则从 0 到 $F'_h(c_h)>0$ 的每个 $z$ 都是最优价。对各 $z$，$\Psi_0=\Psi_h=0$ 必须成立，即
$$
 A-z(U-r)=\lambda T_0(p),\qquad mc_h-r-z(c_h-r)=\lambda T_h(p).
$$
在 $z=0$ 有 $T_0(p)>0$。两式消去 $\lambda$ 后若对两个不同 $z$ 成立，则 $(mc_h-r)/(c_h-r)=A/(U-r)$，与 $c_h<U$ 和该割线严格递增矛盾。

## 4　最低保留比例和两个端点的权重

受审稿的稀释论证正确。无约束价分别为 $p,z$ 的两组网络在 $p\ne z$ 时混合，$G$ 的凹性严格，因为取等需要一个共同最小化价格。新增单台取名义边际 $z$，则其 $E(z)=0$，包括 $z=0$ 时的饱和端。故 $G(\mu_t)>tg_2,\ P(\mu_t)\le tQ(g_2)$。取 $G(\mu_t)=g_1$ 时由 $Q(g_2)>0$ 得严格比例不等式。这里无需 $t\mapsto G(\mu_t)$ 单调。

对每个有损极小网络，记 $p_1=f'(1),\ b=-\log(1-r)$，有
$$
 \boxed{\quad w_0\ge\frac{g-Q(g)}{b-mU}>0,\qquad
 w_\infty\ge\frac{g}{ap_1}>0 .\quad}
$$
把恒温端超限量全部退给饱和端即为受限可行解，故损失至多 $w_0[f(X)-f(U)]\le w_0(b-mU)$。又 $g\le p_1\sum_{x_i>1}w_i(x_i-1)=ap_1w_\infty$。未声称常数最优。

两界也适用于任意近极小序列中相应端点邻域权重的下极限，即使台数发散。固定一个端点及其邻域，取连续函数 $\phi\in[0,1]$，在该端点为 1，在邻域外为 0。对每个网络把[三行矩压缩](../联合边界/计算.md)增加一行 $\langle\phi\rangle$ 不变的约束，可压至至多四支，$G$ 不变且 $P$ 不增。取 $\langle\phi\rangle$ 趋向下极限的子列，再由紧性取压缩网络的极限，即得到有限支撑闭包极小网络。此时 $\langle\phi\rangle$ 至少为端点权重，故原序列的邻域权重下极限满足同一界。论证也允许 $G\to g,\ P\to Q(g)$。

## 5　不固定增量时的最大绝对损失

令 $v_0>\max(U,u_*)$ 唯一满足 $H(v_0)=A$。根存在且唯一，因为 $H(u_*)=0,\ H(U)<A,\ H(+\infty)=b-r>A$，且 $H'(v)=-(v-r)f''(v)>0$ 对 $v>1$ 成立。则
$$
 \boxed{\displaystyle\sup_{\text{正有限设备组}}(g-q)=a f'(v_0).}
$$
这是固定 $r,m$、允许 $g$ 变化的结论。直接在[两台证明式 (6)、(8)](../联合边界/README.md)取 $v=v_0$，超限接收支满足 $B_i-\widehat B_i\le f'(v_0)(x_i-r)$，未超限接收支左端为零而右端正。加权即得上界。取等要求所有接收支为 $0$ 型且 $x=v_0$，所有非接收支为 $\infty$ 型。权重唯一，为 $a/(v_0-r)$ 及其补数，对应 $g_0=aR(v_0)$。两支正有限设备可在精确保持 $g_0$ 下逼近。这个公式是已有切线不等式的直接推论，未用三支形状定理。

全部推导依赖列出的单台性质与先前闭包证明，未用 Lean 形式化。
