# 高相干三次界的 Lean 核验

[Coherence.lean](Coherence.lean) 的 `Five.Bridge.Coherence.strict_high_coherence` 对应[主稿定理 3](../../07_Coherence/定理与证明.md) 式 (4) 的严格不等式。**这是一条带几何前提的机器证明。** 设状态数有限，跃迁率非负且具有双向支持，流平衡，稳态权重有严格正下界 $p$。若满足下文的弦几何前提，则任一非零后向本征模态 $z$ 在 $\omega\ne0$ 时均满足

$$
p|\omega|^3<C_*r^2\sigma,\qquad
C_*=\max_{0<x<1}\frac{x^2}{\pi\operatorname{atanh}x}.
$$

不要求归一化或不可约性。$k_{ii}$ 按跳率约定可取零。若只有下文删去能量改进项的环估计，`high_coherence` 仍给出非严格式，并允许 $\omega=0$。

## 手证输入与范围

令 $A$ 是闭链有向双倍面积，$\ell_e=|v-u|$。在简单状态环上标签不重复，平面读数仍可重复、共线或自交。`ChordBound z` 要求对所有这样的环有

$$
 2\pi|A|^3\le\left(\sum_e\ell_e m_e^{1/4}\right)^4,\qquad
 m_e=\frac{|u|^2+|v|^2}{2}-\frac{\ell_e^2}{6}.
$$

该条件是定理的显式参数。由主稿第 2 节所述 Csató 加权等周不等式及其对自交曲线的延拓，取折线本身，再对每条弦 $w(t)=(1-t)u+tv$ 用 Jensen 即得。具体地，$\int_0^1|w(t)|^2\,dt=m_e$，故 $\int_0^1|w(t)|^{1/2}\,dt\le m_e^{1/4}$。零步的带权长度为零。**等周定理、自交延拓、逐段积分与 Jensen 属于手证。** 主稿中更强的圆弧替换、联合界、取等分类、环族渐近达到 $C_*$ 以及二阶余项也在本文件的核验范围以外。

## 机器证明经过

1. `walk_four` 与 `ChordBound.deficit` 证明边上四次 Hölder 和弦均方求和。写 $Q_C=\sum_{i\in C}|z_i|^2$，$L_{4/3}=\sum_e \ell_e^{4/3}$，则
   $$
   2\pi|A|^3\le \left(Q_C-\tfrac16\sum_e\ell_e^2\right)L_{4/3}^3.
   $$
   `ChordBound.cycle` 删去改进项给出 `CycleBound`。
2. `ChordBound.strict_cap` 从有限个读数取所有正平方步长的共同正下界 $\delta$，取最小值时把零步的候选值替换为 $1$。若 $Q=\sum_i|z_i|^2>0$，则 $M=\max(0,Q-\delta/6)<Q$。正长度环至少损失 $\delta/6$，全零步的环两边都为零。因此可统一使用 $2\pi|A|^3\le M L_{4/3}^3$。
3. `cube_potential` 用路径势函数找出同一个 $u$，使每一对状态均满足
   $$
   2\pi|v_{ij}|^3\le M|z_j-z_i|^4,\qquad
   v_{ij}=[z_i,z_j]+u_j-u_i .
   $$
   这一步直接应用有限最长路径定理，无需另行给定流环分解。
4. `flux` 取有序对 $a=f_{ij}, b=f_{ji}$，在 $a\ne b$ 时令 $x=|a-b|/(a+b)$，得到
   $$
   |a-b|^3\le (a+b)^2\pi C_*\operatorname{ent}(a,b),\qquad
   \operatorname{ent}(a,b)=\tfrac12(a-b)\log(a/b).
   $$
   $a=b$ 时单独处理，含零对。$\sigma=\sum_{i,j}\operatorname{ent}(f_{ij},f_{ji})$ 与主稿无向边只计一次的约定一致。
5. `sum_cube` 用齐次 Young 不等式证明带符号的有限和三次界，包括零分母情形。`cubic_current` 对两个指标依次求和，平衡性使势差相消。这里 $\sum (a-b)v_{ij}=2W$，$\sum (a+b)|z_j-z_i|^2=4D$，因而 $|W|^3\le C_* M D^2\sigma$。`mode_with` 再用 $W=\omega V,D=rV$ 得到 $|\omega|^3V\le C_* M r^2\sigma$。结合 $pM<pQ\le V$ 与 $\omega\ne0$，即得严格版。
6. 标量证明独立于几何。令 $H(x)=\log((1+x)/(1-x))/2$，$E(s)=2(1-s^2)H(s)-s$。`exists_root` 用 $1/2\le\log 2\le1$ 及介值定理在 $[3/5,31/33]$ 内找到根。`tangent` 对 $3/5\le s<1$ 且 $E(s)\ge0$ 证明 $x^2\le2s(1-s^2)H(x)$。证明使用差函数导数分子 $2(s-x)(1-s^2-sx-x^2)$ 的符号。`sharp_scalar`、`sharp_cap` 和 `unique_root` 证明根在 $(0,1)$ 内唯一，且标量最优值在该根达到，等于 $2s(1-s^2)/\pi$。这一最优性结论针对单变量比值。模型族上的最优性还用到主稿的环族构造。
