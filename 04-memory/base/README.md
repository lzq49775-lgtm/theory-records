# 多指数热松弛中温度反超的精确上界

**建议题名**　Sharp bounds on temperature reversal in multiexponential thermal relaxation under bounded bath histories

**研究问题**　已知系统中最慢、最快的松弛速率，可以把两份相同样品的温度先后次序反转到什么程度？只允许有限个正松弛速率、非负归一化权重，允许任意可测的有界热浴准备历史。有限模态数没有预设上限。

## 一、物理量及适用范围

考虑两份具有相同松弛谱的样品。每一份可由若干彼此独立、与同一热浴换热的集总单元构成，各单元满足一阶牛顿换热方程。以热容占比作为权重即可把下式理解为热容加权平均温度的响应。这给出一种具体实现。Lean 证明从下述卷积模型出发。

用冷热浴温差归一化温度。记 $s\ge 0$ 为准备阶段距零时刻的时间，$h(s)$ 为两热浴在 $-s$ 时的温度差，$|h|\le1$。取两个浴温分别为 $(1+h)/2$ 与 $(1-h)/2$ 就可以实现这样的输入。零时刻后两份样品进入同一冷浴。令

$$
F(s)=\sum_i p_i e^{-\lambda_i s},\qquad g(s)=\sum_i p_i\lambda_i e^{-\lambda_i s},
\qquad p_i\ge0,\quad \sum_i p_i=1,\quad \lambda_i>0.
$$

温差和衡量反超幅度的量为

$$
\Delta_h(t)=\int_0^\infty h(s)g(t+s)\,ds,\qquad
m_h(t)=\min\{\Delta_h(0),-\Delta_h(t)\},\quad t\ge0.
$$

正的 $m_h(t)$ 同时要求样品 A 起初较热、到 $t$ 时较冷。若开始时领先 3 K，后来落后 1 K，则计入的幅度为 1 K，再除以冷热浴温差。全文优化 $m_h(t)$，允许选择观测时刻 $t$。在两份样品各自始终处于不同恒温热浴的平衡初态下，$h$ 是常数，$\Delta_h(t)=hF(t)$ 无法变号。本文的反超来自准备历史和不同的松弛时间，不能据此断言热水更早结冰。

## 二、已形式化的主结果

**定理 1　端点谱达到全局最优。** 给定 $0<\ell<u$。在所有速率位于 $[\ell,u]$ 的有限谱、所有允许的 $h$ 及所有 $t\ge0$ 上，存在一个达到最大值的系统与方案。只需两个模态 $\ell,u$。样品 A 先冷后热，B 先热后冷，两者在零时刻前 $w$ 同时交换热浴，最后进入同一冷浴。最优温差只在一个正时刻过零。对竞争方案没有限制过零次数。

设 $A=2e^{-\ell w}-1,\ B=1-2e^{-u w},\ x=e^{-\ell t},\ y=e^{-ut}$。选取满足

$$
\frac{\log 2}{u}<w<\frac{\log 2}{\ell}
$$

的等待时间，使 $A,B>0$。对固定的 $w,t$，采用上述单次交换方案且允许选择谱时，精确最大值和一组取等权重为

$$
H(w,t)=\frac{AB(x-y)}{A(1+x)+B(1+y)},\qquad
p_{\rm slow}=\frac{B(1+y)}{A(1+x)+B(1+y)},\qquad p_{\rm fast}=1-p_{\rm slow}.
$$

**定理 2　观测时间可先确定。** 方程

$$
u e^{-(u-\ell)T}+(u-\ell)e^{-uT}=\ell
$$

有唯一正根 $T$。所有允许的 $w$ 都有 $H(w,t)\le H(w,T)$。全局最大值就是上述开区间内 $\max_w H(w,T)$，且最大值在内部取得。这里的 $T$ 对优化权重后的上界适用。一个给定材料或给定谱的峰值时刻不必等于 $T$。

**定理 3　普适最优常数。** 对任意有限正速率谱和任意时刻均有 $m_h(t)<1/3$。改变速率范围时，对任意 $b<1/3$，都存在两个有限正速率、正权重及单次换浴，使 $m_h(1)>b$。因此 $1/3$ 是所有这些系统合起来的上确界。每个固定的有限速率区间都有更小且可达到的最大值。

## 三、证明要点

1. 对 $g$ 作双重求和并对称化，得 $g(s+t)/g(s)$ 随 $s$ 单调不减。给定竞争方案的初始温差，在保持初始值相同的条件下，把 $h$ 换成近段 $+1$、远段 $-1$，任意未来时刻的温差都不会升高。任何正反超都满足匹配所需的内部条件，因为逐点有 $h(s)[g(s)-2g(s+t)]\le g(s)$，积分即 $\Delta_h(0)-2\Delta_h(t)\le1$。
2. 单次换浴后的温差为 $F(t)-2F(t+w)$。逐模态记 $z=1-2e^{-\lambda w}$、$r=e^{-\lambda t}$，于是 $-A\le z\le B$ 且 $y\le r\le x$。取 $c=(Ax+By)/(A+B)$，在整个矩形上有 $z(c-r)\le AB(x-y)/(A+B)$。对谱取加权平均，利用两个量的较小者不超过其凸组合，得到 $H$。取上述两端点权重，两边温差的绝对值恰好相同。
3. 令 $Q=(1+y)/(1+x)$，则 $H=(1-Q)/(1/B+Q/A)$。最小化 $Q$ 与 $w$ 无关。指数函数的支撑线不等式给出 $T$ 的全局最优性。等待区间两个端点的 $H$ 都等于零，内部为正，紧性给出最大值。
4. 对任一有限谱，端点公式与 $B<1,\ y>0$ 给出严格的 $1/3$ 界。令 $\ell=1/n,\ u=n,\ w=t=1$ 并取相应的平衡权重，$n\to\infty$ 时有 $A,B,x\to1$ 及 $y\to0$，故 $H\to1/3$。

## 四、数值示例和验证范围

以慢模态时间常数为时间单位，令 $\kappa=u/\ell$。表中为 `examples.py` 的浮点近似，程序复核 $\Delta(0)=H$ 与 $\Delta(T)=-H$。最优性和取到性已有 Lean 证明，小数值没有做区间算术认证。

| 速率比 | 等待时间 $w$ | 观测时间 $T$ | 慢模态权重 | 最大幅度占浴温差比例 |
|---:|---:|---:|---:|---:|
| 2 | 0.497912 | 0.881374 | 0.500876 | 2.2365% |
| 3 | 0.414846 | 0.693147 | 0.497655 | 5.3230% |
| 10 | 0.236642 | 0.312071 | 0.458440 | 17.4716% |
| 100 | 0.051315 | 0.053204 | 0.361583 | 30.5464% |

数值求解中设 $v=e^{-\ell w}$，则 $A=2v-1,\ B=1-2v^\kappa$。固定 $T$ 后最小化 $(1+x)/B+(1+y)/A$，求导得到

$$
(1+y)(1-2v^\kappa)^2=(1+x)\kappa v^{\kappa-1}(2v-1)^2.
$$

在 $1/2<v<2^{-1/\kappa}$ 上，左侧严格递减，右侧严格递增，故可二分。此求导步骤用于数值展示。Lean 的等待时间存在性证明直接使用紧性，不依赖这条数值方程。

## 五、复核方式

Lean 和 mathlib 均固定为 4.19.0。单文件 [SpectralMemory.lean](standalone/SpectralMemory.lean) 含完整依赖源码，只导入 mathlib。在已配置相同版本 mathlib 的项目里可直接检查。若从本包新建环境，先运行第一条指令。

```sh
lake exe cache get
lake env lean -DwarningAsError=true standalone/SpectralMemory.lean
python examples.py
```

[实际检查输出](standalone/check.txt) 中的关键定理仅使用 `propext`、`Classical.choice`、`Quot.sound`。主结果也提供分模块源码。下列名称均在 `SpectralMemory` 命名空间。

| 文件 | 关键定理 |
|---|---|
| [Optimum.lean](Optimum.lean) | `global_band_optimum`、`single_crossing` |
| [Theorems.lean](Theorems.lean) | `endpoint_dominance`、`strict_third`、`optimal_constant` |
| [History.lean](History.lean) | `match_history`、`band_reduction` |
| [Peak.lean](Peak.lean)、[TimeRoot.lean](TimeRoot.lean)、[Window.lean](Window.lean) | `best_time`、`existsUnique_time_root`、`exists_window` |

`Rearrangement.lean` 与 `Response.lean` 沿用 [SantosWork 先前项目](https://github.com/lzq49775-lgtm/mpemba-optimality-lean/tree/v1.0.0) 中的两个文件，保留其 [BSD 3-Clause 许可](LICENSE.SantosWork)。本项目通过改变符号使用其中的阈值比较引理。研究推导、Lean 代码和说明文字使用 AI 辅助。

## 六、与已有研究的关系

- [Santos，热浴准备方案与时滞牛顿冷却](https://arxiv.org/html/2611.12328v1#S6.SS3) 给出准备历史问题与幅度指标。此处采用非负指数混合核。两种模型的核比单调方向相反，最有利的换浴方向也相反。
- [Prados 与 Brey，Kovacs 效应的主方程分析](https://arxiv.org/abs/0911.4015) 研究非平衡准备导致的非单调松弛。本文目标同时要求初始正温差和后续负温差，并对允许的松弛谱联合求极值。
- [Ríos-Monje 等，姆潘巴效应的最优准备与可达性约束](https://arxiv.org/abs/2607.12955) 在受热颗粒流体中研究可达到的初始状态与冷却速率，和本文的正指数混合模型、两时刻幅度优化有别。

初检未发现上述文献给出相同的受限谱精确极值与普适常数。新颖性仍需按线性系统可达集、热记忆效应和指数混合极值三个方向进一步核查。Lean 验证覆盖给定模型内的数学命题，未验证真实材料必然符合这些假设，也不涵盖实验验证。
