# 五态界的有限生成元证明

这组 Lean 4.19.0 文件把 [原包](../../02_FiveState/README.md) 的归一化几何定理接到了任意有限连续时间跳跃链。上界、最优常数的实际五态例子及严格熵产比较均已验证。在不可约条件下，伪熵产取等链的[完整分类](取等分类.md)也已写成 Lean 充要定理。

## 从哪里看

- [Markov.lean](Markov.lean) 的 `Five.Bridge.markov_min` 是最小稳态概率版主定理。`pseudo_mode` 不要求双向支持。`spectral` 从复本征方程推出两个谱恒等式。
- [Witness.lean](Witness.lean) 给出真实的五态链，并证明 `Ring.attained`、`Ring.sharp_limit` 和 `Ring.lower_obstruction`。严格小于最优常数的任何候选值都能被这族链否定。
- [Refinement.lean](Refinement.lean) 量化近取等时模态在不同稳态权重上的分布，并给出精确取等时的支持条件。
- [Audit.lean](Audit.lean) 和 [RigAudit.lean](RigAudit.lean) 可查询定义、签名和公理。

## 数学约定

状态集合是任意非空有限类型。给定 $k_{ij}\ge0$ 及严格正权重 $\mu_i$，要求 $f_{ij}=\mu_i k_{ij}$ 的行和等于同一状态的列和。若 $\sum_i\mu_i=1$，它就是稳态分布。整体乘常数同时改变 $p$ 和熵产率，故证明可省去归一化，也无需预设不可约性。$k_{ii}$ 可以为零，任意非负自跳项在生成元、净流和熵产中均无贡献。对角元不采用负出率约定，生成元的负项已经包含在差分里。

取任一非零复向量 $z$，满足后向本征方程
$$
\sum_j k_{ij}(z_j-z_i)=(-r+\mathrm i\omega)z_i,\qquad \omega\ne0.
$$
$\omega$ 是带符号角频率，$p=\min_i\mu_i$。记 $J_{ij}=f_{ij}-f_{ji}$、$T_{ij}=f_{ij}+f_{ji}$，取自然对数及 $k_B=1$。这里对**所有有序对**求和，故
$$
\sigma_{\rm ps}=\sum_{ij}\frac{J_{ij}^2}{T_{ij}},\qquad
\sigma=\frac12\sum_{ij}J_{ij}\log\frac{f_{ij}}{f_{ji}}.
$$
两个方向全零的项都记为零。真实熵产定理要求 $k_{ij}>0\iff k_{ji}>0$。Lean 的实数除法和对数在零处有总定义，故不能将这里的真实熵产函数用于单向正流。伪熵产结论可用于单向正流。与原包按无向边计一次的定义完全对应。

令 $c=(3+\sqrt5)/40$，主结论为
$$
r>0,\qquad p\omega^2\le c\,r\,\sigma_{\rm ps}<c\,r\,\sigma.
$$
严格性来自非零频率强制至少一个净流非零，逐边导数比较由 [Entropy.lean](Entropy.lean) 完成。证明不要求高相干性、主导模态或生成元可对角化。

## 证明路线

1. [PathPotential.lean](PathPotential.lean) 把从 $i$ 出发、按列表依次访问顶点的路径转成 [Five.polygon](../../02_FiveState/FivePolygon.lean) 的边列表。只删除读数相同的连续零步，所删项的平方和非负。开路径面积等于逐边楔积之和减首末楔积，闭合时边界项消失。非零周长用倒数缩放，零周长直接证明面积为零。`closed_walk` 不限制自交、重复顶点与方向。
2. 对任意平面读数令 $Q=\sum_i |z_i|^2$、$K=\sqrt{cQ}$，在所有有序对上赋代价 $b_{ij}=[z_i,z_j]-K|z_j-z_i|$。任一简单环所用顶点平方和不超过 $Q$，故总代价非正。取 $u_i$ 为从 $i$ 出发、**到达列表**无重复的最大路径代价，包含空路径，初始点不计入到达列表。给从 $j$ 出发的最优路径前接 $i\to j$。若到达列表重复 $j$，删去从 $j$ 到首次返回 $j$ 的环，代价只会升高。于是 $b_{ij}+u_j\le u_i$。再对换 $i,j$ 得
$$
|[z_i,z_j]+u_j-u_i|\le K|z_j-z_i|.
$$
   这里使用经典差分约束的势函数方法，证明不要求输入环流分解，也没有新增环流分解定理。
3. [Stationary.lean](Stationary.lean) 令 $v_{ij}=[z_i,z_j]+u_j-u_i$，$W=\sum f_{ij}[z_i,z_j]$，$D=\frac12\sum f_{ij}|z_j-z_i|^2$。平衡性使加权势差相消。对任意实数 $x,y$，逐边配方再求和得到
$$
4xyW\le x^2\sigma_{\rm ps}+4y^2cQD.
$$
   若 $W\ne0$，先证 $\sigma_{\rm ps}>0$，再取 $x=2W$、$y=\sigma_{\rm ps}$，得 $W^2\le cQD\sigma_{\rm ps}$。$W=0$ 的情形单独处理。此步可用于任意非负守恒流和读数。
4. [Markov.lean](Markov.lean) 取 $V=\sum_i\mu_i|z_i|^2$，由复本征方程的实部与虚部推出 $W=\omega V$、$D=rV$。由 $V>0$ 和非零频率得 $r>0$，再用 $pQ\le V$ 即得主界。

## 取等与近取等

在 $\mathrm{Fin}\,5$ 上令正向速率 $1+h$、反向速率 $1$，$h>0$，其余速率为零。均匀概率 $1/5$ 的平衡性、归一化、链的不可约性、第一谐波 $z_j=\exp(2\pi\mathrm i j/5)$ 的非零性与本征方程都在 [Witness.lean](Witness.lean) 中验证。直接求和得到
$$
\sigma_{\rm ps}=\frac{2h^2}{2+h},\qquad \sigma=h\log(1+h).
$$
将这些结果接至原有 [FiveSharp.lean](../../02_FiveState/FiveSharp.lean)，伪熵产精确取等，真实熵产比值在 $h\to0^+$ 时趋于 $c$，且任意 $c'<c$ 都存在 $h>0$ 使 $c'r\sigma<p\omega^2$。平衡端点 $h=0$ 的频率为零，不属于定理的取值域。

[Refinement.lean](Refinement.lean) 保留 $V\omega^2\le c\,r\,\sigma_{\rm ps}Q$ 中的模态信息。在 $p\omega^2\ge(1-\varepsilon)c\,r\,\sigma_{\rm ps}$ 时，
$$
\sum_i(\mu_i-p)|z_i|^2\le \varepsilon V.
$$
故精确取等时，每个 $\mu_i>p$ 的状态必有 $z_i=0$。这是必要条件。近取等时的结论控制的是振幅平方的加权和，不能单凭它推出链在拓扑或速率上接近五态环。

取等分类的充分性与必要性均见 [Five.Bridge.Rigid.mode_iff](RigClassification.lean)。在不可约链上，只有均匀五态近邻环的第一谐波取等，允许状态重标、统一改变时间单位及非零复倍模态。选择正净流方向排序，速率为 $A>B\ge0$，双向支持时 $B>0$。自跳项不受限制。逐边等号、正净流环的五步刚性和真实速率的推导见[取等分类说明](取等分类.md)。
