# 热记忆反超的极限与最优制备

**Temperature reversal under bounded histories, finite preparation and monotone cooling**

两份样品有相同的有限正指数混合响应，权重非负且和为 1。把冷热浴跨度定为温差单位，记汇合时和共同松弛至时刻 $t$ 的样品温差为 $\Delta(0),\Delta(t)$。最大化 $\min\{\Delta(0),-\Delta(t)\}$ 同时要求初始领先与后续落后。模型没有相变，结果不预测结冰时间。

| 浴温历史约束 | 理论结果与证明 |
|---|---|
| 允许任意长的有界历史及瞬时换浴 | [给定速率带的精确极值](base/README.md)由端点两速率和一次换浴实现。跨所有速率带，上确界是 $1/3$，固定有限谱达不到。见 [Lean 主定理](base/Optimum.lean)。 |
| 限时、起止浴温差为零、限制温差变化率，允许回温 | [每个最优谱只含两个不同活跃速率](finite/定理与证明.md)，两端点可能同时失效。[大预算损失](finite/渐近证明.md)与[临界预算](cooling/有限预算/README.md)分别覆盖两端。对无量纲温差预算 $P_\Delta$，最大反超在 $0<P_\Delta\le2.72365626438\ldots$ 内正比于预算。[四维区间核验](cooling/supplement/有限预算.md)给出另一条验证路线。 |
| 两浴均须从 1 降到 0，分别限速 | [单调冷却](cooling/README.md)的跨预算上确界为 $3-2\sqrt2$。见[理论稿](cooling/Cooling.tex)、[渐近证明](cooling/单调渐近/README.md)和[下一阶修正](cooling/supplement/单调渐近.md)。最终唯一性适用于充分大或充分接近 1 的可行预算。 |

后两行仅在两种预算均为 2 时具有这里用到的可行集等价性，最大反超约为 2.7961852%。两种模型的预算定义不同。正指数混合与 [Santos 的时滞牛顿模型](https://arxiv.org/abs/2611.12328)有不同的核比单调性。[Kovacs 响应](https://arxiv.org/abs/2612.26056)对切换时的匹配要求也不同。

## 复算

在本目录使用 Python 3.10 或更新版本。以下四项只需标准库。线性规划与高精度附加脚本另用 NumPy、SciPy、mpmath，制图用 Matplotlib。

~~~sh
python -B base/examples.py
python -B finite/certificate.py
python -B cooling/有限预算/certify.py
python -B cooling/cooling.py 4 1 16
~~~

Lean 4.19.0 和 mathlib v4.19.0 由 base 目录锁定。Cooling 使用的 Envelope 与基础版同源且内容相同。

~~~sh
cd base
lake exe cache get
lake build
lake env lean -DwarningAsError=true standalone/SpectralMemory.lean
lake env lean -DwarningAsError=true ../finite/Rigidity.lean
lake env lean -DwarningAsError=true ../cooling/Lean/Cooling.lean
~~~

有限窗口的 Lean 部分覆盖二点谱的关键代数与比较引理。单调模型的 Lean 部分覆盖测度表述下的上界、互补变换等。全局归约、渐近估计和临界点区间程序仍分别依赖书面论证与计算。

## 归属

记录维护者为 lzq49775-lgtm。使用 AI 辅助研究与写作，未经正式同行评议。引用时请标明本目录、具体版本及原始文献。基础版的 Rearrangement、Response 及其合并文件中的对应内容沿用 [SantosWork](https://github.com/lzq49775-lgtm/mpemba-optimality-lean)，保留 [BSD-3-Clause 许可](base/LICENSE.SantosWork)。新增成果适用仓库根目录的权利说明。
