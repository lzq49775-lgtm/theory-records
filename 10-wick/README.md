# 热点位置不确定时的供液和排汽约束

**Sharp capacity bounds for a wick under uncertain heat loads**

[英文推导](output/pdf/Bounds.pdf) · [Typst 源文](proofs.typ) · [离散模型与相对损失](discrete.md) · [数值对照](optimum.py)

在归一化半长 $x\in[0,1]$ 上，令 $f>0$ 为单位积分需求，$F_f(x)=\int_x^1 f(y)\,dy$，$m$ 为所有允许需求的本质上包络。给定无量纲厚度 $h$，平均负载 $Q$ 须同时满足横向供液与局部排汽约束。

$$
2Q\int_0^1 F_f/h\,dx\le1,\qquad Q\|fh\|_\infty\le1.
$$

允许厚度任意变化时，保证容量和一个达到它的厚度为

$$
Q_*=\left(2\sup_f\int_0^1 F_f m\,dx\right)^{-1/2},\qquad h_*=\frac{1}{Q_*m}.
$$

在给定 $Q$ 下，排汽约束对厚度给出逐点上界。取到该上界可同时降低所有液相压力损失，代入第一式即得结果。若一条恒宽热带可扫过所有位置，最厚与最薄之比不再需要变化，等厚即可最优。

英文稿还给出固定平均厚度、厚度比不超过 2 的一个不确定热扩散模型。任意轮廓与单阶梯的无量纲最优值分别约为 0.76770 和 0.74319。离散压力模型另给随标定变化时仅检查两个端点即可比较最坏相对损失的条件。两类结论不构成实物临界热流保证。

压力限制的背景见 [Zhang 等（2021）](https://doi.org/10.1016/j.ijheatmasstransfer.2021.121241)。本目录仅含数学模型、推导和无量纲算例。运行 `python -B optimum.py` 需要 NumPy、SciPy 与 pandas，会在 `out/` 中写入浮点数值对照。请保留版本、来源及[权利信息](../RIGHTS.md)。
