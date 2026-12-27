# 二维自由滑移对流的有限 Rayleigh 数上界

**A finite-Rayleigh transport bound for two-dimensional stress-free convection**

取高度 1、水平周期、上下板定温且不可穿透的自由滑移系统，固定 $0<Pr<\infty$。假设正时间解光滑、初始段热流局部可积。按[方程与定义](01_Convection/证明.md)记 $R=Ra>0$，$N=Nu$ 为长期时间平均的上极限。

[加强证明](核验/Convection/README.md)给出，当 $N>1$ 时，

$$
R\ge (N/C_*)^{5/2}+\max\{\pi^4,N^2\},\qquad
0.24667285741440480650<C_*<0.24667285741440480651.
$$

保留了 [Ding、Jin、Li、Wen 的工作](https://arxiv.org/pdf/2612.03184v2)中有限正 Prandtl 数下的 $2/5$ 指数。证明联合比较两壁的 Green 核，优化标量权函数，保留水平温度耗散与中间区耗散。两个修正项只能取较强者。系数的最优性只针对指定的抽象标量约束。真实流场能否逼近此界仍未知。

## 证据范围

[早期有理数权函数](01_Convection/证明.md)给出较弱的系数 0.24668076576…。[一维引理](ConvectionBound/TwoWalls.lean)和[条件证书](01_Convection/Paired.lean)采用 Lean 4.19.0 及同版 mathlib。偏微分方程归约与加强证明仍属书面推导。以本目录为模块根，先构建 ConvectionBound.TwoWalls，再检查 Paired.lean。以下命令用 Python 标准库核对两组标量计算，保留断言。

~~~sh
python -B 01_Convection/verify.py
python -B 核验/Convection/certificate.py
~~~

研究稿，未经外部同行评议。引用时请列出题名、所用界、版本与提交标识，另引相关原始研究。记录维护者为 lzq49775-lgtm。见[仓库声明](../RIGHTS.md)。
