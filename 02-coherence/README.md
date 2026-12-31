# 指定相干比时的归一化熵产与最优网络

**Optimal normalized entropy production at fixed coherence in finite Markov networks**

取有限不可约连续时间马尔可夫链，允许边均有双向正速率，每条无向边计一次，以自然对数定义稳态熵产率 $\sigma$。对任意非实本征值 $-r+\mathrm i\omega$，记 $\rho=|\omega|/r>0$，最小稳态概率为 $p$。允许状态数和网络变化，每条链使用自身的 $p$。研究稿给出的可达最小值为

$$
\min\frac{\sigma}{pr}=\frac{\rho^2}{R(\rho)},\qquad
R(\rho)=\max_{\substack{n\in\mathbb Z,\ n\ge5\\x_n=\rho\tan(\pi/n)<1}}
\frac{\cos^2(\pi/n)}{n}\frac{x_n}{\operatorname{atanh}(x_n)} .
$$

取等分类只允许最优长度的均匀偏置近邻环第一谐波。若相邻长度并列，任一单环可取等。固定相干比仍可通过缩放速率改变绝对熵产。

## 证明和检验

1. [全相干比主证明](07_Coherence/全相干比精确解.md)通过共享顶点平方和约束排除相邻竞争环的混合改进。包括[小参数支撑](核验/Support/README.md)、[中段](核验/Middle/README.md)、[尾段](07_Coherence/tail.py)和[几何稳定性](核验/Stability/README.md)。
2. [五态最优常数](02_FiveState/README.md)为 $(3+\sqrt5)/40$。伪熵产取等有[生成元证明](核验/Markov/README.md)与[分类](核验/Markov/取等分类.md)，真实熵产只在弱驱动极限逼近。另附[联合界](07_Coherence/定理与证明.md)、[大相干比](07_Coherence/大相干精确解.md)及[图结构限制](核验/AllRangeReview/Graph.md)。
3. 在均匀稳态、$\rho\ge1$、$\sigma r<\omega^2$ 下，若振荡模态还须在非零谱中主导，[十九态整数例](08_Dominance/README.md)与[十态排除](核验/TenState/README.md)给出 $11\le N_{\min}\le19$。[十一态振幅与相干比限制](核验/ElevenState/README.md)、[近圆周限制](核验/ElevenGeneral/README.md)及[严格衰减率间隔](核验/NearReview/README.md)进一步排除了若干子类。十一态的一般情形仍未解决。

全参数结论依赖人工证明和有理区间计算。Lean 4.19.0 源码覆盖五态链及[部分归约](核验/TransferLean/README.md)，没有覆盖完整全参数证明。以下在本目录执行，使用 Python 3.10 或更新版本。部分覆盖程序另需 C++ 编译器，详见各节。

~~~sh
python -B 07_Coherence/ring.py 1
python -B 07_Coherence/tail.py
python -B 核验/SmallNetwork/verify_network.py 08_Dominance/witness19.csv
~~~

## 与已知结果的关系

[Ma、Zhang、Gu](https://arxiv.org/abs/2611.38858)已研究任意振荡模态的非线性熵产界与均匀环取等。[He 的定理 1](https://worldresearchstate.com/research/papers/WRS-P009253/v/1/paper.pdf#page=2)讨论固定平面读数的对偶问题。[Balfagón 的定理 D](https://zenodo.org/records/25583779/files/Markov_rings_complete.pdf#page=3)覆盖特定单环子类。此处重点是允许所有有限网络时的归一化精确值与全部取等网络。未确认全球首创性。

研究稿，未经外部同行评议。引用请列出题名、版本、提交标识和相关先例。记录维护者为 lzq49775-lgtm。见[仓库声明](../RIGHTS.md)。

## 十八态网络中的局部极小

[英文稿 L1 · 定理 1](local-minimum/paper/main.pdf) · [复算方法](local-minimum/) · [区间证书](local-minimum/proof/enclosures.json) · [来源与许可](local-minimum/NOTICE.md)

这里要求稳态均匀、双向支持、不可约，指定主导共轭对并允许并列。取 $-r+\mathrm i\omega$ 中 $\omega>0$，令 $Y=\sigma r/\omega^2$，$\rho=\omega/r\ge1$。将生成元除以 $r$ 后，L1 在 $-1\pm\mathrm i$ 与三重根 $-1$ 并列处证明了 $Y$ 的严格局部极小。时间缩放不受限制时，同一条正比例射线上 $Y$ 相等。

证明在全部 306 个有向速率上给出充分半径 $10^{-40}$。第 7 节另给出全支撑且严格主导的上方逼近族。中心对应的精确值高于 1。要求 $Y<1$ 的原问题仍有 $11\le N_{\rm w}\le N_{\rm s}\le19$，其中下标分别表示弱主导和严格主导。

## 门槛 1 下十一态链必须满足什么条件？

[英文稿 S4.1](spectral-conditions/paper/main.pdf) · [假设、定理与复算](spectral-conditions/) · [方法与来源](spectral-conditions/sources.md)

这里要求不可约、双向支持和均匀稳态。令 $\rho=\omega/r$、$Y=\sigma r/\omega^2$，其中 $-r+i\omega$ 位于上半平面。十一态的全谱中至多一对共轭根满足 $\rho\ge1$ 且 $Y\le1$，按代数重数计。合格时对称部分的谱隙小于 $0.9997r$。若这对根还满足弱主导，酉 Schur 形严格上三角部分的 Frobenius 范数必须大于 $r/20$。

对任意有限态数，严格主导且 $\rho\ge1$、$Y<1$ 的原问题可化为全支撑整数跳率、$\rho>1$ 的严格主导问题。整数化没有给出跳率上限。原门槛下两种最少态数的界仍是 $11\le N_{\rm w}(1)\le N_{\rm s}(1)\le19$。书面证明使用区间证书，尚未端到端形式化。

## 门槛 5/4 下的主导振荡

[英文稿定理 1](leading-oscillations/paper/main.pdf)讨论均匀稳态的有限不可约双向支持网络。在十一态、$\rho\ge5/4$ 且 $Y=\sigma r/\omega^2\le1$ 时，存在其衰减率严格小于 $0.999r$ 的非零谱点。新证明覆盖 $[1.25,1.35]$，较高段和十态及以下的排除沿用[本章旧证明](核验/ElevenState/README.md)及[十态下界](核验/TenState/README.md)。

[22 态整数例](leading-oscillations/proof/witness.md)给出严格主导共轭对，$\rho>5/4$ 且 $Y<0.999106$。当 $Y<1$ 时，门槛 $5/4$ 的两个最小态数均在 12 至 22 之间。门槛 1 的区间仍为 11 至 19。两种门槛的最小值均未确定。[定义、证书和复算命令](leading-oscillations/)区分书面论证、区间计算和独立整数核验。[有序行列式判据](ordered-determinant/)保留于原路径。

## 有序行列式给出的方向必要条件

[推导与有理数复算](ordered-determinant/)给出十一态弱主导在相干比 1 至 1.35 上必须满足的方向不等式。该判据能排除一项旧方法障碍例，与原方向条件互补。单独使用该判据时，门槛 1 的整数界保持不变。

## 早期的十一态相干比门槛

在不可约、双向支持、均匀稳态的十一态连续时间链上，取振荡特征值 $-r+\mathrm i\omega$，其中 $r,\omega>0$。若 $\omega/r\ge 1.29$ 且 $\sigma r/\omega^2\le 1$，则存在衰减更慢的非零模态。由此可排除指定振荡在非零谱中并列或严格主导。本版在上面的新证明中将排除起点降至 1.25。

[早期区间与推导](核验/ElevenGap/) · [交叉核对](核验/Gap129Review/) · [更高相干比区间](核验/ElevenState/High.md)

在本章目录执行 `python -B 核验/ElevenGap/replay.py` 可重放原区间的证书。环境需提供支持 C++17 的 g++。
