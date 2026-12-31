# 文献、定义与结果边界

仅列与本文计算口径直接有关的材料。核对时间为 2026 年 12 月 31 日。按照公开题名、Markov jump、uniform stationary、dominant eigenvalue、entropy production、spectral dissipation coherence、minimum states 等检索词交叉检查原稿、引用链和固定仓库。公开索引对新近预印本可能收录不全。以下比较不构成首创性或同行评审声明。

| 来源与核对位置 | 可作何种比较 | 对本文的限制 |
|---|---|---|
| Oberreiter、Seifert、Barato，[Phys. Rev. E 106, 014106](https://doi.org/10.1103/PhysRevE.106.014106)，[公开稿](https://arxiv.org/abs/2112.01607) | 相干圈数为 $\rho/(2\pi)$，每周期熵产是 $2\pi\sigma/\omega$。把每周期成本下界 $4\pi^2$ 乘相干圈数改写，得到 $Y\ge1$。 | 本文讨论相应的谱问题，要求均匀稳态。没有给定实验可见度或时间序列拟合权重。 |
| Shiraishi，[arXiv:2609.34352](https://arxiv.org/abs/2609.34352)，构造及稳态式 | 低占比的振荡层可使耗散消失而保有振荡。 | 一般稳态分布可变，不能由此推出均匀权重下的最小维数。 |
| Jason，[Zenodo 21461547](https://doi.org/10.5281/zenodo.21461547)，摘要和附录 A | 12 态、13 无向边、主导非实对。表中点 1 出率和 $15300+926=16226$，入率和 $1109+15880=16989$。 | 不平衡，故不能充当均匀稳态 12 态上界。 |
| Newton，[Zenodo 25101246](https://doi.org/10.5281/zenodo.25101246)，第 1 页定理 1、第 5 页命题 4 | 其 $\gamma,\omega,\mathcal R$ 对应本文 $r,\omega,Y$。全网络问题的两个条件及均匀性与本题一致，原界为 5 至 32。给出的 32 态例为均匀严格例。 | $2/3$ 是特定双环类下确界。命题 4 的门槛为 1，不能把这个例子直接沿用到 $5/4$。 |
| Ma、Zhang、Gu，[arXiv:2611.38858 第 6 页](https://arxiv.org/pdf/2611.38858#page=6)，式 (18)–(22) | 概率演化矩阵的转置作用于读数，与本文后向矩阵一致。$d$ 数不同读数，$V$ 为稳态二阶矩，文中 $\rho(v)$ 是最小包围圆半径，另用 $\mathcal R$ 表示频衰比。把式 (22) 乘 $r/(2\pi\omega)$，得本文式 (4)。 | $d$ 可小于状态数，均匀稳态也不保证圆盘因子为一。该式没有全谱排序条件。 |
| He，[WRS-P009253-v1](https://worldresearchstate.com/research/papers/WRS-P009253/v/1/)，第 2–5 节 | 固定平面读数的逐环定价与特定本征模式的约束分开处理。 | 本文不主张逐边消元、逐环定价或最小费用势这些步骤首创。本文进一步加入全谱衰减下界和割两边不同的本征方程乘子。 |
| Goel，[Hexagon 2612.01799v1](https://hexagonmath.org/pdf/2612.01799v1)，第 1 页 | 讨论一个有界实信号的频谱或相关信息并比较多种已有反例。 | 信号方差和相关曲线比指定本征值提供更多信息。 |
| Nagayama、Kolchinsky、Ito，[arXiv:2606.07263](https://arxiv.org/abs/2606.07263)，振荡与非正规分解 | 相似的矩阵迹量出现在 Ornstein–Uhlenbeck 扩散中。 | 本文的 $M$ 仅为证明中间量。真实跳跃熵产始终采用自然对数并按无向边计一次。 |

## 与固定版本的逐项对应

基线为 [Theory Records v1.1.0 第 02 章](https://github.com/lzq49775-lgtm/theory-records/tree/583dacc6e8848dacb10fdeb5f1a47c3d7dd364b9/02-coherence)，提交 583dacc6e8848dacb10fdeb5f1a47c3d7dd364b9。该记录及第三方论文各自保留其权利。新稿独立叙述沿用的数学步骤，不重发旧代码或第三方全文。

- 07_Coherence 的全相干比极值为 $\min \sigma/(pr)=\rho^2/R(\rho)$，其中 $p$ 为最小稳态概率。均匀权重时 $Y\ge1/(N R(\rho))$，故任意模态与主导模态不能混同。本文的十一态排除无需假定该极值定理。
- 08_Dominance 与 SmallNetwork 的十九态整数例验证了原门槛的严格上界。TenState 给出原门槛下十态及以下的一般排除。两项均属旧结论。
- DominanceLower 的反周期几何、迹预算、行列式比较，TenState 的最小环势及增广割，ElevenGeneral 的有序核迹恒等式，ElevenGap 的扩展支撑和迹常数都在正文给出独立推导或复算。ElevenState 中 $\rho\ge1.35$ 的 $g<0.95$ 及单非零振幅情形直接引用。
- ElevenGap 和相应的复审思路曾将门槛降至 1.29。新证书不调用旧配对覆盖，在闭区间 $[1.25,1.35]$ 同时证明 $g<0.999$。采用完整有序核加秩一项的行列式、模式内外分开加权及所有剩余谐波的二次型。新的 22 态网络用于同门槛上界。未采用有限图搜索作任何排除。