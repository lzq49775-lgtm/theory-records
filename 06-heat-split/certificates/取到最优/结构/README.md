# HeatSplit 内点最优的有限长度锐界

所有结论均沿用附录 A定义的固定设备 AMTD 网络，独立热源、单位价格、名义旧半指标相等。增益分母为名义总回收热量。证明中各侧乘子用于跨设备最坏值证明，单个物理网络的最优性仍由其真边际相等判定。

## 主要结果

1. [有限长度锐界](有限长度锐界.md)给出每支路至多 **4 至 32 台** 的逐个精确上确界、宽度为 $10^{-22}$ 的有理区间和两支路严格可行逼近。结合已有三台证明及一、二台零增益，覆盖全部 $1\le n\le32$。例如 $n=4,12,32$ 的上确界分别约为 8.5944%、45.6120%、94.7873%。构造允许极小端差和很高的热入口，不宜直接外推为工程收益。
2. [严格间隙](严格间隙.md)证明每个有限 $n\ge3$ 都有 $0<G_n^{\rm opt}<G_n^{\rm all}$。这个结论对所有设备类取上确界后仍成立。
3. [增流乘子包络](增流乘子包络.md)处理 $M\ge\nu/e$，将任意长度设备的增流目标精确化为有限个单调根。四、五台所用的补充参数区间另在有限长度文中证明。[减流乘子判据](减流乘子判据.md)给出对少数顶点的补偿、进一步使用全零顶点余量的改进，以及按连续段计算 Bernstein 系数最大值的递推。
4. [乘子与渐近](乘子与渐近.md)证明，若仅用一个与减流比率无关的共同边际乘子，即使先施加 $\lambda_D\le1$，最好的证书仍为 $0.2340483062\sqrt n$ 的渐近量级。按减流比率取乘子后恢复 $n^{1/3}$ 及原有首项常数，并严格改进附录 A 的一个有限长度上界。$n=512$ 的全有理见证直接给出共同乘子严格失效的例子。

尚未得到所有 $n$ 的同一精确公式。本文的解析增流判据有充分条件，减流判据也未主张普遍必要。对四至三十二台，上下界由相同的接触方程匹配，判据在这个范围内无损。尚未将这些证明纳入 Lean。

## 复核

在当前目录使用 Python 3.10 或更高版本，启用断言。三个验证脚本只依赖标准库，不读取网络或设备数据。

| 命令 | 可查结果 |
|---|---|
| `python -B finite.py` | 接触方程、分段乘子及全部区间。输入是[整数坐标表](contacts.csv)，验证器独立检查每个证书。可选台数参数 |
| `python -B check.py` | 公共乘子常数、512 台反例、导数与弦差 |
| `python -B verify_donor.py` | 减流复算。用热平衡递推复核 4,080 组普通与改进补偿，用 491 个顶点和 Newton 差分核对 515 个最大控制系数 |

propose.py 仅用于重新生成坐标表，依赖 mpmath，运行会覆盖该表。已有整数坐标足够复算。独立数值核对另对 4 至 8 台的三组区间重建 1,473 个顶点与区间组合，动态规划给出的各系数最大值均一致。100 位数值解也落在全部 29 个认证区间内。这些抽查用于发现实现错误，全域性来自有理证书与解析证明。

## 查新边界

推导前已读母目录复核、收益界查新和既有三台、任意比较点的解析与计算证明。另用 Jäschke temperatures、stream split、parallel heat exchanger、AMTD、series、worst case loss、marginal、corrigendum 等公开词检索。对照[原刊附录 A.3–A.4](https://skoge.folk.ntnu.no/publications/2014/jaschke-hen-paper-cce-morari-issue/impress.pdf#page=13)、[原油预热列应用](https://skoge.folk.ntnu.no/publications/2014/jaschke-escape24-crudeoil-preheat/full_paper160.pdf#page=4)和[膜接触器应用](https://www.uiam.sk/assets/fileAccess.php?id=1597&type=1#page=34)，温度指标、流量分配、具体网络的近优损失已有先例。

用 duality gap、convexification、resource allocation、price of anarchy、supporting hyperplane 等公开词补查方法边界。[Udell 与 Boyd](https://web.stanford.edu/~boyd/papers/pdf/duality_bound.pdf#page=3)讨论可分优化凸化与对偶间隙，[Bi 与 Tang](https://people.ece.cornell.edu/atang/pub/20/SIAM_OPT.pdf#page=1)给出相邻的精细界，[Game Efficiency Through Linear Programming Duality](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITCS.2019.66)展示了用对偶方法研究效率比的先例。凸化、乘子、最坏效率比、Bernstein 非负性判据和动态规划本身不列为创新。

本次可单列的增量是指定 AMTD 递推下的跨设备严格间隙、公共边际乘子能达到的精确渐近常数及其局限，以及严格最优点的逐长度锐值与可实现性。检索所及未见相同定理，未核完所有全文、付费数据库或完整施引链，不据此担保全球首创。外部查询仅用公开术语，未提交私稿、证明、设备表或源代码。
