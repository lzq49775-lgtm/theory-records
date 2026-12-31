# L1　十八态主导振荡的严格局部极小

[英文研究说明及完整证明（8 页）](paper/main.pdf) · [可编辑源稿](paper/main.typ) · [复算程序](replay.py) · [来源与许可](NOTICE.md)

**十八态局部结果。** 在均匀稳态、不可约、双向支持的十八态连续时间跳跃链中，给出一个弱主导边界点。将整个生成元除以所选模态的衰减率，使 $r=1$。在此规范下它是所有 $\rho\ge1$ 弱主导可行点中的严格局部极小。允许所有 306 个有向率同时变化。其值满足

$$1.01713290820<Y_*<1.01713290821.$$

**这个值高于 1。** 结果解释了一个局部搜索障碍，仍未排除其它十八态网络，未缩小原问题的 $11\le N_{\rm w}\le N_{\rm s}\le19$。$10^{-40}$ 是保守的速率充分半径，实际吸引域大小未知。AI 辅助研究，未经同行评议。

**一键复算**　在本目录、已装 `python-flint==0.9.0` 的 Python 3.10 或以上环境中执行

```console
python -B replay.py
```

本次使用 Python 3.13.5。运行时不联网、不写入文件，不需要搜索初值、优化器或原项目。正常结束行是 `PASS L1 | local minimum above one | no state-count improvement`。未安装依赖时可先在独立环境执行 `python -m pip install python-flint==0.9.0`。数字显示的末位可能随平台变化，程序直接对区间作判定。

## 模型和结论

对目标根 $-r+\mathrm i\omega$ 取 $\omega>0$，$\rho=\omega/r$，$Y=\sigma r/\omega^2$。$\sigma$ 是全链稳态熵产，按自然对数每条无向边计一次，见式（1）。弱主导指非零谱都在 $\operatorname{Re}\lambda\le-r$。严格主导要求该共轭对简单且其他非零根都严格靠左。原最少态数问题另要求 $Y<1$。局部极小问题以 $Y$ 为目标，允许其大于 1。

* 对固定标号的归一化速率，$D_k=\lVert k-k_*\rVert_2$ 统计全部非对角元，$D^2=D_k^2+(\rho-1)^2$。任取满足上述假设的生成元和目标模态，只要 $D_k\le10^{-40}$，就有
  $$Y-Y_*\ge D^2/20000+0.0008 Z.$$
  其中 $Z$ 是频率增量、三个移位慢根所成首一三次因子的三个非首项系数、所有新开边双向速率算术均值的总和，逐项非负，见式（18）、（28）。也可单独用 $D\le10^{-36}$ 作充分条件。去掉时间规范后，整条正比例射线上目标不变。
* 该点有 30 条双向边，谱为零根、简单对 $-1\pm\mathrm i$、几何重数一的三重根 $-1$ 和实部小于 $-2$ 的十二个根。定理控制所有可行分裂，允许非对称扰动、123 条缺边任意组合及无统一上下界的正反速率比。第 7 节构造 $\rho>1$、全支撑、严格主导的逼近族，沿此族目标从上方趋近 $Y_*$。
* 十进制输入只指定中心。精确点由式（8）及半径 $10^{-64}$ 的 82 维最大范数盒唯一定位。直接将舍入中心当作严格平衡生成元或用浮点特征值拆分三重根都不构成验证。

## 审核路径

| 入口 | 可核对内容 |
|---|---|
| [输入](proof/boundary_center.json) | 先按第 2 节顺序给 60 个速率，再给 22 个乘子。其余 246 个速率为零。 |
| [主证书](proof/certify.py) | 384 位 Arb 计算，压缩映射、Schur 补、移位 Routh 列、增广 Hessian、四个一阶系数及逐边凸切线。 |
| [区间表](proof/enclosures.json) | 13 项 Routh 首列、四个系数、22 和 60 个正主元。每条缺边依次记录正反线性系数、切点、导数、函数值、统一下界。程序重算并核对包含关系。 |
| [有限扰动常数](proof/radius.py) | 用有理数核对第 4 至 6 节中的标量估计。解析延拓、三次因子、余项推导和隐函数论证见正文。 |
| [不同公式的复验](proof/polynomial.py) | 430 位 Arb，改用另一平稳根移位、整行列式插值、十二个移位 Hurwitz 子式、投影 Hessian 的 60 个顺序主子式及十六次熵下界。 |

两条计算路线共用 Arb 和速率输入。第二条另算乘子、斜率和切向曲率，依赖第一条给出的精确驻点存在性。区间残差含零单独不足以证明存在。整个结论由数学证明和计算证书共同支持，未完成全形式化。

三项负对照在主证书内执行。第一条速率加 $10^{-4}$ 破坏平衡。约束前 Hessian 的第 29 号对角元小于 $-0.09$（从零起算）。在边 $(5,14)$ 将两个线性系数各减 $0.0005$ 后，同一切点的代价变负。最后一项只测试系数灵敏度。

## 复编英文稿

PDF 已随附。可选用 Python 包 `typst==0.15.2` 和内置字体在本目录输出另一份 PDF。此 Python 包生成的 PDF 元数据显示引擎为 Typst 0.15.1。编译不需要区间计算依赖。

```console
python -B -c "from pathlib import Path; import typst; p=Path('paper'); Path('rebuilt.pdf').write_bytes(typst.compile(p/'main.typ',root=p,ignore_system_fonts=True,timestamp=1798675200))"
```

[Newton 命题 4](https://doi.org/10.5281/zenodo.25101246) 提出最少态数问题。上下界沿用 [v1.1.0 第 02 章](https://github.com/lzq49775-lgtm/theory-records/tree/583dacc6e8848dacb10fdeb5f1a47c3d7dd364b9/02-coherence) 的十态排除与十九态严格例。本包复算范围仅含十八态局部定理。

## 阅读顺序与引用

本说明只处理十八态点附近的局部极小。门槛一的[十一态必要条件](../spectral-conditions/paper/main.pdf)和[原问题整数界](../08_Dominance/)各有独立的证明。引用时请注明第 02 章 L1、定理 1、所用证书、归一化条件、版本及提交。参阅[公开记录](../../PRIORITY.md)、[分文件权限](../../RIGHTS.md)和[引用元数据](../../CITATION.cff)。

## 第 7 节的逼近族 · The approximating family in §7

式（32）为每对新边的两个方向指定相同速率 $t^2$。按式（1），每对新边的熵产恒为零。旧边速率连续且保持为正，故 $Y$ 收敛到 $Y_*$。式（3）保证沿此族始终有 $Y>Y_*$。这一连续性说明只用在该构造中。

In (32) both directions of every new pair have rate $t^2$, so their contribution to (1) vanishes. Continuity on the old positive support gives convergence to $Y_*$. Inequality (3) shows that the approach is from above. This argument concerns the specified family alone.
