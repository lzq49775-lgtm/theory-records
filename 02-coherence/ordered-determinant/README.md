# 十一态弱主导的有序 Schur 行列式判据

[英文推导与分段表](ordered.md) · [有理数核验程序](determinant.py) · [权利与署名](../../RIGHTS.md)

在不可约、双向支持且稳态均匀的十一态连续时间链中，取振荡特征值 $-r+i\omega$，其中 $r,\omega>0$。假设 $\rho=\omega/r\in[1,1.35]$、$Y=\sigma r/\omega^2\le1$，且所有非零特征值的实部均不超过 $-r$。对常数向量正交补上的 $-Q/r=B+K$，$B$ 为对称部分，$K$ 为反对称部分。研究稿给出每个复单位向量 $f$ 必须满足的分段下界。特别地，$\rho=1$ 时有

$$
 f^*Bf+2\|Kf\|/\sqrt{3}>0.404 .
$$

这个判据可以排除旧标量检验无法排除的定向外流例。两个判据对 $\|Kf\|$ 的系数不同，不能按截距推断逐点支配。该结果没有改变第 02 章给出的最少态数整数界，也没有排除所有十一态情形。

## 复算与来源

在本目录运行 `python -B determinant.py`，使用 Python 3.10 或更新版本的标准库。预期输出一行 PASS 和十二行有理数，包括 $\rho=1$ 的单点和十一个区间。程序核对标量常数和障碍例，矩阵恒等式、行列式估计及其适用范围以书面推导为准。

本稿沿用 [v1.1.0 第 02 章](https://github.com/lzq49775-lgtm/theory-records/tree/583dacc6e8848dacb10fdeb5f1a47c3d7dd364b9/02-coherence)的[两项迹支撑之一](../核验/ElevenGap/Spectral.md)、[另一项支撑及障碍例](../核验/ElevenGap/Directions.md)、[第 4 节行列式预算](../核验/DominanceLower/README.md)和[有序恒等式（2）](../核验/ElevenGeneral/Spectral.md)。新增步骤用整个有序核的行列式检验方向约束。

引用请注明第 02 章 *An ordered determinant bound for slow directions* 中的必要条件、具体区间、版本和完整提交，并列明所用先例。维护者 [lzq49775-lgtm](https://github.com/lzq49775-lgtm)。本文及英文稿的新增原创文字采用 [CC BY 4.0](../../LICENSES/CC-BY-4.0.txt)，新增 Python 源码采用 [BSD-3-Clause](../../LICENSES/BSD-3-Clause.txt)。研究使用 AI 辅助，未经外部同行评议。
