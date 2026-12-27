# 初始粒径矩能把蒸发喷雾的剩余液量预测到多准

*Predictability of evaporating sprays from exact and noisy initial size moments*

各单组分球滴共享同一暴露量 $Z$，满足 $d(t)^2=(d_0^2-Z)_+$。初始直径数目矩为 $M_j$，初始索特直径为 $D=M_3/M_2$。液量相对于初始总液量归一化。不考虑滑移差异、破碎、聚并或气相反馈。

## 三组结论

1. [反转与同矩反例](theory.md)给出有限非单分散粒径谱与等效单粒径群在完全干涸前唯一的非平凡交点。无量纲暴露量 $Z/D^2$ 在该点严格小于 $\sqrt{3}/2$，可任意逼近此值。零至三阶矩完全相同的两谱仍可能需要相反方向的修正。[形式证明](lean/Spray.lean)覆盖文中第 2、4 节所标明的有限谱命题。
2. [最小粒径耗尽前后的极值理论](front/定理与证明.md)研究固定低阶矩后遍历其余可行读数的最坏误差。前沿落入最小粒径附近宽度为 $k^{-2}$ 量级的窗口时，最坏误差按 $k^{-3}$ 缩放。极限含允许的最大端点液量份额。对一组完全指定的测量值，实际误差范围可能小得多。[32 组有限阶证书](front/verified.csv)提供具体实例。
3. [带误差的高阶矩](noise/定理与证明.md)分析直接存储归一化幂矩与切比雪夫矩的差别。令 $z=d_0/D\in[1/2,3/2]$，数目概率谱的零至三阶矩精确为 $(1,21/29,18/29,18/29)$，$\sqrt Z/D=1/2$。直接记录第 4 至 32 阶切比雪夫均值，逐项误差至多 $10^{-3}$，则最坏误差可控制在 7.024 ppm 以内。对归一化幂矩，哪怕全部高阶读数均可用、每项误差至多 $10^{-9}$，也有不可区分的两谱使最坏误差至少为 109.96 ppm。[有限阶证书](noise/verified.csv) · [全部高阶幂矩下界](noise/infinite.py)

两组误差预算是不同的观测假设。带误差的幂矩换基后通常不具有直接记录切比雪夫矩的精度。若许多读数共同受粒径测量误差影响，见[联合误差下的有效区间](noise/粒径误差.md)。这里只给出保证区间，未证明最窄性。

## 先例及复核

[Massot 等的喷雾消失率矩方法](https://doi.org/10.1137/080740027)、[Essadki 等的分数矩模型](https://doi.org/10.1137/16M1108364)及[矩匹配与逼近对偶](https://arxiv.org/pdf/1605.09124#page=25)提供背景。本文考察给定初始观测信息下所有允许粒径谱的可分辨程度。未比较完整时间推进算法的实验误差。

使用 Python 3.10 或更新版本在本目录运行以下命令。两个 verify.py 从候选系数重建各自的 verified.csv。另行搜索候选才需要 NumPy 和 SciPy。保持断言启用。

~~~sh
python -B front/test_verify.py
python -B front/verify.py
python -B noise/test_certificates.py
python -B noise/verify.py
python -B noise/infinite.py
python -B noise/check_robust.py
~~~

在 [lean](lean) 目录按 Lean 与 Mathlib 4.19.0 执行 lake exe cache get 和 lake build。移动前沿极限与带噪定理为解析推导，有限数值证书覆盖具体参数。公开材料只含理论和合成算例。

维护者为 lzq49775-lgtm。使用 AI 辅助推导和核验。引用时请附本目录、仓库版本与具体提交，并分别注明所用先例。权利范围见[仓库声明](../RIGHTS.md)。
