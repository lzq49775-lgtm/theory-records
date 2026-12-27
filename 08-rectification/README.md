# 固定材料时，改变接法能把热整流比提高多少？

**How much can network topology improve thermal rectification?**

[英文稿](core/output/pdf/thermal-rectification.pdf) · [中文导读](core/output/pdf/reading-guide-zh.pdf) · [证明入口](core/README.md) · [误差与反转点](perturbations/README.md)

在两端稳态傅里叶网络中，每根理想导热杆只使用一种材料，换向前后保持相同的正几何系数。整流比为两次端流绝对值中较大者与较小者之比。固定材料表，记最优串并联整流比为 $S$，任意有限网络的整流比上确界为 $G$。允许材料在共同的 $m$ 个温区内分别为正常数。

## 结果和证据

1. 当 $m$ 是正偶数时，保持同一张表比较两类网络，再跨表取上确界，[最佳倍数](core/Sharp.lean)为 $\sup G/S=m-1$。仅两种材料、等宽温区即可逼近。奇数温区的一般最优倍数仍待确定。逼近极限的构造允许导热率跨度很大。
2. 当 $m\ge 2$ 时，[至多 $2m-2$ 根串联杆](core/RodSharp.lean)可以达到 $S$。即使材料对比度任意接近 1，也有表需要这么多根。
3. 在温区宽度为 16、1、4 的三材料基准上，$S=4$，[六杆桥](core/data/bridge.json)的整流比为 $2888623/643129$，而 [任意有限网络](core/Results.lean)满足 $4.5061974<G\le 4.512316$。因此从该桥出发，整流比再提高的相对空间小于 0.464%。这组无量纲比值不说明绝对热流或制造可行性。
4. 在另一张等宽表上，[扰动补充](perturbations/README.md)分析一个六杆桥的六个独立几何误差及一个材料参数误差，给出整个参数盒上相对于重新优化的串并联网络的最小优势约 0.04035%。[固定 852 杆网络](perturbations/反转点.md)有两个不同的比较阈值，取决于对手是否重选几何。

沿用 [Lv 预印本 v1 附录 C](https://doi.org/10.21203/rs.3.rs-11058050/v1) 的材料表、早期界和双温度矩阵检验。温度坐标重标度，网络和证书另行构造。该来源采用 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)。详见[参考文献](core/paper/references.tex)。上游材料的许可保持不变。

## 如何复核

在本目录运行下列命令。使用 Python 3.10 或更新版本。主稿有独立的原始文件清单。Lean 4.19.0 的重放与书面证明边界见[复现说明](core/REPRODUCING.md)。新补充使用解析论证与有理数核验，无完整 Lean 证明。

~~~sh
python -S -B core/tools/integrity.py
python -S -B core/check.py
python -S -B perturbations/bridge.py
python -S -B perturbations/check_cells.py
python -S -B perturbations/crosscheck.py
python -S -B perturbations/ladder.py
~~~

引用本目录时请注明版本和所用文献。[权利声明](../RIGHTS.md)
