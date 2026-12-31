# 固定材料时，改变接法能把热整流比提高多少？

**How much can network topology improve thermal rectification?**

## 推荐入口 · J1.1

[Thermal rectification beyond series and parallel](journal/paper/article.pdf) · [中文导读，一页](journal/guide.pdf) · [精确下界](journal/evidence/transitions.csv) · [复算和证明索引](journal/REPRODUCE.md) · [来源与许可](journal/NOTICE.md)

定理 1 汇总正阶梯表的锐值。定理 3 在每个内分界的指定窄窗中允许连续无过冲过渡，并同时允许每根杆截面积与长度之比偏离 5% 以内、各平台导热率及各带宽各偏离 1% 以内。每个材料在正反向和所有杆上共用同一实际定律。改变材料库后，按新库重新优化全部串并联接法。

对标称导热率跨度 62 和 2000 的设计，单窗全宽分别约占标称端温差的 0.04559% 和 0.01778%，两侧半窗随相邻温区各自缩放。上述联合条件下，实际跨度分别小于 64 和 2048，增益分别严格大于 1.006 和 1.153。第 8 节的光滑两材料推论允许材料和有限图随目标改变。连续过渡及误差结论使用书面证明和精确计算，未作完整 Lean 形式化。只研究理想稳态热流比。本文使用 AI 辅助，未经外部同行评议。

## 阶梯表的统一证明 · U1.1

[统一英文稿](unified-paper/paper/article.pdf) · [复算与数据](unified-paper/) · [证明范围](unified-paper/audit/validation.md) · [历史归属](unified-paper/NOTICE.md)

统一稿把同表比较、固定表间隙和两材料构造连成一条证明。八杆漏热检验展示了有限例的裕度。在第一层即停的反例只排除给定端点间的直接并联。首次触壁计数复算了三、五温区有限图。下列独立成果保留原文及版本专属的 Lean 证明与算法。

[两材料补充 TM1](two-materials/) · [全部温区数的锐值与复算](odd-bands/) · [锐值与间隙英文稿](odd-bands/paper/odd.pdf) · [早期英文稿](core/output/pdf/thermal-rectification.pdf) · [中文导读](core/output/pdf/reading-guide-zh.pdf) · [原始证明](core/README.md) · [三温区定理](three-bands/proof.md) · [独立复核](three-bands/review/) · [误差与反转点](perturbations/README.md)

在两端稳态傅里叶网络中，每根理想导热杆只使用一种材料，换向前后保持相同的正几何系数。整流比为两次端流绝对值中较大者与较小者之比。固定材料表，记最优串并联整流比为 $S$，任意有限网络的整流比上确界为 $G$。允许材料在共同的 $m$ 个温区内分别为正常数。

## 有限跨度下的设计与误差界

[FC1 八页英文稿 · 阶梯表的具体接法和误差保证](finite-contrast/paper/article.pdf) · [设计表与复算](finite-contrast/) · [接线图](finite-contrast/paper/networks.pdf) · [逐杆数据](finite-contrast/data/rods.csv) · [比较来源](finite-contrast/audit/sources.md)

下表中 $g=\mathcal R/S$。每张表的 $S$ 都允许全部材料、任意有限杆数和正几何系数。各杆几何系数、每项导热率和每个温区宽度分别允许同时偏离标称值至多 5%、1%、1%。两次换向使用同一套扰动参数。下界以扰动后的表重新优化串并联分母。

| 材料数与杆数 | 标称跨度 | 标称 $S$ | 标称增益约值 | 扰动后增益严格大于 | 扰动后的跨度限制 |
|---|---:|---:|---:|---:|---|
| 三材料九杆 | 64 | 10255/2063 | 1.333703 | 1.029 | 可超过 64 |
| 三材料九杆 | 62 | 9625/1937 | 1.329132 | 1.025 | 低于 64 |
| 四材料十二杆 | 2048 | 16 | 2.011216 | 1.323 | 可超过 2048 |
| 四材料十二杆 | 2000 | 18 | 2.027679 | 1.341 | 低于 2048 |

定理 1 的四温区十二杆族取 $\Gamma=8s^8$，覆盖 $s\ge2$ 即标称跨度 $\Gamma\ge2048$，满足 $W<4s^3$ 和 $0<3-g<9/(2s^2)$。标称跨度 2000 的设计单独选参。九杆三温区族趋于二。定理 2 通过割不等式对整个误差范围给出下界。书面推导、精确代数与标称算例重放的范围见[核验说明](finite-contrast/audit/validation.md)。这些例子不确定固定跨度下的全局最优值、最少杆数或最坏误差，也不代表实测性能。

## 两种材料达到怎样的增益

对任意 $m\ge3$ 和 $\delta,\varepsilon>0$，可选一张两行有限正表及一张有限图，使温区等宽、两行乘积逐列恒定、同表串并联最优值 $1<S<1+\delta$，且单图增益 $\mathcal R/S>2\lfloor(m-1)/2\rfloor+1-\varepsilon$。单材料正反端流相等，因此逼近跨表锐值至少需要两种材料。这个结论允许随精度选择新表。温区数为 1 或 2 时，单材料可实现无窗口限制的最佳增益一。

[TM1 英文稿](two-materials/paper/two.pdf)与[中文推导](two-materials/proof.md)使用边界中继和两个半图独立求得的几何乘子。[奇数定理](two-materials/lean/DualSharp.lean)和[单行互易性](two-materials/lean/DualMinimum.lean)已形式化。[证据与复算](two-materials/)列出偶数加强、精确分母和合成算例的核验范围。

## 结果和证据

1. 当 $m$ 是正偶数时，保持同一张表比较两类网络，再跨表取上确界，[最佳倍数](core/Sharp.lean)为 $\sup G/S=m-1$。仅两种材料、等宽温区即可逼近。三温区的[最佳倍数](three-bands/ThreeSup.lean)为 $3$。[完整 Lean 证明](odd-bands/lean/OddSharp.lean)给出全部正温区数的锐值，奇数 $m$ 时 $C_m=m$。该结论是跨材料表的上确界。对 $m\ge3$，[固定正表的严格间隙](odd-bands/contrast.md)由书面论证给出，[三个局部式](odd-bands/lean/OddOverlap.lean)有 Lean 证明。固定五温区表的[深度扫描](odd-bands/audit/series.txt)在深度 301 得到约 3.423497 的单图增益，材料跨度超过 $10^{553}$。
2. 当 $m\ge 2$ 时，[至多 $2m-2$ 根串联杆](core/RodSharp.lean)可以达到 $S$。即使材料对比度任意接近 1，也有表需要这么多根。
3. 在温区宽度为 16、1、4 的三材料基准上，$S=4$，[六杆桥](core/data/bridge.json)的整流比为 $2888623/643129$，而 [任意有限网络](core/Results.lean)满足 $4.5061974<G\le 4.512316$。因此从该桥出发，整流比再提高的相对空间小于 0.464%。这组无量纲比值不说明绝对热流或制造可行性。
4. 在另一张等宽表上，[扰动补充](perturbations/README.md)分析一个六杆桥的六个独立几何误差及一个材料参数误差，给出整个参数盒上相对于重新优化的串并联网络的最小优势约 0.04035%。[固定 852 杆网络](perturbations/反转点.md)有两个不同的比较阈值，取决于对手是否重选几何。

沿用 [Lv 预印本 v1 附录 C](https://doi.org/10.21203/rs.3.rs-11058050/v1) 的材料表、早期界和双温度矩阵检验。温度坐标重标度，网络和证书另行构造。该来源采用 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)。详见[参考文献](core/paper/references.tex)。上游材料的许可保持不变。

## 三温区的同表增益

**先在每张表上求 $G/S$，再跨表取上确界，得到 $C_3=3$。** 这里比较任意有限接法与同一材料表上最好的串并联接法。对任意 $\varepsilon>0$，三种材料、三个等宽温区便可构造一张表和一个有限连通无自环的网络，使其整流比 $\mathcal R$ 满足

$$
1\le S<1+\varepsilon,\qquad 3-\varepsilon<\mathcal R/S<3.
$$

[原有上界](core/NetworkLimit.lean)给出 $G/S\le 3$。[新增下界](three-bands/proof.md)用有限二叉树逐层分离正反向流量，再以镜像网络闭合。叶节点的正反向流量记作 $f,r$。当 $f\ge r$ 时经 $J$ 送往热端（等号也走 $J$），当 $f<r$ 时接入 $M$。每个有限网络的所有杆在换向前后共用各自的正几何系数。逼近过程允许杆数、几何系数跨度和材料对比度增长。证明没有给出恰好达到三倍的单表或装置，也未验证实验性能或制造可行性。

[主证明的审核记录](three-bands/audit.md)将连通性和双杆比较曲线列为书面论证。[独立复核](three-bands/review/README.md)又给出了两份 Lean 证明。

- [ThreeFinite.lean](three-bands/review/ThreeFinite.lean) 允许原模型从无限集合中选取节点名，证明任意有效解都可化为有限连通无自环的网络，正反端流都保持不变。
- [ThreeOpt.lean](three-bands/review/ThreeOpt.lean) 对等宽三温区材料 $(t,z,1)$、$(1,z,t)$、$(z,1,z)$，在 $t>1$、$0<z\le 1$ 下显式构造双杆与比较曲线，独立验证 $S=(2t+z)/(2+z)$。

### 复跑三温区补充

从本章目录执行以下命令。两个数值程序只需 Python 3.10 或更新版本。两个 Lean 重编程序另需 Lean 4.19.0 和配套的 Mathlib 缓存，详见[环境说明](three-bands/README.md)。本仓库中原工程名为 `core`，故主程序需指定 `--base ../core`。复核程序会自动识别上级目录的主证明和 `../../core`。如果缓存位于其他位置，可给两个重编程序加上 `--packages` 并指定 `.lake/packages` 目录。

~~~sh
cd three-bands
python -B -S independent.py
python -B -S replay.py --base ../core
cd review
python -B -S check_witness.py
python -B -S verify_review.py
~~~

[主证明日志](three-bands/lean.log)记录 23 个模块与 17 项声明，[联合复核日志](three-bands/review/combined.log)记录 25 个模块与 21 项声明。所查声明只依赖 Lean 的三个标准公理。[整数算例](three-bands/check.log)和[有理数算例](three-bands/review/witness.log)分别检验两个独立构造的有限网络族，任意逼近性由[构造证明](three-bands/ThreeAssembly.lean)给出。

## 复核原稿与扰动补充

在本章目录运行下列命令。使用 Python 3.10 或更新版本。主稿有独立的原始文件清单。Lean 4.19.0 的重放与书面证明边界见[复现说明](core/REPRODUCING.md)。扰动补充使用解析论证与有理数核验，无完整 Lean 证明。

~~~sh
python -S -B core/tools/integrity.py
python -S -B core/check.py
python -S -B perturbations/bridge.py
python -S -B perturbations/check_cells.py
python -S -B perturbations/crosscheck.py
python -S -B perturbations/ladder.py
~~~

引用本目录时请注明版本和所用文献。[权利声明](../RIGHTS.md)
