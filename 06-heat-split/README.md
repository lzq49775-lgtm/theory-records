# 换热网络的分流判据和损失上界

[英文正文 PDF](output/pdf/Allocation.pdf) · [证明附录 PDF](output/pdf/Supplement.pdf) · [等出口问题 PDF](output/pdf/EqualOutlets.pdf)

*Flow allocation, marginal temperature scores and sharp recovery bounds in heat exchanger networks*

本记录收录两个稳态问题。均假定各台热源独立、热侧热容流率与传热能力固定，冷侧总热容流率固定。除专门讨论价格的章节外，回收热量按单位价格计。全部百分比均源于模型计算。

## 串联支路的边际判据

[英文正文](papers/revision.typ) · [证明附录](papers/supplement/en.typ) · [四台反例的形式化证明](lean/ThreePlusOne.lean) · [热平衡矩阵复算](certificates/matrix_check.py)

[Jäschke 与 Skogestad（2014）](https://doi.org/10.1016/j.compchemeng.2014.03.020)式（18）给出逐级指标。[附录 A 式（A.12）](https://skoge.folk.ntnu.no/publications/2014/jaschke-hen-paper-cce-morari-issue/impress.pdf#page=13)中，恒温热源下三台串联系统的化简漏掉了之前一级的累计贡献。按冷流方向编号，令共同冷入口温度为零，热入口为 $H_i$，冷出口为 $\theta_i$，热量单价为 $p_i$。对算术平均温差模型，支路回收价值 $V$ 对冷侧热容流率的导数满足

$$
 r_i=\frac{\theta_i-\theta_{i-1}}{H_i-\theta_{i-1}},\qquad
 S_0=0,\quad b_i=r_i(\theta_i+\theta_{i-1}-S_{i-1}),\quad S_i=S_{i-1}+b_i,\qquad
 2V'=\sum_i p_i b_i.
$$

[2013 年公开专利申请第 15 页](https://patentimages.storage.googleapis.com/e4/5c/34/b1c221b466d6c7/WO2013164472A1.pdf#page=16)已有三台无权显式式。本记录给出针对上述递推的反例、误判方向、一般长度的修正和损失界。

- 三台串联与一台单机并联，冷流均分时，原指标均为 25 K，真实边际为 11.5 K 与 12.5 K。分给三台支路的最优份额约 48.330568%。从均分到最优仅增收约 0.0241%。在两者之间，原指标给出的调整方向与真实方向相反。
- 在严格物理域、名义原指标相等、单位价格且各支路至多三台时，以名义总回收量为分母，[任意可行调整](lean/StrictNetwork.lean)的增益上确界约 3.752296%，要求[调整终点取到内点最大值](certificates/三台极值/内点/sharp3_interior.py)时约 3.219433%。另见[一般长度](certificates/有限长度精确解/README.md)、[内点条件](certificates/取到最优/结构/README.md)及[总台数限制](certificates/取到最优/小总数/README.md)。
- [精确逆流与算术平均温差的比较](certificates/曲率与调节/README.md)给出调节比例的适用范围。[24 加 6 台的构造](certificates/温和内点/README.md)在精确逆流模型中增收 14.1230%，与前述每支最多三台的界适用不同条件。

## 单台并联支路的等出口规则

[英文推导](papers/outlet.typ) · [中文推导](certificates/等温混合/README.md) · [最低温升约束](certificates/保底极值/README.md) · [端差与温升双约束](certificates/双约束/README.md)

各支路只有一台理想逆流换热器，两侧入口温度分别相同。冷出口温度相等且各支路正流时，全局最优当且仅当热出口温度也相等。跨设备的可增收比例上确界为 6.990551…%，任意正有限设备达不到。把各台名义端温差比限制在 $[1/\sqrt{2},\sqrt{2}]$ 后最大值为 0.111567…%，两台可取到。

[指定初始增量的变分公式](certificates/联合边界/计算.md)和[三支结构证明](certificates/三支结构/README.md)补充了英文稿。名义温升、逐支最低温升、无约束增量依次为 0.99、0.50、0.0044 时，两台总能保留全部增量，三支可逼近保留比例下确界 0.999505761389… 。此例的分母是原可增收量。该结论依赖纸笔推导与区间证书。

## 复算

从本目录使用 Python 3.10 或更新版本，保持断言启用。下列程序仅需标准库。

~~~sh
python -B certificates/matrix_check.py
python -B certificates/三台极值/sharp3.py
python -B certificates/温和内点/verify.py
python -B certificates/等温混合/confirm.py
python -B certificates/三支结构/verify.py
~~~

在 [lean](lean) 目录按 Lean 与 Mathlib 4.19.0 执行 lake exe cache get 和 lake build。形式化覆盖以具体定理的假设为准。有限台数区间搜索、数值示例和部分解析推导单独提供。英文稿为 Typst 源文件，图表使用 PNG。编译附录时从 papers 目录执行 typst compile --root . supplement/en.typ。部分补充程序另需 mpmath 或 SymPy。

维护者为 lzq49775-lgtm。使用 AI 辅助推导和核验。引用时请附本目录、仓库版本与具体提交，并分别注明所用先例。权利范围见[仓库声明](../RIGHTS.md)。

## 两个模型中的结构转折

**串联支路。** 在算术平均温差模型下，[一般长度推导](certificates/取到最优/一般长度/)区分每支台数限制与全网台数限制。前一种限制从 64 台提高到 65 台时，逼近最优增益所需的最短增流支路从 3 台变为 5 台。[长度复核](certificates/取到最优/长度复审/)和[渐近系数](certificates/取到最优/渐近复审/)给出了补充计算。

**每支一台的理想逆流器。** [英文稿 PDF](output/pdf/BranchFrontier.pdf)和[源文件](certificates/branch.typ)讨论逐支最低冷出口温升对增收的限制。可依次阅读[双端结构](certificates/双端结构/)、[直线段](certificates/直线段/)与[临界下限](certificates/临界下限/)。名义温升为 0.99，最低温升在 0.10 至 0.50 之间时，初始直线段在约 0.34999085 处消失。该值针对所给模型和归一化方式。

在本章目录执行 `python -B certificates/临界下限/replay.py` 可重放临界点证书，需支持 C++20 的 g++。两篇新增英文稿的排版检查依赖 Python 的 typst 0.15 系列。
