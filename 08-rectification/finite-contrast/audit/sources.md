# 基线与原文对照

核对日为 2026-12-31。以下序号对应[英文稿](../paper/article.pdf)第 8 页。按 thermal rectification、conductivity contrast、Fourier conduction、optimal bilayer、series-parallel、geometry-independent、material diversity 和 variable contact area 等主题定位原文，复核最相关的模型与数值。没有作穷尽性查新或首创性判定。

## 项目内可定位记录

1. [U1.1，v1.5.0](https://github.com/lzq49775-lgtm/theory-records/tree/91940915ac8cdf5bd70bc0b935a6e1d21913baaf/08-rectification/unified-paper) 第 2–5 节。沿用正材料表、有限傅里叶网络、同表任意串并联比较和跨表上确界的量词。定理 1 给出三温区和四温区的锐值均为三。定理 2 给定表上界 $p_m-(p_m-1)/(2K)$，其中 $K=\max(2,\max_{ij}\sqrt{A_{ij}A_{ji}})$，$A_{ij}$ 为同一行第 $i$ 与 $j$ 带导热率商的跨行最大值。若 $\Gamma\le C$ 且 $C\ge2$，则 $K\le C$。本文四温区预算上界直接取 $p_m=3$。原定理没有给出本文十二杆的跨度下界构造。
2. [TM1，v1.4.0](https://github.com/lzq49775-lgtm/theory-records/tree/72baeb98084f04a41f289d63fdb94929bc20a517/08-rectification/two-materials) 第 7 节第 8 页。三温区与五温区的两材料示例分别用 15,453 和 30,905 根杆，导热率跨度超过 $10^{274}$ 和 $10^{549}$。五温区算例增益在 3.359 与 3.360 之间。FC1 不声称用小跨度实现同一个五温区指标。U1.1 和 TM1 已解决不限制跨度时的最少材料问题，本包主动使用三行或四行。
3. [v1.1.0 第 08 章](https://github.com/lzq49775-lgtm/theory-records/tree/583dacc6e8848dacb10fdeb5f1a47c3d7dd364b9/08-rectification) 的具体连接如下。
   - [fixed.tex](https://github.com/lzq49775-lgtm/theory-records/blob/583dacc6e8848dacb10fdeb5f1a47c3d7dd364b9/08-rectification/core/paper/fixed.tex) 的两材料八杆例为 $\mathcal R=322/107,S=3$，故 $g=322/321$。其另一三行表在 $h=4$ 时对应下述 Lv 式 (43)，六杆桥给 $\mathcal R=2888623/643129$ 且 $S=4$，故 $g\approx1.123$。FC1 的九杆例同为跨度 64，但温宽、材料和最优分母都改变了。
   - [design.tex](https://github.com/lzq49775-lgtm/theory-records/blob/583dacc6e8848dacb10fdeb5f1a47c3d7dd364b9/08-rectification/core/paper/design.tex) 为分流、补流与镜像先例。四温区旧两行族取 $T\ge16$，$\Gamma=T^7$，$D=T^2/8,p=(T-3)/(D-1)$。旧公式化简为 $3-g=(56T^2-160T-16)/(T(T^2+16T-56))$，$T=16$ 时 $g=211/152$。新十二杆族 $3-g\sim(9/2)(8/\Gamma)^{1/4}$。在相同跨度预算 $2^{28}$ 下，旧族起点为 $211/152$，新族在 $s=8$ 只用 $2^{27}$，已给 $g>2.929$。这是对两个指定参数族的核对。新表有四行、温区不等宽，各自用自己的完整分母。旧族结果不代表所有两材料方案的上界。
   - [ThreeOpt.lean](https://github.com/lzq49775-lgtm/theory-records/blob/583dacc6e8848dacb10fdeb5f1a47c3d7dd364b9/08-rectification/three-bands/review/ThreeOpt.lean) 的匹配分母与新三温区公式同形。FC1 将带宽计入原函数后，前两行按行归一成 $(t,ct/\Gamma,1)$ 和其倒序，第三行归一成 $(1/(c\Gamma),1,1/(c\Gamma))$。两处小参数不必相等。本文对全表重新给出比较路径和等号链，不将旧 Lean 结果直接套用。
   - [原误差补充](https://github.com/lzq49775-lgtm/theory-records/tree/583dacc6e8848dacb10fdeb5f1a47c3d7dd364b9/08-rectification/perturbations) 用三等宽温区、六个几何误差和一个导热率误差，给出精确最差角点。FC1 的误差盒同时覆盖每根杆、每个材料表项及每个温宽，给出保守下界，不定位全局最坏角点。这两套误差问题的设计和误差维数均有区别。

## 相近外部工作

4. Chenyang Lv，[Research Square v1](https://doi.org/10.21203/rs.3.rs-11058050/v1)，[原文 PDF](https://assets-eu.researchsquare.com/files/rs-11058050/v1_covered_261361c7-f881-49a0-9318-87ccbbf59bbb.pdf)，附录 C 式 (41)–(45)，按预印本版本引用。式 (43) 温宽比为 $16:1:4$，三行是 $(1,1,1),(1,64,1),(1,64,64)$。该例的最优积分包络为 16，双层可达绝对整流比 4，双温度场局部矩阵检验给出绝对上界小于 6.5。这个 6.5 并非所有跨度为 64 的材料表的共同上界。FC1 九杆例在另一表上给出 $\mathcal R=104743/15799>6.5$，不与之冲突。原文允许连续几何，FC1 只处理有限杆网。原文的材料组合优势与本文同表对全部串并联的优势也有不同量词。
5. G. Guo 等，[期刊页面](https://www.sciencedirect.com/science/article/pii/S0017931026007519)，[DOI](https://doi.org/10.1016/j.ijheatmasstransfer.2026.129075)，*International Journal of Heat and Mass Transfer* 268 (2026), 129075。核见公开摘要和引言。其薄壁装置利用热膨胀改变接触面积，分析含接触热阻。FC1 的两次偏置严格共用几何，节点无温降，不能将该机制纳入拓扑增益。未依据该文推断本文装置的制造可行性。
