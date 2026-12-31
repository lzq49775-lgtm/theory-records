# 奇数温区的同表拓扑增益

[定理与书面证明](proof.md) · [构造程序](checks/device.py) · [独立积分与守恒检查](checks/replay.py) · [权利与署名](../../RIGHTS.md)

固定一张材料表，记全部有限网络的整流比上确界为 $G$，同表串并联最优值为 $S$。再对材料表取上确界，得到 $C_m=\sup G/S$。本研究稿给出一般奇数下界。结合已有上界，对 $m=2n+1$、$n\ge1$，有 $C_m=m$，特别地 $C_5=5$。新覆盖的情形为奇数 $m\ge5$。

构造使用三行材料和等宽温区。在理想稳态傅里叶模型中，各温区导热率为正常数，两个方向共用每根杆的几何乘子。证明允许杆数、材料对比度和乘子跨度随精度增长。结论没有给出达到上确界的单台装置，也没有验证工程性能。

## 复算一个有限网络

在本目录用 Python 3.10 或更新版本执行，保留断言。程序只需标准库。

~~~sh
python -B -S checks/replay.py
~~~

默认完整运行会用有理数复算各杆两向热流、节点守恒、连通性和串并联分母，并通过另一种概率递推核对端流。五温区、深度 171、停止阈值 19 的算例有 12,706 个节点和 25,417 根杆，程序断言 $3.101<\mathcal R/S<3.102$。显示值约为 3.101135688852。另有两项不变性测试、十组损坏网络和六组异常参数。选项 `--quick` 会跳过这个大算例。

有限算例检验一张具体材料表。任意逼近、一般奇数以及充分规模估计依赖[书面证明](proof.md)。本次没有新增该定理的 Lean 形式化。

## 来源与引用

- [第 08 章 v1.1.0](https://github.com/lzq49775-lgtm/theory-records/tree/583dacc6e8848dacb10fdeb5f1a47c3d7dd364b9/08-rectification)提供统一上界、偶数锐性、三温区的二叉分流和镜像构造。新增部分给出同表精确分母、分层级联下界和规模估计。
- C. Lv, [Geometry-independent limits of passive thermal rectification: optimal bilayers and gains from material diversity](https://doi.org/10.21203/rs.3.rs-11058050/v1), Research Square, v1, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)，为几何无关包络、双层及多材料问题的先例。本补充自建材料表与算例，不附上游论文。

引用请注明第 08 章《奇数温区的精确同表拓扑增益》中的定理或有限算例、版本和完整提交，另列所用先例。维护者 [lzq49775-lgtm](https://github.com/lzq49775-lgtm)。本文与证明文字的新增原创部分采用 [CC BY 4.0](../../LICENSES/CC-BY-4.0.txt)，两份 Python 源码采用 [BSD-3-Clause](../../LICENSES/BSD-3-Clause.txt)。研究使用 AI 辅助，未经外部同行评议。
