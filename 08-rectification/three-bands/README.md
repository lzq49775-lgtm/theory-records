# 三温区被动热整流的精确拓扑增益

**结论为 $C_3=3$。** 给定同一张非空、有限、正的三温区分段常数材料表，记 $S$ 为所有两端串并联网络的最优整流比，$G$ 为所有有限网络的整流比上确界。先求同表 $G/S$，再跨表取上确界。任意表的上界 3 沿用 DiodeBounds。这里的新下界用三个等宽温区和三种材料就能任意逼近 3。

对每个 $\varepsilon>0$，存在这样的表和一张正反共用几何的有限网络，满足

$$
 1\le S<1+\varepsilon,\qquad
 3-\varepsilon<\frac{\max(f,r)}{\min(f,r)S}<3.
$$

[英文定理与证明](proof.md) · [对抗性复核与文献](audit.md) · [Lean 主结论](ThreeSup.lean) · [内核重放记录](lean.log) · [整数复算记录](check.log)

## 新构造

在 $[0,3]$ 上取三行 $(t,z,1)$、$(1,z,t)$、$(z,1,z)$，其中 $t=1+a$，$0<a<1/10$。当 $0<z\le1$，同表精确最优为 $(2t+z)/(2+z)$，由在中点相接的两杆取到。

在靠近温度对 $(1,2)$ 的有限二叉树上，让正向流按 $(p,q)$ 分配，反向按 $(q,p)$ 分配，其中 $p+q=1$、$0<q<p<tq$。第 $n$ 层所有叶子上较小的那股流量之和至多为 $(2\sqrt{pq})^n$。将正向占优的叶子接至热端，其余叶子接入中间杆，再从冷端补流。在另一端做镜像。先选有限树深和节点，再选全网共用的充分小正数 $z$。正向总流接近 3，反向接近 1，而 $S$ 也接近 1。

严格增益来自有限树。全族允许杆数、几何跨度与导热率对比度增长。未证明单表取到 3，未求固定对比度或杆数下的最优值，也未处理五个及以上奇数温区。

## 复跑

使用 Python 3.10 或以上版本。以下命令从本目录执行。第一条只需标准库。第二条要求已有 Lean 4.19.0、DiodeBounds 源码和配套的 Mathlib v4.19.0 编译缓存。默认假定两个源码目录并列，Lean 在 PATH 中，缓存位于 DiodeBounds 或其父目录的 .lake/packages 下。

```sh
python -S -B independent.py
python -S -B replay.py
```

目录位置不同可全部显式指定。将示例中的路径换成相应的目录或可执行文件。PowerShell 同样适用。

```sh
python -S -B replay.py --lean "/path/to/lean" --base "/path/to/DiodeBounds" --packages "/path/to/.lake/packages"
```

Mathlib 本次实测提交为 `c44e0c8ee63ca166450922a373c7409c5d26b00b`，与基线清单一致。若没有缓存，可在独立的 DiodeBounds 副本中按其固定工具链运行 `lake exe cache get`。重放脚本检查 Lean 版本与 Mathlib 缓存是否存在，Mathlib 源码提交号需另核。脚本在本目录下新建临时输出目录，仅从那里和指定的依赖缓存查找编译产物，逐个重编 14 个旧工程模块和 9 个新增模块。结束后删除临时输出。日志列出源文件 SHA-256，可用于比对版本。换行转换会改变字节哈希。

验收标志为 `Diode.Three.value : Diode.Three.C₃ = 3`、`Audit OK (17 declarations)` 和 `PASS 23 modules`。本次干净重编耗时 320.1 秒。17 项声明仅依赖 propext、Classical.choice、Quot.sound。独立整数检查末行是 `PASS`，深度 183 例的增益严格介于 2.0554320914 与 2.0554320915。程序使用多精度整数，深度 183 的表含 $z=2^{-1291}$。

## 形式化范围和文件清单

| 文件 | 作用 |
|---|---|
| [ThreeLaw.lean](ThreeLaw.lean) | 正的三温区 Table、积分原函数、镜像关系及正半邻域 |
| [ThreeSP.lean](ThreeSP.lean) | 同表 Optimal 存在和 $1\le S\le t$ |
| [ThreePorts.lean](ThreePorts.lean) | 正权重并联、有限列表叠加与镜像、转换到真实 Table.Network |
| [ThreeLinks.lean](ThreeLinks.lean) | 树边、叶出口、补流和中间杆 |
| [ThreeTree.lean](ThreeTree.lean) | 分流归纳、重叠衰减和有限深度选择 |
| [ThreeAssembly.lean](ThreeAssembly.lean) | 整机守恒、误差界和任意精度 witness |
| [ThreeSup.lean](ThreeSup.lean) | 最优值唯一、内层 G、外层 gains、IsLUB 与 value |
| [ThreeExact.lean](ThreeExact.lean) | 独立核对本族 $0<z\le1$ 时的精确 S |
| [AuditThree.lean](AuditThree.lean) | 关键声明与公理检查 |
| [replay.py](replay.py)、[lean.log](lean.log) | 独立重编入口和记录 |
| [independent.py](independent.py)、[check.log](check.log) | 逐杆重构、独立最优路径、负对照与记录 |
| [proof.md](proof.md)、[audit.md](audit.md)、README.md | 可公开短证、文献与审核、复算说明 |

交接只取上述 16 个文件及 SHA256SUMS.txt。包内不含基线、依赖、缓存、其他研究文件或个人路径。实际工程仍需基线模块，名称与哈希见 lean.log 前 14 项。独立图的物理连通性、分支压缩的程序实现及文献查重范围详见审核记录。
