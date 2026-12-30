# 单阈值恢复、共享行装填与块费用的 Lean 核验

[可直接并入主稿的短证明](一项统计.md) · [独立核验日志](verification.txt) · [与有符号取整的衔接](Joint/TiltJoint.lean) · [联合核验日志](Joint/verification.txt)

## 数学结论

沿用[局部取整 §4](../局部取整/README.md)的三点星及容量 LP。写 $y=p x$，$A$ 为预先给定的共同删除质量上界，$u_0=\sum_t\Delta_t$。取整接口允许有符号有理统计量。对每个前缀保留一个切线截距坐标，对全块保留一个费用坐标。若块有 $L\le K$ 个前缀，则共用 $L+1$ 项。取整后的星示性向量为 $X$，给定正确的预配及共享行前缀后，剩余行可由同一个顺序装填矩阵安排，费用满足

$$
 C_{\rm block}\le F_{\rm block}+Q-\langle y,P\rangle+4Au_0.
$$

原阈值证明使用 $1+4K$ 项及 $6Au_0$。此处改变了上界中统计量的个数和附加费用，不改变已有 $4/3+\varepsilon$ 的极限。推导允许 $\sum_e k_eX_e$ 高于原猜测，不借用原计数单侧界。每个前缀的实数预算 $q$ 控制的是首边以外的边数。实际触及列数可达 $\lceil q\rceil$。

## 主证明对应位置

| 文件 | 主结果及所用事实 |
| --- | --- |
| [TiltBase](TiltBase.lean) | 用有理数上的精确割线给出左右斜率。`chord`、`support`、`choose_knot` 处理并列、零端点及末段。 |
| [TiltStar](TiltStar.lean) | 给出 $w,d,h,z$ 定义，按列求和，再按星求和。`choose` 从计数不等式构造满足互补条件的阈值和插值系数。 |
| [TiltLoss](TiltLoss.lean) | 每星最多改变两列，且前缀内预配供给不超过总预配量。由此证明 $0\le d_e\le2$ 与 $z_e\ge-2t$，并给出共同非负删除向量接口。 |
| [TiltRecover](TiltRecover.lean) | `from_packing` 由打包 LP 断点约束推出较弱的阈值检验。`one_column`、`rem_total` 验证实际预配余量公式。`aligned`、`quota_pos`、`value`、`recover` 推出非负实数列数预算和整个非负半轴上的容量不等式。 |
| [TiltTop](TiltTop.lean) | 排序记录原始列标签的双射。`to_integer` 以第一列未选余量为阈值，由正部不等式得到前若干列的实际容量，覆盖空列、零预算和超出列数。 |
| [TiltFlow](TiltFlow.lean) | `flow` 是行列累计长度区间交叠量的显式矩阵。证明非负、逐行守恒、逐列不超量、前缀使用列范围。`extra_limit` 把额外边注入严格内部的列分界点。 |
| [TiltCost](TiltCost.lean) | 全块有符号坐标 $g_e=\sum_t\Delta_td_{et}-b_e$。`price_identity` 和 `block_bound` 给出费用恒等式与 $4Au_0$。 |
| [TiltMain](TiltMain.lean) | `pack` 在同一份删除证书、预配余量及共享行序列上同时推出所有前缀的列数和费用控制。 |
| [TiltRows](TiltRows.lean) | `actual_cost` 从累计额外边数回到逐行真实费用。要求每行真实单价非负且不超过其层价，预配额外费已另有上界。 |
| [TiltSigned](TiltSigned.lean) | `statistics`、`unpack` 用恰好 $L+1$ 个编号对接有限支撑上的半边际有符号等式，含支撑外补零。 |
| [TiltRatio](TiltRatio.lean) | 独立验证[三分之四 §5](../局部取整/三分之四.md)的两式组合、余项闭式、$B(H)<4/3+12/H$ 和 $H=16384$ 的准确分数。要求 $O>0$、$F+R=O$、$Z\ge0$ 及两条算法费用估计。 |

## 联合证明及适用边界

[Joint/TiltJoint.lean](Joint/TiltJoint.lean) 的 `Tilt.signed_bridge` 导入 [Fixing.signed](../确定化Lean/FixSigned.lean)，不把取整结果当作假设。先确定阈值，再以 $L+1$ 个有符号坐标调用一次确定化取整。通过星列顶点的包含关系把超图匹配转为列不交条件。结论 `Tilt.BlockResult` 含有同一组阈值和入选星，并对每一份与该预配相符的共享行列表、前缀和共同余量给出排序与装填矩阵。取 $A$ 至少为 `Fixing.allowance` 即可。

联合证明的图论输入含分数匹配、每星含行顶点、度数参数至少二，以及 `Fixing.Colorable` 对小型三正则子实例的六色条件。该文件显式保留六色条件。运输端的输入含阈值断点检验、末段计数、初始容量与星余量、每个前缀中已预配的供给及非负层差价。不同前缀必须给出同一组预配后列余量，共享行供给之和须与相应前缀扣除入选星行后的供给相同。至最后一个处理行须有相应的末前缀，才可把逐前缀守恒用于所有行。模型允许多余容量留给后续块。

本目录没有从原始 PFCT-S 边际直接生成星及预配，未证明最优解比较构造、跨块费用平均、切口选择、LP 近似求解、位长和复杂度，也未把全部步骤接成原始输入到最终近似比的端到端定理。`TiltRatio.lean` 的代数验证不消除上游两条费用估计的前提。独立运输证明验证了改进后的统计量方案，未逐句形式化旧四项方案。查新范围和原始文献列于[短证明](一项统计.md)末尾。

## 离线冷重放

此版独立核验通过 11 份 Lean 源码、70 条定理。联合核验通过 42 份源码、235 条定理，含消边与确定化依赖。两个集合有重复，不可把定理数直接相加。

在此目录执行，使用当前工作区已编译的 Mathlib 和 Lean 4.19.0。可通过环境变量 LEAN 指定可执行文件的完整路径。

```powershell
python -B check.py --log
python -B Joint/check.py --log
```

第一条在全新临时目录按模块逐个构建本目录顶层 Lean 文件，不读本项目之前的 olean。第二条按传递导入图读取联合定理、确定化、消边及运输所需源码，保留外部 Mathlib 导入，每个本地文件体放入独立 section，合成一个临时文件重放。可加 `--modules` 按导入图分文件重放联合证明。单独的最终系数代数不属于联合定理的传递依赖。

两份脚本均使用 `-j2 -DwarningAsError=true`，逐定理执行 `#print axioms`，仅允许 Lean 常用的 propext、Classical.choice 和 Quot.sound。脚本记录每份 Lean 源码及自身的 SHA-256，并在成功后才写日志。散列只用于核对文件版本。
