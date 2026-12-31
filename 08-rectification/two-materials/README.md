# TM1 · 两种材料足以逼近热整流拓扑增益锐值

[九页英文稿](paper/two.pdf) · [TeX 源稿](paper/two.tex) · [中文证明](proof.md) · [奇数主定理](lean/DualSharp.lean) · [单材料互易性](lean/DualMinimum.lean) · [权利与引用](../../RIGHTS.md)

**最少需要几种材料？** 对 $m\ge3$ 个共同温区，需要且只需两种。即使要求温区等宽、两行的导热率乘积逐列相等、串并联基准任意接近一，仍可逼近原锐值。温区数为 1 或 2 时，不限制基准的锐值为一，单材料已经足够。

## 定理 1 的量词与模型

考虑理想接触的稳态傅里叶网络。材料表的每项都是有限正数。图有限、连通、无自环，允许重边。每根杆两次偏置共用一个材料标签和同一个正几何乘子。固定整张表 $\mathcal T$，记串并联网络的最优整流比为 $S$，一般有限网络整流比的上确界为 $G$。两类网络可分别优化几何。

对任意整数 $m\ge3$ 以及任意 $\delta,\varepsilon>0$，存在一张两行、单位带宽的表和该表上的有限图，使

$$
 k_{1i}k_{2i}=c>0\ \ (0\le i<m),\qquad
 1<S<1+\delta,\qquad
 \frac{\mathcal R}{S}>p_m-\varepsilon,\qquad
 p_m=2\lfloor(m-1)/2\rfloor+1 .
$$

其中 $\mathcal R$ 是这张图的整流比。结合[旧上界](../core/NetworkLimit.lean)，对每个固定正窗口，满足条件的表上 $G/S$ 的跨表上确界就是 $p_m$。精度改变时允许重新选表。[固定正表的严格间隙](../odd-bands/contrast.md)仍然适用。结论不保证从给定材料库删除一行仍能保持性能。

两个半图分别在正序表和逆序表中求几何权重，再反射第二个半图并反转接线。每个叶出口先用一根杆抵达温区边界，余段用两种材料并联。这样两种材料既能分流，也能补流。直接把第一半图的权重照搬到第二半图会破坏守恒。

## 形式化证明的范围

| 结论 | 证据 |
|---|---|
| 奇数 $m=2n+1$、$n>0$ 的受限上确界 | [DualSharp](lean/DualSharp.lean) 中 `Diode.Dual.values` 用 `Table Bool`、单位带、常乘积及严格窗口定义取值集。`sharp` 证明 `IsLUB`，`three`、`five` 是特例 |
| 同表有限图与两项独立误差 | `witness` 同时提供 `Optimal` 和 [Physical](../three-bands/review/ThreeFinite.lean)，其单一误差参数可取 $\min(\delta,\varepsilon)$。两侧构造在 [DualChain.lean](lean/DualChain.lean) 的 `Diode.Dual.close` 中 选同一个充分小的正 $z$。[DualPort](lean/DualPort.lean) 处理反射、正乘子和有限化 |
| 材料与分母 | [DualLaw](lean/DualLaw.lean) 给出正表。[DualStrict](lean/DualStrict.lean) 的 `productLaw` 给出乘积 $t(1-z)^2z^n$，`strictSP` 与 [DualSP](lean/DualSP.lean) 给出 $1<S\le t$。形式化表比正文多一个公共因子 $1-z$，可由几何乘子吸收 |
| 单材料下限 | [DualMinimum](lean/DualMinimum.lean) 的 `singleReciprocal` 对只有一个标签的表证明两向端流相等，`singleOptimum` 推出 $G/S\le1$。单杆可达到一 |

**书面与计算证据**　[命题 2](proof.md)给出奇数情形的精确分母。偶数加强构造得到 $S=t$。两者、显式单杆分流、提前停止及规模估计见论文与有理数复算。形式化的奇数存在性证明允许两侧分流总量不同，使用严格夹逼和充分小的参数。它不依赖闭式分母或明确深度。原有[两材料偶数锐性](../core/Sharp.lean)仍保留。

## 从本版复算

以下命令从[发布附件](https://github.com/lzq49775-lgtm/theory-records/releases/tag/v1.4.0) `theory-records-v1.4.0.zip` 解压后的根目录运行。使用 Python 3.10 或更新版本，保留断言。先校验附件中的文件。前两项研究程序只使用标准库。

~~~sh
python -B verify_manifest.py
python -B -S 08-rectification/two-materials/checks/replay.py
python -B -S 08-rectification/two-materials/checks/controls.py
~~~

| 温区 | 节点 | 杆 | 深度 201 的单图增益 $\mathcal R/S$ | 导热率跨度 |
|---|---:|---:|---|---|
| 3 | 7,928 | 15,453 | $(2.066,2.067)$ | $(10^{274},10^{275})$ |
| 5 | 15,854 | 30,905 | $(3.359,3.360)$ | $(10^{549},10^{550})$ |

[生成器](checks/pair.py)只交付表、温度与杆清单，[核验器](checks/verify.py)重新积分、查连通性与两向守恒，并独立射击求同表分母。两例的 $S$ 都严格小于 $7/5$，打印小数会舍入到 1.4。每个区间的左端可作为相应表 $G/S$ 的下界。另有 162 组分母比较、105 组双壁计数、180 项直连失败对照、九个损坏网络和六组坏参数。停树预算要在实际叶集检查。对比度代价、杆数及工程性能均未证明最优。

### Lean 4.19.0

本版包含全部 22 个旧模块和 12 个 TM1 模块。旧模块在 [core](../core/) 和 [three-bands](../three-bands/)，与 [v1.1.0 固定提交](https://github.com/lzq49775-lgtm/theory-records/tree/583dacc6e8848dacb10fdeb5f1a47c3d7dd364b9/08-rectification)一致。外部依赖为 Lean 4.19.0 和已编译的 [Mathlib 4.19.0](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b) 及其依赖库。如果已准备好对应的包缓存，可跳过两条 Lake 命令，将 `--packages` 指向该缓存。

~~~sh
lake update
lake exe cache get
python -B -S 08-rectification/two-materials/lean/replay.py --base . --packages .lake/packages --lean lean
~~~

请显式传入以上三个参数。`--lean` 也可以指定可执行文件的绝对路径。[重放器](lean/replay.py)默认在独立临时目录清洁编译，请勿添加 `--dev`。核对逐模块 SHA-256 与根目录清单。预计输出 `axiom checks: 22` 和 `PASS 34 modules`。[DualAudit](lean/DualAudit.lean) 仅出现 `propext`、`Classical.choice`、`Quot.sound`。上游 ThreeFinite 的三项输出另计。

**Git 检出方式**　带 `.git` 的基线会触发重放器对 v1.1.0 的提交检查。在 v1.4.0 检出中，可先用下列命令把本版的两个旧目录导出到新的空目录，不用切换分支。准备好上述依赖后执行最后一行。

~~~sh
git archive --format=zip --output=tm1-deps.zip v1.4.0 08-rectification/core 08-rectification/three-bands
python -m zipfile -e tm1-deps.zip tm1-deps
python -B -S 08-rectification/two-materials/lean/replay.py --base tm1-deps --packages .lake/packages --lean lean
~~~

### 论文

用 PyMuPDF 运行 `python -B 08-rectification/two-materials/checks/pdfcheck.py`，检查九页、书签、外链、嵌入字体及出口示意图。另建空目录 `pdf-build` 后，可在准备好 TeX 资源的环境中运行 `tectonic --only-cached --outdir pdf-build 08-rectification/two-materials/paper/two.tex`。核验使用 Tectonic 0.17.0。时间戳和字体环境会影响 PDF 字节。

## 来源与引用

- [v1.1.0 第 08 章](https://github.com/lzq49775-lgtm/theory-records/tree/583dacc6e8848dacb10fdeb5f1a47c3d7dd364b9/08-rectification)给出通用上界、偶数设计、三带分流与有限化。`controls.py` 重算 [fixed.tex](../core/paper/fixed.tex) 的旧三带算例 $322/321$，仅将宽度变换为单位带并保持原函数积分。
- 本稿文献 [2] 是 [v1.3.0 的三材料稿 r4](https://github.com/lzq49775-lgtm/theory-records/blob/347499b15b14dd1dad15261b35f61180f64f5195/08-rectification/odd-bands/paper/odd.pdf)，原研究快照清单 SHA-256 为 `999ee50e6c3661e2996c0b52596088340381d6434a05ae7dd15ea438cc4fd488`。本补充沿用分流、入口、停止规则及部分通用代码与排版，改用两行常乘积表、双取向权重和边界中继。
- [C. Lv，Research Square v1](https://doi.org/10.21203/rs.3.rs-11058050/v1) 的定理 4.1 与命题 5.1 分别涉及匹配温度分隔条件和固定材料库的子集比较。本文第 4 页解释本族与这些条件的关系。

学术引用请写明 *Two conductivity laws suffice for sharp topology gains*，TM1，定理 1、命题 2 或表 2，版本、完整提交和原始来源。维护者 [lzq49775-lgtm](https://github.com/lzq49775-lgtm)。[逐文件声明](../../RIGHTS.md)区分新增原创程序与 Lean 的 BSD-3-Clause、文字与自制图表的 CC BY 4.0，并保留旧作和第三方权利。研究使用 AI 辅助，未经外部同行评议或实验验证。
