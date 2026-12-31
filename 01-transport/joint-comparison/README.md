# PFCT-S 的联合比较与统一多项式指数

[16 页英文研究稿](paper/PFCTS.pdf) · [Typst 源码](paper/main.typ) · [求解器](solver.py) · [独立算例测试](experiments.py) · [中文联合引理](Transfer.md) · [权利与署名](../../RIGHTS.md)

在完整二分图上，供需均为正有理数且总量相等，流量可分割，每个正单元仅按供给行收取非负有理固定费。无禁配、线性费用或单边容量。记最优费用为 $O$。对整数 $H\ge2$，英文稿定理 1 给出的确定性算法返回费用至多 $B(H)O$ 的可行表，其中

$$
B(H)=\frac43+\frac3H+\frac{23}{3H^2}+\frac6{H^3}+\frac3{H^4}.
$$

$B(8192)\approx1.333699659$。对每个正有理精度 $\varepsilon$ 可选取 $H$ 使 $B(H)<4/3+\varepsilon$。稿件没有证明精确 $4/3$ 保证、最优近似比或相应困难性下界。

## 从比较引理到全局估计

- [v1.2.0 的引理和条件推论](https://github.com/lzq49775-lgtm/theory-records/tree/v1.2.0/01-transport/joint-comparison)保留原文。英文稿第 3–7 节说明同一实际历史下的两类预留、支出网格、正系数装填约束和带符号容量恢复。比较表允许有环。
- 第 8–10 节分别处理配对与混合星，给出删除预算。小费用块把列投影到最大余额列后精确求解。若块有 $n_B$ 行，至多 $n_B$ 列在本块内被部分消耗，比较的是块入口与出口余额。相对原需求的部分使用列总数按已处理行数累计。大费用块比较两类候选和贪心解。引理 6 按权重 $1/3,2/3$ 合并费用。
- 第 11 节对同一比较表的边界费用取平均。实际余额逐块传递。记 $\rho=1+1/H$、$\xi=\rho/H$、$\delta=1/H^2$。式（28）的系数 $4\rho/3+5\xi/3+3\delta(1+\rho+\xi)$ 展开即为 $B(H)$。相较 [v1.1.0 定理 1](https://github.com/lzq49775-lgtm/theory-records/blob/583dacc6e8848dacb10fdeb5f1a47c3d7dd364b9/01-transport/05_Matching/transport.typ)，在 $H\ge3$ 时改进显式上界，$H=2$ 时次序相反。两版极限相同。
- 第 12 和 12.1 节给出算术操作次数上界 $g(H)(1+n+m)^{13}$，另给二进制输入长度的绝对常数指数位复杂度界。参数因子可取关于 $O(H)$ 的三重指数。指数 13 只对应算术分析。它没有给出 Python 实测时间或可处理规模的保证。

## 求解与复算

以下命令从仓库根目录运行。使用 Python 3.10 或更新版本并保留断言。求解与实验只用标准库。

~~~sh
python -B 01-transport/joint-comparison/ledger.py
python -B 01-transport/joint-comparison/experiments.py
python -B 01-transport/joint-comparison/regression.py
~~~

在本目录运行 `python -B solver.py` 并从标准输入提供以下 JSON。金额可用整数或有理数字符串，省略 `H` 时使用 8192。

~~~json
{"supply":[3,2],"demand":[2,2,1],"fee":[7,1],"H":8192}
~~~

预期费用为 15，两行为 $(2,0,1)$ 和 $(0,2,0)$。公共算法入口为 `solver.solve`。`schedule` 跳过重复的分块方式，`parameters` 通过截断运算判断能否走精确分支，`both` 试两类取整。独立调用缩小参数的内部函数不具有定理的全局保证。精确分支的枚举也可能很慢。

| 检查 | 实际范围 |
|---|---|
| `ledger.py` | 431 张比较表，21,834 个历史，84,830 次子集前缀检查和三个负对照 |
| `experiments.py` 的全参数测试 | 300 个小例，另有 300 次有理缩放及 300 个局部最优比较。实际只走贪心已最优或精确分支，未运行非平凡全参数大块 |
| 组件测试 | 10,071 个网格见证，5,100 次平移检查，54 个双变量装填问题的独立顶点枚举和 126 个带符号匹配测试。30 个强制取整块采用缩小参数。另有零删除预算被拒绝、预算一时费用为 73 的对照 |
| [回归检查](regression.py) | 303 个投影森林，2,424 种入口历史，4,301 位分母及收紧至 640 位转换限制后的精确输出。输入仍受 Python 解析限制 |

以英文稿第 13 节为例，进入两行块时余额为 $(4,4,4)$，离开时为 $(1,2,4)$，原始需求为 $(5,5,5)$。三列在出口都只用了一部分。其中两列在本块中被分割，没有新增部分列。三个数的含义不同。

## Lean 与论文重建

[Transfer.lean](proof/Transfer.lean) 的 11 条声明已在 v1.2.0 公开。[Global.lean](proof/Global.lean) 新增 12 条，包括 `GlobalCost.localCompetition`、`newBudget`、`improvement`。更新后的[检查器](proof/check.py)在临时目录合并两个文件重编，预期 `PASS 23 declarations`。只见 `propext`、`Classical.choice`、`Quot.sound`。其中 `forestSplits` 使用列平衡和禁止四环的假设，`partialStep` 在余额单调及局部分割数受控时推导前缀界。这些声明针对记账、条件费用合并、预算和显式界比较。算法构造、组合证明、求解器正确性及复杂度仍由书面论证承担，没有端到端 Lean 验证。

根目录已含工具链配置及两份证明源码。依赖 [Lean 4.19.0](https://github.com/leanprover/lean4/releases/tag/v4.19.0) 和 [Mathlib 4.19.0](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b)。在独立副本内运行，已有缓存时可跳过前两行。

~~~sh
lake update
lake exe cache get
lake env python -B 01-transport/joint-comparison/proof/check.py
~~~

也可将 `LEAN` 指向可执行文件，`LEAN_PATH` 设为 Mathlib 和各依赖的绝对库路径，直接运行 `python -B 01-transport/joint-comparison/proof/check.py`。无需复制旧版 276 条声明。

[构建程序](paper/build.py)使用 Python 包 typst 0.15.2、PyMuPDF 1.28.0 和对应字体。请在单独的工作副本内运行 `python -B 01-transport/joint-comparison/paper/build.py`。它会重写 PDF 并生成版面检查记录。此次重编无警告，结果与收录的 16 页 PDF 字节一致。字体或排版引擎版本变化可能改变分页。

## 来源与署名

[第 01 章](../README.md)和论文参考文献列出原始问题、分层算法、双截止、混合星、带符号恢复以及相关路径取整工作。引用时请注明 *A uniform polynomial exponent for source-dependent fixed-charge transportation* 的定理、引理或算法步骤、版本和完整提交，另列所用先例。维护者 [lzq49775-lgtm](https://github.com/lzq49775-lgtm)。新增原创 Python 和 Lean 采用 [BSD-3-Clause](../../LICENSES/BSD-3-Clause.txt)，论文原创文字、排版源稿、表格和说明采用 [CC BY 4.0](../../LICENSES/CC-BY-4.0.txt)。PDF 中嵌入的字体保留各自条款。研究使用 AI 辅助，未经外部同行评议。
