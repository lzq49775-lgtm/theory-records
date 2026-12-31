# PFCT-S 的联合费用比较引理

[书面推导](Transfer.md) · [有限枚举](ledger.py) · [Lean 声明](proof/Transfer.lean) · [公理检查](proof/check.py) · [权利与署名](../../RIGHTS.md)

在完整二分图上的平衡可分流运输中，每个正单元按所在行收固定费。比较表允许含环。给定满足文中余额和部分使用列条件的历史，两类预留分别构造，在比较时合并计价。式（1）给出联合收益下界。式（2）的费用推论要求同一历史下的两项费用前提。具体算法还须另证这些前提和误差界。

本研究稿沿用 [v1.1.0 的分层、双截止、子集比较和前缀计费](https://github.com/lzq49775-lgtm/theory-records/blob/583dacc6e8848dacb10fdeb5f1a47c3d7dd364b9/01-transport/05_Matching/transport.typ)。增量包括两份匹配的联合逐行计价、比较支撑允许有环时的转移式和以贪心费用定标的网格。模型来源和既有工作见[第 01 章](../README.md)。

## 复算

从仓库根目录使用 Python 3.10 或更新版本，保留断言。枚举只用标准库。

~~~sh
python -B 01-transport/joint-comparison/ledger.py
~~~

预期检查 431 张表、21,834 个历史、84,830 次子集前缀并通过三个负对照。有限枚举只覆盖程序生成的实例。

Lean 部分依赖 [Lean 4.19.0](https://github.com/leanprover/lean4/releases/tag/v4.19.0) 和 [Mathlib 4.19.0](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b)。在独立副本中使用根目录现有的工具链与 Lake 配置。已有对应依赖和缓存时，可直接执行第三行。

~~~sh
lake update
lake exe cache get
lake env python -B 01-transport/joint-comparison/proof/check.py
~~~

也可将 `LEAN` 指向 Lean 可执行文件，并将 `LEAN_PATH` 设为已编译 Mathlib 和各依赖的绝对库路径，直接运行 `python -B 01-transport/joint-comparison/proof/check.py`。检查器在临时目录中重编，预期输出 `PASS 11 declarations`。本次重放只见 `propext`、`Classical.choice`、`Quot.sound`。

`Transfer.row`、`Transfer.ledger` 和 `Transfer.intermediate` 等检验逐行、加权求和与中间截止的不等式。`Transfer.block`、`Transfer.twoChoices` 和 `Transfer.aggregate` 等在所列前提下合并费用。`Transfer.numeric` 是对给定代数式的数值比较。星的构造、一般子集容量论证和完整算法均未由这些声明形式化。这里没有据此发布新的全局近似保证。

引用请注明第 01 章《两类预留的联合费用不等式》式（1）、式（2）或所用 Lean 声明、版本和完整提交，并保留原始来源。维护者 [lzq49775-lgtm](https://github.com/lzq49775-lgtm)。本文及推导的新增原创文字采用 [CC BY 4.0](../../LICENSES/CC-BY-4.0.txt)，新增 Python 和 Lean 源码采用 [BSD-3-Clause](../../LICENSES/BSD-3-Clause.txt)。研究使用 AI 辅助，未经外部同行评议。
