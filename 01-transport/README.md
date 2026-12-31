# 按供给行收取固定费的平衡运输

**Approximation bounds for pure fixed-charge transportation with sink-independent costs (PFCT-S)**

在完全二分图上给定总量相等的正有理供需，允许分流。每条正流量边只收一次费用，取决于供给行，行费为非负有理数。记最优费用为 $O$，输出费用为 $C$。以下比例均假设 $O>0$。全零费用可直接得到零费用解。未包含禁配边、边容量、线性费用或多温区约束。

## 推荐入口 · J1.1

[A deterministic approximation below four thirds for pure fixed-charge transportation with source fees](journal/paper/PFCT-S.pdf) · [中文导读，一页](journal/paper/guide-zh.pdf) · [证明索引与复算](journal/README.md) · [来源与许可](journal/RIGHTS.md)

定理 1 整合 S5 的确定性 $(4/3-10^{-7})$ 保证。先读第 3 页的证明路线和第 19 页的算法 1。第 7 节引理 2 中，配对、混合方案及其可用投影按规定补偿时，每单位质量的利润损失与配额预算增量之和等于首层价格。已有松弛可使所需补偿更小。第 11.3 节给出五列例，树损失另计。

用 [charges.py](journal/checks/charges.py) 比较规定补偿和最小实配额，再用 [recover.py](journal/checks/recover.py) 检查实物表费用。14 条 [Lean 辅助声明](journal/proof/Priced.lean)沿用 S5。算法正确性及固定参数下的复杂度结论依赖书面证明。未运行定理规模的通用求解器。本文使用 AI 辅助，未经外部同行评议。

## S5 的定量改进

[Priced cancellations in fixed-charge transportation with source fees](quantitative-improvement/paper/PFCTS-S5.pdf) · [Typst 源稿](quantitative-improvement/paper/main.typ) · [复算入口](quantitative-improvement/) · [参数证书](quantitative-improvement/Certificate.md)

**定理 1 给出 $C\le(4/3-10^{-7})O$ 的确定性理论保证。** 第 3–4 节保留临时预留的负利润修正。第 7–9 节用列价格分位数控制小副本造成的损失，只对实际中选且被命中的主方案支付撤销费用。第 10 节利用五顶点小树恰有三行两列这一限制，在早期删除后为保留的小树标签构造 $x/4$ 的取整边际。混合主项在撤销前仍取 $x/2$。第 11–12 节比较从同一入口余额分别构造的可行解，并按实际费用选择。

| 版本 | 近似费用上界 | 复算范围 |
|---|---|---|
| [S5](quantitative-improvement/) | $4/3-10^{-7}$ | 14 条辅助 Lean 声明、局部概率与结构检验、全局常数复算 |
| [S4.1](strict-improvement/) | $4/3-2^{-166}$ | 23 条辅助 Lean 声明及旧取整和删除步骤的检查 |
| [S3](joint-comparison/) | 对任意固定正误差 $\varepsilon$ 为 $4/3+\varepsilon$ | 早期求解器与算例，保证限于原算法 |

S5 使用固定的 $H=2^{29}$。有理算术操作数强多项式，位成本多项式，参数常数仍远超通常可枚举规模。组树、一般取整与确定化、装填、全局正确性和复杂度依赖书面论证。完整算法未经定理规模实测，整篇未由 Lean 形式化。预印稿未经外部同行评议。

## S4.1 严格低于 4/3 的理论保证

[19 页英文预印稿 S4.1](strict-improvement/paper/PFCTS-S4.1.pdf) · [算法与证据范围](strict-improvement/Algorithm.md) · [复算方法](strict-improvement/)

在上述模型上，定理 1 给出确定性费用界 $C\le(4/3-2^{-166})O$。配对、混合预留与小树在相同入口各给出可行候选，最后只对费用界加权。第 9.2 节分别计算早期删除和概率转移后的末次删除。第 10 节在每个候选内同时固定各层与共同费用统计量。

算术运算次数在固定常数下强多项式，位成本多项式，常数极大。这里的改进只涉及理论上界。23 条辅助 Lean 声明和四个 Python 检查程序分别验证局部命题与有限算例。完整算法与复杂度有书面证明，未实现定理规模的完整求解器。下列 S3 程序仍对应原来的分析。

## 统一多项式指数与两类预留的联合比较

[联合比较引理](joint-comparison/Transfer.md)允许比较支撑有环，并在两项费用前提下给出条件推论。[英文稿定理 1](joint-comparison/paper/PFCTS.pdf)用两类取整、局部精确求解和跨分块平均完成全局费用估计。对每个整数 $H\ge2$，给出 $B(H)=4/3+3/H+23/(3H^2)+6/H^3+3/H^4$ 和算术次数上界 $g(H)(1+n+m)^{13}$。参数因子很大。[实际求解器和复算说明](joint-comparison/)区分全参数小例、缩小参数的取整测试和 23 条辅助 Lean 声明。

## 早期三种保证及可复核范围

| 结果 | 研究内容 | 证据边界 |
|---|---|---|
| $C/O<1.933769$ | [分组基数 7、11 与贪心的联合选择](05_Matching/independent/proof.md)，通过最小可容重配和两个跨组计数界消去松弛量 | [完整实现](05_Matching/joint.py)、[有限状态检查](核验/PFCT/check_states.py)及 [Lean 局部证明](05_Matching/independent/Prefix.lean)。动态规划、跨组保持和相位积分仍依赖纸笔证明 |
| $C/O<3/2+\varepsilon$ | [按行费分层、预留整行与共享容量](05_Matching/分层算法.md)，适用任意固定正有理精度 | [验证程序](05_Matching/tiered.py)，精度改变复杂度次数。另有[逐实例下界](05_Matching/实例证书.md) |
| $C/O<4/3+\varepsilon$ | [三点星局部取整候选定理](05_Matching/局部取整/三分之四.md)，对任意固定正有理精度给出确定性强多项式算术构造。取 $H=16384$ 时纸笔保证小于 1.334 | 使用固定数量的统计量、分批消边和单侧误差控制。[程序](05_Matching/局部取整/thirds.py)检验部分构造和常数。该早期版本未实现该参数规模下的完整计算，其证明只给出趋近于 4/3 的保证 |

最后一项请依次参阅[局部取整主证明](05_Matching/局部取整/README.md)、[两列分别截止](05_Matching/局部取整/二次选择.md)、[极点分批消边](核验/SecondReview/Peeling.md)、[三点星证明](05_Matching/局部取整/三分之四.md)和[简化的删除步骤](核验/RepeatReview/HalfShortcut.md)。[消边形式化](05_Matching/消边Lean)只涉及相应局部步骤。较新的候选界不可直接用于旧版求解器。

## 对照与重算

[Liang 等，JCSS](https://doi.org/10.1016/j.jcss.2026.103830)给出近似比 2 并提出能否严格改进。[Zhu 等](https://doi.org/10.1016/j.disopt.2024.100875)讨论目的地较少的情况。三点星的小分量半边际界沿用 [Füredi、Kahn 与 Seymour 的定理 3.1](https://doi.org/10.1007/BF01303202) 所含特例。这里的候选贡献在多项统计量的同时控制与运输费用证明。

在本目录用 Python 3.10 或更新版本执行。保留断言。

~~~sh
python -B 05_Matching/joint.py 05_Matching/example.json
python -B 05_Matching/check_plan.py 05_Matching/example.json 05_Matching/example_answer.json
python -B 核验/PFCT/check_states.py
python -B 05_Matching/局部取整/test_thirds.py
~~~

研究稿，未经外部同行评议。引用时请列出题名、所用算法、仓库版本和提交标识，并注明各原始文献。记录维护者为 lzq49775-lgtm。权利范围见[仓库声明](../RIGHTS.md)。

## 从混色匹配到装填矩阵

[英文稿 PDF](05_Matching/output/pdf/TieredTransport.pdf) · [Typst 源码](05_Matching/transport.typ) · [联合证明](05_Matching/六色Lean/TransportLink.lean) · [复算方法](05_Matching/六色Lean/README.md)

[确定化](05_Matching/确定化Lean/)将局部分布接到一个共同的匹配。[六色引理](05_Matching/六色Lean/)给出了这一步需要的图论条件。[容量恢复](05_Matching/容量Lean/)据此前缀条件构造装填矩阵。联合重放覆盖 48 个 Lean 文件中的 276 条定理声明，含依赖和辅助引理。全局费用消元依赖两项估计，形式化覆盖范围见各定理的前提。

在仓库根目录用 Lean 4.19.0 的 Lake 执行以下命令。根目录配置只准备这一组检查所需的 Mathlib 库。其他章节仍使用各章的独立配置。

~~~sh
lake update
lake exe cache get
python -B -X utf8 01-transport/05_Matching/六色Lean/check.py
~~~
