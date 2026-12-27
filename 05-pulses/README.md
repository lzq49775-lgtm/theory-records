# 周期热脉冲下的峰温与峰谷温差

**Minimax recovery of periodic peak temperature and temperature swing**

两项研究均假设加热与测量同端口、固定参考温度、线性时不变的有限正松弛谱。误差限为逐点确定性容差。这里公开理论推导与验证程序，不含实测记录，模型保证不等同于器件实测精度。

## 峰温

[英文理论稿与证明附录](peak/Article.tex)研究已知稳态热阻 $R$ 的单次阶跃测试。给定周期 $T$ 与占空比 $d$，第二次测量固定于 $T$ 时，最优第一次测量在 $(2dT/3,dT)$ 内。半占空比下，两次测量均可自由选时，无噪极限不能被两个不同时刻取到。正读数容差 $\varepsilon R$ 恢复最小值。小噪声下最优间距和超额误差分别为 $T\varepsilon^{1/3}$ 与 $\varepsilon^{2/3}$ 量级。

[峰温 Lean 入口](PulseThermal.lean) · [自由选时](PulseThermal/RateResult.lean) · [20 刻度时钟](PulseThermal/ClockDesign.lean)

## 峰谷温差

[英文稿](cycle/paper/Swing.tex)研究未知稳态热阻的冷启动等时通断测试。在每个开关时刻读数，目标为周期稳态摆幅。理想变换沿用 [Cohen、Rodriguez Villegas、Zagier 的方法](https://people.mpim-bonn.mpg.de/zagier/files/exp-math-9/fulltext.pdf#page=2)。本研究分析[端点误差与漂移下的最优风险](cycle/paper/design.tex)、[匹配下界](cycle/paper/proof.tex)、[奇偶差异](cycle/paper/limits.tex)与[变速漂移归约](cycle/paper/bend.tex)。

当摆幅另有 20 K 下限、逐点误差至多 0.1 K，未知线性漂移下，6 个半周期共 7 次读数即可把最坏相对误差控制在 1% 内。若允许漂移二阶差分绝对值达到 0.002 K，初始斜率无界，则任意有限阶的统一保证需 7 个半周期。已知阶数时见[仿射漂移证明](cycle/有限阶.md)、[差分归约](cycle/drift-proof.md)与[变速漂移下的长度定理](cycle/paper/order.tex)。

[Swing Lean 入口](Swing.lean)及[二阶差分部分证明](Bend.lean)覆盖仿射模型与部分扩展。一般有限阶长度定理仍依据书面证明。

## 复算

在本目录使用 Python 3.10 或更新版本，数值选点和漂移工具需 mpmath。七段整数权重和有限阶插值核验只用标准库。

~~~sh
python -B peak/scripts/free_root.py
python -B peak/scripts/clock_data.py
python -B peak/scripts/clock_rule.py --T 1 --R 1 --P 1 --e 0.001
python -B cycle/scripts/bend.py --check
python -B cycle/scripts/seven.py
python -B cycle/audit.py
~~~

使用 Lean 4.19.0 与锁定的 mathlib，在本目录运行以下命令。首次构建需下载依赖。

~~~sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true Bend.lean
~~~

记录维护者为 lzq49775-lgtm。研究和写作使用 AI 辅助，未经正式同行评议。引用时请注明版本、对应子目录和各稿所列相关文献。权利范围见仓库根目录说明。
