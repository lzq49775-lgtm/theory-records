# 光伏温度归档中的连续能量误差界

**Error-bounded archiving for retrospective Arrhenius exposure queries**

给定一小时等间隔的 60 个数字温度读数，能否在归档时尚未指定活化能的条件下，事后估计离散 Arrhenius 暴露的平均值？下面以 25 °C 为参考，活化能区间为 0.4 至 1.2 eV。输入采用 −30 至 105 °C 内的 0.1 °C 网格。

- [理论推导](theory.md)给出均值与极值等统计量不能消除的歧义、对数矩母函数的导数界、带量化误差的插值余项与谐和中心。所列节点给出充分保证，不声称最优编码。
- [编码说明](packet.md)与 [X 编码器](src/compact.py)保留温度极值。[D 编码器](src/dose_only.py)只保留暴露查询信息，短记录长 2、3 或 4 字节。跨度过大时转用 X。目标是使整个能量区间内相对于数字输入基准的误差至多 1%。
- [三个阶次的上界](results/dose_proof.csv)与[多项式核验](src/test_theory.py)对应不同证明步骤。插值常数使用有理数验证，浮点压力测试仅是对照。传感器误差、时间采样误差、实际老化和寿命不在界内。

仅发布数学部分和合成测试。式号和文献编号沿用原研究稿，未收录现场逐分钟温度、站点附件或实验数据库。节点插值的基础工具见 [NIST DLMF §3.3](https://dlmf.nist.gov/3.3)。

在本目录用安装 NumPy 的 Python 执行 `python -B src/test_theory.py`。它会更新 [合成核验结果](checks/theory.json)，包括 20 个多项式的有理数包围和 913,276 组极值对检查。使用本目录时请注明所用版本和来源。见[权利声明](../RIGHTS.md)。
