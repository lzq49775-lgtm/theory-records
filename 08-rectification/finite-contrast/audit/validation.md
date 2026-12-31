# 复算与自审范围

主证明见 [英文稿](../paper/article.pdf)。所有命令均在解压后的第 08 章 finite-contrast 目录执行。只读验证前可用 `sha256sum -c SHA256SUMS.txt` 核对本目录的公开文件。使用 Windows 时也可用 PowerShell。

```powershell
Get-Content -LiteralPath SHA256SUMS.txt | ForEach-Object {
    $hash, $path = $_ -split "  ", 2
    if ((Get-FileHash -Algorithm SHA256 -LiteralPath $path).Hash -ne $hash) { throw $path }
}
```

## 两项核心核验

```sh
python -B -S checks/replay.py
python -B -S checks/polynomial.py
```

测试环境为 Python 3.13.5。两项仅需标准库。不要加 `-O` 或设置 `PYTHONOPTIMIZE`。运行输出可在本地再生成。十进制只用于末端显示，所有验收比较都用分数或整数。

1. [replay.py](../checks/replay.py) 独立读取 [devices.json](../data/devices.json)，不导入生成器。它检查正温宽、每行的实际极值、所有杆的标号和正几何、图连通且无自环。对每个偏置，把冷端固定在零，从零升高热端。在不跨温区时逐节点求解导数方程，按最近温区边界精确推进。多个节点同时触边则同时更新。每次换向都从零重新求解，求解完成才与给定状态比较。再从原函数积分每根杆，检查正反流、每个内部节点的两列残差和端流反号关系。共 12 台、24 次标称求解，123 条杆记录、101 条节点记录、77 条内部记录。
2. 对每个标称 $S$，从 $(0,L)$ 以斜率 $-\max_\ell k_{\ell i}/(S k_{\ell j})$ 走到最近边界，逐段核对实现最大商的材料确实给出正反流量比 $S$。要求最终恰到 $(L,0)$，并记录使反向热流为一的链乘子。该步骤给出等号见证，任意串并联的上界来自论文引理 1 的归纳。收缩串联节点后，逐个枚举两种图的 4 或 16 个端点分离割，重算 $C_F,C_R$ 并核对闭式。所有结果与随附四张 CSV 逐字对照。
3. [polynomial.py](../checks/polynomial.py) 覆盖两个参数族的全体实数 $s\ge2$。令 $z=s-2$，以整数系数列表表示未约分的有理函数。除法先检查除数的分子、分母均有正的常数项和非负的其余项。检查坐标、率次序、几何跨度、损失和导数。`w0,w1,w2,w3` 为 OP、PJ、JH、PM，三温区 `w4` 为中央杆，四温区 `w4,w5` 为 OM 和任一中央杆。`A,D,j` 为 $\alpha,\beta,\theta$。四温区还对 $C_F=b,C_R=2(1-e)$ 和式 (6) 的下界 $B$ 验号。脚本中的 $l,h$ 同乘 $10^6$，不会改变分式。极限以首项比核验。导数分母为平方，只需对 $p'q-pq'$ 判号。

## 换一种方法检查关键公式

```sh
python -B checks/eliminate.py
python -B checks/paper_check.py
```

实测 SymPy 1.14.0、PyMuPDF 1.28.0。两项均在终端输出检查结果。

[eliminate.py](../checks/eliminate.py) 不调用前三个生成、回放或判号函数。输入为论文给出的带宽、材料、节点和中央杆的单位反向流。对每根杆写下每单位 $w$ 的正反原函数差向量 $V$。四温区先由 $w_{OM}V_{OM}+w_{PM}V_{PM}=I_{\rm center}$ 解出两个乘子，三温区直接令 PM 承担中央流。再用 $w_{OP}V_{OP}-w_{PJ}V_{PJ}=w_{PM}V_{PM}$ 解 P 点，按反向流配 JH 并双向核对。计算只使用这两个线性系统的行列式和 O 点三项之和。两处分母的符号分别验证。以 $\mathbb Q(z)$ 中的约分形式重新证明增益、几何与误差不等式。两族的 $g-1$ 约分后次数分别为 $18/18$、$27/27$。四温区 $B'$ 从未约分的 933 次分子降为 $49/52$。两条途径的符号结果相符，计算路径和代数实现不同，物理模型及参数选择相同。

[paper_check.py](../checks/paper_check.py) 检查 8 页、8 个书签、图、文字边界、5 条文献及链接目标、6 个编号公式、23 个内部链接和 17 个嵌入字体对象。不是外链可用性检测器。另逐页渲染查图注、接线、公式与分页。TeX 日志没有溢出盒、缺字、未定义交叉引用或排版警告。该环境的字体配置器曾报告无默认配置，成稿的字体对象都已嵌入。

## 反例与压力测试

- 在 `three-64` 和 `four-2048` 分别改动一个杆乘子、漏换镜像标号、移动一个节点。每项均使原状态失效。把分母下调或上调 0.1%，匹配路径分别提前触底或在右边界仍高于零。防止拿一条可行但非最优的链削弱分母。
- 在 `three-64` 中将 PM、Mm、mp 的乘子同时乘 $21/20$，重解后正向热流从 $104743/8387$ 降到 $1757935424763/141156992537$。这否定了依靠逐杆单调性直接推出桥总流下界的做法。式 (6) 的证明只对固定端温下的串联链用比较，再对全图按温度位移取割。
- 四个主算例各取六组确定的联合误差角点，检查重新求解的 $F',R'$ 以及变化后表的比较曲线路径。24 项只用作反证尝试。误差盒全域保证来自论文第 6–7 页，对扰动后边流符号、节点所处温区、最优串联材料顺序均不作不变假设。
- 若误差使标称分母发生变化，使用的是 $S'\le S h_0/l_0$，没有把这个上界说成新表精确最优。温宽变化共用于每个材料和两个偏置。各温区若另受总宽固定约束，只是缩小误差集合。未允许同一材料在不同杆随机取不同导热率，未处理转变滞回、接触热阻、漏热和热源强度限制。

## 可选再生成

以下命令会写入数据和图，宜在工作副本中使用。实测 Matplotlib 3.10.6、Tectonic 0.17.0+20260731 及本机已缓存的 TeX 资源。若仅复算数学结论无需 TeX。

```sh
python -B -S checks/design.py
python -B -S checks/replay.py --emit
python -B -S checks/replay.py
python -B checks/draw.py
python -B -c "from pathlib import Path; Path('work').mkdir(exist_ok=True)"
tectonic --only-cached --keep-logs --outdir work paper/article.tex
python -B checks/paper_check.py work/article.pdf
```

[design.py](../checks/design.py) 把有理参数实例化为原始表、两次温度及单份接线和几何。[draw.py](../checks/draw.py) 按原始杆表生成矢量图。无缓存的 TeX 环境需要先准备依赖。重新编译时 PDF 时间戳、字体子集和工具版本可能改变二进制散列。公开文件以本目录清单为准。书面证明、整系数证书和计算机重放各有范围，均不等同于全篇经证明助手核准。
