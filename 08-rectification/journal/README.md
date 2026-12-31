# Thermal rectification beyond series and parallel

**J1.1 · Research manuscript · AI-assisted · Not peer reviewed**

[英文论文，24 页](paper/article.pdf) · [一页中文导读](guide.pdf) · [英文摘要](abstract.md) · [TeX](paper/article.tex) · [图源](checks/figures.py) · [复现及 Lean 索引](REPRODUCE.md) · [一手文献对照](evidence/sources.md) · [披露与权利](NOTICE.md)

J1.1 是建议首先阅读的完整稿，整合 [U1.1](https://github.com/lzq49775-lgtm/theory-records/releases/tag/v1.5.0) 与 [FC1](https://github.com/lzq49775-lgtm/theory-records/releases/tag/v1.7.0)。保留这些先前版本及 r4、TM1 的披露和证明记录。J1.1 仅澄清 J1 摘要的过渡和误差条件、单窗宽度口径及光滑极限的适用范围。**相对 U1.1 与 FC1 的增量**是连续无过冲过渡与三类误差同时存在时的严格保证、扰动后全串并联上确界的控制、窄窗极限及两条光滑材料定律的推论。见第 8–11、18、21 页。论文和本包均不代表正式投稿或同行评议。

## 哪个量得到保证

固定材料库与端温，任意有限理想傅里叶杆网的整流比为 $\mathcal R$，串并联网络的最优值为 $S$。双方共用完整材料库，每个网络的正反向共用各自同一几何。定义 $g=\mathcal R/S$。**改变表或温宽后，分母也改变**。九杆、十二杆等数目只约束见证，不限制对手。

对 $m$ 个公共温区上的正阶梯表，先在同表内比较，再跨表取上确界，结果是不超过 $m$ 的最大奇数。$m\ge3$ 时每张正表均有严格间隙，趋近该值恰需两种材料。小型桥使用更多材料，目的是控制跨度。三带九杆族趋于 2，四带十二杆族趋于 3，两者的材料和几何代价见定理 2。固定图样不等于固定参数。

|温区、杆数|标称导热率跨度|标称 g 大于|仅连续过渡|仅参数误差|过渡与误差同时存在|联合情形实际导热率、几何跨度上限|
|---|---:|---:|---:|---:|---:|---|
|三带九杆|62|1.3291|1.260|1.025|1.006|小于 64、15|
|四带十二杆|2000|2.0276|1.684|1.341|1.153|小于 2048、24|

三列扰动数据均为新 $g$ 的严格下界。过渡半宽在标称温宽 $(1,c,1)$、$(1,c/2,c/2,1)$ 中分别为 $1/2000$、$1/5000$，窗口随温宽变形。各材料在各窗口内可任意连续连接两侧实际平台且不越出其值域。误差允许每根杆的截面积与长度之比独立变化 5% 以内，每个平台值与每个温宽各自独立变化 1% 以内。实际导热率可在窗口两侧同时高于标称值。正反向使用同一组实际参数。

图 1 的两个设计采用标称跨度 64 和 2048，不能直接沿用上表的误差后跨度限额。四例全表见定理 3 和 [exact certificates](evidence/transitions.csv)。光滑推论另行放开材料跨度与导热率斜率预算，结论跨不同库成立。没有给出某一对材料的无界性能。

## Reproduce

Run from this directory with Python 3.10 or newer, assertions enabled. These three commands use the standard library. They read or check the supplied rational data.

```text
python -B -S checks/cases.py
python -B -S checks/transitions.py
python -B -S checks/crosscheck.py
```

The [reproduction index](REPRODUCE.md) links the earlier public proofs, lists the seven upstream replays and gives the optional build commands. [Exact replay output](evidence/checks.txt) includes controls for a price that fails, same-sign material deviations and a continuous bilayer that beats the nominal benchmark.

## Scope

This is a steady, lossless rod model with ideal isothermal junctions. No fixed-span global optimum, minimum rod count, contact-resistance allowance, experimental performance or energy savings are claimed. The continuous results have written proofs. The Lean evidence concerns specified earlier results. The maintainer is identified for citation only.

