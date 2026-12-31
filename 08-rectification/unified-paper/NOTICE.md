# U1.1 · 版本、贡献与使用范围

英文题名为 *Sharp topology gains for thermal rectification with two conductivity laws*。U1.1 是独立重写的统一稿。研究、程序、排版和文字使用 AI 辅助。本包没有代填论文作者、单位或合作关系。维护者 [lzq49775-lgtm](https://github.com/lzq49775-lgtm) 标识既有公开研究记录的维护身份。引用请写明具体结论、对应旧版本及提交，保留作者和原始来源信息。

## 已有公开记录

本表依据 [v1.4.0 的公开记录](https://github.com/lzq49775-lgtm/theory-records/blob/72baeb98084f04a41f289d63fdb94929bc20a517/PRIORITY.md) 和各版本的发布记录。UTC 时间区分本仓库相应增量最早推送记录与版本 Release。它们不证明世界范围优先权、正式审稿日或录用日。

|版本与第 08 章贡献|本仓库早期披露|固定版本|
|---|---|---|
|v1.0.0　原模型、普适上界、偶数锐性、小型设计|[首版](https://github.com/lzq49775-lgtm/theory-records/releases/tag/v1.0.0)，2026-12-27|原文与算例按下行基线复核|
|v1.1.0　三温区补充和有限化|[三带单独提交](https://github.com/lzq49775-lgtm/theory-records/commit/f33a9a7eb1a8be49af07721ebd04984dbf2f514c)，2026-12-27|[583dacc6e8848dacb10fdeb5f1a47c3d7dd364b9](https://github.com/lzq49775-lgtm/theory-records/tree/583dacc6e8848dacb10fdeb5f1a47c3d7dd364b9/08-rectification)|
|v1.2.0　三材料的一般奇数书面下界|[2026-12-31 05:40:17](https://github.com/lzq49775-lgtm/theory-records/commit/f5a341fdc660dce70e474655ed535d8ec97fbd1c)|[82b39240521d205ebbff53000c3c5897f2cd084a](https://github.com/lzq49775-lgtm/theory-records/tree/82b39240521d205ebbff53000c3c5897f2cd084a/08-rectification/odd-bands)，[05:44:21](https://github.com/lzq49775-lgtm/theory-records/releases/tag/v1.2.0)|
|v1.3.0　r4，奇数三材料形式化、固定表间隙、停树修订|[2026-12-31 06:22:08](https://github.com/lzq49775-lgtm/theory-records/commit/db8201dc87aac2c518545f5e831ede5e8875c263)|[347499b15b14dd1dad15261b35f61180f64f5195](https://github.com/lzq49775-lgtm/theory-records/tree/347499b15b14dd1dad15261b35f61180f64f5195/08-rectification/odd-bands)，[06:25:50](https://github.com/lzq49775-lgtm/theory-records/releases/tag/v1.3.0)|
|v1.4.0　TM1，两材料最少性、奇数两材料形式化、统一构造及分母|[2026-12-31 06:46:12](https://github.com/lzq49775-lgtm/theory-records/commit/e481991118d9a7004c6a5c332fb637033c42583b)|[72baeb98084f04a41f289d63fdb94929bc20a517](https://github.com/lzq49775-lgtm/theory-records/tree/72baeb98084f04a41f289d63fdb94929bc20a517/08-rectification/two-materials)，[06:50:44](https://github.com/lzq49775-lgtm/theory-records/releases/tag/v1.4.0)|

U1 的增量是统一写作、独立绘图、八杆设计并联漏热阈值和首次触壁计数校核。U1.1 澄清上确界、共同参数和适用范围，增加单步停树后首个直连旁路的不可行性证明与独立检查。U1.1 不为上述旧成果重新设定首发时间。一般上界、偶数结论及三带结果沿用时，应将 v1.1.0 主稿、三带补充及后续定理合读。旧稿中特定三行表族的二倍结果有单独的量词。

## 权利范围

原作和第三方材料按其原有权利与条款使用。参见[基线权利](https://github.com/lzq49775-lgtm/theory-records/blob/583dacc6e8848dacb10fdeb5f1a47c3d7dd364b9/RIGHTS.md)、[r4 逐项范围](https://github.com/lzq49775-lgtm/theory-records/blob/347499b15b14dd1dad15261b35f61180f64f5195/RIGHTS.md)、[TM1 逐项范围](https://github.com/lzq49775-lgtm/theory-records/blob/72baeb98084f04a41f289d63fdb94929bc20a517/RIGHTS.md)。r4 与 TM1 的开放原创部分依各自声明，文字与图表为 CC BY 4.0，程序与 Lean 代码为 BSD-3-Clause。统一稿更换了叙事、版式和符号体系，重新计算和绘制图表。八杆例的事实输入来源为[原固定算例](https://github.com/lzq49775-lgtm/theory-records/blob/583dacc6e8848dacb10fdeb5f1a47c3d7dd364b9/08-rectification/core/paper/fixed.tex)。不附旧稿、既有代码、文献 PDF 或原图。

仅 U1.1 新增且有权授权的原创部分，建议 `checks/*.py` 用 [BSD-3-Clause](https://spdx.org/licenses/BSD-3-Clause.html)，`paper/*` 原创表达及自制图、说明与核验文字用 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)。由有权发布者确认适用文件、权利人、署名与许可文本。数学事实、数值、摘要散列、既有内容、第三方依赖及嵌入字体不因本说明取得新许可。
