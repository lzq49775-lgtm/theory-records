# 学术贡献、署名与许可范围

**维护者**　[lzq49775-lgtm](https://github.com/lzq49775-lgtm) · [可机读引用](CITATION.cff) · [贡献及版本记录](PRIORITY.md) · [历史权利声明](https://github.com/lzq49775-lgtm/theory-records/blob/583dacc6e8848dacb10fdeb5f1a47c3d7dd364b9/RIGHTS.md)

© 2026 各相应权利人。维护者账号标识记录的整理与发布责任。论文作者、贡献分工、合作方及单位权益按实际贡献和适用约定确定。推导、实现、核验、检索和写作使用了 AI 辅助。新增研究稿未经外部同行评议。

## v1.2.0 新增开放许可的逐文件范围

下表仅涵盖相应权利人有权许可的新增原创部分。路径相对于仓库根目录。每行只适用所列许可，两个许可不能任选。路径未列出的既有文件、第三方引文和外部依赖不因本表获得新许可。

| 文件 | 许可 |
|---|---|
| [01-transport/joint-comparison/ledger.py](01-transport/joint-comparison/ledger.py) | [BSD-3-Clause](LICENSES/BSD-3-Clause.txt) |
| [01-transport/joint-comparison/proof/Transfer.lean](01-transport/joint-comparison/proof/Transfer.lean) | [BSD-3-Clause](LICENSES/BSD-3-Clause.txt) |
| [01-transport/joint-comparison/proof/check.py](01-transport/joint-comparison/proof/check.py) | [BSD-3-Clause](LICENSES/BSD-3-Clause.txt) |
| [08-rectification/odd-bands/checks/device.py](08-rectification/odd-bands/checks/device.py) | [BSD-3-Clause](LICENSES/BSD-3-Clause.txt) |
| [08-rectification/odd-bands/checks/replay.py](08-rectification/odd-bands/checks/replay.py) | [BSD-3-Clause](LICENSES/BSD-3-Clause.txt) |
| [02-coherence/ordered-determinant/determinant.py](02-coherence/ordered-determinant/determinant.py) | [BSD-3-Clause](LICENSES/BSD-3-Clause.txt) |
| [02-coherence/ordered-determinant/ordered.md](02-coherence/ordered-determinant/ordered.md) | [CC BY 4.0](LICENSES/CC-BY-4.0.txt) |
| [02-coherence/ordered-determinant/README.md](02-coherence/ordered-determinant/README.md) | [CC BY 4.0](LICENSES/CC-BY-4.0.txt) |
| [01-transport/joint-comparison/Transfer.md](01-transport/joint-comparison/Transfer.md) | [CC BY 4.0](LICENSES/CC-BY-4.0.txt) |
| [01-transport/joint-comparison/README.md](01-transport/joint-comparison/README.md) | [CC BY 4.0](LICENSES/CC-BY-4.0.txt) |
| [08-rectification/odd-bands/proof.md](08-rectification/odd-bands/proof.md) | [CC BY 4.0](LICENSES/CC-BY-4.0.txt) |
| [08-rectification/odd-bands/README.md](08-rectification/odd-bands/README.md) | [CC BY 4.0](LICENSES/CC-BY-4.0.txt) |

本次在根目录和第 01、02、08 章的索引、说明、权利与引用文件中新撰的说明文字亦采用 CC BY 4.0。以[上一版](https://github.com/lzq49775-lgtm/theory-records/tree/583dacc6e8848dacb10fdeb5f1a47c3d7dd364b9)为界，原有段落仍按原条款处理。许可正文和第三方内容按各自条款适用。哈希值、数学事实和思想本身不主张排他权。

- **程序和 Lean 源码**　[BSD-3-Clause 官方文本](https://opensource.org/license/bsd-3-clause)。源码再分发保留版权声明、三项条件和免责条款。二进制再分发在随附文档或其他材料中重现这些内容。未经事先书面许可，不得借权利人或贡献者名义为衍生产品背书或促销。
- **研究文字、自制表格和说明**　[CC BY 4.0 法律文本](https://creativecommons.org/licenses/by/4.0/legalcode.en)。分享时合理保留所提供的创作者和指定署名、版权、许可与免责信息，并在合理可行时保留材料链接。标明改动、保留已有改动说明并附许可链接或正文。不得施加妨碍许可权利行使的额外限制。许可含免责条款，详见第 5 节。署名可使用原题名、所列作者或贡献者、维护者 lzq49775-lgtm 及文件的永久链接。维护者署名不替代已知作者。

## 学术引用与先例

使用时建议注明版本、完整提交、具体定理或算例以及原始文献。该学术建议不增加许可条件。引用本次补充时可在以下记录后注明使用的章节与结果。引用发布包时另列[标签指向的版本提交](https://api.github.com/repos/lzq49775-lgtm/theory-records/git/ref/tags/v1.2.0)。

> lzq49775-lgtm (maintainer). *Theory records in thermal transport, stochastic thermodynamics and optimization*. [v1.2.0](https://github.com/lzq49775-lgtm/theory-records/releases/tag/v1.2.0), 2026. First public source for the three additions, [`f5a341fdc660dce70e474655ed535d8ec97fbd1c`](https://github.com/lzq49775-lgtm/theory-records/commit/f5a341fdc660dce70e474655ed535d8ec97fbd1c).

- [第 01 章《两类预留的联合费用不等式》](01-transport/joint-comparison/Transfer.md)请区分联合引理（1）、条件推论（2）以及具体 Lean 声明。分层、双截止等既有来源见[章内说明](01-transport/joint-comparison/)。
- [第 02 章有序行列式判据](02-coherence/ordered-determinant/)请注明十一态弱主导的假设、所用区间和旧版谱估计来源。
- [第 08 章《奇数温区的精确同表拓扑增益》](08-rectification/odd-bands/proof.md)请区分一般奇数的书面定理和五温区的有限算例，另引所用旧版上界、三温区证明和[章内先例](08-rectification/odd-bands/)。

本仓库的首次公开时间按具体增量记录。时间戳与开放许可均不能单独确立全球首创、专利优先权或最终权属，也不预示论文录用。

## 既有许可与来源

[首版](https://github.com/lzq49775-lgtm/theory-records/blob/v1.0.0/RIGHTS.md)和 [v1.1.0](https://github.com/lzq49775-lgtm/theory-records/blob/v1.1.0/RIGHTS.md)的权利边界保持原状。旧版未获另行许可的原创材料继续保留权利。除适用法律、平台条款和已有许可允许的使用外，需要授权的使用请联系相应权利人。

- [SantosWork 的 BSD-3-Clause 声明](04-memory/base/LICENSE.SantosWork)继续适用于沿用的 Rearrangement.lean、Response.lean 及其在合并源文件中的对应部分。Milnor 和 SantosWork 原仓库保持各自许可。
- 第 08 章旧基准与检验方法沿用 [C. Lv (2026), 附录 C](https://doi.org/10.21203/rs.3.rs-11058050/v1)，温度坐标经过重标度。上游材料保留 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)。新构造与核验另行给出。
- Python、Lean 和 Mathlib 作为外部依赖按其自身条款使用。此增量不附这些依赖或他人的论文。原作者与软件项目未因被引用而为本研究背书。

## English notice

Copyright © 2026 the respective rights holders. Only the original contributions identified above are offered under the indicated licenses. The six source files use BSD-3-Clause. The six documents and newly written explanatory passages in the release and chapter metadata use CC BY 4.0. Earlier material and third-party rights remain unchanged. See the linked license texts, including their disclaimers.

The maintainer is [lzq49775-lgtm](https://github.com/lzq49775-lgtm). Please credit actual authors and sources and identify the result, release and commit in scholarly citations. This request adds no license conditions. Public timestamps document disclosure in this repository. They do not establish worldwide priority. These AI-assisted research drafts have not undergone external peer review.
