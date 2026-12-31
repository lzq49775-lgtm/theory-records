# A deterministic approximation below four thirds for pure fixed-charge transportation with source fees

[English article](paper/PFCT-S.pdf) · [Editable Typst with inline figure](paper/main.typ) · [中文导读，一页](paper/guide-zh.pdf) · [导读源文](paper/guide-zh.typ) · [Rights and provenance](RIGHTS.md)

**J1.1 · Theorem 1.** On a complete bipartite graph let positive rational supplies and demands balance exactly. Shipments may split. A positive cell incurs a nonnegative rational fee determined by its source, with no variable costs. The deterministic algorithm constructs a feasible shipment of cost at most \((4/3-10^{-7})\,\mathrm{OPT}\). It uses strongly polynomially many arithmetic operations and polynomial bit cost at fixed parameters.

This single article contains all specialized proofs. It presents the quantitative theorem of [S5](https://github.com/lzq49775-lgtm/theory-records/tree/v1.8.0/01-transport/quantitative-improvement) with an explicit algorithm, additional proofs of intermediate steps, examples, and new executable checks. It makes no further reduction of the approximation factor. AI tools assisted with the work. The manuscript has not undergone peer review.

**Quota charges in §7 of this article and S5.** Lemma 2 gives a sufficient adjustment for pairs, mixed plans and their available projections. Under that rule, profit lost plus the increase in the quota budget is exactly the first tier price of the plan per unit deleted. Existing slack may permit a smaller adjustment. Tree plans can introduce a column at a later tier. Sections 10–11 handle their losses through the common vector \(\eta\).

## Reading the article

Start with the proof map on page 3 and Algorithm 1 on page 19. A single shift processes blocks in decreasing price order. All alternatives start at the same saved balances for that block. Only the cheapest actual table is committed. Reference quantities \(s^*,V,D,E,L_0,A,X,Z\) are never algorithm inputs. The block combines lower bounds on savings, without mixing shipments between histories.

| Pages | Dependency and conclusion | Accompanying evidence |
|---|---|---|
| 1–4 | Full model, scope, history invariant and target block inequality (5) | [Boundary cases](checks/boundaries.py) |
| 4–8 | Clip negative profits first. Group good repeats and truncate at external contacts. Check every subset at common residual capacities. | [Reference histories](checks/reference.py) |
| 8–10 | Maximum tests per coefficient, signed support compression, prescribed quota adjustment, two-sided assignment at a column quantile | [Charge tests](checks/charges.py), [arithmetic](checks/parameters.py) |
| 11–13 | Compute the union of hits on each selected main in (22), charge once, and make two preparations from the same fractional solution | [Product law](checks/law.py) |
| 13–16 | Local distributions, rank-five structure, inverse order of reinsertion, joint preservation of signed expectations in (28) | [Core tests](checks/cores.py) |
| 16–18 | Use the same loss vector in (35) and (36). The examples distinguish a zero knot, a positive knot and the price of a lost tree. | [Two hits](checks/hits.py), [recovery](checks/recover.py) |
| 19–21 | Exact and grid branches, algebra (39)–(43), shifting and final margin (47) | [Shifts and fee checks](checks/boundaries.py), [parameters](checks/parameters.py) |
| 21–24 | Rational fractional routine, deterministic construction, intermediate bit lengths, sensitivity and literature | [PDF checks for both documents](paper/build.py) |

The algorithm uses \(H=2^{29}\), \(K=H^2\), \(W=(1+1/H)^{2K}\), \(d=\lceil4096 HW\rceil\) and \(J=(100d)^{100d^2}\). Writing the reduced denominator of \(W\) alone would take 16,717,361,816,799,281,153 bits. The checks use exact symbolic relations for these constants. They do not solve full instances at that scale or establish a practical speed, a best possible ratio or a uniform degree for a variable-precision scheme.

## Offline replay

Run from this directory with Python 3.11 or later and assertions enabled. The first command needs only the Python standard library. The extra switches are independent.

~~~text
python -B replay.py
python -B replay.py --lean --paper --guide
~~~

The entry point verifies [SHA-256 digests](sha256.json) for all other distributed files, then verifies the eight Python check outputs against SHA-256 values in [replay.py](replay.py). The program prints the results to standard output. No earlier project directory or network service is read. Use the following optional dependencies.

* For [Priced.lean](proof/Priced.lean) use Lean 4.19.0 with matching compiled Mathlib. Put lean on PATH or set LEAN to its executable and LEAN_PATH to the absolute library directories of Mathlib and its dependencies using the platform path separator. A temporary source appends an axiom query for every declaration.
* For the article use Python typst 0.15.2 with its Typst 0.15.1 engine and PyMuPDF 1.28.0. The fonts used here are Libertinus Serif and Arial. The separate guide uses Microsoft YaHei and Libertinus Serif. Font versions may affect pagination and hashes. The checks enforce the expected page counts, source title and PDF metadata agreement, no author metadata, page geometry, external link counts and no compilation warnings. For byte-level comparison, compare the printed PDF digests with those in the manifest.
* To write fresh PDFs outside the package run the commands below. The distributed versions were rebuilt from an extracted archive in the same environment and compared byte for byte.

~~~text
python -B paper/build.py --output ../rebuilt
python -B paper/build.py --guide --output ../rebuilt
~~~

## What the evidence proves

The frozen S5 arithmetic, reference, core, product-law and Lean sources are reused. The first four Python tests examine exact finite interfaces. Randomized input generation in two scripts uses fixed seeds. In particular, a successful greedy coloring on the tested examples cannot establish a general coloring theorem. The core proof uses Brooks' theorem and bounded rational enumeration. The initial product-law test uses a zero cut with an illustrative loss allowance.

Four additional scripts exercise separate proof steps.

* **Recovery.** The example in §11.2 has two parallel labels, positive cuts at 6 and interpolation weights \(1/2,21/26\). The final unresolved mass is \(5/6\), compared with \(1/3\) initially. The reconstructed shipment costs 42. The script checks every cell and margin, then checks 207 variants with other scales or row splits. A separate four-tree example rejects replacing \(3\alpha\) by \(2\alpha\) in the recovery formula without further changes.
* **Joint events.** The §11.3 test enumerates every local outcome, including a simultaneous hit, at both insertion rates with fixed marks. It transfers probability between three categorical variables and checks both restored statistics with a single loss vector. Substitution of the pre-transfer loss fails. The marks and losses in these two local tests are prescribed, without claiming that the large-block algorithm would select them.
* **Quota charges.** A two-row tree has profit 4 and prepayment 2. Applying the simultaneous-start rule to it would give a charge of 6 instead of the first price 4. In the five-column example of §11.3 the script takes all hinge knots and the slope on the last ray to compute the least real quota in each tier. After cancellation the original quotas still suffice. If one starts at the least signed quotas before cancellation, the last tier instead needs the full increase \(h_f\). This last test concerns real quotas at fixed masses, without assuming the algorithm chose them on the grid.
* **Boundaries.** Scaled examples check the free tail, all-free inputs, exhausted and inherited partial columns. Small shifts test 192 cases. The quota calculations use the theorem value of \(H\). The substitution \(5/21\) in §14 is a sensitivity comparison only.

The 14 Lean statements verify the four-cell inequality, a conditional tree bound, clique arithmetic, scalar deletion and quantile bounds, availability inequalities, an overlap bound, the two-preparation algebra and the conditional block and final comparisons. They do not formalize the full algorithm. The history, shape enumeration, support reduction, Hall assignment, construction and fixing of probability laws, recovery of physical flow, shift argument and complexity proof require the mathematics in the article.

## External comparisons

[Liang et al., JCSS 162, 103830](https://doi.org/10.1016/j.jcss.2026.103830) pose a better-than-two question for PFCT-S and FCT-U in the Discussion. The article treats the balanced PFCT-S part. The uniform-fee problem, surplus supply, per-unit costs and relaxed demands have different guarantees or feasible sets. The continuity condition on the costs in [Wang, Theorem 1.3](https://arxiv.org/pdf/2612.12535#page=4) excludes the fixed charge at zero. [Corollary 6.2](https://arxiv.org/pdf/2612.12535#page=31) gives a gap for the uniform support objective. For the prior matching bounds see [Chan and Lau](https://cs.uwaterloo.ca/~lapchi/papers/hypergraph.pdf#page=6) and [Parekh and Pritchard](https://arxiv.org/pdf/1604.00322#page=2). The transport proof needs simultaneous signed statistics and joint cancellation prices. This comparison does not establish priority.
