# Reproducing the thermal rectification bounds

The [research manuscript](output/pdf/thermal-rectification.pdf) gives the definitions, proofs and two fixed benchmarks. Commands below start in the unzipped `DiodeBounds` directory. Use new file names for exports. The reference machine used 64-bit Windows and CPython 3.13.5.

## Quick checks

```sh
python -S -B tools/integrity.py
python -S -B check.py
```

The first command checks the contents against `SHA256SUMS.txt`, the separate list of Lean source hashes and the recorded replay log. Files added by a reader do not enter the manifest. This checks for accidental changes. It does not authenticate the archive or replace a proof replay.

The second command only needs Python 3.10 or later. It starts separate interpreters with third-party packages disabled. It uses a writable `tmp/` directory for regenerated sources. Run without `--record` to preserve the distributed logs. The last line should be `PASS all exact Python checks. Run replay.py separately for Lean.`

| Check | Entrypoint | Reference log |
| --- | --- | --- |
| Integer inequalities on each fixed certificate | `python verify.py` | [checks](evidence/checks.txt) |
| Reconstruct currents from 425 coordinate pairs per design | `python rebuild.py` | [rebuild](evidence/rebuild.txt) |
| Compare earlier designs and literature bounds | `python tools/compare.py` | [compare](evidence/compare.txt) |
| Check integrated errors and the six-rod bridge | `python robust.py` | [robust](evidence/robust.txt) |
| Reproduce six data-heavy Lean modules byte for byte | `python tools/regenerate.py` | [regenerate](evidence/regenerate.txt) |
| Tests including deliberately invalid data | `python -m unittest -v test_certificates test_designs` | [44 tests](evidence/tests.txt) |

The two enclosures are strict on the left. Each strict inequality uses an actual feasible network above the printed threshold. The right endpoint is a rational upper bound over all finite wirings, including networks of unbounded size. The two values of `S` are attained series optima.

| Case | Breaks | S | Lower threshold | Upper certificate | Local matrix checks |
| --- | --- | --- | --- | --- | --- |
| `critical` | `0,16,17,21` | `4` | `22530987/5000000` | `1128079/250000` | 167,094 |
| `equal` | `0,1,2,3` | `43/22` | `19608977/10000000` | `306441/156250` | 144,990 |

For both cases the conductivity rows are `(1,1,1)`, `(1,64,1)` and `(1,64,64)`. Use [Lv, preprint v1, Appendix C](https://doi.org/10.21203/rs.3.rs-11058050/v1) for the earlier continuum certificates and the two-temperature matrix test. Section 22 gives the weak-form argument for transferring the new upper certificates to the continuum setting. Sections 23 and 24 address the opposite direction by a limit of thin three-dimensional conductors. These continuum arguments are written mathematics.

## Structural results and designs

Run the following as independent examples. Quoted fractions in outputs are exact.

```sh
python series.py examples/critical.json
python series.py examples/alternating.json --output optimal.json
python series.py examples/alternating.json --check optimal.json
python cascade.py --n 3 --t 10000 --output six-band.json
python cascade.py --check six-band.json
python budget.py --n 3 --R 8/3 --c 3/2 --rods 5
python short.py --n 4 --rods 5 --output plateau.json
python short.py --check plateau.json
python curve.py --n 4 --curve
python curve.py --n 4 --rods 5 --smooth --output smooth-five.json
python curve.py --check smooth-five.json
```

- `series.py` accepts positive band widths and a dictionary of rows. See [an example](examples/alternating.json). Use integers, quoted fractions or quoted decimals. Its path is computed by exact rational shooting, with at most `2m−1` trial paths. Consecutive segments can share a material when their maximising sets intersect. A dynamic program checks the resulting minimum rod count. The `network_upper` output is the strip bound for general wiring. For a fixed table a different upper certificate can be tighter.
- `cascade.py` uses `2n` bands, `t ≥ 16` and `g=t^6`. At `n=3, t=10000` the gain over the SP optimum is about 4.98266. The contrast of each material across the interval is `t^13` in this example. An unrestricted contrast is central to this limiting construction.
- `budget.py` uses the alternating family of Theorem 4, with outer band widths normalised to 1. The five-rod cap in Figure 3 is `128/53`. `short.py` specialises to the different parameters of Theorem 5. It accepts `n ≤ 2 floor(p/2) ≤ 2n`. The field `missing` is the number of rods omitted by the explicit chain from a full `2n`. Its `global_cap` uses the allowed budget `p` even if the chain leaves one slot unused.
- `curve.py` implements two instances of Theorem 6. Both have a unit-conductivity common band of width `23n`. The outer bands have width 3 in the step example and width 1 in the continuously differentiable example. In both, the low and high integrals on every outer band are 1 and 9. The program constructs a series optimum, verifies both currents and checks the bound by optimising the material counts. The general inequality over graphs is proved in Lean. For `n=4, p=5` the optimum is `7/6` in both examples. With `--table` the step example can also be passed to `series.py`.

The [series](evidence/series.txt), [cascade](evidence/cascade.txt), [budget](evidence/budget.txt), [plateau](evidence/short.txt), [step](evidence/curve.txt) and [smooth](evidence/smooth-curve.txt) logs contain the individual commands.

### Two custom rows with unequal widths

[profiles/linear.json](profiles/linear.json) gives piecewise linear conductivities on a shared grid. With `interpolation` set to `linear` each row gives values at grid nodes, so there is one more value than there are small intervals. With `step` there is one value per small interval. The optional cumulative cell counts `ends` group the intervals into the common band and successive outer bands. Both rows must be positive. On each outer band one row is everywhere at least the other. The smaller label must alternate, with the same two integrals on every outer band. The test checks the ordering at both ends of every linear piece and integrates the trapezoids exactly.

```sh
python integrals.py profiles/linear.json --curve
python integrals.py profiles/linear.json --rods 3 --output linear-chain.json
python integrals.py profiles/linear.json --check linear-chain.json
```

The common conductivity in this example is 2, and the widths are 24, 1, 2 and 3. The common integral is 48 and the two outer integrals are 4 and 8. Dividing all conductivities by 2 recovers the normalisation of Theorem 6. The program returns multipliers in the input units. The exact optima with three and six rods are `16/15` and `6/5`. See the [reference calculation](evidence/profiles.txt). Failure of the sufficient width test leaves this problem undecided. The Python recogniser and the conversion to the theorem's integrated hypotheses are separate from the Lean proof.

## Lean 4 replay

Use Lean 4.19.0 and the pinned mathlib v4.19.0 revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`. With Elan and Git available, run the following from the project directory. The first command obtains dependencies and cached mathlib objects. It requires network access on a fresh machine.

```sh
lake exe cache get
python replay.py
```

An existing compatible cache can be used offline with `python replay.py --lean "/path/to/lean" --packages "/path/to/.lake/packages"`. The full run in [evidence/full.txt](evidence/full.txt) used this route. It builds each project source in a new directory under `tmp/`, with one Lean invocation per module and one worker per invocation. It writes a separate transcript and compiled object for every module. The reference run took 2,093.5 seconds after installing the dependencies. The two cubic files took 525.8 and 615.6 seconds. A single Lean process used over 6 GB of resident memory during this run. Times and memory use can vary.

The two shorter selections are independent alternatives to a full replay.

| Command | Scope |
| --- | --- |
| `python replay.py --core` | 84 modules through `Sharp`, including the count proofs, smooth laws, uncertainty comparison and two structural audits |
| `python replay.py --benchmarks` | 71 modules including both large data sets and the main audit |
| `python replay.py` | All 107 modules and all three audits |

See [SizeAudit.lean](SizeAudit.lean), [CurveAudit.lean](CurveAudit.lean) and [Audit.lean](Audit.lean) for the 114 distinct audited declarations. All 107 modules passed the reference run. The script compares the printed dependency lists with the requested names and permits only `propext`, `Classical.choice` and `Quot.sound`. It rejects `sorry`, `admit`, `native_decide`, `axiom` and `unsafe` in project Lean files. [evidence/source-sha256.txt](evidence/source-sha256.txt) records the exact input files. The [verification map](README.md) and Section 25 of the manuscript give the main theorem names.

The theorems are formulated for admissible states. [NetworkLimit.lean](NetworkLimit.lean) and [Medium.lean](Medium.lean) define the two terminal traces, temperature ranges, shared positive rod multipliers and the two balance identities on a finite list of rods. General graph existence and uniqueness are argued in Section 1. [Sharp.lean](Sharp.lean) quantifies over every table with the prescribed even band count and gives a separate construction for every positive tolerance. [AllBudgets.lean](AllBudgets.lean) uses the integrated hypotheses of [Alternating.lean](Alternating.lean). [Conductivity.lean](Conductivity.lean) checks differentiability and conductivity bounds for the explicit smooth example. In Section 21 the passage from pointwise errors to errors in primitive increments is an analytical step outside the formal comparison.

## Numeric certificates and their origin

Files in `data/` are sufficient to verify the two enclosures. The independent rational comparison also uses `comparison/`, which holds intermediate designs from this project. The old project caps and the literature bounds have different origins.

1. Each `*_design.csv` gives zero-based row and column followed by `100000 X` and `100000 s` in the coordinates of Section 19. The recurrence reconstructs 428 nodes and 852 rods. All currents are rescaled together to integers. In `*_ladder.json`, node temperatures have denominator `temp_scale`. Each edge lists its two node indices, material label and signed currents `f_e,r_e`. The checker recovers one positive multiplier satisfying both Fourier equations, verifies connectivity and checks balance at every node.
2. Each `*_upper.json` records integer vertices divided by `scale`, oriented triangular faces, degree and pairs of integer Bernstein controls. A single common rescaling of the controls cancels in the terminal ratio. The vertex controls come first. Further controls are indexed by the first occurrence of their barycentric keys in face order. `verify.controls` implements that convention. Every face must lie within one conductivity cell. The verifier checks the exterior, orientation, area, cancellation of interior edges, continuity of the trace and six derivative matrices for each of three materials per face. The main proof uses integer tests for the signs of the diagonal entries and determinant. The linear and grid certificates in the same directory provide weaker independent bounds.
3. The Python recheck uses an oriented mesh. The Lean proof establishes coverage by a sweep with common traces on the added faces and lifts Bernstein inequalities to all secants. Its final declarations are in [Results.lean](Results.lean). The proof does not invoke an optimiser.

To reproduce just the final shift and integer rounding of the upper controls, use the two stored reruns. The shift is parallel to the identity on the temperature plane. All output matrices are tested again.

```sh
python tools/search/recenter.py comparison/critical_rerun.json 4.512316 --output cap-c.json
python tools/search/recenter.py comparison/equal_rerun.json 1.9612224 --output cap-e.json
python verify.py cap-c.json cap-e.json
```

### Optional numerical discovery

The reference environment used NumPy 2.3.3, SciPy 1.17.1 and Clarabel 0.11.1 on Python 3.13.5. Use a separate environment for numerical exploration. These dependencies are unnecessary for either the integer verifier or Lean. The scripts limit the main numerical thread pools. Omit `--full` for smaller demonstrations.

```sh
python tools/search/lower.py --case critical --full --output new-c.csv
python tools/search/lower.py --case equal --full --output new-e.csv
python tools/search/upper.py --case critical --full --output raw-c.json
python tools/search/upper.py --case equal --full --output raw-e.json
```

The lower search starts with constrained optimisation, then interpolates and refines larger arrays. Accepted points are rounded to rational coordinates and reconstructed exactly. The upper search uses the supplied mesh geometry and solves for its controls afresh. The default intermediate caps are `4.51234` and `1.96123`. Floating-point iterates can differ by platform and a new rerun may fail an exact test. A solver objective alone never certifies the inequality. The files `evidence/*-search.txt` record the original searches. Run `python tools/compare.py` to check exact ordering and reproduce both final arrays from the supplied reruns.

## Typesetting

The two finished PDFs and all eight vector figures are included. The manuscript can be compiled directly from `paper/` with Tectonic. The figures and reading guide were made with ReportLab 5.2.0. The reference compiler was Tectonic 0.17.0. Rebuilding files may change their byte hashes. Use a working copy if retaining the reference manifest.

```sh
python paper/figures.py
python paper/structure.py
python paper/count.py
python paper/stair.py
python paper/profiles.py
python paper/brief.py
cd paper
tectonic --outdir ../output/pdf manuscript.tex
```

The last command produces `output/pdf/manuscript.pdf`, distributed here as `thermal-rectification.pdf`. The Chinese guide defaults to Microsoft YaHei on Windows. For other systems set `ZH_REGULAR` and `ZH_BOLD` to paths of appropriate embeddable CJK TrueType fonts. The archive contains no standalone fonts, third-party software packages or compiled Lean objects.

