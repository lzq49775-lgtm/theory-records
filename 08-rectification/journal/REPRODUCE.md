# Reproduction and proof index · J1.1

[Manuscript](paper/article.pdf) · [Editable TeX](paper/article.tex) · [Evidence scope](evidence/sources.md) · [Provenance](NOTICE.md)

All commands below are relative to the package root unless an external version is specified. Use Python with assertions enabled. The local numerical verifiers need Python 3.10 or newer and the standard library. Replays here used Python 3.13.5.

## 1. Read the finite certificates

```text
python -B -S checks/cases.py
python -B -S checks/transitions.py
python -B -S checks/crosscheck.py
```

The first two programs reconstruct the rational data in memory and compare with the supplied CSVs. To regenerate the files in a working copy, run these two in order with `--emit`. The third imports neither generator. It integrates by splitting at window centres and ends, sampling constant envelope values at interval midpoints. It uses explicit vertex walks for series reduction, compares path increments against each row and checks extrema by deviations from nominal flow. The optional argument `python -B -S checks/crosscheck.py FC1/data` also compares with the archived FC1 inputs and results. See [replay](evidence/checks.txt). The optional comparison was run. Replace `FC1` by the location of the published directory.

|File|Content and use|
|---|---|
|[cases](evidence/cases.csv)|Four inputs and derived parameters in Sections 4–5. Key `span` is nominal $\Gamma$. Define the rows by the two tables on p. 5. The two `errors` fields give step bounds for geometry, plateau, width percentages $(5,1,0)$ and $(5,1,1)$.|
|[states](evidence/states.csv), [rods](evidence/rods.csv)|34 vertices, 42 rods across four designs. Node names are case sensitive. `Pp`, for example, denotes the ordered pair P to p. The last two columns are signed according to Eq. (1). The same multiplier produces both.|
|[chains](evidence/chains.csv)|Maximizing step-law path, starting at $(0,L)$. Each row gives a segment's law, endpoint and multiplier. The segment currents are $(S,1)$. A tie in the central cell allows several chains for three bands. The drawing uses a symmetric representative.|
|[paths](evidence/paths.csv)|Fine-grid cell indices from zero, maximum quotient and end coordinates of each comparison segment. Start at $(0,L)$, end at $(L,v)$ with $v>0$. The coefficient is evaluated for the same row in numerator and denominator before maximizing.|
|[links](evidence/links.csv)|Nominal current and lower and upper integrals after chain reduction, for each bias and error choice. `gamma_pct` selects the row of the next file.|
|[transitions](evidence/transitions.csv)|Half-width, trial price, residual height, errors, two cut values with vertex sets, upper bound on the new series–parallel optimum and exact gain floor. A string such as `MOp` means the set containing M, O and p. It specifies a cut, not a walk.|

### What would invalidate a shortcut?

* For span 64, `s=4.97` reaches the lower boundary early. The reverse integration agrees. This only invalidates the trial certificate. A successful path uses `s=5`.
* Raising both plateau values by 1% and connecting them linearly over the middle third of a window gives positive deviations at both half-window offsets. Equation (10) separates the widening of the two envelopes from plateau errors.
* With no other errors a different legal transition gives the span-64 bilayer ratio $641095/128967>10255/2063$. Using the nominal $S$ as an upper bound then fails.
* Window overlap is rejected. Additional discarded estimates in `transitions.py` charge absolute errors on both sides of each jump and use every rod separately. They give weaker checks at spans 64 and 2000.
* The FC1 replay checks that strengthening a central path can lower $F$. U1.1 checks the failed one-step stopping rule. No script infers a continuum theorem from a finite sample.

## 2. Mathematical dependencies and recorded runs

Source directories below are in the public [theory-records repository](https://github.com/lzq49775-lgtm/theory-records). Obtain a separate clean tree or archive at each linked commit. The names in the first column are local placeholders for the exact directories linked, **except** BASE, which is the repository root. No nested copies are required in J1.1.

|Name|Pinned source and claim|
|---|---|
|BASE|[v1.1.0 root](https://github.com/lzq49775-lgtm/theory-records/tree/583dacc6e8848dacb10fdeb5f1a47c3d7dd364b9). [NetworkLimit](https://github.com/lzq49775-lgtm/theory-records/blob/583dacc6e8848dacb10fdeb5f1a47c3d7dd364b9/08-rectification/core/NetworkLimit.lean) and [Sharp](https://github.com/lzq49775-lgtm/theory-records/blob/583dacc6e8848dacb10fdeb5f1a47c3d7dd364b9/08-rectification/core/Sharp.lean) cover the band ceiling and original even sharpness. The [three-band record](https://github.com/lzq49775-lgtm/theory-records/tree/583dacc6e8848dacb10fdeb5f1a47c3d7dd364b9/08-rectification/three-bands) includes the conversion to finite physical networks.|
|R4|[v1.3.0 odd-bands](https://github.com/lzq49775-lgtm/theory-records/tree/347499b15b14dd1dad15261b35f61180f64f5195/08-rectification/odd-bands). `OddAudit` includes `Diode.Bands.Table.limit`, `Diode.Bands.sharp_even` and the three-law odd construction. `OddOverlap` certifies local estimates. The complete strip construction giving the fixed-table gap is the written argument on pp. 12–13.|
|TM1|[v1.4.0 two-materials](https://github.com/lzq49775-lgtm/theory-records/tree/72baeb98084f04a41f289d63fdb94929bc20a517/08-rectification/two-materials). `DualSharp` contains `Diode.Dual.witness` and `Diode.Dual.sharp` for odd $m=2n+1$, $n>0$, with unit bands, two rows of constant product, $1<S<1+\varepsilon$ and finite physical witnesses. `DualMinimum` proves one-law reciprocity. The explicit parameter bounds, both-parity construction as printed, stopping estimates and exact odd optimum here use the written proofs on pp. 14–17 and 22.|
|U11|[v1.5.0 unified-paper](https://github.com/lzq49775-lgtm/theory-records/tree/91940915ac8cdf5bd70bc0b935a6e1d21913baaf/08-rectification/unified-paper). Independent stopped-path counts, parameter checks and single-wall negative control.|
|FC1|[v1.7.0 finite-contrast](https://github.com/lzq49775-lgtm/theory-records/tree/02c11acc275466e8d134b2ad53d225d44ec67f2e/08-rectification/finite-contrast). Bridge families, original error bounds, degree and sign checks. The data in this package are freshly computed.|
|J1.1|Sections 5 and 8 and Appendix A.2. Chain intervals, full comparison under continuous transitions with simultaneous errors, uniform stability for a fixed table and smooth constant-product witnesses. Written proofs and exact numerical certificates where applicable. No new Lean assertion.|

### Independent upstream replay

Set `PKGS` to a prebuilt `.lake/packages` directory with [Mathlib v4.19.0](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b) and its dependencies, and `LEAN` to the [Lean 4.19.0](https://github.com/leanprover/lean4/releases/tag/v4.19.0) executable. Substitute paths for these uppercase placeholders, including BASE. The harnesses use fresh temporary outputs by default. Do not use `--dev` for this replay. If using Git, keep BASE at the specified revision with Chapter 08 clean. With archives, check all inputs using [module hashes](evidence/modules.tsv). The last command uses SymPy, tested with 1.14.0.

```text
python -B -S R4/lean/replay.py --base BASE --packages PKGS --lean LEAN
python -B -S TM1/lean/replay.py --base BASE --packages PKGS --lean LEAN
python -B -S TM1/checks/replay.py
python -B -S U11/checks/exact.py
python -B -S FC1/checks/replay.py
python -B -S FC1/checks/polynomial.py
python -B FC1/checks/eliminate.py
```

The two clean Lean runs checked 41 and 34 modules, respectively, with shared dependencies. The final audit modules reported 29 and 22 declarations, respectively, all using only `propext`, `Classical.choice` and `Quot.sound`. See [declarations](evidence/axioms.tsv) and [entry-point hashes and outcomes](evidence/programs.tsv). All 75 project module entries and all seven replay entry points were matched to the respective public Git blobs. The tables give repository paths, SHA-256 digests and Git identifiers. Some upstream source directories omit a local checksum list. The compiler, imported Mathlib cache and ordinary Lean foundations are trusted. These are reruns of the scoped results above.

TM1 rebuilt the 15,453-rod and 30,905-rod witnesses of Appendix B. U1.1 recovered 3,557 branching and 202 stopped states per tree, with residual sum about 0.02532128. The FC1 sign proofs used unreduced integer products and reduced rational functions independently. The comparison with the 98 plotted points in J1.1 is a separate check of Figure 2.

## 3. Rebuild the typeset material

In a disposable copy, run the following. The TeX command also works without regenerating the four vector PDFs. Tested with Matplotlib 3.10.6, PyMuPDF 1.28.0 and Tectonic 0.17.0 with a prepopulated bundle. The original build used TeX Gyre Termes X, Latin Modern, Computer Modern and DejaVu fonts. For the guide, set `JOURNAL_FONT` to the path of an installed regular Noto Sans SC TTF, or use the default Windows font by that name.

```text
python -B checks/figures.py
tectonic --only-cached --keep-logs --outdir paper paper/article.tex
python -B checks/guide.py
python -B checks/paper_check.py
```

Omit `--only-cached` if a fresh Tectonic installation needs its normal TeX bundle. The figure script puts local font caches in `work/mpl`. Timestamp and font subset identifiers may differ between builds. Compare page text and rendered pages. The structure checker verifies references, article dimensions, embedded fonts, the abstract, and all 16 lower bounds in the source table against the rational files and the Chinese guide. Its URI checks validate the PDF against the source, without contacting external sites.

