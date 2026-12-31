# Algorithm and verification map

The symbols refer to the accompanying supplement. The proof uses the same transportation model throughout. In particular the benchmark table is never supplied to the algorithm.

## Control flow

~~~text
sort and tier the positive rows
for every shift in Section 12
    initialize balances with the original demands
    for each block in order
        include a sorted sweep at cost G
        if the small-cost test of Section 11 holds
            project to the largest balances and find an exact forest
        else
            for each of the three plan families and each quota vector
                generate feasible labels and screen the maximum tests
                skip if a right side is negative
                compute an approximate packing by Section 13
                for pairs or trees
                    scale by 1 or 1/20 and compress as in Section 7
                for mixed plans
                    apply Lemma 3, updating quotas and tracking copies
                choose the L+1 recovery statistics at the current quotas
                build local laws, fix their inputs and delete unresolved outputs
                preallocate selected plans and sweep unreserved rows
                include the resulting feasible shipment as a candidate
        keep the least actual cost and transfer its balances
    sweep deferred free rows
return a least-cost completed shift
~~~

A quota is an auxiliary upper bound for a sorted prefix. Increasing one after deleting plan mass incurs a quantified charge. The final cost comparison always counts strictly positive cells with their true row fees. All ties can be resolved by the first label in a fixed order.

## Mixed preparation

1. Use the linear program with a maximum over the main plan, its projection and omission in each test. Projecting a two-row plan drops its second row and advances the deadline to that row. A one-row, one-column plan can be duplicated as a separate label.
2. For very little projected profit, keep half mass on mains alone. Otherwise split marks by whether the second row has at least a \(2^{-77}\) fraction of the first price. When cheap second rows carry the value, substitute those projections before choosing targets.
3. Classify targets at their one column using the starting fractional matching. Keep one class whose projected value is at least \(2^{-12} U\). Assign half mass to every main and an additional \(\delta\) fraction to these copies.
4. Preserve profit and two signed data per tier while reducing support. Light targets require descending price bands first. Close a column after its first surviving band. Reduce excess by deleting low-price mass, charge the quota changes and compress once more with ordinary unit incidence bounds. Use the reduced support even when only the copies of small labels are deleted.
5. Round the mains by the mixed law and insert projected copies after all mains. Endpoint vacancy uses the event that the associated main was chosen. It does not assume a product distribution on the endpoints. The local laws remain fixed functions when the independent input probabilities are changed.
6. Charge the original mass only on labels deleted before the probability transfers. After those transfers, discard every output still depending on an unresolved input and charge its final probability, bounded by one. Pass all tier statistics and the common cost statistic to the same fixing procedure.

## The three comparisons

Fix one shift, one entrance to a block and one reference table. The three fractional programs are separate. All three reference witnesses satisfy the same initial quota choice. Any single candidate completes its own remaining supply by a sweep, then only the cheapest candidate's balances are carried forward. Both taking the maximum credit and mixing the three lower bounds for that credit are operations on numbers.

The new proof determines the weights by requiring coefficients \(1/3\) on both \(A\) and \(X\), with total weight one. The credit test solves these equations independently. It then subtracts the original cost, quota and profit slacks from the desired block inequality. The result, in exact rational arithmetic, is

\[
 \frac{103}{15}\gamma V
 +\left(\frac13-\frac{7\kappa}{30}\right)R
 +\left(\frac13-\frac{\kappa}{10}\right)(E+L_0).
\]

This is the surplus over the stated **block** target. The theorem retains only the stated target before applying the shift and fee estimates. No additional gain from this surplus is used in the final comparison.

## Evidence map

| Paper step | Check supplied | Remaining mathematical argument |
|---|---|---|
| §§2–6 | reference.py recomputes deadline payments, assigns good repeats and checks the maximum inequalities for every knot | All rational margins, all sizes and the general classification proof |
| §7 | Gain.hingeSupport and Gain.allCuts cover a nonnegative hinge expansion at every cut. stress.py exhibits failure without the derivative | Construction of the expansion and the kernel steps |
| §8 | Gain.closure, Gain.repair and Gain.concentrate cover aggregate charges. stress.py forces load 11/8 and removes 3/4 total mass. deletions.py checks zero repair with a positive upper bound | Rank, Hall assignment and band induction |
| §9 | Gain.vacancy and Deletion.earlyLabel, twoLedgers, commonStatistic and budget. A five-cycle transfer raises a discarded marginal to 7/8 | Construction of core laws, bounded dependencies and simultaneous fixing |
| §10 | Gain.recover verifies the last signed inequality | Disjoint plan identities, the shared cut statistics and actual sweeps |
| §§11–12 | Gain.weighted, creditExpansion, netCredit, block and finalRatio. Deletion.numericalMargin verifies the strict interval. credit.py evaluates the linear identity on every basis vector | Quota witness, histories and averaging across shifts |
| §13 | Rational bounds in stress.py and deletions.py | Arithmetic count and full bit-length proof |

## Regression examples

In the five-cycle test, each edge represents a two-row, one-column plan on adjacent rows of a cycle with a private column. The incidence matrix restricted to the five unit row bounds has determinant 2. Every label has weight 1/2 and pre-transfer marginal 1/4. Across independent copies of the cycle, two first coin biases move to 7/8 and zero. Their weighted total with coefficients 2 and 5 remains 7/4. A discarded output can therefore cost more than the original main weight. The repeated-copy count uses exact multiplication, with each of the 32 local coin outcomes explicitly enumerated.

The former proof by cases is not needed in S4.1. Its large-profit implication requires \(2\kappa Y\ge(15-6\kappa)\gamma V\). With the actual constants \(2\kappa/100=(512/25)\gamma>15\gamma\). Deletion.largeY and fixedComparison check this separately. The script deletions.py changes the scalar \(\theta\) to \(1/512\) as a negative control, showing why a check against \(9\gamma\) alone would be insufficient. This altered value is never used for the theorem.

The four Python checks are independent of the earlier solver. They use exact arithmetic for every mathematical decision. They do not measure full algorithm performance or prove the optimality of the factor.
