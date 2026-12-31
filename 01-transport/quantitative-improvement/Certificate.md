# Parameter certificate and dependency matrix

The model and theorem are given on page 1 of [the manuscript](paper/PFCTS-S5.pdf). Equation numbers below refer to that PDF. All quantities in the certificate are rational. There is no search over a numerical tolerance.

## What limits the gain

Let \(b\) denote the tree marginal multiplier, \(q\) the root divisor, \(\kappa\) the coefficient on the pair alternative in the mixed objective, and \(\lambda\) its additive allowance per unit of row price. Combining the three bounds as in §12 gives a coefficient on \(V\) of

\[
 \Gamma=\frac{2}{3}\left(\frac{\kappa b}{q}-\lambda\right).
\]

The two treatments of marked labels determine feasible values of \(\kappa,\lambda\). For each run the copy mass is charged only for labels with \(x_e<4\delta_i\). If a small copy is not reserved, its unit price is \(w_e\). If it is allowed to cancel a main, the expected loss per unit of copy mass is at most the column quantile \(p_j\). This allows the lesser of the two prices to appear in the sum on the support. The Hall assignment can therefore use both types of vertices. Replacing the lesser price by the row price alone would invalidate the column charge. The bound depends on the **square** of the insertion rate.

| Term | Exact choice or bound | Reason |
|---|---|---|
| Quantile \(c_0\) | \(31/32\) | At most this much incident main mass has price strictly above the threshold |
| Marked row price floor, runs 1 and 2 | \(2^{-10},1\) times first price | Replace the cheap-second class in run 2 |
| Copy rates \(\delta_1,\delta_2\) | \(2^{-17},2^{-10}\) | Both satisfy \(3\delta_i\le (1-c_0)/2\) |
| Heavy copy threshold | \(4\delta_i\) | \(x/2-2\delta_i(1-x)\ge\delta_i x\) on that interval |
| Run penalties \(D_i\) | \(4\delta_i^2(1/\beta_i+2/c_0)\) | Exact deletion price and support assignment |
| Run weights | \(63/64,1/64\) | Two separate algorithms on the same fractional input |
| Mixed coefficient \(\kappa\) | \(63/2^{23}\) | First coefficient exactly \(\kappa\), second \(9344\kappa/9207\) |
| Mixed penalty \(\lambda_0\) | \(15/2^{25}\) | Weighted run cost is \(55631\lambda_0/59520\) |
| Extra slots | \(ru\) | Weighted coefficient \(16447/274877906944<1\) |
| Tree credit | \(q=3,\ b=1/4\) | Negative profits cover the fourth cell. A 21-clique would need 63 row incidences divisible by five |
| Block coefficient | \(\kappa/18-2\lambda_0/3=2^{-23}\) | Surpluses on \(R,T,E,L_0\) are nonnegative |

The following comparisons hold with the new mixed parameters fixed. A negative value means that particular combination of bounds does not certify a positive gain, with no general impossibility implication.

| Root divisor | Tree marginal | Block gain in units of \(2^{-23}\) |
|---|---|---|
| 4 | \(1/20\) | \(-79/40\) |
| 3 | \(1/20\) | \(-9/5\) |
| 4 | \(1/4\) | \(1/8\) |
| 3 | \(1/4\) | 1 |

The previous factor of one half on mixed main marginals remains unchanged. The four even-parity triples show why one cannot increase that common multiplier for every mixed fractional matching. The new gain is obtained by changing what happens to a conflict with a small additional pair.

## Arithmetic and operational ordering

1. In a large block enumerate the quota guesses and the three packing families. Solve the maximum-test programs with the rational routine in §13. Use the same mixed solution twice.
2. For each preparation compress once with unit incidence bounds, keeping profit and at most two signed data per tier. The support assignment is only needed in the proof. Compute the quantile **after compression but before any early deletions**.
3. Determine the early deletions and main law. On surviving marks drop the specified small copies. All vacancy tests use the original main outcomes. Only after all copy choices do we cancel hit mains.
4. Evaluate each main's probability of selection and cancellation as one joint event. Reduce its working mass by this probability and pay the quota increment of Lemma 2. Keep early deletion masses in the adjusted vector. Recompute the recovery statistics using the adjusted quotas and this vector.
5. Freeze the output rules. Transfer probabilities within colors so the expected statistics of the **post-cancellation outputs** are preserved. Individual main and cancellation probabilities can change. Use original early losses and final discarded output probabilities in one common error vector. There is no second charge for cancellations.
6. Complete the fixed matching by sweeping balances sorted after the preallocations. Cost every candidate by true positive cells. Compare only candidates constructed from the same entry balances. Pass only the selected balances between blocks.

The order of steps 3–5 is necessary for the proof. Specifically, using the original marginals to charge the very last unresolved outputs is unjustified.

## Global error budget

Write \(h=1/H,\ H=2^{29},\ \rho=1+h,\ K=H^2,\ W=\rho^{2K}\). The large-block estimate uses \(r=2K+1,\ d=\lceil4096HW\rceil,\ J=(100d)^{100d^2},\ \alpha=20n_B/d+(7+J^3)r\). The checks do not construct these last huge powers.

- The number of reinsertion layers is at most \(65d^2\). The copy and final cancellation layers add at most \(2d+1\). The chosen \(J\) dominates the number of input and output paths with branching at most \(10d\), including core inputs.
- The mass bound in both ranks and for pairs is at most \(4N/d+3r+rJ^3\), where \(N\le5n_B+r\). This implies \(\alpha\). Signed recovery costs \(6\alpha u\), including both quota and fee errors.
- In a large block the extra slots and rounding cost at most \((120/4096+6/1000)G/H\), since \(43+6J^3\le6(J^3+10)\). The witness grid and fractional optimization add at most \(3G/H^2\). The total is below \(G/H\).
- The exact local branch has no such losses. If \(Q_*>G\), using the fallback alone costs at most \(G/H\) over the desired comparison. These branches are alternatives.
- After averaging histories, with \(\xi=\rho/H\), the factor is \(B=(4/3-\Gamma)\rho+2\xi+(1+\rho+\xi)/H\). Thus
\[
 10^{-7} < 4/3-B = \frac{50728546299338031101}{464227514732017603087171584}
 < 1.09276\times 10^{-7}.
\]

The gain is fixed. The new \(H\) is smaller than the previous \(2^{172}\) by a factor \(2^{143}\). This changes the scale of the precision constants without eliminating the exponential dependence on \(H\). Only exact charges, inequalities, small laws and individual examples are evaluated. There is no benchmark of the full algorithm at these parameters.

## Proof dependencies and replay boundary

| Dependency | Where established | Executable evidence | Remaining paper argument |
|---|---|---|---|
| History, empty subset and reference families | §§2–6 | reference.py enumerates histories, recomputes \(T\), checks all knots and one alternative tree flow when found | Construction for arbitrary input sizes and rational margins |
| Fourth cell and rank-five shape | §§3–4 | Priced.fourCells, treeCredit and coreExclusions, reference.py | Parent assignment and stop rules |
| Signed deletion, support and quantile | §§7–8 | deletionCut, deletionPrice, quantileTotal, smallCharge | Convex compression, rank restriction and application of Hall's theorem |
| Delayed cancellation | §§9–9.1 | heavyAvailability, lightAvailability, doubleHit, twoRuns and law.py | Construction for all supports and charging over every event |
| Local main laws | §§10–10.1 | cores.py checks regular systems and an unrestricted 21-clique control | Peeling, components, induction and Brooks' theorem |
| Fixing and quota recovery | §§10.2–11 | law.py transfers probabilities exactly on two small product laws | General dependency bound, simultaneous statistics and actual sweep |
| Block and global cost | §§12–12.1 | weighted, block, finalMargin and parameters.py on all 15 linear coordinates | Grid witness, common history and shift counting |
| Strong polynomial arithmetic and bit lengths | §§13–13.1 | The small law records denominator sizes, for illustration only | Whole algorithm and intermediate length bounds |

The scripts are independent of earlier software. The small law uses five aggregate output counts, with 24 groups per rate and a conservative unresolved-output bound of 125. It checks the zero-cut case. It does not instantiate the theorem's \(r,\alpha\) or certify every possible recovery cut. The 21-clique negative control deliberately drops the three-row, two-column restriction. Its fractional mass rules out the one-quarter guarantee on arbitrary rank-five systems. It gives no hardness conclusion for transportation.
