# A uniform network above coherence 5/4

For a row generator with bidirectional support and uniform stationary law, define
\[
 \sigma=\frac1N\sum_{i<j:k_{ij}>0}(k_{ij}-k_{ji})\log(k_{ij}/k_{ji}),\qquad
 \rho=\omega/r,\quad Y=\sigma r/\omega^2
\]
for an eigenvalue $-r+i\omega$, $r,\omega>0$. The logarithm is natural.

**Claim.** There is a 22-state example with $\rho>5/4$, $Y<0.999106$, and the selected pair simple and strictly leading among all nonzero eigenvalues. This is an upper bound for the higher threshold. It does not improve the [19-state upper bound at threshold one](https://github.com/lzq49775-lgtm/theory-records/tree/583dacc6e8848dacb10fdeb5f1a47c3d7dd364b9/02-coherence/08_Dominance).

**Proof by integer certificate.** In net22.json each row of rates is $[i,j,k_{ij},k_{ji}]$ with zero-based states. Missing edges have both rates zero. Complete every diagonal by zero row sum. The checker verifies both rates positive on each listed edge, no duplicate, connectivity and vanishing column sums. Thus irreducibility and stationarity hold. For $x=|a-b|/(a+b)$, the absolute log ratio is $2\operatorname{atanh}x$. The first 33 terms through degree 65 give a lower bound for the inverse hyperbolic tangent, with remainder at most $x^{67}/(67(1-x^2))$ by a geometric series.

From the traces of the first 22 powers Newton's identities give the monic characteristic polynomial. Remove its simple zero root and write the result as $P(X)=\sum_{k=0}^{21}p_k X^k$. In the centers list interpret $[x,y]$ as $z=x+iy$ in Gaussian integers. Put $D=10^6$, $d=1000$ and
\[
 A_j=\sum_{k\ge j}\binom{k}{j}p_k D^{21-k} z^{k-j}.
\]
These are the coefficients of $D^{21}P((z+X)/D)$. On $|X|=d$ the linear term dominates all the others because the checker verifies
\[
 d\max(|\Re A_1|,|\Im A_1|)>
 \sum_{j\ne1}d^j(|\Re A_j|+|\Im A_j|).
\]
Rouché's theorem gives one root counted with multiplicity in the open disk of center $z/D$ and radius $1/1000$. All 21 disks are pairwise disjoint and avoid zero. Thus the first two conjugate disks account for a simple pair and the others give a rigorous lower bound on every competing decay, including real roots. The checker compares rational interval endpoints and gives
\[
 1.25021957<\rho<1.25021993,\quad
 0.99910521<Y<0.99910564,\quad
 1.00018825<r_{\rm next}/r<1.00018858.
\]
All inputs and inequalities are finite integers or rationals. Run Python 3.10+ with python -B witness.py in this directory. No optimizer, special math package or tolerance is needed.

The construction was found by continuing a driven cycle with exterior paths under constraints on the characteristic determinant, then rounding rates with flow conservation restored along a spanning tree. Independent verification needs only the displayed data. The optimization was exploratory, with no inference of minimality. The normalization and question follow Newton, [Proposition 4](https://doi.org/10.5281/zenodo.25101246), with the higher coherence threshold stated here.