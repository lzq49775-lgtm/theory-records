# An ordered determinant bound for slow directions

This note derives a necessary condition for weak dominance, using two scalar trace bounds from [the v1.1.0 record, Chapter 02](https://github.com/lzq49775-lgtm/theory-records/tree/583dacc6e8848dacb10fdeb5f1a47c3d7dd364b9/02-coherence). It neither assumes normality nor rules out an arbitrary eleven-state chain on its own.

Consider a real eleven-state irreducible row generator $Q$ with zero column sums and bidirectional support. Suppose that $-r+i\omega$ is an eigenvalue, $r,\omega>0$, $\rho=\omega/r\in[1,1.35]$, $Y=\sigma r/\omega^2\le1$, and every nonzero eigenvalue has real part at most $-r$. Here $\sigma=\sum_{i<j}(Q_{ij}-Q_{ji})\log(Q_{ij}/Q_{ji})/11$ with missing edges omitted and natural logarithms. On the orthogonal complement of constants let $A=-Q/r=B+K$, with $B=B^*>0$ and $K=-K^*$. For every complex unit vector $f$ there,
\[
 c+\frac{2}{\sqrt3}\|Kf\|>m,\qquad c=f^*Bf.
\]
The following inclusive ranges give valid choices. Use the better value at shared endpoints.

| $\rho$ | 1 | 1–1.05 | 1.05–1.10 | 1.10–1.15 | 1.15–1.20 | 1.20–1.23 | 1.23–1.25 | 1.25–1.26 | 1.26–1.27 | 1.27–1.28 | 1.28–1.29 | 1.29–1.35 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| $m$ | .404 | .396 | .387 | .375 | .364 | .359 | .356 | .354 | .353 | .351 | .349 | .336 |

**Inputs.** Write the Schur eigenvalues as $a_j+i b_j$ with $a_j\ge1$, repeated algebraically. Define $M=\operatorname{tr}(K^*B^{-1}K)$ and $\Delta=M-\sum b_j^2/a_j$. The inherited inequalities in Chapter 02, 核验/ElevenGap, Spectral §1 and Directions §1, imply
\[
 \Delta\le\tfrac23(8\rho^2+\min(8.5-12.95\rho,12.2-16.046\rho)).
\]
Both supporting inequalities hold for all the modes in this note. The scalar cap on an interval is obtained at the ends or the switching point. The rest of the argument applies to arbitrary matrices of order ten with these real-part and trace constraints.

**Determinant budget.** Work in an upper triangular unitary Schur basis, phases chosen so $f_j\ge0$. With $D=\operatorname{diag}(a_j)$, $W=\operatorname{diag}(|a_j+i b_j|^2/a_j)$, define $P=D^{-1/2}BD^{-1/2}$ and $R=W^{1/2}\operatorname{Re}(A^{-1})W^{1/2}$, where the real part denotes the Hermitian part. Both are positive definite with unit diagonal. The identity $\operatorname{Re}(A^{-1})=A^{-1}B A^{-*}$ gives $\det P=\det R$, $W^{1/2}R^{-1}W^{1/2}=B+K^*B^{-1}K$. Since $(R^{-1})_{jj}\ge1$ by Cauchy–Schwarz, $\operatorname{tr}R^{-1}-10\le\Delta$.

Take $1<t<10$ with $1/t+81/(10-t)>10+\Delta$ and put $s=(10-t)/9$. The maximum eigenvalue of $R$ is below $t$ by convexity of reciprocal. Then $\det P\ge t s^9=:D_0$. For completeness set $z=t/s$ and $h=(z-1-\log z)/(z+1/z-2)\in(0,1)$. On $(0,z]$ the function $\log x+h(1/x-1)+(h-1)(x-1)$ is nonnegative. It vanishes at 1 and $z$, its derivative vanishes at 1 and between 1 and $z$, and the derivative times $x^2$ is a downward quadratic. Sum the inequality over the eigenvalues divided by $s$ and compare with $t,s,\ldots,s$, using the equal traces and smaller reciprocal trace. This part follows the record's DominanceLower §4.

**Using all ordered sign changes.** Let $p_j=f_j^2$, $x_j=\sum_{i<j}p_i+p_j/2$, $G_{ij}=f_i f_j\operatorname{sgn}(j-i)$, and $v=Gf$. We have $v_i=(1-2x_i)f_i$ and $\|v\|^2=(1-\sum p_i^3)/3$ by midpoint integration. The diagonal of $GG^*$ is $p_i(1-p_i)$ and its off-diagonal entries are $f_i f_j(1-2|x_i-x_j|)$. Pairing opposite off-diagonal entries and using $K_{ij}=B_{ij}$ for $i<j$ gives the identity from ElevenGeneral, Spectral (2),
\[
 c-2\operatorname{Re}(v^*Kf)=\sum a_i p_i^2+\operatorname{tr}(B GG^*).
\]

Our step is to test the determinant against the entire matrix $I+u^2 D^{1/2}GG^*D^{1/2}$ for $u=7/2$. By the trace–determinant inequality for its congruence by $P^{1/2}$,
\[
 c+2\|Kf\|/\sqrt3\ \ge\ \sum p_i^2+\frac{10}{u^2}
 \left[\left(D_0\,\Phi^2\right)^{1/10}-1\right],
 \qquad
 \Phi=\tfrac12\left(\prod(1+up_i)+\prod(1-up_i)\right).
\]
Indeed $G^*D G\succeq G^*G$ and $\det(I+u^2G^*G)=\det(I+uG)^2=\Phi^2$. In the principal-minor expansion of $\det(I+uG)$, the unweighted sign matrix of any even size has determinant one. Its Pfaffian is one by first-row expansion and induction, whereas odd minors vanish. Zero weights are allowed.

**Scalar proof.** Write $a=1/10$, $H=1+ua$, $B_0=11/8$ and choose $1<b\le B_0$ with $b^{10}<D_0 H^{20}/4$. We claim the left side exceeds $a+10(b-1)/u^2$ whenever this target is at most .405. For $\max p_i> .64$ this follows directly from the ordered identity and $\sum p_i^2>.4096$. Otherwise write $q=\prod(1-up_i)/(1+up_i)$, meaning the product of the ten ratios. Apply $\exp x\ge1+x$ at $b$ to the tenth root. After subtracting the target and multiplying by $u^2$, a strict lower bound is
\[
 \sum_i F(p_i)+2b\log(1+q),\quad
 F(p)=u^2(p-a)^2+2b[\log((1+up)/H)-u(p-a)/H].
\]
Here $F(a)=F'(a)=0$, and $F''=2u^2(1-b/(1+up)^2)$ is increasing. Thus for $p\ge a$, $F(p)\ge(6/25)u^2(p-a)^2$. On $[0,a]$ the minimum lies at an endpoint and $F(0)>0$ using the upper alternating sum of degree 11 for $\log H$ and $b\le B_0$.

If $q<0$, either one or three $p_i$ exceed $1/u$. In the first case the large factor has magnitude below $2/5$ and the rest have product at most $\exp[-2u(1-.64)]<1/12$ by the log series. In the second, each large weight is at most $3/7$, so the three magnitudes are at most $1/5$ each. Hence $|q|<1/30$ and $\log(1+q)>-1/29$. Just one large weight pays for this deficit since $(6/25)u^2(1/u-a)^2>2B_0/29$. The case $q\ge0$ is immediate. This proves the assertion, with rational parameters checked by determinant.py.

**Diagnostic.** For the directed exterior example in ElevenGap, Directions §3, the normalized ring cut satisfies $c=C/\kappa$, $\|Kf\|=Cy/\sqrt{2\kappa}$ with $C=.79$, $\kappa=28/11$, $y=7/40$. Its left side is below .404. This rules out weak dominance by the new test even though the older scalar tests described there cannot do so. The coefficient of $\|Kf\|$ is larger than in Directions (1), so the two tests can be used together. Neither is uniformly stronger in that two-variable plane.
