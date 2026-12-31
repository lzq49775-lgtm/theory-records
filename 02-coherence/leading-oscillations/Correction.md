# Correction to Section 4.4 of S3

S3.1 supersedes the S3 manuscript. The large-weight sentence in S3 omitted the factor $7/9$ when changing the coefficient of $\|K f\|$. The two displayed constants in the old prose and in the arithmetic certificate were different. Equation (26) directly controls $c_f+2 l_f/\sqrt{3}$, whose coefficient of $l_f$ exceeds $0.899$. That direct estimate alone does not give the claimed larger constant for $c_f+0.899 l_f$.

For $\gamma=999/1000$, $\rho\in[5/4,27/20]$ and $\max p_j\ge33/50$, put $\theta=(7/2)/(1+7/2)=7/9$. From (26), the positive trace, $\|G f\|\le 1/\sqrt3$ and $a_j\ge\gamma$,
\[
 c_f+0.899l_f\ge\theta(c_f+2l_f/\sqrt3)
 \ge \theta\gamma\sum_j p_j^2
 \ge (7/9)(999/1000)(33/50)^2
 =0.3384612>0.336\ge m_0(\rho).
\]
The first comparison uses $1\ge\theta$ and $0.899^2-4\theta^2/3=392843/243000000>0$. The strict margin at the worst endpoint is $6153/2500000$. At equality in the weight cutoff the same proof applies.

The retained script proof/tilt.py already checked the smaller sufficient constant. No change is made to the bound in Lemma 2, the theorem, the geometric and matrix certificates or the integer witness. The additional proof/coefficients.py checks both scalar branches independently. It uses the larger root of a quadratic for the reciprocal-trace threshold, an inverse hyperbolic tangent series for the logarithm, and a binomial bound for the exponential. All 100 closed intervals pass. The same affine floor $0.561-0.18\rho$ and coefficient $0.899$ enter the crossing estimate and both endpoint tests. The replay log includes the two positive-definiteness procedures and scalar diagnostics.

The correction is restricted to the original S3 result. It adds no state-count claim.