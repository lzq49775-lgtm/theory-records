# Supplement S1. Binary records and reproducible bounds

This note specifies version 1 of the two PV temperature archive profiles. The excerpt covers the mathematical contract and the two record encodings. All integers are little-endian. Bit 0 is the least significant bit. Numbers below refer to the reported version, not a universal telemetry standard.

## Contract

* The input is one complete, screened block of 60 integer tenths of a degree Celsius. The single-record routines also accept 12 samples for five-minute data. All values must lie in [−300,1050]. Data at finer precision require the precision treatment in [Section 4.5](theory.md).
* Let $T$ be absolute temperature and $k=8.617333262145\times10^{-5}$ eV/K. The software function `h(t_C)` adds 273.15 internally. Mathematically $h(T)=(1/298.15-1/T)/k$. The returned rate $D(E)$ is the arithmetic average of $\exp(Eh)$ over the block. Multiply by the block duration in hours to obtain equivalent hours at 25 °C.
* Use $0.4\le E\le1.2$ eV. The archive supports a continuum of queries. Weighted sums require nonnegative weights. The record loses timing within a leaf and cannot replace the minute trajectory for new physical models. X retains all extrema, including across splits. D generally does not.
* The interval is conditional on intact bytes, the stated constants and properly screened inputs. There is no channel-code protection. Check file digests before reading. Encoders use round to nearest with even ties. Only the nearest-integer property is needed for the mathematical inequality.

## Shared interpolation

Set $K=\log D$, $\phi_j=K(E_j)/E_j$ and $R=\max h_i-\min h_i$. The origin is an additional exact interpolation point because $K(0)=0$. These defining node decimals are used by the code. Do not re-enter the rounded values from the paper or its CSV summaries.

| $m$ | Ordered positive nodes in eV | Product cap | Weight cap |
|---:|:---|---:|---:|
| 1 | 0.9941125496954283 | 0.247066 | 1.201 |
| 2 | 0.5569219381653056, 1.113843876330611 | 0.06649 | 1.572 |
| 3 | 0.48429582589031, 0.86595211079188, 1.15846453333376 | 0.011917 | 1.840 |

The first node approximates $2b(\sqrt{2}-1)$ for $b=1.2$. The second row is the pair $\lambda,2\lambda$ for $\lambda=b/(1+2/\sqrt{3})$ up to rounding. These choices balance the product at relevant extrema in their respective families. The three-node product has equal-magnitude alternating values to numerical precision at the endpoints and the inner critical points near 0.66556482 and 1.04060047 eV. No optimality claim is needed for the caps. The derivative bounds are valid between zero and the query interval as well.

At query time compute the following polynomials.

$$
c_j=E\prod_{\ell\ne j}\frac{E-E_\ell}{E_j-E_\ell},
\qquad \omega_m=E\prod_{j=1}^m(E-E_j).
$$

The sum of $c_j$ is $E$. For either profile let $s$ be a known upper bound for $R$. Use these derivative intervals, including the factorial required by the Lagrange remainder.

| Degree | Lower coefficient $C_-$ | Upper coefficient $C_+$ |
|---:|:---|:---|
| 1 | 0 | $s^2/8$ |
| 2 | $-s^3/(36\sqrt3)$ | $s^3/(36\sqrt3)$ |
| 3 | $-s^4/192$ | $s^4/288$ |

The minimum and maximum of the two products $\omega_m C_-$ and $\omega_m C_+$ are $\alpha,\beta$. Compute $\widehat P$ and the nonnegative quantisation allowance $\delta$ as specified below. Return $L=\exp(\widehat P-\delta+\alpha)$ and $U=\exp(\widehat P+\delta+\beta)$. The harmonic centre $2LU/(L+U)$ has relative error at most $(U-L)/(U+L)$, including both endpoints. When a split is present, combine the child intervals **before** forming the centre. Sum the final per-hour estimates to reproduce reported cumulative biases.

**Verification of continuous constants.** Write $E=0.4+0.8t$ with $0\le t\le1$. A polynomial $\sum_i a_i t^i$ of degree $d$ has Bernstein coefficients $b_j=\sum_{i=0}^j a_i {j\choose i}/{d\choose i}$. These bound its value by convexity. Subdivide each polynomial at 1/2 until all coefficients lie below the cap. Test both signs of the nodal polynomial and each signed sum of $c_j$. The largest such sum is $\sum_j|c_j|$. `src/test_theory.py` implements the 20 checks with exact fractions. This verification is independent of the 19-energy field replay. The real-arithmetic bound does not certify every hardware implementation of logarithms or exponentials. A $2\times10^{-11}$ engineering guard $g$ is included in the interpolation allowances.

## Profile X

Every node starts with a 24-bit unsigned word. The upper four bits are the tag. For tags 0–9, add 300 to the original integer extrema to obtain $0\le l\le u\le1350$. Encode the pair as $v=u(u+1)/2+l$ in the low 20 bits. There are 913,276 possible pairs. Recover $u=\lfloor(\sqrt{8v+1}-1)/2\rfloor$ and $l=v-u(u+1)/2$, then subtract 300 from each.

| Tag | $m$ | Bits per coordinate $p$ | Total bytes |
|---:|---:|---:|---:|
| 0 | 0 | 0 | 3 |
| 1 | 1 | 8 | 4 |
| 2 | 1 | 16 | 5 |
| 3 | 2 | 8 | 5 |
| 4 | 2 | 12 | 6 |
| 5 | 2 | 16 | 7 |
| 6 | 3 | 8 | 6 |
| 7 | 3 | 10 | 7 |
| 8 | 3 | 13 | 8 |
| 9 | 3 | 16 | 9 |
| 14 | raw | 16 per sample | $3+2n$ |
| 15 | split | children | 3 plus both children |

Tags 10–13 are invalid. The low 20 bits must be zero for tags 14 and 15. Raw samples are signed 16-bit tenths, in input order. A split is followed by the left half then the right half, with no separate length field. The count determines the allowed depth. A root with 60 entries may split to 30 and then 15. A 12-entry root cannot split.

For tag 0 use Eq. (3) of the manuscript and the two extremal means with multiplicities $1,n-1$ and $n-1,1$. A constant uses this tag. The selector tests $(n-2)\tanh(0.6R)/n+g$ against the tolerance.

For positive degrees set $s=R$, $a=\min h_i$, $M=2^p-1$. Store $q_j=\mathrm{round}(M(\phi_j-a)/R)$. Pack $\sum_{j=1}^m q_j 2^{p(j-1)}$ into the next $\lceil mp/8\rceil$ bytes. Unused high bits must be zero. Decode with

$$
\widehat P=Ea+\frac{R}{M}\sum_j c_j q_j,\qquad
\delta=g+\frac{R}{2M}\sum_j|c_j|.
$$

The selector requires $\tanh(\Omega_m(C_+-C_-)/2+A_mR/(2M)+g)\le\tau$. Among passing modes take the shortest, then the smallest bound, then the first in tag order. If none passes, use raw at the depth limit. Otherwise compare the complete split subtree to raw data and take raw on a tie. This is a local design, not an optimality claim over all possible encodings. At 1% the tested 60-sample payloads range from 3 to 58 bytes, with a structural maximum of 123. 

## Profile D

This fixed 1% profile uses a span class instead of the actual extrema. The first two bits store $m-1$ for $m=1,2,3$. The remaining selector value is the escape byte `03`, followed by an ordinary 1% X record for the entire hour. Any other first byte with low two bits 11 is reserved.

Use the first $r_m$ in (0.69, 1.85, 3.07) inverse eV for which $R\le r_m$. Let $u$ be the smallest member of 1, 2, 3, 4 satisfying $R\le S=u r_m/4$. Store $u-1$ in bits 2 and 3. Set $h_0=h(243.15)$ and $W=h(378.15)-h_0$, using absolute temperature in this expression. The first ordinate is stored in bits 4–15 as $q_1=\mathrm{round}(4095(\phi_1-h_0)/W)$.

Since $0\le\phi'(E)\le R^2/8$, define $\Delta_j=(E_j-E_1)S^2/8$ for $j>1$. Each further coordinate takes one byte $q_j=\mathrm{round}(255(\phi_j-\phi_1)/\Delta_j)$. In the order of the nodes, these occupy byte 2 or bytes 2 and 3, counted from zero. Set $s=S$ in the shared derivative interval. Use

$$
\widehat P=E(h_0+Wq_1/4095)+
\sum_{j>1} c_j \Delta_j q_j/255,
\qquad
\delta=g+EW/8190+\sum_{j>1}|c_j|\Delta_j/510.
$$

The sign of each coefficient matters for the estimate. The base quantisation error is common to every reconstructed ordinate, so its coefficient is $E$. `results/dose_proof.csv` reports rational upper bounds using $W<17.039$ and $\sqrt3>1.732$. These remain below 0.01 before taking tanh. The escaped X record has its own verified bound. The fallback uses a maximum of 124 bytes.
