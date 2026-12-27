# Bounds for retrospective Arrhenius exposure queries

Theoretical sections from the research manuscript. Numbering is retained for cross-reference. See [encoding details](packet.md).

## 2.1. One sensor and one hour

Let $T_i$ denote an absolute module temperature in kelvin, $T_0=298.15$ K and $k=8.617333262145\times10^{-5}$ eV K$^{-1}$. For a complete one-hour block of $n$ equally spaced readings, define

$$
h_i=\frac{1/T_0-1/T_i}{k}, \qquad D(E)=\frac{1}{n}\sum_{i=1}^n \exp(Eh_i). \qquad (1)
$$

Here $E$ is in eV, $h_i$ is in inverse eV and $D$ is dimensionless. Multiplying $D$ by one hour gives the exposure in equivalent hours at 25 °C. We use the discrete average in Eq. (1) as the reference throughout. A sensor-hour is one complete hour on one sensor. A sum over several sensors describes the retained observations and cannot be interpreted as the elapsed time of a single module.

The range $0.4\le E\le1.2$ eV and the 1% tolerance are design choices. The range spans lower and higher sensitivities around the example of 0.7 eV [5]. It is not an estimate of a material parameter, and processes outside the range require a new design. A different reference temperature simply multiplies all estimates and bounds at a given $E$ by the same positive factor.

For blocks indexed by $j$, we report signed cumulative bias $100(\sum_j\widehat D_j/\sum_j D_j-1)$ and per-block absolute error $100|\widehat D_j/D_j-1|$. Both use matched observations. A small signed bias may coexist with large errors on particular hours.

# 3. Why ordinary summaries can fail

## 3.1. Direction and concentration of the averaging error

For $f_E(T)=\exp[(E/k)(1/T_0-1/T)]$ and $q=E/k$, direct differentiation gives

$$
f_E''(T)=f_E(T)\frac{q(q-2T)}{T^4}>0. \qquad (2)
$$

The sign holds over the temperature and energy ranges considered here. Jensen's inequality then fixes the direction of the error from replacing temperatures by their arithmetic mean.

## 3.2. A constructive information limit

Bounds on expectations from limited moments and extremal equal-weight configurations have a substantial mathematical history [18,19]. Here it suffices to construct two specific histories. Use the same 30 equally spaced values from 20 to 50 °C in both, rounded to 0.1 °C. Append six copies of the five-value row A or B below, then sort each resulting 60-value series.

$$
A=(20,27.5,27.5,50,50),\quad B=(20,20,42.5,42.5,50).
$$

The two rows have equal sums and equal sums of squares. Both histories have minimum 20 °C, maximum 50 °C, mean 35 °C and population standard deviation 10.904 K. Neither changes by more than 1.1 K per minute. At 0.7 eV, their reference rates are 3.517651 and 3.412435. Any deterministic method using just the common count, extrema, mean and variance must return the same value for both.

For a positive interval $[L,U]$, the estimate that minimises the largest relative error is obtained by equating $H/L-1$ and $1-H/U$. Thus

$$
H=\frac{2LU}{L+U}, \qquad \rho=\frac{U-L}{U+L}
=\tanh\left(\frac{\log U-\log L}{2}\right). \qquad (3)
$$

Using the two rates as endpoints gives an unavoidable worst error of 1.518% at 0.7 eV and 5.542% at 1.2 eV. This is an existence result. The constructed series say nothing about the frequency of such ambiguities in the field.

# 4. Archiving a family of rates

## 4.1. Derivative bounds from the measured range

Write $K(E)=\log D(E)$, $a=\min_i h_i$, $b=\max_i h_i$ and $R=b-a$. The weights $w_i(E)=\exp(Eh_i)/\sum_j\exp(Eh_j)$ define a distribution on $[a,b]$. Let its mean be $\mu$, its variance $v$ and its central moments $\mu_r$. Differentiating the weights gives $w_i'=w_i(h_i-\mu)$ and therefore

$$
K'=\mu,\quad K''=v,\quad K'''=\mu_3,\quad K^{(4)}=\mu_4-3v^2. \qquad (4)
$$

The support alone yields the following bounds for every real $E$.

$$
0\le v\le R^2/4,\quad |\mu_3|\le R^3/(6\sqrt{3}),\quad
-R^4/8\le K^{(4)}\le R^4/12. \qquad (5)
$$

The variance bound follows by averaging $(h-a)(b-h)\ge0$. For the fourth derivative, $v^2\le\mu_4\le R^2v$. Substitution gives a lower bound of $-2v^2$ and an upper bound of $R^2v-3v^2$, both bounded as in Eq. (5).

For completeness, rescale a nonconstant support to $[0,1]$ and write $p$ for the rescaled mean, $z$ for the centred value and $d=1-p$. When $p\le1/3$, the chord of $z^3$ between $-p$ and $d$ exceeds the cubic by $(z+p)(d-z)(z+d-p)\ge0$. Averaging the chord gives $p(1-p)(1-2p)\le1/(6\sqrt{3})$. When $p\ge1/3$, expanding $(d-z)(z+d/2)^2\ge0$ bounds the mean cubic by $d^3/4\le2/27$. Reflecting the variable gives the lower bound. Restoring the scale gives the third-moment result. Constant inputs follow directly.

## 4.2. Interpolation and its remainder

Because $K(0)=0$, the origin costs no storage. We interpolate at the origin and $m$ positive nodes $E_j$, using $\phi_j=K(E_j)/E_j$. Define

$$
c_j(E)=E\prod_{\ell\ne j}\frac{E-E_\ell}{E_j-E_\ell},
\quad P_m(E)=\sum_{j=1}^{m}c_j(E)\phi_j,\quad
\omega_m(E)=E\prod_{j=1}^{m}(E-E_j). \qquad (6)
$$

The products over positive nodes give $\sum c_j=E$. The Lagrange remainder [20] is $\omega_m K^{(m+1)}(\xi)/(m+1)!$ for some $\xi$ in the convex hull of the nodes and query. It is zero at a node. With Eq. (5), $K-P_m$ belongs to the interval $\omega_m C_m$ with

$$
C_1=[0,R^2/8],\quad C_2=[-R^3/(36\sqrt{3}),R^3/(36\sqrt{3})],
\quad C_3=[-R^4/192,R^4/288]. \qquad (7)
$$

For a negative product the endpoints exchange roles. Let $[\alpha,\beta]$ be this ordered remainder interval. If integer reconstruction gives $\widehat P_m$ with error at most $\delta$, use

$$
L=\exp(\widehat P_m-\delta+\alpha),\qquad
U=\exp(\widehat P_m+\delta+\beta). \qquad (8)
$$

**Table 2.** Design nodes and upper bounds over the whole query interval. Values of the nodes are rounded here. The [encoding note](packet.md) provides the defining decimals and exact rational verification of both bounds. Energies are expressed in eV.

| $m$ | Positive nodes (eV) | $\Omega_m\ge\max\vert\omega_m\vert$ | $A_m\ge\max\sum\vert c_j\vert$ |
|:--:|:--|--:|--:|
| 1 | 0.994113 | 0.247066 | 1.201 |
| 2 | 0.556922, 1.113844 | 0.066490 | 1.572 |
| 3 | 0.484296, 0.865952, 1.158465 | 0.011917 | 1.840 |

The one-node choice balances the upper endpoint against the interior extremum of the nodal product. The two-node rule restricts the second node to twice the first. This permits comparison with a power-moment representation. The cubic design balances the product at the interval endpoints and its two interior extrema. These are sufficient designs. We make no global optimality claim. To verify the rounded constants we transformed both signs of $\omega_m$ and every signed sum of $c_j$ to the Bernstein basis. Subdivision using exact rational arithmetic certified all 20 polynomials. Consequently, the continuous bound does not depend on interpolation between tested errors.

## 4.3. Profile X with recoverable extrema

The first profile stores both extreme temperatures exactly on the 0.1 °C grid. They determine $a$ and $R$. For $R>0$, each $\phi_j$ lies between $a$ and $b$. With $p$ bits, set $M=2^p-1$ and round $M(\phi_j-a)/R$ to the nearest integer $q_j$. Then

$$
\widehat P_m=Ea+\frac{R}{M}\sum_j c_j q_j,\qquad
\delta=\frac{R}{2M}\sum_j|c_j|+g. \qquad (9)
$$

We include a numerical guard $g=2\times10^{-11}$ on the log scale. For the ideal arithmetic proof it can be zero. Using Eqs. (3) and (8), the following inequality suffices for tolerance $\tau$ at every query.

$$
\tanh\left(\frac{\Omega_m\,\mathrm{width}(C_m)}{2}+
\frac{A_m R}{2M}+g\right)\le\tau. \qquad (10)
$$

A separate case uses only the extrema. At least one observation attains each. Thus $L=((n-1)e^{Ea}+e^{Eb})/n$, with $U$ obtained by reversing the multiplicities. Its maximum relative radius is $(n-2)\tanh(0.6R)/n$. This also handles $R=0$.

The encoder checks the available modes, selects the shortest passing record and breaks ties by the smaller bound. A three-byte header contains a four-bit mode and the rank of an ordered pair of grid endpoints. The remaining payload holds zero to three integer coordinates. An unsplit record costs 3–9 bytes. If no mode passes, the encoder recursively halves a 60-sample hour into 30- and potentially 15-sample blocks. It retains raw values at the depth limit or when this costs no more than splitting. A 12-sample block uses direct fallback. Child lower and upper rates are averaged separately. Since $U-L\le\tau(U+L)$ is preserved under positive sums, the parent inherits the tolerance. The same argument applies to an exposure integral with nonnegative block weights.

## 4.4. Profile D when the exposure alone is required

The second profile fixes $\tau=0.01$. Its key observation is that the change in $\phi(E)=K(E)/E$ is smaller than a bound obtained from two unrelated temperatures. Since $\phi(E)=\int_0^1 K'(sE)\,ds$,

$$
0\le\phi'(E)=\int_0^1 s K''(sE)\,ds\le R^2/8. \qquad (11)
$$

Choose the first order $m$ whose threshold $r_m$ contains $R$, where $(r_1,r_2,r_3)=(0.69,1.85,3.07)$ in inverse eV. Round $R$ upwards to the first of $r_m/4,r_m/2,3r_m/4,r_m$ that contains it, denoting the result by $S$. Two bits identify the order or an escape, and two more identify this range class.

The first ordinate uses 12 bits over the full admitted interval of $h$, whose width is $W=17.038153$ inverse eV rounded upwards. Each later ordinate is stored as its difference from the first. Equation (11) confines that difference to $[0,(E_j-E_1)S^2/8]$, permitting an eight-bit unsigned code. The base ordinate has coefficient $E$ because the interpolation weights sum to $E$. A sufficient upper bound on the log half-width is

$$
\frac{\Omega_m\,\mathrm{width}(C_m(S))}{2}+
\frac{1.2W}{8190}+\frac{A_m(E_m-E_1)S^2}{4080}+g. \qquad (12)
$$

At the three limiting ranges, conservative rational upper bounds are 0.009849, 0.009983 and 0.009957, respectively. Each is below 0.01 even before applying the hyperbolic tangent. The records occupy 2, 3 or 4 bytes. A larger range triggers one escape byte followed by profile X. This design reduces the typical payload while allowing longer records for difficult cases. It does not promise a four-byte maximum.

## 4.5. Input precision

For a source rounded to 0.1 °C before encoding, let $t$ be its smallest rounded temperature in kelvin. Since $h'(T)=1/(kT^2)$ is positive and decreasing, the maximum magnitude of a coordinate perturbation is bounded by $\eta=h(t)-h(t-0.05)$. The original digital mean therefore lies in $[Le^{-E\eta},Ue^{E\eta}]$ when $[L,U]$ encloses the rounded result. For external series, profile X used

$$
\tau_{\mathrm{in}}=\tanh\{\mathrm{atanh}(0.01)-1.2\eta-g\}. \qquad (13)
$$

The decoder recovers $t$ from the record and widens the interval before calculating its harmonic centre. If the available log budget is nonpositive, the input must retain finer precision for this test. Profile D by itself covers only the supplied tenths grid. The primary source required no such conversion.

# References for these sections

[5] Pavgi A, Oh J, TamizhMani G. Thermally Conductive Backsheets (TCB) of PV Modules: Positive Impacts on Performance, Lifetime and LCOE. Energies 14(5) (2021), 1252. [doi:10.3390/en14051252](https://doi.org/10.3390/en14051252).

[18] Seneta E, Weber NC. Attainable bounds for expectations. Journal of the Australian Mathematical Society. Series A. Pure Mathematics and Statistics 33(3) (1982), 411–420. [doi:10.1017/S144678870001884X](https://doi.org/10.1017/S144678870001884X).

[19] Cîrtoaje V. On the equal variables method applied to real variables. Creative Mathematics and Informatics 24(2) (2015), 145–154. [doi:10.37193/cmi.2015.02.11](https://doi.org/10.37193/cmi.2015.02.11).

[20] National Institute of Standards and Technology. Digital Library of Mathematical Functions, §3.3. Interpolation. NIST. [Source page](https://dlmf.nist.gov/3.3), accessed 26 December 2026.
