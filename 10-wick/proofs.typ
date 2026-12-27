#set document(title: "Pressure constraints and sharp guarantees for a symmetric strip", date: none)
#set page(paper: "a4",margin:(x:21mm,y:24mm),header:context [#set text(8pt,fill:rgb("#34685d"))
THERMAL TRANSPORT   /   MATHEMATICAL NOTE #h(1fr) 10    WICK CAPACITY
#line(length:100%,stroke:0.4pt+rgb("#60978d"))],footer:context [#set text(8pt,fill:rgb("#475569"))
THEORY RECORDS    ·    v1.0.0 #h(1fr) #counter(page).display("1 / 1",both:true)])
#set text(font: "Libertinus Serif",size:10.7pt)
#set par(leading:.53em,justify:true)
#show heading: set text(fill:rgb("#0a534e"))
#show heading.where(level:1): set text(size:14pt)
#show heading.where(level:2): set text(size:12pt)
#text(19pt,weight:"bold",fill:rgb("#15334b"))[Pressure limits for a symmetric wick]

Theoretical extracts. Section and equation numbers follow the study. In Sections 5 and 6 take $V=1.5 sqrt(5/12)$. Profile P is the midpoint step with contrast 2 and mean $V$.

= 2. A pressure budget for a symmetric strip
Consider a bridge fed symmetrically from two reservoirs. Write $x=X/ell in [0,1]$, with $ell$ the physical half-length, $x=0$ the feed and $x=1$ the plane of symmetry. The load on the other half is its mirror. Denote the wick thickness by $delta(x)$ and the phase-change heat flux by $overline(q) f(x)$ with $integral_0^1 f dif x=1$. Demand is bounded and positive. The fraction still to be delivered at $x$ is $F(x)=integral_x^1 f(y) dif y$. Per unit width the local liquid mass flow is $overline(q) ell F(x)/h_(f g)$, where $h_(f g)$ is latent heat.

For constant effective mobilities, Darcy flow gives a lateral pressure loss proportional to $overline(q) ell^2 integral_0^1 F/delta dif x$. The local vapour pressure loss is proportional to $overline(q) f delta$. Let $K_l,K_v$ include the respective relative permeabilities. Let $Delta p_c$ be the available capillary head and $Delta p_s$ the allowed saturation pressure increase. Define
$ A=(2 rho_l h_(f g) K_l Delta p_c)/mu_l, quad B=(rho_v h_(f g) K_v Delta p_s)/mu_v. $
Both coefficients have units of heat flux times length. The uniform limits under uniform demand are $A delta/ell^2$ and $B/delta$, equivalent to the structure of Eqs. (3) and (7) of [2]. Density and dynamic viscosity are denoted by $rho$ and $mu$. Treating the heads as separate constraints is a modelling choice. Summing them would require a different pressure closure.

== 2.1 Dimensionless limit
Set $e=sqrt(B/A)$, $delta_0=ell e$, $q_0=sqrt(A B)/ell$, $h=delta/delta_0$ and $Q=overline(q)/q_0$. The feasible mean load satisfies both inequalities
$ 2 Q integral_0^1 F(x)/h(x) dif x <= 1, quad Q norm(f h)_infinity <= 1. quad (1) $
The norm is the essential supremum. With $h=f=1$ both inequalities bind at $Q=1$. A thinner layer penalizes supply where $F$ is large. A thicker layer penalizes venting where $f$ peaks. Uniform coefficients omit changes in saturation, pore connectivity, superheat, wettability and local generation depth.

== 2.2 A sharp bound for an uncertain heat map
For an admissible family $cal(F)$ let $m$ be the essential upper envelope of $f$, and write $F_f$ for each tail. With no thickness or material constraint the optimal guaranteed capacity and one attaining design are
$ Q_* = (2 sup_(f in cal(F)) integral_0^1 F_f m dif x)^(-1/2), quad h_* = 1/(Q_* m). quad (2) $
*Proof.* At any guaranteed $Q>0$, venting requires $h<=1/(Q m)$ almost everywhere. This upper profile minimizes every liquid pressure loss at that $Q$. Substitution in (1) gives (2), and the stated profile satisfies both inequalities. For a single load, $F'=-f$ and $integral F f dif x=1/2$. The optimum is then $Q_*=1$ and $h_*=1/f$. The apparent invariance requires unlimited freedom to assign thickness. A low-load region can consume a large amount of material. No such invariance is assumed for the two-dimensional problem.

== 2.3 Computing the guarantee
For a fixed profile, first maximize the liquid resistance and the local vapour resistance separately over all load cases. The inverse of the larger resistance gives the guaranteed capacity. The two worst loads need not coincide. On a piecewise constant grid the exact cell-average tail equals the demand in all downstream cells plus half the demand in the current cell, each weighted by cell length. This integrates (1) exactly for aligned discontinuities.

#pagebreak()
= 4. An uncertain band

Consider a band of width $a$, with its start $u in [1-a-D,1-a]$. The admissible displacement $D$ is measured in half-lengths. For peak-to-background ratio $r$ let $c=1/(1+a(r-1))$ and $p=r c$. Demand equals $p$ in the band and $c$ elsewhere. The downstream-most band has the largest cumulative tail at every location,
$ F_R=min(1-c x,p(1-x)), quad J=2 integral_0^1 F_R dif x=1+(p-c)a(1-a). $
Indeed, $c<=f<=p$ and unit integral give the two separate upper bounds on each tail. The endpoint band attains both portions of their minimum. With $s=1-a-D$, the vapour envelope equals $c$ upstream of $s$ and $p$ downstream. Defining $I=2s-c s^2$, Eq. (2) yields
$ Q_*=[c I+p(J-I)]^(-1/2), quad Q_U=(p J)^(-1/2), quad h_U=sqrt(J/p). quad (3) $

The uniform-wick formula follows by balancing the two constraints. When $D=1-a$ every position can see the peak and the uniform profile attains the unrestricted guarantee.

= 5. A thickness profile for uncertain heat spreading
Set $a=1/4$, $r=3$, $D=1/4$, hence $c=2/3$, $p=2$ and $u in [1/2,3/4]$. A heated sheet can spread energy before it reaches the phase-change region. We model this using an insulated linear sheet with a constant sink coefficient $H_s$, conductivity $k_s$ and thickness $t_s$,
$ g-b^2 g''=f, quad g'(0)=g'(1)=0, quad b=sqrt(k_s t_s/H_s)/ell. quad (4) $
Allow $0<=b<=0.1$ and take $g=f$ at zero. This is an illustrative uncertainty interval, independent of the fit. In (1) use $g$ in place of $f$. Conservation and the maximum principle imply $integral_0^1 g dif x=1$ and $c<=g<=p$. The same $F_R$ is still a simultaneous worst liquid tail, attained at $u=3/4$, $b=0$.

== 5.1 Why a midpoint step can fail
Write $M(x)$ for the upper envelope of $g$. On the right half $M=2$. Upstream of the earliest possible band, the largest response at fixed positive $b$ comes from $u=1/2$. The Neumann Green function gives, with $y=1/b$,
$ M(x)=c+(p-c) sup_(y>=10) (cosh(x y)[sinh(y/2)-sinh(y/4)])/sinh(y), quad x<1/2. quad (5) $
Just to the left of the midpoint the envelope tends to $4/3$. For a two-to-one thickness step P with thick side ending there, even weak spreading exposes its thick side to elevated vapour generation. The worst-case capacity can therefore have a singular limit as the admitted range of $b$ shrinks to zero. This feature depends on a sharp source, a sharp thickness jump and local venting.

#pagebreak()
= 6. Sharp bounds at fixed mean and contrast
== 6.1 Optimal profile T
Require $integral_0^1 h dif x=V$ and $"ess sup"(h)/"ess inf"(h)<=2$. Define
$ H(x)=min(2,2/M(x)), quad C_0=integral_0^1 H dif x, quad C_1=integral_0^1 F_R/H dif x. $
*Proposition.* For the load family in Section 5, the best guaranteed capacity and a realizing profile are
$ Q_T=C_0/(2V), quad h_T (x)=V H(x)/C_0. quad (6) $
*Proof.* On the right half, venting implies $h<=1/(2Q)$. The contrast bound then implies $h<=1/Q$ everywhere up to null sets. Combining with $h<=1/(Q M)$ yields $h<=H/(2 Q)$. Integrating proves the upper bound. The proposed profile meets the volume and contrast requirements and reaches the venting bound. For a rigorous envelope one may take a countable dense family of positive spreading lengths and source positions plus the unfiltered bands with rational starts. Step endpoints do not affect the essential bounds.

It remains to check liquid supply, which requires $C_0^2 C_1<=V^2$. On the left half $1<=H<=2$ and on the right $H=1$. Replacing $H$ by 2 on the left gives $C_1=5/12$ for that reference shape. Therefore
$ C_1-5/12=integral_0^(1/2) (F_R (2-H))/(2H) dif x <= (1.5-C_0)/2. $
The function $z^2(7/6-z/2)$ increases on $[1,1.5]$, so $C_0^2 C_1<=1.5^2(5/12)=V^2$. This proves (6). Numerical integration gives $C_0=1.486645$, $C_1=0.419351$, $Q_T=0.76770$ and liquid capacity 0.77655.

*Extension to other volumes.* Let the family have an attainable common largest tail $F_R$, peak envelope norm $p$, and admissible contrast $R$. Set $H=min(R,p/M)$ and recompute $C_0,C_1$ as above. The same upper bound argument gives $Q<=C_0/(p V)$. The normalized profile $V H/C_0$ attains this bound whenever $V^2>=2 C_0^2 C_1/p$. Below that threshold, liquid supply prevents this proof of attainability.

== 6.2 Optimal single step S
Let the downstream thickness be $t=V/[1+(k-1)s]$ and the upstream thickness $k t$ for $x<s$, with $1<=k<=2$. Denote by $G(x)$ the expression in (5) evaluated at $y=10$ without a supremum. The root of $G(s_*)=1$ is $s_* approx 0.439180$. For $x<=s_*$ the envelope is at most one. Indeed the logarithmic derivative in $y$ of the excess over $c$ is bounded above by $-(1/2-s_*)+1/[4(exp(y/4)-1)]<0$ there. Thus $k=2$, $s=s_*$ gives a vapour limit of $(1+s_*)/(2V)=0.74319$ and the liquid limit is 0.76879.

For $s<=s_*$, the downstream peak alone bounds $Q$ by $(1+s)/(2V)$. For $s_*<s<=1/2$, the two vapour constraints imply $Q<=[1+(k-1)s]/[V max(2,k G(s))]$. Maximizing the right side over $k$ gives $[1+s(2/G-1)]/(2V)$. Its numerator decreases since $1<=G<=4/3$ and $G'>=3.33$ imply a derivative at most $1-2s_* times 3.33/(4/3)^2<0$. For $s>1/2$ a peak can occupy the thick side, so $Q<=1/(2V)$. This proves optimality within the stated step class. The best step retains 96.8% of the arbitrary-profile guarantee.

For P, the excess in (5) tends to $(p-c)/2$ as $x$ approaches the midpoint from below and $y$ tends to infinity in sequence. At the midpoint the finite-$y$ fraction in (5) is less than $1/2$ since $2 cosh(y/2)sinh(y/2)=sinh(y)$. Thus the worst local vapour capacity for P is $3/(8 sqrt(5/12))=0.58095$, an infimum approached as $b$ decreases to zero through positive values. At exactly zero the sharp band does not overlap the thicker side.

= Reference 2

Zhang C et al. Design and optimization of well-ordered microporous copper structure for high heat flux cooling applications. _International Journal of Heat and Mass Transfer_ 173 (2021) 121241. #link("https://doi.org/10.1016/j.ijheatmasstransfer.2021.121241")[DOI]
