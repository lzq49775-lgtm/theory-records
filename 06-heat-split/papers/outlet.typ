#set document(title:"The cost of equal outlet temperatures in parallel counterflow exchangers",keywords:("heat recovery","flow allocation","counterflow","formal verification"))
#let ink=rgb("#122c40")
#let teal=rgb("#00776f")
#let blue=rgb("#125987")
#let muted=rgb("#405d71")
#let sans="Arial"
#set page(width:210mm,height:297mm,margin:(x:18mm,top:21mm,bottom:21mm),fill:none)
#set text(font:"Libertinus Serif",size:12.05pt,fill:ink,lang:"en")
#set par(justify:true,leading:0.63em,spacing:0.90em)
#show heading.where(level:1): it=>block(above:0.85em,below:0.86em)[#text(font:sans,size:16.8pt,weight:"bold")[#it.body]]
#show heading.where(level:2): it=>block(above:1em,below:0.54em)[#text(font:sans,size:11.4pt,weight:"bold",fill:teal)[#it.body]]
#let tag(body)=text(weight:"bold",fill:teal)[#body]
#let claim(body)=text(weight:"bold",fill:blue)[#body]
#let cap(body)=block(above:4pt,below:8pt)[
  #set text(font:sans,size:9.1pt,fill:muted)
  #set par(justify:false,leading:0.55em)
  #body]
#let tab(cols,..items)=block(width:100%,above:8pt,below:8pt)[
  #set text(font:sans,size:9.5pt)
  #set par(justify:false,leading:0.5em)
  #table(columns:cols,align:(i,j)=>if i==0 or cols.len()==2 {left} else {right},inset:(x:5.2pt,y:5.6pt),
    stroke:(i,j)=>(bottom:if j==0 {0.65pt+teal} else {0.35pt+rgb("#bdccd6")}),
    fill:(i,j)=>if j==0 {rgb("#e5f2f2")},..items)]
#show link: it=>text(fill:blue)[#it]
#let doi(d)=link("https://doi.org/"+d)[doi:#d]
#let eq(body)=block(width:100%,inset:(x:7pt,y:3pt),stroke:(left:1.75pt+teal),fill:rgb("#eff7f7"),above:8pt,below:8pt)[#align(center,body)]
#let coth=math.op("coth")
#let expm=math.op("exp")
#block(above:0pt,below:12pt)[
  #set par(justify:false,leading:0.34em)
  #text(size:24.3pt,weight:"bold")[The cost of equal outlet temperatures \ in parallel counterflow exchangers]
  #v(7pt)
  #text(font:sans,size:11.3pt,fill:teal)[One controlled stream, fixed hot feeds and sharp bounds on missed recovery]
]
#tag[Abstract.] Consider parallel counterflow exchangers supplied at common inlet temperatures. We vary only the cold split, keeping each hot capacity rate and conductance fixed. At a split with equal cold outlets, recovery is maximal exactly when the hot outlets also agree. We determine how much additional heat can be recovered when they differ. With no bound on terminal temperature ratios, the supremum of the relative improvement is 6.990551%. Two exchangers approach it, but no finite plant attains it. If the larger terminal difference is at most $sqrt(2)$ times the smaller on every unit, the maximum falls to 0.111567% and two finite units attain it. We also impose minimum cold rises. Retaining 99% of each initial rise reduces these bounds to 2.306018% and 0.076734%, respectively. A different bound gives the fraction of the potential improvement still available on a fixed plant.

#image("fig/outlet.png",width:100%)
#cap[*Figure 1.* Gain relative to the initial recovery. (a) Supremum at each common normalized cold temperature rise. (b) Maximum over all rises for terminal ratios between $1\/c$ and $c$. The closed endpoint is $c=sqrt(2)$. The scales differ. Sections 2 and 4 give the formulas. The companion interval check covers all 1,000 interior samples in (a) and all 40 positive bandwidths in (b).]

== Why the second side matters
Equalizing branch outlets is an established control strategy \[1–4\]. When the hot and cold splits are both adjustable, both sets of outlets can be balanced \[5\]. With fixed hot feeds there is only one adjustable side. At equal cold temperatures, transferring cold flow preserves the contribution from the explicit flow weights to first order. The temperatures themselves change with the split. Their response, recognized in early control work \[2\], determines which way to move.

We use one ideal counterflow unit per branch. This removes any effects of a series connection. The bounds apply to steady operation with constant conductance. Pumping costs and fouling dynamics lie outside this model. Lean proofs cover the outlet test and the sharp ranges without a terminal ratio limit.

#pagebreak()

= 1  When is the equal-outlet split optimal?

Subtract the cold inlet temperature and divide all temperature differences by the common positive inlet difference. The two inlets are now 0 and 1. Branch $i$ has nominal cold capacity rate $x_i>0$, fixed hot capacity rate $v_i>0$ and fixed conductance $K_i>0$. All are finite. Suppress the index on a single branch. Write $u$ for the cold rate divided by $x$, $nu=v/x$ and $k=K/x$. Let $F$ be the duty divided by $x$ and the inlet temperature difference. The cold outlet is $R=F/u$ and the hot outlet is $1-F/nu$.

== The counterflow law
Define $A=1-R$, $B=1-F/nu$, $z_u=k(1/u-1/nu)$ and
$ L(z)=z/(1-e^(-z)), quad M(z)=L(-z), quad L(0)=M(0)=1. $
The logarithmic mean equation $F=k(B-A)/log(B/A)$, with its continuous value at equality, gives $log(B/A)=z_u$ and
#eq[$ 1/F(u)=1/nu+L(z_u)/k=1/u+M(z_u)/k. $]
In particular $0<F<min(u,nu)$ for every $u>0$. The derivatives are
$ F'=R^2 L'(z_u), quad R'=(F'-R)/u<0, quad
 F''=2R R'L'(z_u)-R^2 L''(z_u) k/u^2<0. $
Here $0<L'<1$ and $L''>0$ by Section 5. As $u$ increases from zero to infinity, $F'$ decreases from 1 to 0. Extending $F$ by zero at 0 is continuous.

With $w_i=x_i/(sum_j x_j)$ the objective is $sum_i w_i F_i (u_i)$ under $sum_i w_i u_i=1$, $u_i>=0$. Strict concavity gives a unique optimum. A closed branch would gain more from a small inflow than any active branch would lose. Thus every optimal rate is positive and all $F_i'$ equal a common value $p$. Conversely a common derivative suffices. The equal-cold-outlet reference split itself exists uniquely for any positive total rate, since each cold outlet decreases continuously from 1 to 0 with its rate.

== A necessary and sufficient test
Let $r in (0,1)$ be the common initial cold outlet. Set $a=1-r$, $b=-log a$, $rho=r/a$ and $z=z_1$. Since $B(1)=a e^z$, the feasible branch parameters are exactly
$ -infinity<z<b, quad nu=r/(1-a e^z), quad k=rho M(z). $
#claim[Theorem 1.] At this split the marginal is $r^2 L'(z)$, strictly increasing in the hot outlet $a e^z$ and strictly decreasing in $K/v=M(z)/a-L(z)$. Hence the split is optimal exactly when all hot outlets agree, equivalently when all $K_i/v_i$ agree. Otherwise transfer a small amount of cold flow towards a branch with a higher hot outlet from one with a lower hot outlet. The ordering holds at equal cold outlets.

#tag[A two-unit test.] Take $x_1=x_2=1$, $(v_1,K_1)=(1,1)$ and $(v_2,K_2)=(2/3,2 log 2)$. The cold outlets are both $1/2$. The hot outlets are $1/2$ and $1/4$. Transferring cold flow from the second unit to the first has strictly positive first variation since $0> -log 2$ for the two nominal log ratios. This example includes the removable singularity at equal capacity rates. By contrast, the arithmetic mean law replaces $L$ by $1+z/2$ and its equal-outlet marginal is always $r^2/2$.

#pagebreak()

= 2  The unrestricted recovery bound

Write $F_z$ for the response with nominal parameter $z$. For a new split define the gain from the equal-outlet reference by $G=(sum_i w_i F_(z_i) (u_i))/r-1$.

#claim[Theorem 2.] Fix $r$ and any number of branches $n>=2$. As the equipment varies, the gains at the unique optimal split fill $[0,g(r))$, where
#eq[$ g(r)=a/r (1-t e^(1-t)), quad t=b/r, quad b=-log(1-r), quad a=1-r. $]
The largest value of $g$ is $0.06990551024253 dots$. It is a supremum even for two units. Expressing the missed duty relative to the optimum gives $g/(1+g)=0.06533802244525 dots$ at this limit.

== The best response on each side
Set $beta=rho(1/u-1)$ and $y=z+beta M(z)$. Then $1/(F_z (u))=1/u+M(y)/(rho M(z))$. The derivative of $M(y)/M(z)$ with respect to $z$ is
$ (M'(y) M'(z))/(M(z)^2) [J(z)-J(y)], quad
 J(z)=M(z)/(M'(z))-z, quad J'(z)=- (M(z) M''(z))/(M'(z)^2)<0. $
Thus $F_z (u)$ increases strictly in $z$ for $u>1$ and decreases strictly for $0<u<1$. At $z arrow.r b$ the limits of $nu,k$ are $infinity,b$. At $z arrow.r -infinity$ they are $r,infinity$. Using $0<L(q)-max(q,0)<=1$ in the latter case gives the strict envelopes
$ F_z (u)<cases(min(u,r) & "if" 0<u<1, f(u)=u(1-e^(-b/u)) & "if" u>1). $

== A single supporting line
Set $d=t-1$, $s=b/d$, $m=1-t e^(-d)$ and $lambda=a d/r$. Since $r<b<r/a$, we have $s>1$, $0<m<1$ and $0<lambda<1$. The strictly concave $f$ has tangent $T(u)=r+m(u-r)$ at $s$, since $f'(s)=m$ and $f(s)-s m=b e^(-d)$. This line also majorizes $min(u,r)$, touching it only at $r$. At zero, $T(0)>0=F_z (0)$, and $T(1)>r$. Conservation gives $G< T(1)/r-1=g(r)$.

Take two branches of weights $lambda$ and $1-lambda$ with relative rates $s$ and $r$. Their weighted mean is 1. Taking the first $z$ to $b$ and the other to $-infinity$ approaches both contacts. The true optimum on each finite plant is at least as good. Any number of branches greater than two can be obtained by proportional copies of one unit. Along the equipment path from all nominal $z_i=0$ to their target values, keep $r$ and each $x_i$ fixed. The optimal duty varies continuously on this path since the feasible simplex is compact and the duty is jointly continuous, including at zero flow by $0<=F_z (u)<=u$. The initial gain is zero, giving the entire interval.

== Uniqueness of the worst initial temperature
The sign of $(dif g)/(dif b)$ equals the sign of the left side minus the right side in
$ (1-(1+b)e^(-b))/(b-1+e^(-b))=(e^d-1-d)/d^2. $
The left side averages $y/(e^y-1)$ over $[0,b]$ with weight $1-e^(-y)$ and decreases from 1 to 0. The right side increases from $1/2$ to infinity by its series and $d'(b)>0$. The unique root is $b=1.27451041945747 dots$, giving $r=0.72043219431982 dots$. The Lean proof brackets the maximum strictly between $0.06990551024253262762$ and $0.06990551024253262763$ by rational Taylor estimates.


#pagebreak()

= 3  Finite equipment and a terminal ratio limit

#tag[Uniform approximation by finite units.] Fix $r$ and normalize each nominal rate to 1. For any $epsilon>0$, taking $z=-r/epsilon$ places $F_z (u)$ within $epsilon$ of $min(u,r)$ for all $u>0$. At $u=r$ the new log ratio is $L(z)>0$, giving $r-F_z (r)<epsilon$. Both $F_z (u)$ and $u-F_z (u)$ increase, so the largest deficit occurs at $r$. On the receiving side choose $0<=z<b$ with $(1+b)e^b (b-z)<epsilon$. Set $C=k/nu=k-z$. Then $C<=e^b (b-z)$ and $b<k<b+C$. From $F_z (u)=k/(C+L(k/u-C))$, monotonicity of $L$ and $L(k/u)>=1$ give $F_z (u)>=f(u)/(1+C)$. The alternative denominator $k/u+M(k/u-C)$ gives $F_z (u)<=u(1-e^(-k/u))<=f(u)+C$. Hence $abs(F_z (u)-f(u))<epsilon$ uniformly. Each approximation uses a single fixed unit.

#tag[Approach to the unrestricted bound.] The identity $r(g-G)=sum_i w_i [T(u_i)-F_(z_i) (u_i)]$ explains why the supremum in Theorem 2 needs extreme units. For $u<=1$ the deficit is at least $min(m,1-m)abs(u-r)$. For $u>=1$ it is at least $T(u)-f(u)$, which vanishes quadratically at $s$ and grows linearly at infinity. Thus for fixed $r$ the mean absolute deviations of the two groups from their respective contacts tend to zero with the deficit. Conservation forces the receiving weight to tend to $lambda$. Strict monotonicity in $z$ near each contact then forces $z$ to approach its corresponding limit in weighted probability.

== A band checked at the initial split
Write $ell=min_i z_i$ and $h=max_i z_i$ for the initial log ratios. If the optimum differs from the initial split there are both increases and decreases of flow. Consequently $r^2 L'(ell)<p<r^2 L'(h)$. On a receiving branch $R(u)<r$ at the optimum. Thus $L'(z_u)=p/R(u)^2>L'(ell)$ and $ell<z_u<z$. On a donating branch $z<z_u<h$. Monotonicity along each straight rate change now proves the following result.

#claim[Lemma 3.] The interval of initial log ratios contains every log ratio on the straight path to the unrestricted optimum. Imposing the same band along this path leaves the optimum unchanged.

== A two-unit reduction
For a prescribed $r$ and a closed band $ell<=z<=h<b$, $ell<h$, set
$ D_z (p)=F_z (s_z)-r-p(s_z-1), quad F'_z (s_z)=p. $
Here $s_z$ depends on $p$. Between the initial endpoint marginals, $D_ell$ increases from zero and $D_h$ decreases to zero, since $D_z'(p)=1-s_z$. At their unique crossing $s_ell<1<s_h$. The common tangent to these two curves in the rate coordinate bounds every admissible response. This follows from the ordering in Section 2, using $ell$ for $u<1$ and $h$ for $u>1$. Thus the exact maximum gain is $(D_ell (p))/r$. Weights $(s_h-1)/(s_h-s_ell)$ and $(1-s_ell)/(s_h-s_ell)$ attain it. If $h>=b$ the same construction with the limiting response at $b$ gives a supremum.

== Two examples on fixed equipment
Let the inlet difference be 100 K and $r=0.7$. Each row specifies a receiver and a donor by their initial rates $x$ in kW/K and ratios $B/A$. Section 1 determines $K$ and $v$.
#tab((1.1fr,1.2fr,1.35fr,1.65fr,1fr),
 [Rates],[Ratios],[Transfer],[Duty (kW)],[Gain],
 [1 and 2],[3 and 1/20],[0.37942458],[210 to 215.64897],[2.68998%],
 [1 and 1],[7/5 and 5/7],[0.05326390],[140 to 140.14661],[0.10472%])
#cap[*Table 1.* Transfers to the receiver in kW/K at the actual optimum. Every terminal difference exceeds 1 K in the first example and 20 K in the second. The file #raw("confirm.py") brackets each transfer to $10^(-39)$ and encloses the endpoint differences, which vary monotonically.]

#pagebreak()

= 4  The most adverse equipment in a symmetric band

Take $1<c<=sqrt(2)$, $d=log c$ and $abs(z)<=d$. Here $d$ is a band half-width. Set $lambda=(1-r)/r=1/rho$ for this and the next three sections. For $u<1$ let $x=(1/u-1)/lambda>0$, and for $u>1$ let $y=(1-1/u)/lambda>0$. These are dimensionless changes, distinct from the nominal rates $x_i$.

#claim[Theorem 4.] The worst gain is the value at the unique positive stationary maximum of the three-variable function below. Two finite units attain it. Every other maximizer is obtained by proportional subdivision, relabeling and common scaling. At $c=sqrt(2)$ the gain is $0.11156699927152 dots%$. The corresponding loss relative to optimal recovery is $0.11144266603312 dots%$.

== Replacing branches by endpoints
By Section 2, replacing the nominal $z$ by $-d$ for donors and $d$ for receivers increases duty strictly unless it already has that value. If the upper endpoint is outside $z<b$, use the algebraic expression $1/(F_z (u))=1/u+lambda M(z_u)/M(z)$ as an upper bound only. The optimum below has $lambda<1$, so both endpoints will be physical.

By Lemma 3 it suffices to consider moves remaining in the band. At a given nominal $z$, $x<=(d-z)/M(z)$ and $y<=(d+z)/M(z)$. The first bound decreases with $z$ and the second increases. Indeed $0< -M'/M<1$ by $1/M(z)=integral_0^1 e^(t z) dif t$ and $2d<1$. Thus replacement preserves the band, and
$ 0<x<=X=2(1-e^(-d)), quad 0<y<=Y=2(e^d-1), quad lambda y<1. $

== A pair carrying one transfer
Let $s=+1$ for a donor and $s=-1$ for a receiver. Use $q=x,y$ respectively. After endpoint replacement put
$ M_s=L(s d), quad z_s=s(M_s q-d), quad A_s=(L(z_s)-L(-s d))/(s M_s q), $
$ D_s=1+lambda+s lambda q A_s, quad P_s (q,lambda)=(s A_s (1+lambda)(1+s lambda q))/D_s . $
Here $A_s$ is a secant slope. The relative rate is $1/(1+s lambda q)$. The duty divided by its nominal value is $(1+s(1-r)q A_s)^(-1)$. Conservation fixes the donor and receiver weights to $y(1+lambda x)/(x+y)$ and $x(1-lambda y)/(x+y)$. Hence
#eq[$ cal(G)_d=(lambda x y)/((1+lambda)(x+y)) S, quad S=-P_+(x,lambda)-P_-(y,lambda). $]

For a network with more branches match each donated amount to the receipts by a nonnegative matrix with these row and column sums. Each entry $a_(i j)>0$ uses the weights $a_(i j)/(1-u_i)$ and $a_(i j)/(u_j-1)$. The total gain is a weighted average of the pair gains and zero on unchanged branches. A single pair therefore suffices for the bound.


#pagebreak()

= 5  Why the maximum is attained in the interior

We first exclude equal outlets at or below half the inlet difference. This also removes the formal continuation past the infinite-hot-capacity limit in Section 4.

== Uniform scalar estimates
The identity $L(z)=z/2+(z/2)coth(z/2)$ gives, for $a=abs(z)/2>0$,
$ L''(z)=(a cosh a-sinh a)/(2 sinh^3 a)>0, quad L''(0)=1/6. $
The sign of the derivative with respect to $a$ is the sign of $3 cosh a sinh a-a(2 cosh^2 a+1)$. This expression vanishes at zero and has derivative $4 sinh a(sinh a-a cosh a)<0$. The limits of $L'$ at the two ends of the line are 0 and 1. On our band, $d<=log sqrt(2)<0.347$. Using $a cosh a-sinh a>=a^3/3$ and $sinh(a)/a<=1+a^2/(6(1-a^2/20))$ yields
$ 0.164<L''<=1/6, quad 0.442<L'(-d)<1/2<L'(d)<0.558. $
Integration gives $1<M_+<1.184$, $0.836<M_-<1$, $M_++M_-<=2+d^2/6$. The full secant slope is $1/2$. Hence for the slopes of Section 4,
$ 0.442<A_+<=1/2<=A_-<0.558, quad
 0.082 M_s q <= s(A_s-L'(-s d))<= (M_s q)/12 . $

== Excluding $lambda>=1$
Use the identity
$ P_s=s A_s+lambda q (A_s (1-r A_s))/(1+s(1-r)q A_s). $
For $r<=1/2$, the factor multiplying $lambda q$ is at least $A_+(1-A_+/2)/(1+0.59A_+)>0.273$ on the donor and $A_-(1-A_-/2)>=0.375$ on the receiver. We used $X<0.59$. Thus $S<=d/3-C_D x-C_R y$ with $C_D=0.082+0.273 lambda$ and $C_R=0.068+0.375 lambda$. By Cauchy's inequality,
$ (C_D x+C_R y)(1/x+1/y)>=(sqrt(C_D)+sqrt(C_R))^2. $
Maximizing the resulting quadratic in $1/(1/x+1/y)$ gives
$ cal(G)_d/d^2<=lambda/(36(1+lambda)(sqrt(C_D)+sqrt(C_R))^2)
<=1/(72(sqrt(0.355)+sqrt(0.443))^2)<0.0088. $
The second inequality follows because $(1+lambda)C_i/lambda$ increases for $lambda>=1$.

== A feasible improvement
Take $lambda=0.4$ and $x=y=0.38d$. The two secant errors sum to at most $0.169x$. The factors multiplying $lambda q$ are bounded above by $0.322$ and $0.336/0.978$ from the slope bounds at $r=5/7$. This gives
$ cal(G)_d/d^2 > 2/7 dot 0.19 [0.328-0.38(0.169+0.4(0.322+0.336/0.978))]>0.0088. $
On the remaining closed box $[0,1] times [0,X] times [0,Y]$, the continuous gain vanishes if any coordinate is zero. At $x=X$ or $y=Y$, the donor has higher final marginal than the receiver, by the ordering of both final outlets and log ratios. Returning some flow strictly improves recovery. The maximum is interior.

#pagebreak()

= 6  Uniqueness by a finite curvature certificate

In this section coordinates are logarithmic. We show that the gain in Section 4 is strictly log-concave on its positive region. This reduces certification of the global maximum to accurate localization of one stationary point.

== Second derivatives on each branch
Use $x$ for either positive argument of $P_s$ and abbreviate $A=A_s (x)$. For $s=+1,-1$ define
$ j=M_s integral_0^1 t L''(-s d+s M_s x t) dif t, quad k=M_s L''(-s d+s M_s x). $
These are auxiliary variables for this section. Differentiation gives $A'=s j$. Differentiating $A+s x j=L'(z_s)$ gives $x j'=k-2j$. Compute the second derivatives with
$ cal(X)=x partial_x+s x j partial_A+(k-2j)partial_j, quad cal(U)=lambda partial_lambda. $
No derivative of $k$ is needed. With $D=D_s$, the following are polynomials with integer coefficients after cancellation,
$ h_(11)=D^3 (cal(X)^2 P_s)/x, quad
h_(12)=D^3 (cal(X) cal(U) P_s)/(lambda x), quad
h_(22)=D^3 (cal(U)^2 P_s)/(lambda x). $
Put $E=h_(11) h_(22)-lambda h_(12)^2$, $T=h_(11)+lambda h_(22)$. The log-coordinate Hessian of $P_s$ has determinant $lambda x^2 E/D^6$ and trace $x T/D^3$.

#tab((0.78fr,1fr,1.15fr,1.05fr,0.94fr,1fr),
 [Branch],[$x$],[$lambda$],[$A$],[$j$],[$k$],
 [Donor],[0–590],[0–1000],[442–500],[80–100],[160–198],
 [Receiver],[0–830],[0–1000],[500–558],[66–84],[132–167])
#cap[*Table 2.* Multiply all endpoints by $10^(-3)$. The boxes follow from Sections 4–5 and $0.082 M_s<=j<=M_s/12$. Coordinates are allowed to vary independently in this check.]

== Exact coefficients
Rescale each interval affinely onto $[0,1]$. In a coordinate of degree $n$, replace the power $t^r$ by its vector of Bernstein coefficients $binom(j,r)/binom(n,r)$, $0<=j<=n$, using zero for $j<r$. Apply this transform in all five coordinates. The polynomial is a convex combination of the resulting rational coefficients.

#tab((1fr,1.25fr,1.25fr,1.55fr),
 [Branch],[Min $h_(22)$],[Min $E$],[Max $T$],
 [Donor],[61659/250000],[184977/12500000],[11531229969/1250000000],
 [Receiver],[61659/250000],[184977/15625000],[530659/62500],
 [Entries per row],[48],[2016],[480])
#cap[*Table 3.* Two independent implementations agree on these extrema. One uses symbolic differentiation. The other applies the product and quotient rules directly and checks the numerical inequalities in Section 5.]

Thus $h_(22)>0$, $E>10^(-3)$ and $T<100$. Both branch Hessians are positive definite. Their coordinate pairs cover all three variables, so $S$ is strictly concave and its positive set is convex in the log coordinates. Now
$ log cal(G)_d=log lambda-log(1+lambda)-log(1/x+1/y)+log S. $
The first difference and the negative log-sum are concave. The last term is strictly concave. This proves uniqueness of the stationary maximum.


#pagebreak()

= 7  Which equipment attains the bound?

A maximizing pair has log ratios $-d$ and $+d$. Every transfer of positive weight in the decomposition of Section 4 must itself maximize the gain. No positive weight can remain unchanged. Strict endpoint ordering and uniqueness in Section 6 imply that all donors have the same $z$, $K_i/x_i$, $v_i/x_i$ and relative rate, and likewise for all receivers. The two total weights are fixed by conservation. Conversely, subdividing either unit proportionally preserves every condition and the gain. The bound is the same for any fixed number of units greater than one. An open band gives the same supremum by moving both initial ratios inwards, but excludes equality.

== Certified values for $c=sqrt(2)$
Take total cold capacity rate 1. The two units below use the parameters from Section 1 with the initial ratios fixed exactly. Values in the table are rounded.

#tab((1.74fr,1.19fr,1.19fr),
 [Quantity],[Donor],[Receiver],
 [Initial cold capacity rate],[0.533197975212],[0.466802024788],
 [Hot capacity rate],[0.476324551595],[0.561639253908],
 [Fixed conductance],[1.547667104782],[0.958091073062],
 [Initial cold outlet],[0.710399297269],[0.710399297269],
 [Initial marginal],[0.223299076681],[0.281368084879],
 [Optimal cold capacity rate],[0.505971684517],[0.494028315483],
 [Final log ratio],[$-0.190384273839$],[0.233461065013],
 [Optimal duty],[0.372302718140],[0.338889150307],
 [Final marginal],[0.253554411085],[0.253554411085])
#cap[*Table 4.* Transferring 2.7226% of the total cold flow attains the maximum. For exact boundary values use the signs $-d,+d$ for the initial log ratios, since rounding a conductance can put a unit just outside the band.]

== From a gradient to a global interval
On $cal(G)_d>=10^(-3)$ one has $S<1$ and $lambda,x,y>10^(-3)$. Each branch Hessian has least eigenvalue at least its determinant divided by its trace, namely $lambda q E/(D^3 T)>10^(-13)$ by Section 6 and $D<3$. Since $0<S<1$, the negative Hessian of $log S$ dominates the sum of the branch Hessians. The same lower eigenvalue bound applies to the negative Hessian of $log cal(G)_d$.

The interval program checks a positive center on this convex superlevel set with log-gradient norm below $10^(-100)$. Integration along the segment to the maximizer bounds the distance in log coordinates by $10^(-87)$. All three coordinates are below 1, so returning to the original variables does not increase this distance. Outward rounding of the formula in Section 4 gives
#eq[$ 0.00111566999271525922048 < max cal(G)_d
   <0.00111566999271525922049. $]
A direct check from the counterflow law agrees in total rate, total gain and final marginal equality to within $10^(-75)$. No accuracy assumption on the candidate generator is used.

#pagebreak()

= 8  A variance estimate for an individual plant

An extreme ratio on a branch carrying very little cold flow can have little effect on optimal recovery. A variance bound accounts for the actual distribution of flow. Use initial cold capacity weights $w_i$ and denote the variance of $z_i$ by $V$. Set $rho=r/(1-r)$ and assume $abs(z_i)<=d$.

#claim[Theorem 5.] As $d$ tends to zero the gain of the optimal adjustment satisfies
#eq[$ G=rho/(12(rho^2+4 rho+6)) V [1+O(d)]. $]
The relative error bound is uniform in $0<r<1$, positive weights, branch count and all nonzero variances. At zero variance recovery is already maximal.

== Bounding curvature along the actual path
Write $P_±=L'(±d)$, $q_-=L''(d)$ and $q_+=1/6$. Set $C=sqrt(P_+/P_-)$ and $D=C^(1/(1-P_+))$. At the optimum, both $p/r^2$ and $L'(z_u)$ lie in $[P_-,P_+]$. Hence $1/C<=R/r<=C$ there, and along the whole segment by monotonicity. Since
$ (dif log R)/(dif log u)=R L'(z_u)-1<=P_+-1<0 $
we have $1/D<=u<=D$. Section 1 gives the curvature
$ -F''=R^2 [ (2L'(z_u)(1-R L'(z_u)))/u + (k L''(z_u))/u^2 ]. $
Using $k=rho M(z)$ therefore bounds $-F''/r^2$ between
$ A_- = C^(-2) [(2P_- (1-min(1,r C)P_+))/D + (rho M(d) q_-)/D^2], $
$ A_+ = C^2 [2P_+ (1-r P_-/C)D + rho M(-d)q_+ D^2]. $

== Integrating the marginal discrepancies
Let $g_i=r^2 L'(z_i)$ and let $overline(g)$ be their weighted mean. By conservation, Taylor's theorem gives an upper bound on $r G$ by the weighted sum of
$ (g_i-overline(g))(u_i-1)-1/2 r^2 A_- (u_i-1)^2<=(g_i-overline(g))^2/(2r^2 A_-). $
For the lower bound let $s_i (q)$ be the inverse marginal on the segment to the optimal rate. The excess of the tangent at the optimum over the value at 1 is
$ F_i (u_i)-r-p(u_i-1)
=integral_(min(p,g_i))^(max(p,g_i)) abs(s_i (q)-1) dif q
>=(g_i-p)^2/(2r^2 A_+). $
Indeed $abs(g_i-q)<=r^2 A_+ abs(s_i (q)-1)$. The weighted mean minimizes the sum of squared discrepancies. Comparing pairwise differences of $g_i$ by the mean value theorem gives
$ (r q_-^2)/(2A_+) V <= G <= (r q_+^2)/(2A_-) V . $
Both $A_±=(1-r/2+rho/6)[1+O(d)]$ uniformly, since $1-r/2>=1/2$. This proves the claimed estimate, including when $V$ is far smaller than $d^2$.


#pagebreak()

= 9  The small-band optimum through fourth order

Let $v_0=sqrt(6)$, used only as a numerical constant. The coefficient in Theorem 5 is $1/[12(rho+4+6/rho)]$. It has a unique maximum at $rho=v_0$. Also $V<=d^2$ with equality at equal weights on $z=±d$. These units are feasible for sufficiently small $d$. Uniformity in Theorem 5 forces every sequence approaching the leading maximum to have $rho arrow.r v_0$ and the weighted distribution of $z/d$ tending to equal masses at $±1$. Indeed its second moment must tend to 1 and its mean to 0. The converse also holds.

#claim[Corollary 6.] For the maximum over all plants,
#eq[$ max G=(v_0-2)/48 d^2+(1154-519 v_0)/184320 d^4+O(d^6). $]
The maximizing $rho$, relative rates $u_±$ and weight $w_+$ on the receiving unit satisfy
$ rho_*=v_0+(12+v_0)/480 d^2+O(d^4), quad
 w_+=1/2+(3-5v_0)/96 d+O(d^3), $
$ u_±=1±(2v_0-3)/12 d+(23-7v_0)/192 d^2+O(d^3). $

== The common tangent depends analytically on the band
It suffices to work in a small compact neighborhood of $rho=v_0$, by the strict leading maximum. Put $phi(z,x)=[F_z (1+x)-r]/r^2$ and $m=p/r^2$. Solve $phi_x=m$ near $z=x=0$, $m=1/2$. This solution $x(z,m)$ is analytic because $phi_(x x)=-A$ there with $A=1-r/2+rho/6>0$. Let $H(z,m)=phi(z,x)-m x$ at the solution. Section 3 requires
$ [H(d,m)-H(-d,m)]/(2d)=0. $
The left side is even analytic in $d$, with value $H_z (0,m)$ at zero. At $m=1/2$ this value vanishes and its derivative is $-x_z=-1/(6A)$. Thus $m$ and the optimal gain $r H(d,m)$ at fixed $rho$ are even analytic in $d$.

== Coefficient calculation
Let $B=-phi_(x x)$, $C=phi_(x x x)$, $D=phi_(x x x x)$ at $x=0$ and set $w=L'(z)-m$. Series inversion of the stationarity equation gives
$ H=w^2/(2B)+(C w^3)/(6B^3)+(C^2/(8B^5)+D/(24B^4))w^4+O(w^5). $
For $m=1/2+m_2 d^2+O(d^4)$ the cubic term at $z=d$ must vanish, giving $m_2=-(B'(0))/(12A)+C(0)/(216 A^2)$. With $N=rho^2+4rho+6$ the quadratic and quartic coefficients of the fixed-$rho$ gain are $E_2=rho/(12N)$ and $E_4=-rho P(rho)/(2880N^5)$, where
$ P(t)=9t^8+166t^7+1569t^6+8676t^5+29140t^4+59568t^3+71604t^2+45792t+12096. $
Since $E_2''(v_0)<0$, maximizing the gain divided by $d^2$ shifts $rho$ by $-(E_4' (v_0) d^2)/(E_2'' (v_0))+O(d^4)$. Expanding the contacts gives $u_±$ and $w_+=(1-u_-)/(u_+-u_-)$. Interchanging the endpoints sends $w_+$ to $1-w_+$.

#pagebreak()

= 10  Protecting each branch outlet

Equal outlets uniquely maximize the lowest cold outlet among operating branches. Any change in a split with fixed total flow must increase the rate on at least one branch. On that branch the outlet falls strictly. This argument also covers changes that shut down other branches. The recovery and minimum-temperature objectives share an optimum precisely in the case of Theorem 1.

#tag[Operating requirement.] Set $0<m<r$ and require $R_i (u_i)>=m$ whenever $u_i>0$. Each branch has a unique cap $U_i>1$ at which $R_i (U_i)=m$. Every point on the straight path from the initial split to a feasible split obeys the same floor. The feasible set is compact and convex. Strict concavity gives a unique optimum with all rates positive by the reopening argument in Section 1. Write $G_m$ for its gain relative to the initial duty, and $G_0$ for the corresponding gain with no floor. For the moment drop the terminal ratio band.

For computation, use one common marginal price. On each branch maximize duty minus the price times the rate over the interval from zero to its cap. The total is continuous and nonincreasing in the price. It exceeds the budget at zero and vanishes at one. Any price that clears the budget gives the unique optimum by summing the separate inequalities.

== An exact range at prescribed initial rise

#claim[Theorem 6.] Fix $n>=2$ and $0<m<r<1$. Put
$ a=1-r, quad b=-log a, quad c=-log(1-m), quad d=b/r-1, quad f(u)=u(1-e^(-b/u)). $
As the plant varies, the optimal gains fill the interval
#eq[$ 0<=G_m<g(r,m):=a/r dot (f(s)-r)/(s-r), quad s=min(b/d,b/c). $]

For $u>1$ the envelope in Section 2 gives $m<=R_i (u)<f(u)/u$ on a feasible branch. Hence $u<b/c$. For the secant $D(u)=(f(u)-r)/(u-r)$,
$ (u-r)^2 D'(u)=r e^(-b/u)(b/u-d). $
Consequently $D(s)$ is the largest limiting slope. It lies strictly between 0 and 1. The line $r+D(s)(u-r)$ strictly dominates every feasible finite-unit response on either side of 1, using $F_i (u)<=min(u,r)$ for $u<=1$ and strict inequality at $u=r$. Summing this line gives the bound.

Approach $s$ through rates $1<v<s$. Use nominal weights $a/(v-r)$ and $1-a/(v-r)$ with rates $v$ and $r$. The limiting receiver has $f(v)/v>m$, so the approximations of Section 3 give feasible finite units arbitrarily close to both contacts. Proportional copies preserve the two maxima by concavity. Along the equipment path of Section 2 the capped maximum is continuous. Indeed the feasible graph is closed, and any feasible point becomes strictly feasible in temperature on moving slightly towards the reference. These two facts give upper and lower semicontinuity by compactness and continuity. The initial gain on this path is zero, proving the range. At $m=r$ the only feasible split is the reference.

#pagebreak()

= 11  A transition in the largest possible gain

Require each branch to keep at least the fraction $alpha$ of its initial cold temperature rise. Set $m=alpha r$ with $0<alpha<1$. Denote the supremum over equipment and initial rises by $G(alpha)=max_(0<r<1) g(r,alpha r)$. The maximum here is over $r$. The equipment limit in Theorem 6 remains strict.

#claim[Theorem 7.] The maximizing $r$ is unique. Write $b_*$ for the root in Section 2, $M(b)=b/(e^b-1)$, $H(b)=1-M(b)$ and $h_*=H(b_*)$. The largest gain remains unchanged up to
#eq[$ alpha_c=1-(e^(h_*)-1)/(e^(b_*)-1)=0.74478356750640376064 dots . $]
Above $alpha_c$ it decreases strictly to zero. It is continuously differentiable at the transition, with zero slope on both sides, and strictly concave for $alpha_c<alpha<1$.

== Where the two expressions meet

Keep the notation of Section 10 and write $delta=1-alpha$, $x=e^b-1$, $q=1-alpha r$, $h=b-c=log(1+delta x)$ and $k=M(b)$. Then $H=b-d$. Substitution in Theorem 6 gives
$ g(r,alpha r)=cases(
 g_0=(1-(1+d)e^(-d))/x quad & h>=H,
 g_1=(h-delta b)/(b+x h) quad & h<=H). $
The two expressions and their first partial derivatives agree at $h=H$ because the secant is stationary there. As functions of $b$, $h$ is strictly convex and $H$ is strictly concave. Both vanish at zero with slopes $delta$ and $1/2$. For $delta>=1/2$ only $g_0$ applies. Otherwise there is one positive crossing, with $g_1$ on its left.

== A single root above the threshold

Extend $g_1$ to all $b>0$. At fixed $delta$ use $h$ as a coordinate. Define
$ W=delta b-(h(q+h))/(1+h), quad T=((1+h)a)/((2+h)(1-e^(-h))). $
Direct differentiation gives
$ (b+x h)^2 partial_x g_1=(1+h)W, quad
 W_h=(h(1-q)(2+h))/(1+h)^2 (T-1), $
$ T_h/T=1/((1+h)(2+h))-q/delta-1/(e^h-1)<0, $
since $q>delta$. Thus $T$ decreases from infinity to zero. Starting at zero, $W$ first increases then decreases to minus infinity as $b=h-log delta+o(1)$. It has one positive root with negative derivative. If the crossing precedes $b_*$, the derivative there is positive and $g_0$ peaks at $b_*$. If it follows $b_*$, the derivative is negative and $g_1$ has already peaked at the root of $W$. Equality gives the stated transition.

#tag[Example.] At 90% retention the active formula gives a supremum of 5.95605%. This is a bound on achievable improvement after imposing the floor. The fraction of an individual plant’s potential improvement that survives the restriction is a separate quantity, treated in Section 13.

#pagebreak()

= 12  Curvature and the limit of full retention

We prove the remaining claims of Theorem 7. Above the threshold the stationary point depends analytically on $delta$ because it is a simple root. Subscripts on $W$ below specify a partial derivative. A dot denotes a total derivative in $delta$ along this root.

== Motion of the maximizing rise

At fixed $b$ set $P=(h M(h)+a(M(h)+h))/(1+h)$, so $W=delta x(k-P)$. If $a+h<1$ and $0<h<3/5$, convexity of $M$ gives $M(h)>1-h/2$ and $M'(h)> -1/2$. Hence
$ (1+h)^2 P_h=r M(h)+a+(a+h)(1+h) M'(h)
>(2-a-2h-h^2)/2>(1-h-h^2)/2>0. $
At $b=b_*$ these conditions follow from $h<=H(b_*)<3/5$, since $M(b)>a$ and Section 2 brackets $b_*$. Thus at $b_*$, decreasing $delta$ from the transition decreases $P$ and makes $W$ positive. The maximizing $b$ must be larger than $b_*$.

At fixed $h$, one has $partial_delta b=-r/delta$ and $partial_delta q=r^2/(1-e^(-h))$. Consequently
$ (partial_delta W)_h=b-r-(r^2 L(h))/(1+h)>b-r-r^2>0 $
along the root. Here $L(h)<1+h$, and $b-r-r^2$ is positive and increasing for $r>=0.7$. Thus $dot(h)>0$ and $h<3/5$ throughout. Since $h<H$ gives $a+h<1$, we may now use $P_h>0$ on the full root curve. Hence $(partial_delta W)_b=-(delta x^2 P_h)/(1+delta x)<0$ there. It follows that $dot(b)<0$ and $dot(k)>0$.

== Shape of the recovery bound

At stationarity $V(delta)=G(1-delta)$ has derivative $V'=k(1-k-h)/(k+h)^2>0$. Its partial derivatives as a function of $h,k$ are
$ partial_h V'=-(k(2-k-h))/(k+h)^3, quad
 partial_k V'=(h(1-h)-k(1+h))/(k+h)^3. $
Both are negative since $k=P$ implies $k(1+h)>h M(h)>h(1-h)$. Thus $V''<0$. At the transition $k+h=1$, so $V'=0$. On the active side $V''$ approaches $-k(dot(k)+dot(h))<0$, giving a quadratic departure from the plateau.

== Approach to full retention

For fixed $b>0$, $W/delta$ tends to $b-r>0$. Hence the root tends to infinity in $b$. Since $h$ stays bounded, $b=O(log(1/delta))$. At the root
$ h^2/delta=b(1+h)-r L(h), $
so $h$ tends to zero, $h^2 tilde.op delta b$ and $x h tilde.op b$. Therefore $delta e^(2b) tilde.op b$, $2b tilde.op log(1/delta)$ and $G(1-delta) tilde.op sqrt(delta/(2log(1/delta)))$.

The logarithmic correction can be substantial. Put $l=log(1/delta)$ and $p=log(l/2)$. Since $r L(h)=1+O(h)$, the root identity yields $delta e^(2b)=(b-1)(1+O(h))$. Taking logarithms twice by substitution gives $2b=l+p+O(p/l)$. Using $x h=b-1+O(b h)$ in $g_1$ yields
$ G(1-delta) = (sqrt(delta(b-1)))/(2b-1) (1+O(h)) = sqrt(delta/(2l)) (1-p/(2l)+O(p^2/l^2)). $

#pagebreak()

= 13  How much of a possible gain survives?

The last three sections bounded additional duty relative to initial duty. Now fix a plant and compare its two optima. Assume $G_0>0$. What fraction $eta=G_m/G_0$ of the possible improvement remains available when every active branch must deliver at least $m$?

#claim[Theorem 8.] Fix any $n>=2$. For $0<m<r<1$ put $b=-log(1-r)$ and $c=-log(1-m)$. Over all allowed plants with these data the exact range is
#eq[$ C(r,m)<eta<=1, quad C(r,m)=(m b/c-r)/(b-r)>1-m/r. $]
If only $alpha=m/r$ is prescribed, the exact range is $(1-alpha,1]$. We exclude the zero denominator throughout.

== A single unit at prescribed temperature

Write $h=k/nu$ and $t=h-k/u$. Put $E(t)=integral_0^1 e^(t q) dif q$ and $I(t)=integral_0^1 (1-q)e^(t q) dif q$, so $E=1+t I$ and $L(t)=1/E(-t)$. At a specified outlet $s in (0,1)$, the counterflow law gives
$ h=t+s/(1-s) L(t), quad u=k/(h-t), quad F(infinity)=k/L(h). $
The right side of the first equation increases from minus infinity to infinity in $t$. Its unique solution $t_s (h)<h$ decreases strictly with $s$. Consider the relative duty still available at this outlet as the flow increases to infinity,
$ D_s (h)=1-(s L(h))/(h-t_s (h))>0. $
Positivity also follows directly from $(1-D_s)=L(h)/(h+1/E(t))$ and $E(t)<E(h)$.

== Comparing residuals

With $t=t_s (h)$ and $t'=1/(1+(s L'(t))/(1-s))$, differentiation gives
$ (dif log(1-D_s))/(dif h)=I(h)/E(h)-I(t)/(1+h I(t))
=(I(h)-I(t))/(E(h)(1+h I(t))). $
Here $L'/L=I/E$ and $(1-t')/(h-t)=I(t)/(1+h I(t))$. Using $E=1+t I$ once more gives
#eq[$ -(dif log D_s)/(dif h)=L(h)/(h+E(h) I(t)/E(t) dot (h-t)/(I(h)-I(t))). $]
Both ratios in the product in the denominator decrease strictly with $t$. Indeed $I(t)/E(t)$ is the secant slope of $L$ between 0 and $-t$, with the continuous value at zero. The second ratio is the reciprocal slope of a secant of $I$, which is strictly convex by its integral. Thus $D_m/D_r$ decreases strictly with $h$. At $h=0$, $t_s=-b_s$ with $b_s=-log(1-s)$, and $D_s (0)=1-s/b_s$. It follows that $1-(D_m (h))/(D_r (h))>C(r,m)$ for finite hot feeds. Finally $(D_s (0))/s$ is the secant slope of $L$ from 0 to $b_s$. It increases strictly from $1/2$, proving the last strict inequality and the limit as $r$ tends to zero with $m=alpha r$.

#pagebreak()

= 14  A feasible split and the exact range

Let $C=C(r,m)$. The single-unit result says that the cap $U_i$ satisfies
$ F_i (U_i)-F_i (1)>C[F_i (infinity)-F_i (1)]. $
For any proposed nonnegative split $u$ of the same total flow, including one that closes branches, set
#eq[$ q_i=min(U_i,1+C(u_i-1)), quad
 y_i=q_i+gamma max(1-q_i,0). $]
The weighted sum of the $q_i$ is at most 1. Return the missing amount to the reduced branches by choosing a common $gamma in [0,1]$ to make $sum_i w_i y_i=1$. Such a value exists since $gamma=1$ takes every branch at least to 1. No cap is exceeded and every rate is positive.

== Heat guaranteed on each branch

If the minimum selects the cap, the single-unit inequality applies. Otherwise strict concavity at the interpolated point gives
$ F_i (y_i)>=(1-C)F_i (1)+C F_i (u_i), $
with strict inequality whenever $u_i!=1$. Increasing $q_i$ to $y_i$ preserves the bound. Sum it for the unrestricted optimum to obtain $G_m>C G_0$. For a given proposal the same construction works simultaneously for every strictly positive vector of heat prices. Even for unequal initial rises $r_i$ and individual floors $0<m_i<r_i$, one can take $C=min_i C(r_i,m_i)$ in this construction.

== Why neither endpoint can be improved

Take a receiving weight $w$ tending to zero and use the two uniform approximations of Section 3 with error below $w^3$. A donor running at $r$ permits the receiver to run at $v=r+(1-r)/w$. Thus $r G_0>=w(f(v)-r)-w^3$. With the floor, the receiver cap is less than $b/c$ by Section 10 and its duty there is less than $m b/c$. At every rate the donor contributes at most $r+w^3$ per unit of its nominal weight. Therefore
$ C<eta<=(w(m b/c-r)+w^3)/(w(f(v)-r)-w^3) arrow.r C. $
The positive increment shrinks along this sequence since $f(v)<=b$. Proportional splitting preserves both optima. For any target above $C$ choose an example below the target. Scale every nominal log terminal ratio $z_i$ by the same factor $tau in [0,1]$, keeping $r$ and the weights fixed. For every $tau>0$ the unrestricted increment is positive by Theorem 1. The optimizer varies continuously by compactness and uniqueness. At zero it equals the reference, hence for small positive $tau$ it meets all floors strictly and $eta=1$. Continuity on the remaining path gives the entire interval. Letting $r$ decrease at fixed $alpha$ completes Theorem 8.

#tag[Table 1 revisited.] At $r=0.7$ and $m=0.63$, the first plant can recover about 4.346 of the possible 5.649 additional kW. It retains 76.93% of the improvement. From $r,m$ alone one can guarantee just over 12.47839%.

#pagebreak()

= 15  When both temperature limits apply

Return to $1<c<=sqrt(2)$ and $d=log c$. At the initial split every terminal ratio lies in $[1/c,c]$. Also require every operating branch to retain a fraction $0<=alpha<1$ of its initial cold rise. Here the extra restriction is imposed on a temperature, while the objective sums duties.

#claim[Theorem 9.] For every fixed number of branches $n>=2$ the largest gain $G_d (alpha)$ is attained. A unique two-unit plant attains it, up to proportional subdivision, relabeling and common scaling. It has opposite initial ratios $1/c,c$. The gain stays constant until the new floor reaches the final cold rise of the unrestricted receiver in this band. It then decreases continuously and strictly to zero. On the active interval it is strictly concave (Section 19). For $c=sqrt(2)$ the transition occurs at
#eq[$ alpha_d=0.96561343645217238316 dots . $]

== The band still holds throughout the motion

First solve the problem with the outlet floor on fixed equipment. Every donor is below its cap. Donors have a common final marginal $p$ and every receiving marginal is at least $p$, by considering a small return flow. If a change occurs, then $r^2 L'(ell)<p<r^2 L'(h)$ for the initial extremes $ell,h$ of the log ratios. Since a receiver has $R<r$, its final log ratio exceeds $ell$. A donor has $R>r$ and ends below $h$. Since each log ratio moves monotonically, Lemma 3 still holds. On the straight path the cold rise is also monotone on each unit.

The endpoint substitutions in Section 4 raise duty at each fixed adjusted rate, hence preserve the minimum temperature. Matching transfers again reduces the problem to two terminal ratios. Keep the notation $lambda,x,y,P_±,A_±,S$ of Section 4 and put $A=A_- (y)$ and $delta=1-alpha$. The donor automatically meets the floor. The receiver gives the only new inequality,
#eq[$ R_"rec"/r=(1-lambda y)/(1-lambda y A/(1+lambda)), quad
 B=lambda y (1+lambda-alpha A)/(1+lambda)<=delta . $]
We use $B$ for the expression on the left of the inequality in Sections 15–18. The gain is $G=(lambda x y)/((1+lambda)(x+y)) S$. Section 16 proves $lambda<1$ even under this restriction. In that case both endpoint units are physical. On the closed box of Section 5 the gain extends continuously by zero at any vanishing coordinate. At the far boundary of either rate coordinate the donor has strictly higher marginal than the receiver, and returning some flow raises duty and relaxes the floor. The positive maximum therefore lies in the open box. The temperature inequality may bind.

#tab((1.4fr,1fr,1fr),[Quantity],[Donor],[Receiver],
 [Initial cold rate],[0.346736989],[0.653263011],
 [Hot rate],[0.325589678],[0.719337232],
 [Conductance],[1.850167848],[2.464813292],
 [Final cold rate],[0.334701654],[0.665298346],
 [Final cold rise],[0.836640096],[0.810309160])
#cap[*Table 5.* A strictly feasible pair within $10^(-68)$ of the optimum at $c=sqrt(2)$ and $alpha=0.99$. The transfer is 1.20353% of total cold flow. Initial log ratios are exactly $-d$ and $d$. The interval certificate uses unrounded data.]

#pagebreak()

= 16  Excluding low initial temperatures

The test plant in Section 5 can violate a stringent temperature floor. We need a comparison that still excludes $lambda>=1$ in this case. Define scaled movements, distinct from the bounds in Section 4, by
$ t=delta/d, quad X=(2lambda x)/((1+lambda)d), quad Y=(2lambda y)/((1+lambda)d), quad
 G/d^2=(X Y)/(2(X+Y)) dot S/d. $

== Upper bounds for $lambda>=1$
Multiply $C_D,C_R$ from Section 5 by $(1+lambda)/(2lambda)$. Both products increase for $lambda>=1$. Using also the new constraint gives
$ S/d<=1/3-0.355 X-0.443 Y, quad
 Y<=(2t)/(1+lambda-alpha A)<1.388t. $
When $t>=0.101$, use the test $lambda=0.4$, $x=y=0.38d$. It is feasible already at $delta=0.101d$, since
$ B/d<=0.4 dot 0.38 [1-(1-0.101 dot 0.347) 0.5/1.4]<0.101. $
The gain exceeds $0.0088d^2$, above the upper bound in Section 5.

== A comparison at every higher floor
Suppose $0<t<=0.101$. Set $lambda=0.4$, $Y=2.1t$ and $X=sqrt(0.82Y)-Y$. This gives $0<x,y<0.38d$ and $2/(1+lambda-alpha A)>2.1$, so the pair is feasible. The donor and receiver secant errors are at most $0.099x,0.084y$, respectively, by Section 5. The two coefficients of $lambda q$ in that section are bounded above by $0.322$ and $0.336/0.978$. Since $x/d=(7X)/4$ and $y/d=(7Y)/4$, it follows that
$ S/d>0.328-0.400(X+Y). $

For any fixed $Y$ with $C>b Y$ and $a,b>0$, maximize $(X Y(C-a X-b Y))/(2(X+Y))$ over $X>0$. The maximum and its location are
$ W(Y)=Y/2 (sqrt(C+(a-b)Y)-sqrt(a Y))^2, quad X=sqrt(Y(C+(a-b)Y)/a)-Y. $
This value increases for $Y<C/(2sqrt(b)(sqrt(a)+sqrt(b)))$. Thus the upper bound uses $Y=1.388t$ with $(C,a,b)=(1/3,0.355,0.443)$. The test uses $Y=2.1t$ with $(0.328,0.4,0.4)$.

Divide both bounds by $t/2$ and take square roots. The test lower bound exceeds the upper bound for low initial temperatures by more than
#eq[$ 0.149-0.503 sqrt(t)+0.124 t>0. $]
Here we used $sqrt(1/3-0.088Y)<=1/sqrt(3)-0.076Y$. The quadratic decreases in $sqrt(t)$ up to $t=0.101$. All the rounded comparisons are checked with rational intervals. This completes the exclusion for all $d$ and $alpha$ in Theorem 9.

#pagebreak()

= 17  A supporting inequality for both limits

Use the log coordinates $u=log lambda$, $v=log x$, $w=log y$. Section 6 proves strict concavity of $S$ on this box. The additional temperature constraint needs a separate argument.

#claim[Lemma 10.] For any $0<=mu<=1$, the function $J=log G-mu log B$ is strictly concave on the convex region $S>0$ within the log box.

Write the function as
$ J &=(1-mu)[u-log(1+e^u)]-mu w-log(e^(-v)+e^(-w))+log S\
 &-mu log(e^u+1-alpha A(e^w)). $
The only term needing verification is the last. As in Section 6 let $A'=-j$ and $y j'=k-2j$. The second derivative in $w$ of $log(1-alpha A(e^w))$ is
$ (alpha y[(k-j)(1-alpha A)-alpha y j^2])/(1-alpha A)^2>=0. $
Indeed $0.442(0.132-0.084)>0.83 dot 0.084^2$ by Table 2. The logarithm of the sum of the exponentials of two convex functions is convex. This proves the lemma, with strictness contributed by $log S$.

== The correct multiplier lies in this interval

At a binding cap $partial_w log B=1+(alpha y j)/(1+lambda-alpha A)>=1$. The constraint is regular, so a nonnegative Lagrange multiplier exists. At the same time
$ partial_w log G=x/(x+y)+y S_y/S<1, $
because both $A$ and the relative receiver rise in Section 15 decrease with $y$ and have negative derivatives. Hence $mu<1$. For slack constraints take $mu=0$. Any feasible stationary point of $J$ satisfying complementary slackness now gives a unique maximum of $G$ by the lemma. As in Section 7, equality in every transfer requires the same pair.

Until the floor reaches the original receiver rise the maximizing pair is unchanged. Above this threshold the constraint binds, since an interior slack solution would be the original pair. Two distinct such floors cannot have the same maximum. The tighter solution would also maximize at the looser floor without binding. Continuity follows by compactness and the option to return a small fraction of the transfer.

== A certificate without rounding the stationary point
For a strictly feasible trial $z$ with $G(z)>10^(-9)$ and any maximizer $z_*$, all three untransformed coordinates exceed $10^(-9)$ and are below 1, since $S<1$. Their log coordinates differ by less than 21. The tangent bound on $J$ thus gives
$ 0<=log(G(z_*)/G(z))<=21 norm(nabla J(z))_1+mu(delta/B(z)-1). $
This upper bound also works for approximate multipliers in the permitted interval.

#pagebreak()

= 18  A finite slope under a terminal ratio limit

Fix $d>0$ in the range of Theorem 9. A terminal band changes even the order of the worst improvement near full retention. Let
$ p=L'(d), quad D=1-p, quad Delta=2p-1, quad j_0=(L(d)L''(d))/2, quad
 kappa=(j_0/(Delta D^2))^(1/3). $
As $delta=1-alpha$ tends to zero,
#eq[$ G_d (1-delta)=Delta/D delta [1-3kappa delta^(1/3)+O_d (delta^(2/3))]. $]
At $d=log sqrt(2)$ the leading coefficient is $0.260050373073678 dots$. This gives the finite left derivative $-Delta/D$ at full retention. Without the band Section 12 gives an infinite one-sided slope in magnitude.

== Three competing errors

By Section 15,
$ G/delta<=x/(x+y) dot S/(1+lambda-alpha A)<=Delta/D. $
At the optimum near full retention the first inequality is an equality. Write $epsilon=delta^(1/3)$, $lambda=epsilon l$ and $x=epsilon X$ for fixed positive $l,X$. Solving $B=delta$ gives $y=epsilon^2 Y$ with $Y=1/(l D)+O_d (epsilon)$. Indeed $B$ increases strictly in $y$ and $B/delta$ has leading term $l D Y$. Since $A_+ (x)=1-p+j_0 x+O_d (x^2)$, substitution yields
$ (G D)/(delta Delta)=1-epsilon[l/D+(j_0 X)/Delta+1/(l D X)]+O_d (epsilon^2), $
uniformly when $l,X$ stay in compact positive intervals. This already gives a trial with ratio $1-O_d (epsilon)$.

At the optimizer, the three factors $x/(x+y)$, $S/Delta$ and $D/(1+lambda-alpha A)$ are each at most one. Each must consequently be at least $1-O_d (epsilon)$. Thus $lambda=O_d (epsilon)$ and $y/x=O_d (epsilon)$. The inequality $S<=Delta-0.082L(d)x$ also gives $x=O_d (epsilon)$. Since $delta=B<=lambda y$, both $lambda$ and $x$ are bounded below by positive multiples of $epsilon$. This justifies the same expansion for the true optimum.

The three bracketed terms have product $kappa^3$. Their sum has unique minimum $3kappa$ at $l=D kappa$ and $X=(Delta kappa)/j_0$. This proves the expansion as well as convergence to these scaled coordinates. In particular $Y$ tends to $1/(D^2 kappa)$. Although both terminal ratios remain at the two prescribed endpoints initially, the nominal rise tends to one. A terminal ratio bound does not impose a positive lower bound on either absolute gap.

== How the marginal value changes

For a binding floor the price $mu$ in Section 17 tends to 1. Indeed $y/x$ tends to zero, $S$ tends to $Delta>0$ and $S_y$ stays bounded. Hence both log derivatives in the expression $mu=(partial_w log G)/(partial_w log B)$ tend to 1. The negative definite Hessian of $J$ and the regular constraint give a nonsingular bordered system. Differentiation on the active curve yields
$ (dif log G_d)/(dif delta)=mu(1/delta-A/(1+lambda-alpha A)). $
Thus the derivative with respect to $delta$ also tends to $Delta/D$. The plant giving the largest gain changes as the floor rises. The limiting laws do not describe repeated adjustments to one plant.

#pagebreak()

= 19  Concavity over all active floors

Set $V(delta)=G_d (1-delta)$ and $delta_0=1-alpha_d$. Above this allowed drop the floor no longer changes the optimum. We show that $V$ is strictly concave for $0<delta<delta_0$.

== A support independent of the prescribed floor

Use $z=(u,v,w)$ as in Section 17. Write $h=1-A$, $theta=lambda/(1+lambda)$, $T=y A$, $E=1-theta T$. The actual relative fall on the receiving branch is
$ C=1-R_"rec"/r=(theta y(lambda+h))/E, quad B-delta=E(C-delta). $
At a binding floor $nabla log B=E nabla log C$. Put $nu=E mu in [0,1)$. The log objective with this multiplier is
$ J_nu=(1-nu)log theta-nu w-log(e^(-v)+e^(-w))+log S-nu[log(lambda+h)-log E]. $
Its Hessian is negative definite for every $0<=nu<=1$ if the last bracket is convex.

Here $g=partial_w log h=(y j)/h>0$ with $g_w>0$ by Section 17 at $alpha=1$. Write $b=A-y j=L'(d-L(-d)y)$. Thus $0.442<b<0.558$, $T_w=y b$ and $T_(w w)=y(b-y k)>0$. In direction $(s,t)$ for $(u,w)$ the Hessian form of $log(lambda+h)$ is at least $a(s-g t)^2$ with $a=(lambda h)/(lambda+h)^2$. For $-log E$ the first diagonal entry is nonnegative since $theta_(u u)>=0$. Its mixed entry is $m=(theta_u T_w)/E^2>0$ and its other diagonal entry is $n>=(theta T_(w w))/E$. Table 2 yields
$ m^2/(a n)<=((lambda+h)^2)/((1+lambda)^3 h) dot (y b^2)/(b-y k) dot 1/E^3
 <(0.601 dot 0.617)/0.453<1. $
The first factor peaks at $lambda=2-3h$, giving $4/(27h(1-h))$ for $0.442<h<=0.5$. The second increases in $y,k$ and, since $b>2y k$, also in $b$. Use $y<0.83$, $k<=0.167$, $b<0.558$ and $E>1-(0.83 dot 0.558)/2$. Finally
$ a(s-g t)^2+2m s t+n t^2=a(s-g t+(m t)/a)^2+(n+2g m-m^2/a)t^2. $
The last coefficient is positive. This proves convexity of the bracket.

== A strictly decreasing elasticity

Let $q=log delta$, $H= -nabla^2 J_nu$, $b_0=nabla log C$ and $Q=b_0^"T" H^(-1)b_0>0$. The last component of $b_0$ exceeds one. The bordered stationary system is nonsingular. Analytic continuation along the unique active optimum is therefore valid. Differentiating in $q$ gives
$ H dot(z)=-b_0 dot(nu), quad b_0^"T" dot(z)=1, quad
 (dif log V)/(dif q)=nu, quad dot(nu)=-1/Q. $
In the active region $nu>0$, since zero would give the original unconstrained optimum. Consequently
#eq[$ V'=(nu V)/delta>0, quad V''=V/delta^2 (-1/Q+nu^2-nu)<0. $]
At the transition the same system is regular with $nu=0$. Thus $V$ is continuously differentiable across the join, with unequal second derivatives on the two sides.

#pagebreak()

= 20  The size of both endpoint corrections

== Leaving the plateau

Let $Q_0$ be the value of $Q$ in Section 19 at the transition. Write $V_0=V(delta_0)$. Taylor expansion from the active side gives
#eq[$ V_0-G_d (alpha)=C_0 (alpha-alpha_d)^2+O_d ((alpha-alpha_d)^3), quad
 C_0=V_0/(2delta_0^2 Q_0). $]
Here $alpha>alpha_d$. At the unconstrained optimum the gradient of $G$ vanishes. Thus in any regular coordinates we can also use $C_0=1/(2 b_1^"T" H_0^(-1)b_1)$, where $H_0= -nabla^2 G$ and $b_1=nabla C$. The binary interval check uses this expression with the physical effectiveness law differentiated twice.

== Approaching full retention

Return to Section 18 and put $J=j_0$, $K=(L(-d)L''(d))/2$, $H_1=(L(d)^2 L'''(-d))/6$ and $Y_0=1/(l D)$. On dividing $B=delta$ by $epsilon^3$ the derivative with respect to $Y$ at zero is $l D>0$. The solution is analytic, with $Y=Y_0(1-(l p)/D epsilon)+O_d (epsilon^2)$. The two secants have removable singularities. Thus
$ A_+ &= D+J epsilon X+H_1 epsilon^2 X^2+O_d (epsilon^3), \
 A_- &= p-K epsilon^2 Y_0+O_d (epsilon^3), \
 S &= Delta-J epsilon X-epsilon^2 (H_1 X^2+K Y_0+l X D p)+O_d (epsilon^3). $

Form $P=(G D)/(delta Delta)$ by multiplying the three factors in Section 18. Then $(1-P)/epsilon$ extends analytically to zero. Its leading term, the bracket in Section 18, has Hessian $kappa mat(2,1;1,2)$ at its minimum in the coordinates $(log l,log X)$. The optimum thus has an analytic continuation in $epsilon$ by nonsingularity and the convergence already proved. Its displacement of order $epsilon$ affects $P$ only at third order, because the leading objective is stationary.

At the limiting coordinates $Y_0/X=kappa$. In order, the three factors each start with $1-kappa epsilon$. Their respective coefficients of $epsilon^2$ are
$ kappa^2 (1+p), quad -(H_1 X^2+K Y_0+l X D p)/Delta, quad kappa^2-(K Y_0)/D. $
Multiplication gives the next term,
#eq[$ V(delta)=Delta/D delta [1-3kappa delta^(1/3)+C_2 delta^(2/3)+O_d (delta)], $]
$ C_2=kappa^2 (5+p-(p K)/(D J)-(H_1 Delta)/J^2-(D^2 p)/J). $
Termwise differentiation gives $V''(delta) tilde.op -(4kappa Delta)/(3D) delta^(-2/3)$. At each fixed positive bandwidth the slope has a finite limit while the magnitude of the curvature diverges.

#tab((1.5fr,1fr,1fr,1fr),[Ratio limit],[$C_0$],[$kappa$],[$C_2$],[$sqrt(2)$],[0.3387497614],[1.6292851299],[9.3282002477])
#cap[*Table 6.* Coefficients for gains and retentions expressed as fractions. Entries are rounded. The asymptotic expansion is for fixed positive $d$.]

#pagebreak()

= 21  Two ways to bound the gain without an optimizer

#claim[Corollary 11.] Fix a positive bandwidth as in Theorem 9. Let $z$ be the unique root in $(0,1)$ of
#eq[$ (1-z)^3=27kappa^3 delta z^2, quad 0<delta<=1. $]
Then $V(delta)<(Delta delta)/D dot z$. This elementary bound has the same leading term and first correction as the exact optimum. One may also take the smaller of this estimate and the plateau bound, retaining a non-strict inequality for the plateau.

== Proof by three positive terms

Consider a positive endpoint pair with actual relative temperature drop $C$ as in Section 19. Set
$ R=y/x, quad U=(j_0 x)/Delta, quad W=(1+lambda-(1-C)A)/D, quad P=(G D)/(C Delta). $
Then $W-1>=lambda/D$. Section 5 shows $L''(t)>=L''(d)$ for $abs(t)<=d$, so $A_+>=D+j_0 x$ and $S<Delta-j_0 x$. At the floor corresponding to drop $C$,
$ C=(lambda y D W)/(1+lambda), quad P(1+R)W=S/Delta<1-U. $
Subtract $P$ from both sides after expansion. This leaves
$ 1-P>U+P(W-1)+P R W>=3(kappa^3 C P^2)^(1/3), $
since $U R W(W-1)>=kappa^3 C(1+lambda)$. At a fixed gain, $P$ and $C P^2$ each vary as $1/C$. Hence the inequality remains strict on replacing $C$ by any $delta>=C$. Apply this to the maximizing pair. The root has expansion $z=1-3kappa delta^(1/3)+O_d (delta^(2/3))$. At $c=sqrt(2)$ and $alpha=0.9999$ this gives 0.002091% rounded up, within 1.46% of the true maximum in relative terms.

== A certified interval for every intermediate floor

For $c=sqrt(2)$ take any trial $z_t$ in the log box with $G_t>10^(-14)$, drop $C_t$ and multiplier $0<=nu<=1$. The companion table verifies $V(10^(-12))>10^(-14)$. Thus for $delta>=10^(-12)$ the distance in log coordinates to the optimum is below 35 by the argument in Section 17. With $e=35 norm(nabla J_nu (z_t))_1$, concavity and a tangent to the power function imply
$ V(delta)<=G_t exp(e) (delta/C_t)^nu <=G_t exp(e) [1-nu+nu delta/C_t]. $

Take the minimum of these lines and use chords through feasible lower estimates for the lower bound. Without a band, use Section 12 and ordinary tangents instead. The largest ratio of the smaller of two adjacent upper lines to a positive lower chord occurs at a subinterval endpoint or the crossing of the lines. Exact comparisons over all subintervals give relative gaps below 0.01% for both curves. The single point $delta=0$ is exact.

#tab((1.35fr,1fr,1fr,1fr),[Terminal ratios],[Nodes],[Relative gap],[Inverse tests],
 [Unrestricted],[1,020],[≤ 73 ppm],[8],
 [Ratio limit $sqrt(2)$],[934],[≤ 96 ppm],[6])
#cap[*Table 7.* Bounds on the relative difference between the upper and lower estimates over $10^(-12)<=delta<=1$. For each inverse test a sufficient floor and the failure one grid step below are certified. One step is one millionth of a percentage point.]

#pagebreak()

= 22  How restrictive must a temperature floor be?

#image("fig/retention.png",width:100%)
#cap[*Figure 2.* Optimal improvement relative to the initial duty. Open markers denote unattained suprema, filled markers attained maxima. Diamonds mark 99% retention. Scales differ. Lines are monotone cubic interpolants through the certified points and the exact plateaus and endpoints. Some closely spaced markers are omitted. The curves guide the eye only.]

#tab((1.05fr,1.45fr,1.25fr),
 [Minimum rise],[No ratio limit],[Ratio limit $sqrt(2)$],
 [90%],[5.95604554%],[0.11156700%],
 [95%],[4.69989020%],[0.11156700%],
 [97%],[3.81708092%],[0.11086084%],
 [98%],[3.19231751%],[0.10223748%],
 [99%],[2.30601752%],[0.07673444%],
 [99.5%],[1.63728180%],[0.05116161%],
 [99.9%],[0.71198139%],[0.01548692%],
 [99.99%],[0.20841580%],[0.00206042%])
#cap[*Table 8.* Values in percent, rounded to eight decimal places. Column 1 gives the floor relative to each branch’s original rise. Columns 2 and 3 use total initial recovery as their denominator.]

== A tolerance of one part in a thousand

Suppose the initial duty is 1 MW. To guarantee that no admissible change can add as much as 1 kW, it suffices to retain at least *99.997454%* of the cold rise on each branch without a ratio limit. With the ratio limit of $sqrt(2)$, *98.137983%* suffices. Each threshold is rounded up. Lowering either by one unit in its last place admits equipment that exceeds the tolerance.

The bound can also inform a decision to keep the initial split. It rules out a large benefit from redistribution under the stated restrictions. It does not predict the pumping cost, the robustness of control or the actual gain for a given plant.

#pagebreak()

= 23  Evidence and prior work

#tag[What the comparison tests.] Early work normalized temperature rises \[1\], retained the slope of the outlet response \[2\], or proposed equal outlets with common inlets and equal weights \[3, 4\]. With a common inlet and constant heat capacity the marginal contribution of a path at rate $w$ is $T(w)+w T'(w)$ when temperatures are measured from the cold inlet. Equal outlets cancel the first term in the comparison. Theorem 1 characterizes equality of the remaining terms for the counterflow law.

Jäschke and Skogestad \[5\] treat two adjustable splits and a hot outlet constraint. Other work considers flow limits \[4\], fouling \[6, 7\], entransy \[8\] or annual design costs with and without isothermal mixing \[9\]. Bernardino et al. \[10\] study branch outlet ceilings and changes of active constraints. Here we bound the improvement possible with fixed hardware, one adjustable split and a common floor on cold temperature rise.

== Reproduction
#tab((1fr,1.7fr),
 [Companion source],[Scope],
 [Outlet Lean modules],[Theorem 1 including equal capacity rates.],
 [Extreme Lean modules],[Existence, Theorem 2 with sharpness, numerical bounds and Lemma 3.],
 [#raw("confirm.py")],[Section 2, Table 1. #raw("curve_check.py") checks Fig. 1.],
 [#raw("hessian.py") and #raw("hessian_crosscheck.py")],[Two exact checks of Table 3. The second also verifies Section 5.],
 [#raw("verify.py") in the band study],[The extremal plant and maximum in Section 7.],
 [#raw("series.py")],[Symbolic identities for Section 9.],
 [Floor and Fixed Lean modules],[Theorem 6, the transition criterion in Theorem 7 and Theorem 8.],
 [Floor and joint certificates],[Both #raw("certify.py") programs, #raw("audit.py"), #raw("coefficients.py") and #raw("certify_curve.py") check Sections 11–22 numerically.])
#cap[Lean 4.19.0 and Mathlib v4.19.0. Formal proofs start from the counterflow law. Other arguments, including both finite-band optima and asymptotic expansions, use analysis and separate computations.]

== References
#set text(size:10.08pt)
#set par(leading:0.44em,spacing:0.53em,justify:false)
\[1\] L. D. Kleiss. Equalization of loads on heat exchangers. #link("https://patentimages.storage.googleapis.com/3d/87/2c/30af8eef41e87f/US3167113.pdf#page=3")[US 3,167,113], 1965, col. 2, Eq. (1).

\[2\] E. A. Weiss. Automatic control systems for optimizing heat transfer to a fluid flowing through parallel connected heat exchangers. #link("https://patentimages.storage.googleapis.com/1e/9f/c0/28804c3d2778a0/US3322938.pdf#page=10")[US 3,322,938], 1967, cols. 2 and 6.

\[3\] G. L. Funk. Control of heat transfer from heat exchangers in parallel. #link("https://patentimages.storage.googleapis.com/af/56/62/6140180aeb4c54/US4381814.pdf#page=4")[US 4,381,814], 1983, col. 2, Eqs. (1)–(3).

\[4\] L. W. Heavner III. Heat exchange network heat recovery optimization in a process plant. #link("https://patentimages.storage.googleapis.com/a9/60/54/1f3b068c5d5879/US20110054703A1.pdf#page=17")[US 2011/0054703 A1], 2011, paragraphs 0047, #link("https://patentimages.storage.googleapis.com/a9/60/54/1f3b068c5d5879/US20110054703A1.pdf#page=18")[0052].

\[5\] J. Jäschke, S. Skogestad. Optimal operation of heat exchanger networks with stream split: Only temperature measurements are required. _Computers & Chemical Engineering_ 70 (2014) 35–49. #link("https://skoge.folk.ntnu.no/publications/2014/jaschke-hen-paper-cce-morari-issue/impress.pdf#page=9")[Figs. 10–11]. #doi("10.1016/j.compchemeng.2014.03.020")

\[6\] M. Trafczynski et al. Energy saving potential and the efficacy of using different control strategies for the heat exchanger network operation. _Chemical Engineering Transactions_ 70 (2018) 823–828. #doi("10.3303/CET1870138")

\[7\] M. Trafczynski, M. Markowski, K. Urbaniec. Energy saving potential of a simple control strategy for heat exchanger network operation under fouling conditions. _Renewable and Sustainable Energy Reviews_ 111 (2019) 355–364. #doi("10.1016/j.rser.2019.05.046")

\[8\] X. Cheng, X. Liang. Application of entransy optimization to one-stream series-wound and parallel heat exchanger networks. _Heat Transfer Engineering_ 35 (2014) 985–995. #doi("10.1080/01457632.2013.863042")


\[9\] K.-M. Björk, T. Westerlund. Global optimization of heat exchanger network synthesis problems with and without the isothermal mixing assumption. _Computers & Chemical Engineering_ 26 (2002) 1581–1593. #link("https://users.abo.fi/twesterl/some-selected-papers/39.%20CACE-KMB-TW-2002.pdf#page=8")[Table 1, Example 2]. #doi("10.1016/S0098-1354(02)00129-1")

\[10\] L. F. Bernardino, D. Krishnamoorthy, S. Skogestad. Optimal operation of heat exchanger networks with changing active constraint regions. _PSE 2021+_, Kyoto, 2022. #link("https://skoge.folk.ntnu.no/publications/2022/bernardino_pse2021-2022-HEX-with-changing-constraints/Bernardino_etal_PSE_2021_final.pdf#page=2")[Section 2].
