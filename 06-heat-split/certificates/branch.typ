#set document(title:"Heat recovery under a lower bound on every cold outlet",keywords:("heat recovery","counterflow","flow split","outlet temperature","extremal distributions"))
#let ink=rgb("#122c40")
#let teal=rgb("#00776f")
#let blue=rgb("#125987")
#let muted=rgb("#405d71")
#let sans="Arial"
#set page(width:210mm,height:297mm,margin:(x:18mm,top:21mm,bottom:21mm),fill:none)
#set text(font:"Libertinus Serif",size:12.6pt,fill:ink,lang:"en")
#set par(justify:true,leading:0.77em,spacing:1.06em)
#show heading.where(level:1): it=>block(above:0.85em,below:0.86em)[#text(font:sans,size:16.8pt,weight:"bold")[#it.body]]
#show heading.where(level:2): it=>block(above:1em,below:0.54em)[#text(font:sans,size:11.4pt,weight:"bold",fill:teal)[#it.body]]
#let tag(body)=text(weight:"bold",fill:teal)[#body]
#let claim(body)=text(weight:"bold",fill:blue)[#body]
#let cap(body)=block(above:4pt,below:8pt)[
  #set text(font:sans,size:9.65pt,fill:muted)
  #set par(justify:false,leading:0.55em)
  #body]
#let tab(cols,..items)=block(width:100%,above:8pt,below:8pt)[
  #set text(font:sans,size:10.25pt)
  #set par(justify:false,leading:0.5em)
  #table(columns:cols,align:(i,j)=>if i==0 or cols.len()==2 {left} else {right},inset:(x:6pt,y:6.55pt),
    stroke:(i,j)=>(bottom:if j==0 {0.65pt+teal} else {0.35pt+rgb("#bdccd6")}),
    fill:(i,j)=>if j==0 {rgb("#e5f2f2")},..items)]
#show link: it=>text(fill:blue)[#it]
#let doi(d)=box(link("https://doi.org/"+d)[doi:#d])
#let eq(body)=block(width:100%,inset:(x:7pt,y:3pt),stroke:(left:1.75pt+teal),fill:rgb("#eff7f7"),above:8pt,below:8pt)[#align(center,body)]

#let pos(z)=$lr((#z))_+$
#let ss(body)=block(above:7pt,below:8pt,inset:(x:10pt,y:7pt),width:100%,fill:rgb("#f0f5f7"))[#body]
#let pp()=pagebreak()

#let cv=math.op("cl")
#block(above:0pt,below:12pt)[
  #set par(justify:false,leading:0.32em)
  #text(size:24.5pt,weight:"bold")[Heat recovery under a lower bound \ on every cold outlet]
  #v(4pt)
  #text(font:sans,size:11.3pt,fill:teal)[The worst retained increment at a prescribed unconstrained gain]
]
#v(6pt)
#tag[Abstract.] A parallel bank of counterflow exchangers starts with equal cold outlet temperatures. Redistribution of a fixed cold feed can increase total duty. If the attainable increase is known, how much of it can still be recovered when every active branch must meet a temperature floor?

We minimize the second optimum over banks having the specified first optimum. Whenever a loss is possible, every minimizing finite mixture of limiting devices uses both a constant-temperature source and a saturated exchanger. At most one additional finite device is needed. We give the exact two-device curve and a two-variable formula for arbitrary banks. The gains requiring a third type form at most one interval. Within that interval, the loss vanishes cubically at its upper end. At the other end either the slope changes immediately or a tangent segment precedes the change. We certify examples of both behaviors.

#v(6pt)
#image("fig/branch-loss.pdf",width:100%)
#cap[#tag[Figure 1.] Nominal rise $r=0.99$, minimum rise $m=0.50$. The inlet duty scale is the total cold heat-capacity rate times the common inlet temperature difference. Shading shows the chord and tangent bounds on worst loss at plotting precision. The dashed trace connects numerical trials. The blue curve continues along the horizontal axis.]

#v(5pt)
#ss[#tag[Why branch count matters.] At an unconstrained gain of 0.0044 on this scale, every pair can recover the full gain. A third branch permits a loss approaching 2.175 parts per million of the inlet scale, or about 494 parts per million of the gain.]

#v(12pt)
#cap[Research manuscript  ·  27 December 2026  ·  Analytical results and reproducible interval calculations. The model keeps conductance fixed during redistribution.]
#pp()
= Definitions and main results

Each branch has one ideal counterflow exchanger. Normalize the common cold and hot inlet temperatures to 0 and 1. Nominal cold heat-capacity rates have shares $w_i>0$ with $sum_i w_i=1$. Let $x_i$ multiply the nominal rate of branch $i$. Its duty $F_i (x_i)$ is measured in units of its own nominal rate times the inlet span. Set $F_i (0)=0$. At the common nominal outlet, $F_i (1)=r$.

#eq[$
g &= max sum_i w_i [F_i (x_i)-r], quad x_i>=0, quad sum_i w_i x_i=1, \
q &= max sum_i w_i [F_i (x_i)-r], quad "same constraints and" quad F_i (x_i)>=m x_i .
$]
Fix $0<m<r<1$. Both optima use the same equipment. Let $Q(g)$ be the infimum of $q$ over all finite banks with exactly this $g$ and positive finite device parameters. Write $Q_2$ for the restriction to two units. Gains relative to nominal duty are $g/r$ and $q/r$.

== Results for a given gain
#tag[Theorem 1.] On the open range of positive gains, $Q(g_1)/g_1<Q(g_2)/g_2$ for $g_1<g_2$ whenever $Q(g_1)<g_1$. Full recovery, if reached, persists. For some floors it is never reached. With $a=1-r$, put $K=g/a$ and $Y(K)=Q(a K)/a$. Pages 9–10 give the exact pair formula and a scalar maximization for the recovery threshold.

#tag[Theorem 2.] If $Q(g)<g$, every finite-support minimizer in the closure contains both limiting devices. Every other type receives more cold flow in the free optimum and stays strictly inside its cap. One such type suffices. Pages 11–14 give the proof, the weights and a formula using only two real variables.

#tag[Theorem 3.] Either pairs suffice everywhere or $Q<Q_2$ precisely on one open interval. On its closure $Y$ is concave. The two possible changes of slope, price ordering and cubic approach to full recovery are derived on pages 15–20.

== What the infimum means
Positive finite devices can approach the lower frontier while keeping $g$ exact. No such bank attains a point with $Q(g)<g$. Branch count in the theorems refers to the least number sufficient for approximation. Device types can be merged when their normalized heat transfer laws coincide.

== Notation for the two design problems
$G(mu)$ and $P(mu)$ denote the free and constrained gains of a particular bank with nominal distribution $mu$. We write $g=G(mu)$, $q=P(mu)$ for its two values. The variable $K$ is the fraction of unused inlet duty recovered by the free split. On the same scale $Y(K)$ is the guaranteed increment with the floor. Thus $Y(K)/K=Q(g)/g$.

#ss[#tag[Scope.] Conductances and hot heat-capacity rates may vary across banks. The optimization within one bank varies only its cold split. No capital budget, pump work, pressure drop or transient cost enters the objective.]

#pp()
= Connection to earlier work

== Why start at equal cold outlets?
Equalizing temperatures is a natural way to operate a parallel bank. Historical controllers already use branch temperatures, heat transfer and incremental performance to adjust flow \[1–3\]. At equal cold outlet temperatures, the heat recovered from the next unit of cold feed can depend on the hot outlet. This dependence survives even when both inlet temperatures are common. The calculation on page 4 shows exactly where it enters.

Jäschke and Skogestad \[4\] formulate the marginal conditions for a given network and discuss when isothermal mixing can be suboptimal. Bernardino, Krishnamoorthy and Skogestad \[5\] study active constraints in a three-exchanger example with upper limits on individual temperatures. Björk and Westerlund \[6\] examine the effect of isothermal mixing requirements on network synthesis and cost.

== Conditional comparison
For a specified plant, maximizing the duty is a separable resource allocation problem. Common marginal values and clipping at individual bounds follow from the usual single-resource argument \[7\]. When equipment can vary, two banks with the same $g$ can have different constrained optima. A comparison at fixed $g$ asks how much of a measured opportunity is guaranteed to remain. The comparison of constrained and unconstrained objectives is also familiar in allocation theory \[8\].

#tab((1.15fr,1.35fr,1fr),
 [Question],[What is fixed],[What varies],
 [Operate one bank],[Equipment and feed],[Cold split],
 [Find the worst pair],[Inlets, $r,m,g$, two units],[Both device types and nominal shares],
 [Find the frontier],[Inlets and $r,m,g$],[Number, types and shares])

== Why two units might fail
Three linear moment equations give a support bound of three, a familiar principle in moment problems \[9\]. The equations alone give no location for those three points. The additional restriction comes from comparing the duties of devices that have the same nominal outlet. We show that if two limiting types do not suffice, then adding a single ordinary exchanger permits a larger worst loss. The ordinary exchanger absorbs flow released by the capped device.

#ss[#tag[Contribution under review.] The proposed results concern the forced support, the interval where three types are necessary and the shape of its boundary. Existing marginal control and finite support principles are used throughout. The literature comparison is selective and does not establish priority.]

#pp()
= One counterflow exchanger

Write $k=(U A_"hx")/C_"nom"$ for conductance per nominal cold heat-capacity rate, $nu=C_"hot"/C_"nom"$ for the hot rate in the same units and $h=k/nu$. Here $U A_"hx"$ denotes the conventional conductance product. Below, the letter $U$ alone denotes a flow cap. Define
$
 L(t)=t/(1-e^(-t)), quad N(t)=L(-t)=t/(e^t-1), quad L(0)=N(0)=1.
$
At cold flow multiplier $x>0$, let $s=F/x$ be the cold rise and $1-F/nu$ the hot outlet. The counterflow terminal differences are $1-s$ and $1-F/nu$. Their log ratio, hot outlet end over cold outlet end, equals $k(1/x-1/nu)$ by the log-mean law. Solving for $F$ gives
#eq[$
 t=h-k/x, quad F_h (x)=k/(h+N(t)), quad s=(h-t)/(h+N(t)).
$]
At zero log ratio the continuous value follows by taking equal terminal differences. The subscript $h$ determines $k$ once $F_h (1)=r$ is imposed.

== One-parameter family
For any $0<s<1$ let $t_s$ solve
$
 h=t_s +s/(1-s) L(t_s), quad ell_s=h-t_s, quad k=ell_r, quad u_s=k/ell_s .
$
The right side of the first equation increases from $-infinity$ to $infinity$. Indeed $L''(t)=(v coth v-1)/(2 sinh^2 v)>0$ with $v=t/2$, and $L''(0)=1/6$. The limits of $L'$ are 0 and 1. Hence $t_s$ increases with $h$ and decreases with $s$. The unique nominal conductance is positive and finite.

== Marginal duty
Since $0<s<1$, differentiation at fixed $h$ gives
$
 F'_h (x)=s^2 L'(-t), quad (dif s)/(dif x)=(F'_h (x)-s)/x<0, \
 F''_h (x)=2s (dif s)/(dif x) L'(-t) - s^2 k/x^2 L''(-t)<0 .
$
The marginal decreases from 1 to 0. For $0<p<1$ let $x_h (p)$ be its inverse. The floor on the cold outlet is precisely $0<=x<=c_h=u_m$. At the nominal split the marginal equals $r^2 L'(-t_r)$. It strictly decreases with $h$ from $f'(1)$ to zero, where $f$ is the limit on page 5. An arithmetic-mean model calibrated to the same nominal rise $r$ would give $r^2/2$ for every branch at this split.

== Recovering the equipment
Given a positive finite $h$ and a share $w$, choose $C_"nom"=w C_"total"$, conductance $k C_"nom"$ and hot rate $(k/h) C_"nom"$. This realizes exactly the specified response curve. A change in the share in a design comparison scales all three quantities together. They are held fixed when computing the two optimal splits for this bank.

#pp()
= Comparing devices at a common outlet

Put $a=1-r$, $b=-ln a$, $d_m=-ln(1-m)$, $U=b/d_m$ and $A=m U-r$. The device family has two limiting members,
#eq[$
 F_0 (x)=f(x)=x(1-e^(-b/x)), quad F_infinity (x)=min(x,r), \
 c_0=U, quad c_infinity=r/m, quad 0<A<b-r .
$]
At $h=0$, $ell_s=-ln(1-s)$. As $h$ diverges, $t_r$ tends to infinity and $k=r(h+N(t_r))$, so $k/h -> r$. The bound $0<N(t)-max(-t,0)<=1$ in the power formula gives convergence to the saturated limit. Limits at zero flow are understood by continuity. Since all curves are 1-Lipschitz, convergence is uniform on bounded flow intervals. Strict crossing of $(F_h (x))/x=m$ gives continuous caps at both ends.

== Varying the device at fixed $r$
Write $V(t)=integral_0^1 e^(t u) dif u$, $I=V-V'$ and $mu=V'/V$. Then $I$ is strictly increasing and strictly convex. The derivative $mu'$ is a positive variance under density $e^(t u)/V(t)$. Direct integration gives
$
 V-t I=1, quad e^t=V+t V', quad V^2-e^t I=V', quad mu(-t)=1-mu(t).
$
For this calculation set $alpha=t_r$, $tau=t_m$, and write $t=t_s$. The nominal condition at rise $s$ becomes $ell_s V(-t)=s/(1-s)$. A dot denotes differentiation in $h$ holding $r$ and the indicated rise fixed. Thus
$
 (dot(ell)_s)/ell_s=I(t)/(1+h I(t)), quad
 delta_t=(I(t)-I(alpha))/((1+h I(t))(1+h I(alpha))) .
$
For $s<r$, $delta_t>0$. With $B_s=s u_s$ and $p=F'_h (u_s)$ the chain rule gives
$
 dot(u)_s=-u_s delta_t, quad dot(B)_s=-B_s delta_t, quad
 partial_h F_h (u_s)=-B_s (1-p/s) delta_t .
$
The last expression is a partial derivative at fixed input. Hence for fixed $x>1$ the duty strictly decreases with $h$, and $1<c_h<=U$. For $0<x<1$ both signs reverse. In particular
#eq[$
 F_h (x)<=f(x) quad (x>=1), quad F_h (x)<=min(x,r) quad (x<=1).
$]
At positive finite $h$, inequality is strict for $x>0$ away from 1. The nominal and cap marginals cover the intervals from $p_1=f'(1)$ and $p_U=f'(U)$, respectively, down to zero.

== Two identities for the next comparison
At rise $s$ the formula for the power reads
$
 B_s = (k V(t))/(1+h V(t)), quad 1-s=e^t/(1+h V(t)).
$
Use $V^2-e^t I=V'$ to obtain $1-p/s=(e^t (1+h I(t)))/(V(t)(1+h V(t)))$. Together with $I'(t)>0$, these identities will compare the duty at the cap with the duty available beyond it.

#pp()
= Scaling both flow and duty

#tag[Lemma 1.] Let $0<h<infinity$, $A_h=m c_h-r$ and $theta=A_h / A$. For $x>=c_h$,
#eq[$ F_h (x)-r<theta [f(r+(x-r)/theta)-r]. $]
The two sides coincide at $h=0$. For any $v>1$ put $H(v)=f(v)-r-(v-r) f'(v)$. Taking the tangent to $f$ at $v$ gives the useful consequence
#eq[$ F_h (x)-r- (H(v))/A A_h <= f'(v)(x-r). $]
Equality is possible only at $h=0,x=v$.

== Proof
Fix $D=(x-r)/A_h$. Along the path of types $j$ from 0 to $h$ consider
$
 W_j=(F_j (r+D A_j)-r)/A_j .
$
Since $(c_j-r)/A_j=1/m+r(1-m)/(m A_j)$ increases, this path stays at or beyond the cap. Reuse the letters $h,x=r+D A_h$ at a point of the path. In the notation on page 5, $alpha<tau<=t<h$. Since $dot(A)_h=-B_m delta_tau$, the condition $dot(W)_h<0$ is
$
 (B_s-r-p(x-r))/(B_s (1-p/s)delta_t) < A_h/(B_m delta_tau).
$
Both denominators are positive. Put $J=(1+h I(alpha))/(1+h V(alpha))$. The identities on page 5 yield
$
 (B_s-r)/(J B_s delta_t)= h+ V(alpha) ((t-alpha)(1-mu(alpha))+(h-t)(mu(t)-mu(alpha)))/(I(t)-I(alpha)).
$
Indeed the left side equals $(1-V(alpha)/V(t))(1+h I(t))/(I(t)-I(alpha))$. Expand $1/V(t)=1-t(1-mu(t))$. This gives the right side of the desired comparison after setting $t=tau$ and multiplying by $J$.

For the left side use $p(1-s)/(s-p)=s mu(t)/(1+h I(t))$, obtained by inserting $p=(s^2 V'(t))/V(t)^2$. Subtracting the extra term gives
$
 (B_s-r-p(x-r))/(J B_s (1-p/s)delta_t)
 = h+V(alpha) ((t-alpha)(1-mu(alpha))-(h-t)mu(alpha))/(I(t)-I(alpha)).
$
Strict convexity makes $(t-alpha)/(I(t)-I(alpha))$ strictly decreasing. Its correction in the last display is negative and the corresponding correction at $tau$ in the previous one is positive. This proves $dot(W)_h<0$. Integrating gives $W_h<W_0$ and the lemma.

#pp()
= Optimization on one fixed plant

Represent a bank by the finite distribution $mu=sum_i w_i delta_(h_i)$. Write $⟨ B ⟩_mu$ for its average of $B_h$. We allow both limits until the equipment approximation is specified. For $0<=p,z<=p_1$ set
#eq[$
 D_h (p)&=sup_(x>=0) {F_h (x)-r-p(x-1)}, \
 E_h (z)&=max_(0<=x<=c_h) {F_h (x)-r-z(x-1)} .
$]
The two marginal values, called prices below, are dimensionless. The bank optima are
$
 G(mu)=min_p ⟨ D(p)⟩_mu, quad P(mu)=min_z ⟨ E(z)⟩_mu .
$
Every trial price gives an upper bound by flow balance. At a positive price a finite type chooses the unique free response $x_h (p)$ or the constrained response $min(x_h (z),c_h)$. An ordinary type has $0<h<infinity$. A finite type includes $h=0$. For the saturated type set $x_infinity (p)=r$ for $p>0$, also optimal with the cap. At zero price it can accept any flow from $r$ up to its cap without changing its duty.

== Balance and attainment
If any finite type is present, the free aggregate response decreases continuously and strictly from infinity to at most 1 as the price rises to $p_1$. Thus a unique positive price clears the market. In the constrained problem the aggregate is nonincreasing. If its limit from positive prices at zero is below 1, a saturated type must be present. It can absorb the deficit, since all caps exceed 1. This realizes the bound at zero price. A bank of saturated types alone has both gains zero.

When $q<g$ some free response strictly exceeds its cap. At the free price the clipped aggregate is then strictly below 1. Every pair of optimal prices satisfies
#eq[$ 0<=z<p<p_U . $]
Indeed $p<F'_h (c_h)<=p_U$ on the offending branch. A strictly positive constrained price need not exist in the closure.

== Continuity
For $p>0$ the supremum in $D$ may locally be restricted to a bounded interval because $F_h<=b$. At $p=0$, $D_h (0)=k/L(h)-r$ for finite $h$ and the limiting values are $b-r,0$. A fixed large flow gives a lower bound as $p$ tends to zero, and $D_h (0)+p$ gives an upper bound. Letting the trial flow diverge proves joint continuity. Continuity of $E$ follows from the continuous bounded caps. Thus both optima are continuous in weights and types, including zero weights, and concave in the distribution.

#pp()
= Exact gains and finite support

Define the secant efficiency $R(v)=(f(v)-r)/(v-r)$ for $v>=1$ and recall $H$ from page 6. Then $R'(v)=-(H(v))/(v-r)^2$, $H'(v)=-(v-r)f''(v)>0$. We have $H(1)<0$ and $H(infinity)=b-r>0$. The unique peak of $R$ occurs at
#eq[$ u_* = b/(b/r-1), quad M=R(u_*)=f'(u_*), quad g_"max"=a M . $]
Indeed $f(v)-v f'(v)=b e^(-b/v)$, giving the stated root. For $x<=1$, $F_h (x)-r<=min(0,x-r)<=M(x-r)$, and for $x>=1$ the same upper bound follows from $f$. Averaging gives $G<=a M$. Equality requires $h=0,x=u_*$ and $h=infinity,x=r$, with the former weight $a/(u_*-r)$. These two responses share price $M$.

== Exact moment reduction
Given $G=g>0$, retain its price $p$ and fix any constrained trial price $z$. Choose new nonnegative weights on these same types to minimize $sum_i w_i E_(h_i) (z)$ subject to
$
 sum_i w_i=1, quad sum_i w_i x_(h_i) (p)=1, quad sum_i w_i D_(h_i) (p)=g .
$
An optimum with more than three positive weights admits a dependence among the corresponding columns. Movement in either direction is locally feasible so its cost derivative vanishes. Continue to a zero weight and repeat. The same free price still clears. Choosing an original minimizing $z$ ensures that $P$ cannot increase. Compression therefore gives compact minimization over three types and a closed simplex, for fixed $G=g$ or $G>=g>0$.

== Approximation with exact $g$
Take any closure bank at $0<g<a M$. Mix in an arbitrarily small positive share of the maximizing pair. By concavity $G$ rises strictly above $g$. Approximate the endpoints by positive finite devices, retaining the strict excess by continuity. Let $z$ now minimize the constrained cost. Since the approximating types are ordinary, $0<z<p_1$. Add one type with nominal marginal $z$, scaling the old bank by a common factor $t in [0,1]$. Its contribution to $E(z)$ is zero. The free gain varies continuously from zero to above $g$ and hence can equal $g$ exactly, while the constrained gain is at most $t$ times the previous one.

Compress once more. This proves that the closure minimum equals $Q(g)$ on the entire open range. Page 9 constructs two ordinary devices with the specified gain. Ordinary banks realize exactly the positive range $(0,a M)$. Only the closure contains its upper endpoint.

#pp()
= The two-unit frontier

Let $v>u_*$ be the larger solution of $a R(v)=g$. A bank with two units satisfies $q>=Q_2 (g)$ with
#eq[$ Q_2 (g)=g min(1,A/(f(v)-r)). $]

== A bound when all receivers exceed their caps
Use the free optimum. Call $i$ a receiver if $x_i>1$ and write $I$ for this set. Put
$
 B_i=F_i (x_i)-r, quad hat(B)_i=F_i (min(x_i,c_i))-r, quad
 T=sum_(i in I) w_i (x_i-1).
$
Here $F_i$ abbreviates the power of type $h_i$. Let $ell$ be the total loss on the other branches divided by $T$, and $kappa_i=1-ell (x_i-1)/B_i$. Concavity implies $ell<=p<B_i/(x_i-1)<=1$. Thus $0<kappa_i<=1-ell$. Clip the receivers and shrink all donor reductions in the same proportion to restore flow balance. Donor loss shrinks at least proportionally, and $hat(B)_i / B_i >=(min(x_i,c_i)-1)/(x_i-1)$. Hence
$
 g=sum_(i in I) w_i kappa_i B_i, quad q>=sum_(i in I) w_i kappa_i hat(B)_i, quad
 sum_(i in I) w_i kappa_i (x_i-r)<=a .
$
The last sum is bounded by $(1-ell)T+a sum_(i in I) w_i$. Here $(1-ell)T=sum_(j ∉ I) w_j [a+F_j (x_j)-x_j]$. The resulting bound is strict if any nonreceiver has finite $h$. Explicitly the shrinkage factor is $(sum_(i in I) w_i (min(x_i,c_i)-1))/T$. Multiplying this by the previous donor loss $ell T$ bounds the new loss by $ell sum_(i in I) w_i (x_i-1) hat(B)_i / B_i$, which proves the stated estimate for $q$.

If all receivers exceed their caps, apply Lemma 1 and sum to obtain
$
 g-(H(v))/A q<= a f'(v), quad q>= (a A)/(v-r) .
$
If $q<g$ this forces $v>U$. Equality in this all-clipped bound requires all receivers to be of type 0 at $v$ and all other branches to be saturated at $r$. With two units and a loss there is just one receiver and it must exceed its cap.

== Attainment in the closure
Use the endpoint pair with share $w=a/(v-r)$ at type 0. Its free responses are $v,r$. If $v>U$, cap the first flow at $U$ and return the remainder to the saturated unit. Otherwise the free split is feasible. This gives the displayed value. The closure gain $w[f(r+a/w)-r]$ has derivative $H(v)>0$ at this share. Choose arbitrarily close shares on opposite sides, approximate the two types sufficiently closely, and use continuity in the share to hit the exact target. The constrained values tend to $Q_2 (g)$.

#pp()
= Where no loss is possible

If $U<=u_*$, the pair bound holds for every bank. To see this take $v>u_*$ as on page 9. An uncapped receiver needs the inequality
$
 (1-(H(v))/A)B_i <= f'(v)(x_i-r).
$
This is automatic for $H(v)>=A$. Otherwise use $B_i<=M(x_i-r)$. The required sign follows from $A f'(v)+M[H(v)-A]>=0$, with equality at $u_*$ and derivative $[A-M(v-r)]f''(v)>=0$. The proof on page 9 now applies to all receivers.

== The case $U>u_*$
Put $K_U=R(U)$, the pair recovery threshold. For $0<u<=p_U$ define
#eq[$ C(u)=max_(h>=0, F'_h (1)>=u) (F_h (x_h (u))-r)/(x_h (u)-r), quad K_e=C(p_U). $]
The search interval in $h$ is compact with a continuous upper endpoint, hence $C$ is continuous. We have $K_U<=K_e<M$, since equality with $M$ would require $h=0,x=u_*$ at price $M>p_U$.

The function $C$ increases strictly. For $u_1<u_2$ take a maximizer at price $u_1$ and let $X_2=x_0 (u_2)>=U$. Its flow $x$ exceeds 1. If $x>=X_2$, its efficiency is bounded by $R(x)<=R(X_2)<=C(u_2)$. Equality throughout would force $h=0,x=X_2$, contradicting the price. If $x<X_2$, then $f'(x)>u_2$. Decrease $h$ at fixed $x$ until its marginal reaches $u_2$. The duty strictly increases.

== Necessity and sufficiency
If $q<g$, then $p<p_U$, so every receiver has efficiency at most $C(p)<K_e$. Nonreceivers satisfy $F_h (x)-r<=K_e (x-r)$. Averaging gives $K<K_e$.

Conversely choose a maximizer at $p_U$ and pair it with a saturated donor at a slightly lower price $p$. Use receiver share $a/(x_h (p)-r)$. Add a small share of another pair with the same price and receiver of type 0. The latter exceeds its cap. The mixture has strict loss and $K$ arbitrarily close to $K_e$. To reach any smaller target, dilute at the same $p$ with a type having nominal marginal $p$. The free gain scales exactly and the offending branch remains. Thus $Y(K)<K$ exactly for $K<K_e$.

If $K_e=K_U$, use $K_e$ in place of $M$ in the receiver inequality above for $v>=U$. The expression starts at zero at $U$ and is increasing, proving $Q=Q_2$ throughout.

#ss[#tag[Thresholds on the inlet scale.] When $U>u_*$, $g_U=a K_U$ suffices to avoid any loss in a pair. The corresponding threshold for all banks is $g_e=a K_e$. The latter includes equality. The interval $[g_U,g_e)$ already proves that three devices can be essential if $K_e>K_U$. Page 15 locates the start of that effect below $g_U$.]

#pp()
= A support inequality for every device

Fix a constrained trial price $z$ and let $C_z (mu)=⟨E(z)⟩_mu$. For $0<=y<=a M$ consider
#eq[$ B_z (y)=min_(G(mu)>=y) C_z (mu) . $]
The minimum is over finite distributions in the closure. Page 8 proves existence for positive $y$. There is a single device with nominal marginal $z$ and $E_h (z)=0$, including the saturated type for $z=0$. Thus $B_z (0)=0$. A zero cost forces the nominal marginal of every active type to equal $z$, which implies $G=0$. Hence $B_z (y)>0$ for $y>0$.

== Relaxation and regularity
If $G>g$, dilute with the zero-cost device at this $z$. Continuity gives $G=g$ for some mixture and the linear cost cannot rise. Therefore $Q(g)=min_z B_z (g)$. Each $B_z$ is nondecreasing and convex by concavity of $G$ and linearity of $C_z$. Since $0<=E_h (z)<=b-r+1$, the slopes are uniformly bounded above by $(b-r+1)/(a M-g_2)$ on every interior interval $[g_1,g_2]$. The lower envelope $Q$ is locally Lipschitz.

Fix a minimizing bank $mu$ with $P(mu)=Q(g)<g$ and take any optimal constrained price $z$. Then $C_z (mu)=B_z (g)$. Choose a supporting slope $lambda$ of $B_z$ at $g$. It obeys $lambda>=(B_z (g))/g>0$. Consequently $mu$ minimizes $C_z-lambda G$ among all finite distributions.

== A first variation
Move mass towards one type, $mu_t=(1-t)mu+t delta_h$. The right derivative of $G$ at $t=0$ equals $D_h (p)-g$, where $p$ is its unique free price. Indeed testing the old price gives an upper bound on the difference quotient. Testing the new price $p_t$ in the old bank gives the lower bound $D_h (p_t)-⟨D(p_t)⟩_mu$. Compactness and uniqueness imply $p_t -> p$. It follows that
#eq[$ E_h (z)-lambda D_h (p)>= Q(g)-lambda g . $]
Averaging forces equality on every type in use. The right side is strictly negative by testing a device of nominal marginal $z$, since $p>z$ and its $D_h (p)>0$.

It helps to change the flow origin. Write $T_h (p)=D_h (p)-a p$, $V_h (z)=E_h (z)-a z$, and $Psi_h=V_h (z)-lambda T_h (p)$. These shifted supports use $x-r$. Types in use minimize $Psi_h$ and its minimum is at most $Psi_infinity=0$. The shift can remove the strict sign.

== Computing a lower bound
For $0<g<a M$ this argument also gives a dual expression. With $Lambda=(b-r+1)/(a M-g)$,
$
 Q(g)=min_z max_(0<=lambda<=Lambda,p) [lambda g+min_h (E_h (z)-lambda D_h (p))] .
$
For fixed $z$, averaging proves the upper bound $B_z (g)$ on the bracket. Equality follows by applying the first variation to a minimizer of $B_z (g)$ with $G=g$. Both prices range over $[0,p_1]$. This identity does not interchange the outer minimum and maximum.

#pp()
= Both limiting devices are necessary

Fix a minimizing bank at a loss point. If all receivers exceed their caps, page 9 gives $q>=Q_2 (g)$. A minimizing bank must attain equality, forcing the two endpoints. Now suppose at least one receiver has $1<x<=c_h$. Write $delta=p-z>0$. Testing its free flow gives
$
 E_h (z)>=D_h (p)+delta(x-1)>D_h (p)>=0.
$
By the strict sign on page 11, $lambda>1$. The same test after the shift, together with $Psi_h<=0$ and $F_h (x)<x$, yields
$
 delta(x-r)<=(lambda-1)T_h (p)<(lambda-1)(1-p)(x-r).
$
Thus $B=(lambda-1)(1-p)-delta>0$. This strict inequality holds even for a receiver exactly at its cap.

== Excluding ordinary donors
For a finite type with $x<=1$, the free input is feasible under the floor and
$
 Psi_h >= (1-lambda)T_h (p)+delta(x-r).
$
On $r<=x<=1$, $T_h (p)<0$ by $F_h (x)<=r$ and $F_h (r)<r$. For $x<r$, $F_h (x)<=x$ gives a lower bound $B(r-x)>0$. Hence no finite type can supply the missing flow. A saturated donor must occur, so $min_h Psi_h=0$.

== Comparing the extra duty available above the cap
Let $X=x_0 (p)>U$, $rho=c_h / U$, and for a finite type set
$
 Delta_h =sup_(u>=c_h)[F_h (u)-F_h (c_h)-p(u-c_h)] .
$
For fixed $s<m$, $t_s>t_m$ and the formula for $dot(ell)_s / ell_s$ on page 5 shows that $u_s / c_h=ell_m / ell_s$ decreases with $h$. At a fixed multiple $y>=1$ of the cap the outlet rise therefore cannot increase. Also $0<dot(ell)_m<1$ by the defining equation, so $ell_m / y-h$ decreases. Thus $F'_h (y c_h)<=f'(y U)$. Integrate from 1, subtract the price term and take suprema to obtain $Delta_h<=rho Delta_0$.

When $x>=c_h$, the constrained response at $z$ is $c_h$. Substitution gives
#eq[$ Psi_h-rho Psi_0=(1-rho)r B+lambda(rho Delta_0-Delta_h). $]
This is strictly positive for $0<h<infinity$. As $Psi_0>=0$, only type 0 can reach or exceed its cap in the free solution. A loss requires a strict violation. This forces type 0 and leaves every ordinary device strictly between 1 and its cap.

#pp()
= An explicit two-variable formula

Put $K=g/a$, $Y_2 (K)=(Q_2 (a K))/a$. The only unknowns in a trial are its free price $p$ and one ordinary type $h$. Define
$
 X=x_0 (p), quad x=x_h (p), quad S_0=R(X), quad S=(F_h (x)-r)/(x-r).
$
Keep precisely those trials with
#eq[$ 0<p<p_U, quad 0<h<infinity, quad 1<x<c_h, quad S_0<K<S . $]
Solve the flow and duty equations by
$
 t=(K-S_0)/(S-S_0), quad w_0=(a(1-t))/(X-r), quad w_h=(a t)/(x-r), quad
 w_infinity=1-w_0-w_h .
$
The weights are positive since both receivers exceed 1. At $X,x,r$ the marginal $p$ clears the bank. The two receivers contribute $a(1-t)S_0$ and $a t S$ to the free gain.

== Optimal redistribution after imposing the floor
Cap the first device at $U$. Direct the released flow to the ordinary receiver up to $c_h$ and return any excess to the saturated unit. Set
$
 c_* = ((X-U)(x-r))/(X-r), quad
 y=x+(c_* (1-t))/t, quad hat(x)=min(c_h,y) .
$
The saturated flow lies in $[r,1)$ since the other two final flows exceed 1. If $y<c_h$, the price $z=F'_h (y)<p<p_U$ supports this split. If $y>=c_h$, zero price supports it. The normalized constrained gain and the full frontier are
#eq[$
 W_(p,h) (K)&=(1-t) A/(X-r)+t (F_h (hat(x))-r)/(x-r), \
 Y(K)&=min(Y_2 (K), inf_(p,h) W_(p,h) (K)).
$]
An empty infimum is infinite. Every trial is a closure bank. If $Y<Y_2$, page 14 shows that a trial attains the infimum. If $Y=Y_2$ no trial can improve it. This proves the formula without an assumption of uniqueness or convexity in the two unknowns.

== A bounded search domain
One can replace $h$ by $s=(F_h (x))/x in (m,r)$. Solve $L'(-t_s)=p/s^2$ and set $h=t_s+(s L(t_s))/(1-s)$. The inverse is unique since $0<p<p_U<m^2$. At $h=0$ the marginal for this $s$ is larger than $p_U$, so the recovered $h$ is positive. The two parameters now range in a bounded rectangle before the secant tests.

#pp()
= Every minimizing plant

Suppose an ordinary device $i$ occurs in a minimizing bank at a loss point. Page 12 gives both endpoints and $Psi=0$ on the support. Averaging yields
$
 Y=z+lambda(K-p)<K .
$
For the ordinary type, testing its free response in $V_i (z)$ leaves room to improve because $x_i<c_i$ and $z<p$. Thus $V_i (z)>T_i (p)+delta(x_i-r)$. At type 0 the reverse inequality holds with $X$ since the cap is strictly below $X$ and $f'(u)>p$ on $[U,X)$. Write $S_i=(F_i (x_i)-r)/(x_i-r)$. Consequently
#eq[$ S_0<K<p+delta/(lambda-1)<S_i quad "for every ordinary type" i . $]
Indeed the strict tests put the two kinds of secants on opposite sides of $p+delta/(lambda-1)$. The inequality $Y<K$ puts $K$ below it. Flow balance makes $K$ the weighted average of the receiver secants with weights $gamma_i=(w_i (x_i-r))/a$ and $gamma_0=(w_0 (X-r))/a$. Hence $S_0<K$.

== Retaining any one ordinary type
Let $t_i=(K-S_0)/(S_i-S_0)$ and $pi_i=gamma_i / t_i$. The average identity gives $sum_i pi_i=1$ over ordinary types. Form the page 13 triple $mu_i$ using price $p$ and type $i$. The original distribution is $sum_i pi_i mu_i$. Every triple retains $G=g$ and has trial constrained value $⟨E(z)⟩_(mu_i)=a[z+lambda(K-p)]=Q(g)$. Each is therefore minimizing with the same optimal price $z$.

To realize its limit, approximate types 0 and $infinity$ by ordinary devices while fixing $p$. Solve for the weights to keep mass, flow and free gain unchanged. The limiting determinant has absolute value $(X-r)(x_i-r)(S_i-S_0)>0$. Positivity persists, and the constrained value converges. For a pair use page 9.

== Strict increase of the retained fraction
Take $0<g_1<g_2<a M$ with $Q(g_2)<g_2$. Dilute a minimizing bank at $g_2$ by one device of nominal marginal $z$, its constrained price. At old share $0<t<1$, $P<=t Q(g_2)$ but $G>t g_2$. Equality in the latter would require a common free price, impossible since $z<p$. Choose $t$ to hit $g_1$. This gives $Q(g_1)/g_1<Q(g_2)/g_2$. If the second point has full recovery, the same strict comparison holds whenever the first has a loss. The limit at $g ↓ 0$ is $A/(b-r)$ by pages 9, 10 and 16.

== Quantitative persistence of the endpoints
At a loss point $w_0>=(g-Q(g))/(b-m U)$ because sending all excess to the saturated donor loses at most $w_0 [f(X)-f(U)]$. Also $w_infinity>=g/(a p_1)$ since all increased flows gain at most $p_1$ per unit and the saturated types release $a w_infinity$. These bounds hold for the liminf of the mass assigned to any fixed neighborhood of the respective endpoint in a minimizing sequence. Preserve a fourth moment in the compression on page 8, using a continuous function between zero and one, equal to one at the endpoint and zero outside the neighborhood. Each subsequential limit of the four-type reductions is minimizing.

#pp()
= One interval requires three types

Assume henceforth $U>u_*$ and $K_e>K_U$. On $0<K<=K_U$ let $D(K)=Y_2 (K)=A/(v-r)$, where $R(v)=K$ on its decreasing branch. Here $D$ is a function of the gain and $D_h$ remains a device support. Differentiation gives
$
 D'(K)=A/(H(v)), quad D''(K)>0 .
$
Indeed $H'(v)>0$ and $v$ decreases with $K$. Beyond $K_U$ one has $Y_2 (K)=K$.

== Looking along a single trial
Fix a trial $p,h$ from page 13 with $S>S_0$. Varying $K$ on $[S_0,S]$ changes its weights affinely and leaves the free price fixed. Its constrained value $W=W_(p,h)$ is continuous and concave, as an infimum of affine trial-price values. Since $X>U>u_*$, one has $S_0<K_U$. With the continuous extension to both endpoints,
$
 W(S_0)=D(S_0), quad W(S)=S, quad W(K)<K quad (S_0<K<S).
$
The strict sign holds because the free split violates the cap. If $S<=K_U$, strict concavity of $W-D$ and comparison at the endpoints give $W>D$ throughout the open interval.

For $S>K_U$ one has $W(K_U)<D(K_U)$. On $[S_0,K_U]$ the strictly concave difference starts at zero and ends strictly negative. Put
#eq[$ b(p,h)=max{K in [S_0,K_U] : W(K)>=D(K)} . $]
The trial beats the pair formula precisely for $b(p,h)<K<S$. Either $b(p,h)=S_0$ or there is just one further zero. For $K$ just above $S_0$ the ordinary receiver is at its cap because $y -> infinity$ as $t ↓ 0$. The right derivative is therefore
$
 W'_+ (S_0)=((m c_h-r)/(x-r)-D(S_0))/(S-S_0) .
$

== Taking the union
These open intervals all contain $K_U$. By pages 10 and 13 their union contains $[K_U,K_e)$ and ends at $K_e$. Its lower endpoint is therefore
#eq[$ K_b=inf_(p,h : S>K_U) b(p,h), quad
 Y(K)<Y_2 (K) quad <==> quad K_b<K<K_e . $]
The trial conditions are those of page 13 with $S>K_U$ in place of $S_0<K<S$. At the lower endpoint the pair still suffices, though a triple can tie. Inside this interval three types are necessary even for approximation, since every pair has a uniform gap above the infimum at that gain.

#pp()
= A lower bound on the switch

First define $v_d>U$ by
$
 A f'(v_d)+K_e [H(v_d)-A]=0, quad K_d=R(v_d).
$
The left side is negative at $U$, positive in the limit at infinity, and has positive derivative $[A-K_e (v-r)]f''(v)$ for $v>=U$. On $K<=K_d$ the proof on page 10 for uncapped receivers applies with $K_e$ in place of $M$. Thus $K_b>=K_d$.

== A stronger scalar bound
Write $p_K=f'(v)$ with $R(v)=K$ on the decreasing branch. For $K_d<=K<=K_U$, $D'(K)>=D'(K_d)>1$. The tangent to $D$ at $K$ meets the diagonal at abscissa
$
 Theta(K)=(D'(K)K-D(K))/(D'(K)-1)=(A p_K)/(A-H(v)).
$
This decreases from $K_e$ to $K_U$, with derivative $(D''(K)(D(K)-K))/(D'(K)-1)^2$. Since $C(p_K)$ increases strictly and $C(p_U)=K_e$, there is a unique $K_♯$ in this interval satisfying
#eq[$ Theta(K_♯)=C(p_(K_♯)), quad K_d<K_♯<K_b<K_U<K_e<M . $]

To prove the strict bound on $K_b$, suppose a trial beats $D$ at $K<K_U$, $K>=K_d$. Let $ell_K$ be the tangent to $D$ at $K$. We have $S_0<K$ so $p<p_K$. Since $W$ averages $D(S_0)>=ell_K (S_0)$ and $(F_h (hat(x))-r)/(x-r)>S$, the improvement requires
$
 S<(F_h (hat(x))-r)/(x-r)<ell_K (S), quad
 Theta(K)<S<=C(p)<C(p_K).
$
This forces $K>K_♯$.

== Why equality is excluded
If improving points approached $K_♯$ from above, the last inequalities would force $p -> p_(K_♯)$, $S -> Theta(K_♯)>K_U$, $S_0 -> K_♯$ and $t -> 0$. The ordinary types are bounded since $F'_h (1)>p$ with a positive limiting price. Pass to a convergent subsequence. No limit is type 0, since $x<=c_h$ but $X$ has a limit above $U$. A limiting response of 1 would give $S=0$, and a limiting cap gives $S=(m c_h-r)/(c_h-r)<=K_U$. Thus the limiting flow is strictly interior.

Now $w_0 / w_h -> infinity$, so $hat(x)=c_h$ eventually. The gap between the constrained contribution $(m c_h-r)/(x-r)$ and $S$ has a positive limit. It must be smaller than $ell_K (S)-S -> 0$, a contradiction.

#pp()
= Concavity and the last part of the loss

#tag[Proposition.] On $[K_b,K_e]$ the function $Y$ is concave and $K-Y$ decreases strictly. Strict concavity holds in a left neighborhood of $K_e$.

A trial is available only for $S_0<=K<=S$, so concavity of each trial by itself is insufficient. At every $K$ strictly inside the three-type interval there is a minimizing triple with $S_0<K<S$. A supporting line above this trial is locally above $Y$ and touches it at $K$.

A continuous function with a local upper supporting line at every interior point is concave. Otherwise subtract a chord above some point and minimize the difference on the chord interval. Its minimum is strictly negative and attained only in the interior. The slope of any local upper support at a minimum must vanish, so a neighborhood consists of minima. The minimizing set would be both open and closed in the interval and omit its endpoints. This is impossible. Continuity on page 11 supplies the two endpoints.

For $K_b<=K_1<K_2<K_e$, use the chord of $Y-K$ from $K_1$ to $K_e$. It gives
#eq[$ 0<K_2-Y(K_2)<=(K_e-K_2)/(K_e-K_1) [K_1-Y(K_1)] < K_1-Y(K_1). $]

== Strict curvature within a trial
With $p,h$ fixed and $y<c_h$, the expression on page 13 has
$
 (dif^2 W)/(dif t^2)=(c_*^2 F''_h (y))/((x-r)t^3)<0.
$
If $Y$ were affine on an open interval, no minimizing triple at an interior point could have $y<c_h$. Such a strictly concave trial would touch the line from above in its interior, contradicting the strict midpoint inequality. Page 20 proves $y<c_h$ for every trial sufficiently near recovery.

== The largest absolute loss over all gains
For all $r,m$ there is a unique $v_0>max(U,u_*)$ with $H(v_0)=A$. This follows from strict increase, $H(U)<A$, $H(u_*)=0$ and $H(infinity)>A$. At $v_0$ the tangent inequality on page 6 applies to all clipped receivers. The bound $B_i-hat(B)_i<=f'(v_0)(x_i-r)$ also holds strictly for other receivers. Page 9 now yields
#eq[$ sup_"ordinary banks" (g-q)=a f'(v_0) . $]
Equality in the closure forces the endpoint pair with share $a/(v_0-r)$ at type 0, which realizes the value at $g=a R(v_0)$. This maximum over gains need not describe a specified plant.

#pp()
= Two ways to change support

In a minimizing triple one cannot have $y=c_h$. Otherwise every $z$ from 0 to $F'_h (c_h)$ supports the split. At each price, the two equalities on page 11 give
$
 A-z(U-r)=lambda T_0 (p), quad m c_h-r-z(c_h-r)=lambda T_h (p).
$
Proportionality for two different $z$ would require $(m c_h-r)/(c_h-r)=K_U$, impossible because $c_h<U$. Hence either $y>c_h$ with $z=0$ or $y<c_h$ with $z=F'_h (y)>0$. In both cases the price is unique for this bank.

== Every affine segment starts at the switch
If $y>c_h$, the contacts imply $lambda=A/(H(X))=D'(S_0)$ and $Y(K)=lambda(K-p)$. Keeping the same trial down to $S_0$ only increases $y$. Its value is the tangent to $D$ at $S_0$ throughout. If $S_0<K_b$ this undercuts $D$ before the switch. If $S_0>K_b$, then $Y(S_0)<D(S_0)$ and
$
 (Y(K)-Y(S_0))/(K-S_0)>D'(S_0)>D'(K_b).
$
Concavity forbids this since $Y'_+ (K_b)<=D'(K_b)$. Thus $S_0=K_b$. The chord and the trial line then coincide, trapping $Y$ on the tangent up to $K$. Page 17 forces this mechanism on every affine subinterval.

== Immediate or delayed change of slope
If a nondegenerate triple ties at $K_b$, the secant from $S_0<K_b$ gives
$
 Y'_+ (K_b)<=W'_+ (K_b)<=(D(K_b)-D(S_0))/(K_b-S_0)<D'(K_b).
$
No affine segment is possible, so $Y$ is strictly concave on $[K_b,K_e]$.

Otherwise take minimizing triples down to $K_b$. Every convergent subsequence tends to the unique endpoint pair there. Free prices tend to $p_(K_b)<p_U$ and $S_0 -> K_b$. Since $S>K_U$, $t -> 0$, so $y -> infinity$. A tangent interval of positive length must occur. Let $K_f$ be its last point. Page 20 gives $K_f<K_e$. The rest is strictly concave.

At $K_f$ all subsequential limits from either side are nondegenerate since $Y<Y_2$. A left limit gives a triple with $y>c_h$, a right limit a triple with $y<c_h$. Contact at equality was excluded above. The latter trial is strictly concave locally and lies above the tangent segment to the left, so its slope at $K_f$ is strictly smaller. This proves a corner with at least two distinct minimizing triples.

#pp()
= The order of the two prices

For every minimizing triple inside the interval, set $J(p)=H(X)=T_0 (p)$, $X=x_0 (p)$. Then $J'(p)=-(X-r)$, $S_0 (p)=p+(J(p))/(X-r)$ increases in $p$, and the contacts give
#eq[$ lambda=(A-(U-r)z)/(J(p)), quad Y(K)=z+lambda(K-p). $]
Vary $K$ slightly with this type and free price. Testing the old $z$ gives the line on the right as a local upper support. By concavity it supports $Y$ on $[K_b,K_e]$. The trial is smooth at contact by page 18 and has derivative $lambda$.

== Intersections of supporting lines
Consider lines of this form through a fixed point $(L,B)$ with $S_0 (p)<L$. Rearrangement and differentiation give
$
 Phi_L (p)=(A(L-p))/(J(p))=(B-z)/(1-z/K_U), quad
 Phi'_L (p)=(A(X-r)[L-S_0 (p)])/(J(p)^2)>0 .
$
As $z$ interpolates between two solutions, $p$ stays between the two prices and moves with the sign of $B-K_U$. Differentiate both contact equations at this fixed intersection, eliminating $dif p$,
#eq[$ (dif lambda)/(dif z)=- (X-U)/((X-r)[L-S_0 (p)])<0 . $]
On any compact subinterval of $(K_b,K_e)$ all minimizing triples have $K-S_0$ uniformly positive. Otherwise a limiting triple would lose a type, which $Y<Y_2$ forbids. Take two sufficiently close points $K_1<K_2$. Their support slopes are ordered by concavity. The lines intersect between the points at a height between their ordinates. For identical lines take any interior abscissa. Both $S_0$ values lie to its left.

== Consequences for arbitrary optimal selections
The two formulas order the prices locally. Partition any compact interval into short steps to obtain global order. The constrained price $z$ never decreases. Equality at different gains requires coincident supports and an affine segment. The free price is nonincreasing up to the unique $K_t$ with $Y(K_t)=K_U$, then nondecreasing. Both orders are strict off any initial affine part. For a comparison ending at $K_t$ insert an interior point first. Here $K_U<K_t<K_e$ by strict increase of $Y$. Each capped triple on the affine part has $a Y=w_0 A+w_h (m c_h-r)<a K_U$ by flow balance, so the minimum at $K_t$ is unique in value and location.

At a fixed interior point, the largest and smallest supporting slopes among minimizing triples equal $Y'_-$ and $Y'_+$, respectively. For example take optimizers from the right. Their slopes are at most the secants from the point. A subsequential limit is an optimizer, yielding equality. The intersection formula now makes differentiability equivalent to uniqueness of $z$.

#pp()
= Cubic recovery at the threshold

Let $S_h (p)=(F_h (x_h (p))-r)/(x_h (p)-r)$ for $x_h (p)>=1$. Let $cal(H)$ be the types maximizing $S_h (p_U)$ in the formula for $K_e$. This compact set excludes both endpoints. Its responses $x_e=x_h (p_U)$ satisfy $1<x_e<c_h$ because $F'_h (c_h)<p_U$. Write
$
 beta_h=S'_h (p_U)=(K_e-p_U)/((x_e-r)[-F''_h (x_e)]), quad
 beta_* =min_(h in cal(H)) beta_h>0 .
$
Positivity uses $K_e>K_U>p_U$. Put $L_U=-f''(U)>0$ and $B_e=K_e-K_U$. Then
#eq[$ K-Y(K) tilde (2(K_e-K)^3)/(27 L_U (U-r)B_e beta_*^2) quad "as" K ↑ K_e . $]

== Uniform expansion
Let $d=K_e-K$. For any trial across $K$, $K<S_h (p)<=C(p)<K_e$. Hence $p -> p_U$ by page 10. Ordinary types stay bounded since $F'_h (1)>p$ and every accumulation point is in $cal(H)$. These statements hold uniformly, by applying the argument to arbitrary sequences. Near this set extend $beta_h$ by $S'_h (p_U)$ and put $e_h=K_e-S_h (p_U)>=0$. With $eta=p_U-p$,
$
 S=K_e-e_h-beta_h eta+O(eta^2), quad X-U=eta/L_U+O(eta^2).
$
Since $beta_h>=beta_* -o(1)$, we get $eta=O(d)$ and
$
 1-t=(d-e_h-beta_h eta+O(d^2))/(B_e+O(d))=O(d).
$
The cap has uniform slack. Thus $Delta x=y-x=(c_* (1-t))/t=O(d^2)$ is fully absorbed, proving the strict concavity assertion on page 17. Canceling the terms linear in $p$ gives
$
 K-W &= (1-t)/(X-r)[f(X)-f(U)-p(X-U)] \
 &quad +t/(x-r)[p Delta x-F_h (x+Delta x)+F_h (x)] \
 &= (eta^2 (d-e_h-beta_h eta))/(2 L_U (U-r) B_e) +O(d^4) .
$
The first bracket is $eta^2/(2 L_U)+O(eta^3)$ and the second is $O(d^4)$. Maximize $eta^2 (d-beta eta)$ over $eta>=0$ to obtain $4d^3/(27 beta^2)$. Dropping $e_h$ gives the upper asymptotic bound. For the reverse bound fix a type with $beta_h=beta_*$ and take $eta=(2d)/(3 beta_*)$. This is feasible since $S-K=d/3+O(d^2)>0$ and $S_0 -> K_U$. In inlet units multiply the loss by $a$ and use $d=(g_e-g)/a$.

#pp()
= An immediate change of slope

Take $r=0.99$, $m=0.50$. All gains in this example use the inlet scale. The interval calculation on page 22 gives
#eq[$
 0.0040856853317771456390537590538 &< g_b=a K_b \
 &< 0.0040856853317771456390537590539 .
$]
The pair threshold is $g_U approx 0.00412449135$. The scalar interval test for $C(p_U)$ in the supplement gives $0.004705495475<g_e<=0.004705495477$. At $g_b$ the pair and one distinct triple tie. The triple is unique after merging like types. The ordinary type has $h approx 10.2923646634$. All table entries are rounded.

#tab((2.1fr,1fr,1fr),
 [At the switch],[Pair],[Triple],
 [Free price $p$],[0.15038093],[0.12957854],
 [Price with floor $z$],[0],[0.08830773],
 [Constant-source share],[0.001742362],[0.000905201],
 [Ordinary share],[0],[0.006690432],
 [Saturated share],[0.998257638],[0.992404367],
 [Free constant-source multiplier],[6.72933623],[7.39025659],
 [Constrained multiplier on that source],[6.64385619],[6.64385619])

#image("fig/branch-routing.pdf",width:100%)
#cap[#tag[Figure 2.] The same retained fraction, about 99.44628667%, arises by different flow transfers. In the triple the finite receiver changes its multiplier from 1.618730934 to 1.719717291. A plus sign denotes cold flow gained after imposing the floor.]

== Derivatives
The one-sided slopes of $Q$ are approximately 1.5736860771 and 1.1398204851. The limiting second derivatives are approximately 475.6391 and $-929.5419$. These refer to the two smooth pieces. In particular $Q$ has no derivative at the switch. The strict concavity conclusion on page 18 applies from $K_b$ to $K_e$.

#pp()
= Verifying the first transition

Use device and response coordinates $alpha=t_r$, $u=t_s$. Set $n=N(alpha)$, $j=N(u)$, $h=alpha+99 L(alpha)$, $k=r(h+n)$, $P=h-u$, $B=n+u$, $D_1=h+j$. Then
$
 x=k/P, quad s=P/D_1, quad p=-s^2 N'(u), quad S=(s(n-j))/B .
$
Write $v=b/x_"pair"$ in this calculation, where $x_"pair"$ is the larger pair response. Put $d=b/X$, $p=1-(1+d)e^(-d)$ and
$
 cal(R)(v)=(b(1-e^(-v))-r v)/(b-r v)=K, quad D(K)=(A v)/(b-r v) .
$
Check $K$ over the closed interval obtained by dividing the page 21 bracket by $a$. To tie or beat $D(K)$ requires $S>Theta(K)>0.4125$, $p<p_K$ and $1<x<c_h$. The strict secant test on page 16 applies also at a tie. Then $alpha>-b$, $u>alpha$ and $u>-ln 2$ by $p<p_U$ and $s>m$. If $alpha>=1$ then $S<r e^(-alpha)$, and if $u>=7$ then $S<(r N(-4.61))/(N(-4.61)+7)$. This leaves the rectangle $[-4.61,1] times [-0.70,7]$.

== Two signs suffice
With $w=v-d$ use the continuous quotient at zero and put
$
 J=b e^(-v) (e^w-1)/w-r(1-K), quad
 Z=D(K)+(A b(S-K))/((b-r v)J).
$
Indeed $K-S_0=(w J)/(b-r d)$, so $Z$ extrapolates the chord of $D$ from $S_0$ to $K$. A trial has $W>=D(K)$ exactly when both $m c_h$ and $F_h (y)$ exceed or equal $B_*=r+(x-r)Z$. Set $T=k/B_* -h$, $M_1=(B(S-K)(b-U d))/(h+n)$, $u_y=u+(P M_1)/(M_1+w J)$. These tests are
#eq[$ G_c=T-N((h-T)/2)>=0, quad G_y=T-N(u_y)>=0 . $]
The first uses $F_h (B_* /m)>=B_*$, the second uses $u_y=h-k/y$.

== Global test
The interval routine on page 25 bisects 10,188 times. Away from a square of half-width $10^(-5)$ about $(-3.197217797386,1.958933716277)$, shown rounded, all admissible trials are strictly worse. Within it $G_c>0$, $y<c_h$ and $nabla^2 G_y succ 0.01 I$. The unique interior minimum is positive at the lower endpoint of the bracket and negative at the upper endpoint. Continuity gives a zero. It can only be $K_b$, since the trial immediately improves to the right by page 15.

At contact $W-D$ is $G_y$ times the positive factor $(t B_*)/((x-r)(h+N(u_y)))$, so its parameter Hessian is positive definite. In the same rectangle the cap test is strictly positive. Any sequence of minimizing triples from the right converges to this contact by the covering and compactness. The analytic implicit function theorem therefore gives a unique local minimizing branch. Its slope is the support slope on page 19. Its second derivative is $W_(K K)-W_(K xi) W_(xi xi)^(-1) W_(xi K)$ with $xi=(alpha,u)$, divided by $a$ for $Q''$.

#pp()
= A tangent interval

Keep $r=0.99$ and take $m=0.10$. Here the change of slope is delayed. To keep the small numbers legible we give the results in $K=g/a$, $Y=Q/a$ units. The two points satisfy
#eq[$
 0.0477525227497205960120024995896 &< K_b \
 &< 0.0477525227497205960120024995897 , \
 0.05058072095349744211 &< K_f < 0.05058072095349744212 .
$]
On $[K_b,K_f]$ the solution is exactly
$
 Y(K)=lambda_b (K-p_*), quad lambda_b=D'(K_b), quad p_* =p_(K_b) ,
$
with $lambda_b approx 1.012768568648371$ and $p_* approx 0.001870423118882922$. The two endpoints alone minimize at $K_b$. On the open tangent interval one ordinary type is also required. Its parameter and the free price are fixed while all shares vary. In the closure the bank is unique on that open interval.

== A change of plant before the last unit of flow is absorbed
At the far end two triples tie. Table entries are rounded. For each, $y$ denotes the ordinary multiplier if *all* released flow went to it. The price $z$ belongs to the actual constrained solution.

#tab((1.13fr,1fr,1fr),
 [At $K_f$],[First triple],[Second triple],
 [Ordinary $h$],[26.530645807956],[26.530650368623],
 [Free price $p$],[0.001870423118883],[0.001870423059987],
 [Hypothetical $(F_h (y))/y$],[0.099999979132],[0.100000020868],
 [Actual $z$],[0],[$9.761286 times 10^(-12)$],
 [Absorbs all released flow],[No],[Yes])

The first triple still sends a positive amount back to the saturated device. Its hypothetical outlet is below the floor. Waiting until $y=c_h$ on this family would overestimate $K_f$ by approximately $6.70 times 10^(-10)$. To recover that comparison, set $t_"cap"=c_* /(c_*+c_h-x)$ and evaluate $K_"cap"=S_0+t_"cap" (S-S_0)$. The second triple takes over earlier. The slope falls by
#eq[$ 1.42494 times 10^(-9)<Y'_- (K_f)-Y'_+ (K_f)<1.42495 times 10^(-9) . $]

#ss[#tag[Example inside the interval.] At $g=0.0005$, we have $Q(g) approx 0.0004874412268754$ and $Q_2 (g) approx 0.0004874852369306$. The difference in the two guarantees is about $4.40 times 10^(-8)$ of the inlet duty scale. The signs of both the difference and the slope change are certified without rounding to the displayed digits.]

#pp()
= Verifying the second transition

Use the coordinates from page 22. Let $v$ be a trial pair coordinate, $K_0=cal(R)(v)$, $p_* =1-(1+v)e^(-v)$, $lambda_b=D'(K_0)$, and $ell(K)=lambda_b (K-p_*)$. Take $K_1$ in the $K_f$ bracket on page 23. We seek $v$ with $K_0<K_1<K_U$ such that $Y=ell$ throughout $[K_0,K_1]$.

If $S<=Theta(K_0)$, then $S>=ell(S)$ and every interior trial lies strictly above the line. Otherwise $S>Theta(K_0)>0.148>K_U$. It suffices to test trials with $S_0<K_1$ at $K_1$ itself. Concavity and $W(S_0)=D(S_0)>=ell(S_0)$ give the full comparison. With $y$ evaluated at $K_1$ put
$
 B_0=r+(x-r)ell(S), quad
 B_1=B_0-(x-r)(S-K_1)/(K_1-S_0) [D(S_0)-ell(S_0)].
$
Then $W(K_1)>=ell(K_1)$ requires both $m c_h$ and $F_h (y)$ to be at least $B_1$. We use the stronger test $m c_h>=B_0$. Put $T_i=k/B_i-h$, evaluating $T_1$ only in a square where $B_1>0$. The signs are
#eq[$ G_c=T_0-N((9h-T_0)/10)>=0, quad G_y=T_1-N(h-k/y)>=0 . $]

== Isolating two contacts
As on page 22, $S>0.148$ restricts the search to $[-4.61,2] times [-0.11,27]$. The square centered at $(-2.118898282757,7.489256325911)$, shown rounded, has half-width $5 times 10^(-5)$. Outside it the code proves $m c_h>B_0$ and $F_h (y)>B_0$ or excludes the trial. Inside, both sign functions have Hessians above $0.001 I$. We use separate trial centers for the two minima. Gradient bounds locate both minimizers in the square’s interior. Their certified free-price intervals are disjoint. The minimum of $G_c$ changes sign across a bracket of width $10^(-32)$ near $v=0.06244551578356336$. At its zero, the minimum of $G_y$ changes sign across the $K_1$ bracket.

At the first contact, stationarity in $u$ implies $F'_h (x)=p_*$ since $B_0=r+lambda_b [F_h (x)-r-p_* (x-r)]$, $x$ increases with $u$ and the outer sign test has positive derivative in $T_0$. Thus $S_0=K_0$ and this family attains the line all the way to $K_1$. The second contact has $p<p_*$ and $F_h (y)=B_1<B_0<m c_h$. It ties only at $K_1$ and its derivative there is below $lambda_b$. All trials near the first contact remain capped locally. The test $m c_h>=B_0$ is independent of $K_1$ and keeps every such trial on or above the tangent to the right. The same compactness and Hessian argument as on page 22 gives the right derivative. Hence $K_b=K_0$, $K_f=K_1$. Different free prices exclude mixing the two by page 14.

== Checking equality at the left endpoint
At $K=K_0$ any nondegenerate triple has $S_0<K_0$ and $D(S_0)>ell(S_0)$. Concavity gives strict inequality at $K_0$. On the open interval a tie forces both $S_0=K_0$ and a tie at $K_1$, so only the first family qualifies. The exterior calculation with the larger target $B_0$ avoids any division by a possibly nonpositive $B_1$.

#pp()
= Reproduction and scope

The supplement includes the sources, raw enclosures and a second computation of each transition. The certificate scripts run under Python 3.10 or later with the standard library. Run them with assertions enabled. The accompanying guide maps each calculation to its directory. All constants defining the small rectangles are stored as full decimal strings.

== Arithmetic and the exterior
The primary transition checks enclose values on an integer grid of step $10^(-54)$. Exponentials use range reduction, a Taylor bound and repeated squaring. Close to zero, derivatives of $N$ use the moments $integral_0^1 x^j e^(t x) dif x$ for $j=0,1,2,3$. For $abs(t)<1/16$ the degree 32 remainder is bounded by $2/(16^33 33!)$. To invert $p=1-(1+d)e^(-d)$, floating point may suggest a bracket. Rational endpoint signs or interval bisection decide it.

Each rectangle either fails a necessary condition, certifies both signs, lies inside a contact square, or is bisected. After direct interval evaluation the code can bound a function by its center value and an enclosure of its gradient along all displacements. For the first transition it can also use a Taylor lower bound, taking a lower bound on the least Hessian eigenvalue from its diagonal entries minus the absolute off-diagonal entry.

#tab((1.58fr,1fr,1fr),
 [Primary calculation],[Immediate],[Delayed],
 [Contact leaves],[8],[25],
 [Excluded or directly resolved],[4,735],[2,190],
 [Derivative bounds],[5,446],[3,275],
 [Total closed leaves],[10,189],[5,490],
 [Maximum depth],[42],[42])

== Interior signs and the illustrated loss
Let $rho$ be a lower bound on the distance from a trial center to the square boundary. If the Hessian exceeds $mu I$ and the gradient norm there is below $mu rho/2$, the minimum is unique and interior. Subtract the squared norm divided by $2 mu$ from the trial value for a lower bound. The trial itself gives an upper bound. The independent runs resolve the same signs using 9,721 and 1,414 closed leaves.

At $K=0.44$, an independent interval calculation gives $0.99950576138942273<Q(g)/g<0.99950576138942274$ and $1.0222309175<Q'(g)<1.0222309176$. The slope of the loss $g-Q(g)$ is $1-Q'(g)$, or about $-22.2309$ in the rescaled axes of Figure 1. The loss is convex between $K_b$ and $K_e$. Its chords bound it above and its tangents and zero bound it below. The 127 interior numerical trials are illustrative. No grid minimum enters the interval proofs.

#pp()
= References

#set par(justify:false,leading:0.68em,spacing:1.10em)
#set text(size:12.0pt)
\[1\] L. D. Kleiss. Equalization of loads on heat exchangers. #link("https://patentimages.storage.googleapis.com/3d/87/2c/30af8eef41e87f/US3167113.pdf#page=3")[US 3,167,113], 1965. See column 2, equation (1).

\[2\] E. A. Weiss. Automatic control systems for optimizing heat transfer to a fluid flowing through parallel connected heat exchangers. #link("https://patentimages.storage.googleapis.com/1e/9f/c0/28804c3d2778a0/US3322938.pdf#page=10")[US 3,322,938], 1967. See columns 2 and 6.

\[3\] G. L. Funk. Control of heat transfer from heat exchangers in parallel. #link("https://patentimages.storage.googleapis.com/af/56/62/6140180aeb4c54/US4381814.pdf#page=4")[US 4,381,814], 1983. See column 2, equations (1)–(3).

\[4\] J. Jäschke, S. Skogestad. Optimal operation of heat exchanger networks with stream split: Only temperature measurements are required. _Computers & Chemical Engineering_ 70 (2014), 35–49. #link("https://skoge.folk.ntnu.no/publications/2014/jaschke-hen-paper-cce-morari-issue/impress.pdf#page=3")[Theorem 1]. #doi("10.1016/j.compchemeng.2014.03.020")

\[5\] L. F. Bernardino, D. Krishnamoorthy, S. Skogestad. Optimal operation of heat exchanger networks with changing active constraint regions. _14th International Symposium on Process Systems Engineering_, Kyoto, 2022. #link("https://skoge.folk.ntnu.no/publications/2022/bernardino_pse2021-2022-HEX-with-changing-constraints/Bernardino_etal_PSE_2021_final.pdf#page=2")[Section 2].

\[6\] K.-M. Björk, T. Westerlund. Global optimization of heat exchanger network synthesis problems with and without the isothermal mixing assumption. _Computers & Chemical Engineering_ 26 (2002), 1581–1593. #doi("10.1016/S0098-1354(02)00129-1")

\[7\] M. Patriksson, C. Strömberg. Algorithms for the continuous nonlinear resource allocation problem — new implementations and numerical studies. _European Journal of Operational Research_ 243 (2015), 703–722. #doi("10.1016/j.ejor.2015.01.029") · #link("https://arxiv.org/abs/1501.07035")[Preprint].

\[8\] D. Bertsimas, V. F. Farias, N. Trichakis. The price of fairness. _Operations Research_ 59 (2011), 17–31. #doi("10.1287/opre.1100.0865")

\[9\] I. Pinelis. On the extreme points of moments sets. _Mathematical Methods of Operations Research_ 83 (2016), 325–349. #doi("10.1007/s00186-015-0530-0") · #link("https://arxiv.org/abs/1204.0249")[Preprint].

== Interpretation
The worst-case bank changes with the prescribed gain. A derivative of the frontier compares different designs. It is distinct from the marginal duty of an installed exchanger. The cubic law assumes a nonempty interval requiring three types. At a direct junction between the pair curve and full recovery the coefficient on page 20 is undefined.

#ss[#tag[Verification status.] The results combine analytical proofs and finite interval calculations. They have not been formalized end to end or tested on a physical installation. Whether the ordinary type is unique at every differentiability point within the three-type interval remains open.]
