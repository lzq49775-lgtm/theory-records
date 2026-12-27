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

= Appendix A. Recovery bounds for AMTD trains

This appendix proves the finite-length bounds and the two asymptotic claims in Section 9. We use the arithmetic mean temperature difference (AMTD) throughout, with unit prices. The capacity rates need not match. We impose no band on the ratio of terminal temperature differences.

== Model and comparison sets

A nonempty finite network has parallel trains of one to $n$ stages each. On a train of nominal cold heat capacity rate $x>0$, write the actual rate as $w=s x$. The common cold feed is the temperature origin. Every stage has its own fixed hot inlet $H_i$, hot heat capacity rate $v_i$ and conductance $K_i$, all positive and finite. Suppress the train index. With $theta_0=0$ and $D_i=H_i-theta_(i-1)$, set
$ u_i=1/(x(2/K_i+1/v_i)), quad r_i (s)=(2u_i)/(s+u_i), quad theta_i=theta_(i-1)+r_i (s)D_i. $
The duty $Q_i=w r_i D_i$ solves $Q_i=K_i (A_i+B_i)/2$, where $A_i=(1-r_i)D_i$ and $B_i=(1-w r_i/v_i)D_i$. A feasible point has $s>0$ and $D_i,A_i,B_i>0$ at every stage. For a train of length $k$, write $theta=theta_k$ and $V(s x)=s x theta(s)$.

At $s=1$ compute half the published score on each train using
$ f_0=0, quad f_i=r_i (1) ((theta_i (1)+theta_(i-1) (1))/2-f_(i-1)), quad c=sum_(i=1)^k f_i=P/2. $
All nominal rates are feasible and all trains have the same $c$. The scores may differ after redistribution. Let $R_0$ and $R_1$ be the sums of the train duties before and after a feasible change at fixed total rate. The gain is $G=R_1/R_0-1$.

#claim[Theorem A.] Let $G_n^"all"$ be the supremum of $G$ over all such networks, nominal points and redistributions. For $G_n^"opt"$, take the supremum over those same data for which the endpoint attains a maximum under only the total-rate and strict feasibility conditions. Put
$ sigma=max_(a>0) (1-e^(-a))^2/a, quad kappa=3-2sqrt(2). $
For integer $n>=2$,
#eq[$ G_n^"opt" <= G_n^"all" <= M_1 (n)=(sqrt(4+18sigma n)-2)/9, \
G_n^"opt" <= M_2 (n)=(1-2/n)((32(kappa n+1))/27)^(1/3). $]
Both suprema vanish for $n=1,2$. As $n->infinity$,
$ G_n^"all" tilde.op (sqrt(2sigma)/3)sqrt(n), quad
 G_n^"opt" tilde.op ((32kappa)/27)^(1/3)n^(1/3). $
Section A.11 sharpens both bounds at finite length. Two-train networks suffice for both asymptotic lower bounds.
#pagebreak()

= A.1  Marginals and feasible transfers

== Feasibility and strict concavity

Primes on functions of $s$ denote differentiation in that variable. The prefix marginal $m_i (s)=(s theta_i (s))'$ equals the derivative of its duty with respect to the dimensional rate $w$, since the factors $x$ and $1/x$ cancel. Write $m=m_k$. At a stage put $F_i (s)=s r_i (s)$. Then $r'_i<0$, $F'_i=r_i^2/2$ and $F''_i=r_i r'_i$. The prefix balances give
$ theta'_i &=(1-r_i)theta'_(i-1)+r'_i D_i, \
m_i &=(1-r_i)m_(i-1)+r_i theta_(i-1)+F'_i D_i, \
m'_i &=(1-r_i)m'_(i-1)-2s r'_i theta'_(i-1)+F''_i D_i. $
The last line uses $F'_i=r_i+s r'_i$. Starting with zero inlet temperature and marginal, induction gives $theta'_i<0$, $m_i>0$ and $m'_i<0$ for every nonempty feasible prefix.

The two terminal conditions for $D_i>0$ reduce to $s>u_i$ and $s x(1/v_i-2/K_i)<1$. They intersect the existing prefix interval with an open interval. Requiring $H_i>theta_(i-1) (s)$ can only remove its lower end, since the preceding outlet decreases with $s$ or is constant for the feed. The feasible set of a train is therefore an open interval when nonempty.

Consequently the network domain at fixed total rate is convex and relatively open. Total duty is strictly concave there. At any attained maximum, a small transfer in either direction between any two trains gives equality of their marginals. Conversely, equal marginals at a feasible point imply a unique global maximum.

== Comparing the nominal marginal and the score

Work at $s=1$ and omit this argument. Put $h_i=m_i-f_i$, $h_0=0$. Since $m_i=theta_i+theta'_i<theta_i$ for $i>=1$, the identities
$ m_i-m_(i-1)&=r_i ((theta_i+theta_(i-1))/2-m_(i-1))>0, \
f_i-(m_i-m_(i-1))&=r_i h_(i-1), quad h_i=f_(i-1)+(1-r_i)h_(i-1) $
give $f_i>0$ and $h_i>=0$ by induction. In particular $m<=c$ and $f_(i-1)+f_i<=m_i$.

Trains of length one or two have $c=m$. At length three $sum_(i=1)^3 f_i=m_3+r_3 f_1<(3m_3)/2$, since $m_3>r_3 theta_2>2r_3 f_1$. To extend the estimate, let $L_j=sum_(i=1)^j f_i$ and add adjacent pairs. If $L_j<=(j m_j)/2$, then
$ L_(j+2)<=L_j+m_(j+2) <= j/2 m_j +m_(j+2) <= (j+2)/2 m_(j+2). $
Starting from length two or three gives the bound for all longer trains. Including length one, we obtain for every $1<=k<=n$ with $n>=2$,
#eq[$ 0<2/n<=m(1)/c<=1. $]
For a network with at most two stages per train, the nominal point already has equal true marginals. Allowing zero transfer gives both suprema equal to zero.
#pagebreak()

= A.2  From a network to individual cold rises

== Accounting for the whole change of each train

A donor D reduces its rate from $x_D$ to $t x_D$, $0<t<1$. A receiver R increases its rate from $x_R$ to $z x_R$ with $z=1+d$, $d>0$. For each changing train define
$ Delta=abs(w-x), quad C=V(x)/(c Delta), quad g=abs(V(w)-V(x))/(c Delta). $
The quantities $C_D=(theta_D (1))/(c(1-t))$ and $C_R=(theta_R (1))/(c d)$ measure how much nominal duty is associated with a unit of flow transferred. The quantities $g_D,g_R$ are positive secant slopes divided by $c$. Section A.1 gives
$ g_D>=(m_D (1))/c>=2/n, quad g_R<=(m_R (1))/c<=1. $

#claim[Pairing rule.] Suppose that for every donor and receiver in the network a fixed $M>=0$ satisfies
#eq[$ g_R-g_D<= M(C_D+C_R). $]
Then $G<=M$. Indeed, if the total released rate is $L>0$, assign rate $(Delta_D Delta_R)/L$ to each pair. These rates sum to the entire change of each train along its row or column. Multiply the pair inequality by the assigned rate times $c$ and sum. The left side is $R_1-R_0$, while the right side is $M$ times the nominal duty of the changing trains. Unchanged trains only increase $R_0$. For $L=0$ the assertion is immediate.

== A linear decomposition at a reference rate

Use a reference rate as the unit of flow. For now it is $x$. Let $delta_i=theta_i (1)-theta_(i-1) (1)>0$. Then $H_i=sum_(j<i) delta_j+delta_i/(r_i (1))$. Since temperatures, marginals and scores are linear in the hot inlets for fixed equipment, we may decompose the train into unit rises with weights $delta_i$. The unit rise at $i$ has hot inlets zero before $i$, $1/(r_i (1))$ at $i$ and 1 thereafter. It is a basis vector and can have zero driving differences.

For that vector, the outlet at stage $i$ at rate $s$ is $(1+u_i)/(s+u_i)$. Each later stage multiplies its difference from 1 by $(s-u_j)/(s+u_j)$. The final outlet contribution $T_i (s)$ and normalized duty contribution $s T_i (s)$ thus satisfy
$ E_i (s)&=s/(s+u_i) product_(j>i) (s-u_j)/(s+u_j), \
 T_i (s)&=1-(s-1)/s E_i (s), quad s T_i (s)=1+(s-1)(1-E_i (s)). $
In particular the marginal contribution at the reference rate is $1-E_i (1)$. For reference rate $t x$ instead of $x$, replace every $u_j$ by $u_j/t$ and the argument $s$ by $s/t$. Each set of inlets is held fixed when differentiating.

#tag[Contribution to the nominal score.] For the unit rise at $i$ the reference outlet equals 1 from stage $i$ onwards. The half-score coefficient $p_i$ therefore has the recursion
$ b_i=(r_i (1))/2=u_i/(1+u_i), quad b_j=r_j (1)(1-b_(j-1)) quad (j>i), quad p_i=sum_(j=i)^k b_j. $
Here the $b_j$ depend on the starting index $i$. Each lies strictly between zero and one. By linearity $c=sum_i delta_i p_i$ and $theta(1)=sum_i delta_i$.
#pagebreak()

= A.3  How much nominal duty a donor needs

#claim[Lemma A.1.] At a feasible reduction from $x$ to $t x$, the donor satisfies
#eq[$ C_D >= 9/(2(n-4/35)) > 9/(2n) . $]

== An upper bound for each score coefficient

The lower flow must satisfy $t>u_j$ at every stage. Set
$ rho=(2t)/(1+t), quad M(t)=rho/(1+rho)=(2t)/(1+3t). $
Thus all nominal fractions $r_j (1)$ lie below $rho<1$. For a unit rise at $i$, increasing a single nominal fraction at $j>=i$ increases $p_i$. Indeed, the derivative of its local term $b_j$ with respect to that fraction is either $1/2$ or $1-b_(j-1)>0$. Its contribution to the derivative of the whole sum is multiplied by
$ sum_(a=0)^(k-j) (-1)^a product_(l=j+1)^(j+a) r_l (1), $
where the empty product is 1. Pairing consecutive terms shows positivity, since each successive product is smaller.

Replace the $ell=k-i+1$ fractions by $rho$. Write $M=M(t)$ for this argument. The successive terms in the resulting sum are $M+(rho/2-M)(-rho)^j$ for $0<=j<ell$. The alternating sum of the powers is at least $1-rho$, also for $ell=1$. Since $M-rho/2=M(1-rho)/2$,
$ p_i <= ell M-(M-rho/2)sum_(j=0)^(ell-1)(-rho)^j
 <= (n-(1-rho)^2/2) M. $

== Retaining the finite geometric remainder

The simpler bound $p_i<=n M$ already suffices for $C_D>=9/(2n)$ because $(1-t)M<=2/9$. To retain the remainder, put $zeta=rho(1-rho)<=1/4$ and
$ a=9/2 (1-t) M=(9zeta)/(2+zeta), quad 1-a=(2(1-2rho)^2)/(2+zeta)>=8/9(1-2rho)^2. $
Using $n>=2$ gives
$ n-a p_i/M &>= (n-1/2)(1-a)+(1-rho)^2/2 \
 &>= 4/3 (1-2rho)^2+(1-rho)^2/2
 =4/35+(35rho-19)^2/210. $
The first line follows by expanding $n(1-a)+a(1-rho)^2/2$ and using $(1-rho)^2<=1$. Multiply the resulting bound on $(1-t)p_i$ by $delta_i$ and sum. Then
$ (1-t)c<=2/9(n-4/35)theta(1). $
Dividing by the positive factors proves the lemma. The improvement is uniform in the nominal flow, the number of trains and all fixed equipment parameters. $square$
#pagebreak()

= A.4  Receiver estimates and arbitrary endpoints

#claim[Lemma A.2.] For a receiver ending at $z=1+d$, put $lambda_R=(m_R (z))/c$. Then
#eq[$ g_R^2<=4sigma C_R, quad d g_R<=4, quad g_R^3<=8lambda_R C_R. $]

For a nominal unit rise, set $alpha_i (s)=-log E_i (s)$ and $eta_i=1-e^(-alpha_i (z))$. By Section A.2, $c g_R=sum_i delta_i eta_i$. At $s=z$,
$ d alpha_i (z)&=d log(1+u_i/z)+d sum_(j>i) log(1+(2u_j)/(z-u_j)) \
 &<= u_i+2 sum_(j>i)u_j <= 2b_i+2 sum_(j>i) (b_j+b_(j-1))<=4p_i. $
Here $log(1+y)<=y$, $z-u_j>d$, $u_i<=2b_i$ and $u_j<=r_j (1)=b_j+r_j (1)b_(j-1)$ for $j>i$. Thus $d sum_i delta_i alpha_i (z)<=4c$. Using $eta_i<=alpha_i (z)$ gives $d g_R<=4$. Using $eta_i^2<=sigma alpha_i (z)$ and Cauchy–Schwarz with weights $delta_i$ gives
$ c^2 g_R^2<=theta_R (1)sum_i delta_i eta_i^2<=4sigma theta_R (1)c/d. $

#tag[Final marginal.] For $y>=0$, $log(1+y)>=y/(1+y)$. Apply this to the first and subsequent logarithms above. The corresponding terms in $-d alpha'_i (z)$ satisfy
$ (d u_i)/(z(z+u_i))<=u_i/(z+u_i), quad
 (2d u_j)/((z-u_j)(z+u_j))<=(2u_j)/(z+u_j). $
It follows that $-d alpha'_i (z)<=alpha_i (z)$. Writing $a=alpha_i (z)$, the endpoint marginal contributed by this unit rise is
$ eta_i+d e^(-a)alpha'_i (z)>=1-(1+a)e^(-a)>=eta_i^2/2. $
The last difference is $e^(-a)(sinh a-a)>=0$. Summing and applying the same Cauchy–Schwarz bound gives $g_R^2<=2lambda_R d C_R$. Multiply by $g_R$ and use $d g_R<=4$. $square$

== Closing the first bound

Suppose $C_D>=A>0$. For a pair with $g_R>g_D$, the preceding bounds give
$ (g_R-g_D)/(C_D+C_R) <= max_(g>=0) (g-2/n)/(A+g^2/(4sigma))
 = (2sigma)/(2/n+sqrt((2/n)^2+4A sigma)). $
Indeed, the positive root $m$ of $A m^2+(2/n)m=sigma$ bounds the fraction, with equality at $g=(2sigma)/m$ by completing the square. Pairs with nonpositive net benefit satisfy the same bound. The pairing rule with $A=9/(2n)$ gives $M_1 (n)$. Taking $A=9/(2(n-4/35))$ gives the smaller bound. The term $2/n$ stays unchanged. Both bounds pass to any nonempty comparison set by taking its supremum.

#pagebreak()

= A.5  The donor’s marginal at the lower rate

The receiver estimate for $g_R^3$ uses its final marginal. To exploit equality of marginals we need a joint bound on the donor’s final marginal and nominal score. Throughout Sections A.5 and A.6 the donor moves from $x$ to $t x$, $0<t<1$. Put
$ N=n M(t), quad B=max{2,(2kappa)/(t(1-t))}, quad a_j=u_j/t<1. $

== A unit rise at the lower rate

Use the decomposition of Section A.2 with reference rate $t x$. For the unit rise at $i$ let $mu_i$ be its marginal there, $T_i$ its contribution to the nominal outlet at the higher flow, and $P_i$ its contribution to the nominal *half*-score. Define
$ U_i &= log(1+a_i)+ sum_(j>i) log((1+a_j)/(1-a_j)), \
 W_i &= log(1+u_i)+ sum_(j>i) log((1+u_j)/(1-u_j)). $
The product for $E_i$ at relative rates 1 and $1/t$ gives
$ mu_i=1-e^(-U_i), quad T_i=1-(1-t)e^(-W_i). $

#tag[Score and marginal together.] At nominal flow the outlet of stage $i$ for this vector is $(t+u_i)/(1+u_i)<1$, and later stages all have inlet level 1 on the hot side. Thus the nominal cold rises are nonnegative and sum to $T_i$. Each of their score coefficients is bounded by $N$ by Section A.3. Each is also bounded by
$ (r_i (1))/2+sum_(j>i) r_j (1) <= W_i. $
Indeed $b_j<=r_j (1)$, and $log(1+y)>=y/(1+y)$ bounds the first term and each later term by the corresponding logarithm. Hence $P_i<=min(N,W_i) T_i$. As $mu_i<=1$ and $W_i e^(-W_i)<=1-e^(-W_i)<=T_i$, we obtain
#eq[$ P_i (mu_i-T_i)<=(1-t)P_i e^(-W_i)<=(1-t) T_i^2. $]

== Bounding the marginal alone

Let $b=tanh(y/2)$ and $f(y)=log((1+t b)/(1-t b))$ for $y>=0$. Its derivative $t(1-b^2)/(1-t^2 b^2)$ decreases from $t$. Thus $f(y)<=t y$ and $f$ is subadditive by integrating its decreasing derivative. Each tail term of $W_i$ is $f$ of the corresponding term of $U_i$. For the first term $log(1+t a_i)>=t log(1+a_i)>=f(log(1+a_i))$. Hence $W_i>=f(U_i)$. Put $q=tanh(U_i/2)$. Then
$ mu_i/T_i <= (2q)/(1+q) dot (1+t q)/(t[1+(2-t)q]) <= (2kappa)/(t(1-t)) <=B. $
The middle inequality follows upon clearing positive factors from the identity
$ kappa(1+q)[1+(2-t)q]-(1-t)q(1+t q)=[sqrt(2)-1+(t+sqrt(2)-2)q]^2. $
#pagebreak()

= A.6  A bound for attained maxima

#claim[Lemma A.3.] Put $lambda_D=(m_D (t))/c$. Then $lambda_D/C_D^2<=kappa n+1$.

#tag[Proof.] Expand $(N T_i-P_i)(B T_i-mu_i)>=0$ and use the joint estimate of Section A.5. Dividing by $T_i>0$ gives a linear inequality
$ (B-1)P_i+N mu_i<=[N B+(1-t)] T_i. $
Multiply by the actual cold rises at the lower rate and sum. Write $m=m_D (t)$ and $T=theta_D (1)$. Linearity gives $(B-1)c+N m<=[N B+(1-t)]T$ and $0<m<=B T$. Multiply the first inequality by $4m$ and use $(2m-B T)^2>=0$ to get
$ 4(B-1)m c <=[N B^2+4(1-t)B] T^2. $
Since $C_D=T/(c(1-t))$, it follows that
$ lambda_D/C_D^2 = ((1-t)^2 m c)/T^2
 <= n ((1-t)^2 M(t) B^2)/(4(B-1)) + ((1-t)^3 B)/(B-1). $

#tag[Leading term.] When $B=2$ the coefficient of $n$ is $((2t)(1-t)^2)/(1+3t)<=1/6<kappa$. To verify the bound, write $1+3t-12t(1-t)^2$ as
$ cases((1-9t/2)^2+t^2(15/4-12t) & "for" t<=1/4,
 (t-1/4)^2(18-12t)+(6t-1)/8 & "for" t>=1/4). $
When $B>2$, substitute $B=(2kappa)/(t(1-t))$. The coefficient is at most $kappa$ because
$ (1+3t)(2kappa-t+t^2)-2kappa(1-t)=t[3(t-1/3)^2+8kappa-4/3]>=0. $

#tag[Remainder.] The second term is at most 1, since
$ B[1-(1-t)^3]>=3B t(1-t)>=6kappa>1. $
This proves the lemma. $square$

== Combining both sides of a transfer

At an attained maximum $lambda_R=lambda_D$. More generally it suffices to check $lambda_R<=lambda_D$ for every pair. With $lambda=lambda_D$, Lemma A.2 gives $C_R>=g_R^3/(8lambda)$. Section A.2 gives $g_R<=1$ and $g_D>=2/n$, so $g_R-g_D<=(1-2/n)g_R$. Therefore
$ (g_R-g_D)/(C_D+C_R) <= (1-2/n) max_(g>=0) g/(C_D+g^3/(8lambda))
 = (1-2/n)((32lambda)/(27 C_D^2))^(1/3). $
The maximum is at $g^3=4lambda C_D$. Lemma A.3 and the pairing rule give $M_2 (n)$. Active inequalities beyond strict physical feasibility may prevent the two-sided variations used in Section A.1. In that case the marginal ordering needs independent verification.

#pagebreak()

= A.7  Realizing the lower bounds

Both constructions use two trains, with nominal rates $x_D=1$ and $x_R>0$. We choose the units of rate and temperature so that the first donor block has hot inlet 1. Each network has a fixed total rate $1+x_R$. A common rescaling of all rates and conductances leaves the fractions, scores, marginals and gain unchanged, so a prescribed total can also be used.

== Fixed equipment for prescribed fractions

On a train with nominal rate $x$, any list $0<u_i<1$ can be realized by
$ v_i=4x, quad K_i=(2x)/(1/u_i-1/4). $
Substitution gives the required $u_i$ and $(w r_i (s))/v_i=(s u_i)/(2(s+u_i))<1$. Thus $s>u_i$ and $D_i>0$ suffice for both terminal differences to be positive. Each construction selects the nominal rate, all inlets and all equipment parameters before varying the split.

#tag[Constant hot inlets.] Consider $j$ stages with a common parameter $u$ and independent hot inlets all at level 1. Use the notation $T_j (s,u)$ and $m_j (s,u)$ locally for the outlet and marginal of this entire block. Let $c_j (u)$ be its nominal half-score. Write $b(s)=(s-u)/(s+u)$. For $s>u$ the driving differences are $b(s)^(i-1)>0$. The outlet is a geometric sum. Differentiating its duty yields
#eq[$ T_j (s,u)=1-b(s)^j, quad
 m_j (s,u)=1-b(s)^j (1+(2j u s)/(s^2-u^2)). $]
Scaling every inlet by a positive factor scales all three quantities by that factor. The dependence on $x$ has cancelled, which allows us to balance nominal scores before selecting the absolute receiver rate.

== A nominal score estimate uniform in the stage parameter

Let $r=(2u)/(1+u)$, $b=b(1)=1-r$ and $M=M(u)=r/(1+r)$. The half-terms satisfy
$ f_i=r (1-(b^i+b^(i-1))/2-f_(i-1)), quad f_0=0. $
Substitution gives the solution
$ f_i=M+beta b^i+gamma(-r)^i, quad
 beta=-(r(1+b))/2, quad gamma=-M-beta. $
The sum of the $beta$ terms is bounded in absolute value by $abs(beta)b/(1-b)<=1$. The alternating sum of powers of $-r$ has absolute value at most 1, and $abs(gamma)<=3/2$. Consequently
$ c_j (u)=j M(u)+O(1) $
uniformly over $j>=1$ and $0<u<1$. Uniformity matters because one construction takes $u$ towards zero and both use receiver parameters tending to one.
#pagebreak()

= A.8  The square-root lower bound

The function $a mapsto (1-e^(-a))^2/a$ tends to zero as $a$ tends to zero or infinity. Its derivative has the sign of $1+2a-e^a$. This strictly concave expression vanishes at zero, has initial slope 1 and eventually becomes negative. Its unique positive zero $a_*$ therefore satisfies
$ e^(a_*)=1+2a_*, quad a_* approx 1.25643121, quad sigma=(1-e^(-a_*))^2/a_*. $

== An equal-score split and a feasible comparison

Take $n$ large. The donor is a unit-inlet block of $n$ stages with $u_D=1/3$. Reduce its rate to $t=1/3+1/n$. Use the nearest positive integer $ell$ to $sqrt((2a_* n)/9)$ and choose the receiver parameters
$ u_R=1-1/n, quad d=(2ell)/a_*, quad x_R=(1-t)/d, quad
 H_R=(c_n (1/3))/(c_ell (u_R)). $
All $ell$ receiver inlets equal $H_R$. The half-scores coincide exactly. Increasing the receiver rate to $x_R (1+d)$ preserves the total, and $ell<=n$ for sufficiently large $n$. Every stage heats strictly throughout the transfer by Section A.7.

The uniform estimate gives $c_n (1/3) tilde.op n/3$ and $c_ell (u_R) tilde.op ell/2$. Therefore
$ H_R tilde.op (2n)/(3ell), quad x_R H_R tilde.op (2a_* n)/(9ell^2) ->1. $
Both unit-inlet blocks have nominal outlet tending to 1. Thus $R_0->2$. At $s=1+d$ the receiver satisfies
$ ell log((s+u_R)/(s-u_R))=(2ell u_R)/s+O(ell/s^3)->a_*, quad T_ell (s,u_R)->1-e^(-a_*). $
The donor’s final duty is bounded by 1. Since $x_R (1+d)->2/3$, we obtain
$ R_1/sqrt(n) -> 4/(3sqrt(2a_*))(1-e^(-a_*)), quad
 G/sqrt(n)->(sqrt(2sigma))/3. $
This matches the leading term of $M_1 (n)$ and proves the asserted limit for $G_n^"all"$.

== Why no interior maximum is needed

For sufficiently large $n$ the supremum for this network is approached at a boundary. For fixed $n$, let the donor rate decrease to $1/3$ from above. Its marginal tends to 1 by the block formula for $n>=2$. The limiting relative receiver rate is $s_b=1+(2/3)/x_R$, with $s_b/(1+d)->1$ as $n$ grows. The unit-inlet receiver marginal there tends to $1-(1+a_*)e^(-a_*)>0$. Its actual marginal grows in proportion to $H_R$. For large $n$ the derivative of total duty with respect to the donor rate is already negative at the left limit. Strict concavity makes it negative throughout the feasible interval. The excluded endpoint has a zero terminal difference.
#pagebreak()

= A.9  A donor for an attained optimum

In this construction a long block keeps the donor’s nominal duty small relative to its score. Two final stages raise its marginal at low flow. We choose the receiver in Section A.10 to match this marginal. Take
$ t=n^(-1/5), quad epsilon=t, quad q=1/sqrt(2), quad A=1/(t(1+2q)). $

== Selecting the hot inlets once

The donor has nominal rate 1 and final rate $t$. Its first $n-2$ stages have common parameter $u=t(1-epsilon)$ and hot inlet 1. Prescribe the last two cold rises $delta_i^L$ at the lower rate by
$ u_(n-1)=t epsilon, quad delta_(n-1)^L=A, quad
 u_n=t q, quad delta_n^L=epsilon. $
In succession set $H_i=theta_(i-1) (t)+delta_i^L/(r_i (t))$ for these two stages. Hold the resulting inlets fixed when changing flow or differentiating. All $u_i<t$. The two driving differences are positive at $t$ by construction and remain positive at larger rates because every feasible prefix outlet decreases. Section A.7 gives strict physical feasibility on $[t,1]$ and continuity gives feasible neighborhoods of both endpoints.

== Nominal duty and score

The first block’s outlet tends to 1 at both rates. At nominal flow its residual is at most $e^(-2(n-2)u)$ since $log((1+u)/(1-u))>=2u$. At the lower rate the residual is $(epsilon/(2-epsilon))^(n-2)$. Its nominal half-score is $(n-2) M(u)+O(1) tilde.op 2n t$.

Use the unit rises at $t$ from Section A.5. The rises in the first block together contribute $1+o(1)$ to the nominal outlet. Indeed, setting the last two rises to zero in this decomposition gives both final hot inlets equal to the block outlet at $t$. The resulting nominal outlet lies between the two block outlets. The rise $A$ contributes
$ A [1-(1-t)/(1+t epsilon) dot (1-t q)/(1+t q)]
 =A[t(1+2q)+o(t)] ->1. $
The final rise contributes at most $epsilon$. Thus $theta_D (1)->2$. Every nominal prefix outlet is bounded. Section A.1 gives $0<f_i<=m_i<=theta_i$ at the nominal point. The final two fractions are $O(t)$, so the recursion for $f_i$ shows that the last two stages add only $O(t)$ to the score. Hence the donor’s nominal half-score satisfies $c_D tilde.op 2n t$.

== Marginal at the reduced rate

Every unit rise has marginal between 0 and 1 at its reference rate. The first block’s rises sum to at most 1, so Section A.5 gives
$ m_D (t)= A [1-1/(1+epsilon) dot (1-q)/(1+q)]+O(1)
 tilde.op (2q)/((1+q)(1+2q)t)=(2kappa)/t. $
The final donor duty is bounded since $t theta_D (t)<=t(1+A+epsilon)$.
#pagebreak()

= A.10  Matching the marginals and the limit

Use the donor of Section A.9. For the receiver take the nearest positive integer $ell$ to $(4kappa n)^(1/3)$, a parameter $u_R=1-epsilon$ and a common inlet
$ H_R=c_D/(c_ell (u_R)) tilde.op (4n t)/ell. $
This gives exact equality of the nominal scores for all sufficiently large $n$. In particular, $ell<=n$ and $0<u_R<1$.

== An interior solution with fixed equipment

First solve for the positive relative increment $d$ in
#eq[$ H_R m_ell (1+d,u_R)=m_D (t). $]
The left side is continuous and strictly decreasing to zero by Sections A.1 and A.7. At $d=0$ the unit-inlet marginal tends to 1 because $b(1)=epsilon/(2-epsilon)$ and $b(1)^ell (1+ell/epsilon)->0$ in the block formula. Thus the ratio of the initial left side to the right side grows in proportion to $n^(2/3)t^2$ and tends to infinity. A unique positive solution exists for all sufficiently large $n$.

Now set $x_R=(1-t)/d$ and realize the equipment as in Section A.7. The equation remains unchanged because the dimensional marginal is independent of the nominal scale when $s$, $u_i$ and $H_i$ are prescribed. The transfer conserves total flow and is feasible along the entire segment. Both endpoints have strictly positive approaches. The equality of true marginals at the final split and strict concavity give an attained, unique global maximum for this network.

== Size of the transfer

Put $d_0=(16/kappa)^(1/3)n^(2/3)t$. For any fixed $xi>0$ take $s=1+xi d_0$ and $h=(2ell u_R)/s$. Then $ell/s->0$ and the two terms in the block formula satisfy
$ ell log((s+u_R)/(s-u_R))=h+O(ell/s^3), quad
 (2ell u_R s)/(s^2-u_R^2)=h+O(ell/s^3). $
The remainders are $o(h^2)$ because $ell s->infinity$ and $u_R->1$. From $1-e^(-h)(1+h) tilde.op h^2/2$ we get $m_ell (s,u_R) tilde.op h^2/2$ and $T_ell (s,u_R) tilde.op h$. Therefore
$ (H_R m_ell (1+xi d_0,u_R))/(m_D (t))
 tilde.op (4n t^2 ell)/(kappa xi^2 d_0^2) -> xi^(-2). $
Bracketing with any fixed $0<xi<1$ and $xi>1$ gives $d tilde.op d_0$ by monotonicity. Hence $ell d tilde.op 4n t$ and $x_R H_R->1$. The nominal duty tends to $2+1=3$. At $s=1+d$ the same expansion gives $x_R s H_R T_ell (s,u_R) tilde.op 2ell$. The donor contributes bounded duty, so
#eq[$ G/n^(1/3) -> 2/3(4kappa)^(1/3)=((32kappa)/27)^(1/3). $]
This matches $M_2 (n)$ to leading order and completes Theorem A. Both constructions allow small absolute approaches and large inlet temperatures as the length grows. $square$

#pagebreak()

= A.11  Retaining the receiver’s endpoint terms

Both estimates can be sharpened at finite $n$. Set $b=2/n$, $A=9/(2(n-4/35))$, $K=kappa n+1$ and $z_0=2sigma$. For an arbitrary positive pair gain, Section A.4 allows the restriction $b<g=g_R<=1$. The maximum of the rational bound there occurs at $v=min(1,b+sqrt(b^2+4sigma A))$ on the closed interval. Hence
$ G_n^"all" <= (v-b)/(A+v^2/(4sigma)). $
This also holds for $n=2$, for which the right side vanishes.

== A product estimate at the increased rate

Let $z=1+d$ and $E=E_i (z)$ as in Section A.2. Each factor $F$ in the product satisfies $0<F<1$ and $2z F'<=1-F^2$, by direct differentiation. This property is closed under multiplication since
$ (1-F^2)H+(1-H^2)F=(F+H)(1-F H)<=1-(F H)^2. $
For $eta=1-E$ the high-rate marginal is $m_H=eta-d E'$, so
$ 2z m_H>=2eta+d eta^2. $
Also $z eta<=u_i+2sum_(j>i) u_j<=4p_i$ by bounding the product deficit by the sum of the individual deficits and using Section A.4. Summing with weights $delta_i$, then applying Cauchy–Schwarz to the squared terms, gives
$ z g<=4, quad g^2+2g C_R<=2z lambda_R C_R, quad g^3+2g^2 C_R<=8lambda_R C_R. $

== A tighter bound at a maximum

Use $g^2<=2z_0 C_R$, $lambda_R<=lambda_D<=K C_D^2$ and $27C_D^2 C_R<=4(C_D+C_R)^3$. Together they imply
$ g^3(1+g/z_0)<=32/27 K (C_D+C_R)^3. $
For a positive gain, $g_D>=b$ now bounds the pair ratio by $(1-b/g)(z_0/(z_0+g))^(1/3)(32K/27)^(1/3)$. Its logarithmic derivative has the sign of $4b g+3b z_0-g^2$. Thus with $p=min(1,2b+sqrt(4b^2+3b z_0))$,
#eq[$ G_n^"opt" <=(1-b/p)(z_0/(z_0+p))^(1/3)(32K/27)^(1/3). $]
For $n>2$ this strictly improves $M_2 (n)$ and preserves its leading term. The marginal ordering is essential here. Appendix B instead optimizes over feasible endpoints without imposing that ordering.

#pagebreak()

= Appendix B. Exact gain at any finite length

Use the assumptions and notation of Appendix A. This appendix treats feasible redistributions, including networks whose best value can only be approached. Here $g$ and $C$ are normalized by the common half-score. For $a>0$, define
$ cal(D)_n (a)=inf (g_D + a C_D), quad cal(R)_k (a)=sup (g_R-a C_R), $
over all single donors and receivers of at most $n$ and $k$ stages respectively. Each train has strictly positive approaches at both rates.

#claim[Theorem B.] For $n>=3$, $G_n^"all"$ is the unique positive $a$ satisfying
#eq[$ cal(D)_n (a)= max_(2<=m<n, "even" m) B_m (a). $]
Here $B_m$ is explicit in Section B.1. The donor envelope in Section B.2 requires just one real minimization with a unique global minimizer. Two trains suffice to approach the bound. For $n=1,2$ the answer is zero. For $n>=2$ it increases strictly with the cap.

#image("../fig/lengths.png",width:100%)
#cap[*Figure B1.* (a) Each point is a supremum for the stated cap. The dashed curve is the simpler upper bound $M_1$ of Theorem A. (b) The difference $sqrt(2sigma n)/3-G_n^"all"$ converges to the constant in Section B.7. The first switch from $m=2$ to $m=4$ occurs at $n=35$. The horizontal scales differ. All nonzero gains plotted here have two rational enclosure checks.]

== Why a comparison of envelopes is sufficient

Section A.2 shows that $cal(R)_k (a)<=cal(D)_n (a)$ precludes gain above $a$ from any pair of those lengths. A strict violation can be realized by choosing nominal flow scales so that one train releases what the other gains. Scaling all hot inlet temperatures relative to the feed on either train then matches the scores without changing $g$ or $C$. Section B.4 makes this precise for the limiting equipment.

#pagebreak()

= B.1  Maximizing the receiver expression

Take a single unit rise at the nominal rate and start numbering at its first stage. Write $r_i=r_i (1)$, $z=1+d$, $y=d/(2+d)$, $alpha=(1+y)/2$, and $l=a/d=a(1-y)/(2y)$. Section A.2 gives the secant numerator $h$, score $p$ and objective
$ psi(r)=r/(2z-d r), quad h=1-(1-psi(r_1))product_(i>1)(1-2psi(r_i)), \
 b_1=r_1/2, quad b_i=r_i (1-b_(i-1)) quad (i>1), quad p=sum_i b_i, quad (h-l)/p . $
Actual train ratios are averages of these ratios weighted by each rise times its positive score. For a nonnegative bound $L$, it suffices to prove $h-l<=L p$ on the vertices $r_i in {0,1}$. Indeed $psi$ is increasing and convex, all factors are nonnegative and $p$ is affine in each coordinate separately. The zero vertex satisfies the inequality before division.

== Which stage patterns suffice

If the first entry is 1 and there are $j$ ones in all, $h=1-alpha y^(j-1)$ and $p>=j/2$. The initial run contributes $1/2$ per entry. Each later run contributes $1,0,1,0,dots$ in order. If the first entry is zero with $m$ ones after it, $h=1-y^m$ and $p>=ceil(m/2)$. Consecutive placement minimizes both scores in their respective classes. A negative numerator is already covered by $L>=0$.

Call the first family $A_j$, and retain the second as $B_m$ for even $m$. Odd $m$ is covered by $A_(m+1)$ since $alpha<1$. For even $j<k$, $B_j$ covers $A_j$ since $alpha>y$. For odd $j<k$, average the undivided inequalities for $B_(j-1)$ and $A_(j+1)$. Their scores average to $j/2$ and their mean $h$ exceeds the one for $A_j$ by $y^j (1-y)/4$. At $j=1$ use $h=p=0$ for $B_0$. This leaves just $A_k$ and the even $B_m$ for $2<=m<k$.

== Maximizing over the change in rate

For $0<a<2m$, put $y_m=(a/(2m))^(1/(m+1))$. Direct differentiation gives
#eq[$ B_m (a)=sup_(0<y<1) 2/m (1-y^m-l)=2/m [1-(m+1)y_m^m+m y_m^(m+1)]. $]
For $a>=2m$ the supremum is zero. The remaining term $A_k (a)=sup_(0<y<1) 2/k (1-alpha y^(k-1)-l)$ is maximized at the unique root $y^k (k-1+k y)=a$ when $0<a<2k-1$ and has supremum zero for larger $a$ including equality. At $a=0$ both families use $y arrow.r 0^+$.

== Locating the maximizing even length

Extend $m$ continuously to $m>a/2$, put $w=log(2m/a)/(m+1)$ and $u=m w$. Differentiating the maximized value gives
$ (m^2 e^u)/(2u) (d B_m)/(d m)=(1-e^(-w))/w-(e^u-1-u)/u. $
The derivative of the first fraction in $w$ lies in $[-1/2,0]$ by its integral representation $integral_0^1 e^(-w t) dif t$. The derivative of the second in $u$ is at least $1/2$ by its series. Since $u'>0$ and $w'+u'=1/m$, the difference decreases strictly from 1 to negative infinity. Hence there is a single peak on the positive part. It suffices to compare the neighboring allowed even integers, or the relevant end of a truncated range.

#pagebreak()

= B.2  Minimizing the donor expression

Take a unit rise at the *lower* flow $t x$, $0<t<1$, and start numbering at this stage. Let $q=(1-t)/(1+t)$ and $rho=1-q$. The nominal fractions $r_i=r_i (1)$ lie in $(0,rho)$ because $u_i<t$. Pad short trains with trailing zeros. For this rise the final outlet at the reduced flow is 1. The nominal temperatures and normalized secant are
$ T_0=0, quad T_1=t+(1-t)r_1/2, quad T_j=T_(j-1)+r_j (1-T_(j-1)) quad (j>1), \
 E_i=(1-r_1/2)product_(j=2)^i (1-r_j), quad h_i=1-E_i, quad T_i=t+(1-t)h_i quad (i>=1). $
At $r_1=0$ the first temperature extends to $t$. With $h=h_n$, the ratio to be minimized is $N/p$ where
$ N=h+a T_n/(1-t)=(1+a)h+(a t)/(1-t), \
 f_0=0, quad f_i=r_i ((T_i+T_(i-1))/2-f_(i-1)), quad p=sum_i f_i. $

== A strictly convex score in each variable

Write $p=sum_j Delta_j P_j$, where $Delta_j=T_j-T_(j-1)$ is now a *nominal* rise and $P_j$ is the nominal unit-rise score from Section A.2. Both factors are separately affine. The rise depends on coordinates up to $j$, the score on coordinates from $j$ onward. Only $Delta_i P_i$ can have a term in $r_i^2$. Its coefficient is
$ (partial Delta_i)/(partial r_i) dot 1/2 (1-r_(i+1)+r_(i+1)r_(i+2)-dots)>0. $
The first factor is $(1-t)/2$ for $i=1$ and $1-T_(i-1)$ for $i>1$. The alternating sum is positive by grouping consecutive terms. Since $N$ is separately affine, $N-L p$ is strictly concave in each coordinate for $L>0$. It suffices to check vertices with entries in $r_i in {0,rho}$. At the all-zero vertex $p=h=0$ and the undivided bound holds.

== The resulting formula

Section B.3 proves that the unique best nonzero vertex has every entry equal to $rho$. There $T_i=1-q^i$, $h_i=1-(1+q)q^(i-1)/2$, $f_i=rho(h_i-f_(i-1))$. With $p_n=sum_(i=1)^n f_i$, the donor envelope becomes
#eq[$ cal(D)_n (a)=min_(0<q<1)L_n (q,a), quad L_n (q,a)=(h_n+a(1+q)(1-q^n)/(2q))/p_n. $]
For $a>0$ the ratio diverges at both ends. As $q arrow.r 1^-$, $p_n=O_n (rho^2)$ and $h_n$ is of order $rho$. At the other end the $1/q$ term diverges.

#pagebreak()

= B.3  Why the donor uses every stage

Fix $q in (0,1)$ and a nonzero vertex. Call an entry equal to $rho$ active. For every active entry the mean of its two adjacent cold temperatures is $h_i$. This follows from $T_i=t+(1-t)h_i$ and $1-h_i=q(1-h_(i-1))$ for $i>1$. For an active first entry $T_1/2=rho/2=h_1$. Thus $f_i=r_i (h_i-f_(i-1))$ for every entry, including zeros. The contribution initiated at any active stage in the sum $p$ has weight
$ w_i=1-rho+rho^2-dots+(-rho)^l, quad q<=w_i<=1, $
where $l$ is the number of immediately consecutive active entries that follow it. Equivalently this contribution is $w_i rho h_i$. At a zero the recursion for $f_i$ restarts.

#claim[Insertion lemma.] Replacing a zero at position $j$ by $rho$ strictly increases both $h_n$ and $p/h_n$. It therefore strictly decreases
$ N/p=(1+a+(a t)/((1-t)h_n))/(p/h_n). $

== Comparing the prefix and the inserted term

Use a hat for the new quantities and $Delta h_i=hat(h)_i-h_i$. Let $s$ count all active entries after $j$. Then $Delta h_j>0$, $Delta h_n=q^s Delta h_j$ and $w_j>=q^s$. Let $P$ be the old prefix score through $j-1$. If there was no earlier active entry, $P=0$ and the new term $hat(f)_j$ is positive. Otherwise let $m>=1$ count the earlier active entries, $H=h_(j-1)$ and $E=1-H$. Then
$ E<q^(m-1), quad 0<=f_(j-1)<=rho H, quad P<=m rho H, quad Delta h_j=rho E. $
Indeed $E$ is either $(1+q)q^(m-1)/2$ or $q^m$. Hence
$ hat(f)_j/(Delta h_j) =rho+(H-f_(j-1))/E
 >=rho+q(E^(-1)-1)>m rho. $
The last comparison is strict by $E<q^(m-1)$ and $q^(-(m-1))=(1+rho/q)^(m-1)>=1+(m-1)rho/q$. Thus $w_j hat(f)_j>P Delta h_n/h_n$, including the empty prefix.

== Comparing the suffix

All later weights stay fixed. For $i>j$, $Delta h_i>=Delta h_n$ and $h_i<=h_n$, so $hat(h)_i/hat(h)_n>=h_i/h_n$ when the new denominator is used on the left. Each later term divided by the final $h$ therefore increases weakly. Together with the strict prefix comparison this proves the lemma. Iterating fills all zeros. $square$

#pagebreak()

= B.4  A unique crossing and its realization

For $n>=3$, the formula in Section B.1 gives $A_n (a)<=2/n$ and Section A.2 gives $g_D>=2/n$. Section A.3 yields $C_D>=9/(2n)$. Consequently, for $a_2>a_1>=0$,
$ cal(D)_n (a_2)-cal(D)_n (a_1)>=9/(2n) (a_2-a_1). $
The donor envelope is finite and concave as the infimum of affine functions of $a$, hence continuous for $a>0$. Sending $a$ to zero at fixed $q$ in Section B.2 and then $q$ to zero gives the right limit $2/n$, since $p_n$ tends to $n/2$. The receiver envelope is the maximum of the candidates in Section B.1. The term $A_n$ cannot control a positive crossing. The maximum of the remaining candidates is continuous and nonincreasing from 1 to 0. Thus a unique positive crossing $a_n$ exists.

By the pairing rule $G<=a_n$. In a strict train the donor inequality is strict by the coordinate curvature in Section B.2. When some flow is transferred at least one donor is present, so equality is impossible. The insertion lemma applied to a trailing zero at a minimizing $q$ gives $cal(D)_(n+1) (a_n)<cal(D)_n (a_n)$. Receiver choices can only increase. Thus $a_(n+1)>a_n$.

== Two trains suffice

Choose the minimizing $q$, the maximizing even $m$ and $y=y_m$. Set $t=(1-q)/(1+q)$, $d=2y/(1-y)$ and nominal capacities $x_D=1$, $x_R=(1-t)/d$. Use the following *relative* equipment parameters and cold rises at the lower rate on each train, with $0<epsilon<1$.
#tab((1.14fr,0.82fr,1.44fr,1.6fr),
 [Train],[Stages],[$u_i$ in flow order],[Low-rate rises],
 [Donor],[$n$],[$t(1-epsilon)$ at all stages],[$1,epsilon,dots,epsilon$],
 [Receiver],[$m+1$],[$epsilon,1-epsilon,dots,1-epsilon$],[$1,epsilon,dots,epsilon$])

Recover the hot inlets from the rises as in Section A.2. Scale all receiver inlets so the nominal half-scores coincide. Take $v_i=4x$, $K_i=2x/(1/u_i-1/4)$ on each train. Throughout each transfer $r_i<1$, $w r_i/v_i<1/2$ and every driving difference is positive by the monotonicity of upstream outlets. As $epsilon arrow.r 0^+$ only the first unit rise on each side survives before scaling. Both limiting scores are positive. Therefore
$ G-a_n=((g_R-a_n C_R)-(g_D+a_n C_D))/(C_R+C_D) -> 0. $
For the $A_k$ candidate use $k$ receiver stages with all $u_i=1-epsilon$. This proves exactness of the separate envelopes as well as Theorem B. $square$

== Three stages in closed scalar form

For $n=3$ the donor score simplifies to $3(1-q)(1-q^3)/2$. Its objective equals
$ (q^2+2q+2)/(3(1-q^3))+a/3 (1/q+2/(1-q)). $
Differentiation at the minimizer and equality with $B_2$ give, with $W=(1+q+q^2)^2(1-2q-q^2)$,
$ 4y^3=a=(q^2(q^4+4q^3+6q^2+2q+2))/W, quad
 1-3y^2+2y^3=(3q^2+4q+2)/(3W). $
These equations with $0<q<sqrt(2)-1$, $0<y<1$ underlie the three-stage Lean certificate. The theorem #raw("Sharp.certified") also proves that the attainable nonnegative gains are exactly $[0,a)$, including when only two trains are needed to realize the gain.

#pagebreak()

= B.5  Uniqueness of the donor minimizer

Let $rho=1-q$, $J=h_n/rho=sum_(i=0)^(n-2)q^i+q^(n-1)/2$, $P=p_n/rho$ and
$ F=(1+a)J+a/(2q)-M P=P(L_n (q,a)-M). $
We prove $F''>=a$ on $0<q<1$ whenever $a>0$ and $0<=M<=(4+6a)/n$. For $n=1,2,3,4$ this holds for any $M>=0$ since the values of $P''$ are $0,-2,-9q,-24q^2+3q-2$, respectively.

== A uniform curvature estimate for $n>=5$

Summing the recurrence of Section B.2, or using induction, gives
$ P=n/(2-q)-Q-W(1-(-rho)^n), quad
Q=(q(1+q))/2 sum_(i=0)^(n-1) q^i, quad W=(q rho^2)/(2(1+rho)^2). $
Here $Q''>=2$ and $W''=(5q-4)/(2-q)^4>=-1/2$. The second derivative of $W(1-(-rho)^n)$ is $W''(1-(-rho)^n)$ plus $(-1)^n$ times
$ (n rho^(n+1))/(1+rho)^2-(2n q rho^n)/(1+rho)^3-(n(n-1)q rho^n)/(2(1+rho)^2). $
Since $n q rho^n<=n q e^(-n q)<=1/e<1/2$, this expression before the sign lies between $-1-(n-1)/4$ and $n/4$. Thus $P''<=n Z$ with $Z=2/(2-q)^3+1/4$. Also $J''>=2+6q+6q^2$. Bounding every power of degree at least two by $q^2$ in the series for $(1-q/2)^(-3)$ gives $4Z<=2+3q/2+11q^2/2$. Consequently
$ J''-4Z >=(9q+q^2)/2, \
 J''+q^(-3)-6Z >= q^(-3)-1+(15q-9q^2)/4>=3/2. $
For the last step use $q^(-3)-1>=3(1-q)$. Adding the two bounds with weights 1 and $a$ proves the curvature estimate.

== Applying the estimate

At $q=1/2$, $p_n>= n/3-3/8-1/36>= n/4$ for $n>=5$. Hence $cal(D)_n (a)<= L_n (1/2,a)<=(4+6a)/n$. Taking $M=cal(D)_n (a)$ gives a nonnegative strictly convex $F$ that vanishes at any minimizing point. Two such points would force a negative value in between. Existence follows from the two endpoint limits in Section B.2.

The same estimate gives a global certificate. For any admissible trial $M$, if $2a F(q_0)>F'(q_0)^2$ at a single $q_0 in (0,1)$, then $cal(D)_n (a)>M$ by minimizing the quadratic lower bound for $F$ at $q_0$. This only requires the value and first derivative.

#pagebreak()

= B.6  Exact enclosures and exchanger counts

#claim[Certification.] The file #raw("witness.csv") gives integers representing $q,y$ in units of $10^(-44)$, and the chosen $m$, for 94 caps. Substituting them into
$ (2(1-y^m)/m-h_n/p_n)/((1-y)/(m y)+(1+q)(1-q^n)/(2q p_n)) $
gives a lower bound by Section B.4. For an upper trial $a$, enclose $y_m$ by integer powers. Round $y_m$ down in the expression for $B_m$ in Section B.1, which decreases as a function of that substituted value. Stop when $2/m$ cannot improve the maximum. Keep $2/n$ as an additional candidate.

Let $M$ be the resulting upper bound. Form the polynomial $2q F(q)$ of Section B.5 and subdivide its Bernstein expansion at the stored rational $q$. The script #raw("sharp.py") tests the positivity of all coefficients on both subintervals. Positivity follows on the full interval because Bernstein basis functions are nonnegative and sum to one. A separate check in #raw("slope_check.py") uses the curvature test in Section B.5. It compares each $B_m$ with a new separator by taking integer powers, without evaluating roots. Both checks use rational arithmetic after a candidate has been supplied.

#tab((0.75fr,0.8fr,2.9fr,2.9fr),
 [Cap $n$],[$m$],[Lower bound for $G_n^"all"$],[Upper bound for $G_n^"all"$],
 [3],[2],[0.03752296156549753877],[0.03752296156549753878],
 [4],[2],[0.10297533048561947991],[0.10297533048561947992],
 [12],[2],[0.56708009963424319479],[0.56708009963424319480],
 [24],[2],[0.98694725775374666449],[0.98694725775374666450],
 [25],[2],[1.01349929139753117380],[1.01349929139753117381],
 [100],[6],[2.48541298406703245142],[2.48541298406703245143])

== Counting total exchangers

For a total budget $N>=2$, the sharp test is $cal(R)_k (a)<=cal(D)_(N-k) (a)$ for every $1<=k<N$. Any pair fits at least one such allocation. Conversely a strict violation gives two trains by Section B.4. Retain $A_k$ in this calculation since the lengths can differ.

For each feasible target in Table 9, #raw("budget.py") checks all smaller budgets by testing the largest excluded one. It encloses the maximizing argument of $A_k$ by 90 rational bisections. It then checks the listed finite equipment directly by heat balances. For doubling, $N=27$ is excluded. At $N=28$ take 25 and 3 stages, $q=0.40$, $y=0.63$ and $epsilon=0.001$ in Section B.4. The gain is $1.00399336 dots$. Its smallest endpoint approach in the chosen temperature units is only $5.01 times 10^(-7)$.

#pagebreak()

= B.7  The constant after the leading term

Let $f(u)=1-e^(-u)$ and let $u_(star)$ be the positive solution of $e^u=1+2u$. Then $sigma=f(u_(star))^2/u_(star)$. The exact envelopes give the expansion
#eq[$ G_n^"all" = sqrt(2sigma n)/3 - 1/3 - f(u_(star))/4 + O(n^(-1/2)). $]
In particular the limiting difference in Figure B1 is approximately $0.5121663$. We derive the two contributions to this constant separately. By Theorem A it suffices to work with $a$ between fixed positive multiples of $sqrt(n)$.

== Receiver expansion, including the even integer restriction

Write $B$ for the maximum over allowed even $m$. Substitute $u=-m log y$ and $z=a/m$. Multiplying the trial value for $B_m$ by $a$ gives
$ 2z f(u)-a z(e^(u z/a)-1)<= 2z f(u)-u z^2
 = f(u)^2/u-u(z-f(u)/u)^2. $
The right side has a unique nondegenerate maximum at $u=u_(star)$, $z=z_(star)=f(u_(star))/u_(star)$. Indeed the derivative in $u$ of $f(u)^2/u$ has the sign of $1+2u-e^u$, whose positive zero is simple. The value tends to zero at both ends after maximization over $z$. Hence outside any fixed small neighborhood of the maximizing pair there is a strict gap.

Inside the neighborhood the trial value multiplied by $a$ equals the upper quadratic expression minus $u^2 z^3/(2a)+O(a^(-2))$. The leading expression loses at least a constant times squared distance to the maximizer. The correction coefficient is locally Lipschitz. Completing the square bounds the improvement due to moving the point by $O(a^(-2))$. For the reverse bound use $u=u_(star)$ and the allowed even integer nearest to $a/z_(star)$. Then $z-z_(star)=O(a^(-1))$. It follows that
$ a B(a)=sigma-sigma f(u_(star))/(2a)+O(a^(-2)). $

== Donor expansion and matching

Section A.3 gives $n C_D>=1/2+1/(q(1-q))$. Comparison at $q=1/2$ forces the minimizing $q$ to tend to $1/2$. Uniformly in that neighborhood, Section B.5 yields
$ n L_n (q,a)=a(1/2+1/(q(1-q)))+(2-q)/(1-q)+O(a/n). $
The coefficient of $a$ exceeds $9/2$ by at least $16(q-1/2)^2$. The next term is locally Lipschitz, so $n cal(D)_n (a)=9a/2+3+O(1/a)$. At the crossing the two expansions first give $a=sqrt(2sigma n)/3+O(1)$. Substitution back into the equality and comparison of the terms of order $sqrt(n)$ give the stated constant. $square$

#pagebreak()

= Appendix C. A sharp attained-optimum bound

#claim[Theorem C.] Suppose every train has at most three stages and the redistributed point attains a maximum in the domain of Appendix A. Then $G<M$ where $G_3^"opt"=M$ and
#eq[$ 0.03219432711614037320960492133<M<0.03219432711614037320960492134. $]
Two three-stage trains suffice for sharpness. In terms of the fraction missed relative to optimal recovery the corresponding supremum is $M/(1+M)$, about $3.119018%$.

At an attained optimum the final marginals are equal. Section A.1 proves necessity and sufficiency by strict concavity on a relatively open convex domain. We use this identity after decomposing each branch into unit rises. The individual rises need not have matching marginals.

== Unit-rise coordinates for three stages

Write the lower and higher flows as $w_L,w_H$ and put $s=(w_H-w_L)/(w_H+w_L)$ throughout this appendix. Thus the donor relative flow is $t=(1-s)/(1+s)$ and the receiver increases by $d=2s/(1-s)$. Both $s$ and the coordinates below are local to a train.

For a unit rise at the lower flow, renumber starting at its first stage and pad shorter vectors with zero fractions. Write $x,y,z$ for the three values of $1-r_i$ there. Then $0<x<1$, $0<y,z<=1$. At the higher flow these quantities become
$ X=(x+s)/(1+s x), quad Y=(y+s)/(1+s y), quad Z=(z+s)/(1+s z). $
Define
$ E_L=(1+x)y z/2, quad E_H=(1+X)Y Z/2, quad h=1-E_H, \
 W=(1-X^2)Y Z+(1+X)((1-Y^2)Z+Y(1-Z^2)). $
For the unit rise $V(w)=w-(w-w_L)E(w)$ with $E(w)$ given by the same product at the current flow. As $w X'(w)=(1-X(w)^2)/2$ and likewise for $Y,Z$, the two endpoint marginals are
$ m_L=1-E_L, quad m_H=h-(s W)/(2(1+s)). $

The three-stage discrepancy in Section 3 gives the two half-scores
$ p_L=m_L+(1-x)(1-z)/2, quad p_H=m_H+((1-s X)(1-X)(1-Z))/(2(1+s)). $
Here the first high-flow outlet equals $(1-s X)/(1+s)$. For padded shorter trains the correction vanishes. Both scores are positive for every physical unit-rise vector, since the first positive marginal is preserved by each succeeding stage.

#pagebreak()

= C.1  A common marginal multiplier

For one unit rise let $lambda$ be its final marginal divided by its nominal half-score. Direct division of the secant and nominal duties gives
$ (g_D,C_D,lambda_D)&=1/p_H (h,(1+s)/(2s)-E_H,m_L), \
 (g_R,C_R,lambda_R)&=1/p_L (h,(1-s)/(2s),m_H). $
For an actual train each triple is a convex combination of these triples with weights $delta_i p_(H,i)/c$ for a donor and $delta_i p_(L,i)/c$ for a receiver. The parameter $s$ is the same for all the unit rises of a train.

#claim[Separation.] We will construct constants $M>0,nu,J$ satisfying
#eq[$ g_D+M C_D &>=1 && "for donors with " s>=2/5, \
 g_D+M C_D-nu lambda_D &>=J && "for donors with " s<=2/5, \
 g_R-M C_R-nu lambda_R &<=J && "for all receivers." $]
For the first case $g_R<=1$ and $M C_R>0$ suffice. Otherwise first average the inequalities, then cancel $nu lambda$ using the common endpoint marginal. The strict version for physical trains gives $g_R-g_D<M(C_D+C_R)$ for every pair and thus $G<M$ by Section A.2.

== Contact equations

Choose the limiting donor $(x,y,z)=(0,0,0)$ at $s=a$ and the limiting receiver $(1,0,0)$ at $s=b$. For this appendix $a,b$ are contact locations. Define
$ E(q)=(1+q)q^2/2, quad p(q)=3/2(1-q)(1-q^3), quad U(q)=(1+q)/(2q)-E(q), \
 m(q)=1-3q^2+2q^3, quad B(q)=(1-q)/(2q). $
At the donor vertex $p_H=p(a)$ and $m_L=1$. At the receiver vertex $p_L=1$ and $m_H=m(b)$. Let $a=a(b)$ satisfy $p(a)m(b)=1$ locally. Define
$ M=(p(a)(1-b^2)-(1-E(a)))/(U(a)+p(a)B(b)), quad
 nu=(4b^3-M)/(12b^3(1-b)), \
 J=1-b^2-M B(b)-nu m(b). $
Then $D(q)=1-E(q)+M U(q)-nu-J p(q)$ and $R(q)=J-(1-q^2)+M B(q)+nu m(q)$ satisfy $D(a)=R(b)=R'(b)=0$. Differentiation here holds the three constants fixed. For $D'(a)=0$ solve
$ S(b)=-E'(a)(1+M)-M/(2a^2)-J p'(a)=0. $

#pagebreak()

= C.2  Isolating the constant and testing the box

Set $b_0=0.30221512272034888336692995163221531$, $b_1=b_0+10^(-35)$. On this interval $p(0.14)m(b)>1>p(0.15)m(b)$. Both functions decrease strictly, so $a(b)$ is unique in $(0.14,0.15)$ with $a'=-p m'/(p' m)<0$. At both endpoints, 170 rational bisections for $a$ followed by interval evaluation give
$ 9.66<10^35 S(b_0)<9.67, quad -5.60<10^35 S(b_1)<-5.59. $
Take the hull of the two intervals for $a$ and propagate first derivatives in Section C.1, including the dependence of $M,nu,J$ on $b$. The result $-16<S'<-15$ proves there is exactly one root in this interval. No global uniqueness of stationary points is needed. The same enclosures give the stated interval for $M$ and
$ a approx 0.144056566767341, quad nu approx 0.338409568096017, quad J approx 0.607132661841009. $

== A polynomial certificate for the three inequalities

Let $K=(1+s)[(1+s x)(1+s y)(1+s z)]^2$. After multiplying the last two inequalities of Section C.1 by $2s K$ and the respective positive nominal half-score, the residuals are
$ Q_D&=2s K [h+M((1+s)/(2s)-E_H)-nu m_L-J p_H], \
 Q_R&=2s K [J p_L-h+M(1-s)/(2s)+nu m_H]. $
For the large donor change use $Q_D$ with $nu=0,J=1$. On clearing the denominators the degrees in $(s,x,y,z)$ are bounded by $(8,3,3,3)$. All coefficients are affine in $M,nu,J$. The code expands the four integer polynomials for the constant part and the three multipliers separately.

To convert powers to the Bernstein basis of degree $n$ on $[l,r]$, the coefficient at index $k$ of the monomial $q^i$ is
$ sum_(j=0)^(min(k,i)) (binom(i,j) binom(k,j))/binom(n,j) l^(i-j)(r-l)^j. $
Indeed, expand $(l+(r-l)u)^i$ and use the Bernstein coefficients of $u^j$. Apply this in each variable separately. Use $[0,1]$ on each equipment axis. After the transformation the following wider intervals for the three parameters suffice, except for the contact groups treated in Section C.3.
$ M in [0.032194,0.032195], quad nu in [0.338409,0.338410], quad J in [0.607132,0.607133]. $

#pagebreak()

= C.3  Nonnegativity at the two contacts

Each row below contains $9 dot 4^3=576$ coefficients. A reserved triple denotes the equipment indices for which all nine flow coefficients are treated as a single polynomial. The last column rounds a strict lower bound on the positive coefficients down.

#tab((1.56fr,1fr,0.74fr,0.66fr,1.04fr),
 [Case and range of $s$],[Reserved],[Positive],[Zero],[Lower bound],
 [Large D, $[2/5,1]$],[None],[512],[64],[0.1101],
 [D, $[0,3/20]$],[$(0,0,0)$],[567],[0],[0.0714],
 [D, $[3/20,2/5]$],[$(0,0,0)$],[567],[0],[0.0136],
 [R, $[0,1]$],[$(3,0,0)$],[566],[1],[0.0125])
#cap[*Table C1.* All zeros in the first row have flow index 8. The only zero in the last row has indices $(8,3,3,3)$. The large D row uses $nu=0,J=1$.]

At an endpoint of each equipment axis only the corresponding boundary basis function survives. The reserved polynomials therefore equal the residuals at the two vertices, namely $(1+s)P_D (s)$ and $(1+s)^3 P_R (s)$, where $P_D=2s D(s)$ and $P_R=2s R(s)$. Their ascending coefficients are
$ P_D:& quad (M, 2+M-2nu-3J, 3J,-1-M,3J-1-M,-3J), \
 P_R:& quad (M,-2-M+2nu+2J,0,2-6nu,4nu). $

== Removing the exact double roots

The contact equations give exact factors $(s-a)^2$ and $(s-b)^2$. In either case, let the root be $r$ and the coefficients of the quotient be $v_j$. Starting above its degree with zeros, compute in descending order
$ v_j=P_(j+2)+2r v_(j+1)-r^2 v_(j+2), $
where $P_i$ is the coefficient at index $i$. Using the fine intervals of Section C.2 for the quotient and the same Bernstein transformation gives the following strict lower bounds in index order.
$ "D on " [0,2/5]: quad (1.55136,1.42893,1.32060,1.10981), \
 "R on " [0,1]: quad (0.35249,0.74635,2.49385). $
The remainders vanish by the equations, independently of rounding. Each reserved polynomial is thus nonnegative. Summing over the equipment basis proves all three inequalities. Since a physical rise has $0<x<1$, its index-1 weight in $x$ is positive. All such groups give positive contributions at $0<s<1$ for every pair of the other indices. This gives strictness even after padding a short train.

#pagebreak()

= C.4  Approaching the bound at actual optima

Let $t=(1-a)/(1+a)$ and take two three-stage trains. The donor has nominal rate 1, endpoint rate $t$, all hot inlets equal to 1 and all $u_i=t(1-epsilon)$. As $epsilon arrow.r 0^+$ its three low-rate rises tend to $(1,0,0)$, and the equipment coordinates of the first rise approach $(0,0,0)$. Its normalized final marginal tends to $1/p(a)$.

For the receiver use $u=(epsilon,1-epsilon,1-epsilon)$ and nominal rises $(1,epsilon,epsilon)$. Recover the hot inlets from Section A.2 and multiply them by the ratio of the donor’s nominal half-score to the unscaled receiver half-score. The resulting scores coincide exactly. This scaling leaves the receiver’s normalized marginal unchanged. At any fixed $q$ near $b$ take relative rate $(1+q)/(1-q)$. Its normalized marginal tends to $m(q)$ by the first unit rise at the vertex $(1,0,0)$. This limit follows also by taking the limits of the undivided numerators and scores separately. Both limiting scores are positive.

== Matching the final derivatives

Since $m(b)=1/p(a)$ and $m'(b)<0$, arbitrary sufficiently close points on opposite sides of $b$ bracket the desired marginal for all sufficiently small $epsilon$. Strict concavity and continuity give a unique $b_epsilon$ between them with exact equality. This proves $b_epsilon -> b$. Take
$ d_epsilon=2 b_epsilon/(1-b_epsilon), quad x_R=(1-t)/d_epsilon. $
The transfer conserves the total flow. Scaling the receiver’s nominal capacity while preserving its relative parameters leaves temperatures and marginals at any given relative flow unchanged. Choose $v_i$ and $K_i$ as in Section B.4. All driving and terminal differences are strictly positive at both endpoints and along the transfer, with room to vary both endpoints. Each fixed plant therefore attains its unique maximum at the specified split. Taking limits in $(g_R-g_D)/(C_D+C_R)$ gives exactly $M$ in Section C.1. This proves Theorem C. $square$

== Independent numerical checks

The script #raw("sharp3_interior.py") expands the residual polynomials with integer arithmetic and verifies the contact intervals and Table C1. Eight rational plants have exact equalities of nominal scores and final marginals. For the last one $0<M-G<10^(-21)$.

A separate script reconstructs all coefficients by interpolation at 576 rational nodes using the thermal balances. A further rational plant brackets the true maximum between two derivative signs and gives $0<M-G<1.1 times 10^(-32)$ at its optimum. These constructions allow very small terminal gaps and large hot inlet temperatures. The numerical precision concerns mathematical gains and implies no comparable measurement accuracy.

#pagebreak()

= Appendix D. Comparing the two design limits

#claim[Theorem D.] In the model of Appendix A, for every finite integer $n>=3$,
#eq[$ 0<G_n^"opt"<G_n^"all". $]
For each cap $3<=n<=36$ an optimal endpoint on two trains of lengths $n$ and 3 suffices to approach the smaller supremum. The first cap permitting a gain above 100% at an attained maximum is 36. Counting all stages, the corresponding minimum is 39. For a total of 9 through 39 stages, the exact bound is the cap value for three fewer stages.

#image("../fig/attained.png",width:100%)
#cap[*Figure D1.* (a) The vertical guides mark the first per-train caps at which the respective suprema exceed 100%. The lines join integer caps only. (b) Minimum total stages over all networks. Coincident markers have a single label. The target of one third means $G>1/3$. Source data are rational enclosures and finite witnesses.]

== Two different design questions

The larger supremum permits moving to any feasible allocation. Power can continue to increase toward a limit where one stage would lose a positive temperature approach. Requiring the maximum to occur at a physical allocation changes the extremal problem. The condition on final derivatives rules out even approaching the larger supremum, for each fixed cap.

Section D.1 proves the strict gap. Sections D.2–D.5 give the inequalities and the finite contact calculation. Sections D.6–D.9 prove the minimum counts and complete all total budgets up to 39. The exact statements do not assume a common lower bound on temperature differences or a common upper bound on source temperatures across different networks.

For caps above 36 we retain the separate asymptotic result of Appendix A and the exact feasible envelope of Appendix B. The three-stage receiver in the attained-optimum construction need not remain extremal for larger caps. In fact a receiver of length at most $k$ always gives $g_R/C_R<=4k$ by $d g_R<=4$ and $C_R>=1/(k d)$, whereas $G_n^"opt"$ grows without bound.

#pagebreak()

= D.1  Strict separation for every finite cap

Set $a=G_n^"all">0$ and $J=cal(D)_n (a)=cal(R)_n (a)$ at the crossing in Theorem B. Suppose gains at attained maxima approach $a$. For each network take a pair maximizing the ratio of Section A.2. Its ratio also tends to $a$. Since $g_R<=1$, the sums $C_D+C_R$ stay bounded. The two nonnegative residuals $J-(g_R-a C_R)$ and $g_D+a C_D-J$ must then both tend to zero.

#tag[Receiver.] The final normalized marginal tends to $J$. Indeed, $d g_R<=4$ and $C_R>=1/(n d)$ bound $d$ away from infinity and zero. Normalize nominal cold rises to sum to 1. Their vector and nominal fractions lie in compact cubes after closure. The normalized half-score $p=1/(d C_R)$ stays away from zero. Section A.2 gives continuous expressions for the secant and its derivative in $d$. In the limit, $L=g_R-a C_R$ has an interior maximum $J$ in $d$, since these closed coordinates are approachable at every nearby flow by Section B.4. Differentiating at fixed equipment gives $d L'=lambda_R-L$, as required.

#tag[Donor.] The endpoint limits of Section B.2 force $q$ into a compact subinterval. Normalize the low-flow rises to sum to 1. The numerator is at least $a(1-q)/(2q)$, so the score stays positive at the limit. Every unit rise with positive limiting weight must attain the donor contact. Strict coordinate concavity and insertion force the first unit rise and the full vertex. Thus the only possible limit for $lambda_D$ is $1/p_n$ at the minimizing $q$.

== Why the two marginal limits differ

Write $p=p_n$, $h=h_n$, $rho=1-q$, $alpha=(1+q)/2$ and $N=(1+a)h+a rho/(2q)$. We show $N>1$ at a minimizing $q$. For a nominal unit rise with $k$ identical fractions $rho$, write $P_k=sum b_i$ as in Section A.2. Then $rho/2<=b_i<=1/2$ by induction. Dots denote derivatives in $rho$. We have $dot(b)_1=1/2$, $dot(b)_2=1-rho$ and $dot(b)_(i+2)>=(1-rho)^2+rho^2 dot(b)_i$. Summing $dot(b)_i+rho dot(b)_(i-1)=b_i/rho$ with $b_0=0$ gives
$ (1+rho) dot(P)_k=P_k/rho+rho dot(b)_k, quad dot(P)_k/P_k>1/(rho(1+rho)). $

The full vertex has nominal rises $rho q^j$, $0<=j<n$. Thus
$ p/(1-q^n) = (sum_(j=0)^(n-1)q^j P_(n-j) (1-q))/(sum_(j=0)^(n-1)q^j). $
Differentiating the weights contributes a nonpositive covariance with $j/q$. Hence
$ -p'/p > (n q^(n-1))/(1-q^n)+1/(rho(1+rho))>(alpha n q^(n-2))/(1-q^n), $
because $sum_(j=0)^(n-1)q^j>=n q^((n-1)/2)>=n q^(n-2)$ by AM–GM. Thus the last expression exceeds the first term of the middle expression by at most $1/2$.

At $a_0=q^n/(1-q^n)$ the last expression equals $-partial_q log N$ with the second argument held fixed, and $N=1$. Yet
$ partial_a (-partial_q log N)=(h+q rho h')/(2q^2 N^2)>0, $
since $h$ averages $1-q^(n-1)$ and $1-q^n$, and $1-q^k>k q^k rho$. At a minimum $-partial_q log N=-p'/p$. Hence $a>a_0$ and $1/p<J=N/p$. The limiting receiver marginal exceeds that of the donor, contradicting equality. Positivity follows from Theorem C. $square$

#pagebreak()

= D.2  Eliminating fractional receiver coordinates

For a candidate bound $M>0$ it suffices, at each donor rate $t=(1-q)/(1+q)$, to find $nu>=0$ and $J>0$ such that
#eq[$ g_R - M C_R - nu lambda_R <= J <= g_D + M C_D -nu lambda_D. $]
These are inequalities on whole trains, obtained by checking unit rises. At an interior maximum the marginal terms cancel for each pair. We can change $nu,J$ with $q$, even if a given receiver is paired with several donors.

For a unit rise on a receiver set $s=d/(2+d)$, $B=(1-s)/(2s)$ and use nominal fractions $r_i$. Put $y_i=1-r_i$, $X_i=(y_i+s)/(1+s y_i)$, $ell_1=1/2$, $ell_i=1$ for $i>1$ and $T_i=1-ell_i+ell_i X_i$. Write
$ E=product_i T_i, quad Q=s(1-s), quad k=s/(1+s), quad D_i=Q partial_s log T_i, quad D=sum_i D_i. $
Then $D_1=k(1-X_1)$, $D_i=k(X_i^(-1)-X_i)$ for $i>1$. Since $d partial_d=Q partial_s$, the secant and final marginal before normalization are $1-E$ and $1-(1+D)E$. The left side is
$ (F-M B)/p, quad F=1-nu+E[nu(1+D)-1], $
with $p$ the separately affine nominal half-score of Section B.1. A positive supremum is reached on the closed equipment cube with $0<s<1$. Indeed $F<=1$, $B -> infinity$ at zero and $d g_R<=4$ at infinity in $d$. At an interior $s$, letting $p->0$ forces all $r_i ->0$, leaving a negative numerator.

== Use stationarity in flow before interpolation

At a positive maximum, $D>0$ and differentiation in $s$ gives
$ 1=nu (1+D+(Q D_s)/D)+(M(1-s))/(2s E D). $
For positive $D_i$, the logarithmic derivative $Q partial_s log D_i$ equals $(1-s)/(1+s)-k(1+X_i)$ at the first stage and $(1-s)/(1+s)-k(X_i+1/X_i)$ later. Both are at least $-s$. Also $D<=-log E$ by $-log X>=2(1-X)/(1+X)>=k(1/X-X)$ for $s<=X<=1$ and $-log T_1>=D_1$. Hence $E D<=1/e$. If $M>=nu/e$, stationarity gives
$ 1>nu(1+D-s+(1-s)/(1+s)). quad "(D.1)" $

Let $cal(L)$ interpolate linearly in $r_i$ between 0 and 1. For a fractional coordinate, writing $X=X_i$, direct subtraction gives $Delta=X-cal(L)X=s(1-X)(X-s)/(1-s X)>0$ and
$ F-cal(L)F=E/T_i ell_i Delta[nu(1+D-D_i)-1-nu k(1+s-1/s+X)]. $
The bracket is negative by (D.1) and $D_i+k(1+s-1/s+X)>=s-(1-s)/(1+s)$. Since $p$ is affine in that coordinate, the ratio cannot be maximal there. This leaves only vertices.


#pagebreak()

= D.3  The receiver candidates

For $j>=0$ put $N_j=1-s^j-nu[1-(1+j(1-s))s^j]-M B$ and $c_j=1-nu(j+1)(1-s)$. Then
$ N_(j+1)-N_j=(1-s)s^j c_j, quad N'_j=-j s^(j-1) c_j+M/(2s^2). $
At $M>=nu/e$ the supremum over an $n$-stage cap is the maximum of
#eq[$ sup_(0<s<1) (N_(n-1)+N_n)/n quad "and" quad sup_(0<s<1) (2N_j)/j quad (2<=j<n, j " even"). $]
The full term is at most $2/n$. Each even term is maximized at the unique root of $M=2j s^(j+1)c_j$ with $c_j>0$ if $M<2j$, by monotonicity. Otherwise its supremum is zero.

#tag[Proof.] With first bit 0 and $m$ subsequent ones, the numerator is $N_m$ and the least denominator is $ceil(m/2)$ by Section B.1. A positive maximum requires $c_m>0$. For odd $m$ switching the first bit to 1 improves the best value, since the numerator becomes $(N_m+N_(m+1))/2$ and the least denominator is now $(m+1)/2$.

With first bit 1, a positive maximum requires
$ M=m s^(m+1)c_m+(m+1)s^(m+2)c_(m+1). $
If $c_(m+1)<=0$, then $m>=1$, $nu>0$, $c_m<=1/(m+2)$ and
$ M<=m/(m+2) exp(-(m+1)/(nu(m+2)))<=m/(m+1) nu/e, $
a contradiction. Thus $N_m<N_(m+1)<N_(m+2)$. If $m+1<n$ and $m$ is odd, use the even term $m+1$. For even $m$ bound $N_m$ by the retained maximum times $m/2$ (use $N_0<0$). Bound $N_(m+1)$ by $N_(m+2)$ if $m+2<n$ and by $(N_(m+1)+N_(m+2))/2$ otherwise. Its allowance is $(m+2)/2$ times the same maximum. This proves the claim.

== Two exceptional contact intervals

For caps 4 and 5, Section D.5 uses one multiplier outside the sufficient condition. Suppose a maximum exceeds $J$. Put $W=1-nu+nu exp(-1/nu)$. Maximizing in $E$ gives $F<=W$ by $D<=-log E$. Also $D_i<=(1-s)r_i$ by substitution, and $p>=sum r_i/2$ by the vertex values and separate affinity. Hence $D<2(1-s)(W-M B)/J$.

#tab((auto,1fr,1fr,1fr,1fr,1fr),[Cap],[$nu$],[$M >=$],[$J >=$],[$W <=$],[$s_0$],
[4],[0.409–0.410],[0.0859],[0.510],[0.6319],[0.39],
[5],[0.459–0.460],[0.139],[0.450],[0.600],[0.65])

For $s<=s_0$ we have $M e/nu>2s/(1+s)$, enough for (D.1). For $s>s_0$ the bound on $D$ proves (D.1) directly. In row 4 split at 0.45, giving $D<1.387$ and $D<1.364$ against required ceilings above 1.390 and 1.50. Row 5 gives $D<0.934$ against 1.60. Thus only vertices remain. Since $W/J<3/2$, the options are $N_0+N_1,N_1,(N_1+N_2)/2,N_2$. The maximum of $N_2$ suffices by the odd case above.


#pagebreak()

= D.4  A compensated test for donors

Use the donor unit rise of Section B.2 with $rho=1-q$, $r_i=rho z_i$, $0<=z_i<=1$. The nominal half-score $p$ is separately convex, and $h=1-(1-r_1/2)product_(i>1)(1-r_i)$ is separately affine. The final marginal before normalization is
$ mu=1-1/2 (product_(i>1)Y_i+product_(i>=1)Y_i), quad Y_i=(1-z_i)/(1+q z_i), $
since $Y_i$ is the residual fraction at low flow. The undivided donor residual is $M rho/(2q)+(1+M)h-nu mu-J p$.

Let $Z_i$ be independent bits with means $z_i$. On any index set $S$, let $P_0,P_1$ be the probabilities of exactly zero and one hits. Then
$ product_(i in S)Y_i >= P_0 (1-q sum_(i in S)z_i) >= P_0-q P_1. $
Apply this twice in the formula for $mu$. It gives $mu<=bb(E) hat(mu)(Z)$. With $m$ the total number of ones and $b=Z_1$, the required values are
#tab((1fr,1fr,1fr,1fr,1fr,1fr),[$(b,m)$],[$(0,0)$],[$(1,1)$],[$(0,1)$],[$(1,2)$],[Others],
[$hat(mu)$],[0],[$(1+q)/2$],[$1+q$],[$1+q/2$],[1])
Since $h=bb(E) h(Z)$ and $p<=bb(E) p(Z)$, the following test at every vertex suffices.
#eq[$ L=M rho/(2q)+(1+M)h-nu hat(mu)-J p>=0. $]
It gives strictness in every physical train. The zero word occurs with positive probability and contributes $M rho/(2q)>0$.

== Inserting a stage

On reading a zero bit reset the current score term to zero. At the $i$th one, put $h_i=1-[b+(2-b)q]q^(i-1)/2$ and update the term to $rho(h_i-f_"prev")$. Sum these terms to get $p$. In particular $p<=rho sum_(i=1)^m h_i<=m rho h_m$. Inserting a one in a vacant slot when $m>=1$ gives
$ Delta h<=rho q^(m-1), quad Delta p>=rho q min(q,rho/2). $
For the first slot the new term is $rho^2/2$. In a later slot let $H$ be the prefix secant, zero for an empty active prefix. The previous term is at most $rho H$, so the new one is at least $rho[q H+rho(1-H)]$. Its alternating propagation weight up to the next reset is at least $q$. The later independent inputs can only increase. The bound on $Delta h$ follows from the product.

For $m>=3$, $hat(mu)=1$ remains unchanged. Thus on $q in [l,r]$ the full word suffices at all counts from $m$ onward if
$ (1+M)r^(m-1)<=J l min(l,(1-r)/2). $
Where $M rho/(2q)>=nu$, divide $L$ by $h$ and use the increase of $h,p/h$ in Section B.3 instead, starting at count 3. For $nu=0$ this works at every positive count.


#pagebreak()

= D.5  Exact optima for caps four to thirty-six

Write $h=h_n$, $p=p_n$ for the full donor in Section B.2. Set $U=(1+q)(1-q^n)/(2q)$, $B=(1-s)/(2s)$ and $m(s)=1-(3-2s)s^2$. For each $4<=n<=36$ choose a root $(x,y)$ in the box specified below. It satisfies
$ p(x)m(y)=1, quad (1+M)h'(x)-M/(2x^2)-J_* p'(x)=0, $
where
$ M=(p(x)(1-y^2)-h(x))/(U(x)+p(x)B(y)), quad nu_*=(1-M/(4y^3))/(3(1-y)), \
 J_* =1-y^2-M B(y)-nu_* m(y). $
The value of $G_n^"opt"$ is exactly $M$. To approach it, use Section C.4 with $n$ donor stages and three receiver stages, replacing $a,b$ there by $x,y$. The limiting triples $(g,C,lambda)$ are $(h,U,1)/p$ and $(1-y^2,B(y),m(y))$. The derivative $m'(y)<0$ again gives actual interior optima by bracketing. Conversely Sections D.2–D.4 and the certificate below bound every physical network strictly by $M$. Thus any root in the certified box yields the same value.

== Finite certificate and independent checks

#tag[Root.] Each row $(n,a,b,v)$ of #raw("contacts.csv") or #raw("four.csv") centers the box at $(a,b)/10^36$ with radii $(2,10^8)/10^36$. Use integer intervals rounded outwards to multiples of $10^(-88)$. The first equation changes sign across the $y$ faces for every $x$ in the interval, defining a unique continuous $y(x)$. At both ends of the $x$ interval use 65 bisections in $y$ to verify opposite signs for the second equation. Enclose $M,nu_*,J_*$ over the whole box.

#tag[Contact pieces.] Use $nu_*,J_*$ on the first two adjacent donor intervals. The receiver’s $j=2$ term has its maximum exactly at $y$ by the definition of $nu_*$. Check all other terms as below, with the exceptions of Section D.3. The full donor polynomial is
$ W(q)=M+(2+M-2nu_*)q-(1+M)(q^n+q^(n+1))-2q J_* p(q). $
Here $W(x)=W'(x)=0$ by the contact equations. Divide by $(q-x)^2$ and check positive Bernstein coefficients as in Section C.3. Independently, #raw("review.py") proves $W''>1$ by bounding its coefficients on $[0,0.33]$ for $n=4$ and $[0,0.5]$ otherwise. These ranges cover both pieces.

#tag[Remaining tests.] The functions #raw("cuts") and #raw("points") specify rational partitions and percentages of $v/10^36$ for $nu$. Bound the receiver by $2/n$ and the even candidates, bisecting each required root to width $10^(-32)$ and using the largest outward upper bound for $J$. Check $2q L$ in the Bernstein basis. For nonzero multipliers test the remaining donor words directly up to cap 9. Above 9 use Section D.4, bounding shorter counts by $p<=rho sum h_i$. An alternative recursion groups runs separated by zeros and maximizes each score coefficient over their partitions. The two modes of #raw("extended.py") give identical enclosures of width $10^(-22)$ for all 33 caps.


#pagebreak()

= D.6  Why doubling needs exactly 39 stages

Section D.5 gives $0.99778624<G_35^"opt"<0.99778625$ and $1.01360777<G_36^"opt"<1.01360778$. Here is a shorter, independent exclusion at $M=1$ using only rational coefficients. On successive intervals starting at 0, use the following data for the cap 35. The cutoff is the active count from which the full donor word suffices.

#tab((1.3fr,1fr,1fr,1fr,1.3fr,1fr,1fr,1fr),
[Right end],[$nu$],[$J$],[Cutoff],[Right end],[$nu$],[$J$],[Cutoff],
[0.330],[0.950],[0.13679],[3],[0.570],[0.750],[0.15774],[10],
[0.470],[0.950],[0.13679],[8],[0.610],[0.650],[0.17042],[11],
[0.500],[0.950],[0.13679],[8],[0.670],[0.500],[0.19291],[13],
[0.520],[0.880],[0.14353],[9],[0.735],[0.350],[0.22045],[17],
[0.540],[0.820],[0.14980],[9],[1.000],[0],[0.30945],[1])
#cap[*Table D1.* Read down the left half and then down the right half. The first cutoff follows from $rho/(2q)>=nu$. For the last row use $nu=0$.]

For each shorter donor count use $p<=m rho h_m$ in Section D.4. Check $2q L$ for these and the full word. The receiver full term is below $J$. For even $j<35$ with $j J<2$, verify
$ 1+(j J-3+2nu)s+2(1-(j+1)nu)s^(j+1)+2j nu s^(j+2)>=0. $
These tests are implemented in #raw("threshold.py") with Bernstein subdivision. For a receiver of at most two stages and donor of at most 37 take $nu=0,J=1/5$, checking $5-13s+5s^2+5s^3>0$ and the full donor polynomial. The combined calculation uses 356 certified subintervals.

#tag[Forced lengths.] For a total of at most 39 stages, any pair that beats 1 must escape both tests. A receiver of length at least 36 leaves a donor of length $k<=3$, for which $g_D+C_D>=2/k+1/(k(1-t))>1>=g_R$. A single-stage receiver gives $g_R-C_R<=0$. The sole remaining split is 36 donor stages and 3 receiver stages. The pair exhausts the budget.

== A rational plant attaining its maximum

Use $q=12/25$, $s=41/50$, $epsilon=1/1000$. The rates change from $(1,108/1517)$ to $(13/37,1092/1517)$. Use the parameters of Section B.4 with receiver rises $(1,epsilon,z)$. Before scaling the receiver, solve the linear equation $p_D V'_R-p_R V'_D=0$ with nominal half-scores and endpoint derivatives. Its root $z approx 0.005330993$ lies between $epsilon$ and 1. Scale receiver inlets by $p_D/p_R$. The checks in #raw("plant39.py") give strict feasibility, equal final marginals and
$ 1.00107681498261538<G<1.00107681498261539. $
This is a theoretical witness. Its smallest endpoint approach is about $5 times 10^(-7)$ while its largest inlet temperature above the feed exceeds 6000 in the same units.


#pagebreak()

= D.7  Sharp bounds under a total stage budget

Let $T_N$ denote the supremum at attained maxima with at most $N$ stages in the entire network. For every integer $9<=N<=39$,
#eq[$ T_N=G_(N-3)^"opt". $]
Put $n=N-3$. The lower construction of Section D.5 uses exactly $N$ stages. For the upper bound, take any donor–receiver pair. If both lengths are at most $n$, the pair is controlled by the certificate at cap $n$. A longer receiver leaves at most two stages for the donor, hence $g_D>1>g_R$ by strict concavity and the exact nominal score at these lengths. The two outstanding combinations have lengths bounded by $(n+2,1)$ and $(n+1,2)$.

#tag[Short receivers.] Use the lower rational endpoint $M$ of the enclosure in Section D.5. For a single stage use $nu=0$. For two stages use $nu=0.45$ if $n<=17$ and $q<=0.43$, and zero elsewhere. Section D.3 applies in each case. The two requisite receiver inequalities reduce, respectively, to
$ M+(J-1-M)s+s^2>=0, \
 M+[2(J-1+nu)-M]s+(1-2nu)(s^2+s^3)+2nu s^4>=0. $
The script #raw("review.py") verifies them by Bernstein subdivision using the listed multiples of $10^(-5)$ for $J$. With zero multiplier it tests the full donor polynomial. In the twelve remaining cases it maximizes donor score coefficients over partitions into runs on intervals cut at $0,0.20,0.30,0.35,0.40,0.43$. This bounds every outstanding pair below the claimed supremum. Summing by Section A.2 completes the proof.

#tag[Lower endpoint.] The formula fails at $N=8$. Use six donor stages and two receiver stages, $q=7/25$, $s=91/200$, $epsilon=1/1000$ and the full receiver construction in Section B.4. Exact balances give $0.1490448898<G<0.1490448899$ at the comparison point, whereas $G_5^"opt"<0.13943$. The derivative along the transfer starts positive and ends negative. Its unique interior optimum is even better.

== Counts for nine target gains

#tab((1.53fr,..(0.55fr,)*9),[Target],[1%],[3%],[5%],[10%],[25%],[$1/3$],[50%],[75%],[100%],
[Feasible cap],[3],[3],[4],[4],[7],[8],[11],[17],[25],
[Optimum cap],[3],[3],[4],[5],[8],[9],[14],[23],[36],
[Feasible total],[4],[5],[6],[7],[10],[11],[14],[20],[28],
[Optimum total],[4],[5],[6],[7],[11],[12],[17],[26],[39])
#cap[*Table D2.* Least cap or total count allowing a strictly greater gain. The two minima in a column can use different pairs.]

The cap thresholds follow by monotonicity and the enclosures. Section B.6 supplies the feasible counts and excludes all smaller totals for the first four optimum targets. For the remaining five use the identity above at the largest excluded totals. The nine pairs in #raw("crossings.csv") exceed the respective targets and have opposite derivative signs at the endpoints. Both #raw("totals.py") and #raw("review.py") check strict feasibility and these signs by rational arithmetic. $square$


#pagebreak()

= D.8  A sharper test for short receivers

For a receiver of length at most $k in {1,2}$ the reduction of Section D.3 holds for every $M>0$ when $0<=nu<=1/2$, without the restriction $M>=nu/e$. Write
$ a_k (s)=(2-(1+s)s^(k-1))/k, quad b_k (s)=(1-s)/(k s), quad m_k (s)=(1-s)^2[1+(k-1)s]. $
The supremum of the left side of Section D.2 is the supremum of $Phi=a_k-M b_k-nu m_k$ over $0<s<1$. These are the values in the limit where every nominal fraction tends to one. This extension matters because the powers that can be recovered with four or five stages are quite small.

== One stage

With $a=1-r_1$, direct substitution gives
$ g=(1-s)/(1+a s), quad lambda=g^2, quad C=(1-s)/(s(1-a))>=g/(1-g). $
Set $s'=1-g$ and take the nominal fraction to one. This preserves $g,lambda$ and minimizes $C$ for the prescribed $g$.

== Two stages

For the first unit rise, put $b=1-r_2$, $X=(a+s)/(1+a s)$, $Y=(b+s)/(1+b s)$, $T=(1+X)/2$ and $tau=s/(1+s)$. Then $p=1-(1+a)b/2$, and the unnormalized secant minus the penalized marginal is
$ F=1-nu+T[A Y+nu tau (1-Y^2)], quad A=-1+nu(1+tau(1-X)). $
At fixed $a,s$, primes in the next line denote derivatives in $b$. We have $Y''<0$ and
$ (F'')/(T(-Y''))=1-nu[1+tau(1-X)-2tau Y+(1-s)/(1+s b)]>0. $
Indeed the bracket is at most $1+tau(1-s)+1-s<2$. Therefore $F-M B-J p$ is convex in $b$ and only endpoints matter. Here $B=(1-s)/(2s)$ as before.

At $b=0$, $p=1$ and
$ F=1-nu+(s(1+X))/2 [nu(2-s)-1]+(nu tau)/2 (1-X^2). $
This is strictly decreasing in $X$, so the worst value occurs at $X=s$. At $b=1$ the problem reduces to one stage or to the all-zero word. The one-stage expression is itself improved at the same $s$ by using two strong stages. The increase is
$ s(1-s)[1/2-nu(1-s)]+(M(1-s))/(2s)>0. $

Finally $k s^2 Phi'(s)=M-H_k (s)$ with
$ H_1=s^2(1-2nu+2nu s), quad H_2=s^2[(1-2nu)(1+2s)+6nu s^2]. $
Both are strictly increasing, so for $M<H_k (1)$ their unique root at level $M$ gives the maximum. Approximating these limiting fractions by physical equipment is justified in Section D.9.


#pagebreak()

= D.9  Total budgets from one to eight stages

For $N<=3$ no transfer can improve on equal scores, so $T_N=0$. For $4<=N<=8$ the sharp bounds are as follows. In a sequence approaching each bound the indicated pair is eventually necessary, since every other pair admits a strictly smaller bound.

#tab((1fr,1fr,1fr,1fr,1fr,1fr),[Total $N$],[4],[5],[6],[7],[8],
[Donor + receiver],[3 + 1],[4 + 1],[4 + 2],[5 + 2],[6 + 2],
[$100 T_N$],[1.216760],[3.490368],[6.386840],[10.635008],[15.008818])
#cap[*Table D3.* Percentages rounded to six decimal places. Strict networks can approach the exact limits from below. No finite network attains the supremum.]

Use a donor of length at most $n$ and a receiver of length at most $k$ for each of the nine choices $n>=3$, $k in {1,2}$ and $n+k<=8$. Use $p,h,U$ of Section D.5 and $a,b,m$ of Section D.8 with subscripts suppressed. Define $M$ by the contact equations
$ p(x)m(y)=1, quad M=(p(x)a(y)-h(x))/(U(x)+p(x)b(y)), quad nu_*=(a'(y)-M b'(y))/(m'(y)), \
 J_* =a(y)-M b(y)-nu_* m(y), quad S=(1+M)h'(x)-M/(2x^2)-J_* p'(x)=0. $

#tag[Contact.] In #raw("pairs.csv") the third column gives the lower integer for $10^44 x$, with the next integer as upper bound. The score decreases by Section D.1 and $m$ decreases. With 200 rational bisections in $y$ at either end, #raw("small.py") verifies opposite signs of $S$ and encloses $M$ to width $10^(-32)$, with $0<nu_*<1/2$. Use $nu_*,J_*$ up to the cutoff in column four, given in percent. Section D.8 gives the required maximum. For the full donor, $W$ in Section D.5 has a double zero and $W''>1$ throughout this part by the Bernstein test. Beyond it take $nu=0$ and the column-five value divided by 1000 for $J$. Check the full donor and $M+(k J-2-M)s+s^k+s^(k+1)>0$.

#tag[Compensation.] For short donor words use Section D.4 with one refinement at $n=3$. In the two product bounds of Section D.4 use $q P_0 sum z_i$ before replacing it by $q P_1$. With $P=(1-z_2)(1-z_3)$ the excess $mu-bb(E)mu(Z)$ is at most $q P[(1-z_1)(z_1+z_2+z_3)+z_2+z_3]/2$, hence at most
$ q P[z_1/2+(1-z_1)(z_2+z_3)+z_1 (z_2+z_3)/2]. $
Use $z_2+z_3<=2$ in the last term. Thus replace the entries for $(1,1)$ and $(1,2)$ by $(1+3q)/2$ and 1. Enumerate all non-full words to check $2q L>=0$.

#tag[Sharpness.] Use Section B.4 with both trains strong and match the final marginal by varying $s$ as in Section C.4. This works since $m'(y)<0$. The nine certified intervals give the winning pairs in Table D3. Pairs with both lengths at least 3 are bounded by $G_(N-3)^"opt"$, strictly smaller in every applicable column. At $N=5$ with both lengths at most 3, the best pair is 3 + 2 and its supremum is below 2.244%. The 3% target under a cap of three therefore requires six stages.


#pagebreak()

= Appendix E. From AMTD to exact counterflow

Fix independent hot inlets and capacities and positive conductances. Write $X=(x_j)$ for the nominal cold rates and take $v_i=x_j$ for every stage $i$ on train $j$. Set $k_i=K_i/x_j<=k$. Take unit prices, or positive prices nonincreasing along each train. Write $R_"A"$ for arithmetic-model recovery and $R_"L"$ for exact counterflow recovery. They agree at $X$, with value $R_0$. For a feasible AMTD proposal $Y$ write $s=Y_j/x_j$ on each train. Choose any $0<delta<=2$ satisfying $abs(k_i (1-1/s))<=delta$ at every stage. Physical feasibility alone allows $delta=2$.

#claim[Theorem E.] Define
$ m(u)=(integral_0^1 t(1-t) e^(u t) dif t)/(integral_0^1 (1-t)e^(u t) dif t),
quad A(k)=(k(k+1))/(k+2), quad
U=cases(k & k<=delta, (delta k)/(k+(k-delta)beta)& k>delta). $
Let $beta_*$ be the unique positive solution of $beta=A(k)m(U)$ and set $alpha_*=1/(1+beta_*)$. For every $0<=alpha<=alpha_*$, $X_alpha=(1-alpha)X+alpha Y$ is strictly feasible under both laws, and
#eq[$ R_"L" (X_alpha)-R_0>=alpha [R_"A" (Y)-R_0]. $]
If $Y$ also attains the interior AMTD maximum at fixed total rate and $Delta_"A"=R_"A" (Y)-R_0>0$, define $Delta_"L"=sup_Z R_"L" (Z)-R_0$ over all feasible counterflow splits with that total. Then
#eq[$ alpha_* < Delta_"L"/Delta_"A" < 1. $]

Both constants are sharp. Even the lower limit can be approached by two trains of equal length with equal nominal published scores, a common value $k_i=k$ and actual interior optima under both laws. For every $alpha_*<alpha<=1$ the first inequality can fail at an AMTD optimum. If the proposal merely improves AMTD recovery, the counterflow increment can be strictly negative for that fraction.

== Using the guarantee

For $k<=delta$ one has $alpha_*=(k+2)[1-(1+k)e^(-k)]/k^2$. More generally, #raw("rule.py") bisects in $alpha$. Expand the denominator and numerator of $m$ in $u^j/j!$, with coefficients $1/[(j+1)(j+2)]$ and $1/[(j+2)(j+3)]$. On $[0,2]$ bound each tail by the corresponding exponential tail using a geometric majorant. All sign checks are rational. Use a lower endpoint when applying a rounded fraction.

#tab((1.5fr,1fr,1fr,1fr,1fr,1fr),
[Upper limit $k$],[0.5],[1],[2],[4],[7],
[Physical domain],[0.902040],[0.792723],[0.593994],[0.425938],[0.298998],
[Band $delta=1/3$],[0.904585],[0.810959],[0.658034],[0.466941],[0.321273])
#cap[*Step fractions.* Truncated down to six places. The band on the second row refers to the AMTD proposal. Fractions apply to changes in rates, with no scaling of the initial rates.]

This is a single move from matched nominal capacities. A second move would start from a different point, with the same hot capacities. Section E.7 shows that even a small mismatch can remove the direction guarantee.


#pagebreak()

= E.1  Reproducing the four model comparisons

Normalize a train by its nominal capacity rate $x$. In this section let $k=K_i/x$ denote the stage parameter. At relative cold rate $s$ set $u=k(1-1/s)$. For a driving difference $D=H-theta_"prev"$ the heat transferred is $x F(s)D$ and $r=F/s$, with
$ F_"A" (s)=s/(a s+b), quad a=1/k+1/2, quad b=1/2,
 quad 1/(F_"L" (s))=1+(1-1/s)/(e^u-1). $
Use the continuous value at $s=1$. In either model the terminal differences are $(1-r)D$ and $(1-F)D$. Set $L(z)=z/(1-e^(-z))$. Then $F'_"L"=r^2 L'(-u)$ and $F'_"A"=r^2/2$. The recursion of Section 4 gives the final marginal.

== Three tests of the equal-score rule

#tab((auto,1fr,1fr,1fr,1fr),
[Stages],[$R'(1)$],[$R'_"A" (t_0)$],[$R'_"L" (t_0)$],[Ratio bound],
[16 + 5],[−50.70543],[0.19170],[1.14727],[$83009/58719$],
[25 + 5],[−31.55615],[0.25434],[0.91363],[$7/5$],
[24 + 6],[−59.17435],[0.38556],[1.24941],[$67121/47479$])
#cap[*Table E1.* Derivatives in the direction of increasing $t$ for Table 6. Values are rounded to five decimal places after interval verification. The final column bounds both orders of the terminal ratio.]

On $[t_0,1]$ the largest $abs(u)$ occurs at $t_0$. If its value is $e_0$, both ratios are at most $(2+e_0)/(2-e_0)$, which gives Table E1. For any such pair of positive differences the relative excess of the arithmetic over the logarithmic mean is $y coth y-1$, $y$ half the absolute log ratio. At $y<=log(2)/4$ this is below 1%.

On A the smaller difference is bounded below by its AMTD value at $t_0$, since $r_"L"<=r_"A"$ and both decrease with increasing flow. On B the first driving difference is $h$. The final driving difference for $m$ stages is at least $h(1+k_B)^(1-m)$, using its nominal value. Multiply by $1-F_"A" (1+(1-t_0)/b)$ with the B parameters to bound the smaller approach, where $b$ here denotes the nominal B rate in Table 6. The interval calculation in #raw("verify.py") for these three networks uses 56 bisections per derivative zero.

== A test of the corrected AMTD optimum

For Section 6.2, #raw("plant.py") brackets the two optimal transfers in intervals of width $10^(-19)$ using opposite derivative signs. Over $0<=q<=0.037$ the largest $abs(u)$ is below 0.27. With $v=abs(B-A)/(B+A)<=0.135$ the mean excess is $(op("atanh") (v))/v-1<=v^2/3+v^4/[5(1-v^2)]<0.0061$. The gap tests at 0.037 suffice by the same monotonicity. The full-domain move gives 106.59 ppm, and using $delta=0.27$ gives 107.90 ppm.


#pagebreak()

= E.2  The scalar step and its propagation

Retain the stage notation of Section E.1. For $0<alpha<=1$, set $beta=(1-alpha)/alpha$, $z=1+alpha(s-1)$, $t=1-1/z$, $u=k t$ and
$ overline(F)=(1-alpha)F_"A" (1)+alpha F_"A" (s). $
For $s!=1$, subtraction gives
$ 1/overline(F)-1/(F_"A" (z))=(beta a b t^2)/(a+b+beta a t), quad
h=1/(F_"L" (z))-1/(F_"A" (z))=1/k [u/2 coth(u/2)-1]. $
Here $a+b+beta a t=a s/z+b>0$ and $b-h/t=1/u-1/(e^u-1)>0$. Thus
$ F_"L" (z)>=overline(F) quad <==> quad
beta>=(a+b)/a (h/t^2)/(b-h/t)=A(k)m(u), $
where integration by parts gives $m(u)=[(u-2)e^u+u+2]/[u(e^u-1-u)]$. At $s=1$ equality of the two heat coefficients is automatic.

#tag[Worst stage.] The integral formula gives $m(0)=1/3$. Its derivative is the variance under the density proportional to $(1-t)e^(u t)$ on $[0,1]$. Hence $0<m'<1/4$. For fixed $k,beta$ the supremum of $u$ occurs as $s$ tends to infinity if $k<=delta$ and as $s$ tends to $k/(k-delta)$ otherwise. The corresponding value is $U$ in Theorem E. As $beta$ increases, $A(k)m(U)$ is positive and nonincreasing, giving a unique root.

The root increases with $k$. This is immediate up to $delta$. For $delta<=k_1<k_2$, fix $beta$ at the root for $k_1$. With $U_i=U(k_i,delta,beta)$ we have
$ 0<=U_1-U_2<=(4beta(k_2-k_1))/(k_1 k_2), quad
m(U_2)>=m(U_1)-(U_1-U_2)/4>m(U_1) k_1/k_2. $
The last step uses $beta=A(k_1)m(U_1)$ and $A(k_1)<k_1$. Since $A(k)/k$ increases, the required root is larger for $k_2$. Thus the largest stage parameter suffices.

== Propagation through a train

AMTD feasible rates form an interval. On it, $r_"L"<=r_"A"<1$ by $h>=0$. Induction gives lower or equal cold outlets in counterflow, so every driving difference stays positive. Its terminal differences are also positive because $F_"L" (w)<min(w,1)$.

Write $V(w)=w theta(w)$ for normalized prefix recovery. Put $theta_1=theta_"A" (1)$, $theta_s=theta_"A" (s)$ for the preceding prefix and $r_1,r_s$ for the next AMTD fractions. Let
$ E=V_"L" (z)-(1-alpha)V_"A" (1)-alpha V_"A" (s). $
The additional stage gives, with $r_z=r_"L" (z)$,
$ E_"new" = (1-r_z)E+[F_"L" (z)-overline(F)] [H-((1-alpha)theta_1+alpha s theta_s)/z] \
 + (alpha(1-alpha)s)/z (r_1-r_s)(theta_1-theta_s). $
All terms are nonnegative by induction, the scalar inequality and monotonicity. Nonincreasing positive prices give a nonnegative sum of prefixes. Multiply back by $x$ and sum over trains to obtain the first assertion of Theorem E.


#pagebreak()

= E.3  Tangents across the physical domains

Let $s$ be a feasible AMTD rate and $w$ a feasible counterflow rate on a given train. The latter rate can lie outside the AMTD physical domain. We claim that for every prefix
#eq[$ V_"L" (w)<=T(w)=V_"A" (s)+(w-s)V'_"A" (s). $]

Start with both sides zero. At the next stage let $r_* = min(1,r_"A" (w))$. Although the arithmetic model at $w$ may violate a temperature constraint, its rational coefficient still satisfies $r_* >=r_"L" (w)$. Since the actual counterflow driving difference is positive, replacing its coefficient by $r_*$ can only increase the output. By induction this gives
$ V_("L,new") (w)<=(1-r_*) T(w)+w r_* H. $
The new AMTD tangent minus this upper bound is
$ [F_"A" (s)+(w-s)F'_"A" (s)-w r_*] (H-theta_s)
 + (w-s)s(r_*-r_s)theta'_"A" (s). $
The first bracket is nonnegative by strict concavity of the rational $F_"A"$ on positive rates and $w r_*<=F_"A" (w)$. The second term is nonnegative since $r_s$ decreases with rate, $r_s<1$ and the prefix outlet is nonincreasing. This proves the claim. The tangent argument itself requires no matching of nominal rates.

As in Section E.2, add prefixes with the nonnegative successive price differences as weights, with the final price multiplying the last prefix. An interior AMTD optimum equalizes the final price-weighted marginals across trains. When multiplied by each nominal rate and summed, all linear terms cancel by conservation. Consequently
$ sup_Z R_"L" (Z)<=R_"A" (Y). $

== Strictness at both ends

If $Delta_"A">0$, at least one donor changes. At $alpha_*$ its stages have $u<0$, hence $A(k_i)m(u)<A(k)/3<beta_*$. Their scalar inequalities are strict, and the last stage carries strictly positive price. Thus $Delta_"L">alpha_* Delta_"A"$.

Suppose a sequence of feasible counterflow allocations approaches $R_"A" (Y)$. All the nonnegative tangent gaps must approach zero, including the final-stage terms. At any fixed $s$, the last single-stage tangent to $F_"A"$ exceeds $F_"A" (w)$ strictly for $w!=s$, even at $w=0$ by continuity. Its multiplier $H-theta_s$ is strictly positive. All rates are bounded by the fixed total, so every train’s rate must converge to its AMTD target. But $Y$ is counterflow feasible, and on every changed train at least its final stage has $F_"L" (s)<F_"A" (s)$. Induction and continuity give $R_"L" (Y)<R_"A" (Y)$, a contradiction. Hence $Delta_"L"<Delta_"A"$.

This upper comparison uses stationarity at $Y$. A new bound on a flow or a temperature difference can prevent stationarity, in which case the proposal guarantee of Section E.2 remains available.


#pagebreak()

= E.4  Why a larger step can fail

Fix $alpha_*<alpha<=1$. Use a one-stage receiver of unit nominal rate, unit hot inlet and the largest permitted parameter $k$. Choose $s>1$ strictly within its range and close enough to the upper endpoint that the scalar inequality of Section E.2 reverses. With $z=1+alpha(s-1)$ this means
$ c_alpha=(F_"L" (z)-F_"L" (1))/(z-1)
<c=(F_"A" (s)-F_"A" (1))/(s-1)=(r_1 r_s)/2 < p_R=r_1^2/2. $
We next realize a donor with a prescribed marginal $d in (0,p_R)$ and nominal half-score $p_R$. Its nominal rate is $X$, with relative endpoint $t=1-(s-1)/X$. Every stage also uses $k$.

== Two hot inlet levels

Use $n$ stages, all inlets initially 1. Write $c_n$ for their nominal half-score and
$ A_n (w)=w[1-(1-r_"A" (w))^n]. $
As $n$ increases we have $A'_n (1)->1$ and $c_n/n->r_1/(1+r_1)>0$. For the second limit, the cold outlets tend to 1 and the score terms satisfy $f_i=r_1 [(theta_i+theta_(i-1))/2-f_(i-1)]$, a stable linear recursion. Choose a fixed $n$ large enough that $(p_R A'_n (1))/c_n<d$. Increasing the last hot inlet by one adds exactly $p_R$ to the nominal score and $F_"A" (w)$ to the normalized recovery.

Now set all donor inlets to $a$ and the final one to $a+b$. For $w=1$ or $w=t$ solve
$ a c_n+b p_R=p_R, quad a A'_n (w)+b F'_"A" (w)=d. $
At $w=1$ the marginals of the two pure terms after scaling to score $p_R$ lie strictly on either side of $d$. There is a unique positive solution. The same holds for $w=t$ at sufficiently large $X$. Nondecreasing inlets ensure strict heating, and the band holds on the whole transfer as $t->1$. Each individual plant uses fixed equipment and inlets. The donor loss per unit transferred tends to $d$ for either law at the full and fractional moves, by continuity and equality of derivatives at 1.

#tag[An improving proposal.] Choose $c_alpha<d<c$ and $w=1$. At sufficiently large finite $X$, the full proposal strictly increases AMTD recovery, yet its fractional implementation strictly decreases counterflow recovery.

#tag[An actual AMTD optimum.] Choose $d=F'_"A" (s)=r_s^2/2$ and $w=t$. The final AMTD marginals agree, so the full move reaches the unique interior optimum. The donor contribution to the difference in Theorem E tends to zero. The receiver contribution equals $alpha(s-1)(c_alpha-c)<0$, so the asserted fraction of the prediction is lost. The script #raw("sharpstep.py") verifies three pairs of finite examples. At $k=7$, $delta=1/3$ even $alpha=0.322$ can fail with four exchangers. 
== Two exchangers when the initial scores may differ

A single donor stage suffices. Set its inlet to $d/(F'_"A" (w))$. The Lean module #raw("AdjustTight") verifies both failures for every $alpha_*<alpha<=1$. For the same $k,delta$ as above, $0.32127385<alpha_*<0.32127386$. Use $alpha=0.322$, $X=6$, $s=1.0499$ and $t=1-0.0499/6$. Write $Delta_"A"$ for the full predicted gain and $Delta_"L"$ for the fractional counterflow gain, in units of the receiver's nominal rate times its hot inlet rise. The script #raw("two_units.py") certifies the following strict signs.

#tab((1.13fr,1.22fr,1fr,1fr),
 [Proposal],[Donor inlet],[$10^8 Delta_"A"$],[$10^8 Delta_"L"$],
 [Improving],[$851/879$],[3.020],[$-1.586$],
 [AMTD optimum],[$(r_s/r_t)^2$],[59 185.075],[19 053.940])
#cap[*Two single-stage trains.* Rounded gains. In the second row $10^8 (Delta_"L"-alpha Delta_"A") approx -3.654$.]


#pagebreak()

= E.5  The least ratio of the two optimal gains

A bound on any prescribed move need not be sharp when the exact model is optimized separately. We now prove sharpness even with separate optimization. Fix $0<c<min(k,delta)$, take $s=k/(k-c)>1$, $d=s-1$ and $z_alpha=1+alpha d$. Write $xi=alpha_*(k,c)$, the fraction of Theorem E with the narrower band $c$. Use the single-stage functions of Section E.1 and define
$ B=F_"A" (s)-F_"A" (1)-d F'_"A" (s)>0,
quad g(alpha)=(F_"L" (z_alpha)-F_"L" (1)-alpha d F'_"A" (s))/B. $
The scalar equality at this $s$ gives $g(xi)=xi$. Its slope there is strictly negative. To see this, the subtraction in Section E.2 gives, with $u=k(1-1/z_alpha)$,
$ g(alpha)-alpha=alpha^2 (r_"L" (z_alpha))/(r_"A" (s))
[1-2h/t] [(1-alpha)/alpha-A(k)m(u)]. $
Here $h,t$ are those of Section E.2 and $B=a b d^2 r_1 r_s^2$. At equality the last bracket vanishes and the product of the ratio of the two $r$ values and $1-2h/t$ equals 1. Differentiating gives
$ g'(xi)=-xi^2 A(k)m'(u_xi) (k d)/(z_xi^2)<0. $
Also $z_xi [r_"L" (z_xi)-r_s]=(1-xi)(r_1-r_s)>0$. On a closed neighborhood $I$ of $xi$ inside $(0,1)$ we may therefore assume $1-r_"L" (z_alpha)<=b-epsilon$ with $b=1-r_s$, $epsilon>0$. Below, $b$ is a residual fraction.

== Blending two responses on the same receiver

Take $n$ stages with all inlets 1 and unit nominal capacity. As in Section E.4 put $A_n (w)=w[1-(1-r_"A" (w))^n]$ and define $L_n$ analogously. Write $b_0=1-r_1$ and $b'=-r'_"A" (s)>0$. Then
$ B_n=A_n (s)-A_n (1)-d A'_n (s)
 = b_0^n-b^n+d s n b^(n-1)b' tilde.op d s n b^(n-1)b', \
 C_n (alpha)=L_n (z_alpha)-A_n (1)-alpha d A'_n (s)
 = b_0^n-z_alpha (1-r_"L" (z_alpha))^n+alpha d[b^n+s n b^(n-1)b']. $
Since $b_0<b$, we have $C_n/B_n -> alpha$ on $I$ uniformly together with the first derivative. Differentiating the exponential remainder costs at most a factor of order $n$.

Raise the last inlet by $h_n=-B_n/(B g'(xi))>0$. This adds $h_n F$ to each recovery and changes the final AMTD marginal to $p_n=A'_n (s)+h_n F'_"A" (s)->1$. Subtracting $d p_n$ from the AMTD increment leaves $B_n [1-1/(g'(xi))]$. Subtracting $alpha d p_n$ from the counterflow increment and dividing by that AMTD remainder gives a function converging in value and first derivative to
$ Psi(alpha)=(alpha-(g(alpha))/(g'(xi)))/(1-1/(g'(xi))). $
It is strictly concave with $Psi(xi)=xi$ and $Psi'(xi)=0$.


#pagebreak()

= E.6  Matching both scores with equal lengths

To realize the subtracted linear terms, use a donor of length $n$ with the same stage parameter $k$. Put $t=k/(k+c)$ and $X=d/(1-t)$. The donor’s nominal rate is $X$, reduced to $X t$. This conserves total flow and both endpoints have $abs(k(1-1/w))=c$ in relative rates $w$.

Use $c_n$ of Section E.4. The AMTD response to a unit inlet at the first stage with all other inlets zero is
$ D_n (w)=F_"A" (w)(1-r_"A" (w))^(n-1). $
This is only a linear basis function. Its nominal half-score $e_n$ tends to $r_1/(1+r_1)$. Indeed the outlets are $theta_i=r_1 (1-r_1)^(i-1)$, the last score term tends to zero, and summing the score recurrence gives
$ (1+r_1)e_n=r_1 sum_(i=1)^(n-1) theta_i+r_1 theta_n/2+r_1 f_n. $

Set donor inlets to $(a_n+w_n,a_n,dots,a_n)$. Choose them by the two equations
$ a_n c_n+w_n e_n=c_n+h_n c_1,
quad a_n A'_n (t)+w_n D'_n (t)=p_n. $
These equate the nominal scores and the final AMTD marginals, respectively. Since $c_n=O(n)$, $A'_n (t)->1$ and $D'_n (t)=O(n b_0^(n-2))$, the determinant tends to $-r_1/(1+r_1)$. The residuals at $(1,0)$ are both $O(B_n)$ for fixed $c$. Thus $a_n=1+O(B_n)$ and $w_n=O(n B_n)$. For large $n$ even the first outlet at $t$ is below $a_n$. All stages strictly heat and the AMTD endpoint is the unique optimum.

On $[t,1]$, both donor residual fractions are bounded by $b_0<b$. The donor marginals for either law are uniformly $a_n+O(n b_0^(n-2))=p_n+o(B_n)$. Its increment, after restoring the nominal rate $X$, is therefore $-alpha d p_n+o(B_n)$ with the same control on the derivative in $alpha$. By Section E.5 the ratio of the actual counterflow increment to the optimal AMTD increment tends to $Psi$ in value and derivative near $xi$. At any sufficiently close points on opposite sides its derivatives eventually have opposite signs. With two trains the transfer spans the whole allocation problem. Strict concavity gives a unique interior counterflow optimum whose fraction tends to $xi$. Its increment ratio tends to $xi$ as well.

Finally let $c$ increase to $min(k,delta)$. Continuity of the unique monotone root gives $xi->alpha_*(k,delta)$, proving sharpness of the lower ratio. At fixed $c$ both nominal rates are independent of $n$. All inlet temperatures can tend uniformly to 1. The terminal differences may be extremely small.

#tag[Upper endpoint.] The upper ratio 1 is sharp by the local calculation in Section E.8. Within any cap $k$ take a common, arbitrarily small positive stage parameter and let the nominal imbalance tend to zero in the two-train construction there. The ratio at the AMTD optimum alone approaches 1, so optimizing the exact model gives the same limit. $square$


#pagebreak()

= E.7  Why matching cannot be dropped

Here is a four-exchanger example in which both models separately equalize the published scores at the same split. Their true optima lie on opposite sides of it. Let both nominal cold rates be 1, write the split as $(1-q,1+q)$ and put $h=1/v$, $K=2/(3-h)$. The AMTD fractions are $2/(1+3w)$ in every stage. Train A has inlets $(4,20,40)$ and $h_A=3/4$. Train B has a single inlet at 89. For a common fraction $r$ define
$ p(r,H)=r^2[[1+(1-r)(4-3r)] H_1+(3-2r)H_2+H_3]. $
This is the three-stage score. For exact counterflow at unit cold rate let $r(h)=1/[h+L(K(1-h))/K]$, with $L$ as in Section E.1. Choose the B parameter by
$ 89r(h_B)^2=p(r(3/4),(4,20,40)). $
The two sides cross on $(1.20,1.21)$. The rational test in #raw("unmatched.py") takes a root in a bracket of width $0.01/2^65$, near 1.20499323728. In AMTD both scores are $89/4$ independent of that choice.

#tab((auto,1fr,1fr,1fr,1fr),
 [Law],[Each score (K)],[$R'(0)$ (K)],[Best $q$],[Gain (ppm)],
 [AMTD],[22.250000],[+0.250000],[+0.008296],[14.81],
 [Counterflow],[22.163514],[−0.953291],[−0.027083],[185.49])
#cap[*Table E2.* The derivative is along increasing $q$. The two models have different nominal duties. Each gain uses its own nominal duty. Derivative signs at $q=plus.minus 0.03$ bracket both optima.]

Strict concavity implies that *every* positive fraction of the AMTD move decreases counterflow duty. Over $abs(q)<=0.03$ all terminal differences exceed 1.75 K and the direct and reciprocal ratios stay below $7/5$. These bounds follow from the first-stage endpoint checks and the increasing hot inlet levels.

== Arbitrarily close capacity rates

Use two three-stage trains with $H=(4,20,40)$, $W=(1,0,-9/4)$, $H_A=H+epsilon W$, $H_B=H$, $h_A=1-epsilon$, $h_B=1+z epsilon$. The AMTD scores still match since $p(1/2,W)=0$. At fixed hot rate the counterflow expansions at unit cold rate are
$ r(h)=1/2-(h-1)^2/48+O((h-1)^3), quad F'_"L" (1)=1/8-(h-1)/24+O((h-1)^2). $
Since $partial_r p(1/2,H)=75$, the counterflow score difference divided by $epsilon^2$ extends analytically to $epsilon=0$, where it is $75(z^2-1)/48$. Hence there is a choice $z=1+O(epsilon)$ giving exact equality. The AMTD derivative is $epsilon/16$. The propagated coefficient of the single-stage derivative change is $4/4+18/2+29=39$ in each limiting train, so the counterflow derivative is $-51epsilon/16+O(epsilon^2)$. Both optima are interior for small positive $epsilon$ by continuity and negative curvature. The least terminal difference tends to 2 K.


#pagebreak()

= E.8  A local threshold for taking the full step

Return to matched rates and unit prices. Consider networks of fixed size and train lengths tending to a strictly feasible finite plant whose nominal allocation is optimal. Suppose the nominal marginal differences are nonzero along the sequence but tend to zero. Under the two models the value and gradient at the nominal point coincide. Both optima exist in the interior sufficiently far along this sequence. Let $Y$ be the AMTD optimum.

For $k_i<=k$ put $tau=k(k+1)/(3(k+2))$. With $Delta_"L"$ of Theorem E and fixed $alpha in [0,1]$, the sharp local bound is
#eq[$ liminf (R_"L" (X_alpha)-R_0)/Delta_"L"
>= 1-max{(1-alpha)^2,[1-alpha(1+tau)]^2}. $]
Thus a full move has worst limiting ratio $1-tau^2$, with a sign transition at $k=1+sqrt(7)$. At the threshold a nonnegative limit alone gives no finite-step sign test. The best uniform local fraction is $2/(2+tau)$, obtained by balancing the two squared errors.

== Curvature at matched rates

In relative rates, at 1 let $r=k_i/(1+k_i)$, $C=-V''_"A"$ and $E=V''_"A"-V''_"L"$ for a prefix. Expansion of the reciprocals in Section E.2 gives $F'=r^2/2$ under both laws, $-F''_"A"=r^2(1-r/2)$ and $F''_"A"-F''_"L"=k_i r^2/6$. Thus at the next stage
$ C_"new"=(1-r)C+r^2(1-r/2)D+2(r-r^2/2)(-theta'), \
 E_"new"=(1-r)E+k_i r^2 D/6. $
The inlet derivative is nonpositive, so $0<E<=tau C$ on a nonempty train. Returning to actual rates divides both curvatures by the same $x$.

Use orthonormal coordinates on the subspace of conserved total flow. Let $A,B$ now denote the negative Hessians for AMTD and counterflow and $g$ the common projected gradient. We have $0<A<=B<=(1+tau)A$ in quadratic form order. The implicit function theorem gives optimal displacements $A^(-1)g$ and $B^(-1)g$ up to $O(norm(g)^2)$. With $v=B^(-1/2)g$ the relative loss at the fractional proposal is
$ (norm([I-alpha B^(1/2) A^(-1)B^(1/2)]v)^2)/(norm(v)^2)+o(1). $
The spectrum lies in $[1,1+tau]$, proving the bound. The step selection here uses the classical #link("https://www.stat.uchicago.edu/~lekheng/courses/302/notes15.pdf#page=4")[Richardson iteration estimate]. The comparison of the two train curvatures supplies the spectral endpoints. See also #link("https://doi.org/10.1016/j.jprocont.2021.01.004")[Hessian-based modifier adaptation] for a different approach to uncertainty in process optimization.

#tag[Sharpness.] Use two identical trains with three stages, unit nominal rates, common $k$ and inlets $(h,2h,1)$, $0<h<1/4$. Perturb the first train by $epsilon(1,0,-[1+(1-r)(4-3r)])$. By Section E.7 the original scores remain equal. The nominal marginal difference has magnitude $r^3 epsilon/2$. For fixed $h$ send $epsilon$ to zero. The limiting one-dimensional curvature ratio is $1+E/C$. Then send $h$ to zero, so only the last stage contributes and $E/C -> tau$. Using arbitrarily small common positive parameters instead gives the other endpoint, $E/C ->0$.


#pagebreak()

= E.9  Why the fixed-length hypothesis matters

Fix any common $k>0$ and any terminal ratio allowance $c>1$. There exist pairs of equally long trains with equal published scores, attained optima in both laws and terminal ratios in $[1/c,c]$ along the whole AMTD move for both models, such that
#eq[$ (R_"L" (Y)-R_0)/Delta_"L" -> -infinity. $]
The inlet temperatures stay bounded. This assertion concerns a ratio of small increments. We impose no uniform lower bound on absolute terminal differences.

Fix $t<1<s$ sufficiently close to 1 to meet the band and physical ratio conditions. Use $n$ stages on each train. The nominal donor and receiver rates are $X=(s-1)/(1-t)$ and 1. Write
$ a(w)=1-r_"A" (w), quad b(w)=1-r_"L" (w),
quad 0<a(t)<b(t)<a(1)=b(1)<a(s)<b(s)<1. $
Use the normalized AMTD responses $A_n$ and $D_n$ of Sections E.4 and E.6 for the constant and first-only inlet vectors. Their nominal half-scores are $c_n$ and $e_n$. Write $p=e_n/c_n$, so $n p ->1$.

On the receiver take all inlets equal to 1. For the donor use $(h+d,h,dots,h)$ with
$ d=(A'_n (t)-A'_n (s))/(p A'_n (t)-D'_n (t)), quad h=1-p d. $
These choices give exactly equal nominal scores and exactly equal final AMTD marginals. Since
$ A'_n (w)=1-a(w)^n-w n a'(w)a(w)^(n-1), quad
D'_n (w)=O(n a(w)^(n-2)), $
we have $p d tilde.op s n a'(s)a(s)^(n-1)>0$ and $d ->0$. For large $n$, even at the low donor rate the first outlet is below $h$. Hence all stages strictly heat and the endpoint is the unique AMTD optimum.

== Comparing the opposite signs

The initial derivative along the transfer is $d[p A'_n (1)-D'_n (1)] tilde.op p d>0$. At the AMTD optimum, the counterflow increment is
$ (s-1)p d+(X h+1)a(1)^n-X t h b(t)^n-s b(s)^n \
 + X d[t(1-b(t))b(t)^(n-1)-D_n (1)] tilde.op -s b(s)^n. $
The strict ordering of the five bases proves the equivalence. Thus the exact optimum is attained between the two splits, with positive increment bounded by the initial slope times $s-1$. This is $O(n a(s)^(n-1))$, which proves the divergence. The same argument applies to a fractional move when $r_"L" (1+alpha(s-1))<r_"A" (s)$.

The rational check #raw("long.py") takes $k=1$, $s=3/2$, $t=3/4$ and $n=4096$. It verifies the equalities using exact fractions and bounds $b(t)<2/5$ and $b(s)>319/500$. The displayed ratio is below $-14$. The inlet perturbation is of order $10^(-798)$, so this is a mathematical limiting case. Section 6.2 gives a separate finite example with moderate absolute approaches.
