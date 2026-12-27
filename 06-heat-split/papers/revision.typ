#set document(title:"When equal temperature scores miss the optimal flow split",keywords:("heat recovery","flow allocation","counterflow","formal verification"))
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
  #text(size:25pt,weight:"bold")[When equal temperature scores miss \ the optimal flow split]
  #v(7pt)
  #text(font:sans,size:11.3pt,fill:teal)[A counterexample, price conditions and sharp bounds on heat recovery]
]
#tag[Abstract.] A temperature rule for parallel heat exchanger trains equates a score on each branch. The score can reverse the direction of improvement from the third exchanger onward. In a three-stage train paired with a single exchanger, both scores are 25 K and the actual marginal duties are 11.5 and 12.5 K. For the arithmetic mean temperature difference model we correct the recursion and derive the exact worst gain for each train length at unit prices. With at most three stages per train it is 3.752296%, falling to 3.219433% if the new split must attain an interior maximum. We characterize the positive prices that guarantee strict concavity in this model and in ideal counterflow. A fixed network recovers 14.12% more heat at its counterflow optimum even though the two means agree to within 1% along the path. On another network the exact duty falls at the arithmetic optimum. For matched nominal capacities we give the largest uniform fraction of a suggested move that preserves the same fraction of the predicted improvement.

#image("fig/recovery.png",width:100%)
#cap[*Figure 1.* (a) Half the published score difference and the derivative of total duty vanish at different splits under the arithmetic model. (b) The exact counterflow gain on fixed equipment is measured from the initial equal-score split. Curves use the inputs on pp. 2 and 7.]

== What does the controller have to equalize?
For a fixed cold feed, a small transfer has a first-order benefit given by the difference of two marginal duties. Jäschke and Skogestad \[1\] proposed to calculate those marginals from temperatures. Changing the flow through a train changes the cold inlet to every stage after the first. We test the derivative, its sufficiency for optimality and the cost of using the published recursion.

A three-stage expression in an earlier published patent application \[2\] already gives the correct unweighted result when expanded. Its general recursion gives a different answer at the same length. We take that distinction as the starting point for an arbitrary-length test. We assume fixed equipment, independent hot feeds and steady states. The scalar feedback calculation in Section 6.1 presumes instantaneous equilibration.
#pagebreak()

= 1  A four-exchanger test of the published rule
== Model and sign convention
Take the common cold feed as the temperature origin. On a branch of cold heat capacity rate $w>0$, stage $i$ has an independent hot inlet $H_i$, a fixed hot heat capacity rate $v_i$ and a fixed conductance $K_i$. These rates and conductances are positive and expressed in kW/K. Constant hot temperature is included by setting $1/v_i=0$. Write
$ theta_0=0, quad D_i=H_i-theta_(i-1), quad Q_i=F_i (w) D_i, quad r_i=F_i/w,
  quad theta_i=theta_(i-1)+r_i D_i. $
The duty $Q_i$ is in kW, the cold outlet $theta_i$ and driving difference $D_i$ in K. Strict feasibility requires $D_i>0$ and positive terminal differences
$ A_i=(1-r_i)D_i, quad B_i=(1-F_i/v_i)D_i. $
With the arithmetic mean temperature difference (AMTD), $Q_i=K_i (A_i+B_i)/2$. It follows that $r_i=2/(1+d_i w)$, where $d_i=2/K_i+1/v_i$. Let $V=sum_i p_i Q_i$ for fixed positive prices. With unit prices, $V=w theta_n$. For two branches sharing total rate $W$, set $R(x)=V_A (x)+V_B (W-x)$ and minimize $J=-R$. The branch cost derivative is $-C/2$ for the corrected score in Section 2. This common factor cancels in the equality test.

== A direct test at equal split
Equations (16)–(20) and Appendix A of \[1\] use, in shifted coordinates and up to common scaling, the terms $a_0=0$, $a_i=r_i (theta_i+theta_(i-1)-a_(i-1))$ and score $P=sum_i p_i a_i$. Choose $W=2$, $x=1$ and unit prices. On every stage take either $v_i=K_i=1$ or constant hot temperature with $K_i=2/3$. Both give $d_i=3$ and $r_i=1/2$ at this split.

#tab((1fr,1fr,1fr,1fr,1fr,1fr),
  [Stage],[$H_i$],[$theta_(i-1)$],[$theta_i$],[$a_i$],[$2 Q'_i$],
  [A1],[16],[0],[8],[4],[4],
  [A2],[20],[8],[14],[9],[9],
  [A3],[24],[14],[19],[12],[10],
  [B1],[100],[0],[50],[25],[25])
#cap[*Table 1.* All entries after the stage label have units K. Primes denote derivatives with respect to the branch’s own capacity rate. With finite hot rates, both terminal differences in each row equal the cold rise.]

#eq[$ P_A=P_B=25, quad V'_A=11.5, quad V'_B=12.5, quad J'(1)=+1. $]
Decreasing $x$ to 0.97 raises duty from 69 to 69.016448 kW. This is a strictly feasible move in both AMTD realizations. Section A.3 of \[1\] presents the constant-temperature three-stage case as proved, and the finite-capacity extension as conjectural. Both claims fail. At $x=0.97$, $P_A-P_B approx 1.940777$ K and $R' approx -0.100267$ K even prescribe opposite directions.

== The four-stage conjecture
To test Appendix A.4 separately, use four stages in A with all hot inlets at 16 K above the cold feed and one in B at 124 K. Leave the other assumptions unchanged. At $x=1$ the cold outlets in A are $8,12,14,15$. The published terms $4,8,9,10$ sum to 31, while the true doubled marginals $4,8,7,5$ sum to 24. Branch B gives 31 under both calculations. Thus $J'(1)=3.5$ K. Reducing $x$ to 0.9 increases duty from 77 to 77.200132 kW. Both failures survive multiplication by any common nonzero conversion factor.
#pagebreak()

= 2  The missing upstream derivative

#claim[Theorem 1.] For any finite AMTD train and fixed prices, set $S_0=0$. The corrected score $C$ satisfies
#eq[$ b_i=r_i (theta_i+theta_(i-1)-S_(i-1)), quad
 S_i=S_(i-1)+b_i, quad C=sum_i p_i b_i=2V'. $]
Specifically, $S_i=2(w theta_i)'$ and $b_i=2Q'_i$. The latest contribution alone suffices up to stage two. On a feasible train with $D_i>0$ and $0<r_i<1$, $a_i>b_i>0$ at every stage $i>=3$.

#tag[Derivation.] Differentiating $F_i=2w/(1+d_i w)$ gives $F'_i=r_i^2/2$. Because $D'_i=-theta'_(i-1)$, the derivative of $Q_i=F_i D_i$ is given by
$ 2Q'_i=r_i [r_i D_i-2w theta'_(i-1)]
 =r_i [theta_i+theta_(i-1)-2(w theta_(i-1))']. $
Summing along the train proves the recursion. One accumulator carries unweighted sensitivity $S$ and another collects $C$. Multiplying the first by the price before propagation would change the physical response.

#tag[Sign.] Write $g_i=S_i-a_i$. The two recursions give
$ a_i-b_i=r_i g_(i-1), quad g_i=a_(i-1)+(1-r_i)g_(i-1). $
Since $S_i$ is a convex combination of $S_(i-1)$ and $theta_i+theta_(i-1)$, induction yields $0<=S_(i-1)<=2theta_(i-1)$ and $b_i>0$. The identities then imply $a_i>=b_i$, with $g_1=0$ and $g_i>0$ for $i>=2$. In particular, $a_3-b_3=r_3 a_1$. $square$

== A sharp error factor for unit prices
#claim[Theorem 2.] For $n>=3$ strictly heating stages with unit prices, $1<P/S_n<n/2$. The supremum over such equipment is $n/2$.

#tag[Proof.] Set $P_i=sum_(j=1)^i a_j$. Since $g_i>=a_(i-1)$, any adjacent pair satisfies $a_(i-1)+a_i<=S_i$. At length two, $P_2=S_2$. At length three, $P_3=S_3+r_3 a_1$ and $S_3>r_3 (theta_3+theta_2)>2r_3 a_1$. Starting at either length, use $S_(i+2)>S_i$ to obtain
$ 2P_(i+2)<=2P_i+2S_(i+2)<=i S_i+2S_(i+2)<(i+2)S_(i+2). $
For sharpness set $w=v_i=H_i=1$, $K_i=1/epsilon$ and let $epsilon$ decrease to zero. Then $r=1/(1+epsilon)$, $theta_i=1-(1-r)^i$ and $A_i=B_i=(1-r)^i>0$. Each $a_i$ tends to 1, whereas $S_i$ tends to 2 for $i>=2$. Every member uses finite conductances. $square$

== Keeping the terminal differences fixed
The ratio can grow even if no approach shrinks at the nominal point. Set $w=v_i=K_i=1$ and $H_i=i+1$. Then $theta_i=i$, $A_i=B_i=1$ and $a_i=(2i-1-a_(i-1))/2$. Induction gives $i/2<=a_i<=i$, so $P>=n(n+1)/4$ and $S_n<=2n$. In particular $P/S_n>=(n+1)/8$. Here the range of hot inlets grows with the train length.

For example, at $n=12$ set the opposing single hot inlet to $4P=207379/1024$ and use $W=2$. Both scores are equal at $x=1$. Changing the rate to $x=0.8$ raises the AMTD duty from 113.2593 to 115.5018 kW. The calculation gives one attainable gain.

For fixed $n>=3$, return to $H_i=1$, $K_i=1/epsilon$, $w=v_i=1$. Give stage three price $M>0$ and all other stages price one. As $epsilon$ decreases to zero, $b_3$ tends to zero and $P/C$ tends to $(M+n-1)/2$. Allowing $M$ to grow rules out a length-only bound for arbitrary positive prices. For unit prices, a bound on *marginal error* alone still leaves open the *energy loss* at a split.
#pagebreak()

= 3  Checking necessity and the reported validation

== The error in the three-stage calculation
Let $u,v,z$ denote the first three cold outlets here only, and $f,g,h$ the hot inlets. Over denominator $f(g-u)(h-v)$ the first numerator in (A.12) of \[1, p. 47\] factors as
$ (z-v)[ f(g-u)(z+v)-u^2 (g-u)-(v-u)(f(v+u)-u^2) ]. $
The next line drops $-u^2 (g-u)$ inside the brackets. Its value therefore exceeds the first by $r_3 a_1$. The explicit three-stage formula on p. 15 of \[2\] retains that term in the total. With $H_i=1$ and $r_i=1/2$, the explicit expression gives $19/16$ and the general prescription on the same page gives $21/16$.

== The true optimum need not equalize the published scores
In Table 1, AMTD feasibility reduces to $1/3<x<5/3$. Substitution gives
$ R'(x)= (32(324 x^4-4563 x^3+4257 x^2-201 x+55))/((1+3x)^4 (7-3x)^2). $
The numerator is positive at $0.966611367006$ and negative at $0.966611367007$. The strict concavity proved next gives a unique maximum between them. A receives 48.33056835% of total capacity and $R$ is approximately 69.016618 kW. At this maximum,
$ P_A-P_B=r_3 a_1=16 (2/(1+3x))^3>0. $
Write $x_*$ for this optimum. Both $2R'$ and $P_A-P_B=2R'+16(2/(1+3x))^3$ decrease strictly, vanishing at $x_*$ and 1 respectively. Thus the two prescriptions point in opposite directions *exactly* for $x_*<x<1$. Equal scores are neither sufficient for stationarity nor necessary for an optimum.

== Reconstructing Appendix B
For Table B.6 of \[1\] take $W=100$, cold feed 130 °C and $u=x/W$. The rows $(v,T_h,K,p)$ on A, in flow order, are $(50,190,5,1)$, $(30,203,7,1.2)$, $(15,220,10,1.3)$ and $(25,235,12,1.5)$. Branch B has $(70,225,11,1.5)$. The hot inlets $T_h$ are in °C.

#tab((1fr,auto,auto,auto),
  [Criterion],[$u$],[Mixed outlet (°C)],[$J/1000$],
  [Minimum of (14)],[0.71411947],[158.773751],[−3.93881667],
  [Equal scores in (18), (20)],[0.71670622],[158.774471],[−3.93879826],
  [Nested prices as in \[3\]],[0.71516243],[158.774072],[−3.93881368])
#cap[*Table 2.* The factor 1000 is used for comparison with Table B.7. The third row uses the last price-weighted term inside the next stage, then sums the weighted terms once.]

#tag[Two independent calculations.] The original verifier counts roots of rational expressions by Sturm isolation. For a separate computation, let $q$ be the duty vector. Solve $M q=H$ for the shifted hot inlets $H$, with diagonal $1/K_i+1/(2v_i)+1/(2w)$, every entry below the diagonal $1/w$ and zeros above. Solve $M q'=-M' q$ by forward substitution. This procedure differentiates the balances without using either temperature score.

Both computations reproduce the table. The other root of (18), (20) near 0.00282938 violates $r_1<1$. Printed equation (B.1) has separate index differences and a literal root near 0.90394. Weighted recovery in the second row falls short by only 4.674 parts per million, even though $(dif J)/(dif u)$ is about 14.267 there. The last row rounds to the comparison values in Table B.7. The original implementation cannot be inferred from that agreement.
#pagebreak()

= 4  When marginal equality guarantees optimality

#claim[Theorem 3.] Fix a length $n>=1$ and a strictly positive price vector in flow order. The following conditions are necessary and sufficient for $V$ to be strictly concave on the feasible interval of *every* train with these prices and finite, positive, fixed equipment parameters.

#tab((1fr,1.23fr),
  [Heat transfer law],[Condition for universal strict concavity],
  [AMTD with one or two stages],[All positive prices],
  [AMTD with at least three stages],[$min(p_1,p_2)>=p_3>=dots.c>=p_n$],
  [Ideal counterflow with logarithmic mean],[$p_1>=p_2>=dots.c>=p_n$])
#cap[*Table 3.* The two laws have identical first derivatives at equal capacity rates. Their second derivatives differ, giving different price tests.]

Within this class, equal true marginals at a feasible split give the unique global maximum at fixed total rate. If a condition fails, a pair of identical feasible trains can have a strict local *minimum* at equal true marginals. A particular train outside the class may still be strictly concave.

== Stage laws and derivatives
Use $s=1/w$, $h=1/v$, $z=K(s-h)$ locally, suppressing stage indices. The ideal counterflow logarithmic mean temperature difference (LMTD) satisfies $Q=K(B-A)/log(B/A)$ with its continuous value at equality. Since $B-A=Q(s-h)$, the terminal ratio is $e^z$. Define $L(z)=z/(1-e^(-z))$ with $L(0)=1$. Then
$ 1/F_"A"=(s+h)/2+1/K, quad 1/F_"L"=h+L(z)/K. $
At $z=0$, $L'(0)=1/2$ and $L''(0)=1/6$. For nonzero $z$,
$ L''(z)=(e^(-z) [z-2+(z+2)e^(-z)])/(1-e^(-z))^3>0. $
Indeed, the bracket vanishes at zero and its derivative $1-(1+z)e^(-z)$ is positive away from zero. The limits of $L'$ at minus and plus infinity are 0 and 1. Thus $0<L'<1$.

Set $eta=-w r'$, $c=-w F''$. For counterflow,
$ F'=r^2 L'(z), quad eta=r(1-r L'(z)), quad c=2r eta L'(z)+r^2 (K/w)L''(z). $
AMTD gives $F'=r^2/2$, $eta=r(1-r/2)$ and $c=r eta$. Both $eta$ and $c$ are positive under either law. The AMTD relations follow by substituting $1+z/2$ for $L(z)$. In particular, the derivative of $F$ agrees at $z=0$, but the second derivative in counterflow retains the positive contribution to $c$ from $L''(0)$.

== From one stage to the train
Let $X_i=-w theta'_i$ and $Y_i=-w(w theta_i)''$, with $X_0=Y_0=0$. Differentiating the prefix duty $w theta_i=w theta_(i-1)+F_i D_i$ twice gives
#eq[$ X_i=(1-r_i)X_(i-1)+eta_i D_i, quad
Y_i=(1-r_i)Y_(i-1)+2eta_i X_(i-1)+c_i D_i. $]
Both are positive at every nonempty prefix. With $p_(n+1)=0$ we have $-w V''=sum_(i=1)^n (p_i-p_(i+1))Y_i$. This already proves sufficiency for nonincreasing prices.
#pagebreak()

= 5  Why the two price conditions differ

== The second stage in AMTD
Here $Y_1=r_1 X_1$ and $2eta_2=r_2 (2-r_2)$. Consequently
$ Y_2-Y_1=r_2 (2-r_2-r_1)X_1+r_2 eta_2 D_2>0. $
This proves sufficiency for any two positive prices. For $n>=3$, regroup the first terms as
$ -w V''=(p_1-p_3)Y_1+(p_2-p_3)(Y_2-Y_1)+sum_(i=3)^n (p_i-p_(i+1))Y_i. $
Table 3 makes every term nonnegative and the last strictly positive.

== Realizing every violation
Fix $w=v_i=1$, prescribe $0<r_i<1$, $D_i>0$, and set $K_i=r_i/(1-r_i)$, $H_i=theta_(i-1) (1)+D_i$ in succession. Both models realize these readings with $A_i=B_i=(1-r_i)D_i>0$. Hold equipment and hot inlets fixed when differentiating. Let $epsilon>0$ decrease to zero with length and prices fixed. Use $r_i=1/2$ and $D_i=epsilon^2$ for unspecified quantities.

#tag[AMTD, first price below the third.] If $p_1<p_3$, set $r_1=r_2=r_3=1-epsilon$, $D_1=1$. Then $(X_1,Y_1)$ tends to $(1/2,1/2)$, $(X_2,Y_2)$ tends to $(0,1/2)$ and every pair from stage three onward tends to zero. Thus $-V''(1)$ tends to $(p_1-p_3)/2<0$.

#tag[AMTD, a later increase.] If $p_j<p_(j+1)$ for $j>=2$, set $r_(j-1)=epsilon$, $D_(j-1)=1$, $r_j=r_(j+1)=1-epsilon$. We obtain $X_(j-1)=epsilon+O(epsilon^2)$, $Y_(j-1)=O(epsilon^2)$, $X_j=O(epsilon^2)$ and $Y_j=epsilon+O(epsilon^2)$. Every other $Y_i$ is $O(epsilon^2)$, so $-V''(1)=(p_j-p_(j+1))epsilon+O(epsilon^2)<0$ eventually.

#tag[Counterflow, any increase.] If $p_j<p_(j+1)$, take $r_j=r_(j+1)=1-epsilon$, $D_j=1$. At matched capacity rates $c_i=r_i eta_i+r_i^3/(6(1-r_i))$. Hence $Y_j=1/(6epsilon)+O(1)$, all $X_i$ remain bounded, and the next stage multiplies $Y_j$ by $epsilon$. All other $Y_i$ are bounded. Now $-V''(1)=(p_j-p_(j+1))/(6epsilon)+O(1)<0$ eventually.

Each case gives finite parameters with $V''(1)>0$. For two copies sharing total rate 2, symmetry gives $R'(1)=0$ and $R''(1)>0$. For instance, $v_i=H_i=1$, $K_i=9$ and $p=(1,1,2)$ give $V''(1)=0.25839$ in AMTD and $0.42849$ in counterflow.

#tag[An explicit departure from symmetry.] In this example the successive terminal differences are $1/10$, $1/100$ and $1/1000$ at $x=1$. For AMTD we obtain $V(1)=126/125$ and $V'(1)=10773/10000$ on both trains. Direct substitution gives
$ R(99/100)-R(1)=283562355080268/10972941045214373875>0. $
Both directions away from the symmetric split give higher value for sufficiently small transfers. In this example the defect remains after the score itself has been corrected. A separate curvature test is essential.

== Why the feasible set is an interval
AMTD requires $w>1/d_i$ and $w(1/v_i-2/K_i)<1$ at each stage. In counterflow $1/F>max(s,h)$ automatically. Since $X_i>0$, each prefix outlet decreases with flow. Requiring $H_(i+1)>theta_i$ can therefore only truncate the interval from below. Feasibility gives an open interval, possibly empty. Its product intersected with a fixed total is convex. Strict concavity makes a stationary point optimal and unique, whenever it exists. $square$
#pagebreak()

= 6  A 12% recovery gain with close terminal means

A bound on the error of AMTD as an approximation to LMTD for a given pair of temperature differences does not by itself bound the error in a flow allocation. To test the distinction, use unit prices throughout the rest of the recovery analysis. At a nominal branch rate $x_j$, take $v_i=K_i=x_j$ in every stage on that branch. Hold all hot inlets, hot rates and conductances fixed during the transfer.

#tab((0.7fr,0.65fr,1.6fr,1fr,1fr),
  [Branch],[Stages],[Hot inlets (K)],[Nominal],[Adjusted],
  [A],[16],[$24+2i$, $i=1,dots,16$],[1],[3/4],
  [B],[5],[$539661/3520$ throughout],[1/2],[3/4])
#cap[*Table 4.* The total cold rate is 1.5 kW/K. Each inlet temperature is measured above the common cold feed. The value in B enforces equality of the two published scores.]

At the nominal split, $r_i=1/2$ and $z_i=0$ on all stages. Substitution yields the same temperatures and first derivatives for both models, with
$ P_A=P_B=1618983/4096 " K", quad R_0=231156283/1802240 " kW", quad R' approx -79.559736 " K". $
Here and below $R'$ is taken in the direction of increasing A. Transfer 0.25 kW/K *from* A to B. Use $G=R_1/R_0-1$ for the gain over the nominal point and $1-R_0/R_1$ for the fraction missed relative to the adjusted duty.

#tab((1fr,auto,auto,auto,auto),
 [Model],[$R_1$ (kW)],[$G$],[Fraction missed],[$R'$ at end (K)],
 [AMTD],[144.047494],[12.308501%],[10.959545%],[−47.412108],
 [Counterflow],[143.864140],[12.165546%],[10.846064%],[−45.894321])
#cap[*Table 5.* The nominal duty is 128.260544 kW in both models. The endpoint certificate uses rational enclosures of the exponential and logarithm. Only the displayed values are rounded.]

== Every terminal difference along the transfer
Put $s=w/x_j$. Then $z=1/s-1$ stays in $[-1/3,1/3]$. The terminal ratios $B_i/A_i$ are $(1+z/2)/(1-z/2)$ and $e^z$, respectively. Both lie in $[5/7,7/5]$. For the *same pair* of terminal differences the arithmetic-to-logarithmic mean ratio is $y coth y$ with $y=abs(log(B_i/A_i))/2$. It increases for $y>0$, so its excess over one is bounded by $3 log(7/5)-1<0.009417$.

Since $L(z)>=1+z/2$, the counterflow $r$ is at most its AMTD value. On A, $B_i>=A_i$, $r<=8/13$, $A_1>=26 dot 5/13$ and $A_i>=(5/13)(2+A_(i-1))$. Induction gives $A_i>1.25$ K. On B, $A_i>=B_i$, $r<=1/2$ and $s r<=6/11$, giving $B_i>=(5 dot 153)/(11 dot 16)>4$ K.

#tag[Optimality.] If every stage must also satisfy $abs(z)<=1/3$, the endpoint is the smallest feasible A rate. Negative endpoint slopes and strict concavity give a unique constrained maximum. Removing this added restriction leaves a feasible improvement with a nonzero slope.

#tag[What the comparison isolates.] The local approximation and the near-optimality of several tested splits are discussed separately in \[1, pp. 38 and 44\]. The result here tests whether one property can imply the other. The increase in Table 5 occurs under both laws. At the nominal point the laws agree exactly, so the gain from redistribution cannot be attributed to a discrepancy between the two means there.
#pagebreak()

= 6.1  Interior optima with moderate approaches

The comparison in Table 5 ends at a ratio limit. We now remove that limit from the optimization problem. In each case below both heat transfer laws attain an interior maximum at fixed total flow. The ratio and absolute approach checks apply along the entire path to each optimum.

Let $x_A=1$, $x_B=b$ and, on each train $j$, set $v_i=x_j$ and $K_i=k_j x_j$. Let $t=w_A$ so $w_B=1+b-t$. Index stages from 1 in cold flow order and put $H_i^+=19+max(0,i-4)$. In each row all B inlets equal $h=(P_A/(P_B (1 " K"))) dot 1 " K"$, where the denominator is the nominal B score with every B inlet at 1 K above the feed. Linearity gives exact equality of scores.

#tab((1fr,0.73fr,0.84fr,0.84fr,1.39fr,1.35fr,1fr),
 [Stages],[$b$],[$k_A$],[$k_B$],[A inlets (K)],[$h$ (K)],[$t_0$],
 [16 + 5],[$2/7$],[$5/8$],[$5/8$],[$(5 H_i^+)/4$],[123.0621],[0.653],
 [25 + 5],[$1/2$],[$1/3$],[$2/3$],[$6+i$],[78.3909],[0.500],
 [24 + 6],[$2/7$],[$23/50$],[$4/7$],[$H_i^+$],[124.8706],[0.573])
#cap[*Table 6a.* Fixed inputs. Use the score ratio for the exact value of $h$. The first row differs from Table 4. Rates and conductances are in kW/K. The left test point $t_0$ only brackets a root.]

#tab((1fr,1fr,1fr,1fr,1.19fr,1.15fr,0.9fr),
 [Stages],[$R_0$ (kW)],[$t_"AMTD"$],[$t_"exact"$],[AMTD gain],[Exact gain],[Gap (K)],
 [16 + 5],[68.8034],[0.65534],[0.66668],[10.4544%],[10.1439%],[>1.089],
 [25 + 5],[64.1453],[0.50602],[0.52115],[10.6150%],[10.3128%],[>1.250],
 [24 + 6],[70.1330],[0.57818],[0.58952],[14.4733%],[14.1230%],[>1.032])
#cap[*Table 6b.* Each law is evaluated at its own optimum. Gaps are lower bounds on both terminal differences over $[t_0,1]$ under both laws. In the middle row all thirty conductances equal 1/3 kW/K.]

For each row $R'(1)<0$ and $R'(t_0)>0$ for both laws. By Theorem 3 this identifies a unique global maximum in $(t_0,1)$. In all three cases the terminal ratio in either order stays below $sqrt(2)$. The arithmetic mean of each pair exceeds its logarithmic mean by less than 1% in relative terms. Section E.1 gives the sign and gap tests.

== The equal-score split is unique

At the *current* split form the unweighted terms $a_i$ of Section 1. Induction gives $0<a_i<2theta_i$. Put $eta_n=1$, $eta_i=1-r_(i+1)eta_(i+1)$, so $0<eta_i<=1$. Differentiating in the train’s own cold rate and collecting terms gives
$ P'=sum_i eta_i [r'_i (theta_i+theta_(i-1)-a_(i-1))+r_i (theta'_i+theta'_(i-1))]<0. $
The fractions decrease strictly and the upstream temperatures do not increase. Thus $P_A-P_B$ decreases strictly with $t$. An ideal scalar controller with $dot(t)=gamma(P_A-P_B)$ and $gamma>0$ converges to the unique zero at $t=1$ from either side. This calculation assumes instantaneous steady-state measurements.

#pagebreak()

= 6.2  How far to follow a model optimum

Even a correctly optimized AMTD split can reduce counterflow duty. Take nominal cold rates and all hot rates equal to 1, with all conductances 7 in kW/K. Three hot inlets on A are 12, 24 and 108 K above the feed, and the single inlet on B is at $2433/16$ K. The scores are equal at $119217/1024$ K. For rates $(1-q,1+q)$ both models give $R_0=7371/32$ kW and $R'(0)=1029/256$ K.

AMTD is maximized at $q approx 0.03643745$. The predicted gain there is 317 ppm, but the exact change is *−291 ppm*. Counterflow is maximized at $q approx 0.01242863$ with a gain of *108 ppm*. Each terminal difference exceeds 1.25 K and the two means agree to within 0.61% throughout. The discrepancy is small in absolute terms and decisive for the sign.

#image("fig/step.png",width:100%)
#cap[*Figure 2.* (a) Gains relative to nominal duty. The open circle uses the full-domain guarantee for $k=7$, giving 106.59 ppm. (b) Fractions for a single move from matched nominal capacity rates. A tighter band $delta=1/3$ allows a larger step where it restricts the proposal.]

#claim[Transfer guarantee.] Let $X$ be the nominal split with $v_i=x_j$ on each train $j$. Allow different conductances $K_i/x_j<=k$. For any feasible AMTD proposal $Y$ set $X_alpha=(1-alpha)X+alpha Y$. Write $R_"A",R_"L"$ for arithmetic and exact counterflow recovery. Appendix E gives the largest uniform fraction $alpha_*$ for which
#eq[$ R_"L" (X_alpha)-R_0>=alpha [R_"A" (Y)-R_0] quad "for all" quad 0<=alpha<=alpha_*. $]
The fraction depends on $k$ and any bound $delta<=2$ on $abs(K_i (1/Y_j-1/x_j))$. Use 2 if only physical feasibility is imposed. For $k=1$ in that case, $alpha_*=3-6/e approx 0.792723$.

If $Y$ is an interior AMTD optimum with positive gain, the ratio of the best counterflow increment to the AMTD increment lies strictly between $alpha_*$ and 1. Both limits are sharp. This result permits any number of stages. It does not require the published scores to be equal. Section E.7 gives an unequal-capacity example in which even the direction fails.

#pagebreak()

= 7  A sharp threshold for a bound on recovery

Consider a finite network of at least two trains, each with at least one exchanger. The nominal cold rate $x>0$ can differ by train. Within a train, all hot rates are $x$ and all conductances are $k x$, for a common fixed $k>0$ across trains. The nominal published scores are equal. Retain strict feasibility and the same total rate. Require every stage along the straight transfer to satisfy
$ 1/c<=B_i/A_i<=c, quad 1<c<=sqrt(2). $
There is no common upper bound on train lengths or hot inlet temperatures and no fixed positive lower bound on absolute terminal differences.

#claim[Theorem 4.] In each law let $delta$ be the number in Table 7. The supremum over these networks and transfers satisfies
#eq[$ sup G = cases(delta/(k-delta) & "if" k>delta, +infinity & "if" 0<k<=delta). $]
In the second regime the gain remains unbounded even when the endpoint must be the attained optimum under the physical conditions and total-rate constraint alone.

#tab((1fr,auto,auto,auto),
  [Stage law],[$B_i/A_i$],[$delta$],[$f=lim_(s->infinity) F(s)$],
  [AMTD],[$(2+z)/(2-z)$],[$2(c-1)/(c+1)$],[$2k/(2+k)$],
  [Counterflow],[$e^z$],[$log c$],[$1-e^(-k)$])
#cap[*Table 7.* Here $s=w/x$, $z=k(1/s-1)$, and the dimensionless $F(s)=s r(s)$ is normalized by the nominal branch rate. Both laws have $r(1)=k/(1+k)$. The limit $f$ is used for $k<=delta$ only.]

== Upper bound
The ratio restriction is equivalent to $abs(z)<=delta$. Thus $s>=k/(k+delta)$ and, if $k>delta$, $s<=b=k/(k-delta)$. A reducing train loses duty. Indeed, the prefix marginal $m_i=(w theta_i)'$ satisfies
$ m_i=(1-r_i)m_(i-1)+r_i theta_(i-1)+F'_i D_i>0 $
with $m_0=0$. An increasing train has a lower final temperature by Section 4, hence its duty increases by a factor at most $b$. Summing yields $G<=b-1$ even without equal nominal scores.

== A family approaching the bound
For $j$ identical stages at hot inlet 1 define $T_j (s)=1-(1-r(s))^j$, the final cold temperature. Let $C_j$ be half the nominal published score. With $rho=k/(1+k)$ the local half-term obeys $u_i=rho [(T_i (1)+T_(i-1) (1))/2-u_(i-1)]$, $u_0=0$. The input tends to one and $rho<1$, so $u_i$ and its running average $C_j/j$ tend to $M=rho/(1+rho)=k/(1+2k)$.

Fix $t$ strictly between $k/(k+delta)$ and 1. Reduce A from 1 to $t$. Increase B from $(1-t)/(b-1)$ to $b$ times this value. Use $N^2$ stages in A at inlet 1 and $N$ in B at inlet $H_N=C_(N^2)/C_N tilde.op N$. The score equality is exact by linearity. For fixed $s$, $T_N (s)$ tends to 1. B dominates both duties, so their ratio tends to $b$. Every finite train heats strictly throughout. $square$
#pagebreak()

= 8  Unbounded gains at actual interior optima
We prove the second part of Theorem 4. Fix $0<k<=delta$. The allowed relative rates include $s>=1/2$, since $abs(k(1/s-1))<=k$ there. For any integer $N>=2$ choose the following two trains, with all hot inlets constant within each train.

#tab((1fr,1.1fr,1fr,1.55fr,1.15fr),
 [Branch],[Nominal rate],[Stages],[Inlet level],[Final rate],
 [A],[1],[$N^3$],[1],[$1-alpha$],
 [B],[$N^(-2)$],[$N$],[$H_N=C_(N^3)/C_N$],[$N^(-2)+alpha$])
#cap[*Table 8.* Transfer $0<alpha<1/2$ from A to B. Units are set by the initial A rate and inlet level. The hot capacity rates, conductances and hot inlet temperatures remain fixed during the transfer.]

The published scores coincide by construction and $H_N/N^2->1$. Both laws have the same temperatures and first derivatives at the nominal rates. The transfer path satisfies the terminal-ratio condition. The hot inlets remain strictly above every upstream cold temperature because $0<r(s)<1$.

== Temperature and marginal expansions
For unit hot inlet the derivative with respect to the train’s own dimensional rate is
$ m_j (s)=(s T_j (s))'=1-(1-r)^j+j(1-r)^(j-1)(F'-r). $
Use $F(s)=k/(k+L(z))$ for counterflow, replacing $L(z)$ by $1+z/2$ for AMTD. Both functions are smooth in $1/s$ near zero. With $f$ from Table 7, $r=f/s+O(s^(-2))$ and $F'=O(s^(-2))$. For fixed positive $alpha$,
$ T_N (1+alpha N^2)=f/(alpha N)+O(N^(-2)), quad
m_N (1+alpha N^2)=f^2/(2alpha^2 N^2)+O(N^(-3)). $
The terms linear in $r$ cancel in the marginal. The quadratic term is $binom(N,2) r^2$, while $N(1-r)^(N-1)F'=O(N^(-3))$. The remaining powers are controlled by $N r=O(N^(-1))$. These estimates are uniform on compact positive intervals of $alpha$.

== Existence and growth of the optimum
The derivative with respect to the transfer therefore satisfies
$ (dif R)/(dif alpha)=H_N m_N (1+alpha N^2)-m_(N^3) (1-alpha) -> f^2/(2alpha^2)-1. $
On any closed interval inside $(0,1/2)$, $r(1-alpha)$ is bounded away from zero, so $m_(N^3) (1-alpha)->1$ uniformly. The limiting zero lies strictly between 0 and $1/2$ since $k<=log sqrt(2)$ in both cases. Two fixed interior transfers bracketing $f/sqrt(2)$ eventually have derivatives of opposite signs. Strict concavity supplies a unique optimum on the physical interval and $alpha_"opt"->f/sqrt(2)$. Consequently
#eq[$ R_0->2, quad R_"opt"/N->f, quad G_"opt"/N->f/2>0, quad R_0/R_"opt"->0. $]
When $k<=2(c-1)/(c+1)$ the same networks work for both laws. Their maximizing transfers can differ. The limits allow small absolute approaches and large inlet and flow ratios. Table 4 provides a separate test with bounded inputs. $square$
#pagebreak()
= 9  What a length limit guarantees under AMTD

Consider any finite number of independent trains with positive finite equipment parameters, unit prices and at most $n$ stages each. Retain strict feasibility, fixed total flow and equal nominal scores. Drop the restrictions on nominal capacity rates and terminal ratios. Let $G_n^"all"$ be the supremum of $G$ over networks and feasible redistributions. For $G_n^"opt"$ require the redistribution to attain a maximum in the open physical domain.

#claim[Sharp bounds.] For $n<=2$ both suprema are zero. For every finite $n>=3$, Appendix D proves $0<G_n^"opt"<G_n^"all"$. At three stages per train the exact suprema are
#eq[$ G_3^"all" = 0.03752296156549 dots, quad G_3^"opt" = 0.03219432711614 dots $]
In each case a pair of three-stage trains approaches the constant. Neither limit is attained by finite equipment with strictly positive approaches. The first optimization allows a network whose best value is approached at an excluded endpoint. In the second, every example must have an actual maximum. Appendix C exploits the resulting equality of final marginals.

== Calculating the exact bound for any finite length

For a changing train write $c=P/2$ for the common nominal half-score, $Delta$ for the absolute flow change, $g=abs(V_1-V_0)/(c Delta)$ and $C=V_0/(c Delta)$. A gain above $a>=0$ requires a receiver and donor with
$ g_R-a C_R>g_D+a C_D. $
Otherwise multiply the opposite inequality by each paired rate times $c$ and sum. This counts the initial duty of every changing train exactly once. Conversely the two flow scales and the hot inlets can be chosen to realize any strict violation.

For $n>=3$, Appendix B reduces $G_n^"all"$ to the unique positive crossing of the two envelopes. It proves that the limiting donor has $n$ strong stages. The receiver starts with a weak stage followed by an even number of strong stages. The first cap permitting a doubling of duty is 25, or 36 when the next split must attain an interior maximum. For 9 to 39 stages overall, the attained-optimum supremum equals the cap bound for three fewer stages. At 39, only a 36 + 3 split can double duty. These extremes allow tiny approaches and large inlet temperatures.

#tab((1.74fr,0.61fr,0.61fr,0.61fr,0.61fr,0.61fr,0.64fr,0.7fr),
  [Target gain],[1%],[5%],[10%],[25%],[50%],[75%],[100%],
  [Feasible change],[4],[6],[7],[10],[14],[20],[28],
  [Attained optimum],[4],[6],[7],[11],[17],[26],[39],
  [Optimal case D + R],[3 + 1],[4 + 2],[5 + 2],[9 + 2],[14 + 3],[23 + 3],[36 + 3])
#cap[*Table 9.* Minimum total exchanger count for a gain strictly above each target. The last row gives one attaining network size, listing donor and receiver lengths. All counts are over the full class of fixed equipment.]

== Growth with the number of stages

Let $sigma=max_(u>0)(1-e^(-u))^2/u$ and $kappa=3-2sqrt(2)$. For $n>=2$, Appendix A proves
$ G_n^"all" <= (sqrt(4+18sigma n)-2)/9, quad
 G_n^"opt" <= (1-2/n)(32(kappa n+1)/27)^(1/3). $
The leading terms, approximately $0.300837 sqrt(n)$ and $0.588046 n^(1/3)$, are sharp. The second bound also holds with extra inequalities if each receiver’s final marginal is at most every donor’s. Active flow or temperature constraints alone give no such guarantee.

#pagebreak()

= 10  What temperature measurements identify

== The value of one more hot outlet
Consider exact counterflow with unknown fixed $v,K$. For a single stage we observe its cold inlet $t$, cold outlet $u$ and hot inlet $H$, so $r=(u-t)/(H-t)$ is known. At branch rate $w$, put $F=w r$, $beta=-log(1-r)$ and $h=1/v$. All compatible finite positive equipment is given by
$ z<beta, quad h=(1-(1-r)e^z)/F, quad K=(F z)/((1-r)(e^z-1)), $
using the continuous value at zero. Indeed, $B/D=(1-r)e^z$ ranges over $(0,1)$. Thus $F'=r^2 L'(z)$ ranges over the open interval $(0,phi(r))$, where $phi(r)=r+(1-r)log(1-r)$. A hot outlet fixes $B$ and hence $z$.

For unit prices the final marginal follows by propagating $m_i=(1-r_i)m_(i-1)+r_i theta_(i-1)+F'_i D_i$. Each unobserved stage independently contributes an interval of width $D_i phi(r_i) product_(j>i) (1-r_j)$. For a fixed pair of trains and equal sensor costs, measuring the largest widths minimizes the remaining interval length.

#tab((1fr,auto,auto,auto),
  [Extra hot outlets in Table 1],[Lower limit (K)],[Upper limit (K)],[Direction],
  [None],[−6.342641],[12.068529],[Unknown],
  [Only B, reading 50],[−3.500000],[−0.431472],[Toward B],
  [Only A, readings 8, 14, 19],[−3.842641],[11.500000],[Unknown],
  [All four],[−1],[−1],[Toward B])
#cap[*Table 10.* Limits of $V'_A-V'_B$ for the finite-capacity readings, rounded to nearest. Unknown equipment varies independently. A sign gives a local direction only.]

Indeed, for $q=(1-log 2)/2$ the three widths in A are $4q,6q,10q$ with baseline 9. Measuring B fixes its marginal at 12.5. Then $9+20q-12.5<0$ certifies the direction.

== Two known rates give an exact compatibility test
#claim[Theorem 5.] Let $w_1!=w_2$ be positive, $alpha=w_1/w_2$, and $H-t>0$ at both readings. Hold $v,K$ fixed. For $0<r_1<1$ the second reading $r_2$ must lie strictly between $min(1,alpha r_1)$ and $1-(1-r_1)^alpha$. Every interior value determines a unique finite positive pair $(v,K)$.

#tag[Proof.] On the first-reading curve, $K$ increases from $w_1 beta_1$ to infinity as $z_1$ decreases. Write $z_j=K(1/w_j-h)$, $U_j=1/F_j=h+L(z_j)/K$. Holding $U_1$ fixed gives
$ (dif U_2)/(dif K)=(1-L'(z_2))/K^2 [cal(R)(z_1)-cal(R)(z_2)], quad cal(R)(z)=(integral_0^1 (1-t)e^(-t z) dif t)^(-1). $
Here $cal(R)=(L-z L')/(1-L')$ is strictly increasing. The sign is fixed by $z_1-z_2=K(1/w_1-1/w_2)$. At the small-$K$ end, $h->0$. At the other, $h->1/F_1$ and $0<U_2-max(1/w_2,h)=abs(z_2)/(K(e^(abs(z_2))-1))<=1/K$ by continuity at zero. The limits of $1/(w_2 U_2)$ are exactly the two stated values. $square$

#tag[Conditioning.] At $w_1=1$, $r_1=1/2$ and $w_2=2$, the second ratio must lie between $0.25$ and $1-1/sqrt(2)$. A reading of 0.30 is incompatible. If only the ratio of the two rates is known, only $v/w_1$ and $K/w_1$ are identified. Even with both absolute rates, near-coincident readings can make the inference sensitive to noise.
#pagebreak()

= 11  Implications and verification

#tag[Implications for operation.] With fixed AMTD equipment, replacing the previous local term by the running unweighted derivative restores the marginal and removes the length-dependent bias. Positive prices alone do not ensure that a stationary point maximizes recovery. Table 3 gives the test that works for every train, while Table 10 shows that the most informative sensor in counterflow can be on the shorter branch.

#tag[What earlier evidence establishes.] Earlier work on preheating and active constraints \[4, 5\] studies particular networks and control strategies. Aaltvedt’s four-plus-one comparison \[3\] involves a different mean approximation. A related calculation for membrane contactors \[6\] propagates a local term in concentration coordinates. Split discrepancies in such comparisons alone cannot decide the AMTD identity. The direct test uses one heat transfer law for both the score and the optimized objective.

== Reproducibility
#tab((0.88fr,1.56fr),
 [Companion material],[Scope of verification],
 [Original Lean package, 40 declarations],[AMTD derivative, original five-exchanger example, bias and sharpness, selected curvature and counterflow statements],
 [ThreePlusOne, 15 declarations],[Four-exchanger test, optimum bracket, strict reversal interval and sign check at 0.97],
 [AMTD price proofs, 56 theorems],[Universal strict concavity criterion, optimality and physical examples for every price violation],
 [AMTD gain proofs, 104 theorems],[General bounds in Section 9 and finite-length refinements in Appendix A],
 [Three stages, 98 theorems],[Exact supremum for arbitrary feasible splits, strict two-train constructions and full range of nonnegative gains],
 [Model transfer, 156 theorems],[Sharp uniform step, weighted network guarantee and two-unit sharpness without equal initial scores],
 [Independent computation],[Matrix solves, polynomial signs, endpoint enclosures and sensor placement])
#cap[*Table 11.* Lean 4.19.0 and Mathlib v4.19.0. Verification logs distinguish original dependencies from new results. Rebuilds audit declarations for nonstandard axioms.]

Separate checks cover the historical formulas, counterflow price classification, Theorems 4 and 5, the general length reduction, Appendix C, Appendix D and the equal-score sharpness arguments in Appendix E. The calculations are model predictions. They do not address interacting hot feeds, noisy sensors, varying conductances, dynamics or measured plant savings.

== References
#set text(size:10.1pt)
#set par(leading:0.48em,spacing:0.62em,justify:false)
\[1\] J. Jäschke, S. Skogestad. #link("https://skoge.folk.ntnu.no/publications/2014/jaschke-hen-paper-cce-morari-issue/impress.pdf#page=13")[Optimal operation of heat exchanger networks with stream split: Only temperature measurements are required]. _Computers & Chemical Engineering_ 70 (2014) 35–49. #doi("10.1016/j.compchemeng.2014.03.020")

\[2\] J. Jäschke, S. Skogestad. Parallel heat exchanger control. #link("https://patentimages.storage.googleapis.com/e4/5c/34/b1c221b466d6c7/WO2013164472A1.pdf#page=16")[WO 2013/164472 A1], 7 November 2013, p. 15.

\[3\] S. Aaltvedt. #link("https://skoge.folk.ntnu.no/diplom/diplom13/aaltvedt/masteroppgave_merged_1.pdf#page=41")[Optimal Operation of Parallel Heat Exchanger Networks]. MSc thesis, NTNU, 2013, Table 7.3 and #link("https://skoge.folk.ntnu.no/diplom/diplom13/aaltvedt/Matlab_scripts/Steady_state/Steady_state%2041_fmincon/HEN_Constraints_41_DJT.m")[accompanying code], lines 75–80 and 119.

\[4\] J. Jäschke, S. Skogestad. #link("https://skoge.folk.ntnu.no/publications/2014/jaschke-escape24-crudeoil-preheat/full_paper160.pdf")[A self-optimizing strategy for optimal operation of a preheating train for a crude oil unit]. _Computer Aided Chemical Engineering_ 33 (2014) 607–612. #doi("10.1016/B978-0-444-63456-6.50102-2")

\[5\] L. F. Bernardino, D. Krishnamoorthy, S. Skogestad. Optimal operation of heat exchanger networks with changing active constraint regions. _Computer Aided Chemical Engineering_ 49 (2022) 421–426. #doi("10.1016/B978-0-323-85159-6.50070-1")

\[6\] D. Pakšiová. #link("https://www.uiam.sk/assets/fileAccess.php?id=1597&type=1#page=43")[Optimal Control of Processes in Chemical Technology]. Diploma thesis, Slovak University of Technology in Bratislava, 2015, equations (5.13)–(5.17), Table 5.6 and code.
