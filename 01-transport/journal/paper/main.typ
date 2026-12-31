#let title = "A deterministic approximation below four thirds for pure fixed-charge transportation with source fees"
#set document(title:title,keywords:("fixed-charge transportation","approximation algorithms","hypergraph matching","derandomization"))
#let ink=rgb("#162638")
#let sea=rgb("#0d625b")
#let hair=rgb("#becfce")
#let sans="Arial"
#let lab(body)=text(font:sans,size:8pt,tracking:.45pt,weight:"bold",fill:sea,body)
#set page(paper:"a4",margin:(left:25mm,right:25mm,top:23mm,bottom:23mm),
 header:context if counter(page).get().first()>1 [#lab[PURE FIXED-CHARGE TRANSPORTATION #h(1fr) DETERMINISTIC APPROXIMATION]#line(length:100%,stroke:.45pt+hair)],
 footer:context [#line(length:100%,stroke:.45pt+hair)#lab[RESEARCH MANUSCRIPT   /   PFCT-S #h(1fr) #counter(page).display("1")]])
#set text(font:"Libertinus Serif",size:11.7pt,fill:ink,lang:"en")
#set par(justify:true,leading:.72em,spacing:.96em)
#set math.equation(numbering:"(1)")
#show heading.where(level:1): it=>block(above:15pt,below:9pt,sticky:true)[#text(weight:"bold",size:17pt,fill:ink)[#it.body]]
#show heading.where(level:2): it=>block(above:11pt,below:6pt,sticky:true)[#text(weight:"bold",size:13pt,fill:sea)[#it.body]]
#show link:set text(fill:sea)
#let th(s)=text(weight:"bold",fill:sea,s)
#let panel(body)=block(width:100%,above:8pt,below:8pt,inset:8pt,fill:rgb("#f0f6f5"),stroke:(left:1.4pt+sea),body)
#let pg()=pagebreak(weak:true)
#let opt=math.op("OPT")
#let rowtable(..args)=block(breakable:false,width:100%,above:8pt,below:8pt)[#set text(size:10.5pt)
#set par(justify:false,leading:.5em)
#table(stroke:(x,y)=>(top:if y==0 {.55pt+sea} else {.35pt+hair},bottom:.35pt+hair), inset:5pt,fill:(x,y)=>if y==0 {rgb("#eef5f4")},..args)]

#lab[APPROXIMATION ALGORITHMS   /   RESEARCH MANUSCRIPT]
#v(10pt)
#block[#set par(justify:false,leading:.32em)
#text(size:21pt,weight:"bold")[#title]]
#v(3pt)
#th[Abstract.] In pure fixed-charge transportation, a source pays once for each destination it serves. Liang et al. give a factor of two and ask whether it can be improved. We give a deterministic $(4/3-10^(-7))$-approximation on complete bipartite graphs with exact margins and arbitrary nonnegative source fees. We compare three families of small reservations at the same residual demands. When a four-cell reference tree costs more than three times the root price, a negative mixed profit covers the excess. In rounding, we allow a projected pair to cancel a cheaper reservation and price the cancellation by a column quantile. The resulting bound on the expected charge is quadratic in the insertion rate. Preserving a short list of signed statistics then suffices to recover both a feasible shipment and its fixed charges. The algorithm has strongly polynomial arithmetic complexity with very large absolute constants.

= 1  Problem and result
Let $n,m>=1$. Supplies $a_i$ and demands $b_j$ are positive rational numbers with equal total. For every source $i$ and destination $j$ we may send any nonnegative amount $x_(i j)$. Given nonnegative rational fees $f_i$, our problem (PFCT-S) is
$ O=min_(x>=0) sum_i f_i abs({j:x_(i j)>0}) quad "subject to" quad
  sum_j x_(i j)=a_i, quad sum_i x_(i j)=b_j . $ <model>
Shipments can split. There are no per-unit costs, arc bounds or minimum lots. A feasible table exists by sequential filling. The finite set of possible supports ensures attainment.

#panel[#th[Theorem 1.] A deterministic algorithm returns a feasible table for @model at cost at most
$ (4/3-10^(-7)) O . $
The number of arithmetic operations and comparisons is bounded by a polynomial in $n+m$ alone. Intermediate rational bit lengths and total bit cost are polynomial in the input length.]

Earlier project preprints approached four thirds from above [2, 3] and obtained a first strict gain of $2^(-166)$ within this series [4]. We give the stronger guarantee of [12] with all its prerequisites in one argument. Four thirds is a reference point in this analysis. No matching hardness bound is known to us.

A row that uses one more column pays its entire fee even for an arbitrarily small shipment. Our algorithm first commits selected rows to short plans. For the other rows it controls how often a common sweep must cross a column boundary. The final table meets both margins exactly.

#text(size:9.7pt)[*Keywords.* Fixed charges, transportation, hypergraph matching, deterministic rounding.]

#pg()
= 1.1  Earlier results and scope

Liang, Li, Chen and Xu [1] give a factor of two for PFCT-S. Their Discussion asks whether factors below two are possible for PFCT-S and FCT-U. Theorem 1 answers the PFCT-S part. In FCT-U the fixed charge is uniform and linear costs are allowed. The proof here uses free reassignment of shipments between destinations. A linear cost on an arc can invalidate this operation. The sorted sweep also appears in the earlier version by Chen, Li and Liang [9, §4].

#rowtable(columns:(1.05fr,1fr,1.52fr),
[*Setting*],[*Result*],[*Distinction from @model*],
[PFCT-S \[1\]],[Factor 2],[Same fee rule and balance],
[PFCT-U \[1\]],[$6/5+epsilon$],[All source fees equal],
[PFCT \[1\]],[Parameterized scheme],[Number of sources is a parameter],
[Surplus PFCT-S \[1\]],[$2+epsilon$],[More supply than demand],
[Zhu et al. \[10\]],[Constant factors],[Few destinations])
The $6/5+epsilon$ bound on uniform charges is stronger on that subclass. The number of sources and destinations in @model can both grow. We also impose no tolerance on destination totals. In particular, the bicriteria bound for FCT in [1] has a different feasibility requirement.

Uniform positive fees reduce the objective to support size after a common rescaling. Liang et al. [1] give hardness for this case. Wang [11, Corollary 6.2] proves a constant multiplicative hardness gap for minimum support even with two marginals, one uniform. The fixed charge jumps at zero, outside the continuous concave-cost assumptions of the approximation schemes in [11]. These hardness results do not locate a threshold at four thirds.

== Relation to project preprints
#rowtable(columns:(.53fr,.85fr,2.12fr),
[*Record*],[*Factor*],[*Role in this argument*],
[\[2\], S3 \[3\]],[$4/3+epsilon$],[Reservations, then a common block history, a bounded quota grid and signed recovery],
[S4.1 \[4\]],[$4/3-2^(-166)$],[Protected projections and a third comparison with small trees],
[S5 \[12\]],[$4/3-10^(-7)$],[Quantile prices, delayed cancellations and credit for the fourth cell])
These records belong to the same project. The present manuscript consolidates their argument for the last bound. All transport-specific lemmas are proved here. In particular neither the earlier solver nor its polynomial degree is inherited by Theorem 1.
== Two uses of a price
A row fee is paid on each positive shipment. A tier price is an upper bound on such a fee. The first positive shipment in a row is unavoidable and is always charged at its true fee. The analysis uses tier prices to pay only for additional cells and to compare the saving from each reservation with the cost of releasing it. The algorithm chooses among candidates by their actual fees throughout.

#pg()
= 1.2  How the proof works
The main difficulty is that choosing a few attractive cells changes the amounts available to every later row. We sort fees into tiers and treat several consecutive tiers as a block. All candidates enter the block with the same actual column balances. We compare them against a single optimal table, even when it used different columns before the block.

#th[Three ways of saving a fee.] A pair reserves a row and one column. A mixed plan allows a second row or a second column. A tree can tie together as many as five vertices. In each family we subtract a fee for extra cells and credit the columns kept out of the sweep until their deadlines. The tree comparison recovers slack precisely where the first two comparisons can leave a four-thirds estimate tight. Sections 2–6 establish these comparisons without requiring the reference and algorithm to agree on a prefix.

#th[Why allow a cancellation?] A small fractional mixed plan can leave too little chance to insert its projected pair on two vacant endpoints. We let the copy displace a main plan on its column, subject to a price threshold. We charge the first tier price of the displaced plan per unit of mass. This covers lost profit and a sufficient quota adjustment. Sections 7–9 bound the aggregate charge.

#th[Why localize the distribution?] Marginal guarantees for fractional hypergraph matching have a long history [6, 13, 14]. In particular the factor $1/(k-1)$ has precedents in the absence of the projective-plane obstruction [6, 13]. A guarantee for one objective alone does not specify how to compute joint cancellation probabilities or preserve several signed statistics during deterministic fixing. Section 10 gives a bounded-depth construction for those purposes. The original row–column partition need not meet the one-vertex condition of [14, Theorem 2].

#th[Back to the table.] At one minimizing cut per tier we preserve a statistic combining the value and a slope. Section 11 converts these statistics into bounds for all cuts, then into the number of positive cells. Section 12 compares completed block candidates and averages over price boundaries. Section 13 gives the rational computation and bit bounds. Section 14 isolates the contribution of each estimate.

== Data used by the algorithm
#rowtable(columns:(.8fr,1.2fr,1.4fr),
[*Stage*],[*Reads*],[*Produces*],
[Pack],[Entry balances, prices, quota guess],[One vector per family],
[Prepare],[Vector and choice of marks],[Sparse weights, thresholds],
[Round],[Weights and fixed order],[Local laws, paid losses],
[Fix],[Adjusted cuts and local laws],[A single matching],
[Ship],[Entry balances and matching],[Table and new balances])
The reference table is absent from every stage. Algorithm 1 in Section 12 specifies the loops, exceptional branches and choice of candidate.

#pg()
= 2  Comparing plans at a common entrance
Use $H=2^29$, $rho=1+1/H$, $K=H^2$, $W=rho^(2K)$. Order rows by decreasing fee, fixing ties. Defer free rows. Starting at the highest remaining positive fee $q$, take all remaining rows with $rho f_i>=q$ as a tier, assigning each the price $U_i=q$. Repeat. Section 12 groups consecutive tiers so that every block has at most $K$ tiers and its head price satisfies $u<=W f_i$ on every member.
Here $H$ is an integer accuracy constant. All-free instances cost zero and can be filled by a sweep. Otherwise positive tiers are nonempty and free rows wait until the end. Their total supply will then equal the remaining demand.

For one block of $n_B$ rows write $u=u_0>dots>u_(L-1)>0$, $u_L=0$, $Delta_t=u_t-u_(t+1)$ for prices and differences. Set $U=sum U_i$, $F=sum f_i$ over its rows. For analysis fix one optimal reference table for all shifts. Its support may have cycles. A contact is a positive cell. In the fixed order row $i$ has $v_i$ contacts, of which $d_i$ are in columns used earlier. Put
$ V=sum U_i v_i, quad D=sum U_i d_i, quad F<=U<=V. $
At block entry the previous $b$ rows have been served, leaving actual balances $0<=c_j<=b_j$. We maintain the invariant that at most $b$ columns are partial, meaning $0<c_j<b_j$. The actual balances obey $sum_j (b_j-c_j)=sum_(i<=b)a_i$ since the rows are served exactly. The previous reference rows have $e_b$ cells in $s_b$ columns. Put $E=u e_b$. In the whole reference prefix through tier $t$, count touched columns with positive entry balance as $s_t^*$ and exhausted ones as $l_t$. Each previous column contributes $u$ and each new one its first price. Subtract exhausted columns at the tiers where counted. This gives
$ L_0=sum_t Delta_t l_t, quad Q_* =sum_t Delta_t s_t^*=u s_b+V-D-L_0 . $ <count>
Set $B_0=b u+L_0<=E+L_0$. The history and the reference can touch different columns.

== The baseline sweep
Include the sweep of cost $G$ through columns sorted once in decreasing balance order. Sweep rows in order, sending the smaller remaining margin, advancing both indices on equality. At these same balances compare candidates from three separate families. Keep the cheapest actual shipment and pass only its balances to the next block. Only the analysis uses the reference. Writing $C_B$ for the chosen cost, our block target with $Gamma=2^(-23)$ is
$ C_B<=(4/3-Gamma)V+2E+G/H. $ <block>
The first cells of the block cost exactly $F$. Every further positive cell in a row corresponds to exhausting one column strictly inside that row. An equality of the two remaining margins causes no such crossing. If $N_t$ counts these crossings through tier $t$, the extra cost is at most $sum_t Delta_t N_t$. A crossing in tier $j$ is counted for precisely $t>=j$ and thus pays $u_j$. This telescoping rule will also price the final sweep after preallocation.

= 3  Credit from discarded profits
A fresh row has $d_i=0$. Use the following temporary reservations from [3, 4]. Contacts on each column are ordered by row. A deadline is the tier of a specified contact, with sentinel $L$ when missing or beyond this block. Profit is the first price less the sum of deadline prices.

+ *Pairs.* Reserve each fresh one-cell row and its column until the next contact.
+ *Mixed.* For the same start also include the next contact if in this block and in a one-cell row. Expire at the first subsequent contact. Include every fresh two-cell row on its two columns, with separate deadlines at their respective next contacts.

Within each family the reservations are disjoint on both sides. Every start owns only newly touched columns. A one-cell extension belongs to a unique start and cannot start on its own. Omit a start using a missing column ($c_j<b_j$) and drop nonpositive profits. Write $A,X$ for the resulting pair and mixed profits, and $Y=A+X$. A mixed plan on one column can project to the original pair at its original deadline when profitable. This option may be identical to the main. Projections have total profit $A$, since extending a one-cell start can only delay its deadline. Zero-profit projections are ignored.

Let $g_i$ count temporary starts and $h_i$ count deadlines charged to row $i$ in the two families combined, including same-tier events. Define
$ r_i=g_i-h_i-3+v_i+3d_i, quad R=sum_i U_i r_i. $
For fresh rows $g_i=(3-v_i)_+$ and $h_i=0$. Otherwise $g_i=0$, $h_i<=2d_i$. When $v_i=d_i=1$, a pair deadline here means the mixed reservation extends through this row, so at most one deadline is paid. For the remaining repeats $v_i+d_i>=3$. Thus $r_i>=0$.

#panel[Let $T$ be the sum of absolute values of strictly negative temporary profits, before omitting any missing starts. Then
$ Y>=3U-V-3D+R+T-2B_0. $ <ledger>]

Indeed the temporary sum is $sum_i U_i (g_i-h_i)$. Clip at zero first, gaining exactly $T$. Within each family assign each omitted positive start to a distinct missing column at first contact. This contact belongs to the block, so its price bounds the positive profit. Partial columns cost at most $b u$, exhausted columns at most $L_0$. This proves @ledger even if missing and negative reservations overlap. Retaining $T$ will improve the root count for the third family.
The order of these operations matters. A negative temporary profit still contributes to $T$ when its column is also missing.

= 4  A three-cell average for small trees
Call rows good if $r_i=0$. Good fresh rows have one, two or three cells and are roots. The only good repeat triples $(v_i,d_i,h_i)$ are $(1,1,1)$ and $(2,1,2)$. For $d_i>=2$, $r_i>=v_i+d_i-3>0$. For bad rows $r_i>=1$. Fresh rows have $v_i=r_i+3$, and repeats satisfy $v_i+d_i<=r_i+3$. Since $d_i<=v_i$, we get $v_i<=4r_i$ and $d_i<=2r_i$.

Attach each good repeat to the root whose deadline it pays. Trace the temporary contacts on its unique old column. A one-cell root can gain two successive one-cell children, or one two-cell child paying both deadlines and introducing a column that starts no reservation. A two-cell root can gain one one-cell child on each column. A three-cell root stands alone. An initial segment or a subset on separate branches is allowed. A second one-cell child can pay the delayed mixed deadline. A repeat paying two deadlines on one old column must follow a one-cell root immediately on that column. The groups are disjoint and are trees, since each new column has one first contact. Each has at most four cells.

== The only four-cell shape
Let $P_0$ be the sum of root prices. Up to three cells in a group cost at most three times its root price. A four-cell group has root price $w$ on two columns and one-cell children of prices $p,q$. Its cost satisfies
$ 2w+p+q<=3w+(p+q-w)_+. $
The extra term is exactly the negative part of that root's temporary mixed profit. Different groups use different terms of $T$. Consequently $V<=3P_0+T+4R$. This step also shows that every five-vertex group has exactly three row vertices and two column vertices.

#block(width:100%,inset:6pt,above:8pt,below:8pt,stroke:(top:.4pt+hair,bottom:.4pt+hair))[
#grid(columns:(1fr,1.3fr),align:horizon,gutter:10pt,
  align(center)[#box(width:150pt,height:69pt)[
    #for (x,y,z) in ((15,11,45),(75,11,45),(75,11,105),(135,11,105)) {
      place(top+left,dx:x*1pt,dy:y*1pt,line(end:((z - x)*1pt,44pt),stroke:.95pt+sea))
    }
    #for (x,t) in ((15,[$p$]),(75,[$w$]),(135,[$q$])) {
      place(top+left,dx:(x - 10)*1pt,dy:1pt,circle(radius:10pt,stroke:.85pt+ink,fill:white,inset:0pt,align(center+horizon,t)))
    }
    #for (x,t) in ((45,[$j$]),(105,[$j'$])) {
      place(top+left,dx:(x - 10)*1pt,dy:45pt,rect(width:20pt,height:20pt,stroke:.85pt+sea,fill:rgb("#eff6f5"),inset:0pt,align(center+horizon,t)))
    }
  ]],
  [#set text(size:10.5pt)
  *Figure 1.* Circles are rows, squares are columns. The row of price $w$ introduces both columns. The rows of prices $p,q$ each end one reservation. Their combined price can exceed $w$.])]
== Truncation
Discard a group if the root uses a missing column. Otherwise stop just before the first external contact on an introduced column, the first child introducing a missing column, or the end, whichever comes first. Use the stopping tier as common deadline on every column introduced before the stop. An external contact must be bad, since a good repeat touching the column would belong to this group. Each interrupted group charges at most three times the stopping price, and groups interrupted by one bad row use distinct old columns. Bad rows cost at most $3sum_(i:r_i>0) U_i d_i<=6R$. Missing columns cost at most $3B_0$ by first-contact charging, including discarded roots. Discard nonpositive profits. Thus tree profit satisfies
$ Z>=P_0-6R-3B_0>=V/3-T/3-8R-3B_0. $ <tree>
For example, a root splitting between two columns and a single leaf row on each column, all priced at one, give $V=4$, $P_0=1$, $T=1$. Taking both column demands equal to two and all four flows equal to one realizes this comparison. The bound $V<=3P_0+4R$ would fail.

= 5  Generating candidates
For each family enumerate the indicated shapes, choices of distinct row and column indices within a shape, and deadlines on block rows and positive balances, without using the reference. In an offer, reserve the rows and columns as vertices of a hyperedge. Distinct labels may share a footprint. A matching is a set of labels with disjoint footprints. A row assigned to a child must follow its parent in the fixed order. Each offer $e$ has first price $w_e$, a feasible plan serving its rows, count $k_(e t)$ of active columns at tier end $t$, and prepayment $b_e$ for cells beyond the first in each reserved row. Count each column from its designated introduction tier through the tier before its deadline, with an empty interval allowed. Deadlines are at or after the last included row tier. Require that each row ships its entire amount and column loads do not exceed entry balances. Retain only labels of positive profit
$ P_e=sum_t Delta_t k_(e t)-b_e<=w_e. $
For pairs and mixed labels the allowed shapes have one or two rows on one column, or one row on two columns. Use only pairs for the first family. All columns start at the first tier of the label. Fill the later deadline first in a two-column plan, resolving ties consistently. Prepay $w_e$ for this shape and zero for the others. Project a two-row plan to its first row with deadline the second row tier if that gives positive profit. A two-column plan has no projection. Duplicate a one-row pair as its own option.

Trees use the designated cells of Section 4. Prepay $sum_i U_i (v'_i-1)$ where $v'_i$ counts designated cells. At the root $v'_i$ columns are introduced, at each child $v'_i-1$. Hence the profit is the root price less the number of introduced columns times the common deadline price. Permit zero flow on designated cells. Add a dummy row for slack, with access to all offer columns. A feasible plan has an acyclic representative by alternating flow on even cycles until a cell vanishes. Enumerate leaf deletions on allowed cells, sending the smaller residual margin at each step, to find such a plan. Omit a zero dummy. If the total slack is negative or no enumeration succeeds, skip this offer. A reference shipment ensures success on every retained witness footprint.

== Completing a matching
Preallocate the selected plans, then sweep remaining block rows through balances sorted once after preallocation. For an exit vector $c'$ a local split means $0<c'_j<c_j$ at exit. In an augmented tree plan, a split before sweeping touches the dummy and a real row. Two such columns cannot use the same real neighbor by the four-cycle exclusion. Other shapes split at most one column per offer. The sweep adds at most one if nonempty. Thus at most $n_B$ local splits arise. Each newly partial column is a local split, so the history invariant holds. This accounts separately for inherited partial columns.
The same argument works if a selected column held an inherited partial balance but receives zero additional flow. It stays partial and contributes no local split. Disjoint preallocations leave enough total capacity for the sweep because all other rows can use all columns.

= 6  Capacity of every reference subset
An initial integer quota $s_t$ budgets columns for the prefix through tier $t$. It will eventually bound crossings. Let $a(t)$ be block supply through tier $t$, $a_e (t)$ its part in plan $e$, $r_e$ the full vector of balances after this plan alone, and $F_l (c)=sum_j (c_j-l)_+$. Write
$ sigma_t (l)&=s_t l+F_l (c)-a(t), \
 W_(e t)(l)&=k_(e t)l-a_e (t)+F_l (c)-F_l (r_e). $ <test>
#th[Subset lemma.] For quotas $s>=s^*$ any subset of one reference family satisfies $sum k_(e t)<=s_t$ and $sum W_(e t)(l)<=sigma_t (l)$ for $l>=0$, even with independent projection choices in the mixed family.

Indeed let $J_0$ be the columns of the reference prefix through this tier, with loads $x_j^*$. Previous supply cancels to give
$ sum_(j in J_0)c_j-a(t)=sum_(j in J_0)(b_j-x_j^*)+sum_(j in.not J_0)(b_j-c_j). $
Each offer uses full entry columns $C_e$, with counted subset $K_e subset.eq J_0$. For its column set we claim
$ a_e (t)+sum_(j in (J_0 ∩ C_e) ∖ K_e) r_(e j) >=sum_(j in J_0 ∩ C_e)x_j^*. $ <local>
Before a tree stops, its introduced columns carry exactly its own reference prefix volume. Future columns are outside $J_0$. From the stop tier onward its full supply and residuals sum to its original capacities. This covers single-column plans too. Between two deadlines of a star, let $a,y$ be reference amounts on earlier and later columns of capacities $C,M'$. Here $a+y$ is the entire row supply. The plan fills the later column first, leaving $C-(a+y-M')_+$ on the earlier one. The left side is $a+y+C-(a+y-M')_+>=C+y$ since $y<=M'$. The reference can have used at most $C+y$ through this tier. Other tiers follow the common-deadline argument.

#th[Removing the counted columns.] Subtract the capacities of $J_0 ∩ C_e$ from @local. Thus, when we reduce shared supply by $a_e (t)$, lose the counted columns entirely, and lower the other balances to $r_e$, the net loss of capacity is at most
$ sum_(j in J_0 ∩ C_e)(b_j-x_j^*) . $
Here the entry columns of the offer all satisfy $c_j=b_j$. Sum over the disjoint footprints and use the preceding prefix identity. This leaves enough room for shared supply in the remaining live columns of $J_0$. They number at most $s_t^*-sum k_(e t)$. The argument holds for each subset, with every projected plan treated as the smaller reservation.

== The largest balances
For integer $q>=0$ the sum of the largest $q$ balances, padded by zeros, equals $min_(l>=0)(q l+F_l (c))$. Every cut gives an upper bound. Equality holds at the $q$th largest balance, at the largest when $q=0$, and at zero for $q$ above the live count. Apply this formula to post-plan balances. Hinge changes add on disjoint footprints. Moving them to the left gives the capacity test in @test. The empty subset gives $1<=s_t^*<=M$ for $M$ live columns at entry, and $G<=F+Q_*$ by the crossing rule.

= 6.1  From capacity to a packing program
Give each main label $e$ a variable $x_e>=0$ and impose $sum_(e:v in e)x_e<=1$ for each row or column vertex $v$. Use $x$ for this vector from now on. In each count or capacity test take each label's maximum coefficient over omission, main and any projection. The indicator of the retained reference family passes, since each test separately may choose maximizing options. For each tier include the count test and the capacity test at zero, every $c_j$ and every residual entry for every option. On each interval the right side is affine and each maximum is convex. Beyond the last knot the slope of a maximum is at most the largest active count (each option has slope equal to its count). Thus the count test controls that ray. Reject guesses with negative right sides. Omit any label whose coefficient exceeds a right side. Such a label cannot be part of the reference indicator for a dominating guess.
We normalize only after forming the maxima. On a test at cut $l$ the coefficient before normalization is
$ max(0,W_(e t)(l),W_(e' t)(l)), $
omitting the last term if the projection $e'$ is unavailable. The right side is $sigma_t (l)$. Counts use the same convention with right side $s_t$. Screening is a restriction on eligible integral offers, so we compare the screened optimum only to our witnesses.

== Objectives
Write $P(x)$ and $A(x)$ for total main and available projected profits weighted by $x$. Use objectives $P(x)$ for pairs and trees and $P(x)/2+kappa A(x)$ for mixed, where $kappa=63/2^23$. These linear objectives are bounded by $U$ by first-row incidence since each label and its projection have profit at most the price of that row and $1/2+kappa<1$. At a guess dominating $s^*$ the program optima are at least $A,Z,X/2+kappa A$ respectively.

For a fixed family the incidence constraints refer only to the main footprints. A projection uses a subset of its main vertices. If both versions occur with positive fractional mass, the sum of their masses will be at most $x_e$. The two versions must still be disjoint from other selected plans, and from one another, in the final table. Section 9 enforces this last requirement.

= 7  Signed preparation and a quota adjustment
Working masses $y$ use separate labels for mains and additional projected copies. Initially their sum per label is at most $x_e$, so the maximum tests give
$ phi_t (l)=sigma_t (l)-chevron.l y,W_t (l) chevron.r>=0 quad (l>=0). $ <signed>
Call this signed feasibility. Individual coefficients $W$ may be negative. We will keep this inequality even when the maximum tests cease to hold. For real quotas let $Q=sum_t Delta_t s_t$. Benefit means $chevron.l y,P chevron.r$ less any increase in $Q$ from the initial guess.

#panel[#th[Lemma 2.] For a pair, mixed plan or available projection, mass $h$ can be deleted while preserving @signed at a benefit loss of at most $h w_e$.]

All $p$ columns start together. Before the first tier of the plan, $W_(e t)(l)>=0$. Thereafter the hinge decrease is at least full plan volume less $p l$, so $W_(e t)(l)>=-(p-k_(e t))l$. Add $h(p-k_(e t))$ to each quota from that first tier on. Lost profit plus the increase in $Q$ is
$ h(P_e+p w_e-sum_t Delta_t k_(e t))=h(p w_e-b_e)=h w_e . $
Here $b_e=(p-1)w_e$. This adjustment suffices and may exceed the minimum. Zero padding allows quotas above the live count. Sections 10–11 handle tree losses separately. $square$

== One support reduction
For fixed linear dependence of $y$ on $x$, preserve $chevron.l y,P chevron.r$ and two linear data per tier. Each $phi_t$ is convex because its original hinge coefficients are one minus the column loads of $y$ and residual hinge coefficients are nonnegative. Indeed, grouping the terms of @signed by column leaves $1-sum_(e:j in C_e)y_e$ on $(c_j-l)_+$ and adds $y_e$ on each $(r_(e j)-l)_+$ for $j in C_e$. Its last slope is nonnegative by @signed, so a minimum occurs at a knot, including zero. At a minimizing knot preserve its value and one supporting slope, zero at positive knots or the nonnegative right slope at zero. Fix the interpolation of left and right derivatives throughout the moves. As long as incidence bounds hold the same line certifies @signed everywhere.

Keep every tight vertex constraint of $x$ and these at most $r=2K+1$ equalities. On positive coordinates move in a kernel direction to the first zero or new tight vertex, choosing a sign with a decreasing coordinate. Repeat until the columns of these rows on the positive support are independent. No zero reenters.
The moves preserve the assembled objective, which may include both main and projected mass. They need not preserve any particular label's mass, nor the objective that led to the original fractional solution. The evidence for the next steps is signed feasibility, unit vertex bounds and this single preserved profit.

= 8  Charging small copies by a column quantile
For any subset $D'$ of the compressed support, independence gives $abs(D')<=abs(V(D'))+r$ where $V(D')$ is its set of vertices. This follows by restricting the matrix to incident vertex rows and the extra equalities. For rank $k$ the whole support has size at most $N=k n_B+r$ since tight vertices number at most $k sum_e x_e<=k n_B$. By Hall's theorem one can assign each supported label to a distinct incident vertex or one of $r$ additional slots.

Fix a set of marked one-column mains with profitable projections, each of whose rows is priced at least $beta w_e$. Start mixed preparation with
$ y_("main",e)=x_e/2, quad y_("copy",e)=delta x_e quad "on marks", $
using $0<delta<=1/1024$. All other copies have zero mass. Since $1/2+delta<=1$, the working masses satisfy @signed and unit vertex bounds. Apply Section 7 once, preserving this total profit. Below, $x$ denotes the result. Write $c_0=31/32$. For each column $j$ set $p_j=0$ when incident mass is at most $c_0$. Otherwise sort incident mains by decreasing $w_f$ and take the price where cumulative mass first reaches $c_0$. Thus
$ sum_(f:j in C_f, w_f>p_j)x_f<=c_0, quad
 sum_j p_j<=2U/c_0. $ <quantile>
The second inequality charges $c_0 p_j$ to the price-weighted incident mass. Each mixed main has at most two columns. Only strictly higher prices enter the first sum. For load above $c_0$, the mass at prices at least $p_j$ reaches $c_0$, including ties. The quantile is fixed before deleting any label.

Call a mark small if $x_e<4delta$. For its unique column $j(e)$ let $m_e=min(w_e,p_(j(e)))$. The Hall assignment on small marks yields
$ sum_("small " e) m_e<=(1/beta+2/c_0)U+r u . $ <hall>
In fact an assigned row covers $m_e$ at cost at most its price divided by $beta$, a column covers it at cost $p_j$, and each extra slot costs at most $u$.

#panel[#th[Key point.] Dropping a small copy costs at most its first price per unit by Lemma 2. Keeping it allows it, if selected, to displace a main whose price does not exceed the column quantile. We use the cheaper bound. The total charge is at most
$ 4delta^2 ((1/beta+2/c_0)U+r u). $ <small>
Section 9 proves that these choices can be realized without changing the insertion rules for earlier decisions.]
In particular, the assignment is a counting argument. We need neither a minimum-cost assignment nor any estimate on how many columns can have a given price. A bound by $w_e$ alone would fail to justify charging an assigned column whose threshold is much smaller.

= 9  The cancellation law
Use the mixed main law of Section 10. It deletes some mains early and gives every surviving main marginal $x_e/2$. Also delete early the copies of early deletions. For surviving small marks with $w_e<=p_(j(e))$, drop their copies using Lemma 2. All remaining copies will receive marginal $delta x_e$.

Color copies greedily with at most $2d$ colors after early deletions, where the remaining main incidence degree is at most $d$. Process colors in order, with no collisions within a color. Use the original sampled mains for every vacancy test, delaying cancellations until all copy decisions have been made. Reject a copy meeting any earlier accepted copy.

+ For $x_e>=4delta$ (including equality), demand that both endpoints be free of mains. Each has occupation probability at most $1/2$, and the main's own selection occupies both with probability $x_e/2$. Joint vacancy is at least $x_e/2$. Earlier copies conflict with probability at most $2delta(1-x_e)$ by incidence. Availability is therefore at least $x_e/2-2delta(1-x_e)>=delta x_e$.
+ For a remaining small mark require its row free of mains and its column $j$ free of mains priced strictly above $p_j$. Main blocking probability is at most $(1+c_0)/2$ by @quantile. Earlier copies block with probability at most $2delta$. Availability is at least $(1-c_0)/2-2delta>=delta x_e$.

For each copy the availability event is determined by earlier inputs. Conditional on availability, flip a fresh independent coin of bias $delta x_e$ divided by this unconditional availability. The numerator is the desired unconditional marginal. Thus every retained copy has that marginal, regardless of correlations among blocking events. Finally cancel every selected main meeting an accepted copy. Only a small copy can cause cancellation, and only at its column. The result is a matching.

== Two different tie rules
At $w_e=p_j$ a small marked copy is dropped. A main of that same price is still eligible for cancellation by a more expensive copy. If the incident mass is exactly $31/32$, the threshold is zero and every positive-price main blocks a small copy. These conventions ensure both the price bound and the availability bound.

The procedure defines a law on matchings. No random bits are used to select the returned table. In particular, the construction must compute the unconditional availability before setting the next bias.

= 9.1  Joint events and their price
Let $M_f$ be the indicator of initially selecting a surviving main $f$, and $H_(f j)$ that of an accepted copy hitting its column $j$. Define its final output and cancellation probability by
$ I_f^"out"=M_f product_(j in C_f)(1-H_(f j)), quad
 h_f=bb(E)[M_f-I_f^"out"] . $ <joint>
The product is evaluated on a common outcome. A product of marginal probabilities would require independence that need not hold. Large copies cannot hit an occupied endpoint, and a small copy always requires a free row.

For every surviving main compute @joint under the initial law. Reduce the main’s working mass by $h_f$ using Lemma 2. For each outcome, each accepted small copy can hit at most one main and costs at most $p_j$ in this charge. Assign each cancelled main to one of its hitting copies. The selected mains form a matching, so distinct cancelled mains are assigned distinct copies. A double hit incurs one charge. Taking expectations bounds $sum_f h_f w_f$ by the sum of $delta x_e p_(j(e))$ over these copies. Together with the dropped copies the loss is at most $sum_("small " e)delta x_e m_e$, proving @small.

These payments change $y$ and the quotas before any recovery statistic is chosen. Early deletions retain their original working masses for the later error vector. The probabilities $h_f$ are computed from the initial product law, and are never recomputed as inputs are fixed. The adjusted masses stay nonnegative, since $h_f$ is at most the initial marginal of main $f$. Although a later transfer may make a hit more likely, it keeps the requested totals for the final outputs, which already include the cancellation rule.

== A two-column example
Suppose a main with price 2 occupies both columns with probability $p$. Conditional on its selection, the two columns are separately hit by independent copy coins with probabilities $a,b$. Then $h_f=p(a+b-a b)$. Summing the two hit probabilities overcharges $p a b$ units of mass. Multiplying the marginal non-hit probabilities can give the wrong answer as well.

Let the deadlines have prices 1 and 0. Cancelling mass $h_f$ loses $h_f$ in profit. Lemma 2 increases $Q$ by $h_f$, for a total charge of $2h_f$ under this rule. Section 11.3 shows how slack can make that increase unnecessary. No flow has been committed.

= 9.2  Two preparations for the same packing
#panel[#th[Lemma 3.] Set $beta_0=2^(-10)$, $lambda_0=15/2^25$. From one mixed packing $x^0$, the better of two benefits before the common rounding loss is at least
$ P(x^0)/2+kappa A(x^0)-lambda_0 U-r u . $ <mixed>]

Partition profitable projections by their main labels. Class 1 consists of all pairs and two-row labels with second price at least $beta_0 w_e$. All other profitable projections of two-row labels form class 2. Let $A_1,A_2$ be their respective projected profits weighted by $x^0$. For $i=1,2$ write
$ D_i=4delta_i^2 (1/beta_i+2/c_0). $

+ Mark class 1 and apply Sections 7–9 with $beta_1=beta_0$ and $delta_1=2^(-17)$. Before the separate rounding loss the benefit is at least $P(x^0)/2+delta_1 A_1-D_1 U-4delta_1^2 r u$.
+ Starting again from $x^0$, replace every class 2 main by its projected pair. Mark these replacement pairs alone, with the pair itself as the extra option. Keep coincident labels distinct. Use $beta_2=1$ and $delta_2=2^(-10)$. Main footprints shrink and the new maximum tests are implied by the old. Each replaced main loses at most its second price, whereas its projected profit is at least $(1-beta_0) w_e$. The benefit is at least
$ P(x^0)/2+(delta_2-beta_0/(2(1-beta_0))) A_2-D_2 U-4delta_2^2 r u . $

In both runs the compressed objective includes the marked copies. The charge @small is computed from the new support, without assuming preservation of the two classes separately. Combine the two bounds with weights $63/64,1/64$. The resulting coefficients of $A_1,A_2$ are $kappa$ and $(9344/9207)kappa$ respectively. Also
$ (63 D_1+D_2)/64=55631/(31 dot 2^32)=(55631/59520)lambda_0<lambda_0. $
The slot charges together are bounded by $r u$. This proves @mixed. $square$

Each run is completed separately. The same rounding allowance applies to both, so choosing the lower actual cost suffices. The two weights enter the proof alone. The algorithm evaluates both actual costs.
This second preparation avoids paying for the inverse of an arbitrarily small second-row price in @hall. Class membership and the quantities $A_1,A_2$ are determined before either support reduction. Smallness and column thresholds are calculated separately after each reduction.

= 10  Local distributions for rounding
Set
$ d=ceil(4096H W), quad J=(100d)^(100d^2), quad
 alpha=20 n_B/d+(7+J^3)r. $
For the pair and tree programs apply Section 7 with $y=x$ and $y=x/4$ respectively. For mixed use the preparations of Sections 8–9. We now justify the laws used there and the uniform rounding guarantee.

#panel[#th[Lemma 4.] For any list of at most $r$ signed rational statistics $v$ on individual plan labels, one can deterministically produce a matching $I$ and one vector $eta>=0$ with total mass at most $alpha$ satisfying
$ chevron.l y-I,v chevron.r=chevron.l eta,v chevron.r $ <stats>
for every requested statistic. For mixed, use the adjusted working vector of Section 9 after cancellation charges.]

== Peeling in ranks three and five
The rank is the maximum number of vertices in one offer. Use the upper bound $k=3$ for mixed mains and $k=5$ for trees. The desired main marginals before cancellation are $x_e/(k-1)$. Delete $x_e<1/d$ permanently, losing at most $N/d$ in main weight, leaving degree at most $d$. A vertex of positive current degree at most $k-1$ marks a heaviest incident label. For the closed conflict neighborhood $N[e]$ (itself and labels sharing a vertex),
$ x(N[e])<=min(1,(k-1)x_e)+(k-1)(1-x_e)<=k-1 . $ <neigh>
Indeed the marking vertex contributes at most the first term and each other vertex adds at most $1-x_e$. Peel all marked edges simultaneously for later reinsertion. While more than $N/d$ vertices have these degrees, each round peels more than $N/(k d)$ edges, so at most $k d$ rounds suffice. On the remaining edges the support bound of Section 8 gives
$ sum_(v:deg v>k)(deg v-k)<= (k-1)N/d+k r, $
since $abs(E')<=abs(V')+r$ on the remaining support, edge sizes are at most $k$, and at most $N/d$ live vertices have degree below $k$. Delete all live edges at vertices of degree above $k$. Their main mass is bounded by this last sum by incidence feasibility.

In the graph on labels, adjacent when they intersect, save components of size at most $d$ as cores. In each larger component choose a maximal set of centers at distances greater than $2d$ apart. Disjoint radius-$d$ balls contain at least $d+1$ edges each. Delete the center labels, losing at most $N/d$ more.

= 10.1  Why trees admit one quarter
Resume peeling without a stopping threshold outside the saved cores. Each remaining edge in a large component was within distance $2d$ of a center. A vertex losing a center or any peeled edge has at most $k-1$ left and marks until empty. Induction on distance bounds further rounds by $2d(k-1)$. In total there are at most $(3k-2)d$ rounds, with permanent losses in main weight at most
$ (k+1)N/d+k r . $ <permanent>

== Finite cores
We prove the required marginal law by induction on the positive support in a core of maximum incidence degree at most $k$. The empty matching starts the induction. Drop zero entries. At a vertex of positive degree at most $k-1$, remove a marked edge, apply induction, and insert on a suitable fraction of unblocked outcomes. By @neigh its neighbors block it with probability at most $1-x_e/(k-1)$. Otherwise every active degree is $k$. Subtract a $k min_e x_e$ share of the uniform $1/k$ vector. Unless already uniform, rescaling gives a feasible vector with smaller support since each active vertex lost exactly that share. It remains to handle uniform weights.

The simple conflict graph on distinct labels has degree at most $k(k-1)$. A clique of $k(k-1)+1$ requires every edge to have $k$ vertices, every incident vertex to have degree $k$, and every pair of edges to meet exactly once. All incident labels belong to this clique, and incidence counting gives exactly as many underlying vertices as labels.

+ For $k=3$, seven mixed triples would use fourteen distinct cross-part pairs, while seven vertices split in two parts offer at most twelve.
+ For $k=5$, the 21 five-vertex trees each have exactly three rows by Section 4. The 63 row incidences cannot partition into degrees five.

By Brooks' theorem [5] on components of maximum degree $k(k-1)$ and greedy coloring below it, $k(k-1)$ colors suffice. A uniform color, allowing empty classes, gives the required uniform marginals. The argument includes parallel labels. Enumerate matchings of each bounded core and solve on independent incidence columns augmented by a row of ones. Minimum positive support is independent by perturbation, so a rational law is found.

== Reinsertion
Take independent core variables. Return peeled edges in reverse rounds, greedily coloring each batch with at most $k d$ colors since the incidence degree is at most $d$. Process colors successively. Earlier inserted neighbors were present at marking. Therefore the union bound over their already established marginals in @neigh shows the vacancy probability is at least $x_e/(k-1)$. If vacant, accept using an independent coin with bias equal to this target divided by the vacancy probability.

= 10.2  Pairs and local dependencies
For mixed mains apply the copy decisions and final cancellations of Section 9. For trees the law is already complete. The early lost working mass is at most $4N/d+3r$ by @permanent. For mixed this counts a main and its optional copy together at most $x_e$. For trees divide the main loss bound by four.

== Pairs
For pairs we need marginal $x_e$ itself. We adapt the path reduction of [7]. Unit edges are isolated. Among $m'$ strictly fractional edges at least $m'-r$ tight vertices are incident, since the fractional columns alone are independent on these rows and the $r$ extra rows. A tight vertex incident with a fractional edge has degree at least two. Thus $sum_v (deg v-2)_+<=2r$ by subtracting $sum_v min(2,deg v)$ from $2m'$. Remove edges at vertices of degree above two at cost at most $2r$. In each remaining path or even cycle longer than $d$, delete every $d$th edge starting with the first, losing at most $2N/d$ more. On each remaining component alternate left and right intervals of lengths $x_e$ inside the unit interval, using half-open intervals. Adjacent intervals are disjoint. One independent uniform point per component gives the marginals, with a finite law obtained by partition at endpoints.

== Local computation
The two ranks need at most $65d^2$ reinsertion layers, followed in the mixed case by at most $2d$ copy layers and one cancellation layer. Direct dependencies and influences are at most $10d$ in each direction. A returning tree reads at most $5d$ neighboring decisions and its own coin. A main can influence at most $3d$ other mains and $3d$ copies in the mixed case. Each copy affects at most $2d$ further copies and at most $d$ final main outputs at its column. No copy can cancel through a row. A core or pair input directly controls at most $d$ decisions. Counting paths gives at most $J$ inputs per output and $J$ outputs per input, also for any intermediate event. This permits local enumeration of all biases and $h_f$ in chronological order.
Count all potential reads of every function, including every copy that could hit either column of a main under @joint. A branch skipped on one particular outcome still contributes a dependency. There is no feedback from cancelled mains into earlier vacancy decisions. Even allowing a core input layer, the total number of paths is bounded by the geometric sum of powers of $10d$ through depth $65d^2+2d+3$, below $J$.

Once the biases have been computed, each local decision is a Boolean function on finitely supported independent inputs. Freeze its full truth table, the thresholds, the order and the list of possible reads. A probability transfer changes the input law alone.

= 10.3  Preserving signed statistics together
Color independent inputs so that no output reads two of one color. Each input can meet at most $J(J-1)$ other inputs at common outputs. Greedy coloring therefore uses at most $J^2$ colors. Fix the laws on the other colors. Each output expectation is affine in the law of at most one input of this color. Thus the sum of the expectations with arbitrary signed coefficients is jointly affine in the laws of the entire color.

While more than $r$ inputs of a color have multiple positive outcomes, take $r+1$ of them and two positive outcomes each. Transfer probability within the pairs in a nonzero kernel direction of the changes to the requested totals until a probability vanishes. There are more directions than requested totals. Either orientation can be followed to a boundary because each transfer takes mass from one outcome and gives it to another. This preserves the requested expectations exactly and removes at least one positive outcome. Process all colors once. At most $r J^2$ inputs remain undecided. Discard every output reading them, at most $r J^3$. The rest form a fixed submatching of every completion.

== Which probabilities pay for deletions?
Use $eta^0$ equal to the working masses on early deletions only. Use $eta^1$ equal to final probabilities on outputs discarded after transfers only. Selected-then-cancelled mass already reduced $y$ and was charged in Section 9. Before transfers the output marginals are exactly $y-eta^0$. After transfers they are $I+eta^1$. Each final discarded output contributes at most one, even if its probability rose. Hence $eta=eta^0+eta^1$ satisfies @stats and its mass is at most $4N/d+3r+r J^3<=alpha$. This proves Lemma 4. $square$
The two equalities for the marginals describe different laws. What survives the transfers is the list of expectations. Thus @stats holds for all requested statistics with the *same* nonnegative $eta$. It need not hold coordinatewise on the labels. In particular, using the old probability of a final discarded output can fail, as the example in Section 11.2 illustrates.

The statistics can be chosen after computing the cancellation probabilities and adjusting $y$. All steps that precede this choice, including early deletions, construction of the independent inputs and the payment in Section 9.1, are independent of the later probability transfers.

= 11  From one cut to every cut
Use the adjusted quotas and working masses, including early losses. Unit incidence and signed feasibility still hold because charged deletions only decrease masses and compensate quotas. Suppress the tier index. At a minimizing knot $l>=0$ of $phi(l)+3alpha l$ write
$ m(v)=bold(1)_(v>l)+z bold(1)_(v=l), quad M(v)=sum_j m(v_j), \
 D_e=M(c)-M(r_e), quad H_e=k_e-D_e, quad
 nu=s+3alpha-M(c)-chevron.l y,H chevron.r. $
Here $m$ acts on a scalar, $M$ on a vector. Use the same $z$ on every tied entry of every vector for this tier. At zero take the right derivative, $z=0$. Otherwise interpolate with $z in [0,1]$ to make $nu=0$. This supporting slope satisfies $nu>=0$, $nu l=0$. Request one statistic per tier,
$ Z_e=W_(e t)(l)-l H_e=F_l (c)-F_l (r_e)-a_e (t)+l D_e>=-3l . $
Only an offer's own columns decrease. Hence $0<=D_e<=3$, and the hinge decrease is at least total plan volume less $3l$. Add $g_e=sum_t Delta_t D_(e t)-b_e<=3u$. Use a single round of deterministic fixing from Lemma 4 on these $L+1<=r$ statistics.

Write $c'$ for post-plan balances and $a'$ for shared supply through this tier. Set
$ q=s+3alpha-chevron.l y,H chevron.r-chevron.l I,D chevron.r=M(c')+nu>=0. $
The equality follows from $M(c')=M(c)-chevron.l I,D chevron.r$. Disjoint plans have additive changes to $F_l$ and $M$. Substituting $a'=a(t)-sum_e I_e a_e (t)$ gives a correction $chevron.l y-I,Z chevron.r$. By @stats, $Z_e>=-3l$ and $sum eta_e<=alpha$,
$ q l+F_l (c')-a'=phi(l)+3alpha l+chevron.l eta,Z chevron.r>=0 . $
The left side as a function of the cut has supporting slope $nu$ at $l$. At any $h>=0$ the supporting line has value at least $nu(h-l)=nu h>=0$. Hence the inequality holds throughout the half-line. The largest $ceil(q)$ balances suffice. In one common descending sweep, extra cells through the tier number at most $max(ceil(q)-1,0)<=q$.
When $q=0$ this argument forces the shared prefix supply to vanish. When $q$ is fractional it controls crossings, although the number of columns touched may exceed $q$. All tiers use the same sorted balances, so a single sweep realizes the bounds simultaneously.

= 11.1  Paying for actual shipments
First cells cost $F$ in total. Plan prepayments cover the additional cells within reserved rows, even if some designated cells carry zero. By the crossing rule for unreserved rows and the same identity @stats applied to $g$,
$ C_B &<= F+sum_t Delta_t q_t+chevron.l I,b chevron.r \
 &=F+Q+3alpha u-chevron.l y,P chevron.r+chevron.l eta,g chevron.r \
 &<=F+Q-chevron.l y,P chevron.r+6alpha u . $ <cost>
Here the extra term is $chevron.l y-I,g chevron.r=chevron.l eta,g chevron.r$ since $sum_t Delta_t k_(e t)=P_e+b_e$. The $3alpha u$ error for this term is in addition to the same amount for the tier quotas.

== Why the quota correction has a factor of three
Consider a test of the recovery argument alone. There are thirteen columns of capacity $b$ and twelve of capacity $b-1$ for an integer $b>12$. Four rows of supply $3(b-1)$ each reserve disjoint triples of smaller columns, all active through the only paid tier. A free row takes the slack. Let $s=12$ and use $x_e=1$ and tree working mass $y_e=1/4$ on each of the four labels.

The count is twelve. At the knots $0,b-1,b$ the capacity maximum tests hold. Indeed $W_e (l)=3l-3(b-1)+3(b-1-l)_+$ is zero at the first two and equals three at the last, where $sigma(b)=12$. Now remove all four working labels with $eta=y$ and $alpha=1$. This is a valid input to the recovery implication. We make no claim that peeling would choose this deletion.

At the minimizing knot $l=b$ for the augmented slack, $D_e=0$, $Z_e=-3(b-1)$ and $z=12/13$ gives the required slope. The formula for $q$ gives twelve columns. Replacing $3alpha$ by $2alpha$ throughout would leave eleven. They can carry at most $11b<12(b-1)$. More generally the statistic $Z_e/l$ approaches $-3$. This example explains why the quota allowance and the fee allowance must be tracked separately.

= 11.2  A recovery calculation with ties
Take sixteen columns of capacity 6. Nine rows of fee 4 each supply 3. Two rows of fee 1 supply 13 and 11, followed by a free row supplying 45. Index rows and columns from zero. For each high-fee row $i$ offer the pair $(i,i)$ through the end of the block. Two labels represent the first pair. Quotas are $(6,10)$.

#rowtable(columns:(1.45fr,1fr,1fr,1fr),
[*Rows*],[*Labels*],[*Working mass*],[*Initial action*],
[0],[2 parallel],[$1/4$ each],[One law],
[1 through 7],[7 disjoint],[$1/3$ each],[Separate laws],
[8],[1],[$1/6$],[Early loss])

The total working mass is 3. At the knots $0,3,6$ each tier passes the capacity and count tests. To illustrate the fixing step, use a local loss bound $alpha=1/6+1$, allowing one unresolved component after an early deletion. This replaces the much larger uniform bound for the purpose of the example.

All labels have identical statistics. The minimizing cut of $phi_t (l)+3alpha l$ is 6 in both tiers. The supporting slope is $s_t+1/2-13z$, so $z_0=1/2$ and $z_1=21/26$. At this cut $D_e=z$, $H_e=1-z$ and $Z_e=6z-3$. Every requested total is a multiple of total occupancy.

Pool the parallel outcomes into one of the labels and successively transfer occupancy between two fractional components until one of them becomes integral. This preserves the requested totals. Initial surviving mass $17/6$ leaves two selected pairs and one unresolved component of probability $5/6$. Its original mass was $1/3$. The common deletion vector assigns $1/6$ to the early loss and $5/6$ to this last loss. Using the original $1/3$ would violate the fee statistic.

With rows 0 and 2 preallocated we get $q_0=7$ and $q_1=147/13$. The descending sweep serves every other high-fee row in one cell and each low-fee row in three. Nine cells of the free row finish the table. The actual cost is $9 dot 4+6=42$. The file #raw("checks/recover.py") reconstructs every cell. The example starts at the rounding interface and uses its own small loss bound.

= 11.3  A joint hit through deterministic fixing
In the two-column example of Section 9.1 use five unit columns. In order, the rows have supplies $(1,1,2,1)$ and prices $(4,4,2,1)$. The third row is the main star, on the first two columns, with deadline prices 1 and 0. Each of the first two rows offers a pair on its own one of these two columns, expiring after the block. Both pairs are marked. Write $t=delta$, use main weights $1-t,t,t$ and start with quotas $(2,4,5)$. Both column thresholds equal 2.

Sample the star with probability $p=(1-t)/2$. In its absence take the two pairs independently, each with conditional probability $t/(2(1-p))$. Their copies can hit the star since its price equals the threshold. Each sees a free row with probability $1-t/2$, so its coin bias is $a=delta t/(1-t/2)$. Conditional on the star both coins are available. Consequently
$ h_f=p(2a-a^2), quad m=p-h_f, quad y=(m,t/2,t/2,delta t,delta t) . $
The double-hit probability is $p a^2$. The star is the only output when it survives. Lemma 2 raises the last quota to $5+h_f$. Yet with $y$ fixed, the least real quotas satisfying @signed are $(2,4,5-m)$. At cut 1 these lower bounds are necessary. At zero the slacks are $(3-2m,1,0)$ and beyond 1 the slopes are nonnegative. There are no other knots. Thus the original quotas also suffice.

Take three disjoint copies of this experiment with shared tiers. Treat each local outcome as one independent categorical variable. Fix the first variable to the star alone. In each other variable change the star-only probability from $m$ to $(3m-1)/2$ and multiply every other probability by $3/2$. This is feasible since $1/3<m<1/2$. The sum of the three probabilities of every output type stays fixed. Drop the two unresolved components.

The common loss, aggregated by type, is $eta=(3m-1,3t/2,3t/2,3delta t,3delta t)$. Use the conservative local bound $alpha=10$ for ten discarded outputs. Each minimizing cut is zero, so $Z$ for the first tier is $(2,0,0,0,0)$ and $g=(6,4,4,4,4)$. Substituting $2y$ for $eta$ fails both statistics. The files #raw("checks/hits.py") and #raw("checks/charges.py") test the law, quotas and fee identity at both insertion rates. We fix the marks by hand here, independently of the marking rules of Section 9.2.

#pg()
= 12  The complete algorithm
Use the tier and block construction of Sections 2 and 12.2. Fix tie orders throughout. Use $r=2K+1$ and $d,J,alpha$ from Section 10, computing $alpha$ afresh for each block. The following procedure specifies a legal order of computation. Its only inputs are the margins and fees of @model.

#panel[
#th[Algorithm 1.  Shipment construction]
#set par(justify:false,leading:.58em)
+ Put free rows last. If all rows are free, sweep and return. For each shift initialize balances to the demands and start a new table.
+ For each block save its entry balances $c$. Sweep from $c$, storing the table as incumbent and its cost as $G$.
+ If $G<=1000H r(J^3+10)u$, use the exact branch below and proceed to step 7 with its result. Otherwise enumerate the quota vectors of Section 12.1. Skip any vector with a nonpositive entry.
+ For each guess construct the three families independently from $c$. Skip programs with negative right sides. Screen labels and remove redundant zero rows. An empty packing returns zero. Otherwise solve by Section 13.
+ For pairs and trees prepare once. For mixed plans start twice from the very same fractional solution (Section 9.2). In each run compress once, find any required quantiles, then form the local laws. Settle the copy and cancellation charges before selecting the statistics.
+ Freeze the decisions, choose the statistics, fix the inputs and discard unresolved outputs. Preallocate the resulting matching on a fresh copy of $c$ and complete by the common sweep. Compare the cost of *positive cells* with the incumbent.
+ Commit just the winning block and its exit balances. After the last block fill the free rows. Return a cheapest complete table over the shifts.
]

== The exact branch
Let $f$ be the smallest block fee. Keep the $q=min(M,floor(G/f))$ largest balances. A block optimum uses at most $q$ columns since its cost is at most $G$. Moving them in decreasing capacity order to the largest balances preserves feasibility and cost. Add a free dummy row for any slack on the $q$ columns. Cancel cycles and enumerate leaf deletions, sending the smaller residual margin. This includes an optimum and ensures the split bound of Section 5. Both dimensions are bounded by $1000H r(J^3+10)W$.

= 12.1  Why one guess suffices in the analysis
In the large branch use every combination of the following guesses, one per tier
$ s_t=min(M,floor(j G/(H^4 Delta_t))), quad j=1,dots,H^4. $
Use Section 13 for fractional optimization. Complete each run as above and keep the cheapest actual candidate including the sweep. If $Q_*<=G$, each $Delta_t s_t^*<=G$. The analysis choice $j=ceil(H^4 Delta_t s_t^* /G)$ gives $s>=s^*$ and initial $Q<=Q_*+G/H^2$ as $L<=K$. Indeed the column count is integral, so taking the floor keeps it, and each tier contributes at most $G/H^4$ in overpayment. Write
$ S=max(A,X/2+kappa A-lambda_0 V,Z/4). $
The three programs for this guess use the same entry vector and the same initial $Q$. In each case the price of the completed table is bounded by $F+Q$ minus its benefit, plus $6alpha u$ by @cost. For pairs the integral benchmark contributes $A$, for trees it contributes $Z/4$, and the mixed benchmark contributes $X/2+kappa A$ before Lemma 3. Fractional optimization costs at most $U/H^2<=2G/H^2$ in any objective. Lemma 3 charges $lambda_0 U<=lambda_0 V$ inside the mixed credit. With $n_B u<=W F<=W G$ and the large-block threshold,
$ (6alpha+r)u=120n_B u/d+(43+6J^3)r u<=(120/4096+6/1000)G/H . $
Thus the quota and objective losses together cost at most $3G/H^2$. Since $120/4096+6/1000+3/H<1$, the cheapest actual candidate in @cost satisfies
$ C_B<=F+Q_*-S+G/H . $ <common>
In the exact branch this follows from integral reference witnesses by Section 11 with $I=y$, $alpha=0$, since $S<=max(A,X,Z)$. Use the integer quotas $s^*$ for these witnesses. The exact block optimum costs no more than any such completion. If $Q_*>G$, the sweep suffices since $S<=U<=rho F$ implies $S-F<=F/H<=G/H$.

== A direct certificate
For one common history take weights $(1-2kappa)/3,2/3,2kappa/3$ on the three lower bounds for $S$. These are nonnegative and sum to one. The candidates have separate shipments. We obtain
$ S>=Y/3-2lambda_0 V/3+kappa Z/6. $
By @ledger and @count, using $F<=U$, $u s_b<=E$ and $B_0<=E+L_0$, the cost of the repeated contacts cancels.
$ F+Q_*-Y/3 <= 4V/3+5E/3-(R+T+L_0)/3 . $
Apply @tree to $kappa Z/6$. Thus the coefficient gained on $V$ is $kappa/18-2lambda_0/3=Gamma$. Surpluses on $R,T,E,L_0$ are respectively $1/3-4kappa/3,1/3-kappa/18,1/3-kappa/2,1/3-kappa/2$, all nonnegative. This proves @block. No convex combination of shipments or balance vectors is taken.

= 12.2  Shifting and final margin
Between successive global tier prices $q_j,q_(j+1)$ increase position, starting at zero, by
$ g_j=max{a in {1,dots,K}:rho^a q_(j+1)<=q_j}. $
For each shift $s=0,dots,K-1$ group positions $y$ by $floor((y-s)/K)$. The first tier of each block sets its head price. Every gap is positive by the tier definition. Internal gaps are below $K$, and $q_j/q_(j+1)<rho^(g_j+1)$ there. Their sum is at most $K-1$. Including rounding of the last fee gives $u<=rho^(2K) f_i$ for every member and at most $K$ tiers per block.

A gap is cut in exactly $g_j$ shifts, since exactly that many residue classes place a boundary strictly after the left endpoint and at or before the right endpoint. Each reference cell in global tier $k$ contributes to later block heads with mean at most
$ 1/K sum_(j>=k) g_j q_(j+1) <= 1/(K(rho-1))sum_(j>=k)(q_j-q_(j+1)) <= rho f_i/H $
since $g_j (rho-1)q_(j+1)<= (rho^(g_j)-1)q_(j+1)<=q_j-q_(j+1)$. Thus the mean sum of $E$ is at most $xi O$ for $xi=rho/H$. Each shift uses its own actual history. For each shift $sum V<=rho O$ and $sum F<=O$. By Section 6 and @count, $G<=F+V+E$. Complete free rows by a sweep, possible by balance and complete adjacency. All-free inputs cost zero directly. Return the cheapest shift. Summing @block gives a factor
$ B=(4/3-Gamma)rho+2xi+(1+rho+xi)/H . $
With $h=1/H$ the exact margin is
$ 4/3-B=Gamma(1+h)-16h/3-4h^2-h^3
  =50728546299338031101/464227514732017603087171584 . $
It exceeds $1/10^7$. This proves the approximation assertion.

== Example at a boundary
Take supplies $(5,3,4)$, demands $(5,4,3)$ and fees $(10,1,0)$. Choose a shift separating the paid tiers. A first-block sweep exhausts the first column. At the second entrance $c=(0,4,3)$. Compare to the optimum using the columns in order $1,3,2$ (here numbered from one). The previous reference cell is in the exhausted column, so $s_b=e_b=1$, $L_0=1$, $V=1$ and $Q_*=1$. The baseline second sweep can leave $(0,1,3)$ although the reference leaves $(0,4,0)$. Either residual is filled by the free row. The reference counts enter the proof alone.

= 13  Constructibility and arithmetic count
== Fractional routine
We give a rational multiplicative-weights procedure [8]. After screening drop zero right sides, whose surviving coefficients all vanish. Normalize remaining constraints to one, with matrix $B'$ of $m_0$ rows and entries in $[0,1]$. Every column has a unit entry by incidence. Empty programs return zero. For objective vector $p$ start counts $h=0$, row weights $w_i=1$, $zeta=1/(2H^2)$. Choose a column maximizing $p_e / lr(chevron.l w,B'_e chevron.r)$ and record
$ T'=(sum_i w_i)p_e / lr(chevron.l w,B'_e chevron.r). $
This bounds the optimum by multiplying the ratio inequalities by any feasible packing and summing. Increment $h_e$, update each $w_i$ by the factor $1+zeta B'_(i e)$, and repeat until $R'=max_i (B'h)_i>=m_0/zeta^2$. Return $h/R'$. Total load grows by at least one each step, giving at most $ceil(m_0^2/zeta^2)$ updates. For the smallest recorded bound $T_*$,
$ (zeta-zeta^2/2) R'<=log sum_i w_i<=log m_0+zeta lr(chevron.l p,h chevron.r) / T_* . $
Use $log(1+x)>=x-x^2/2$ for the maximum-load row. Each total weight multiplier is $1+zeta p_e/T'$. The output is feasible by the definition of $R'$. Since $T_*$ is an upper bound and $p$ is positive, the relative loss is at most $zeta/2+log(m_0)/(zeta R')<=3zeta/2<1/H^2$.

== Enumeration and ordering
The precision parameters are absolute constants. For each of $K$ shifts, process at most $n$ blocks. A large block has at most $(H^4)^K$ guesses per family. Each offer uses at most five vertices and contributes at most three residual knots. For $P=n+m+1$, a block has $O(P^5)$ labels, hence $O(P^5)$ knots and constraints. Even a dense packing matrix has polynomial size. Deadlines, leaf search per offer, core laws, local outcome tables, input colors and exact-branch dimensions are bounded independently of the input. Prices and cumulative masses determine the quantiles by sorting. The Hall assignment is only used for analysis. All ties may be resolved in fixed order.

The monetary floors are capped by $M$ and computed by comparisons. The ceiling defining $d$ can be precomputed once. Positions are bounded by $n K$ so shift indices can also be found by comparisons. Each support move adds a tight row or drops a coordinate. Each probability transfer deletes an outcome. These observations and rational elimination prove a strongly polynomial arithmetic count. They do not depend on the number of bits in a fee ratio.

= 13.1  Intermediate bit lengths
Clear the amount denominators once by their product and treat fees separately in the same way. The two products have polynomial bit length. Scaling amounts preserves support. Scaling all fees by a common positive factor preserves comparisons and ratios. Actual shipments use integral amounts in the resulting scale by leaf construction and sweeping. Only actual residual balances pass between blocks. Guesses and normalized packing entries are sums and ratios of polynomially many such quantities and fixed constants. Multiplicative weights are products of polynomially many fixed rational factors.

Within a support reduction the interpolation, objective and tier equalities are fixed. Additional tight rows use only zero and one. Clear their denominators and use integer kernel directions given by minors, of polynomial bit length by the determinant bound. A $t$-row minor of entries of at most $b$ bits has $O(t(b+log t))$ bits. Elimination may use ratios of minors. From a common denominator $D$ for coordinates and bounds, a boundary move needs at most $D abs(z)$ as a common denominator for some nonzero direction entry or incident sum $z$. Thus lengths add over polynomially many moves. Only ordinary unit vertex bounds are needed, including for the second preparation.

== Probabilities and cancellations
The initial core and path distributions have polynomial bits by bounded enumeration and elimination. Proceed chronologically. For each insertion, enumerate the product measure on the inputs read by the decision, sum the available outcomes and divide the prescribed marginal by this probability. The number of inputs, outcomes and successive layers is bounded by absolute constants. For each cancellation event use the same enumeration, counting a hit at either column by a single Boolean test. Thus $h_f$ also has polynomial bit length. Updating the signed packing and quotas requires polynomially many sums of these numbers. Recompute the minimizing knots and interpolation only now. All recovery statistics have polynomial bits.

During fixing, each transfer coefficient is the change in expected totals between two fixed outcomes of one variable. It depends only on the current laws of other colors. Decision functions include the cancellation rule and are never changed. The coefficients therefore have polynomial bits at color entry and remain fixed for each outcome pair throughout that color. Take integer directions by minors and use the common-denominator argument above for all transfers of that color. There are at most $J^2$ colors, an absolute constant. This proves polynomial intermediate bit lengths, including the transfers. This completes the proof of Theorem 1. $square$

#panel[Here $K=2^58$. Since $rho=(2^29+1)/2^29$ is in lowest terms, the denominator of $W=rho^(2K)$ alone takes $29 dot 2^59+1$ bits in an explicit binary fraction. Symbolic expressions avoid writing that integer in the checks. No running-time experiment at the theorem parameters is claimed.]

#pg()
= 14  What gives the strict improvement?
In S4.1 [4] a copy on two endpoints needed a supporting main weight of at least a threshold. When many small labels shared a column with low-price mains, that method first moved the labels through price bands. It paid for correcting the full excess mass before insertion. This imposed a separation of prices on top of the separation for the second row. The guarantee used $kappa=2^(-155)$ in that argument.

Each cancellation here is charged to an accepted copy with marginal $delta x_e$ and $x_e<4delta$. Hall assignment at the lesser of two prices makes the resulting aggregate penalty quadratic in $delta$. The new coefficient $63/2^23$ is obtained with two ordinary support reductions on separate preparations. The quantile estimate does not require a lower bound on the price of a competing plan.

== What each comparison contributes
At our fixed values of $kappa,lambda_0$, suppose a root bound credits $V/q$ before slack charges and the tree law has marginal factor $b$. The coefficient of $V$ contributed by the three-term combination is
$ (2/3)(kappa b/q-lambda_0). $
#table(columns:(1fr,1fr,1fr),inset:6pt,stroke:.4pt+rgb("#c1d9d4"),align:center,
  [*Root divisor*],[*Tree factor*],[*Gain in units of $2^(-23)$*],
  [$4$],[$1/20$],[$-79/40$],
  [$3$],[$1/20$],[$-9/5$],
  [$4$],[$1/4$],[$1/8$],
  [$3$],[$1/4$],[$1$])
The table holds the mixed preparation fixed. A negative entry indicates insufficiency of that numerical certificate with these constants. It proves nothing about the performance of the underlying algorithm.

The four mixed triples on three binary parts indexed by the even-parity strings give a separate obstruction. Take two parts as rows, one as columns. Every two triples meet, yet weight $1/2$ on each is feasible. No uniform multiplier above $1/2$ works on arbitrary mixed labels alone. The improvement here uses the additional projected plans.
The local structure matters quantitatively. Even a uniform retention factor $5/21$ in place of $1/4$, leaving every other charge unchanged, would make the final gain approximately $8.94 dot 10^(-8)$, below $10^(-7)$. This substitution is a sensitivity calculation. It does not specify a replacement local distribution.

A complementary example is a single fresh three-cell row of price $w$. It gives $V=3w$ and $T=R=0$, meeting the root bound. Neither example gives a hardness threshold. Reducing the cost of preserving signed statistics on large components remains a separate algorithmic problem.

#pg()
= References
#set par(justify:false,leading:.66em,spacing:.72em)
#set text(size:10.8pt)
#let bib(n,body)=block(above:10pt,below:10pt)[#grid(columns:(24pt,1fr),[#th[\[#n\]]],body)]
#bib(1)[Z. Liang, S. Li, Y. Chen and Z. Xu. #link("https://doi.org/10.1016/j.jcss.2026.103830")[Complexity and approximation algorithms for fixed charge transportation problems]. _Journal of Computer and System Sciences_ 162 (2026), 103830.]
#bib(2)[_Theory records in thermal transport, stochastic thermodynamics and optimization_, v1.1.0 (2026). #link("https://github.com/lzq49775-lgtm/theory-records/blob/583dacc6e8848dacb10fdeb5f1a47c3d7dd364b9/01-transport/05_Matching/transport.typ")[Chapter 01, 05_Matching, transport.typ].]
#bib(3)[#link("https://github.com/lzq49775-lgtm/theory-records/blob/347499b15b14dd1dad15261b35f61180f64f5195/01-transport/joint-comparison/paper/main.typ")[_A uniform polynomial exponent for source-dependent fixed-charge transportation_]. Supplement S3, v1.3.0 (2026), Sections 2–12.]
#bib(4)[#link("https://github.com/lzq49775-lgtm/theory-records/releases/tag/v1.6.0")[_Below four thirds for transportation with source-dependent fixed charges_]. Project preprint S4.1, v1.6.0.]
#bib(5)[R. L. Brooks. #link("https://doi.org/10.1017/S030500410002168X")[On colouring the nodes of a network]. _Proceedings of the Cambridge Philosophical Society_ 37 (1941), 194–197.]
#bib(6)[Z. Füredi, J. Kahn and P. D. Seymour. #link("https://doi.org/10.1007/BF01303202")[On the fractional matching polytope of a hypergraph]. _Combinatorica_ 13 (1993), 167–180.]
#bib(7)[F. Grandoni, R. Ravi and M. Singh. #link("https://doi.org/10.1007/978-3-642-04128-0_9")[Iterative rounding for multi-objective optimization problems]. ESA 2009.]
#bib(8)[S. Arora, E. Hazan and S. Kale. #link("https://theoryofcomputing.org/articles/v008a006/")[The multiplicative weights update method: a meta-algorithm and applications]. _Theory of Computing_ 8 (2012), 121–164.]
#bib(9)[Y. Chen, S. Li and Z. Liang. #link("https://arxiv.org/abs/2504.18037")[Complexity and approximation algorithms for fixed charge transportation problems]. arXiv:2504.18037 (2025), §4.]
#bib(10)[P. Zhu, G. Chen, Y. Chen and A. Zhang. #link("https://doi.org/10.1016/j.disopt.2024.100875")[On the pure fixed charge transportation problem]. _Discrete Optimization_ 55 (2025), 100875.]
#bib(11)[H. Wang. #link("https://arxiv.org/pdf/2612.12535#page=31")[The approximation complexity of minimum-entropy and concave-cost couplings]. arXiv:2612.12535 (2026), Theorem 1.3 and Corollary 6.2.]
#bib(12)[#link("https://github.com/lzq49775-lgtm/theory-records/tree/v1.8.0/01-transport/quantitative-improvement")[_Priced cancellations in fixed-charge transportation with source fees_]. Project preprint S5, v1.8.0. The proof and companion checks are included in revised form here.]
#bib(13)[Y. H. Chan and L. C. Lau. #link("https://doi.org/10.1007/s10107-011-0451-5")[On linear and semidefinite programming relaxations for hypergraph matching]. _Mathematical Programming_ 135 (2012), 123–148.]
#bib(14)[O. Parekh and D. Pritchard. #link("https://arxiv.org/pdf/1604.00322#page=2")[Generalized hypergraph matching via iterated packing and local ratio]. WAOA 2014, LNCS 8952 (2015), 207–223.]
#v(5pt)
#th[Reproducibility and disclosure.] The companion files give exact arithmetic checks and fourteen Lean lemmas for selected algebraic statements. The full algorithm and its complexity are proved in the text. The checks do not implement a solver at the theorem constants. AI tools assisted with the research, drafting and verification. This manuscript has not undergone peer review.

#th[Attribution.] The article adapts the S5 text [12] (© 2026 the respective rights holders, #link("https://creativecommons.org/licenses/by/4.0/")[CC BY 4.0]). It adds an algorithm guide, proof details, examples and supporting checks. Embedded fonts retain their own licenses.
