#set document(title:"Priced cancellations in fixed-charge transportation")
#let ink=rgb("#162634")
#let sea=rgb("#006762")
#let sans="Arial"
#let lab(body)=text(font:sans,size:8pt,tracking:.5pt,weight:"bold",fill:sea,body)
#set page(paper:"a4",margin:(left:22mm,right:22mm,top:24mm,bottom:23mm),
header:context if counter(page).get().first()>1 [#lab[FIXED-CHARGE TRANSPORTATION #h(1fr) APPROXIMATION ALGORITHMS]#line(length:100%,stroke:.4pt+sea)],
footer:context [#line(length:100%,stroke:.4pt+sea)#lab[RESEARCH SUPPLEMENT S5   /   DECEMBER 2026 #h(1fr) #counter(page).display("1")]])
#set text(font:"Libertinus Serif",size:11.8pt,fill:ink,lang:"en")
#set par(justify:true,leading:.69em,spacing:.86em)
#set math.equation(numbering:"(1)")
#show heading.where(level:1): it=>block(above:0pt,below:10pt)[#text(font:sans,weight:"bold",size:16pt,fill:ink)[#it.body]]
#show heading.where(level:2): it=>block(above:10pt,below:6pt)[#text(font:sans,weight:"bold",size:11pt,fill:sea)[#it.body]]
#show link:set text(fill:sea)
#let th(s)=text(weight:"bold",fill:sea,s)
#let panel(body)=block(width:100%,above:8pt,below:8pt,inset:9pt,fill:rgb("#eff6f5"),stroke:(left:1.6pt+sea),body)
#let pg()=pagebreak()
#let opt=math.op("OPT")

#lab[APPROXIMATION ALGORITHMS   /   PFCT-S]
#v(10pt)
#block[#set par(justify:false,leading:.4em)
#text(size:21pt,weight:"bold")[Priced cancellations in fixed-charge \ transportation with source fees]]
#v(4pt)
#th[Abstract.] In the complete transportation problem with divisible shipments and a fixed charge per positive cell depending only on its row, we obtain a deterministic approximation factor of $4/3-10^(-7)$. The preceding strict bound in this series improved four thirds by $2^(-166)$. We show how to avoid its price-band concentration argument. When inserting a small extra pair, we allow it to displace an inexpensive conflicting plan. A column quantile bounds the cost of this operation, and an assignment from the compressed support controls the sum of those costs. Two additional changes exploit negative benchmark profits and the shape of five-vertex reservations. We give exact constants and account for the bit length of deterministic rounding.

== 1  Result and scope
Let $n$ positive rational supplies $a_i$ and $m$ positive rational demands $b_j$ have equal totals. Every pair is allowed. A nonnegative matrix with these margins costs $sum_i f_i abs({j:x_(i j)>0})$ for nonnegative rational row fees $f_i$. Write $O$ for its minimum. There are no variable fees, capacity restrictions on individual arcs or minimum shipment sizes.

#panel[#th[Theorem 1.] There is a deterministic algorithm returning a feasible matrix of cost at most
$ (4/3-1/10^7)O . $
The number of rational arithmetic operations is strongly polynomial and the bit cost is polynomial. All precision parameters are absolute constants.]

This is the source-fee problem of Liang et al. [1]. Earlier records [2, 3] studied a limiting factor of $4/3$. The previous strict analysis S4.1 [4] introduced protected projections and a third comparison family. We replace its most costly precision requirements. Sections 3–10 derive the replacement steps and the remaining sections complete the proof. The algorithm has very large constants. The result is a paper guarantee, with no claim of feasible deployment at its theorem parameters.

#pg()
= 2  A block and its three benchmarks
Use $H=2^29$, $rho=1+1/H$, $K=H^2$, $W=rho^(2K)$. Order rows by decreasing fee, fixing ties. Defer free rows. Starting at the highest remaining positive fee $q$, take all remaining rows with $rho f_i>=q$ as a tier, assigning each the price $U_i=q$. Repeat. Section 12 groups consecutive tiers so that every block has at most $K$ tiers and its head price satisfies $u<=W f_i$ on every member.

For one block of $n_B$ rows write $u=u_0>dots>u_(L-1)>0$, $u_L=0$, $Delta_t=u_t-u_(t+1)$ for prices and differences. Set $U=sum U_i$, $F=sum f_i$ over its rows. Use any optimal reference table only in the analysis. Such a table exists since feasible costs form a nonempty finite set. A contact is a positive cell. In the fixed order row $i$ has $v_i$ contacts, of which $d_i$ are in columns used earlier. Put
$ V=sum U_i v_i, quad D=sum U_i d_i, quad F<=U<=V. $
At entry the previous $b$ rows have been served, leaving actual balances $0<=c_j<=b_j$. At most $b$ columns are partial, meaning $0<c_j<b_j$. The previous reference rows have $e_b$ cells in $s_b$ columns. Put $E=u e_b$. In the whole reference prefix through tier $t$, count touched columns with positive entry balance as $s_t^*$ and exhausted ones as $l_t$. First appearances give
$ L_0=sum_t Delta_t l_t, quad Q_* =sum_t Delta_t s_t^*=u s_b+V-D-L_0 . $ <count>
Set $B_0=b u+L_0<=E+L_0$. The history and the reference can touch different columns.

== A common entrance
Include the sweep of cost $G$ through columns sorted once in decreasing balance order. Sweep rows in order, sending the smaller remaining margin, advancing both indices on equality. At these same balances compare candidates from three separate families. Keep the cheapest actual shipment and pass only its balances to the next block. No witness is read by the algorithm. Our block target with $Gamma=2^(-23)$ is
$ C_B<=(4/3-Gamma)V+2E+G/H. $ <block>

#pg()
= 3  Credit from discarded profits
A fresh row has $d_i=0$. Use the following temporary reservations from [3, 4]. A deadline is the tier of a specified contact, with sentinel $L$ when missing or beyond this block. Profit is the first price less the sum of deadline prices.

+ *Pairs.* Reserve each fresh one-cell row and its column until the next contact.
+ *Mixed.* For the same start also include the next contact if in this block and in a one-cell row. Expire at the first subsequent contact. Include every fresh two-cell row on its two columns, with separate deadlines at their respective next contacts.

Within each family the reservations are disjoint on both sides. Omit a start using a missing column ($c_j<b_j$) and drop nonpositive profits. Write $A,X$ for the resulting pair and mixed profits, and $Y=A+X$. A mixed plan on one column can project to the original pair at its original deadline when profitable. This option may be identical to the main. Projections have total profit $A$, since extending a one-cell start only delays its deadline.

Let $g_i$ count temporary starts and $h_i$ count deadlines charged to row $i$ in the two families combined, including same-tier events. Define
$ r_i=g_i-h_i-3+v_i+3d_i, quad R=sum_i U_i r_i. $
For fresh rows $g_i=(3-v_i)_+$ and $h_i=0$. Otherwise $g_i=0$, $h_i<=2d_i$. When $v_i=d_i=1$ at most one deadline is paid, by the extension rule. For the remaining repeats $v_i+d_i>=3$. Thus $r_i>=0$.

#panel[Let $T$ be the sum of absolute values of strictly negative temporary profits, before omitting any missing starts. Then
$ Y>=3U-V-3D+R+T-2B_0. $ <ledger>]

Indeed the temporary sum is $sum_i U_i (g_i-h_i)$. Clip at zero first, gaining exactly $T$. Within each family assign each omitted positive start to a distinct missing column at first contact. Partial columns cost at most $b u$, exhausted columns at most $L_0$. This proves @ledger even if missing and negative reservations overlap. Retaining $T$ will improve the root count for the third family.

#pg()
= 4  A three-cell average for small trees
Call rows good if $r_i=0$. Good fresh rows have one, two or three cells and are roots. The only good repeat triples $(v_i,d_i,h_i)$ are $(1,1,1)$ and $(2,1,2)$. For $d_i>=2$, $r_i>=v_i+d_i-3>0$. The same bounds yield $v_i<=4r_i$ and $d_i<=2r_i$ for bad rows.

Attach each good repeat to the root whose deadline it pays. Trace the temporary contacts on its unique old column. A one-cell root can gain two successive one-cell children, or one two-cell child paying both deadlines and introducing a column that starts no reservation. A two-cell root can gain one one-cell child on each column. A three-cell root stands alone. These lists allow omissions. A repeat paying two deadlines on one old column must follow a one-cell root immediately on that column. The groups are disjoint and are trees, since each new column has one first contact. Each has at most four cells.

== The only four-cell shape
Let $P_0$ be the sum of root prices. Up to three cells in a group cost at most three times its root price. A four-cell group has root price $w$ on two columns and one-cell children of prices $p,q$. Its cost satisfies
$ 2w+p+q<=3w+(p+q-w)_+. $
The extra term is exactly the negative part of that root's temporary mixed profit. Different groups use different terms of $T$. Consequently $V<=3P_0+T+4R$. This step also shows that every five-vertex group has exactly three row vertices and two column vertices.

== Truncation
Discard a root using a missing column. Otherwise stop just before the first external contact on an introduced column, the first child introducing a missing column, or the end, whichever comes first. Use the stopping tier as common deadline on every column introduced before the stop. An external contact must be bad, since a good repeat touching the column would belong to this group. Each interrupted group charges at most three times the stopping price, and groups interrupted by one bad row use distinct old columns. Bad rows cost at most $3sum_(i:r_i>0) U_i d_i<=6R$. Missing columns cost at most $3B_0$ by first-contact charging, including discarded roots. Discard nonpositive profits. Thus tree profit satisfies
$ Z>=P_0-6R-3B_0>=V/3-T/3-8R-3B_0. $ <tree>

#pg()
= 5  Generating candidates
For each family enumerate the indicated shapes, labels and deadlines on block rows and positive balances, without using the reference. Each offer $e$ has first price $w_e$, a feasible plan serving its rows, count $k_(e t)$ of active columns at tier end $t$, and prepayment $b_e$ for cells beyond the first in each reserved row. Count each column from its designated introduction tier through the tier before its deadline. Deadlines are at or after the last included row tier. Retain positive profit
$ P_e=sum_t Delta_t k_(e t)-b_e<=w_e. $
For pairs and mixed labels the allowed shapes have one or two rows on one column, or one row on two columns. Use only pairs for the first family. All columns start at the first tier of the label. Fill the later deadline first in a two-column plan, resolving ties consistently. Prepay $w_e$ for this shape and zero for the others. A profitable two-row projection keeps only the first row and expires at the second row tier. Duplicate a one-row pair as its own option.

Trees use the designated cells of Section 4. Prepay $sum_i U_i (v'_i-1)$ where $v'_i$ counts designated cells. At the root $v'_i$ columns are introduced, at each child $v'_i-1$. Hence the profit is the root price less the number of introduced columns times the common deadline price. Permit zero flow on designated cells. Add a dummy row for slack, with access to all offer columns. A feasible plan has an acyclic representative by alternating flow on even cycles until a cell vanishes. Enumerate leaf deletions on allowed cells, sending the smaller residual margin at each step, to find such a plan. Omit a zero dummy.

== Completing a matching
Preallocate the selected plans, then sweep remaining block rows through balances sorted once after preallocation. A local split means $0<c'_j<c_j$ at exit. In an augmented tree plan, a split before sweeping touches the dummy and a real row. Two such columns cannot use the same real neighbor by the four-cycle exclusion. Other shapes split at most one column per offer. The sweep adds at most one if nonempty. Thus at most $n_B$ local splits arise. Each newly partial column is a local split, so the history invariant holds. This accounts separately for inherited partial columns.

#pg()
= 6  Packing and capacity
Let $a(t)$ be block supply through tier $t$, $a_e (t)$ its part in plan $e$, $r_e$ the balances after the plan, and $F_l (c)=sum_j (c_j-l)_+$. Write
$ sigma_t (l)&=s_t l+F_l (c)-a(t), \
 W_(e t)(l)&=k_(e t)l-a_e (t)+F_l (c)-F_l (r_e). $ <test>
For quotas $s>=s^*$ any subset of one reference family satisfies $sum k_(e t)<=s_t$ and $sum W_(e t)(l)<=sigma_t (l)$ for $l>=0$, even with independent projection choices in the mixed family.

Indeed let $J_0$ be the columns of the reference prefix through this tier, with loads $x_j^*$. Previous supply cancels to give
$ sum_(j in J_0)c_j-a(t)=sum_(j in J_0)(b_j-x_j^*)+sum_(j in.not J_0)(b_j-c_j). $
Each offer uses full entry columns $C_e$, with counted subset $K_e subset.eq J_0$. We have
$ a_e (t)+sum_(j in (J_0 ∩ C_e) ∖ K_e) r_(e j) >=sum_(j in J_0 ∩ C_e)x_j^*. $
Before a tree stops, its introduced columns carry exactly its own reference prefix volume. Future columns are outside $J_0$. From the stop onward its full supply and residuals sum to its original capacities. This covers single-column plans too. Between two deadlines of a star, let $a,y$ be reference amounts on earlier and later columns of capacities $C,M'$. The left side is $a+y+C-(a+y-M')_+>=C+y$, covering the prefix load. Other tiers follow the common-deadline argument.

Hence each footprint uses at most its own slack in the cancellation identity. The shared prefix fits in at most $s_t^*-sum k_(e t)$ remaining live columns. The largest $q$ balances sum to $min_(l>=0)(q l+F_l (c))$ for integers $q>=0$ with zero padding. This proves both tests, and the empty subset gives $1<=s_t^*<=M$ for $M$ live columns and $G<=F+Q_*$ by counting sweep crossings.

== Maximum tests
Use fractional matchings $x$ on main footprints. In each count or capacity test take each label's maximum coefficient over omission, main and any projection. The same reference vector passes, since each test separately may choose maximizing options. Check zero and all original and plan residual knots. Between knots use convexity of the maximum, beyond them the count test. Reject negative right sides and screen out individually infeasible labels.

#pg()
= 7  Signed preparation and exact deletion price
Write $P(x)$ and $A(x)$ for total main and available projected profits weighted by $x$. Use objectives $P(x)$ for pairs and trees and $P(x)/2+kappa A(x)$ for mixed, where $kappa=63/2^23$. They are bounded by $U$ by first-row incidence. The witness optima dominate $A,Z,X/2+kappa A$ respectively.

Working masses $y$ use separate labels for mains and additional projected copies. Initially their sum per label is at most $x_e$, so the maximum tests give
$ phi_t (l)=sigma_t (l)-chevron.l y,W_t (l) chevron.r>=0 quad (l>=0). $ <signed>
Call this signed feasibility. For real quotas let $Q=sum_t Delta_t s_t$. Benefit means $chevron.l y,P chevron.r$ less any increase in $Q$ from the initial guess.

#panel[#th[Lemma 2.] Deleting mass $h$ of any pair or mixed plan, including a projected copy, while preserving @signed costs at most $h w_e$ in benefit.]

Indeed all $p$ columns of the plan start together. Before its first tier $W_(e t)(l)>=0$. Thereafter the hinge difference is at least full allocated volume less $p l$, giving $W_(e t)(l)>=-(p-k_(e t))l$. Increase quotas by $h(p-k_(e t))$ from the first tier on. Lost profit and this charge add to
$ h(P_e+p w_e-sum_t Delta_t k_(e t))=h(p w_e-b_e)=h w_e . $
The equality uses $b_e=(p-1)w_e$. Tree deletions will use a different bound. $square$

== One support reduction
For fixed linear dependence of $y$ on $x$, preserve profit and two linear data per tier. Each $phi_t$ is convex because its original hinge coefficients are one minus the column loads of $y$ and residual hinge coefficients are nonnegative. Its last slope is nonnegative by @signed. At a minimizing knot preserve its value and one supporting slope, zero at positive knots or the nonnegative right slope at zero. Fix the interpolation of left and right derivatives throughout the moves. As long as incidence bounds hold the same line certifies @signed everywhere.

Keep tight vertex constraints of $x$ and these at most $r=2K+1$ equalities. On positive coordinates move in a kernel direction to the first zero or new tight vertex, choosing a sign with a decreasing coordinate. Repeat to column independence. No zero reenters.

#pg()
= 8  Charging small copies by a column quantile
For any subset $D'$ of the compressed support, independence gives $abs(D')<=abs(V(D'))+r$ by restricting the matrix to incident vertex rows and the extra equalities. For rank $k$ the whole support has size at most $N=k n_B+r$ since tight vertices number at most $k sum_e x_e<=k n_B$. By Hall's theorem one can assign each supported label to a distinct incident vertex or one of $r$ additional slots.

Fix a set of marked one-column mains with profitable projections and every row priced at least $beta w_e$. Start mixed preparation with
$ y_("main",e)=x_e/2, quad y_("copy",e)=delta x_e quad "on marks", $
using $0<delta<=1/1024$. All other copies have zero mass. Since $1/2+delta<=1$, the working masses satisfy @signed and unit vertex bounds. Apply Section 7 once, preserving this total profit. Below, $x$ denotes the result. Write $c_0=31/32$. For each column $j$ set $p_j=0$ when incident mass is at most $c_0$. Otherwise sort incident mains by decreasing $w_f$ and take the price where cumulative mass first reaches $c_0$. Thus
$ sum_(f:j in C_f, w_f>p_j)x_f<=c_0, quad
 sum_j p_j<=2U/c_0. $ <quantile>
The second inequality charges $c_0 p_j$ to the price-weighted incident mass. Each mixed main has at most two columns. Ties belong to the lower-price side.

Call a mark small if $x_e<4delta$. For its unique column $j(e)$ let $m_e=min(w_e,p_(j(e)))$. The Hall assignment on small marks yields
$ sum_("small " e) m_e<=(1/beta+2/c_0)U+r u . $ <hall>
In fact an assigned row covers $m_e$ at cost at most its price divided by $beta$, a column covers it at cost $p_j$, and each extra slot costs at most $u$.

#panel[#th[Key point.] A small copy may be dropped for its first price per unit. Alternatively, it may displace a main of price at most the column quantile only when actually selected. We pay the cheaper of these two bounds. The total cost is at most
$ 4delta^2 ((1/beta+2/c_0)U+r u). $ <small>
Section 9 proves that these choices can be realized without changing the insertion rules for earlier decisions.]

#pg()
= 9  The cancellation law
Use the mixed main law of Section 10. It deletes some mains early and gives every surviving main marginal $x_e/2$. Also delete early the copies of early deletions. For other small marks with $w_e<=p_(j(e))$, drop their copies using Lemma 2. All remaining copies will receive marginal $delta x_e$.

Color copies greedily with at most $2d$ colors after early deletions, where the remaining main incidence degree is at most $d$. Process colors in order, with no collisions within a color. Use the original sampled mains for every vacancy test, delaying cancellations until all copy decisions have been made. Never conflict with an earlier accepted copy.

+ For $x_e>=4delta$, demand that both endpoints be free of mains. Each has occupation probability at most $1/2$, and the main's own selection occupies both with probability $x_e/2$. Joint vacancy is at least $x_e/2$. Earlier copies conflict with probability at most $2delta(1-x_e)$ by incidence. Availability is therefore at least $x_e/2-2delta(1-x_e)>=delta x_e$.
+ For a remaining small mark require its row free of mains and its column $j$ free of mains priced strictly above $p_j$. Main blocking probability is at most $(1+c_0)/2$ by @quantile. Earlier copies block with probability at most $2delta$. Availability is at least $(1-c_0)/2-2delta>=delta x_e$.

Use a fresh independent coin of bias $delta x_e$ divided by this unconditional availability. All copies have the required marginals. Finally cancel every selected main meeting an accepted copy. Only a small copy can cause cancellation, and only at its column. The result is a matching.

== Payment before deterministic fixing
For each main $f$ compute its unconditional probability $h_f$ of selection followed by cancellation. Reduce its working mass by $h_f$ using Lemma 2. For each outcome, each accepted small copy can hit at most one main and costs at most $p_j$ in this charge. If two copies hit the same main, count the main only once. Taking expectations bounds $sum_f h_f w_f$ by the sum of $delta x_e p_(j(e))$ over these copies. Together with the dropped copies the loss is at most $sum_("small " e)delta x_e m_e$, proving @small.

These payments change $y$ and the quotas before any recovery statistic is chosen. Early deletions retain their original working masses for the later error vector. The probabilities $h_f$ are computed from the initial product law, and are never recomputed as inputs are fixed. The adjusted masses stay nonnegative, since $h_f$ is at most the initial marginal of main $f$. Although a later transfer may make a hit more likely, it keeps the requested totals for the final outputs, which already include the cancellation rule.

#pg()
= 9.1  Two preparations for the same packing
#panel[#th[Lemma 3.] Set $beta_0=2^(-10)$, $lambda_0=15/2^25$. From one mixed packing $x^0$, the better of two benefits before the common rounding loss is at least
$ P(x^0)/2+kappa A(x^0)-lambda_0 U-r u . $ <mixed>]

Partition profitable projections by their main labels. Class 1 consists of all pairs and two-row labels with second price at least $beta_0 w_e$. The remaining two-row labels form class 2. Let $A_1,A_2$ be their respective projected profits weighted by $x^0$. For $i=1,2$ write
$ D_i=4delta_i^2 (1/beta_i+2/c_0). $

+ Mark class 1 and apply Sections 7–9 with $beta_1=beta_0$ and $delta_1=2^(-17)$. Before the separate rounding loss the benefit is at least $P(x^0)/2+delta_1 A_1-D_1 U-4delta_1^2 r u$.
+ Starting again from $x^0$, replace every class 2 main by its projected pair and mark those pairs alone, retaining parallel labels. Use $beta_2=1$ and $delta_2=2^(-10)$. Main footprints shrink and the new maximum tests are implied by the old. Each replaced main loses at most its second price, whereas its projected profit is at least $(1-beta_0) w_e$. The benefit is at least
$ P(x^0)/2+(delta_2-beta_0/(2(1-beta_0))) A_2-D_2 U-4delta_2^2 r u . $

In both runs the compressed objective includes the marked copies. The charge @small is computed from the new support, without assuming preservation of the two classes separately. Combine the two bounds with weights $63/64,1/64$. The resulting coefficients of $A_1,A_2$ are $kappa$ and $(9344/9207)kappa$ respectively. Also
$ (63 D_1+D_2)/64=55631/(31 dot 2^32)=(55631/59520)lambda_0<lambda_0. $
The slot charges together are bounded by $r u$. This proves @mixed. $square$

Each run is completed separately. The same rounding allowance applies to both, so choosing the lower actual cost suffices. The two weights enter the proof alone. The algorithm evaluates both actual costs.

#pg()
= 10  Rounding both ranks by local laws
Set
$ d=ceil(4096H W), quad J=(100d)^(100d^2), quad
 alpha=20 n_B/d+(7+J^3)r. $
For the pair and tree programs apply Section 7 with $y=x$ and $y=x/4$ respectively. For mixed use the preparations of Sections 8–9. We now justify the laws used there and the uniform rounding guarantee.

#panel[#th[Lemma 4.] For any list of at most $r$ signed rational statistics $v$ on individual plan labels, one can deterministically produce a matching $I$ and one vector $eta>=0$ with total mass at most $alpha$ satisfying
$ chevron.l y-I,v chevron.r=chevron.l eta,v chevron.r $ <stats>
for every requested statistic. For mixed, use the adjusted working vector of Section 9 after cancellation charges.]

== Peeling in ranks three and five
Write $k=3$ for mixed mains and $k=5$ for trees. The desired main marginals before cancellation are $x_e/(k-1)$. Delete $x_e<1/d$ permanently, losing at most $N/d$ in main weight, leaving degree at most $d$. A vertex of positive current degree at most $k-1$ marks a heaviest incident label. For the closed conflict neighborhood of this label,
$ x(N[e])<=min(1,(k-1)x_e)+(k-1)(1-x_e)<=k-1 . $ <neigh>
Peel all marked edges simultaneously for later reinsertion. While more than $N/d$ vertices have these degrees, each round peels more than $N/(k d)$ edges, so at most $k d$ rounds suffice. On the remaining edges the support bound of Section 8 gives
$ sum_(v:deg v>k)(deg v-k)<= (k-1)N/d+k r, $
since the incidence sum is at most $k$ times the number of live edges. Delete all live edges at vertices of degree above $k$. Their main mass is bounded by this last sum by incidence feasibility.

Save conflict components of size at most $d$ as cores. In each larger component choose a maximal set of centers at distances greater than $2d$ apart. Disjoint radius-$d$ balls contain at least $d+1$ edges each. Delete the center labels, losing at most $N/d$ more.

#pg()
= 10.1  Why trees admit one quarter
Resume peeling without a stopping threshold outside the saved cores. Each remaining edge in a large component was within distance $2d$ of a center. A vertex losing one edge has at most $k-1$ left and marks until empty. Induction on distance bounds further rounds by $2d(k-1)$. In total there are at most $(3k-2)d$ rounds, with permanent losses in main weight at most
$ (k+1)N/d+k r . $ <permanent>

== Finite cores
We prove the marginal law on a core of maximum incidence degree $k$. Drop zero entries. At a vertex of positive degree at most $k-1$, remove a marked edge, apply induction, and insert on a suitable fraction of unblocked outcomes. By @neigh its neighbors block it with probability at most $1-x_e/(k-1)$. Otherwise every active degree is $k$. Subtract a $k min_e x_e$ share of the uniform $1/k$ vector. Unless already uniform, rescaling gives a feasible vector with smaller support since each active vertex lost exactly that share. It remains to handle uniform weights.

The simple conflict graph on distinct labels has degree at most $k(k-1)$. A clique of $k(k-1)+1$ requires every edge to have $k$ vertices, every incident vertex to have degree $k$, and every pair of edges to meet exactly once. All incident labels belong to this clique, and incidence counting gives exactly as many underlying vertices as labels.

+ For $k=3$, seven mixed triples would use fourteen distinct cross-part pairs, while seven vertices split in two parts offer at most twelve.
+ For $k=5$, the 21 five-vertex trees each have exactly three rows by Section 4. The 63 row incidences cannot partition into degrees five.

By Brooks' theorem [5] on components of maximum degree $k(k-1)$ and greedy coloring below it, $k(k-1)$ colors suffice. A uniform color, allowing empty classes, gives the required uniform marginals. The argument includes parallel labels. Enumerate matchings of each bounded core and solve on independent incidence columns augmented by a row of ones. Minimum positive support is independent by perturbation, so a rational law is found.

== Reinsertion
Take independent core variables. Return peeled edges in reverse rounds, greedily coloring each batch with at most $k d$ colors. Process colors successively. Earlier inserted neighbors were present at marking. By @neigh the vacancy probability is at least $x_e/(k-1)$. If vacant, accept using an independent coin with bias equal to this target divided by the vacancy probability.

#pg()
= 10.2  Simultaneous deterministic fixing
For mixed mains apply the copy decisions and final cancellations of Section 9. For trees the law is already complete. The early lost working mass is at most $4N/d+3r$ by @permanent. For mixed this counts a main and its optional copy together at most $x_e$. For trees divide the main loss bound by four.

== Pairs
Unit edges are isolated. Among $m'$ strictly fractional edges at least $m'-r$ tight vertices are incident, each of degree at least two. Thus $sum_v (deg v-2)_+<=2r$ by subtracting $sum_v min(2,deg v)$ from $2m'$. Remove edges at vertices of degree above two at cost at most $2r$. In each remaining path or even cycle longer than $d$, delete every $d$th edge starting with the first, losing at most $2N/d$ more. On each remaining component alternate left and right intervals of lengths $x_e$ inside the unit interval, using half-open intervals. Adjacent intervals are disjoint. One independent uniform point per component gives the marginals, with a finite law obtained by partition at endpoints.

== Local computation
The two ranks need at most $65d^2$ reinsertion layers, followed in the mixed case by at most $2d$ copy layers and one cancellation layer. Direct dependencies and influences are at most $10d$ in each direction. A returning tree reads at most $5d$ neighboring decisions and its own coin. A main can influence at most $3d$ other mains and $3d$ copies in the mixed case. Each copy affects at most $2d$ further copies and at most $d$ final main outputs at its column. No copy can cancel through a row. A core or pair input directly controls at most $d$ decisions. Counting paths gives at most $J$ inputs per output and $J$ outputs per input, also for any intermediate event. This permits local enumeration of all biases and $h_f$ in chronological order.

Freeze the functions, including the final cancellation rule. Color independent inputs so that no output reads two of one color. At most $J^2$ colors suffice by the conflict degree. Expected statistics under the product law are jointly affine within each color. While more than $r$ inputs of a color have multiple positive outcomes, take $r+1$ of them and two positive outcomes each. Transfer probability within the pairs in a nonzero kernel direction of the changes to the requested totals until a probability vanishes. Each step preserves all expectations. At most $r J^2$ inputs remain undecided. Discard every output reading them, at most $r J^3$. The rest form a fixed submatching of every completion.

#pg()
= 11  A common error vector and actual cost
Use $eta^0$ equal to the working masses on early deletions only. Use $eta^1$ equal to final probabilities on outputs discarded after transfers only. Selected-then-cancelled mass already reduced $y$ and was charged in Section 9. Before transfers the output marginals are exactly $y-eta^0$. After transfers they are $I+eta^1$. Each final discarded output contributes at most one, even if its probability rose. Hence $eta=eta^0+eta^1$ satisfies @stats and its mass is at most $4N/d+3r+r J^3<=alpha$. This proves Lemma 4. $square$

== Choosing the statistics
Suppress the tier index and use the adjusted quotas. At a minimizing knot $l>=0$ of $phi(l)+3alpha l$ write
$ m(v)=bold(1)_(v>l)+z bold(1)_(v=l), quad M(v)=sum_j m(v_j), \
 D_e=M(c)-M(r_e), quad H_e=k_e-D_e, quad
 nu=s+3alpha-M(c)-chevron.l y,H chevron.r. $
Take $z=0$ at zero. Otherwise interpolate with $z in [0,1]$ to make $nu=0$. This supporting slope satisfies $nu>=0$, $nu l=0$. Request one statistic per tier,
$ Z_e=W_(e t)(l)-l H_e=F_l (c)-F_l (r_e)-a_e (t)+l D_e>=-3l . $
Here $0<=D_e<=3$, and the hinge decrease is at least total plan volume less $3l$. Add $g_e=sum_t Delta_t D_(e t)-b_e<=3u$. Use one call to Lemma 4 on these $L+1<=r$ statistics.

Write $c'$ for post-plan balances and $a'$ for shared supply through this tier. Set
$ q=s+3alpha-chevron.l y,H chevron.r-chevron.l I,D chevron.r=M(c')+nu>=0. $
Disjoint plans have additive changes to $F_l$ and $M$. Substituting $a'=a(t)-sum_e I_e a_e (t)$ and using @stats gives
$ q l+F_l (c')-a'=phi(l)+3alpha l+chevron.l eta,Z chevron.r>=0 . $
The left side as a function of the cut has supporting slope $nu$ at $l$. It is therefore nonnegative at every nonnegative cut. The largest $ceil(q)$ balances suffice. In one common descending sweep, extra cells through the tier number at most $max(ceil(q)-1,0)<=q$. First cells pay actual fees, other cells at most their tier prices. Since $H_e=k_e-D_e$, @stats on $g$ gives
$ C_B &<= F+sum_t Delta_t q_t+chevron.l I,b chevron.r \
 &=F+Q+3alpha u-chevron.l y,P chevron.r+chevron.l eta,g chevron.r \
 &<=F+Q-chevron.l y,P chevron.r+6alpha u . $ <cost>
Here the extra term is $chevron.l y-I,g chevron.r=chevron.l eta,g chevron.r$ since $sum_t Delta_t k_(e t)=P_e+b_e$. The $3alpha u$ error for this term is in addition to the same amount for the tier quotas.

#pg()
= 12  Block algorithm and weighted comparison
When $G<=1000H r(J^3+10)u$ find a local optimum. If $f$ is the smallest block fee, the optimum uses at most $min(M,floor(G/f))$ columns. Move its used columns in decreasing entry capacity order to the largest balances. This preserves feasibility and cost. Add a free dummy row for slack, cancel cycles and enumerate leaf deletions on those columns. All leaves send the smaller residual margin. This includes an optimum and ensures the split bound of Section 5. Both dimensions are bounded by $1000H r(J^3+10)W$.

Otherwise try all programs with positive guesses per tier
$ s_t=min(M,floor(j G/(H^4 Delta_t))), quad j=1,dots,H^4. $
Use Section 13 for fractional optimization. Complete each run as above and keep the cheapest actual candidate including the sweep. If $Q_*<=G$, the analysis choice $j=ceil(H^4 Delta_t s_t^* /G)$ gives $s>=s^*$ and initial $Q<=Q_*+G/H^2$ as $L<=K$. Write
$ S=max(A,X/2+kappa A-lambda_0 V,Z/4). $
Fractional optimization costs at most $U/H^2<=2G/H^2$ in any objective. Lemma 3 charges $lambda_0 U<=lambda_0 V$ inside the mixed credit. With $n_B u<=W F<=W G$ and the large-block threshold,
$ (6alpha+r)u=120n_B u/d+(43+6J^3)r u<=(120/4096+6/1000)G/H . $
Since $120/4096+6/1000+3/H<1$, @cost yields
$ C_B<=F+Q_*-S+G/H . $ <common>
In the exact branch this follows from integral reference witnesses by Section 11 with $I=y$, $alpha=0$, since $S<=max(A,X,Z)$. If $Q_*>G$, the sweep suffices as $S<=U<=rho F$ and $F<=G$.

== A direct certificate
For one common history take weights $(1-2kappa)/3,2/3,2kappa/3$ on the three lower bounds for $S$. These are nonnegative and sum to one. The candidates have separate shipments. We obtain
$ S>=Y/3-2lambda_0 V/3+kappa Z/6. $
Use @tree with $B_0<=E+L_0$. By @ledger and @count, $F+Q_*-Y/3<=4V/3+5E/3-(R+T+L_0)/3$. Thus the coefficient gained on $V$ is $kappa/18-2lambda_0/3=Gamma$. Surpluses on $R,T,E,L_0$ are respectively $1/3-4kappa/3,1/3-kappa/18,1/3-kappa/2,1/3-kappa/2$, all nonnegative. Combining with @common proves @block.

#pg()
= 12.1  Shifting and final margin
Between successive global tier prices $q_j,q_(j+1)$ increase position, starting at zero, by
$ g_j=max{a in {1,dots,K}:rho^a q_(j+1)<=q_j}. $
For each shift $s=0,dots,K-1$ group positions $y$ by $floor((y-s)/K)$. Every gap is positive. Internal gaps are below $K$, and $q_j/q_(j+1)<rho^(g_j+1)$ there. Their sum is at most $K-1$. Including rounding of the last fee gives $u<=rho^(2K) f_i$ for every member and at most $K$ tiers per block.

A gap is cut in exactly $g_j$ shifts. Each reference cell in tier $k$ contributes to later block heads with mean at most
$ 1/K sum_(j>=k) g_j q_(j+1) <= 1/(K(rho-1))sum_(j>=k)(q_j-q_(j+1)) <= rho f_i/H $
by Bernoulli's inequality, summing over existing gaps. Thus the mean sum of $E$ is at most $xi O$ for $xi=rho/H$. Each shift uses its own actual history. On it $sum V<=rho O$ and $G<=F+V+E$ by Section 6. Complete free rows by a sweep, possible by balance and complete adjacency. All-free inputs cost zero directly. Return the cheapest shift. Summing @block gives a factor
$ B=(4/3-Gamma)rho+2xi+(1+rho+xi)/H . $
With $h=1/H$ the exact margin is
$ 4/3-B=Gamma(1+h)-16h/3-4h^2-h^3
  =50728546299338031101/464227514732017603087171584 . $
It exceeds $1/10^7$. This proves the approximation assertion.

== Limits of the comparison
A block consisting of a single fresh three-cell row gives $V=3w$ and $T=R=0$, attaining the new root coefficient. One two-cell root followed by a single-cell child on each column at the same price gives $V=4w$ and $T=w$. The correction in Section 4 is needed. These examples concern the comparison only. Neither gives an approximation threshold for the underlying problem.

#pg()
= 13  Constructibility and arithmetic count
== Fractional routine
After screening drop zero right sides. Normalize remaining constraints to one, with matrix $B'$ of $m_0$ rows and entries in $[0,1]$. Every column has a unit entry by incidence. Empty programs return zero. For objective vector $p$ start counts $h=0$, row weights $w_i=1$, $zeta=1/(2H^2)$. Choose a column maximizing $p_e / lr(chevron.l w,B'_e chevron.r)$ and record
$ T'=(sum_i w_i)p_e / lr(chevron.l w,B'_e chevron.r). $
This bounds the optimum by multiplying the ratio inequalities by any feasible packing and summing. Increment $h_e$, update each $w_i$ by the factor $1+zeta B'_(i e)$, and repeat until $R'=max_i (B'h)_i>=m_0/zeta^2$. Return $h/R'$. Total load grows by at least one each step, giving at most $ceil(m_0^2/zeta^2)$ updates. For the smallest recorded bound $T_*$,
$ (zeta-zeta^2/2) R'<=log sum_i w_i<=log m_0+zeta lr(chevron.l p,h chevron.r) / T_* . $
Use $log(1+x)>=x-x^2/2$ for the maximum-load row. Each total weight multiplier is $1+zeta p_e/T'$. The relative loss is at most $zeta/2+log(m_0)/(zeta R')<=3zeta/2<1/H^2$.

== Enumeration and ordering
All parameters are absolute constants. For each of $K$ shifts, process at most $n$ blocks. A large block has at most $(H^4)^K$ guesses per family. Each offer uses at most five vertices and contributes at most three residual knots. Deadlines, leaf search per offer, core laws, local outcome tables, input colors and exact-branch dimensions are bounded independently of the input. Prices and cumulative masses determine the quantiles by sorting. The Hall assignment is only used for analysis. All ties may be resolved in fixed order.

The monetary floors are capped by $M$ and computed by comparisons. Positions are bounded by $n K$ so shift indices can also be found by comparisons. Each support move adds a tight row or drops a coordinate. Each probability transfer deletes an outcome. These observations and rational elimination prove a strongly polynomial arithmetic count. They do not depend on the number of bits in a fee ratio.

#pg()
= 13.1  Intermediate bit lengths
Clear the amount denominators once by their product and treat fees separately in the same way. The two products have polynomial bit length. Actual shipments use integral amounts in the resulting scale by leaf construction and sweeping. Only actual residual balances pass between blocks. Guesses and normalized packing entries are sums and ratios of polynomially many such quantities and fixed constants. Multiplicative weights are products of polynomially many fixed rational factors.

Within a support reduction the equalities are fixed. Clear their denominators and use integer kernel directions given by minors, of polynomial bit length by determinant bounds. Elimination may use ratios of minors. From a common denominator $D$ for coordinates and bounds, a boundary move needs at most $D abs(z)$ as a common denominator for some nonzero direction entry or incident sum $z$. Thus lengths add over polynomially many moves. Only ordinary unit vertex bounds are needed, including for the second preparation.

== Probabilities and cancellations
The initial core and path distributions have polynomial bits by bounded enumeration and elimination. Proceed chronologically. For each insertion, enumerate the product measure on the inputs read by the decision, sum the available outcomes and divide the prescribed marginal by this probability. The number of inputs, outcomes and successive layers is bounded by absolute constants. For each cancellation event use the same enumeration, counting a hit at either column by a single Boolean test. Thus $h_f$ also has polynomial bit length. Updating the signed packing and quotas requires polynomially many sums of these numbers. Recompute the minimizing knots and interpolation only now. All recovery statistics have polynomial bits.

During fixing, each transfer coefficient is the change in expected totals between two fixed outcomes of one variable. It depends only on the current laws of other colors. Decision functions include the cancellation rule and are never changed. The coefficients therefore have polynomial bits at color entry and remain fixed for each outcome pair throughout that color. Take integer directions by minors and use the common-denominator argument above for all transfers of that color. There are at most $J^2$ colors, an absolute constant. This proves polynomial intermediate bit lengths, including the transfers. Theorem 1 follows. $square$

#panel[Here $K=2^58$. Since $rho=(2^29+1)/2^29$ is in lowest terms, the denominator of $W=rho^(2K)$ alone takes $29 dot 2^59+1$ bits in an explicit binary fraction. Symbolic expressions avoid writing that integer in the checks. No running-time experiment at the theorem parameters is claimed.]

#pg()
= 14  Where the previous loss occurred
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
A negative entry indicates insufficiency of that numerical certificate with these constants. It proves nothing about the performance of the underlying algorithm.

The four mixed triples on three binary parts indexed by the even-parity strings give a separate obstruction. Take two parts as rows, one as columns. Every two triples meet, yet weight $1/2$ on each is feasible. No uniform multiplier above $1/2$ works on arbitrary mixed labels alone. The improvement here uses the additional projected plans.

== Precision dependence
Both analyses use $K=H^2$ and $W=(1+1/H)^(2K)$. Since $2^H<=W<=exp(2H)$ for $H>=2$, reducing $H$ from $2^172$ to $2^29$ reduces the scale of $log W$ by more than forty orders of magnitude. The exponential dependence and the subsequent much larger constants remain.

#pg()
= References and provenance
#set par(justify:false,leading:.8em,spacing:1em)
#let bib(n,body)=block(above:14pt,below:14pt)[#grid(columns:(25pt,1fr),[#th[\[#n\]]],body)]
#bib(1)[Z. Liang, S. Li, Y. Chen and Z. Xu. #link("https://doi.org/10.1016/j.jcss.2026.103830")[Complexity and approximation algorithms for fixed charge transportation problems]. _Journal of Computer and System Sciences_ 162 (2026), 103830.]
#bib(2)[_Theory records in thermal transport, stochastic thermodynamics and optimization_, v1.1.0 (2026). #link("https://github.com/lzq49775-lgtm/theory-records/blob/583dacc6e8848dacb10fdeb5f1a47c3d7dd364b9/01-transport/05_Matching/transport.typ")[Chapter 01, 05_Matching, transport.typ].]
#bib(3)[#link("https://github.com/lzq49775-lgtm/theory-records/blob/347499b15b14dd1dad15261b35f61180f64f5195/01-transport/joint-comparison/paper/main.typ")[_A uniform polynomial exponent for source-dependent fixed-charge transportation_]. Supplement S3, v1.3.0 (2026), Sections 2–12.]
#bib(4)[_Below four thirds for transportation with source-dependent fixed charges_. Research supplement S4.1 (2026), frozen Typst source SHA-256 #linebreak()
#text(size:8.3pt)[#raw("8867857b3287234b0be93c719ad2146d2e358360a057533ce741fd16f15cf125")].]
#bib(5)[R. L. Brooks. #link("https://doi.org/10.1017/S030500410002168X")[On colouring the nodes of a network]. _Mathematical Proceedings of the Cambridge Philosophical Society_ 37 (1941), 194–197.]
#bib(6)[Z. Füredi, J. Kahn and P. D. Seymour. #link("https://doi.org/10.1007/BF01303202")[On the fractional matching polytope of a hypergraph]. _Combinatorica_ 13 (1993), 167–180.]
#bib(7)[F. Grandoni, R. Ravi and M. Singh. #link("https://doi.org/10.1007/978-3-642-04128-0_9")[Iterative rounding for multi-objective optimization problems]. ESA 2009.]
#bib(8)[S. Arora, E. Hazan and S. Kale. #link("https://theoryofcomputing.org/articles/v008a006/")[The multiplicative weights update method]. _Theory of Computing_ 8 (2012), 121–164.]

== Earlier and new arguments
We use the history, packing, compression, signed recovery and shifting ideas of [2–4]. The neighborhood principle, pair rounding and packing updates draw on [6–8]. This supplement retains negative profits as a credit, proves the exact deletion price and quantile bound, permits delayed cancellations and extends the local rounding law to the shapes of rank five. The specialized arguments are included here. The supplementary proofs and tests cover selected interfaces. No peer-review status is implied.
