#set document(title:"Below four thirds for transportation with source-dependent fixed charges")
#let ink=rgb("#162634")
#let sea=rgb("#006762")
#let sans="Arial"
#let lab(body)=text(font:sans,size:8pt,tracking:.5pt,weight:"bold",fill:sea,body)
#set page(paper:"a4",margin:(left:22mm,right:22mm,top:24mm,bottom:23mm),
header:context if counter(page).get().first()>1 [#lab[FIXED-CHARGE TRANSPORTATION #h(1fr) APPROXIMATION ALGORITHMS]#line(length:100%,stroke:.4pt+sea)],
footer:context [#line(length:100%,stroke:.4pt+sea)#lab[RESEARCH SUPPLEMENT S4.1   /   DECEMBER 2026 #h(1fr) #counter(page).display("1")]])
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
#let supp=math.op("supp")
#lab[COMBINATORIAL OPTIMIZATION   /   PFCT-S]
#v(9pt)
#block[#set par(justify:false,leading:.38em)
#text(size:21pt,weight:"bold")[Below four thirds for transportation \ with source-dependent fixed charges]]
#v(4pt)
#th[Abstract.] In a complete transportation network with divisible flow, a source pays a fixed fee for each destination that it serves. We give a deterministic polynomial-time approximation strictly below $4/3$ for positive balanced rational margins and nonnegative rational fees. The improvement is small and the algorithm has extremely large constants.

Two difficulties occur at the limiting factor of the earlier analysis. The bound for rank-three matching can be sharp, but a reservation for two sources has a useful smaller alternative. We first concentrate part of a fractional solution on fewer columns while preserving only a few signed statistics. This lets us insert the smaller alternative on vacant endpoints in addition to the usual half marginals. A second argument partitions rows with no counting slack into trees of at most four cells. A weighted sum of three bounds on the same block cost lets the weaker rounding guarantee for trees contribute to a strict gain.

== 1  Result and approach
There are $n$ rows with supplies $a_i>0$, $m$ columns with demands $b_j>0$, and $sum_i a_i=sum_j b_j$. Every row can ship to every column. A feasible nonnegative matrix has precisely these margins. Its cost is $sum_i f_i abs({j:x_(i j)>0})$ with $f_i>=0$, independent of the amounts shipped. All data are rational. Write $O$ for minimum cost.

#panel[#th[Theorem 1.] There is a deterministic polynomial-time algorithm returning a feasible matrix of cost at most
$ (4/3-2^(-166)) O. $
The arithmetic count is strongly polynomial, with absolute constants. The bit cost is polynomial in the binary input size.]

This is the source-fee case of Liang et al. [1]. The public research record [2] proposed a limiting factor of $4/3$. The earlier supplement S3 [3] derives this limit with a uniform input exponent. We reuse its joint comparison, expenditure grid, signed recovery and local random variables. Sections 3–4, 7–10 and 12 supply the additional arguments for a strict improvement. The derivation here is self-contained. The algorithm changes the packing and rounding procedures of S3. Its guarantee does not apply to the earlier software. Neither optimality of the ratio nor practical running time is claimed.

#pg()
= 2  Histories and the target at one block
Fix $H=2^172$, $rho=1+1/H$, $K=H^2$ and $W=rho^(2K)$. Order rows by decreasing fee, resolving ties deterministically. Defer all free rows until the end. Balance and complete adjacency permit an arbitrary sweep then, also if every fee is zero. Form a tier at the highest remaining positive fee $q$ by taking the remaining rows with $rho f_i>=q$. Give each its tier price $U_i=q$. Continue until all positive rows have prices. Section 12 partitions consecutive tiers into blocks of at most $K$ tiers with head price $u<=W f_i$ for each member.

In a block $B$ of $n_B$ rows, let $u=u_0>dots>u_(L-1)>0$ be its prices, $u_L=0$, $Delta_t=u_t-u_(t+1)$. Write $U=sum_(i in B) U_i$ and $F=sum_(i in B) f_i$. Use a fixed optimal reference table only for analysis. It exists by finiteness of the support choices. In each reference row $i$, write $v_i$ for the number of positive cells and $d_i$ for the number on columns used earlier. Set
$ V=sum_(i in B) U_i v_i, quad D=sum_(i in B) U_i d_i. $
If the previous $b$ rows have $e_b$ reference cells on $s_b$ distinct columns, put $E=u e_b$.

At block entry the actual balances $c_j$ lie in $[0,b_j]$, with at most $b$ partial columns ($0<c_j<b_j$). Previous supplies are met. Only positive balances are used for allocation. Let $M$ count them. At tier end $t$ count the columns used by the whole reference prefix, including previous blocks. Let $s_t^*$ count those with positive entry balance and $l_t$ those with zero balance. Counting first appearances gives
$ L_0=sum_t Delta_t l_t, quad Q_* = sum_t Delta_t s_t^* = u s_b+V-D-L_0. $ <counts>
Let $G$ be the cost of sweeping the block rows in order through columns sorted once by decreasing balance. This is always an available candidate. We will prove a block estimate with $gamma=2^(-165)$,
$ C_B <= (4/3-gamma)V + 2 E + 4G/H. $ <target>

#th[History step.] A local split is a column with $0<c'_j<c_j$ at exit. Every newly partial column is a local split. We guarantee at most $n_B$ local splits, so at most $b+n_B$ partial columns remain. A sweep alone splits at most one column. Start each shift with original demands. Within it pass only the cheapest candidate's actual exit balances to the next block. Here and below, sweeping means sending the smaller of the current remaining supply and balance and advancing each exhausted index, including both in a tie.

#pg()
= 3  Three comparisons on one history
Call a row fresh if $d_i=0$. A contact is a positive reference cell. A deadline is the tier of a specified contact, with sentinel $L$ for absence or after this block. Begin with the following two families from [3], temporarily including nonpositive profits and ignoring the entry balances.

+ *Pair family.* For each fresh one-cell row reserve the row and column until the next contact with the column.
+ *Mixed family.* For that same row, include the next contact if it lies in this block and belongs to another one-cell row. Expire at the next contact after the included rows. Also reserve every fresh two-cell row on its two columns, expiring separately at their respective next contacts.

Each family is disjoint on rows and columns. The profit of such a reservation is its first price less the sum of deadline prices. Call a column missing when $c_j<b_j$. Omit starts using a column with $c_j<b_j$ and discard nonpositive profits. Call the resulting profits $A$ and $X$, respectively, and $Y=A+X$. Each surviving mixed reservation starting on one column has an option called its *projection*. Take the original pair, with its original deadline, if profitable. When the main reservation is a pair this option is identical. Projection profits sum to exactly $A$, since a profitable original pair also survives in the mixed family.

== Keep the slack in the row count
For the temporary families let $g_i$ count starts and $h_i$ count deadline events charged at row $i$. Count a deadline at its contact row even within a single tier. Define
$ r_i=g_i-h_i-3+v_i+3d_i, quad R=sum_(i in B) U_i r_i, quad B_0=b u+L_0. $
A fresh row has $g_i=(3-v_i)_+$ and $h_i=0$. A repeat pays at most twice per old column. If $d_i=v_i=1$ it pays at most once, because a pair expiring there is extended in the mixed family. Thus $r_i>=0$, using $v_i+d_i>=3$ for all other nonfresh rows. One missing column witnesses each omitted start, with distinct witnesses within each family. A partial witness costs at most $u$, and an exhausted one is counted in $L_0$ from first contact. Hence
$ Y >= 3U-V-3D+R-2B_0. $ <ledger>
This is the joint comparison of [3] with its nonnegative integer remainders retained. Their use below is essential when the two families carry little profit.

#pg()
= 4  When the two comparisons carry little profit
#panel[#th[Lemma 2.] A third family of disjoint reservations of at most five vertices each has profit
$ Z>=V/4-7R-3B_0. $ <third>]

Call a row good when $r_i=0$. The good fresh rows are the roots, with one, two or three cells. The only good nonfresh triples $(v_i,d_i,h_i)$ are $(1,1,1)$ and $(2,1,2)$. Indeed for $d_i>=2$ we have $r_i>=v_i+d_i-3>0$. Every bad row satisfies $v_i<=4r_i$ and $d_i<=2r_i$ by these same inequalities and the fresh formula.

Attach each good nonfresh row to the root whose deadline it pays. A one-cell root can have a one-cell second row and then a one-cell third row. Alternatively the second row uses the old column and a new column, paying both deadlines at once. This new column starts no further reservation. A two-cell root can have one one-cell child on each column. A three-cell root has no children. These lists may be truncated or have missing children. They follow by tracking contacts in the temporary families. In particular a double payment on a single old column must be the first repeat after a one-cell root. No other root can claim the same child.

The groups are vertex-disjoint trees with at most four cells on at most five vertices, since every column enters at its first contact. Thus the sum of root prices is at least $(V-4R)/4$ by monotonicity of prices. Process the groups in row order, with the following stopping rules.

+ Discard a root using a missing column. Otherwise stop the group immediately before its first external contact on any column already introduced. Such a contact must be a bad row. A good repeat on this column would be attached to this very root.
+ Also stop just before any child introducing a missing column. Use the earliest of these stops and the block end. Include only rows before the stop, and give all introduced columns the same deadline, the tier of the stop.

A group earns its root price less its number of introduced columns times the deadline price, as verified in Section 5. Discard nonpositive profits. Missing columns cost at most $3B_0$ including discarded roots, charged once each at first contact. Bad contacts cost at most $3sum_i U_i d_i bold(1)_(r_i>0)<=6R$, since each interrupted group needs its own old column. This proves @third. $square$

#pg()
= 5  From reference groups to computable offers
Use a separate packing problem for each family. Enumerate all shapes and deadlines of Sections 3–4 on block rows and positive columns, without consulting the reference. Every offer $e$ specifies rows, columns, a plan serving its rows under the column bounds, a count $k_(e t)$ at each tier end and a prepayment $b_e$. Keep positive profit
$ P_e=sum_t Delta_t k_(e t)-b_e. $
All shapes have at most three columns. Write $w_e$ for the first row price. In all cases $P_e<=w_e$ and $b_e>=0$.

For the first two families use one row and one column, two rows and one column, or one row and two columns, restricting the first family to pairs. Count each column from the first included row's tier through the tier before its deadline. Deadlines are at or after the last included tier. Single-column plans are forced. For two columns fill the later deadline first, using fixed ties. Prepay $w_e$ only for this two-column shape. A two-row offer has the projected pair ending at the second row tier if profitable. Use the identical option for a one-row pair. Disjointness tests use the full main footprint.

For the third family enumerate the trees listed in Section 4, with designated cells in row order. Count each introduced column from its first tier until just before the common deadline at or after the last tier. Prepay $sum_i U_i (v'_i-1)$ over included rows with $v'_i$ designated cells each. First appearances number $v'_i$ at the root and $v'_i-1$ thereafter. This proves the profit formula in Lemma 2. Require a feasible plan on the designated cells, allowing zero amounts. Find one by adding a dummy row for slack on the offer columns and enumerating leaf deletions with allowed cells. A feasible plan has an acyclic representative by cycle cancellation. Keep an acyclic augmented solution. Designated counts and prepayments remain unchanged.

== Completing disjoint offers
Allocate their plans, then sweep all remaining block rows in order through balances sorted once after preallocation. A local split in an augmented forest is adjacent to the dummy and a real row. Two such columns cannot use the same real neighbor, since that gives a four-cycle. The other shapes split at most one column per offer. A nonempty sweep adds at most one. The number of local splits is therefore at most $n_B$. The prepayments cover all actual extra cells on reserved rows. Empty shared supply needs no sweep.

#pg()
= 6  Subset feasibility and the packing programs
Write $a(t)$ for the block supply through tier $t$, $a_e (t)$ for its part in offer $e$, and $r_e$ for balances after the plan, unchanged off the offer. Put $F_l (c)=sum_j (c_j-l)_+$. For a quota vector $s$ write
$ sigma_t (l)&=s_t l+F_l (c)-a(t), \
 w_(e t)(l)&=k_(e t)l-a_e (t)+F_l (c)-F_l (r_e). $ <tests>
The indexed function $w_(e t)$ is distinct from price $w_e$. For any subset of one reference family, including any choices of projections in the mixed family, its signed tests $sum w_(e t)(l)<=sigma_t (l)$ and counts $sum k_(e t)<=s_t$ hold for $s>=s^*$. All families use the same table, entry balances and quota witness. The subset claim applies separately within each family.

Indeed, let $J$ be all columns touched through this tier by the reference prefix and $x_j$ their reference loads. Previous supplies cancel to give
$ sum_(j in J)c_j-a(t)=sum_(j in J)(b_j-x_j)+sum_(j in.not J)(b_j-c_j). $
After preallocation remove counted columns from $J$. For offer columns $C_e$ and counted subset $K_e$ we have $K_e subset.eq J$ by first appearances, and claim
$ a_e (t)+sum_(j in (J ∩ C_e) ∖ K_e) r_(e j) >= sum_(j in J ∩ C_e) x_j . $
Before a group's stop, the right side equals its own prefix supply. Future columns are outside $J$. From the stop onward all its rows are present and its volume plus remaining balances equals total original capacity on its columns. This also covers single-column shapes. For a two-column star between deadlines, let original row volumes be $a,y$ on the earlier and later columns of capacities $C,M'$. Prefix volume is at most $C+y$. The plan covers it since
$ a+y+C-(a+y-M')_+ >= C+y . $
Since $c_j=b_j$ on these disjoint footprints, the loss in live capacity minus the removed supply is bounded by their own slack in the cancellation identity. The remaining shared supply fits in at most $s_t^*-sum_e k_(e t)$ remaining live columns of $J$ after preallocation. The largest-sum identity $sum_("largest " q)c_j=min_(l>=0)(q l+F_l (c))$ for integer $q>=0$ with zero padding proves the tests. The empty subset gives $1<=s_t^*<=M$ and $G<=F+Q_*$ by pricing within-row crossings.

== A stronger mixed program
Maximize a positive linear objective over nonnegative $x$ with total incident main weight at most one at each vertex. For every count and test use a column coefficient equal to the maximum of zero and the coefficients of the main and any projected plan. Right sides are $s_t$ and $sigma_t (l)$. The same reference main vector passes every test. For each inequality independently, choose its maximizing option or omit that offer. Every projection fits inside the main footprint. Test zero and all original and plan balance knots. Between knots use convexity of the maximum, and beyond the last use the count constraint. Reject negative right sides and screen out offers violating any inequality alone.

#pg()
= 7  Signed feasibility under changes of support
Fix
$ theta=2^(-10), quad kappa=2^(-155), quad gamma=kappa theta, quad r=2K+1. $
For a packing $x$ write $P(x)$ for total main profit and $A(x)$ for total projected profit, both weighted by $x$, with unavailable options priced at zero. The linear objectives in the three programs are respectively
$ P(x), quad P(x)/2+kappa A(x), quad P(x). $
All are at most $U$ by first-row incidence. At any $s>=s^*$ their optima dominate $A$, $X/2+kappa A$ and $Z$ by Section 6.

A working vector $y$ assigns nonnegative mass to individual plans. A main offer and a separate copy of its projection may both have mass. Initially the sum assigned per offer is at most $x_e$. The maximum tests then give, at every tier and every $l>=0$,
$ phi_t (l)=sigma_t (l)-chevron.l y,w_t (l) chevron.r >=0. $ <signed>
Call this signed feasibility. Subsequent changes need only @signed and plan vertex loads at most one. For real quotas put $Q=sum_t Delta_t s_t$. We measure benefit as $chevron.l y,P chevron.r$ less any increase of $Q$ over its initial value.

#th[Deletion rule.] Removing mass $h$ of a plan on $p$ columns costs at most $(p+1) h w_e$ in benefit. In fact $w_(e t)(l)>=0$ before its first tier, and $w_(e t)(l)>=-p l$ thereafter. The hinge difference is at least the full allocated volume less $p l$. Add $p h$ to quotas from the first tier on. This preserves @signed, and costs $p h w_e$ besides the lost profit.

== Compression with few equalities
While $y$ is a fixed linear function of the variables being moved, preserve its profit and two quantities per tier. The function $phi_t$ is convex, as each original hinge has coefficient $1-sum_(e:j in e)y_e>=0$, and residual hinges have nonnegative coefficients. Its last slope is nonnegative by @signed. At one minimizing knot, keep its value and a supporting slope zero at positive knots or nonnegative at zero. Use the same interpolation of left and right derivatives throughout the move, taking the right derivative at zero. These are linear equalities up to constants. Convexity continues whenever column loads of $y$ stay at most one, so the supporting line still proves @signed on the entire half-line.

#th[Why keep the slope?] Consider one unit-price tier with balances $(1,2,3)$, supplies $(1,1,3)$ and quota three. Give both unit rows pair plans with sentinel deadlines. Using columns one and two gives deficits $(0,0,0)$ at cuts $1,2,3$. Moving the second plan to column three preserves profit and the value at the minimizing cut one, but gives $(0,-1,0)$. Each individual plan passes screening.

#pg()
= 8  Extracting a gain from projected pairs
Impose the specified incidence bounds on $x$. Preserve current tight rows and the fixed equalities of Section 7. Move on positive coordinates in a kernel direction to the first zero or new tight row, choosing the sign to decrease some coordinate. Repeat to independence. No zero reenters. For every subset $T$ of the final support,
$ abs(T)<= abs({"incident tight vertices of " T}) + r . $ <rank>
Indeed only these vertex rows and the extra equalities can contribute to rank there. For ordinary unit bounds and rank at most $k$, the entire support has size at most $k n_B+r$, by summing tight loads. In particular each supported edge can be assigned injectively to an incident vertex or one of $r$ extra slots by Hall's theorem.

#panel[#th[Lemma 3.] From a mixed packing $x^0$ obtain signed feasible plans of benefit at least
$ P(x^0)/2+kappa(A(x^0)-theta U)-4r u . $ <boost>
The main labels form a fractional matching $x$ on independent restricted columns as above, satisfying @rank. Each main has mass $x_e/2$. Selected projected copies have additional mass $delta x_e$, with $x_e>=tau$, $delta=tau/8$, and $tau>=2^(-138)$.]

If $A(x^0)<theta U$, compress with mains alone and no selected copies. Otherwise call a mark a one-column main with profitable projection. We first treat a set of marks of projected profit at least $theta U/2$, with every row in each mark priced at least $beta w_e$. Use $beta=2^(-77)$ or $1$. Denote the starting fractional matching in this step by $x^o$. We shall achieve benefit
$ P(x^o)/2+2^(-77) beta U-4r u . $ <local>
The step needs the maximum tests only for the main and its designated option.

== Two kinds of marks
Set $a=theta/4$ and $Lambda=2^42/beta$. At the unique column $j$ of a mark $e$ look at the sum of $x^o_f$ over *all* mains containing $j$ with $w_f>=w_e/Lambda$. Call the mark regular if the sum is at least $1/4$, light otherwise. Choose one class of projected profit at least $a U$ as targets. Put $C=Lambda$ for regular targets and $C=1/beta$ for light targets. Set
$ tau=a/(128 C), quad delta=tau/8. $
Give every main mass $x^o_e/2$, and every target an additional projected copy of mass $delta x^o_e$. This gives @signed and initial benefit at least $P(x^o)/2+delta a U$.

#pg()
= 8.1  Concentration on columns
We first obtain a compressed main matching, before removing any small projected copies, with
$ sum_("supported targets " e) w_e <= 10 C U+3r u . $ <weight>
For regular targets use ordinary compression with the two masses proportional to $x_e$. Assign targets as in @rank. Those assigned to rows cost at most $U/beta$. For each column receiving a target of price $w_e$, its original price-weighted incident load is at least $w_e/(4 Lambda)$. Summing gives at most $8 Lambda U$ in assigned prices since each main meets at most two columns and $sum_e w_e x^o_e<=U$. The extra slots cost at most $r u$.

For light targets, we must first limit the total price of the columns where they survive. Divide the targets of positive initial mass into bands $(h/2,h]$ for $h=u,u/2,u/4,dots$ by first price. Process nonempty bands in decreasing order. Columns are initially open. In one band move only the band targets on open columns. Freeze all other variables. Maintain the global unit bounds on main rows. At each open column bound the *moving* load by $1/2$. It starts below $1/4$, by lightness of the cheapest moving target there. Apply the compression of Section 7 with these incidence rows. Close every open column with a surviving moving target.

On an open column all earlier changes merely removed targets. At closure the total main load is at most $3/2$ and never changes in later bands, because every moving target uses only one column. Thus throughout this procedure each column of $y$ has load at most $(1/2+delta)3/2<1$. This verifies the convexity assumption even during temporary violations of the main column bounds. The same equalities from Section 7 work in every band.

Charge each closed column its closing $h$. There are at most as many closures as positive moving variables in the band. By independence their number is at most the number of active rows plus the number of tight moving columns plus $r$. Row $i$ can be active only for $h<2U_i/beta$, with total such $h$ at most $4U_i/beta$. Each tight moving column has final band mass $1/2$ at prices above $h/2$. Charging four times this weighted mass covers $h$, and those entries freeze permanently. Since row bounds hold, their total charge is at most $4U$. Finally $sum h<=2u$ over bands. Thus
$ sum_("closed " j) h_j <= (4/beta+4)U+2r u. $ <closure>
No open column now has a target. On a closed column every surviving target costs at most its closing price, including targets frozen in lower bands.

#pg()
= 8.2  Paying for excess and small copies
On each closed column $j$, let $w_*$ be the cheapest original moving price in the closing band. Original mass at prices at least $w_* /Lambda$ was below $1/4$. Including the new band mass, less than $3/4$ of main load there can now be at these prices. Reduce the main load to at most one by removing mass at lower prices, also reducing any associated copies proportionally. Process columns in any order. Earlier removals only help. Excess is bounded by the new band load, whose unit prices are at least $w_*$. The sum of removed main mass times its price is thus at most $U/Lambda$ by the row bounds before repair. The deletion rule costs at most $3U/Lambda$ including any copies.

Compress again using ordinary unit vertex bounds at the enlarged quotas, choosing supporting lines anew. Support only shrinks. Assign the surviving targets to rows, columns or slots as before. The row charge is at most $U/beta$, the column charge is bounded by @closure and the last charge is at most $r u$. This proves @weight for light targets.

== Keeping large copies
For each surviving target with $x_e<tau$ remove just its projected copy. By @weight the deletion rule costs at most
$ 2 delta tau(10 C U+3r u) <= (20/128) delta a U + 4r u. $
For light targets the prior repair cost is at most $3U/Lambda=3 delta a U/256$. Regular targets required no repair. At least $delta a U/2-4r u$ of additional benefit remains. Since $delta a/2>=2^(-77) beta$, this gives @local, with @rank still holding on main labels.

== Reducing to comparable row prices
First try all marks with $beta_0=2^(-77)$. If their projected profit is at least $theta U/2$, @local implies @boost because $A(x^0)<=U$ and $2^(-77) beta_0>=kappa$. Otherwise the marks failing this comparison have projected profit at least $theta U/2$. In all these two-row mains substitute the projected pair, retaining the original label. Mark just these substituted pairs, with identical projections. Incidence can only decrease and all required tests hold by the original maximum tests. Each substitution loses at most the second row price in main profit, hence less than $beta_0 w_e$. Summed with the original weights the loss is at most $beta_0 U$. Apply @local with $beta=1$. Since $2^(-77)-beta_0/2>=kappa$, this also proves @boost. $square$

#pg()
= 9  A matching with additional pair marginals
Set
$ d=ceil(4096 H W), quad J=(100d)^(100d^2), quad
 alpha=20n_B/d+(7+J^3)r. $
Here $d>=1/tau$ in Lemma 3. In the pair and tree programs compress with ordinary vertex bounds as in Section 7 using $y=x$ and $y=x/20$, respectively. These choices start signed feasible. For the mixed program take the output of Lemma 3.

#panel[#th[Lemma 4.] Given up to $r$ rational statistics $v$ on plan labels, one can deterministically find a matching $I$ and a common vector $eta>=0$ of mass at most $alpha$ such that for each requested statistic
$ chevron.l y-I,v chevron.r=chevron.l eta,v chevron.r . $ <mom>
The equality is only in these inner products.]

We give details, adapting [2, 3]. Write $N=k n_B+r$ with $k=2,3,5$ respectively. The next procedures construct local random matchings with the prescribed marginals, except for explicitly deleted labels. All labels and independent input variables are finite. Only the later fixing step is executed to choose an outcome.

== Pairs
Unit edges are isolated. For the $m'$ strictly fractional edges, the incident tight vertices have degree at least two and number at least $m'-r$ by independence. Thus $sum_v (deg v-2)_+<=2r$, by subtracting $sum_v min(2,deg v)$ from $2m'$. Delete edges meeting a vertex of degree at least three, losing at most $2r$ in mass. In each remaining path or even cycle longer than $d$, delete every $d$th edge starting with the first, losing at most $2N/d$ more. Parallel edges are allowed. For each remaining component use one independent uniform point on the unit interval. Assign consecutive edges alternating left and right intervals of lengths $x_e$, disjoint on adjacent edges by feasibility. Partition at endpoints to obtain a finite law.

== Trees
Delete $x_e<1/d$, losing at most $N/d$ in main mass. Propose each remaining edge independently with probability $x_e/10$. Accept a proposal only if no neighbor proposes. The sum of neighbor probabilities is at most $5/10$ by incidence, so the acceptance probability is at least $x_e/20$. Thin independently with the rational bias giving this latter marginal exactly.

#pg()
= 9.1  Mixed main labels
Delete mains of weight below $1/d$, leaving maximum degree $d$. A vertex of current degree one or two marks a heaviest incident edge. For its closed conflict neighborhood,
$ x(N[e])<= min(1,2x_e)+2(1-x_e)<=2. $ <nbr>
All simultaneously marked edges are peeled for later reinsertion. While more than $N/d$ vertices have positive degree at most two, perform such rounds. Each peels more than $N/(3d)$ edges, giving at most $3d$ rounds. On the remaining edges @rank and the incidence count give
$ sum_(v:deg v>=4)(deg v-3)<=sum_(v:1<=deg v<=2)(3-deg v)+3r<=2N/d+3r. $
Permanently delete live edges meeting a vertex of degree at least four. Their mass is at most this bound.

Save conflict components of at most $d$ edges as cores. In each larger component choose a maximal set of centers at distances greater than $2d$ apart. Disjoint balls of radius $d$ have size at least $d+1$ each. Delete all centers at cost at most $N/d$. Each remaining edge in these components was within distance $2d$ of a center. Resume peeling without a threshold. An incident vertex losing an edge has at most two left, and marks until empty within two more rounds. Induction on distance gives at most $4d$ more rounds. Including the first deletion, total deleted main mass is at most $4N/d+3r$.

== Core law
A core of maximum incidence degree three admits marginals $x_e/2$. Remove a marked edge when possible. Induct on the remaining support and insert this edge on a suitable fraction of available outcomes, since neighbors block with probability at most $(2-x_e)/2$ by @nbr. Otherwise every positive degree is three. Subtract a $3 min_e x_e$ share of the uniform $1/3$ vector. Unless already uniform, rescaling gives a feasible vector of smaller support as every active vertex loses precisely the subtracted share.

For the uniform case the conflict graph has degree at most six. A seven-clique would require triples meeting pairwise exactly once on seven vertices of degree three. These triples would use fourteen distinct cross-part pairs, but at most twelve exist on seven vertices. Thus six colors suffice by Brooks' theorem [4] and greedy coloring at lower degree. A uniform color works. These laws can be found by enumerating core matchings and solving for probabilities on independent columns augmented with a top row of ones. A minimum support is independent by perturbation.

#pg()
= 9.2  Insertion and deterministic fixing
Give each core an independent variable. Return peeled mains in reverse rounds. Greedily color each batch with at most $3d$ colors and process colors successively. Every earlier inserted neighbor was present at marking. Thus the probability of vacancy is at least $x_e/2$ by @nbr. If vacant, insert using an independent coin with the bias giving marginal $x_e/2$.

== Extra copies
Delete the projected copies of deleted mains. For each remaining selected copy, its two endpoints are occupied by mains with individual probabilities at most $1/2$. Both are occupied simultaneously whenever its own main is chosen. Inclusion-exclusion therefore gives joint vacancy probability at least $x_e/2>=tau/2$. This is true even for an identical pair with its own label.

Greedily color these copies with at most $2d$ colors, since their footprints are subsets of distinct main labels. Process colors successively. The unconditional probability that an earlier projected copy blocks either endpoint is at most $2 delta$ by main incidence. Hence availability is at least $tau/2-2delta>=delta x_e$. Use a fresh independent coin conditional on availability to give exactly $delta x_e$. This argument uses no independence assumption on endpoint occupancy.

== Simultaneous fixing
The laws use at most $21d^2+2d+4$ successive decision layers. Direct dependencies and direct influences number at most $10d$ each, including core variables, neighboring insertions and proposal checks. For example, a main can influence at most $3d$ adjacent mains and $3d$ copies directly. A tree decision reads at most $5d$ nearby proposals and its thinning coin. Counting paths shows that each output reads at most $J$ independent variables, and each variable affects at most $J$ outputs. Enumerating local outcomes computes all required biases. Freeze the decision functions before modifying the probabilities.

Color variables so that no output reads two of one color. At most $J^2$ colors suffice by the conflict degree bound. Within a color each output reads at most one variable, so all expected statistics are jointly affine in that color's probabilities under the product law. While more than $r$ variables of the color have multiple positive outcomes, pick $r+1$ and a pair of positive outcomes in each. Transfer probabilities along a nonzero kernel direction of the change matrix until some probability vanishes. Expectations are preserved. After all colors at most $r J^2$ variables remain undecided. Delete all outputs depending on them, at most $r J^3$. The remaining outputs are fixed and form a submatching of every completion.

Let $eta^0$ contain the original masses on early deletions only. A mixed main deleted early costs $x_e/2$, plus $delta x_e$ if it has a selected copy, in total at most $x_e$. Let $eta^1$ contain the final probabilities on outputs discarded after transfers. Each costs at most one, even if its marginal now exceeds $x_e$. For every requested $v$, preservation gives $chevron.l y-eta^0,v chevron.r=chevron.l I+eta^1,v chevron.r$. Thus $eta=eta^0+eta^1$ satisfies @mom and has mass at most $4N/d+3r+r J^3<=alpha$. This proves Lemma 4. $square$

#pg()
= 10  Turning signed statistics into shipments
Suppress the tier index. At the current quotas, including any increases in Section 8, minimize $phi(l)+3alpha l$ at a knot $l>=0$. Use
$ m(v)=bold(1)_(v>l)+lambda bold(1)_(v=l), quad M(v)=sum_j m(v_j), \
 D_e=M(c)-M(r_e), quad H_e=k_e-D_e, quad
 nu=s+3alpha-M(c)-chevron.l y,H chevron.r. $
Take $lambda=0$ at zero. Otherwise interpolate with $lambda in [0,1]$ so that $nu=0$. This gives $nu>=0$ and $nu l=0$, since $nu$ is the corresponding supporting slope. Here $H_e$ is unrelated to the precision parameter. Request one statistic for this tier,
$ z_e=w_(e t)(l)-l H_e=F_l (c)-F_l (r_e)-a_e (t)+l D_e >= -3l. $
Indeed $0<=D_e<=3$ and the hinge decrease is at least the total plan volume less $3l$. Request also one common statistic $g_e=sum_t Delta_t D_(e t)-b_e<=3u$. Submit all $L+1<=r$ statistics to a single call of Lemma 4. Use its same $I$ and $eta$ at every cut and for the cost calculation.

For the matching of Lemma 4 let $c'$ be post-plan balances and $a'$ unreserved supply through this tier. Put
$ q=s+3alpha-chevron.l y,H chevron.r-chevron.l I,D chevron.r=M(c')+nu>=0. $
Disjointness gives $F_l (c')=F_l (c)-sum_e I_e (F_l (c)-F_l (r_e))$, and likewise for $M$. Substituting these and $a'=a(t)-sum_e I_e a_e (t)$ yields
$ q l + F_l (c')-a'=phi(l)+3alpha l+chevron.l eta,z chevron.r>=0. $
The left side as a function of the cut has supporting slope $nu$ there. As $nu l=0$, it stays nonnegative on the whole half-line. The largest $ceil(q)$ balances suffice by Section 6. Within-row crossings through this tier therefore number at most $max(ceil(q)-1,0)<=q$ in the common sweep. For $q=0$ the remaining prefix supply is zero. Only a crossing strictly inside a row adds a cell.

#panel[#th[Lemma 5.] Using actual fees on first cells, rounded fees on extra cells and @mom for $g$,
$ C_B &<= F+sum_t Delta_t q_t+chevron.l I,b chevron.r \
 &= F+Q+3alpha u-chevron.l y,P chevron.r+chevron.l eta,g chevron.r \
 &<= F+Q-chevron.l y,P chevron.r+6alpha u . $ <actual>]
For the equality, expand $H_e=k_e-D_e$ at each tier and use $sum_t Delta_t k_(e t)=P_e+b_e$. The terms left after subtracting the profit are $chevron.l y-I,g chevron.r=chevron.l eta,g chevron.r$. Its upper bound is $3alpha u$ even when individual differences are negative. This explicitly charges all quota increases. The same calculation with $alpha=0$, $I=y$ works for any integral witness with @signed.

#pg()
= 11  The block algorithm and its cost
Include the sorted sweep of cost $G$. If $G<=1000H r (J^3+10)u$, solve the block exactly under its entry balances. Let $f$ be its smallest fee and use only the largest $min(M,floor(G/f))$ balances. A local optimum uses at most this many columns by cost, and its loads can be transferred in decreasing order. Both the number of selected columns and $n_B$ are bounded by $1000H r (J^3+10) W$. Add a dummy row for slack when positive. Cancel cycles and enumerate leaf choices as in Section 5, now on all allowed cells. Use an acyclic optimum. The four-cycle argument controls local splits even on previously partial columns.

Otherwise try all three programs for every positive integer choice per tier
$ s_t=min(M,floor(j G/(H^4 Delta_t))), quad j=1,dots,H^4 . $
Use the fractional routine of Section 13, Sections 7–10 and the completion of Section 5. In every branch keep the cheapest actual result. If $Q_*<=G$, taking $j=ceil(H^4 Delta_t s_t^* /G)$ gives a witness with $s>=s^*$ and $Q<=Q_*+G/H^2$, as $L<=K$. Define
$ S=max(A,X/2+kappa(A-theta V),Z/20). $
For this witness, fractional optimization loses at most $U/H^2<=2G/H^2$ in each objective. Lemma 3 subtracts at most $kappa theta U+4r u$ from the mixed objective. Here $U<=V$. With $n_B u<=W F<=W G$ and the large-branch threshold,
$ (6alpha+4r)u &= 120 n_B u/d+(46+6J^3)r u \
 &<= (120/4096+6/1000)G/H<=G/H. $
Each program bounds the cheapest actual cost at the same entry balances, with its own shipment. Take the best bound, absorbing the grid and optimization terms $3G/H^2$ once. By @actual,
$ C_B<=F+Q_*-S+4G/H . $ <common>
In the small branch the three integral reference families give this bound directly, since $S<=max(A,X,Z)$ and the actual optimum is no dearer. If $Q_*>G$, @common follows from the sweep alone since $S<=U<=rho F$ and $F<=G$.

== Why the two old coefficients alone stop at four thirds
The relaxation crediting only $max(A,X/2)$ can give just $Y/3$. For example, a block with equal fees, supplies $(1,2)$, demands $(1,1,1)$ and integral reference rows with disjoint supports has $A=1$, $X=2$, $V=3$ at unit price. With an empty history the old expression $F+Q_*-Y/3$ is exactly $4V/3$. The instance itself is solved optimally by the reference. This illustrates sharpness only of the two-credit estimate.

#pg()
= 12  Strict gain and global comparison
By @ledger, @counts and $s_b,b<=e_b$,
$ F+Q_*-Y/3 <= 4V/3 +5E/3 -(R+L_0)/3. $
Each term in the maximum defining $S$ is a lower bound on $S$ for the same entry balances. Their underlying shipments can conflict. We combine only the inequalities. To obtain coefficient $1/3$ on $X$, weight the mixed term by $2/3$. To obtain $1/3$ on $A$, weight the pair term by $(1-2kappa)/3$. The remaining $2kappa/3$ goes to the tree term. These weights are nonnegative and sum to one. Thus
$ S>=Y/3-2gamma V/3+kappa Z/30. $ <weighted>
By @third, $B_0<=E+L_0$ and $kappa=1024 gamma$,
$ S-Y/3+(R+L_0+E)/3
  &>= (118/15)gamma V+(1/3-7kappa/30)R \
  &quad +(1/3-kappa/10)(E+L_0)>=gamma V . $ <credit>
Indeed the coefficient of $V$ is $kappa/120-2gamma/3$. The last two coefficients are nonnegative. Combining with @common gives @target. This single comparison handles zero profits, ties and every possible history.

== Shifting and summing
For consecutive global tier prices $q_j,q_(j+1)$ increase the integer position from its initial zero by
$ g_j=max{a in {1,dots,K}: rho^a q_(j+1)<=q_j}. $
For shifts $s=0,dots,K-1$ group positions $y$ by $floor((y-s)/K)$. Every gap is positive. Within a block $g_j<K$ and $q_j/q_(j+1)<rho^(g_j+1)$. The sum of internal gaps is at most $K-1$, so each block has at most $K$ tiers and $u<=W f_i$ even after accounting for the rounding of actual fees.

Exactly $g_j$ shifts cut a gap, including a capped one. For a reference cell in tier $k$ the mean contribution to future block heads is bounded by
$ 1/K sum_(j>=k) g_j q_(j+1) <= 1/(K(rho-1))sum_(j>=k)(q_j-q_(j+1)) <= rho f_i/H $
by Bernoulli's inequality, summing over existing gaps. Thus the mean sum of $E$ is at most $xi O$, $xi=rho/H$. Each shift uses its own actual history. On it $sum V<=rho O$, and $G<=F+V+E$ by Section 6. Summing @target, finishing free rows and taking the cheapest shift proves Theorem 1 since
$ B=(4/3-gamma)rho+2xi+4(1+rho+xi)/H <= 4/3-2^(-166). $ <last>
For an exact check put $e=2^(-166)$. Expansion gives
$ 4/3-B=gamma rho-34/(3H)-10/H^2-4/H^3. $
Substitute $gamma=2e$ and $1/H=e/64$. The gain lies strictly between $1.8229e$ and $1.8230e$ after every allowance. We claim only $e$.

#pg()
= 13  Computational model and proof of termination
== Fractional optimization
After screening in Section 6, drop zero right sides and normalize the others to one, obtaining $B x<=bold(1)$ with $m_0$ rows and entries in $[0,1]$. Each column contains a unit entry. An empty program returns zero. Let $p$ be its relevant objective vector. Start counts $h=0$, row weights $w_i=1$, and $zeta=1/(2H^2)$. Choose a column maximizing $p_e / lr(chevron.l w,B_e chevron.r)$ and record
$ T=(sum_i w_i) p_e / lr(chevron.l w,B_e chevron.r). $
Multiplication by optimal coordinates and summation shows this bounds the optimum from above. Increment $h_e$, multiply each weight by $1+zeta B_(i e)$ and repeat until $R'=max_i (B h)_i>=m_0/zeta^2$. Return $h/R'$. Total load increases by at least one, so at most $ceil(m_0^2/zeta^2)$ steps suffice. If $T_*$ is the smallest recorded bound, growth of a maximum-load row and of total weight give
$ (zeta-zeta^2/2)R'<=log sum_i w_i<=log m_0 + zeta lr(chevron.l p,h chevron.r) / T_* . $
Indeed $log(1+x)>=x-x^2/2$ for $x>=0$, and each total weight multiplier is $1+zeta p_e/T$. Relative loss is at most $zeta/2+log(m_0)/(zeta R')<=3zeta/2<1/H^2$.

== Arithmetic operations
All parameters in Theorem 1 are absolute constants. There are at most $K$ shifts, $n$ blocks per shift and $3(H^4)^K$ program calls per block. Each offer uses at most five vertices, constantly many deadlines and a bounded leaf search. Each adds at most three residual knots. The two monetary floors in Section 11 are capped at $M$ and use comparisons. Shift indices range from $-1$ to $n$ and also use comparisons. Small-block enumeration is bounded by Section 11. The number of price bands in Section 8 is at most $2+ceil(log_2 W)$, since $u/W<=w_e<=u$.

Packing uses a polynomial number of rational operations. Each compression has at most the number of variables plus the number of incidence rows in boundary steps. Component enumeration, local biases and dependency sets cost a constant per local table plus polynomial graph work. Transfers eliminate at least one outcome per step. Fixed ordering resolves all ties. This proves a strongly polynomial arithmetic count, though even writing out the constant $W$ is infeasible in practice.

#pg()
= 13.1  Bit lengths and scope
Clear amount denominators and fee denominators separately by products. True allocations remain integral at the amount scale, including the dummy-row steps. Only actual balances are passed on. No fractional optimization data enter a subsequent block. The programs use polynomially many sums and ratios of these data. Each multiplicative weight is a product of polynomially many fixed rational factors. Thus fractional outputs, initial minimizing knots and their interpolations have polynomial bit length.

For compression, fix the entire equality table within each pass. Clear denominators and take integer kernel directions by minors. Their bit lengths are polynomial by determinant bounds, with elimination implementable by ratios of minors. For a common denominator $D$ including all bounds, a step to a boundary needs at most $D abs(z)$ as new denominator for a nonzero direction entry or incident sum $z$. Thus lengths add over polynomially many steps. Excess repair uses minima and sums. Each new pass can recompute supporting lines with polynomial bits, since the number of passes is absolutely bounded. The same holds for rational core laws and coins by bounded table size and bounded depth.

Within a probability color, no output reads two variables of that color. Thus the coefficients of transfers on fixed pairs of outcomes depend only on other colors and the fixed decision rules. They have polynomial bit length at the start of the color by local enumeration. Use the same common-denominator argument for all its transfers. The number of colors is an absolute constant, so the bit length stays polynomial. This completes the computational claim of Theorem 1. $square$

== Limits of the improvement
The gain is a fixed positive rational in the proof. It is far smaller than typical numerical tolerances. No implementation at the theorem parameters is offered. The auxiliary checks test pieces of the proof and finite adversarial cases. They do not optimize or even instantiate these enormous programs on general inputs.

Improving the half coefficient for arbitrary mixed matchings would face a sharp obstruction. Take three parts of two vertices, use the first two parts as rows and the last as columns, and take the four triples indexed by even-parity binary strings of length three. Every two triples meet, and weight $1/2$ on each is feasible. Any common marginal multiplier is at most $1/2$. Our improvement relies specifically on available smaller plans, signed feasibility after concentration, and a different family for the low-profit regime. This matching example gives no hardness conclusion for transportation.

#pg()
= References and provenance
#set par(justify:false,leading:.8em,spacing:1em)
#let bib(n,body)=block(above:14pt,below:14pt)[#grid(columns:(25pt,1fr),[#th[\[#n\]]],body)]
#bib(1)[Z. Liang, S. Li, Y. Chen and Z. Xu. #link("https://doi.org/10.1016/j.jcss.2026.103830")[Complexity and approximation algorithms for fixed charge transportation problems]. _Journal of Computer and System Sciences_ 162 (2026), 103830. See the discussion of pure fixed charges depending on the source.]
#bib(2)[_Theory records in thermal transport, stochastic thermodynamics and optimization_, v1.1.0 (2026). #link("https://github.com/lzq49775-lgtm/theory-records/blob/583dacc6e8848dacb10fdeb5f1a47c3d7dd364b9/01-transport/05_Matching/transport.typ")[Chapter 01, 05_Matching, transport.typ]. Research record at commit #raw("583dacc6e8848dacb10fdeb5f1a47c3d7dd364b9").]
#bib(3)[#link("https://github.com/lzq49775-lgtm/theory-records/blob/347499b15b14dd1dad15261b35f61180f64f5195/01-transport/joint-comparison/paper/main.typ")[_A uniform polynomial exponent for source-dependent fixed-charge transportation_]. Supplement S3, v1.3.0 (2026), Sections 2–12. Identified by the SHA-256 of the frozen Typst source #linebreak()
#text(size:8.3pt)[#raw("30fad3c9e4fd78d823ee2db715bece08de2e87b5a4e5e5a2e495f9aa3862a320")].]
#bib(4)[R. L. Brooks. #link("https://doi.org/10.1017/S030500410002168X")[On colouring the nodes of a network]. _Mathematical Proceedings of the Cambridge Philosophical Society_ 37 (1941), 194–197.]
#bib(5)[Z. Füredi, J. Kahn and P. D. Seymour. #link("https://doi.org/10.1007/BF01303202")[On the fractional matching polytope of a hypergraph]. _Combinatorica_ 13 (1993), 167–180.]
#bib(6)[F. Grandoni, R. Ravi and M. Singh. #link("https://doi.org/10.1007/978-3-642-04128-0_9")[Iterative rounding for multi-objective optimization problems]. ESA 2009.]
#bib(7)[S. Arora, E. Hazan and S. Kale. #link("https://theoryofcomputing.org/articles/v008a006/")[The multiplicative weights update method]. _Theory of Computing_ 8 (2012), 121–164.]

== Dependence on earlier arguments
Sections 2, 5–7 and 9–13 restate or adapt tools of [2, 3] to the larger family, extra plan labels and real quotas. The marking principle, path rounding and packing updates draw on [5–7]. The new steps are the retained remainders, small trees, hybrid packing tests, concentration with supporting lines, projected insertion and the weighted comparison in Section 12. All needed specialized arguments are included above. The preceding research records and this supplement carry no implication of peer review.
