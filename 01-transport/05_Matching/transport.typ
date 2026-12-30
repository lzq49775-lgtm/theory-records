#set document(title:"Approximating pure fixed-charge transportation with source-dependent fees",keywords:("approximation algorithms","fixed-charge transportation","hypergraph matching","dependent rounding"))
#let ink=rgb("#122c40")
#let teal=rgb("#00776f")
#let blue=rgb("#125987")
#let muted=rgb("#405d71")
#let sans="Arial"
#set page(width:210mm,height:297mm,margin:(x:18mm,top:21mm,bottom:21mm),fill:none)
#set text(font:"Libertinus Serif",size:12.6pt,fill:ink,lang:"en")
#set par(justify:true,leading:0.70em,spacing:0.98em)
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
#let blk=math.op("blk")
#let opt=math.op("OPT")
#let ave=math.op("avg")
#let supp=math.op("supp")
#let st=math.op("st")
#let opn=math.op("open")
#let detm=math.op("det")
#block(above:0pt,below:12pt)[
  #set par(justify:false,leading:0.30em)
  #text(size:23.6pt,weight:"bold")[Approximating pure fixed-charge \ transportation with source-dependent fees]
  #v(4pt)
  #text(font:sans,size:11.1pt,fill:teal)[A deterministic $(4/3+epsilon)$ bound under exact balance]
]
#tag[Abstract.] Shipping a positive amount from source $i$ to any one destination incurs a fixed charge $f_i$. How closely can we approximate the least total charge when all supplies and demands must be met exactly? We give a deterministic algorithm with ratio below $4/3+epsilon$ for each fixed rational $epsilon>0$. The arithmetic operation count is strongly polynomial for fixed precision. The constants are very large.

We compare two ways of avoiding extra shipments. The first reserves entire source rows and releases unused column capacity by fee tier. The second reserves disjoint groups of at most three vertices. A tilted capacity test permits one-sided rounding of a fixed list of statistics. We obtain the required rounding by compressing the fractional support, peeling edges in bounded depth and adjusting independent distributions one color at a time.

#image("fig/envelope.pdf",width:100%)
#cap[#tag[Figure 1.] The two limiting upper bounds for a fixed optimal support. The solid segments give their minimum. The variable $t$ measures the event charge defined on page 2. Finite parameters add explicit error terms. This diagram shows upper bounds, independent of test data.]

== Scope of the result
For $H=16384$ the proved bound is below $1.334$. Exact balance and the complete set of available routes are essential to the argument. The proof does not settle whether the limiting ratio is attainable or best possible. The reference software exercises small instances and individual proof steps.

#ss[#tag[Relation to earlier work.] Liang, Li, Chen and Xu give a factor of $2$ for this fee model #link("https://doi.org/10.1016/j.jcss.2026.103830")[in Theorem 1.1]. Their stronger uniform-fee result has a different domain. The half-marginal matching result used here follows from Füredi, Kahn and Seymour. Pages 3 and 14 specify which parts of the argument we borrow.]

#v(5pt)
#cap[Research manuscript · 27 December 2026 · Internal mathematical and computational checks. External peer review and priority assessment remain open.]
#pp()
= Two complementary charges

#tag[Theorem 1.] On a complete transportation network with strictly positive balanced rational margins, divisible flow and a nonnegative rational fee per used cell depending only on its row, fix any integer $H>=2$. A deterministic algorithm returns an exactly feasible flow of cost at most $B(H) O$, where $O$ is the minimum cost and
#eq[$ B(H) = 4/3 + (50H^3+45H^2+6H-3)/(3H^3(3H+1)). $]
If $O=0$ the output costs zero. For fixed $H$ the arithmetic operation count is polynomial in the row and column counts, and all intermediate numbers have polynomial bit length. Doubling $H$ until $B(H)<4/3+epsilon$ proves the stated approximation. No limit is taken inside the algorithm.

== A statistic used only for analysis
Work in nonincreasing order of row fees and fix a forest supporting an optimum. Let $F$ pay for the first edge of each row, $R=O-F$ pay for its remaining edges, and $D$ pay for contacts with previously visited columns. A column generates one event on its first contact if that row splits. If its first row is unsplit, it generates one event on its second contact, if any. Price each event at its row fee and let their total be $P$.

Set $Z=2R+D-P$ and $T=P-R=R+D-Z$. We show $Z>=0$ and $0<=T<=O$. When $O>0$, write $t=T/O$ in Figure 1. For constants $a,x_0$ tending to zero, the two constructions satisfy
$ C_A <= O + T + a O, quad C_X <= O + (1-p')(O-T)+x_0 O, $
where $p'=(1-1/H)/2$. A small event charge helps construction A. A large one helps construction X, because its comparison can recover value from disjoint rows and columns that would otherwise trigger openings. The algorithm compares actual costs without knowing $t$.

#ss[#tag[A two-row example.] Take supplies $(3,2)$, demands $(2,2,1)$ and fees $(7,1)$. The first row must use two columns. Assigning it a 2 and the 1 leaves a whole 2 for the second row, attaining the lower bound of 15. Here $F=8$, $R=7$, $D=0$, $P=14$ and $t=7/15$. Filling the largest columns in sequence would split both rows and cost 16.]

== How the proof fits together
#tab((1.25fr,4.7fr),
  [*Pages*],[*Argument*],
  [3–5],[Model, priority, forest events and a common partition of fees.],
  [6–8],[A signed dynamic program and repair of all prefix deficits.],
  [9–12],[Disjoint reservations, the comparison packing and its rounding test.],
  [13–17],[A matching lemma with multiple statistics and a rational packing solver.],
  [18–20],[Expensive prefixes, the final bound and bit complexity.],
  [21–22],[Reference parameters, small tests and limitations.],
  [23–27],[One signed statistic per prefix, formal verification, subset proof and sources.],
)

#pp()
#set par(leading:0.82em,spacing:1.03em)
= Model and prior bounds

Let there be $n$ rows and $m$ columns with positive rational supplies $a_i$ and demands $b_j$, and $sum_i a_i = sum_j b_j$. A shipment $X_(i j)>=0$ may be split arbitrarily. Every row can reach every column. With $f_i>=0$ rational, minimize
#eq[$ C(X)=sum_(i=1)^n f_i abs({j:X_(i j)>0}) quad "subject to" quad
sum_j X_(i j)=a_i, quad sum_i X_(i j)=b_j . $]
The cost depends only on the occupied cells. We allow no linear shipping costs, prohibited arcs, arc capacities or violation of a margin. Zero margins, if present, can be removed. Having filled all positive-fee rows without exceeding any column, we may fill zero-fee rows in any fixed order by exact balance. If all fees vanish, this ends the algorithm.

== Transportation results
Liang, Li, Chen and Xu [1] study the same pure, sink-independent fixed charges under the name PFCT-S. They give a factor of 2 for PFCT-S and explicitly ask in their Discussion whether one can beat it. When all rows pay the same fee, they obtain $6/5+epsilon$. Even the latter problem is NP-hard to approximate within some fixed factor greater than one, by the minimum-support gap of Wang [11]. The sorted sequential fill and the prefix accounting used here build on [1, 2]. Zhu et al. [3] discuss a best-fit result for source fees with few destinations in the available section summary. We rely only on the public description of its scope.

== Matching and multiple statistics
A candidate group is a mixed hyperedge containing a row and a column and at most three vertices. Its profit and its use of capacity have to be controlled at once. The half-marginal distribution on these hyperedges follows from the weighted result of Füredi, Kahn and Seymour [4]. Chan and Lau [5] and Parekh and Pritchard [6] develop related ordering and packing methods. A two-coloring with both colors on every edge need not provide a designated side meeting every edge exactly once.

Grandoni, Ravi and Singh [7] use deletion of high-degree vertices in multiobjective bipartite matching. We use a mass estimate for mixed hyperedges, then force removal in a bounded number of rounds. Locality here concerns the independent variables read after global preprocessing. We make no distributed running-time claim.

== What is at issue
The proposed improvement rests on the interaction between a comparison valid for every subset of reservations, one tilted test per prefix, and a matching satisfying several one-sided bounds. No general priority claim is made for the underlying ingredients.

#pp()
= Events in an optimal forest

Order rows by nonincreasing $f_i$, breaking ties by index, and set $f_(n+1)=0$. Choose an optimal flow supported on a forest. Such an optimum exists because there are finitely many supports. On a cycle, increase and decrease flow alternately until a used edge vanishes. No positive cell is created. Repetition gives the desired forest.

Let $v_i$ count row $i$'s edges. Write $e_i$ and $s_i$ for the edge count and distinct column count of the first $i$ rows, with $e_0=s_0=0$. Row $i$ makes $d_i=v_i-s_i+s_(i-1)$ repeat contacts. Let $g_i$ count the events on page 2 that occur in this row, and set
$ z_i=2(v_i-1)+d_i-g_i. $
The scalar totals $F,R,D,P,Z$ weight $1,v_i-1,d_i,g_i,z_i$, respectively, by $f_i$ and sum over rows. A subscript indicating a row set restricts such a sum while leaving each contact's classification unchanged.

#tab((2.8fr,0.6fr,0.6fr,0.65fr),
  [*Kind of contact or row*],[$d_i$],[$g_i$],[$z_i$],
  [Unsplit, first contact],[0],[0],[0],
  [Unsplit, second after an unsplit row],[1],[1],[0],
  [Unsplit, any other repeat],[1],[0],[1],
  [Split row with no repeats],[0],[$v_i$],[$v_i-2$],
)
For any split row $g_i<=v_i$, so $z_i>=v_i-2+d_i>=d_i$. In particular $Z>=0$. The forest gives $e_i-s_i<=i$. Summation with nonnegative differences $f_i-f_(i+1)$ yields $D<=F$, also on any initial interval of rows by setting later fees to zero.

#ss[#tag[Summation by parts.] For any increments $x_i$, write $S_i=sum_(j<=i)x_j$. Then $sum_i f_i x_i=sum_i (f_i-f_(i+1))S_i$. Thus a prefix inequality transfers to a weighted total whenever the row fees decrease weakly.]

== Why the event charge lies between zero and the optimum
In a prefix, columns without an event among the $s_i$ touched columns each have exactly one unsplit row. Remove these isolated pairs from the prefix forest. The remaining column count equals the number of events, and $e_i-i$ is unchanged. The forest inequality therefore gives $e_i-i<=sum_(j<=i)g_j$. Price differences give $R<=P$. Thus $0<=T=R+D-Z<=R+F=O$.

== A baseline of cost at most twice optimum
Fill sorted rows into columns of nonincreasing capacity with one moving pointer. Each row prefix uses at most $s_i$ columns since those largest $s_i$ capacities suffice. Its edge count is at most $i+s_i-1<=2e_i$. Weighting by fee differences gives baseline cost $O<=G<=2O$.

#pp()
= Shifting the fee tiers

Fix $rho=1+1/H$ and $K=H^2$. For each new tier take the highest remaining positive fee $u$ and all remaining rows with $rho f_i>=u$. The price $U_i$ of row $i$'s tier satisfies $f_i<=U_i<=rho f_i$. Consecutive tier prices decrease by a factor strictly greater than $rho$. Neither their count nor their spread is assumed bounded.

== Two ways to position tiers
Use global prices $q_0>dots>q_(l-1)>0$. In A, the position of tier $j$ is $j$. In X, start at position zero and increase the position from $j$ to $j+1$ by
$ delta_j=max{d in ZZ: 1<=d<=K, quad rho^d q_(j+1)<=q_j}. $
For each $s=0,dots,K-1$, give position $y$ the block index $floor((y-s)/K)$. Both rules put at most $K$ tiers in a block. In each block relabel tiers locally by $t=0,dots,L-1$ with prices $u_t$, row indices $h_i$ for their local tiers, $u_L=0$ and $Delta_t=u_t-u_(t+1)$. Thus each cost incurred in tier $h$ at the tier price equals the sum of all $Delta_t$ with $t>=h$.

#ss[#tag[Example.] With $rho=3/2$, $K=4$ and prices $100,60,16,1$, rule A uses positions $0,1,2,3$, while rule X uses $0,1,4,8$. At offset zero A has a single block. X separates the last two tiers from the initial pair and from one another. The final gap is capped at four.]

== The cost of earlier rows
For a block preceded by $b$ rows, charge $u_0 e_b$ for comparison with earlier flow. Denote the sum over blocks by $E_s$. Set $xi=rho/(K(rho-1))$. We claim for either rule
#eq[$ ave_s E_s <= xi O . $]
At a gap of size $delta_j$ exactly $delta_j$ shifts separate the two tiers. This holds also for gap 1 in A and for a gap of $K$. Each gap satisfies
$ delta_j q_(j+1) <= (q_j-q_(j+1))/(rho-1), $
by Bernoulli's inequality, also with $delta_j=1$ for A. A fixed edge in row $i$ pays for the later block heads. Its mean charge is at most $U_i/(K(rho-1))<=xi f_i$ by telescoping. Summing over edges proves the claim.

== A local spread bound for X
Within a block the gaps sum to at most $K-1$ and each is less than $K$. Thus $q_j/q_(j+1)<rho^(delta_j+1)$ for each internal gap. One more factor $rho$ reaches the actual fees. With $n_B$ rows in a block $B$,
$ n_B u_0 <= W F_B, quad W=rho^(2K). $
The same bound holds on any nonempty tail of the block using its own first price.

#pp()
= A · Opening common capacity

At the start of a block $B$ keep its $M$ positive column balances $c_j$. Put $b_* = sum_j c_j - sum_(i in B)a_i >=0$. Our induction invariant is that after processing $b$ rows at most $b$ columns are partially used. A partial column has positive balance strictly below its original capacity. Every comparison below starts from the actual balances, even when earlier block solutions differ from the optimum.

== A simultaneous prefix test
Choose a release tier $ell_j in {0,dots,L}$ for each column. Tier $L$ means no opening this block. A subset of the rows may be reserved, each entirely in a distinct column of sufficient capacity with $h_i<ell_j$. Deduct their amounts in advance, leaving balances $v'_j$. Call the other rows shared. The nominal charge for openings is $sum_j u_(ell_j)$.

A release plan can serve the shared rows in tier order exactly when, for every $t<L$,
#eq[$ W_t=sum_(ell_j>t) v'_j <= T_t=b_*+ sum_(i " shared", h_i>t) a_i . $]
Indeed, subtract the unreleased balances from all shared capacity. The resulting inequality says that the released columns cover the shared supply through $t$. Filling in nondecreasing release order with a single pointer proves sufficiency. A reserved row has no shared demand.

#cap[#tag[Why later shared rows appear.] Total balance after reservations equals total shared supply plus $b_*$. A prefix is short precisely when the unreleased part exceeds the portion that can be left for later.]

== A plan with low nominal charge
Look at columns touched by the optimal first $b$ rows and those now partial. Open all remaining balances there at tier 0. At most $s_b+b$ columns qualify. Every other positive balance is full and untouched in the optimal history. Release it at the event of page 2, or at $L$ if the event is absent or later. If the first contact is an unsplit row in this block strictly earlier in tier than the release, reserve that row. Contacts in the release tier require no reservation.

For the optimal prefix through tier $t$, let $x_j$ be its total use of original capacity $b_j$, and let $c_j=0$ also denote an exhausted column. An open or exhausted column covers at least $x_j-(b_j-c_j)$ with its present balance. A touched, unreleased column has exactly one earlier reserved row, covering its full prefix use. For untouched columns the comparison term is nonpositive.

Sum over columns. The previous actual use cancels the supply of the first $b$ rows. Subtract the reservations through $t$. All reservations made for later tiers lie in unreleased columns and consume no open capacity. The shared test follows at once. Since an event costs at most $rho$ times its row fee, the nominal comparison charge $P^*$ satisfies
$ P^* <= u_0(s_b+b)+rho P_B . $

#pp()
= A · A signed state variable

Merge the row amounts of this block and its $M$ positive column balances into $N$ events in nonincreasing order of amount, placing columns first on ties. Let $d'_k$ denote the amount at event $k$ minus the next amount, with zero after the last. These gaps are nonnegative.

== Transitions
A column event chooses a release tier $ell$ and adds one to the corresponding unmatched count $o_ell$. A row event either leaves the row shared or matches it to any available column with $ell>h_i$, decreasing $o_ell$. Every available column is large enough by the event order. Counts and tier choices determine future actions. Column identities can be recorded on the retained path.

Track the exact total opening charge and, after each event $k$, the pairs
$ W_t (k)=sum_(nu=1)^k d'_nu sum_(ell>t) o_ell (nu), quad
 T_t (k)=b_*+sum_(i " shared so far", h_i>t) a_i . $
Initially $W_t (0)=0$, $T_t (0)=b_*$. The gaps telescope from a column's capacity down to zero if unmatched, or to its reserved row amount if matched. The final pair is exactly the pair on page 6. Equal counts extended by equal actions give equal increments for every pair.

== Binning without a precision parameter for the amounts
Take $b_*$, all $d'_k$ and all row amounts in the block as seeds. Form a grid containing zero and each positive seed times powers of two from 1 through $M(N+1)$. Set $J_0=M N$. For each pair put $U=max(W_t (k),T_t (k))$. If positive, the largest grid point $V<=U$ satisfies $U<2V$. Indeed the largest contributing seed is at most $U$, and $U$ is at most $M(N+1)$ times that seed.

For equal counts and the following keys at all tiers, keep a least-charge path with its true totals. Give zero its own key.
#eq[$ (V, floor(J_0 (W_t (k)-T_t (k))/V)). $]
Copy each tier action of the feasible comparison, moving to the retained representative after every extension. Column names may change. Every available column is large enough, so only counts matter. The representative costs no more. The scale $V$ never decreases along this sequence, since each extension adds nonnegative increments and a replacement preserves the scale. Its two true totals can individually decrease.

Each replacement increases the signed difference relative to the copied path by at most $V/J_0$. The final excess over the comparator is at most $N V/J_0=V/M$. When $W_t>T_t$, $V<=W_t$, so the representative satisfies $M(W_t-T_t)<=W_t$ at every tier. Select the cheapest final representative satisfying these tests.

#pp()
= A · Repair without extra cost

The final representative may miss its prefix capacities, but satisfies
$ W_t - T_t <= W_t/M . $
We will pay the original nominal charge even if the repaired plan has a higher nominal charge.

== Advance balances on disjoint intervals
At the earliest deficient tier $t$ choose a column of largest unreleased balance $v'_j$, and move the release of that balance from $ell_j$ to $t$. Reservations stay in place. Advance only the balance left after preallocation. This step may pass the reserved row's own tier, since the repaired schedule need no longer describe a path of the dynamic program. For every $t<=s<ell_j$, the unreleased sum in the original plan satisfies
#eq[$ W_s - T_s <= W_s/M <= W_t/M <= v'_j . $]
The last inequality compares a maximum with an average taken over at most $M$ columns. The entire interval is repaired. Later inequalities see no change. Repeating from the next deficit produces disjoint intervals. If the unmodified cumulative release count was $d_t^0$, the repaired count at tier $t$ is at most $d_t^0+1$.

== Charge only within-row crossings
Fill shared rows in tier order with one pointer through the released balances. Every cell beyond a row's first cell crosses from a distinct exhausted column. If a prefix has used $q>0$ shared columns, its last column has never been crossed out of. Thus its extra cells number at most $q-1<=d_t^0$. With no shared columns the count is zero. Reserved rows cost one cell each. Multiply by the tier differences $Delta_t$ and sum. Extra fees are at most $sum_t Delta_t d_t^0$, exactly the nominal charge before repair.

Every reserved row creates at most one new partial column. If any shared rows remain, together they leave at most one more new partial column. This proves the induction invariant from page 6.

== Summing the blocks
Take the best actual flow over the shifts of A. The comparison on page 6 and $s_b+b<=2 e_b$ give
$ C_A<=F+rho P+2xi O . $
Since $F+P=O+T$ and $P<=2R+D<=2O$, the first bound on page 2 follows.
#eq[$ C_A <= O + T + a O, quad a=2(rho-1)+2xi. $]

#cap[#tag[Implementation.] Before merging, the program may discard a state with $(M-1) W_t (k)>M(T_t (k)+A')$, where $A'$ sums unscanned rows later than tier $t$. The comparator's difference is at most $A'$. The tracked excess before merging is at most $(k-1)V/J_0$. A discarded candidate would exceed $A'$ by more than $(W_t (k))/M>=V/M$, which rules out losing this path.]

#pp()
= X · Stars with separate deadlines

In a block $B$ with positive balances $c_j$, a *star* $e$ reserves one or two rows on one or two columns. It contains both types of vertices and at most three vertices in total. All its rows must fit in its columns. The stars chosen together must have disjoint vertex sets. A column deadline is a device for pricing this choice. After reservations all column balances are available immediately.

== Credit for a reserved column
Let $h$ be the first tier of the star. Each column $j$ in it has a deadline $ell_j$ between the last row's tier and $L$, inclusive. Write $k_(e t)$ for the number of these columns with $h<=t<ell_j$. Let $b_e$ prepay one extra cell for a two-column row at its tier price. All other stars have $b_e=0$. The profit is
#eq[$ P_e=sum_t Delta_t k_(e t)-b_e=u_h-sum_(j in J_e) u_(ell_j), $]
where $J_e$ is the set of the star's columns. Enumerate all these choices, retaining only positive profits. The column count can be two, yet $P_e<=u_0$.

- *One column.* Put the one or two rows into this column. If there are two rows, the deadline may equal the second row's tier.
- *Two columns.* Assign the whole row, filling the later-deadline column first up to capacity. Break equal deadlines by index. The second column in the filling order may receive zero. In that case the prepayment remains a valid upper bound.

#image("fig/expiry.pdf",width:100%)
#cap[#tag[Figure 2.] A row of size 6 is reserved on columns of capacities 5 and 4. Between deadlines, only the early column remains in the comparison set. Filling the late column first preserves the capacity promised to other rows on the early column. The illustration concerns this specified set. A new sort of all balances could use other columns.]

#ss[#tag[Credit in this example.] Suppose the row price is 10 and the deadline prices are 3 and 1. The column credit is $(10-3)+(10-1)=16$. Prepaying 10 for a second cell leaves profit 6. Giving both columns the earlier deadline would reduce the profit to 4.]

Write $r_(e j)$ for their remaining capacities and $a_e (t)$ for the supply of its rows through tier $t$. Within a selected star, at most one previously full column becomes partial. Other columns may have been partial already.

#pp()
= X · A finite packing program

Let $A_t$ be the block supply through tier $t$. Enumerate nondecreasing integer guesses $1<=s'_0<=dots<=s'_(L-1)<=M$ where $M$ counts the positive balances. Define $Q=sum_t Delta_t s'_t$. We seek enough capacity in few columns to place the shared rows after making reservations.

== A threshold test for the largest capacities
For a nonnegative vector $c$, the sum of its largest $q$ components, padding with zeros if needed, is
$ min_(lambda>=0) (q lambda+sum_j (c_j-lambda)_+) . $
Here $q$ is a nonnegative integer and $x_+=max(x,0)$. Each expression bounds the sum from above. Equality holds at the $q$th largest component, with the largest component used for $q=0$ and zero for $q>M$. This representation also appears in ordered-sum optimization [8].

For each prefix and threshold define
$ sigma_t (lambda) &= s'_t lambda + sum_j (c_j-lambda)_+ - A_t, \
  w_(e t)(lambda) &= k_(e t)lambda-a_e (t)
        +sum_(j in J_e) ((c_j-lambda)_+-(r_(e j)-lambda)_+) . $
For any disjoint set $S$, the difference $sigma_t-sum_(e in S)w_(e t)$ is the threshold test on the residual balances for $s'_t-sum_(e in S)k_(e t)$ columns and supply $A_t-sum_(e in S)a_e (t)$.

#ss[#tag[Why signs matter.] A star starting after $t$ can already reduce common balances through its reservation. A star completed before $t$ removes its row demand. These effects can have opposite signs. We prevent cancellation at individual tests so the proof can discard stars later.]

== A positive packing relaxation
Require nonnegative $x_e$, and maximize $sum_e P_e x_e$ subject to
#eq[$ sum_(e: v in e) x_e <= 1, quad
 sum_e k_(e t)x_e<=s'_t, quad
 sum_e (w_(e t)(lambda))_+ x_e<=sigma_t (lambda). $]
These tests run over every vertex $v$, every tier $t$, and every $lambda>=0$. Between consecutive knots at zero, the $c_j$'s and the $r_(e j)$'s, the right side is affine and the last left side is convex. Beyond the last knot its slope is at most the count sum. It therefore suffices to use just the knots.

Skip a guess with a negative right side. Remove each star whose unit vector violates any test. This loses no integral feasible choice, since all coefficients are nonnegative. Write $Pi$ for the maximum in this filtered program, with value zero for an empty star set. Taking positive parts strengthens the test. Page 11 shows why the comparison survives it.

#pp()
= X · The comparison matching
Let $i(t)$ be the last global row through tier $t$. Of the $s_(i(t))$ columns used by the optimal prefix, let $l_t$ be the number already exhausted in our actual history. Use the guess $s'_t=s_(i(t))-l_t$. These numbers are nondecreasing. Their columns cover $A_t$ because the actual preceding $b$ rows have consumed just their total supply. In particular $s'_t>=1$. Write $L_0=sum_t Delta_t l_t$. Counting first contacts gives
$ Q=u_0 s_b+sum_(i in B) U_i (v_i-d_i) - L_0. $

== Building stars on fresh columns
Consider only rows that make exclusively first contacts with columns still at full capacity. A row of degree two uses a two-column star. Each deadline is the tier of the next contact with its own column. For a row of degree one, include the second row on that column if it too is unsplit and lies in this block. The deadline is the next contact after the included rows. Missing contacts and contacts beyond the block give deadline $L$. These stars are disjoint.

== Every subset passes the capacity test
Fix any subset. Start with the $s'_t$ positive-balance columns from the comparison. Remove the currently counted columns of its stars. Before the first deadline, every removed column carried only the star's own prefix flow. A later row already reserved on a one-column star presents no demand for shared capacity. After the last deadline all the star's rows are in the prefix, and its columns retain in total just the capacity left after their combined supply. A star starting later touches no column in the prefix.

Between two different deadlines only the earlier column remains in the set. Filling the later one first places no more than the optimal row's original amount on the earlier column. This proves the same aggregate coverage throughout. On all other columns, actual preceding use, including exhausted columns, costs at most the supply of the preceding rows. The remaining comparison columns thus cover the shared prefix. Their count gives the count constraint. Taking just the stars with positive $w_(e t)(lambda)$ proves the positive-part constraint. Page 26 gives the cancellation identities, including zero balances, and an example showing why testing the full matching alone would fail.

== Pricing this matching
Each all-first row of degree one or two earns its tier price before deadlines. Rows with repeats need no credit since $f_i (1-d_i)<=0$. Larger all-first rows have $z_i>=1$. A missing star costs at most $u_0$ per partial column, or its first tier price charged to $L_0$ per exhausted column. Deadlines consume distinct repeats, each on a split row or on an unsplit row with $z_i=1$. Thus $rho Z_B$ covers both deadlines and larger all-first rows. Dropping nonpositive profits only helps. We obtain
#eq[$ Pi>=F_B-D_B-rho Z_B-b u_0-L_0 . $]

#pp()
= X · A tilted capacity threshold

Obtain a feasible packing $x$ of profit at least $(1-1/H) Pi$ by page 17. Let $y=x/2$. Fix prefix $t$ and abbreviate $k_e=k_(e t)$, $w_e=w_(e t)$. Define
$ phi_y (lambda)=sigma_t (lambda)-sum_e y_e w_e (lambda). $
This is nonnegative by the packing constraints for $x$ and their nonnegative right sides. It is convex, since each original positive-part term has coefficient $1-sum_(e:j in J_e)y_e>=0$, and residual positive parts have nonnegative coefficients. The same convexity holds for the indicator of any matching $S$.

== Choose the test before rounding
Use the error budget $Lambda_B$ from page 13. Choose a knot $l>=0$ minimizing $phi_y (lambda)+2 Lambda_B lambda$. Such a knot exists by piecewise linearity and the count bound at infinity. At $l$, let $d_e^+$ count star columns with $r_(e j)<=l<c_j$ and $d_e^-$ those with $r_(e j)<l<=c_j$. The right and left slopes of $w_e$ are $k_e-d_e^+$ and $k_e-d_e^-$.

Apply the lemma on page 13 to $x$, with the profits $P_e$ and, for each prefix, the four statistics
#eq[$ k_e, quad (w_e (l))_+, quad d_e^+, quad d_e^- . $]
The positive-part sum cannot increase from $y$ to the matching, so $phi_S (l)>=0$. Each count sum drops by an amount in $[0,2 Lambda_B]$. Denote these drops by $L_k,L_+,L_-$. If $l>0$,
$ phi'_(S,-)(l)=phi'_(y,-)(l)+L_k-L_-<= -2 Lambda_B+2 Lambda_B=0. $
Even at zero, $phi'_(S,+)(l)=phi'_(y,+)(l)+L_k-L_+>= -4 Lambda_B$. Supporting lines on the two sides imply $phi_S (lambda)+4 Lambda_B lambda>=0$ for every $lambda>=0$.

== One common order fills all the prefixes
After reserving $S$, fill shared rows in tier order into balances sorted once in descending order. The largest-sum identity shows that at most $s'_t-sum_(e in S)k_e+4 Lambda_B$ columns suffice through each tier. The ceiling in $Lambda_B$ makes the quota integral, and the count statistic ensures nonnegativity. Page 24 treats a real quota separately. Each internal crossing exhausts a distinct column. Add prepaid charges and subtract the profit saved by the reservations. Summing with weights $Delta_t$, then allowing up to $2 Lambda_B u_0$ profit loss, gives
#eq[$ C_B<=F_B+Q-sum_(e in S)P_e+4 Lambda_B u_0 <= F_B+Q-p' Pi+6 Lambda_B u_0 . $]
As on page 8, the shared rows together add at most one partial column if any remain. Each star adds at most one, so the induction invariant persists.

#pp()
= A one-sided matching lemma

Let a finite multihypergraph have two vertex colors, called rows and columns. Each edge contains both colors and has size at most three. There are $n_B$ row vertices. Let $x_e>=0$ be rational with incident sum at most 1 at every vertex. Let $w_(j e)$ be $r$ lists of nonnegative rational weights. These lists are the statistics to preserve. They differ from the signed capacity tests on page 10.

#tag[Lemma 2.] Fix an integer $d>=2$. Put
$ R_* = 7d, quad J=(3d)^(3d R_*+2), quad
 Lambda=r(5+J^3), quad Lambda_B=Lambda+ceil((12 n_B)/d). $
On an empty edge set take all maxima and sums to be zero. A deterministic algorithm finds a matching $S$ such that simultaneously for all $j$,
#eq[$ 0<= 1/2 sum_e w_(j e)x_e - sum_(e in S)w_(j e) <= Lambda_B max_e w_(j e) . $]
For fixed $r,d$ it uses strongly polynomially many arithmetic operations. More precisely, the middle differences are all represented by the same nonnegative deletion weights $eta_e$ with $sum_e eta_e<=Lambda_B$, as $sum_e w_(j e)eta_e$. This representation follows from the construction, independently of the displayed inequalities.

== Step 1 · Compress the support
Starting at $x$, keep the incident bounds, nonnegativity and the $r$ exact totals. Move to a vertex $z$ by the following rule. On the positive support, find a nonzero direction in the kernel of all tight vertex rows and the statistics, if one exists. Choose its sign with a decreasing coordinate. Move until a coordinate becomes zero or a new vertex row becomes tight. Freeze new equalities and repeat. The number of moves is at most the number of edges plus the number of vertices.

The final matrix of tight constraints and statistics has independent columns on the positive support. This independence survives restriction to any subset $B'$ of the support. Write $V(B')$ for its incident vertices. Every other vertex row vanishes on those columns. Consequently
$ abs(B')<=abs(V(B'))+r, quad
 abs(supp z)<=3n_B+r=:N_0. $
For the second bound, at most $3sum_e z_e<=3n_B$ vertices are tight, since each edge touches a row.

#ss[#tag[What survives.] For the block application use $r=1+4K$ and pad unused statistics by zeros. The tilted tests were defined from $x/2$. Compression preserves the selected totals. Other packing constraints may fail at $z$, and the proof never invokes them there.]

#pp()
= Half marginals on a small core

#tag[Classical ingredient.] In any mixed hypergraph as on page 13, any rational fractional matching $z$ admits a distribution on matchings with edge marginals exactly $z_e/2$. This follows from the weighted theorem of Füredi, Kahn and Seymour [4, Theorem 3.1]. Give each size-two edge a private new vertex. Incidence feasibility and conflicts are unchanged. A mixed triple system cannot contain the Fano plane. The weighted bound then puts $z/2$ in the matching polytope by separation, since downward closure permits negative separating weights to be replaced by zero.

For completeness we give the special-case argument following [4], including the regular-support coloring step. Our algorithm will only need this distribution in components with at most $d$ edges.

== Induction on the number of edges
The empty case is immediate. A rational fractional point is a convex combination of rational vertices, so consider a vertex. Delete any zero coordinates by induction. If a nonisolated vertex has degree one or two, take a largest-weight incident edge $e$, using $z$ as the weights. For the closed conflict neighborhood $N[e]$, including $e$, we have
#eq[$ z(N[e])<=min(1,2z_e)+2(1-z_e)<=2. $]
The first term accounts for the chosen vertex. Each other vertex contributes at most $1-z_e$. Delete $e$ and apply induction. The probability of avoiding all its neighbors is at least $1-(2-z_e)/2=z_e/2$. Insert $e$ on a suitable rational fraction of these outcomes.

== The regular case
Suppose all positive degrees are at least three. The tight incidence rows have full column rank. Counting incidences gives at least three per nonisolated vertex and at most three per edge, with at most as many edges as tight vertices. Equality holds throughout. All edges and degrees have size three, and the unique tight solution has $z_e=1/3$.

The conflict graph has maximum degree at most six. Seven pairwise intersecting triples would each have to meet the other six exactly once, two at each of three vertices. Together they use seven vertices. Their fourteen cross-color vertex pairs would be distinct, but seven vertices have at most $floor(49/4)=12$ such pairs. This also proves the Fano exclusion above.

By Brooks' theorem [9] a proper six-coloring exists, using a greedy coloring when maximum degree is smaller. Take a uniformly random color, allowing empty classes, to give marginal $1/6$. This finishes the induction. In a bounded component enumerate all matchings and solve for rational probabilities by trying independent column supports with total mass one.

#pp()
= Peeling in bounded depth

Return to $z$ on page 13. A *peeled* edge is put aside for later reinsertion. A *deleted* edge is permanently lost. The distinction matters because we charge the latter by fractional mass. All edges remaining at a given stage are called live. Their $z_e$ never change.

== Step 2 · Trim and peel
Delete positive edges of weight less than $1/d$. This costs at most $N_0/d$ in mass and leaves all vertex degrees at most $d$. At each live vertex of degree one or two, mark an incident edge of maximum weight, breaking ties by index. A marked edge satisfies the closed-neighborhood bound on page 14 in the live hypergraph.

As long as the number $m_0$ of degree-one and degree-two vertices is greater than $N_0/d$, peel all marked edges simultaneously and recompute degrees. A batch removes at least $m_0/3>N_0/(3d)$ edges, so at most $3d$ such batches are needed.

== Step 3 · Delete at high-degree vertices
Let $B'$ be the live edges at stopping, and let $U$ consist of the vertices of degree at least four. Ignore isolated vertices. The support inequality on page 13 yields
$ abs(U) <= sum_(v in U)(deg v-3)
 <= sum_(1<=deg v<=2)(3-deg v)+3r <= 2N_0/d+3r . $
Indeed the total degree is at most $3abs(B')<=3abs(V(B'))+3r$. Delete all live edges touching $U$. Their mass is at most $abs(U)$ by the vertex constraints. Previously peeled edges are unaffected. Live degrees are now at most three.

== Step 4 · Break up large components
In the current conflict graph keep components of at most $d$ edges as separate cores. In each larger component greedily choose a maximal set at pairwise distances greater than $2d$. Radius-$d$ balls about these centers are disjoint and each contains at least $d+1$ graph vertices by connectivity. Delete the center edges, at most $N_0/d$ in all.

Every point of a large component was within distance $2d$ of a center. Continue the marking rule on those components with no stopping threshold. Once a vertex loses an incident edge, at most two remain, and both are peeled within two further batches. Induction on the pre-deletion distance from a center gives at most $4d$ batches. The total is at most $R_*=7d$. All permanent deletions together cost at most
#eq[$ N_0/d+2N_0/d+3r+N_0/d=4N_0/d+3r<=12 n_B/d+5r. $]

#pp()
= Freezing a product distribution

== Step 5 · Recover every retained marginal
Give each core component its own independent matching variable as on page 14. Reinsert peeled batches in reverse. Within a batch greedily color its conflict graph with at most $3d$ colors, since the maximum degree after trimming was at most $3(d-1)$. Insert one color at a time. Edges of one color in that batch are disjoint.

For a returning edge $e$, all earlier decisions that can block it concern edges live when $e$ was marked. By induction on the insertion order and the union bound, the probability $a_e$ that none of these neighbors was chosen is at least $1-(2-z_e)/2=z_e/2$. Give $e$ an independent coin of bias $z_e/(2a_e)$. Include it exactly when unblocked and the coin succeeds. This gives the required marginal regardless of correlations among earlier choices.

== Local inputs after global preprocessing
There are at most $3d R_*$ substeps after the cores. Each decision reads its own coin and fewer than $3d$ earlier neighbors, and can feed at most $3(d-1)$ later ones. A core variable can initially influence at most $d$ outputs. Both the variables read by any output and the outputs influenced by any variable are bounded in number by $J=(3d)^(3d R_*+2)$, by counting paths. Each $a_e$ can therefore be computed exactly by enumerating local inputs. Core variables have at most $2^d$ values. Fix the decision rules at this point.

== Step 6 · Preserve the statistics on one color at a time
Color variables so that no output reads two variables of a color. At most $J^2$ colors suffice, since each variable conflicts with at most $J(J-1)$ others. Keep the variables independent. With distributions of all other colors fixed, the $r$ expected statistics are jointly affine in the current probabilities. Their coefficients follow by local enumeration.

While the number of positive probabilities in this color exceeds the number of its variables by more than $r$, follow a nonzero kernel direction keeping all expectations and probability sums fixed. Stop at a zero probability and never restore it. Freeze this color. At most $r$ of its variables still have multiple possible values.

Finally discard all outputs depending on unfixed variables, at most $r J^3$. The fixed selected edges form a matching under any completion. The common deletion weights consist of half the mass permanently deleted on page 15 and the final selection probabilities of discarded outputs. Their sum is at most $Lambda_B$. The preserved expectations, together with support compression, prove Lemma 2.

#pp()
= Solving the packing programs

For completeness we derive the required rational approximation using multiplicative weights [10]. Remove zero right sides from the filtered packing on page 10. Their coefficients vanish after individual screening. Divide other rows by their right sides, obtaining $B x<=bold(1)$ with $m_0$ constraints. Each coefficient lies in $[0,1]$. Every column has at least one entry equal to 1 from a vertex constraint. Write $c$ for the profit vector on this page. An empty packing returns zero. Otherwise $Pi>0$.

== Rational updates
Set $zeta=1/(2H)$, all weights $w_i=1$ and all counts $h_e=0$. At the start of a step choose a column $e$ maximizing $c_e/(sum_i w_i B_(i e))$. Record
$ U=(sum_i w_i) c_e/(sum_i w_i B_(i e)) >= Pi . $
The inequality follows by multiplying each column's ratio bound by its weighted load times the optimal fractional choice, then summing. Increase $h_e$ by one and multiply each $w_i$ by $1+zeta B_(i e)$. Denote the maximum load by $R=max_i (B h)_i$. Upon reaching $R>=m_0/zeta^2$, return $x=h/R$. At most $ceil(m_0^2/zeta^2)$ steps are needed because total load increases by at least one per step.

== A certificate from the same updates
Let $U_*$ be the smallest recorded upper bound so far, optionally also using $sum_e c_e$. At each step the sum of weights grows by a factor $1+zeta c_e/U$. Using natural logarithms, the heaviest loaded row gives the lower estimate below via $log(1+t)>=t-t^2/2$ for $t>=0$ and $B_(i e)^2<=B_(i e)$. Thus
$ (zeta-zeta^2/2)R<=log sum_i w_i<=log m_0+zeta c^top h/U_* . $
For any positive $R$, $h/R$ is feasible and
#eq[$ (c^top h)/(R U_*) >= 1-zeta/2-(log m_0)/(zeta R). $]
At the load threshold this exceeds $1-2zeta=1-1/H$, proving the guarantee. No logarithm is needed in the implementation.

== Why the code always stops early on nonempty packings
Before the next step the code returns as soon as the exact left side reaches $1-2zeta$. One step before the threshold would be crossed, $R>=m_0/zeta^2-1$ since no load increases by more than 1. Then the final loss term is at most $zeta m_0/(m_0-zeta^2)<=16zeta/15$, using $zeta<=1/4$. This already suffices. Updating the upper bound once more before testing can only help.

#pp()
= Cutting off expensive rows

In X we will pay an additive amount per low block proportional to its first price. To keep these amounts small relative to the optimum, we first solve a high-fee prefix. A second shift controls the extra cost at this boundary.

== Constants for a given precision
Recall $K=H^2$, $rho=1+1/H$, $W=rho^(2K)$. Use Lemma 2 with
$ r=1+4K, quad d=ceil(72W H), quad tau=1/(12(Lambda+1)H^2). $
For each of the $K$ position shifts of X use every cut $j=0,dots,K-1$. The prefix $I$ consists of all complete tiers with price at least $theta_j=tau G rho^(-j)$. It may be empty or may include all positive-fee rows. Keep the remaining partition, allowing a first block that is a tail.

== Exact prefix without a dependence on the size of fees
Each edge in $I$ costs at least $tau G/rho^K$. The optimal prefix thus uses at most $ceil(rho^K/tau)$ edges, a constant for fixed $H$. We can enumerate all allowed supports up to this size, reject infeasible ones by a flow test with exact row totals and upper column bounds, and take one of minimum total listed fees. The support of the optimal prefix is among them.

Append a free dummy row to fill residual demands, cancel cycles and discard the dummy row. No real edge is added. Each partial column had both real and dummy incidence. The forest over $abs(I)+1$ rows has at most $abs(I)$ edges beyond one per column, proving the partial-column invariant. The prefix costs at most $O_I$. For later addition we use
$ O_I <= F_I + rho(O_I-D_I)-p'(F_I-D_I). $
The excess on the right is $(rho-1)(O_I-D_I)+(1-p')(F_I-D_I)>=0$ by the initial-interval inequality on page 4.

#cap[#tag[Equivalent enumeration.] The implementation takes subsets of $q=min(m,floor(G/f))$ columns, where $f$ is the lowest positive fee in the nonempty prefix. At least one such subset contains all columns of an optimal prefix. Add a free dummy row and recurse over all possible leaves of the forest. A leaf transmits the smaller of the two residual margins. This also enumerates only a constant-size subproblem after the subset is chosen.]

== Two sums over low blocks
Their first prices sum to at most $tau G rho/(rho-1)$ by geometric decrease. Let $E$ be the sum of $u_0 e_b$ over them. Besides the boundaries on page 5, at most the cut contributes a new charge. An optimal edge in row $i$ pays at this cut only when $theta_j<=U_i$ and then pays less than $theta_j$. Summed over $j$ this is at most $U_i rho/(rho-1)$. Averaging over the two shifts therefore gives
#eq[$ ave E <= (1+rho) xi O . $]

#pp()
= The global approximation ratio

In each low block, evaluate the actual feasible flows for all surviving guesses and keep the cheapest one before continuing. The history invariant and the comparison hold for whatever earlier choices reached the block. For the comparison guess, page 11 gives
$ Q <= u_0 s_b + rho (O_B-D_B)-L_0, quad
 Pi>=F_B-D_B-rho Z_B-b u_0-L_0. $
Indeed $v_i-d_i$ is a nonnegative first-contact count. In the page 12 bound the coefficient of $L_0$ is $p'-1<0$. Also $s_b+p'b<=(1+p')e_b$. Thus
$ C_B <= & F_B+rho(O_B-D_B)-p'(F_B-D_B) + rho p' Z_B \
        & + (1+p')u_0 e_b + 6 Lambda_B u_0 . $

== Sum before taking the best shift
The last term is controlled by the local spread estimate and the choice of $d$.
$ 6 Lambda_B u_0 <= 6(Lambda+1)u_0 + (72W)/d F_B . $
Over all low blocks its sum is at most $rho O/H+O/H$ by page 18, using $G<=2O$. Add the high prefix, allow its nonnegative term $rho p' Z_I$, and average. Since $O-D<=O$ the result is
#eq[$ C_X &<= O + (1-p')(F-D) + rho p' Z + x_0 O, \
 x_0 &= (rho-1)+(1+p')(1+rho)xi+(rho+1)/H . $]
We used the minimum cost across all pairs of shifts. Return the least-cost flow among X, A and the greedy baseline.

== Cancellation of the event charge
Because $(1+rho)p'=(2+1/H)(1-1/H)/2<1$, we have $rho p' Z<=(1-p')Z$. Now $O-T=F-D+Z$. Add the bound for X to $1-p'$ times the bound for A. Their $T$ terms cancel. With $O>0$ this gives
#eq[$ min(C_A,C_X)/O <= (3-2p'+(1-p')a+x_0)/(2-p') = B(H) . $]
Substitution of $xi=rho/H$, $a=2(rho-1)+2xi$ and $p'=(1-1/H)/2$ gives the formula on page 2. In particular
$ B(16384)=288309545015476223/216177180160294912 < 1.334 . $
#tab((1fr,1.3fr,1.75fr,1.1fr),
 [*Precision* $H$],[*Width* $K$],[*Bound* $B(H)$],[*Below 1.334*],
 [4,096],[16,777,216],[1.33468986],[No],
 [8,192],[67,108,864],[1.33401155],[No],
 [16,384],[268,435,456],[1.33367243],[Yes])
The comparison used only the existence of an optimal forest, with no access to that forest during the algorithm.

#pp()
= Complexity and representation

We count exact rational operations and comparisons. For fixed $H$ this count is polynomial in $n,m$, and the bit length of every intermediate number is polynomial in the total input length. The precision is fixed before the input instance is presented.

== Arithmetic count
Sorting and fee grouping require comparisons. Only $K$ tier shifts and $K^2$ shift-cut pairs are needed. The high support size is constant, so enumeration is polynomial. Feasibility on each support can use shortest augmenting paths, independently of amount magnitudes.

In A, each of at most $K$ pairs has $O(N log(2N))$ grid values and a bin between $-2J_0$ and $2J_0$. This bin can be found by binary search on that range. Each of the $L+1$ unmatched counts lies between zero and $M$. The state bound is polynomial at fixed $K$, even with full histories. Sort by key to perform merging. The final release repair requires at most $L$ moves.

For each low block, X considers at most $(m+1)^K$ guesses. The list of stars is polynomial because each touches at most three vertices and has at most two deadlines. All knots come from this list and the original column capacities. Page 17 bounds packing updates. A kernel direction requires only rational elimination. The number of colors, the local dependency size and the support of a core variable are bounded in terms of $H$ alone. Every probability move removes a positive coordinate. Bounds involving a ceiling of a varying count, such as $ceil(12 n_B/d)$, can be computed by comparisons on a polynomial-size integer interval.

== Bit lengths
Clear supply and demand denominators by a common product, and clear fees separately. Flow augmentations, leaf removals, reservations and sequential filling preserve integral amounts at that scale. Between blocks only true balances are passed forward. The grid and the signed coordinates require finite sums, integer multiples and comparisons. Each packing weight is a product of polynomially many fixed rational factors.

In support compression and within each variable color, the equality rows come from a fixed table. After clearing denominators, minors give an integer kernel direction of polynomial bit length. If the current coordinates have common denominator $M_0$, the next common denominator divides $M_0 abs(q)$ for a nonzero direction entry or incident sum $q$ at a newly tight bound. Bit lengths therefore add over the steps. Exact elimination can use ratios of minors.

Coin biases are computed at bounded depth. Between colors, each coefficient is rebuilt by summing local expectations, each involving a bounded product of probabilities. The resulting polynomial growth in bit lengths is composed a constant number of times. This completes the complexity proof of Theorem 1.

#pp()
= The reference parameterization

The executable implementation also offers evidence for the theorem via an earlier version of Lemma 2. We give the parameter differences here so that the two proofs can be checked independently. The shorter structural argument on page 15 suffices for Theorem 1.

== An alternative removal schedule
In the first peeling phase replace the threshold $N_0/d$ by $N_0/d^2$. There are at most $3d^2$ batches. At stopping, call degrees at least four high. The total number of incidences at high vertices is at most $8N_0/d^2+12r$ since each such degree is at most four times its excess over three. Do not yet delete these incidences.

Build an auxiliary graph on live edges. Join edges through shared vertices of degree at most three at this instant and keep the auxiliary graph fixed. A component of at most $d$ edges that touches a high vertex is deleted in full. This deletes at most $8N_0/d+12d r$ edges. Each other small component is a core, isolated also for the full conflicts.

In large components choose centers as on page 15, now in the fixed auxiliary graph. Delete them, and propagate only via the vertices used for the auxiliary graph. After losing an edge, each such vertex has at most two edges left. In at most $4d$ rounds all noncore live edges are peeled. Each marking step still satisfies the closed-neighborhood bound in the full live hypergraph, because only the marking vertex needs degree at most two.

== Larger constants, same ratio
The total deleted mass including initial trimming is at most
$ 10 N_0/d + 12d r <= 30 n_B/d+15d r . $
The parameters used for the longer schedule are
$ R_* &= 3d^2+4d, quad J=(3d)^(3d R_*+2), \
 Lambda &= r(15d+J^3), quad Lambda_B=Lambda+ceil((30n_B)/d), quad
 d=ceil(180 W H). $
Retain $tau=1/(12(Lambda+1)H^2)$. The variable part of the block error becomes $(180W/d)F_B<=F_B/H$. The fixed part again sums to at most $rho O/H$. This leaves $B(H)$ unchanged.

#ss[#tag[Bounded computation.] For a block with $M$ columns, the executable can cap the tilt budget at $M$. When the true budget is at least $M$, the unperturbed slope is at least $-M$ from residual capacities and a nonnegative count term. Both tilts can use zero. The loss estimate continues to use the true budget.]

#pp()
= Tests and limitations

The proof and the engineering objective have different scales. At $H=16384$, $K=268435456$. The precision-dependent high-prefix enumeration can be prohibitive even on small instances. Its support bound is constant only in the sense of fixed-precision complexity. We have not run the full low-block algorithm at the theoretical parameters on a large instance.

== What was tested
#tab((2.2fr,1.15fr,3.95fr),
  [*Check*],[*Count*],[*Evidence*],
  [Opening repair],[39,152],[Monotone prefix profiles and disjoint advances.],
  [Direct comparison],[679],[Small blocks with fully enumerated opening plans.],
  [Exact-prefix branch],[1,340],[Scaled rational inputs checked by an independent integer allocation dynamic program.],
  [Shift and cut logic],[56,344],[Explicit offsets compared with compressed layouts.],
  [Reduced parameters],[505],[Low blocks within 401 layouts. Thresholds were deliberately changed to reach these branches.],
  [Matching checks],[704],[Separate implementation of small complete rounding cases, including repeated hyperedges.],
  [Comparison sets],[139,296],[Blocks checked by a separate support enumerator, including 9,898 intermediate deadline states.],
  [Prefix optimum],[1,006],[Independent support feasibility tests by cut inequalities.],
  [Packing checks],[176],[Rational objective comparisons on 88 certified linear programs, with two settings per program.],
)
#cap[These counts use different units. They can overlap. In particular, the small full-parameter examples exercised the all-high or free branch. They provide no measurement of the approximation factor on large inputs.]

== Reproduction and proof status
In the accompanying matching directory, run #raw("test_tiered.py"). In the local rounding subdirectory run #raw("test_thirds.py") and #raw("test_half.py"). These scripts use Python 3.10 or later with assertions enabled. The independent records are in the TieredReview, ThirdsReview and SolverReview directories. The example on page 2 is unchanged by permuting the columns back to input order.

The Lean checks now connect the shorter removal schedule to actual block costs through the signed variant on pages 23–25. The full mathematical guarantee relies on the written proof. For an individual transportation instance, the separate #raw("certified.py") interface offers a practical feasible solution and an independently checkable bound.

#pp()
= One signed statistic per prefix

An alternative to page 12 cuts the number of statistics from $4L+1$ to $L+1$ and lowers the block error. All capacity comparisons and the packing solver remain unchanged. The Python reference uses page 12. The formal block argument on page 25 uses this alternative.

== Use the common deletion vector
The construction of Lemma 2 preserves linear equalities of arbitrary sign before deletion. Thus for any signed rational test vectors $v$ in the chosen list there is one vector $eta>=0$ with $sum_e eta_e<=A$ such that
#eq[$ ⟨ y-X,v ⟩=⟨ eta,v ⟩ . $]
Here $X$ is the selected matching indicator, $y=x/2$, and $A$ is a common bound known before selecting the tests. The brackets denote dot products. The deletion weights need not equal $y-X$ entry by entry. Nonnegativity in Lemma 2 was used to infer the direction of loss from this identity.

== The supporting slope at one threshold
Suppress the prefix index and write $s$ for its count guess, $a_0$ for its supply and $a_e$ for the star's supply in this prefix. Extend each residual vector $r_e$ by $c_j$ outside its star. Let $F_l (c)=sum_j (c_j-l)_+$. Choose a knot $l$ minimizing $phi_y (lambda)+2A lambda$ over $lambda>=0$ as on page 12. For a parameter $theta in [0,1]$ define
$ m(v)=bold(1)_(v>l)+theta bold(1)_(v=l), quad M(c)=sum_j m(c_j), \
 d_e=M(c)-M(r_e), quad h_e=k_e-d_e, quad
 gamma=s+2A-M(c)-⟨ y,h ⟩ . $
The two endpoints of $theta$ give the right and left slopes of the tilted objective, respectively. For $l=0$ use $theta=0$. For $l>0$ interpolate to make $gamma=0$. This is a rational choice with $gamma>=0$ and $l gamma=0$. We have $0<=d_e<=2$ because a star changes at most two balances.

== Keep only the intercept
Choose the signed statistic
#eq[$ z_e=w_e (l)-l h_e=F_l (c)-F_l (r_e)-a_e+l d_e . $]
For each changed column the positive-part difference is at least $c_j-r_(e j)-l$. The total reserved amount is at least $a_e$, even if one row is later than the current prefix. Therefore $z_e>=-2l$. The common deletion identity gives $⟨ y-X,z ⟩ >= -2 A l$ without an upper bound on $z_e$.

#pp()
= Charging the signed variant

Reserve the matched stars. Let $b$ be the residual vector and $a=a_0-⟨ X,a_e ⟩$ the shared supply through this prefix, interpreting $a_e$ inside the brackets as the vector over stars. Disjointness gives
$ F_l (b)=F_l (c)-sum_e X_e (F_l (c)-F_l (r_e)), quad M(b)=M(c)-⟨ X,d ⟩. $
Use the real number
#eq[$ q=s+2A-⟨ y,h ⟩-⟨ X,d ⟩=M(b)+gamma>=0. $]
The intercept identity on page 23 now gives
$ q l+F_l (b)-a=phi_y (l)+2A l+⟨ y-X,z ⟩>=0 . $
At any $lambda>=0$, the supporting line of each positive part at $l$ has slope $-m(b_j)$. Thus
$ q lambda+F_lambda (b)-a >= q l+F_l (b)-a+(lambda-l)gamma>=0, $
since $l gamma=0$. No count statistic was assumed preserved.

== A real quota for extra cells
The largest-sum formula gives coverage by the largest $ceil(q)$ balances, or all columns if fewer. There is one fixed order of balances for every prefix. With the fill on page 8 the number of extra cells is at most $max(ceil(q)-1,0)<=q$. It is essential that we count extra cells here. The number of columns used may exceed $q$.

== The last statistic is shared by all prefixes
Restore prefix indices. Include one more statistic $g_e=sum_t Delta_t d_(e t)-b_e<=2u_0$. Its loss is at most $2A u_0$. Summing the quotas and adding the prepaid extra cells gives
$ C_B-F_B &<=sum_t Delta_t q_t + sum_e X_e b_e \
 &=Q+2 A u_0-⟨ y,P ⟩+⟨ y-X,g ⟩ \
 &<=Q-⟨ y,P ⟩+4A u_0. $
Only $L+1$ statistics were used. Padding to $K+1$ makes their number uniform. The comparison construction and averaging on pages 18–19 therefore apply with the same or smaller costs.

#ss[#tag[Parameters.] With the refined allowance $A=B_*+6n_B/d$ on page 25, take $d=ceil(24W H)$ and $tau=1/(8 B_* H^2)$. The total error from the variable part is at most $O/H$. The fixed part contributes at most $rho O/H$. The approximation ratio stays the same.]

#pp()
= What the Lean verification establishes

The Lean 4.19 module #raw("TransportLink.lean") connects the matching argument to the signed capacity proof. It requires no coloring assumption on the small components.

== The graph argument
In the conflict graph a clique of seven would have fourteen distinct mixed pairs on seven vertices. Page 14 excludes this by counting. The same count is formalized in #raw("SixFano.lean"). A specialized proof of the six-color conclusion works by induction on finite induced subgraphs. If a vertex has fewer than six neighbors, extend a coloring after removing it. Otherwise choose a vertex with two nonadjacent neighbors $u,v$.

If coloring were impossible, take a smallest induced set containing $u,v$ in which they cannot be given the same color. Every other vertex has all six neighbors in that set and cannot see both endpoints, by deletion and extension. The common neighbor chosen above is therefore outside it. Both sides, sharing only $u,v$, are proper induced subsets. In the first side one endpoint must have at least three neighbors, since otherwise a common unused color would exist. On the other side that endpoint has at most three neighbors. It can be recolored to separate the two colors. Permuting the palette glues the two colorings, a contradiction.

== From fractional data to a block
The small core has degree at most three. After low-degree cases, every active vertex has degree three. If the minimum positive coordinate is $mu<1/3$, subtract a $3mu$ share of the uniform vector $1/3$ and renormalize by $1-3mu$. This leaves a feasible fractional vector with smaller support. Sample the uniform part by the same six-color rule and mix it with the inductive distribution. Otherwise every entry equals $1/3$, and the six-color rule alone suffices. This avoids an extreme-point decomposition in the formal core proof.

== Accounting for the refined allowance
Each of the $3d dot 7d$ substeps on page 16 has expansion factor $1+3(d-1)<=3d$ in either direction. An output starts with one input and a core input can initially affect $d$ outputs. Therefore each output reads at most $R_0=(3d)^(21d^2)$ variables and each variable affects at most $d R_0$ outputs.

The conflict degree is at most $d R_0 (R_0-1)$, so $d R_0^2$ colors suffice. For $r$ statistics, at most $r$ variables remain unfixed per color. Discarding their outputs costs at most $r d R_0^2 dot d R_0$. Earlier permanent deletions cost only half the page 15 bound, at most $6 n_B/d+5r/2$ since $d>=2$. Thus
#eq[$ B_* = r R_0 (d R_0)^2+5r/2, quad A=B_*+6 n_B/d . $]
The verified block conclusion assumes the fractional tests, correct prepayments and residual input data consistent with the matching. It supplies the common sorted fill and the inequality on page 24. Merged and separate builds agree on 276 theorems in 48 files, including auxiliary results. The comparison stars, dynamic program, averaging and complexity still require the written proof. The last ratio calculation is checked separately given the two cost estimates.

#pp()
= Why every subset fits

Fix tier $t$ in the comparison on page 11. Let $U$ consist of the columns touched by the whole optimal prefix, and let $v_j$ be the amount it uses on column $j$. Write $a_j^0=b_j-c_j$ for the use by our actual rows preceding the block. Include exhausted columns with $c_j=0$. Equality of the two preceding supply totals gives
#eq[$ sum_(j in U)c_j-A_t = sum_(j in U)(b_j-v_j)+sum_(j in.not U) a_j^0 >=0. $]
Exactly $s'_t$ of these columns have positive balance. The optimal prefix has used $A_t$ units more than the actual history.

== The inequality for a started star
For every comparison star that has started, $J_e subset.eq U$ and $b_j=c_j$ on $J_e$. Let $K_e$ consist of its $k_(e t)$ columns still counted. We claim
#eq[$ a_e (t)+sum_(j in J_e without K_e)r_(e j)>=sum_(j in J_e)v_j. $]
Until the first deadline, the prefix uses these columns only for included rows. An already reserved second row may lie beyond the prefix. It is absent from $a_e (t)$, and its whole column is removed from the shared set. From the last deadline onward, all included rows are in the prefix and the left side is the total original capacity.

Between two deadlines, let $alpha,beta$ be the original row's flows on the early and late columns. The late one has had no further contact. Filling it first puts at most $alpha$ on the early one. Thus the left side is at least $alpha+beta+c_"early"-alpha$, which covers the entire early column and $beta$ on the late column.

Add these inequalities over any subset of the started stars. The first display permits the loss of at most $sum_(j in J_e)(b_j-v_j)$ per star. Removing the counted columns and allowing the rest at residual capacity therefore covers the supply after subtracting reserved rows. Future stars avoid $U$. Neither this step nor the count comparison uses the sign of the profit.

== A shortcut that fails
Take balances $(2,4)$, three successive rows $(2,2,1)$, one unit left for later blocks, and guesses $(1,1,2)$. Reserve the first row on column one until tier 1 and the last on column two until tier 3, indexing from 0. Selecting both stars or neither passes the signed tests on every prefix. With only the second, tier 1 needs four units in one column, yet the larger balance is three. At $lambda=2$ the two signed coefficients are $-2$ and $1$, with right side zero. This example concerns arbitrary stars. The comparison above prevents exactly this failure.

#pp()
= References
#set par(justify:false,leading:0.81em,spacing:1.18em)
#set text(size:12.45pt)
#let cite(n,body)=block(above:10pt,below:12pt)[#grid(columns:(25pt,1fr),[#tag[\[#n\]]],[#body])]
#cite(1)[Z. Liang, S. Li, Y. Chen and Z. Xu. Complexity and approximation algorithms for fixed charge transportation problems. _Journal of Computer and System Sciences_ 162 (2026), 103830. Theorem 1.1. #doi("10.1016/j.jcss.2026.103830")]
#cite(2)[Y. Chen, S. Li and Z. Liang. Complexity and approximation algorithms for fixed charge transportation problems. Earlier manuscript, 2025. See #link("https://arxiv.org/pdf/2504.18037#page=7")[Section 4 on the sorted fill for PFCT-S].]
#cite(3)[P. Zhu, G. Chen, Y. Chen and A. Zhang. On the pure fixed charge transportation problem. _Discrete Optimization_ 55 (2025), 100875. Public section summary on the best-fit algorithm. #doi("10.1016/j.disopt.2024.100875")]
#cite(4)[Z. Füredi, J. Kahn and P. D. Seymour. On the fractional matching polytope of a hypergraph. _Combinatorica_ 13 (1993), 167–180. Theorem 3.1 and its regular case, p. 173. #doi("10.1007/BF01303202")]
#cite(5)[Y. H. Chan and L. C. Lau. On linear and semidefinite programming relaxations for hypergraph matching. _Mathematical Programming_, Series A. See also the #link("https://cs.uwaterloo.ca/~lapchi/papers/hypergraph.pdf#page=6")[prior work discussion and Section 2]. #doi("10.1007/s10107-011-0451-5")]
#cite(6)[O. Parekh and D. Pritchard. Generalized hypergraph matching via iterated packing and local ratio. WAOA 2014. See #link("https://arxiv.org/pdf/1604.00322#page=2")[Theorem 2 and the definition of bipartite hypergraphs]. #doi("10.1007/978-3-319-18263-6_18")]
#cite(7)[F. Grandoni, R. Ravi and M. Singh. Iterative rounding for multi-objective optimization problems. ESA 2009. See #link("https://people.idsia.ch/~grandoni/Pubblicazioni/GRS09esa.pdf#page=8")[Section 3 on bipartite matching]. #doi("10.1007/978-3-642-04128-0_9")]
#cite(8)[W. Ogryczak and A. Tamir. Minimizing the sum of the $k$ largest functions in linear time. _Information Processing Letters_ 85 (2003), 117–122. #doi("10.1016/S0020-0190(02)00370-8")]
#cite(9)[R. L. Brooks. On colouring the nodes of a network. _Mathematical Proceedings of the Cambridge Philosophical Society_ 37 (1941), 194–197. #doi("10.1017/S030500410002168X")]
#cite(10)[S. Arora, E. Hazan and S. Kale. The multiplicative weights update method. A meta-algorithm and applications. _Theory of Computing_ 8 (2012), 121–164. #doi("10.4086/toc.2012.v008a006")]

#cite(11)[H. Wang. The approximation complexity of minimum-entropy and concave-cost couplings. Preprint (2026). #link("https://arxiv.org/pdf/2612.12535#page=31")[Corollary 6.2, p. 31], for uniform fees with one uniform marginal.]

#v(5pt)
#cap[The links to public manuscripts identify the sections used in the proof. The comparison of prior work is limited to the model and accessible materials described on page 3.]
