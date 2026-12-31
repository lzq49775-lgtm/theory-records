#set document(title:"A uniform polynomial exponent for source-dependent fixed-charge transportation",keywords:("approximation algorithms","fixed-charge transportation","hypergraph matching","simultaneous rounding"))
#let ink=rgb("#162634")
#let sea=rgb("#006762")
#let mute=rgb("#486073")
#let sans="Arial"
#let label(body)=text(font:sans,size:8.2pt,fill:mute,weight:"bold",tracking:0.55pt,body)
#set page(paper:"a4",margin:(left:23mm,right:23mm,top:24mm,bottom:23mm),
header:context [#if counter(page).get().first()>1 [
#grid(columns:(1fr,auto),label[FIXED-CHARGE TRANSPORTATION],label[APPROXIMATION ALGORITHMS])
#v(1pt)
#line(length:100%,stroke:0.48pt+rgb("#aebec5"))]],
footer:context [
#line(length:100%,stroke:0.48pt+rgb("#aebec5"))
#v(1pt)
#grid(columns:(1fr,auto),label[RESEARCH MANUSCRIPT   /   DECEMBER 2026],label[#counter(page).display("1")])])
#set text(font:"Libertinus Serif",size:12.45pt,fill:ink,lang:"en")
#set par(justify:true,leading:0.75em,spacing:0.94em)
#set math.equation(numbering:"(1)")
#show heading.where(level:1): it=>block(above:0pt,below:11pt)[#text(font:sans,weight:"bold",size:16.2pt,fill:ink)[#it.body]]
#show heading.where(level:2): it=>block(above:12pt,below:6pt)[#text(font:sans,weight:"bold",size:11pt,fill:sea)[#it.body]]
#show link: it=>text(fill:sea,it)
#let th(s)=text(weight:"bold",fill:sea,s)
#let panel(body)=block(width:100%,above:9pt,below:9pt,inset:9pt,fill:rgb("#eff6f5"),stroke:(left:1.55pt+sea),body)
#let dotp(a,b)=$lr(chevron.l #a,#b chevron.r)$
#let opt=math.op("OPT")
#let supp=math.op("supp")
#let end=math.op("end")
#let EE=math.bb("E")
#let N=math.cal("N")
#let ref(url,body)=link(url,body)
#let p()=pagebreak()
#let tab(cols,..args)=block(width:100%,above:7pt,below:7pt)[
#set text(size:10.55pt)
#set par(justify:false,leading:0.48em)
#table(columns:cols,inset:(x:5pt,y:5pt),stroke:(i,j)=>(bottom:0.4pt+rgb("#afc4c5")),fill:(i,j)=>if j==0 {rgb("#e8f2f1")},..args)]
#label[COMBINATORIAL OPTIMIZATION]
#v(8pt)
#block[#set par(justify:false,leading:0.38em)
#text(size:20.8pt,weight:"bold")[A uniform polynomial exponent for \ source-dependent fixed-charge transportation]]
#v(4pt)
#th[Abstract.] A source pays the same fee for each destination it serves, regardless of volume. We give a deterministic $(4/3+epsilon)$-approximation on complete, exactly balanced instances with rational data. The number of arithmetic operations is $g(1/epsilon)(n+m)^c$, with an absolute exponent $c$. The bit complexity has the analogous parameter dependence. The earlier construction in [1] achieved the same limiting factor with input exponents depending on the precision.

Two reservation families now compete inside each block of prices. A joint count of expiring reservations bounds their combined profit against any reference flow, even one with cycles. A grid measured in units of local cost replaces enumeration of all column counts. A block whose cost is small on this scale can be solved on a bounded set of the largest residual columns. This removes both the dynamic program for opening columns and the global enumeration of expensive prefixes. The parameter factor remains very large.

== 1  Model and result
There are $n$ sources and $m$ destinations with positive rational supplies $a_i$ and demands $b_j$ of equal total. Any nonnegative flow $x$ with these row and column sums is admissible. For rational $f_i>=0$ minimize
$ C(x)=sum_i f_i abs({j:x_(i j)>0}). $
We denote the minimum by $O$. There are no further charges or arc restrictions. In particular, flow is divisible. This is balanced PFCT-S in the terminology of Liang, Li, Chen and Xu [2].

#panel[#th[Theorem 1.] For every integer $H>=2$, put $t=1/H$. The algorithm below returns a feasible flow of cost at most $B(H) O$, where
$ B(H)=4/3+3t+23/3 t^2+6t^3+3t^4. $
Its arithmetic count is at most $g(H)(1+n+m)^13$ and its bit cost at most $g_1(H)(1+L_"in")^(c_1)$ for an absolute $c_1$ and computable functions, where $L_"in"$ is the binary input length. We may take $g(H)=2^(2^(2^(O(H))))$.]

Doubling $H$ from two until $B(H)<4/3+epsilon$ gives the claim for each positive rational precision. For example, $B(8192)<1.334$. The guarantee concerns a family of algorithms. The limiting factor $4/3$ itself is not attained by this bound.

#p()
= 2  The role of a block
== Relation to earlier results
Liang et al. [2] give a factor of two and ask whether it can be improved. Their $6/5+epsilon$ result requires uniform fees. The early manuscript [3, §4] gives the sorted fill used here. The public description of Zhu et al. [4] restricts the source-fee result to few destinations. Wang [5, Corollary 6.2] proves constant-gap hardness for uniform fees even with one uniform marginal. A factor tending to one would therefore face a distinct obstruction.

The reference record [1] already proposes $4/3+epsilon$. We retain separate deadlines, positive packing tests, signed capacity recovery and mixed-hypergraph rounding. Comparing both families on the same residual instance lets us price their loss jointly and bound both enumerations by local cost. Section 12 proves a uniform bit bound.

== Prices, histories and greedy cost
Sort rows by decreasing fee with fixed ties. Defer free rows to the end. Balance and complete adjacency permit any order for them, including when all rows are free. Fix an optimal reference flow, which exists by finiteness of the supports. It need not be acyclic.

Write $rho=1+1/H$, $K=H^2$ and $delta=H^(-2)$. From the highest remaining positive fee $q$, form a tier of all remaining rows with $rho f_i>=q$ and charge them price $U_i=q$. Thus $f_i<=U_i<=rho f_i$. Partition tiers into consecutive blocks as in Section 11. In a block $B$ let $u_0>dots>u_(L-1)>0$ be its prices, $L<=K$, $u_L=0$, $Delta_j=u_j-u_(j+1)$ and $h_i$ the local tier of row $i$. Write $u=u_0$.

Write $0<=c'_j<=c_j<=b_j$ for exit balance, entry balance and demand. After $b$ rows, at most $b$ columns are partial, i.e. $abs(P(c))<=b$ for $P(c)={j:0<c_j<b_j}$. Each block of $n_B$ rows will satisfy
#block[#set math.equation(numbering:none)
$ P(c') without P(c) subset.eq R(c,c') := {j:0<c'_j<c_j}, quad abs(R(c,c'))<=n_B. $]
A newly partial column must have lost capacity. Bounding these *local splits* therefore gives $abs(P(c'))<=b+n_B$ by induction from the empty prefix. Omit exhausted columns for computation, leaving $M$ positive balances.

Let $F=sum_(i in B) f_i$. Filling block rows in order into balances sorted once from largest to smallest costs $G$ and splits at most the last column used. Every extra cell within a row exhausts a distinct preceding column.

#panel[#th[Algorithm overview.] Reset demands for each shift. Use Section 10 to solve each block exactly or compare both packing routines over all guesses with the sorted fallback. Pass the winner's actual balances to the next block. Finish free rows and compare total costs over shifts.]

#p()
= 3  A joint count of expiring reservations
Write $v_i$ for the number of reference cells in row $i$, and $d_i$ for how many of these columns have appeared in a previous row. Set
$ U=sum_(i in B)U_i, quad V=sum_(i in B) U_i v_i, quad D=sum_(i in B) U_i d_i . $
Let $s_b,e_b$ be the distinct columns and cells of the previous reference rows, $E=u e_b$. At the end of tier $t$, count the columns touched by the entire reference prefix, separating those with $c_j>0$ from those with $c_j=0$. Call the counts $s_t^*$ and $l_t$. By charging each first appearance once,
$ L_0=sum_t Delta_t l_t, quad Q_*=sum_t Delta_t s_t^*=u s_b+V-D-L_0. $ <count>

== Two separate families
Use rows in $B$ with $d_i=0$ whose columns are all still full. A deadline is the tier of the specified next contact, or $L$ if outside the block or absent. Each reservation earns the price of its first row less the sum of its column deadline prices. Discard nonpositive profits.

+ *Pairs.* For $v_i=1$ reserve that row on its column until its next contact.
+ *Mixed stars.* For $v_i=1$ also include the next row on the column if it is in this block and uses only this column. The deadline is the first contact after the included rows. For $v_i=2$ reserve the row on both columns with deadlines at their respective next contacts.

Each family separately has disjoint vertex sets. An added row necessarily has a repeat and cannot start another reservation. Write $A,X$ for their profits. Set $Y=A+X$.

#panel[#th[Lemma 2.] Every admissible history and every reference table satisfy
$ Y>=3U-V-3D-2(b u+L_0). $ <joint>]

#th[Proof.] Temporarily ignore missing columns and expiry. A row with no repeat earns two prices if $v_i=1$, one if $v_i=2$ and none otherwise. This covers $3-v_i$. For each lost start assign one missing column. Within each family these witnesses are distinct. Partial columns lose at most $b u$ and exhausted ones at most $L_0$ per family.

Each repeat pays for at most two deadlines. A row with $d_i=v_i=1$ pays for at most one. If a pair expires there, the mixed star includes the arriving row and cannot expire there. The net contribution in this case is at least $-1=3-v_i-3d_i$. For $d_i>=1,v_i>=2$, use $-2d_i>=3-v_i-3d_i$. Sum with tier prices and drop negative profits. $square$

#p()
= 4  Why every subset fits
Consider a candidate *star* consisting of one row and one column, two rows and one column, or one row and two columns. Enumerate every such choice that fits in total, and every column deadline $ell_j$ from the last row tier through $L$. For the pair routine restrict to the first shape. Place rows of a one-column star entirely in that column. In the two-column case fill the later deadline first, breaking ties by index. A star starting at tier $h$ has
$ k_(e t)=abs({j in J_e:h<=t<ell_j}), quad
 P_e=sum_t Delta_t k_(e t)-b_e=u_h-sum_(j in J_e)u_(ell_j). $
Here $J_e$ is its column set and $b_e=u_h$ prepays a possible extra cell in the two-column case, zero otherwise. Keep $P_e>0$. The star leaves vector $r_e$ with entries $c_j$ off its columns. Write $a_e(t)$ for the sum of its row supplies through $t$ and $a(t)$ for the entire block prefix supply.

#th[Lemma 3.] For either reference family and any subset $S$ of it, after preallocating $S$ the supply $a(t)-sum_(e in S) a_e(t)$ fits in $s_t^*-sum_(e in S) k_(e t)$ residual columns. In particular $1<=s_t^*<=M$, and $G<=F+Q_*$.

#th[Proof.] Let $J$ be the columns used by the whole reference prefix through $t$ and $x_j$ its use of column $j$. Equality of the totals for earlier rows gives
$ sum_(j in J)c_j-a(t) = sum_(j in J)(b_j-x_j)+sum_(j in.not J)(b_j-c_j). $ <cancel>
This includes exhausted columns. Future stars miss $J$. For a started star let $K_e$ be its still counted columns. Its columns lie in $J$ and were full at entry. We claim
$ a_e(t)+sum_(j in J_e without K_e) r_(e j)>=sum_(j in J_e)x_j. $ <local>
When all its columns are removed, only included rows have touched them. A reserved second row after $t$ contributes to neither side. When none is removed, all included rows are in the prefix and the left side equals total capacity. Between distinct deadlines let $a,y$ be reference row amounts on the early and late columns of capacities $C,M'$. The prefix uses at most $C+y$. Its available cover is
$ a+y+C-(a+y-M')_+ >= C+y $
because $y<=M'$. This proves @local. Its possible loss uses only the corresponding slack in @cancel. Sum over the disjoint stars and remove their counted columns. The empty subset proves the count bounds. Greedy uses at most $s_t^*$ columns, since it uses the largest first. Weight within-row crossings by $Delta_t$ to bound its cost. $square$

#p()
= 5  Guessing expenditure and packing stars
For each tier guess a quota $s_t$ of columns. Put $Q=sum_t Delta_t s_t$. If $Q_*<=G$, one can dominate every $s_t^*$ with $Q<=Q_*+delta G$ using at most $(H^4)^K$ vectors. Indeed, take $N=H^4$ and try the distinct positive integers
$ s_t=min(M,floor((k G)/(N Delta_t))), quad 1<=k<=N. $ <mesh>
For the witness use $k=ceil(frac(N Delta_t s_t^*,G))$. Rounding the expenditure up before flooring the count ensures $s_t>=s_t^*$ with excess charge less than $G/N$. The sum over at most $K$ tiers proves the claim. We do not require monotone guesses. Section 10 handles $Q_*>G$ by the greedy solution.

== Positive packing constraints
For $lambda>=0$ define $F_lambda(c)=sum_j(c_j-lambda)_+$. The sum of the $q$ largest balances, with zero padding, is $min_(lambda>=0)(q lambda+F_lambda(c))$ for integer $q>=0$. Each threshold gives an upper bound, attained at the $q$th largest balance for $1<=q<=M$, at the largest for zero, and at zero for $q>M$.

For a fixed guess and either family of candidates write
$ sigma_t(lambda)&=s_t lambda+F_lambda(c)-a(t), \
 w_(e t)(lambda)&=k_(e t)lambda-a_e(t)+F_lambda(c)-F_lambda(r_e). $
Maximize $sum_e P_e x_e$ over $x>=0$ subject to
$ sum_(e: v in e)x_e<=1, quad
 sum_e k_(e t)x_e<=s_t, quad
 sum_e (w_(e t)(lambda))_+ x_e<=sigma_t(lambda). $ <pack>
Use every vertex, tier and threshold. It suffices to test zero, all $c_j$ and all $r_(e j)$. Between consecutive knots the last left side is convex and the right side affine. Above the last knot the count constraint bounds the left slope by $s_t$. Reject a guess with negative right side. Delete each star whose unit vector violates any constraint. All coefficients are nonnegative, so this preserves integral feasible sets. Let $Pi$ denote the resulting fractional optimum.

For the witness guess each subset from Lemma 3 satisfies the signed tests, by the largest-sum identity and disjointness. Selecting the subset with $w_(e t)(lambda)>0$ separately for each test proves the positive-part constraint. Hence $Pi>=A$ or $Pi>=X$, respectively. The witness survives all screening. Section 12 computes a rational feasible vector of profit at least $(1-delta)Pi$. No general strongly polynomial linear programming algorithm is assumed.

#p()
= 6  One capacity statistic per tier
Let $p=1$ for pairs and $p=1/2$ for mixed stars. For a feasible $x$ set $y=p x$. Suppose a rounder given $r=L+1$ signed rational statistics returns a matching with indicator $I$ and one vector $eta>=0$ of total mass at most $alpha$, known as a bound before the statistics are chosen, such that
$ chevron.l y-I,v chevron.r = chevron.l eta,v chevron.r $ <mom>
for every requested vector $v$. Equality is required only after taking these inner products. In particular, the coordinate differences $y_e-I_e$ may be negative. We now specify the statistics using the signed method of [1].

Fix a tier and suppress its index. The function $phi(lambda)=sigma(lambda)-chevron.l y,w(lambda) chevron.r$ is nonnegative by @pack. It is convex because each original hinge retains coefficient $1-sum_(e: j in J_e)y_e>=0$, and residual hinges have nonnegative coefficients. Choose a knot $l$ minimizing $phi(lambda)+2alpha lambda$. The slope at infinity is nonnegative. Let
$ m(v)=bold(1)_(v>l)+theta bold(1)_(v=l), quad M(v)=sum_j m(v_j), \
 D_e=M(c)-M(r_e), quad H_e=k_e-D_e, quad
 gamma=s+2alpha-M(c)-chevron.l y,H chevron.r. $
Here $H_e$ denotes a slope unrelated to precision. Take $theta=0$ at zero. At $l>0$ interpolate right and left slopes with $theta in [0,1]$ to get $gamma=0$. Thus $gamma>=0$ and $l gamma=0$ in all cases. Request
$ z_e=w_e(l)-l H_e=F_l(c)-F_l(r_e)-a_e(t)+l D_e. $
As $0<=D_e<=2$ and each changed column contributes at least $c_j-r_(e j)-l$ to the hinge difference, $z_e>=-2l$. The amount preallocated by a star includes any of its future rows.

== A real quota prices crossings
Let $b'$ be the residual vector after matching and $a'$ the shared supply through this tier. Put $q=s+2alpha-chevron.l y,H chevron.r-chevron.l I,D chevron.r=M(b')+gamma>=0$. Disjointness and @mom imply
$ q l+F_l(b')-a'=phi(l)+2alpha l+chevron.l eta,z chevron.r>=0. $
At any $lambda>=0$, a supporting line for the left side has slope $gamma$ at $l$. Since $l gamma=0$, the same inequality holds at $lambda$. Hence the largest $ceil(q)$ balances suffice. With one common descending order at all tiers, extra cells number at most $max(ceil(q)-1,0)<=q$. It would be invalid to bound the number of columns by the real quota itself.

For clarity, the identity above follows by substituting $F_l(b')=F_l(c)-sum_e I_e(F_l(c)-F_l(r_e))$ and $a'=a(t)-sum_e I_e a_e(t)$. The same substitution for $M$ gives $M(b')=M(c)-chevron.l I,D chevron.r$. Both identities use disjointness of the matched columns. The hinge at balance $v$ has supporting slope $-m(v)$, including when $v=l$.

#p()
= 7  A common rounding interface
The final statistic is $g_e=sum_t Delta_t D_(e t)-b_e<=2u$. All cuts use the same $I,eta$. Adding the prepayment and pricing the preceding quotas gives the following consequence of @mom.
#panel[#th[Lemma 4.] A rounded block has actual cost
$ C_B &<= F + sum_t Delta_t q_t + chevron.l I,b chevron.r \
 &= F+Q+2alpha u-chevron.l y,P chevron.r+chevron.l eta,g chevron.r \
 &<= F+Q-p(1-delta)Pi+4alpha u. $ <cost>]
Here $b$ inside an inner product is the vector of prepayments. The first inequality uses true row fees for first cells and upper tier prices for extras. For the equality use $H_(e t)=k_(e t)-D_(e t)$ and $sum_t Delta_t k_(e t)=P_e+b_e$, then apply @mom to $g$. Each star splits at most one entry balance since a two-column star fills in order. The shared sweep splits at most its last balance. A local split must arise in one of these steps. Disjoint stars each use a row, so the number of local splits is at most $n_B$, including the case of no shared rows.

#th[Lemma 5.] Let $x$ be a fractional matching of a finite mixed hypergraph with $n_B$ row vertices. Every edge contains both a row and a column and has size at most three. Parallel labels are allowed. For $r>=1$ signed rational statistics and integer $d>=2$, a deterministic rounder satisfies @mom for $p=1/2$. When all edges have size two it also works for $p=1$. A common allowance is
$ J=(3d)^(21d^2+2), quad alpha_0=r(5+J^3), quad alpha=alpha_0+6n_B/d. $ <budget>
The cost of the construction is analyzed in Section 12. The mixed case follows the shorter schedule of [1]. The pair case needs a different retention rate.

== Support compression for both cases
Starting at $x$, preserve all statistic equalities and tight vertex rows. On the positive coordinates move along a nonzero null vector of these rows until a coordinate vanishes or a new vertex constraint binds. Choose a sign with a decreasing coordinate. Keep every new equality and repeat. There are at most as many moves as edges plus vertices. At termination the restricted columns are independent. Let $z$ be the resulting vector, now indexed by edges. Zero coordinates stay at zero.

For any subset $B'$ of its support the tight rows vanishing on $B'$ can be ignored. With $V(B')$ the incident vertices, this yields
$ abs(B')<=abs(V(B'))+r, quad abs(supp z)<=3n_B+r=:N_0. $
The second inequality counts tight vertices using $sum_e z_e<=n_B$. The total mass need not have been preserved. No packing tests beyond vertex constraints are imposed after compression.

#p()
= 8  Full retention on pairs
The need for the full pair coefficient is structural. If the pair rounder also halved the objective, the mixture in Section 10 would credit only $A/6+X/3$ in place of $Y/3$. We use a path reduction in the spirit of Grandoni, Ravi and Singh [6, §3], with a common signed deletion certificate.

Separate the edges of weight one, which are isolated. Let $m'$ be the number of strictly fractional edges and $T$ the tight vertices incident to them. The restricted rank argument gives $m'<=abs(T)+r$ and $m'<=2n_B+r$. Every vertex of $T$ has degree at least two in the fractional graph. With degrees taken in that graph,
$ sum_v (deg v-2)_+ = 2m'-sum_v min(2,deg v)<=2r. $
Delete every edge incident to a vertex of degree at least three. Their mass is at most $2r$ by incident feasibility. The remainder is a union of paths and even cycles, including possible parallel pairs. In a component of more than $d$ edges, list edges along the path or around the cycle and delete positions $0,d,2d,dots$ in zero-based order. This costs at most $frac(2 m',d)$ in mass and leaves components of at most $d$ edges. Retain the isolated unit edges as well.

== Sampling a small component
Give each component a separate independent variable. On a path or even cycle alternate intervals $[0,z_e)$ and $[1-z_e,1)$ along the edges. Adjacent intervals are disjoint by feasibility. A single uniform point selects a matching with each marginal exactly $z_e$. Partition at endpoints to obtain a finite rational distribution. A single edge uses the same construction.

== Preserving several signed totals
For these independent variables each expected statistic is jointly affine in the component probabilities. If more than $r$ variables have multiple positive outcomes, pick $r+1$ of them and a pair of positive outcomes in each. Probability transfers within those pairs have $r+1$ columns of changes to $r$ expectations. Follow a null direction up to the first zero probability. Discard zero outcomes permanently and repeat.

At most $r$ components are left undecided. Delete all their outputs, charging their final marginal probabilities to $eta$. On earlier deletions put $eta_e=z_e$. Elsewhere put zero. The expectation identities and support compression prove @mom with $p=1$. Its total loss is at most
$ 2r+frac(2(2n_B+r),d)+r d<=alpha. $
This argument is independent of the magnitudes or signs of the statistics.

#p()
= 9  Half retention on mixed stars
An edge is *peeled* if it will be reinserted later. A *deleted* edge is lost permanently. In the live support, any vertex of degree one or two marks its incident edge $e$ of greatest $z_e$ with fixed tie breaking. For its closed conflict neighborhood $N[e]$, including itself, we have
$ z(N[e])<=min(1,2 z_e)+2(1-z_e)<=2. $ <neigh>
Only the marking vertex needs low degree. This is the local insertion principle underlying the fractional matching bound of Füredi, Kahn and Seymour [7]. See also [8, 9] for related methods. A designated side meeting each edge exactly once is not available in general.

== Bounded-depth removal
Delete weights below $1/d$, losing at most $N_0/d$ mass and leaving maximum degree $d$. While more than $N_0/d$ vertices have positive degree at most two, peel all marked edges simultaneously. Each round removes more than $N_0/(3d)$ edges, so there are at most $3d$ rounds. For the live edges $B'$ left at stopping,
$ sum_(v:deg v>=4)(deg v-3)
 <=sum_(v:1<=deg v<=2)(3-deg v)+3r<=2N_0/d+3r. $
This follows from the incidence count $sum_v deg v<=3 abs(B')$ and the support inequality. Permanently remove all live edges at vertices of degree at least four. Their total mass is bounded by the displayed quantity.

In the current conflict graph reserve components of at most $d$ edges as cores. In every larger component choose greedily a maximal set of centers at pairwise distances greater than $2d$. Disjoint radius-$d$ balls each contain at least $d+1$ vertices by connectivity. Delete the center edges, losing at most $N_0/d$. All other edges in these large components are within distance $2d$ of a center. Resume peeling without the stopping threshold. A vertex losing an incident edge has at most two left and marks one in each subsequent round until empty. Induction on distance in the graph before deleting centers bounds the remaining rounds by $4d$.

#panel[In total there are at most $7d$ rounds and the deleted fractional mass is at most $4N_0/d+3r<=12n_B/d+5r$. Only half this mass will be charged. The earlier peeled edges remain eligible for insertion.]

== Local laws in a core
We need rational distributions with marginals $z_e/2$ in mixed components of maximum vertex degree three. We recall the specialized proof to specify the exact combinatorial assumption.

#p()
= 9.1  Constructing the common matching
Delete zero coordinates. At a vertex of degree at most two and positive degree, remove the marked edge from @neigh and use induction. Its neighbors block it with probability at most $(2-z_e)/2$. Insert it on a rational fraction of unblocked outcomes to achieve marginal $z_e/2$.

Otherwise all positive degrees are three. Let $mu=min_e z_e<=1/3$. The uniform vector $1/3$ is feasible. If $mu<1/3$, subtract a $3mu$ share of this vector and divide by $1-3mu$. Each active vertex loses $3mu$ in load before division. This gives a feasible vector with fewer positive entries. Mixing reduces the issue to the uniform case.

The conflict graph has maximum degree at most six. In a clique of seven every edge must meet six others exactly once, two per vertex. All seven edges must be triples, using seven vertices in total. They would contain fourteen distinct mixed vertex pairs, but the two parts on seven vertices supply at most twelve. Brooks' theorem [10] now gives six colors on every component, with greedy coloring for smaller maximum degree. Choose a uniform color, allowing empty classes, for marginal $1/6$. This proves the core law, including parallel labels. On a bounded component one may enumerate all matchings and solve for probabilities on independent augmented columns. A smallest support is independent by perturbation, hence has size at most $d+1$.

== Reinsertion and simultaneous fixing
Use independent core variables. In reverse order of peeling rounds, greedily color each returning batch with at most $3d$ colors and process colors successively. Previously inserted neighbors were live at marking. By @neigh, the probability $a_e$ of no chosen neighbor is at least $z_e/2$. Return the edge exactly when unblocked and a fresh independent coin of bias $z_e/(2a_e)$ succeeds. The output is always a matching. Marginals are exact.

There are at most $21d^2$ insertion substeps. Each decision reads its own coin and at most $3(d-1)$ previous outputs. Each can influence at most that many later neighbors directly. A core input initially affects at most $d$ outputs. Counting paths gives the bound $J$ in @budget in both directions. Local enumeration therefore computes every coin bias. Freeze the resulting decision rules.

Color variables so no output reads two of the same color. Maximum conflict degree is at most $J(J-1)$, so $J^2$ colors suffice. Within one color the expected statistics are jointly affine. Apply the transfers of Section 8 one color at a time. At most $r J^2$ variables remain undecided. Discard the outputs reading them, at most $r J^3$. Charge their final selection probabilities and half the earlier deleted mass. All other decisions are fixed in every completion. This gives @mom with @budget and proves Lemma 5. $square$

#p()
= 10  A local test replaces the expensive prefix
Set $W=rho^(2K)$, take $r=K+1$ (pad with zeros) and choose
$ d=ceil(48 W H^2), quad alpha_0=r(5+J^3), quad alpha=alpha_0+6n_B/d. $
The partition will ensure $u<=W f_i$ throughout each block. We give a single routine for every block, including the first and last.

== Small local cost
If $G<=8H^2 alpha_0 u$, solve this residual block exactly. Its own optimum uses at most $q=min(M,floor(frac(G,min_(i in B) f_i)))$ distinct columns. Indeed each used column costs at least the minimum fee. Any set of at most $q$ used columns embeds into the $q$ largest balances by matching in decreasing order. Moving whole column loads preserves cost and all row sums. This step uses only upper bounds on column use.

Both $q$ and $n_B$ are at most $8H^2 alpha_0 W$. On the selected columns add a free dummy row for the slack, omitting it if zero. Alternating on an even cycle until a cell vanishes gives an acyclic optimum after finitely many repetitions. Enumerate leaf cells, transmitting the smaller residual margin each time. Successive leaf deletion includes an optimum in parameter-bounded time after sorting. Every enumerated completion is a forest since the first edge of a putative cycle would exhaust a vertex needed later.

#th[Passing the actual history.] Every column in $R=R(c,c')$ is selected and receives positive real flow $c_j-c'_j$ and positive dummy flow $c'_j$. Assign it an incident real row. No two assignments can agree, as that row and the dummy would form a four-cycle. Hence $abs(R)<=n_B$, also when slack is zero and $R$ is empty. An inherited partial column may be selected yet carry only dummy flow. It stays in $P(c')$ without counting toward $R$. Section 2 therefore applies to the returned optimum.

== Large local cost
Otherwise $4alpha u<=delta G$, since $4alpha_0 u<delta G/2$ and $24n_B u/d<=delta F/2$. Try all guesses @mesh for each family. Compute @pack, round once using Lemma 5 and complete by largest residual first. Retain the cheapest actual candidate including greedy.

#th[Lemma 6.] In both branches the returned cost satisfies
$ C_B<=F+Q_*-Y/3+3delta G<=4V/3+5E/3+3delta G. $ <block>
#th[Proof.] If $Q_*>G$, use $Y<=2U<=3F$ and $C_B<=G$. Otherwise use the witness grid. By Lemma 4 the large branch gives simultaneous upper bounds with subtractions $A$ and $X/2$, grid error $delta G$, rounding error $delta G$, and respective packing errors $delta A,delta X/2$. Weight the bounds by $1/3,2/3$. The packing error is at most $delta Y/3<=delta G$. In the exact branch simply use the two integral witness matchings and their sorted completions. Lemma 3 prices these at most $F+Q_*-A$ and $F+Q_*-X$, giving the first bound directly. Substitute @count and @joint. The remainder is $F-U-L_0/3+u(s_b+2b/3)<=5E/3$. $square$

#p()
= 11  Averaging over price boundaries
Label the global tiers by $j=0,1,dots$ with prices $q_j$. Start at position zero and increase position by the integer
$ g_j=max{a in {1,dots,K}:rho^a q_(j+1)<=q_j} $
between consecutive tiers. For each $s=0,dots,K-1$, group positions $y$ by $floor((y-s)/K)$. All blocks contain at most $K$ tiers. A gap inside a block is less than $K$ and satisfies $q_j/q_(j+1)<rho^(g_j+1)$. The sum of internal gaps is at most $K-1$. Including one additional factor $rho$ to reach the actual fee gives $u<=W f_i$ as required.

#th[Lemma 7.] Put $xi=rho/(K(rho-1))=rho/H$. The mean of $sum_B E$ over the shifts is at most $xi O$.

#th[Proof.] A gap of size $g_j$ separates its tiers in exactly $g_j$ shifts. This counts a possible negative initial block number and also the capped gap $K$. For one reference cell in tier $k$ its contribution to future block heads has mean
$ 1/K sum_(j>=k) g_j q_(j+1)
 <= 1/(K(rho-1)) sum_(j>=k)(q_j-q_(j+1))
 <= q_k/(K(rho-1))<=xi f_i. $
The sums range over existing gaps. Bernoulli's inequality gives the first step. Sum over reference cells. $square$

== Completing the proof
At each shift process its blocks successively, starting from original demands. Every branch passes its own exit balances satisfying the invariant of Section 2. Lemma 6 holds for every such history against the same reference table. In particular there is no interchange of independent block minima over incompatible starting balances. Complete zero-fee rows after all positive blocks. Return the cheapest shift.

Write $E_s=sum_B E$ for a given shift. Since $sum_B V<=rho O$, $sum_B F<=O$ and $Q_*<=V+E$, Lemma 3 gives $sum_B G<=(1+rho)O+E_s$, even though $G$ depends on the actual history. Summing @block and then averaging yields
#panel[$ C <= (4rho/3+5xi/3+3delta(1+rho+xi)) O = B(H) O. $]
Expansion gives the polynomial in Theorem 1. No quantity from the reference table is an input to the algorithm. 

== Comparing the explicit bounds
Writing $x=1/H$, the difference between the raw upper bound in [1, Theorem 1] and ours is
$ B_"old"(H)-B(H)=frac(x(23-33x-71x^2-48x^3-9x^4),3(3+x)). $
The polynomial in parentheses decreases and is positive at $1/3$. Hence our bound improves for $H>=3$. At $H=2$ the ordering reverses. This compares upper bounds only.

#p()
= 12  Implementation and uniform complexity
== Obtaining a fractional packing
Remove zero right sides after screening and normalize the others to one. Let $B$ be the resulting matrix with $m_0$ rows. Entries are in $[0,1]$, and each column has a unit entry from incidence. Empty programs return zero. For a nonempty program start with all weights one, counts $h=0$ and $zeta=delta/2$. Select a column $e$ maximizing $frac(P_e,lr(chevron.l w,B_e chevron.r))$ and record
$ U=frac((sum_i w_i) P_e,lr(chevron.l w,B_e chevron.r))>=Pi. $
The inequality follows by multiplying the ratio inequalities by the loads of an optimum and summing. Increment $h_e$ and multiply each weight by $1+zeta B_(i e)$. With $R=max_i (B h)_i$, return $h/R$ at $R>=m_0/zeta^2$ or once its profit reaches $(1-delta)$ times the best recorded upper bound $U_*$, including $sum_e P_e$.

At most $ceil(m_0^2/zeta^2)$ updates suffice since total load increases by at least one. The row of highest load and the growth of the sum of weights give
$ (zeta-zeta^2/2)R<=log sum_i w_i<=log m_0+frac(zeta lr(chevron.l P,h chevron.r),U_*) . $
Use natural logarithms, $log(1+x)>=x-x^2/2$ for $x>=0$, and $B_(i e)^2<=B_(i e)$. Each total-weight growth factor is $1+zeta P_e/U$. At threshold the relative loss is at most $zeta/2+frac(log(m_0),zeta R)<=3zeta/2<delta$. This certifies the multiplicative-weights routine [11] using only rational operations.

== Counting operations
Write $P=n+m+1$ in this paragraph. There are at most $K$ shifts, $n$ blocks per shift and $2(H^4)^K$ family and quota combinations per block. Small-cost instances need at most $2Q+1$ leaf steps for $Q=ceil(8H^2 alpha_0 W)$, branching at most $(Q+1)^2$ ways at each. In particular no subset of $Q$ columns from the input is enumerated.

There are $O((K+1)^2 P^3)$ stars, at most $2$ new knots per star, and $O(P+K(P+N_s))$ constraints, where $N_s$ denotes the number of stars. Suppress factors depending on $H$. Each of $O(P^6)$ updates costs $O(P^6)$ operations with dense tables. Compression takes $O(P^3)$ eliminations at $O(P^9)$ each, a deliberately loose bound. Graph searches and $O(P^3)$ transfers with local tables fit in the same $O(P^12)$ per call. Sorting uses comparisons and bounded floors use binary search. Summing over blocks gives exponent 13.

Here $W<=exp(2H)$ and $d=2^(O(H))$. Thus $J,alpha_0,Q$ are at most doubly exponential in $O(H)$. Leaf search takes $exp(O(Q log Q))$, local tables have at most $(2^d)^J$ assignments each, and solving core laws takes at most $2^(O(d^2))$ trials. Together these bounds permit the triply exponential arithmetic prefactor in Theorem 1.

#p()
= 12.1  A bit bound with an absolute exponent
A fixed number of iterations for fixed $H$ is insufficient for the stated bit bound if each iteration were to multiply the degree of a polynomial in input length. We give details of an ordering of probability transfers that prevents this.

== Before probability transfers
Clear amount denominators once by their product, and clear fee denominators separately. These integers have polynomial bit length. Leaf steps, reservations and the common sweep stay integral in the amount scale. Only true balances pass between blocks. The mesh, tests and their normalization use sums of polynomially many such entries and parameter constants. Weight entries in Section 12 are products of polynomially many fixed factors. The selected cuts and slope interpolation also have bit lengths bounded by a function of $H$ times a fixed power of input length.

Compression uses one fixed table of equalities and vertex bounds. Clear its denominators and take integer kernel directions by minors. Their bit lengths have the same form by determinant bounds. From a common denominator $D$, a boundary step needs at most $D abs(z)$ as a new common denominator, with $z$ a nonzero direction entry or incident sum. Hence lengths add over the steps. Rational elimination can use fractions of minors. The subsequent core and coin laws involve parameter-bounded depth and fan-in. An individual initial law thus has bit size bounded by $g_2(H)(1+L_"in")^a$ with an absolute $a$. Products and sums over parameter-bounded sets of fractions preserve such a bound without increasing $a$.

== Light variables first
Let $B_0$ bound the local sizes just described, also including the original statistics. During a variable color, call a variable *heavy* if it shares an output with any unresolved variable of an earlier color. There are at most $r J^2$ such earlier variables and each has at most $J^2$ neighbors. Hence the number of heavy variables is parameter-bounded. The remaining variables are light. Variables with one outcome can be ignored.

Transfer first among light variables alone until at most $r$ remain unresolved. Each transfer column is the change in the affected expected totals between two fixed outcomes. Its entries use only initial laws of later colors and point masses of earlier colors. No other variable in this color is read there. Thus each direction on $r+1$ columns has bit length at most a parameter factor times $B_0$. Over at most a parameter factor times $P^3$ transfers, the common denominator argument adds at most that many bits of this order, including initialization by the product of denominators. This stage starts afresh in every color.

Only parameter-boundedly many heavy and residual light variables are left in the color. Completing their transfers can multiply the largest earlier bit length by a parameter factor, without a further power of $P$. There are at most $J^2$ colors. This proves the absolute-exponent bit bound of Theorem 1. $square$

#p()
= 13  Checks, limitations and scope
#th[The combined debit can be tight.] With one column, two single-column rows and fees 4 and 1, the pair earns 3 and the mixed star 4. The right side of @joint equals 7. Expiring both reservations on the second contact would give only 6. This instance concerns the comparison lemma, not the worst-case approximation ratio.

#th[Priority matters.] Suppose the reference rows are $(1,1),(0,1),(0,1),(0,1)$ on columns of capacities 1 and 4, with the last three rows in the second tier. The first row reserves both columns. The first column has the later deadline. Filling the other column first leaves balances 1 and 2, so the one allowed column cannot serve the remaining 3. The stated order leaves 0 and 3.

#th[Inherited partial columns.] With supplies $(1,1,1,3,2,7)$, demands $(5,5,5)$, fees $(2000,200,20,2,1,0)$ and $H=2$, shift zero enters the two-row block at $(4,4,4)$ and exits at $(1,2,4)$. All three columns are selected. There are three partial columns, two local splits and no newly partial column.

== Exact checks supplied with the manuscript
#tab((2fr,1fr,3.55fr),[*Test*],[*Count*],[*Coverage*],
[Joint comparison],[21,834],[Admissible histories on 431 reference tables, including cyclic supports.],
[Subset coverage],[84,830],[Direct capacity sums, including 834 intermediate deadline cases.],
[Full algorithm],[300],[Independent support feasibility by subset cuts, with 300 additional rational rescalings.],
[Restricted columns],[300],[Independent residual optima with slack.],
[Grid witnesses],[10,071],[Rounding and containment in the enumerated grids.],
[Shifts],[5,100],[Boundary positions on 200 fee lists.],
[Packing programs],[54],[Two variables, with a separate vertex enumeration.],
[Signed matching],[126],[Exact common deletion identity and disjointness.],
[Forced blocks],[30],[Reduced budgets, 318 quota and family combinations.])
The small full-parameter tests use greedy or exact blocks. The mixed rounding path is tested separately. For eight disjoint two-column candidates, the program rejects zero deletion budget and accepts budget one, retains two stars and returns cost 73. These figures are finite checks, not performance guarantees. The Lean supplement checks the ledger, deadline, mesh, telescoping, conditional aggregation, comparison of bounds and the history step under four-cycle exclusion. The algorithmic proof is mathematical.

The limiting factor is inherited from [1]. The uniform exponent removes a dependence in the input size, while the bounded local enumerations and exact block limit remain far too large to recommend for operational use. Improving the limiting factor or avoiding the large parameter factor remains open here.

#p()
= References
#set par(justify:false,leading:0.77em,spacing:1.1em)
#let bib(n,body)=block(above:14pt,below:14pt)[#grid(columns:(25pt,1fr),[#th[\[#n\]]],body)]
#bib(1)[_Theory records in thermal transport, stochastic thermodynamics and optimization_, v1.1.0 (2026). Chapter 01, 05_Matching, #link("https://github.com/lzq49775-lgtm/theory-records/blob/583dacc6e8848dacb10fdeb5f1a47c3d7dd364b9/01-transport/05_Matching/transport.typ")[_Approximating pure fixed-charge transportation with source-dependent fees_]. See pp. 9–20 and 23–26 for comparison, rounding and signed recovery. Research record, commit #text(size:9.6pt)[#raw("583dacc6e8848dacb10fdeb5f1a47c3d7dd364b9")].]
#bib(2)[Z. Liang, S. Li, Y. Chen and Z. Xu. #link("https://doi.org/10.1016/j.jcss.2026.103830")[Complexity and approximation algorithms for fixed charge transportation problems]. _Journal of Computer and System Sciences_ 162 (2026), 103830. PFCT-S and Discussion sections.]
#bib(3)[Y. Chen, S. Li and Z. Liang. Complexity and approximation algorithms for fixed charge transportation problems. #link("https://arxiv.org/pdf/2504.18037#page=6")[arXiv:2504.18037] (2025), Theorem 1 and Section 4.]
#bib(4)[P. Zhu, G. Chen, Y. Chen and A. Zhang. #link("https://doi.org/10.1016/j.disopt.2024.100875")[On the pure fixed charge transportation problem]. _Discrete Optimization_ 55 (2025), 100875. Abstract and best-fit section summary.]
#bib(5)[H. Wang. The approximation complexity of minimum-entropy and concave-cost couplings. #link("https://arxiv.org/pdf/2612.12535#page=31")[arXiv:2612.12535] (2026), Corollary 6.2.]
#bib(6)[F. Grandoni, R. Ravi and M. Singh. #link("https://people.idsia.ch/~grandoni/Pubblicazioni/GRS09esa.pdf#page=8")[Iterative rounding for multi-objective optimization problems]. ESA 2009, Section 3. #link("https://doi.org/10.1007/978-3-642-04128-0_9")[Conference record].]
#bib(7)[Z. Füredi, J. Kahn and P. D. Seymour. #link("https://doi.org/10.1007/BF01303202")[On the fractional matching polytope of a hypergraph]. _Combinatorica_ 13 (1993), 167–180.]
#bib(8)[Y. H. Chan and L. C. Lau. #link("https://cs.uwaterloo.ca/~lapchi/papers/hypergraph.pdf")[On linear and semidefinite programming relaxations for hypergraph matching]. _Mathematical Programming_, Series A. #link("https://doi.org/10.1007/s10107-011-0451-5")[Journal record].]
#bib(9)[O. Parekh and D. Pritchard. #link("https://arxiv.org/pdf/1604.00322")[Generalized hypergraph matching via iterated packing and local ratio]. WAOA 2014. See the bipartite definition and Theorem 2.]
#bib(10)[R. L. Brooks. #link("https://doi.org/10.1017/S030500410002168X")[On colouring the nodes of a network]. _Mathematical Proceedings of the Cambridge Philosophical Society_ 37 (1941), 194–197.]
#bib(11)[S. Arora, E. Hazan and S. Kale. #link("https://theoryofcomputing.org/articles/v008a006/")[The multiplicative weights update method]. _Theory of Computing_ 8 (2012), 121–164.]
