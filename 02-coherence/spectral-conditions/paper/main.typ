#set document(title: "Spectral uniqueness and amplitude relaxation in eleven-state Markov oscillators")
#let accent = rgb("#105968")
#set page(paper:"us-letter", margin:(left:24mm, right:24mm, top:21mm, bottom:21mm),
 header:context if counter(page).get().first() > 1 [#text(size:8.5pt,fill:accent,tracking:.7pt)[STOCHASTIC THERMODYNAMICS #h(1fr) FINITE MARKOV OSCILLATORS]#v(1pt)#line(length:100%,stroke:.4pt+accent)],
 footer:context [#text(size:8.5pt,fill:accent)[Independent supplement   /   S4.1 #h(1fr) #counter(page).display("1")]])
#set text(font:"Libertinus Serif", size:11.3pt, lang:"en")
#set par(justify:true, leading:.70em,spacing:.78em)
#set heading(numbering:"1.1")
#show heading.where(level:1):set text(size:16pt,fill:accent)
#show heading.where(level:2):set text(size:12pt,fill:accent)
#set math.equation(numbering: "(1)")
#show math.equation.where(block:true):set block(above:7pt,below:7pt)
#show link:set text(fill:accent)
#let key(body)=block(fill:rgb("#eff6f6"),stroke:(left:2pt+accent),inset:9pt,width:100%,body)
#let tag(s)=text(fill:accent,weight:"bold",s)
#let re=math.op("Re")
#let im=math.op("Im")
#let at=math.op("artanh")
#let ash=math.op("arsinh")
#let sgn=math.op("sgn")
#let tr=math.op("tr")
#let diag=math.op("diag")

#let base="https://github.com/lzq49775-lgtm/theory-records/tree/583dacc6e8848dacb10fdeb5f1a47c3d7dd364b9/02-coherence"
#text(size:9pt,fill:accent,tracking:1pt)[RESEARCH SUPPLEMENT  /  FINITE-STATE DYNAMICS]
#v(7pt)
#align(left)[#text(size:22pt,weight:"bold")[Spectral uniqueness and amplitude relaxation in eleven-state Markov oscillators]]
#v(5pt)

*Abstract.* We study the minimum size of a uniformly stationary jump network with a leading oscillation whose frequency exceeds or equals its decay rate and whose normalized dissipation is below one. We prove two necessary conditions at eleven states, including the case of equal cost. A Fourier estimate for orthogonal projections bounds a sum over the nonzero spectrum and shows that at most one conjugate pair meets both criteria, counting algebraic multiplicities. A separate fourth-moment inequality forces a quantitative defect in the relaxation of the squared amplitude. Weak dominance then forces a Frobenius departure from normality exceeding one twentieth of the decay rate. The proofs apply at the original coherence threshold one. At any size a perturbation argument reduces the strict problem to complete integer generators with coherence strictly above one. The unrestricted minimum remains between eleven and nineteen.

= Setting and results

Let $Q$ be an irreducible row generator on eleven states with vanishing column sums. Each edge has both rates positive. Use natural logarithms, omit absent pairs and let
$ sigma=frac(1,11) sum_(i<j) (k_(i j)-k_(j i)) log(k_(i j)/k_(j i)), quad k_(i j)=Q_(i j) quad (i!=j). $
Call a pair $-r plus.minus i omega$, $omega>0$, _eligible_ if $rho=omega/r>=1$ and $Y=sigma r/omega^2<=1$. Weak dominance requires that every nonzero decay be at least $r$. Strict dominance requires a simple pair and every other nonzero decay strictly above $r$. The state-count question uses $Y<1$.

#key[*Theorem 1 (spectral uniqueness).* At most one upper half-plane eigenvalue is eligible, counting algebraic multiplicity. If one exists, each other upper half-plane eigenvalue $-r_j+i omega_j$ satisfies
$ frac(139 omega_j,rho) <= 80 r_j +51 r. $ <other>
This conclusion requires no dominance assumption.]

#key[*Theorem 2 (amplitude relaxation).* Normalize time to $r=1$, put $B=-(Q+Q^T)/2$ and let $Q z=(-1+i rho)z$ with $norm(z)=1$. Set $u_i=abs(z_i)^2$, $V=norm(u-bold(1)/11)^2$, $X=u^T B u$ and $R=re ((u z)^* (B-I)z)$, using entrywise products. Every eligible mode satisfies
$ V<0.165, quad X-frac(4,3) R <0.9V-frac(13,12000). $ <amplitude>
The gap of $B$ is below $0.9997$, and below $1769/1980$ if $R<=0$. Under weak dominance the Frobenius norm of the strict upper triangle in any unitary Schur form of $Q$ exceeds $1/20$.]

#pagebreak()
== How much nonnormality is necessary?
A normal $Q$ is unitarily diagonalizable. In that basis the eigenvalues of $B$ are precisely the decay rates, and $B z=z$ for our normalized mode. Thus a normal generator cannot have an eligible weakly leading pair. More generally, the same exclusion holds when the selected plane reduces $Q$ with a normal restriction and $B$ has gap at least $0.9$. No hypothesis is imposed on the other eigenvalues in this extension.

The stronger conclusion for nearly normal generators has a direct proof from @amplitude. Let $Delta$ be the stated Frobenius norm. Its square is $norm(Q)_F^2-sum_j abs(lambda_j)^2$, so the ordering is immaterial. Choose the first Schur vector to be $z$. Then $norm((B-I)z)<=Delta/2$. The off-diagonal part of $B$ in this basis has Frobenius norm $Delta/sqrt(2)$, and the constant direction reduces $Q$. Under weak dominance, choosing the constant direction last gives $X>=(1-Delta/sqrt(2))V$. Put $t=sqrt(V)$, $mu=1/11$. Since $u_i<=mu+sqrt(10/11)t$ by centering,
$ R<=frac(Delta,2) norm((u-mu)z)<=frac(Delta t,2)(1/3+1.02t). $
Here $(1/3+1.02t)^2>mu+0.96t$ by a negative discriminant. If $Delta<=1/20$, @amplitude and $1/sqrt(2)<0.71$ give
$ 0>frac(61,2000)t^2-frac(t,90)+frac(13,12000), $
contrary to its negative discriminant. This proves the asserted lower bound on $Delta$.

Theorem 1 rules out a Jordan chain at the chosen eigenvalue. It does not exclude an eigenvalue at $-r$ or a nonreal tie in decay with $0<omega_j<=131 omega/139$. We establish no such example. If an eligible pair is weakly leading, Theorem 2 forces the gap of the symmetric part to be strictly below its decay rate.

== When integer generators suffice
The following result holds for any finite size $N$ in the stated model, now using $1/N$ in the entropy. Let $J=bold(1)bold(1)^T/N$.

#key[*Proposition 3.* A strictly leading pair with $rho>=1$ and $Y<1$ implies the existence, at the same size, of a strictly leading pair with $rho>1$, $Y<1$ and complete support with integer rates. A weakly leading pair with $rho>=1$ and $Y<1$ suffices if $rho>1$ or the initial support is complete. Thus a difference between the minima can only come from sparse ties exactly at $rho=1$.]

First consider weak dominance. Let $P$ project orthogonally onto the real invariant plane spanned by the real and imaginary parts of a right eigenvector. This plane lies in the complement of constants. In an orthonormal basis starting with this plane and ending with the constant, $Q$ is block upper triangular. The orthogonal complement of the plane need not be invariant. For $rho>1$ choose $0<c<1$ so small that $1/N+c P_(i j)>0$ on all off-diagonals. Add
$ epsilon(J-I+c P), quad epsilon>0. $
The perturbation shifts the two diagonal blocks on the centered space by scalars, irrespective of the off-diagonal block. The selected decay increases by $(1-c)epsilon$ and all other nonzero decays by $epsilon$. As the eigenvalues on the chosen plane are distinct, this separates one simple pair even if the original eigenvalue was defective. The new rates on each missing pair are equal, so its entropy contribution vanishes. For small $epsilon$ we have complete support, strict dominance, $rho>1$ and $Y<1$. For complete initial support at $rho=1$ add $epsilon P$ alone to decrease just the chosen decay. The minimum off-diagonal rate is positive, so all rates stay positive for small $epsilon$. The remaining strict case has missing edges and $rho=1$.
#pagebreak()
== Increasing coherence at a simple root
We prove that every simple nonreal eigenvalue with positive imaginary part admits a balanced perturbation increasing $rho$ to first order. Choose a right eigenvector $z$ and a left row $v^T$ for $lambda=-r+upright(i) omega$, normalized by $v^T z=1$. Regard $z_i$ as a real two-vector $Z_i$, write $D$ for rotation by $pi/2$, and let $W_i$ represent the real linear form $w arrow.r re((rho-upright(i))v_i w)$ on the complex plane. Then
$ (Q Z)_i=(-r I+omega D)Z_i, quad (Q^T W)_i=(-r I-omega D)W_i. $
For a perturbation $Q+epsilon H$, differentiating the eigenvalue equation gives
$ G(H):=r rho'(0)=re((rho-upright(i))v^T H z)=sum_i W_i dot (H Z)_i. $ <derivative>

Let $L_(i j)$ add a unit rate from $i$ to $j$ with diagonal compensation. Test both signs of $L_(i j)+L_(j i)$ on every edge. Also test, for two distinct neighbors $j,k$ of $i$, the shortcut $L_(j k)-L_(j i)-L_(i k)$. Every direction is balanced, with negative off-diagonal changes confined to existing arcs.

Suppose no test gives $G>0$. Write $a_(i j)=Z_j-Z_i$, $b_(i j)=W_j-W_i$. The tests imply
$ b_(i j) dot a_(i j)=0, quad b_(i j) dot a_(i k)<=0 $ <corner>
for all incident edges. In fact, $G(L_(j k)-L_(j i)-L_(i k))=(W_j-W_i) dot (Z_k-Z_i)$. Consequently $b_(i j) dot (Q Z)_i<=0<= b_(i j) dot (Q Z)_j$. Subtracting gives $omega b_(i j) dot D a_(i j)>=0$. When both differences are nonzero, $b_(i j)$ is therefore a positive multiple of $D a_(i j)$. For two such edges the two mixed dot products in @corner have opposite signs unless both vanish. Hence both vanish.

The degenerate cases require the two eigenvector equations separately. If $a_(i j)=0$, then $(Q Z)_i=(Q Z)_j$, so equality holds in the two weighted sums just used. Every summand is nonpositive at $i$, hence $b_(i j) dot a_(i k)=0$ for all its neighbors. If $b_(i k)=0$, apply the same reasoning to $a_(i k) dot (Q^T W)_i<=0<=a_(i k) dot (Q^T W)_k$. The reversed rates are positive on the same edges. All the cross terms thus vanish, including zero differences. This contradicts
$ 0=sum_i (Q^T W)_i dot (Q Z)_i=G(Q^2)=re((rho-upright(i))lambda^2)=-rho(r^2+omega^2). $

For a successful $H$ take $Q+epsilon H+epsilon^2(J-I)$. It has complete support for small positive $epsilon$ and increases coherence. On each missing pair the two new rates are either equal or of orders $epsilon$ and $epsilon^2$. Its entropy contribution is therefore $O(epsilon abs(log epsilon))$. Strict dominance and $Y<1$ persist along this path. In all cases fix such a positive $epsilon$ before rational approximation. The row and column sum constraints define a rational linear space. Within it the strict conditions and complete support persist in an open neighborhood. Choose a rational matrix there and clear denominators. Uniform time scaling preserves both ratios and strict dominance. This proves Proposition 3.

#tag[Why both directions matter.] Take the unit-rate directed four-cycle with right reading $z_j=upright(i)^j$ and $v_j=overline(z_j)/4$. Its simple root is $-1+upright(i)$. The derivative on $L_(j k)$ is $(cos theta-1+sin theta)/4$ for $theta=(k-j) pi/2$. This is zero on existing arcs and nonpositive elsewhere. Thus the first-order assertion would fail without the support condition. This example lies outside the finite-entropy model.
#pagebreak()

= Edge prices and geometry
Write $b=(k_(i j)+k_(j i))/2$, $x=(k_(i j)-k_(j i))/(2b)$ and $J_e=2b x$ for a directed choice of an edge. Traffic $b$ is symmetric and currents have zero divergence. Under the common replacement $x arrow.r s x$, $0<s<=1$, the symmetric part stays fixed and
$ S_s=4 sum_e b (s x) at(s x) <=11s^2 sigma. $ <scale>
This follows by convexity. Only the numerical currents are rescaled. No preservation of the eigenvalue equation is assumed. 
Orient nonzero currents positively and split them into positive simple cycles by repeatedly removing the smallest flow around a directed cycle until no current remains. The procedure terminates since each subtraction removes an arc. Let $j_C$ denote the flow assigned to a cycle. Charge positive-current edges to cycles in proportion to these flows. A zero-current edge retains its nonnegative Dirichlet and fourth-order costs.

== A tangent inequality with a fourth-order term
Fix $beta>0$ and $delta in {0,36}$. For a length $l>=0$ set $g=4delta/121$ and
$ F(x)=(1+g) at x-g x,quad H(l)=inf_(0<x<1) [2F(x)+frac(beta l^2+delta l^4,2 x)]. $
For $l>0$ the unique minimizer solves $4x^2 F'(x)=beta l^2+delta l^4$. At any reference length $l_0>0$,
$ H(l)>=U l+W l^2, quad U=frac(2H(l_0),l_0)-H'(l_0),quad W=frac(l_0 H'(l_0)-H(l_0),l_0^2). $ <support>
Only supports with $U,W>0$ are used.

Indeed $frac(H(l),l)$ is convex. To see this first divide $F$ by $1+g$ and write $epsilon=g/(1+g)<=5/8$. The expression $F(2F'+x F'')-2x(F')^2$ has positive sign. Multiplying by $(1-x^2)^2/(2x(1+g)^2)$ and putting $v=x^2$ gives
$ [1-epsilon (1-v)^2] frac(at x,x) -(1-epsilon+2epsilon v)
 >=v(1/8-2v/15+2v^2/21)>0. $
For the difference on the left, the linear coefficient is $(1-epsilon)/3$ and the coefficients of degree $j>=2$ are $(1-8epsilon/((2j-1)(2j-3)))/(2j+1)$. The quadratic lower bound in parentheses has negative discriminant. For the additional fourth-order price put $t=delta l^2/(beta+delta l^2)$ and evaluate at the minimizing $x$. Differentiating the minimizer equation and using $H'(l)=(beta l+2delta l^3)/x$ gives
$ frac(l^3,4x F'(x)) frac(dif^2,dif l^2) frac(H(l),l)
 =3t+frac(F(x),x F'(x))-frac((1+t)^2,1+x F''/(2F')). $
At $t=0$ the preceding sign test proves positivity. The value at one is at least that at zero, and the expression is concave in $t$ for fixed $x$. This proves @support by tangency, with the zero-length case immediate.

#pagebreak()
== Scalar cycles
For a scalar complex reading $z$ and a cycle of length $n$ write $l_j=abs(z_(j+1)-z_j)$, $L=sum l_j$, $E=sum l_j^2$, $A=sum im(overline(z_j)z_(j+1))$. If $A>0$, set
$ h=arctan(E/(2A)),quad e=pi/n,quad a=frac(A,sin(2h))=frac(E,4sin^2 h). $
We use the following scalar estimates from Chapter 02 of [1], with proof included. For a unit reading on the full state space,
$ e<=h<pi/2, quad L>=2sin h sqrt(frac(a pi,h)), quad a<=M(h)=frac(1,1+(frac(sin(h-e)sin(2e-h),sin e sin(2e)))_+). $ <geometry>

Drop zero steps, give step $j$ duration $pi l_j/L=pi p_j$ and let $t_j$ be the cumulative times. Interpolate $exp(-i t_j)z_j$ by solutions of $w''+w=0$ on these successive intervals. The total duration is $pi$, the endpoints are opposite, and no single interval occupies the full duration since the area is positive. Antiperiodic extension gives $integral_0^pi(abs(w')^2-abs(w)^2)dif t>=0$ by Fourier series. The contribution from endpoints $u,v$ at separation $d$ is $(abs(u)^2+abs(v)^2)cot d-frac(2re(overline(u)v),sin d)$ by integration by parts. Summing gives $sum l_j^2 cot(pi p_j)>=2A$. Jensen with weights $p_j$ for the concave function $p cot(pi p)$ yields $E cot(pi E/L^2)>=2A$. Thus $h>=pi E/L^2>=pi/n$.

In the unitary Fourier expansion $z_j=n^(-1/2) sum_k c_k exp(2i j k e)$, let $q=sum abs(c_k)^2<=1$. The adjacent inner product equals $q-E/2+i A$. Hence
$ sum_k sin^2(k e-h)abs(c_k)^2=sin^2 h(q-a). $
Also $cos((2k-3)e)<=cos e$. Summing this with the same weights gives $a[cos(2h-3e)-cos(3e)]<=q[cos e-cos(3e)]$. Together these give @geometry, including the case when the second correction is zero.

= A bound on the whole oscillatory spectrum

We claim for $0<s<=1$ that
$ sum_(j, omega_j>0) (13.9s omega_j-8 r_j)_+ <=11 s^2 sigma, $ <spectral>
using eigenvalues $-r_j+i omega_j$ of $Q$ with algebraic multiplicity. Choose the columns of a unitary Schur basis corresponding to the positive terms, obtaining an eleven-by-$d$ isometry $Z$. Use its row vectors as readings, conjugating the first argument of the inner product. With $l_e$ their Euclidean distance and $A_e$ the imaginary part of the inner product from the tail to the head, the diagonal Schur entries give
$ sum b l_e^2=sum_"chosen" r_j,quad sum 2b s x A_e=s sum_"chosen" omega_j. $
These identities use the diagonal of the original Schur form. A subfamily of the columns need not span an invariant space.

#pagebreak()
== A dual length estimate
On each current cycle use @support with $beta=8,delta=0$ and the reference length $l_0=2x_0/sqrt(8(1-x_0^2))$ at $x_0=0.62$. Expand the cycle rows in their unitary Fourier coefficients $c_k in CC^d$. The matrix with rows $c_k$ has operator norm at most one, since it is a unitary Fourier matrix times a row restriction of an isometry. Put $p_k=norm(c_k)^2$. Then
$ A=sum sin(2k e)p_k, quad E=4 sum sin^2(k e)p_k. $
Here $A=sum A_e$ is the oriented area in the complex vector space.
For nonnegative weights $w_k$ set $w_0=0$, and in Fourier coordinates replace the row $c_k$ by $w_k d_k c_k$, where $d_k$ is the unit phase of $exp(2 i k e)-1$ for $k>0$. Apply the inverse Fourier transform. Each resulting row has norm at most $norm(w)/sqrt(n)$ by the contraction just proved. Pairing the resulting array with the step vectors, Parseval gives
$ 2 sum_k w_k sin(k e)p_k<=frac(norm(w),sqrt(n))L. $ <dual>
Set $w_k=(13.9 cos(k e)-2W sin(k e))_+$ for $k>0$. The scalar checks in #raw("sector.py") give $n U^2-sum w_k^2>1$ for all $n=3,dots,11$. Thus
$ 13.9A-W E <=2sum_k w_k sin(k e)p_k<= U L. $
Per unit of scaled current the cost on an edge is $2 at(s x)+8 l_e^2/(2s x)$. Thus the cycle costs at least $U L+W E$ by @support. Summation over cycles with @scale gives @spectral. In fact, for $K=-(Q-Q^T)/2$, the same calculation for any isometry in place of the selected columns gives
$ max_(P=P^*=P^2) tr(P(13.9 s i K-8 B))<=11s^2 sigma. $

== Uniqueness
An eligible mode must have $rho<7/4$. Otherwise first normalize $r=1$ and take $s=7/(4rho)$, giving scaled circulation $7/4$, energy one and $S_s<=11(7/4)^2$. Use $beta=44$, $delta=0$ and $x_0=0.69$ in the tangent as above, replacing 8 by 44. On each positive-area cycle @geometry gives
$ U L+W E >= A frac(U sqrt(pi/h)+2W sin h,cos h) >45 A. $
The last strict comparison is tested on the full interval $[pi/11,pi/2]$ after multiplication by the cosine. This would imply $11(7/4)^2+44>45(7/4)$, which is false. At least one positive-area cycle is required by the positive circulation.

If two upper half-plane eigenvalues qualify, let their coherences be $rho_1<=rho_2$ and set $s=1/rho_1$, $y=rho_2/rho_1 in [1,7/4]$. Eligibility implies $r_1>=s^2 sigma$ and $r_2>=s^2 sigma/y^2$. The sum in @spectral is therefore at least
$ s^2 sigma(5.9+frac(13.9y-8,y^2)) > 11 s^2 sigma. $
The rational function has its minimum on the interval at an endpoint. Also $sigma>0$ because otherwise the generator is symmetric. This proves uniqueness, even for a repeated root. Subtracting the first selected term with $s=1/rho$ gives @other directly. In particular, a tie in decay requires $omega_j<=131 omega/139$.
#pagebreak()

= The squared amplitude as a test direction
We now focus on a single eligible mode and normalize $r=1$. Since $Q$ has zero column sums, $sum z_i=0$. Scale currents by $s=1/rho$ and abbreviate $y=s x$, $S=S_s$. Let $A_e=im(overline(z_i)z_j)$, $l_e=abs(z_i-z_j)$. In the following sums each edge is counted once. The eigenvalue equation implies
$ sum b l_e^2=1, quad sum 2b y A_e=1, quad S<=11. $
Write $Z=sum b y^2$ and $D_4=sum b l_e^4$. Cauchy–Schwarz and $4Z<=S$ give
$ 4sum b A_e^2>=1/Z >= 4/11+frac(4,121)(S-4Z). $ <cs>
The second step follows by tangency of the reciprocal at $11/4$. For $u_i=abs(z_i)^2$ the exact edge identity
$ 4A_e^2=2(u_i+u_j)l_e^2-l_e^4-(u_i-u_j)^2 $
combines with $2re(overline(z_i)(z_i-z_j))=l_e^2+u_i-u_j$ to yield
$ D_4+4sum b A_e^2=4sum_i u_i re(overline(z_i)(B z)_i)-3X. $
The subtraction of $3X$ uses both endpoints of each undirected edge. As $sum u_i^2=V+1/11$, we obtain
$ F_4:=D_4+frac(4,121)(S-4Z)<=4V+4R-3X. $ <upper>

#key[*Lemma 4.* Under the same normalization the following strict estimates hold
$ V<33/200, quad F_4>1.3(V+1/400). $ <moment>
They use only the centered unit reading, the energy and scaled circulation equalities, current conservation and the scaled entropy bound.]

We prove Lemma 4 below. Combining @moment and @upper gives @amplitude. In particular, when $R<=0$ (in particular if $B z=z$), $V$ cannot vanish. The Rayleigh quotient of the centered squared amplitude satisfies $X/V<0.9-13/(12000 V)<1769/1980$. The conclusion applies also if this pair is embedded in a nonnormal matrix.

== From the mode-dependent inequality to an unconditional gap
Suppose the spectral gap of $B$ were at least $h=0.9997$, so $X>=h V$. Let $mu=1/11$, $f=(u-mu)z$ and $P=I-bold(1)bold(1)^T/11$. Then $B-h P$ is positive semidefinite. Its form against $z$ is $1-h$, and $re(f^* z)=V$. Consequently
$ R=re(f^*(B-h P)z)-(1-h)V <=sqrt((1-h) f^* B f). $
#pagebreak()
The Dirichlet form has the exact representation
$ f^* B f=sum b[(u_i-mu)(u_j-mu)l_e^2+(u_i+u_j-mu)(u_i-u_j)^2]. $
This follows by direct expansion on each edge. The first coefficient is at most $V/2$. The second is at most $mu+sqrt(18V/11)$ by projecting the sum of two coordinate vectors onto the complement of constants. Thus @amplitude implies, with $d=13/12000$,
$ frac(9,16)(X-0.9V+d)^2
 < (1-h)(V/2+(mu+sqrt(18V/11)) X). $
Here the lower bound on $R$ is positive. The left side minus the right side increases with $X>=h V$, since $sqrt(V)<0.41$ and $9d/8>(1-h)(mu+1.28 times 0.41)$. Substitute $X=h V$. The estimate $sqrt(18V/11)<=1.28(5V+0.05)$ follows by squaring. We would have
$ frac(9,16)((h-0.9)V+d)^2-(1-h)V[1/2+h(mu+0.064+6.4 V)]<0. $
This quadratic has positive leading coefficient and negative discriminant, verified by rational arithmetic in #raw("controls.py"). This proves the gap assertion, subject to Lemma 4.

= Two cycle estimates for Lemma 4
On each cycle of positive signed area take the actual scaled bias on each of its edges. Denote by $C_(beta,delta)$ the sum along the cycle of
$ 2F(y)+frac(beta l_e^2+delta l_e^4,2y) $
in the notation of Section 2. The bias is positive in the current direction. The coefficient $V$ below is computed on all eleven states, including vertices outside the cycle. The two claims are
$ frac(C_(17,0),A) > 28+30(V-0.165), $ <first>
$ frac(C_(13,36),A) > 24+46.8(V+0.0025) quad "provided" quad V<=0.165. $ <second>
Both right sides are positive. Thus the corresponding cost bounds with area as a factor also hold for nonpositive areas, with weak inequality. There is at least one positive-area cycle. Multiplication by the cycle currents and summation give first
$ 28>= S+17 >28+30(V-0.165) $
and then
$ 24+36F_4>=S+13+36F_4>24+46.8(V+0.0025). $
In this calculation the term $g(at y-y)$ in $F$ contributes exactly $4delta (S-4Z)/121$. The remaining zero-current edges have nonnegative cost. This proves the reduction to @first and @second.
#pagebreak()

== From cycle prices to real quartics
We detail the finite proof of @first and @second. For each angular interval choose several planes $b_0+b_1 A+b_2 E$ below the price per area. Each plane comes with a positive reference squared length in @support. By @geometry its validity follows from
$ U sqrt(pi/h) >= sqrt(a)[b_0 cos h-2W sin h+a cos h(b_1 sin(2h)+4b_2 sin^2 h)] $ <plane>
for $0<=a<=M(h)$. To verify this, enclose the two coefficients in the square brackets from above by $p,q$ and $M$ by $m$ over a closed angular interval. The maximum of $sqrt(a)(p+q a)$ is attained at zero, $m$, or $-p/(3q)$ when $q<0<p$ and the latter point is inside. In the last case the square of the maximum is $-4p^3/(27q)$. Bisect until all comparisons are strict. This check includes $h=pi/2$ without dividing by a vanishing cosine.

Write $x_k=abs(c_k)$, $p_k=x_k^2$ for the scalar Fourier coefficients of the cycle. When $n<11$ append $x_n$ equal to the norm outside it, and put $p_n=x_n^2$. In this section $x_k$ denotes a magnitude, not an edge bias. We have $sum p_k=1$. Both $A=sum_(k<n) sin(2k e)p_k$ and $E=4sum_(k<n) sin^2(k e)p_k$ are linear. Parseval for the square of the reading, followed by the triangle inequality, gives
$ V+1/11<=cal(M)(x)=frac(1,n) sum_(i+j=k+l " mod " n) x_i x_j x_k x_l + p_n^2, $ <quartic>
where the four indices range from zero to $n-1$. Omit the exterior term at $n=11$. Centering implies $n p_0<=(11-n) p_n$ with $p_0=0$ when $n=11$.

For each coordinate $j$, take an arbitrary convex combination $Lambda_j$ of the verified planes on this interval. Then $Lambda=sum_j p_j Lambda_j$ is still a lower bound on price per area. The freedom to choose *different* combinations for different coordinates is useful near the boundary of the simplex. With $eta=0$ for the first step and $eta in [0,1]$ for the second, verify the following homogeneous quartic inequalities (homogenize by $sum p_i=1$)
$ frac(Lambda-28,30)+0.165+1/11 -cal(M)(x)>0, $ <poly1>
$ frac(Lambda-24,46.8)-0.0025-0.165 eta -(1-eta)(cal(M)(x)-1/11)>0. $ <poly2>
The first implies @first. For the second, both $0.165$ and $cal(M)(x)-1/11$ bound $V$ from above at this stage. Their convex combination proves @second.
#pagebreak()
== Positive certificates and reconstruction
Besides centering, the known nonnegative linear forms in $p$ are $E-2A tan h_0$ and $2A tan h_1-E$ on an angular interval $[h_0,h_1]$, omitting an inequality at the corresponding natural boundary $e$ or $pi/2$. Some intervals split into $p_n<=0.36$ and $p_n>=0.36$, adding one further form. The two closed halves include the common boundary.

From each left side in @poly1 and @poly2 subtract nonnegative multiples of these forms times individual $p_j$. Bound each negative contribution of @quartic from below using a weighted combination of
$ x_i x_j x_k x_l <= frac(t p_i p_j + p_k p_l/t,2), quad t=2^(d/2), $
allowing all three pairings. Finally subtract nonnegative multiples of $t p_i^2/2+p_j^2/(2t)-p_i p_j$. All remaining coefficients of $p_i p_j$ are strictly positive. Since some $p_i>0$, this proves both strict inequalities.

The file #raw("cert.json") contains rows with five fields. The scale for coefficients is $10^10$. Weights within a convex combination are normalized by their own sum.

+ The header is $(n,"stage",L,H,"cut",eta)$. Stages zero and one correspond to @poly1 and @poly2. The endpoints are in milliradians, with 0 denoting $pi/n$ and 2000 denoting $pi/2$. A positive cut flag 36 means $0.36-p_n>=0$, a negative one the reverse inequality. A zero flag covers both. The program checks complete interval coverage for each sign.
+ The next array gives the nonnegative multipliers by constraint and coordinate. The order is centering divided by $n$, lower angle, upper angle, exterior cut, skipping missing rows.
+ Each plane row consists of $l_0^2,b_0,b_1,b_2$ and the weights for each $Lambda_j$. Normalize its weight columns to sum to one over the planes.
+ Each product row contains a monomial index, two pair indices, the signed exponent $d$ and a positive weight. Normalize within each monomial. Monomials are sorted four-tuples in order of first occurrence when enumerating $(i,j,k)$ lexicographically and setting $l=(i+j-k) mod n$. The multiplicity is counted before sorting. Pair indices use lexicographic order on $i<=j$. All indices start at zero.
+ The last array encodes extra squares using two pair indices, the pair to subtract inside the square, the signed exponent and the multiplier. The code checks that the corresponding four indices match as multisets.

The 74 rows use 301 planes. The first pass (#raw("verify.py")) checks coverage, signs, pairings and multiplicities for both calculations. It terminates on 73,419 angular subintervals at 192 bits. The second pass (#raw("audit.py")) relies on these structural checks. At 224 bits it expands all ordered index quadruples directly and checks the cubic in $sqrt(a/M)$ by Bernstein subdivision on 105,004 angular intervals. Strict positive coefficients on the even monomials have also been checked above $10^(-6)$. These are numerical certificates with a mathematical reduction. Neither calculation relies on a tolerance test for feasibility in the discovery optimizer.
#pagebreak()

= Scope and checks
The two estimates constrain different aspects of an eleven-state example at the original threshold. A single driven region can pass the entropy test even with normal dynamics. For example start with a seven-site ring and four isolated states, and add $0.1(J-I)$ with $J$ as in Section 1. Let the ring rates before the addition be $(a plus.minus b)/2$ with
$ a=frac(0.9,1-cos(2pi/7)),quad b=frac(1,sin(2pi/7)). $
The resulting normal network is irreducible, balanced and has bidirectional support. Its first ring harmonic extended by zeros has $r=omega=1$. All nonconstant pre-existing modes shift by $-0.1$, including the former extra stationary directions. The gap is $0.1$, and $Y=(7b/11)log((a+b+0.2/11)/(a-b+0.2/11))<0.964$. This is a control on the dominance requirement. After imposing weak dominance, Theorem 2 forces nonnormality, while Theorem 1 limits the possible ties. No part of the argument excludes every nonnormal chain.

The original bounds of 11 to 19 states at threshold one remain in force [1]. The current supplement uses neither the ordered determinant bound nor the cut certificates of the earlier S3.1 study at threshold $5/4$. The cycle decomposition, anti-periodic interpolation, scalar geometry and zero-fourth-order tangent method follow the fixed record [1]. The new steps in this supplement are the projection length test, fourth-order edge price, Fourier quartic certificates and local perturbation in Section 1.3.

#tag[Reproduction.] Run #raw("python -B replay.py") with Python and python-flint 0.9.0. The two quartic checks share the input table and ball library. A separate standard-library script uses rational Taylor bounds for Section 3, polynomial interpolation on a seven-point grid per coordinate for the edge identities, and exact arithmetic for the Schur estimate. The alternate numerical checks supplement the proofs in Sections 2–5. The test suite includes deliberately damaged inputs. The verification code contains no search for graphs. No end-to-end formalization or peer review is claimed.

#heading(numbering:none)[Related work]
#let ref(n,url,label,body)=block(above:.52em,below:.52em)[#grid(columns:(1.55em,1fr),[#text(fill:accent)[#n.]], [#body #link(url)[#label]])]
#set text(size:10pt)
#ref(1,base,"Fixed Chapter 02.")[Theory Records v1.1.0. See DominanceLower, ElevenGap, TenState and 08_Dominance for the inherited methods and bounds.]
#ref(2,"https://doi.org/10.5281/zenodo.25101246","Zenodo 25101246.")[T. Newton. Spectral counterexamples to dissipation–coherence bounds in uniform-stationary Markov networks. Proposition 4 poses the state-count question.]
#ref(3,"https://arxiv.org/abs/2304.01714","arXiv:2304.01714.")[A. Kolchinsky, N. Ohga and S. Ito. Thermodynamic bounds on spectral perturbations, with applications to oscillations and relaxation dynamics. Their comparison uses a reference equilibrium spectrum.]
#ref(4,"https://arxiv.org/abs/2507.08938","arXiv:2507.08938.")[G.-H. Xu, A. Kolchinsky, J.-C. Delvenne and S. Ito. Thermodynamic geometric constraint on the spectrum of Markov rate matrices. The ellipse uses transition-level force information.]
#ref(5,"https://arxiv.org/abs/2606.05498","arXiv:2606.05498.")[J. Gu. Dissipation-coherence tradeoff for stochastic oscillations. This work relates dissipation to mode uniformity.]
#ref(6,"https://arxiv.org/abs/2611.38858","arXiv:2611.38858.")[H. Ma, W. Zhang and J. Gu. Inferring entropy production from correlation asymmetry. Equation (22) uses a disk factor for a specified mode.]
#ref(7,"https://arxiv.org/abs/1907.04260","arXiv:1907.04260.")[M. Uhl and U. Seifert. Affinity-dependent bound on the spectrum of stochastic matrices. Their perturbations of asymmetric ring walks preserve affinity. Proposition 3 fixes balance and allows affinity and support to change.]
