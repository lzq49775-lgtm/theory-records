// L1 | Mathematical text and layout, CC BY 4.0 for original contributions.
#set document(title:"An 18-state Markov oscillator at a strict local minimum of dissipation cost", date: none)
#let ink=rgb("#182631")
#let ocean=rgb("#005e68")
#let grey=rgb("#405963")
#let rule=rgb("#adc5c7")
#set page(paper:"a4",margin:(x:23mm,top:21mm,bottom:21mm),
 header:context if counter(page).get().first()>1 [
   #text(size:8.3pt,tracking:.7pt,fill:ocean)[STOCHASTIC THERMODYNAMICS #h(1fr) FINITE MARKOV NETWORKS]
   #v(1pt)#line(length:100%,stroke:.55pt+rule)
 ],
 footer:context [#line(length:100%,stroke:.5pt+rule)#v(2pt)
 #text(size:8.4pt,fill:grey)[Research supplement L1  ·  Unrefereed #h(1fr) #counter(page).display("1 / 1",both:true)]])
#set text(font:"Libertinus Serif",size:12pt,lang:"en",fill:ink)
#set par(justify:true,leading:.78em,spacing:.98em)
#set math.equation(numbering:"(1)")
#show math.equation.where(block:true):set block(above:9pt,below:9pt)
#show link:set text(fill:ocean)
#let section(n,title)={block(above:0pt,below:12pt)[#text(16.5pt,weight:"bold",fill:ocean)[#n #h(.25em)#title]]}
#let sub(t)=block(above:14pt,below:7pt)[#text(size:12.4pt,weight:"bold",fill:ocean)[#t]]
#let key(t)=text(fill:ocean,weight:"bold",t)
#let boxth(body)=block(inset:10pt,fill:rgb("#eef6f5"),stroke:(left:2pt+ocean),width:100%,body)
#let re=math.op("Re")
#let im=math.op("Im")
#let at=math.op("artanh")
#let tr=math.op("tr")
#let one=$bold(1)$
#let ii=$upright(i)$
#let base="https://github.com/lzq49775-lgtm/theory-records/tree/583dacc6e8848dacb10fdeb5f1a47c3d7dd364b9/02-coherence"

#text(size:8.8pt,fill:ocean,tracking:1pt)[RESEARCH NOTE #h(1fr) SPECTRAL OPTIMIZATION]
#v(8pt)
#block[#set par(justify:false,leading:.44em)
#text(size:22pt,weight:"bold")[An 18-state Markov oscillator at a strict local minimum of dissipation cost]]
#v(3pt)
#key[Abstract.] We certify a local minimum in the search for a leading oscillation of low entropy production. A simple conjugate pair ties in decay rate with one Jordan block of size three. We bound the motion of the entire cluster through its cubic factor and bound the cost of each absent edge at all forward-to-reverse rate ratios. Together these bounds give quadratic growth in all 306 directed rates after time normalization. The point has cost above one. It can be approached by strictly leading oscillations on complete graphs.

The motivation is the search for the smallest network attaining cost below one [1, 2]. We study a local obstruction one state below the known 19-state witness. Its neighborhood includes graphs with different supports.

#sub[1   Model and result]
Let $Q$ be an irreducible row generator with zero column sums on 18 labeled states. For each unordered pair the off-diagonal rates $k_(i j),k_(j i)$ are both positive or both zero. For a root $-r+ii omega$, $omega>0$, write
$ sigma=1/18 sum_(i<j:k_(i j)>0) (k_(i j)-k_(j i)) log(k_(i j)/k_(j i)), quad
rho=omega/r, quad Y=sigma r/omega^2 . $ 
Here $log$ is natural. The pair leads weakly if all nonzero roots have real part at most $-r$. Strict leadership requires a simple pair and all other nonzero roots strictly to its left. We impose $rho>=1$ and minimize $Y$ under weak leadership. The extra test $Y<1$ is used only in the state-count question.

Replace $Q$ by $Q/r$ and use $k$ for the vector of normalized off-diagonal rates. Both ratios are unchanged, and now $Y=sigma/rho^2$. Put $D_k=norm(k-k_*)_2$, $theta=rho-1$ and $D^2=D_k^2+theta^2$.

#boxth[#key[Theorem 1.] The point $k_*$ specified in Sections 2–3 has simple roots $-1 plus.minus ii$, a triple root $-1$ of geometric multiplicity one and twelve more nonzero roots with real part below $-2$. Its cost satisfies
$ 1.01713290820 < Y_* < 1.01713290821. $
For every normalized weakly leading pair with $rho>=1$ and $D_k<=10^(-40)$,
$ Y-Y_* >= D^2/20000 + 0.0008 Z. $ <growth>
Here $Z>=0$ adds the frequency increase, three cluster coefficients and the sum of mean rates on newly opened pairs, as defined in Section 6. The same estimate holds assuming only $D<=10^(-36)$ in place of the rate radius.]

The rate distance counts each direction separately and omits the diagonal. The small radius is sufficient for the proof and gives no estimate of a numerical basin of attraction. Without normalization all positive multiples of $Q_*$ have the same cost.
#pagebreak()
#section[2][Coordinates at the tied spectrum]

The 30 unordered pairs $E$ consist of the path $(j,j+1)$, $0<=j<17$, and
#block(inset:(x:6pt),above:5pt,below:5pt)[#align(center)[#text(size:10.6pt)[
$(0,9), (0,16), (2,11), (3,12), (4,12), (4,13), (4,17),$ \
$(5,13), (5,17), (6,14), (7,15), (10,17), (15,17).$
]]]
Use lexicographic order on $E$ with the smaller endpoint first, then the reverse directions in the same order. These 60 rates form $q$. The 246 remaining rates form $y$. Write $C(q,y)$ for outgoing minus incoming rates at vertices 0 through 16. Balance at the last vertex follows by summation. Let $S(q)$ be the old-edge part of $sigma$.

#sub[A scalar description of each cluster]
With $one$ the all-ones column, set
$ M=-Q-I+frac(8,18) thin one one^T, quad p(s)=det(M+s I). $
The constant direction contributes the root $-7$. All other roots are $s=1+lambda(Q)$. Even away from column balance the rank-one term acts trivially on the quotient by constants. This permits differentiation before imposing balance.

For $A=M+s I$, delete index $j$ in both dimensions. Pad the inverse of the remaining principal block with zeros at $j$ to obtain $R$. Define
$ x=e_j-R A e_j, quad v^T=e_j^T-e_j^T A R, quad cal(G)_j (A)=e_j^T A x. $
Multiplying this Schur complement by the determinant of the retained block gives $p(s)$. Superscript $T$ is ordinary transpose even at a complex point. For a matrix increment $T$ near zero the exact identity is
$ cal(G)_j (A+T)=cal(G)_j (A)+v^T T (I+R T)^(-1)x . $ <res>
Indeed the new elimination column $(I+R T)^(-1)x$ has entry one at $j$, and its product on the left by $A+T$ vanishes outside row $j$. Premultiply by $v^T$ to get @res.

Write $g(s)=cal(G)_17 (M+s I)$, $g_l=[s^l]g(s)$ and $h(s)=cal(G)_4 (M+s I)$. Introduce the real constraint map with 22 entries
$ G=(g_0,g_1,g_2, re h(ii(1+theta)), im h(ii(1+theta)), C(q,y)). $ <constraints>
Within the neighborhood used below, feasibility forces the last 19 entries to vanish. For a multiplier vector $lambda$ indexed from zero, put $L=S(q)/(1+theta)^2+lambda^T G$. Keep the entropy of new edges separate.

#sub[Locating the point]
At $y=0$, $theta=0$ solve the 82 equations
$ F(q,lambda)=(nabla_q L,G)=0, quad D F=mat(U,J^T;J,0), quad J=G_q, quad U=L_(q q). $ <system>
These are stationarity equations on the locus of a triple tie. They define a candidate. A local minimum over the full feasible set needs the additional estimates below.
#pagebreak()
#section[3][Certificate at the stationary point]
The file #raw("proof/boundary_center.json") gives the decimal center $c$, first $q$ and then $lambda$. Let $cal(B)$ be the closed max-norm box of radius $10^(-64)$ about these exact decimals. All numerical inequalities in this section are certified by #raw("proof/certify.py") using outward enclosures at 384-bit precision [5].

#sub[Evaluation of the equations]
A rate in direction $a arrow.r b$ has matrix derivative $T=e_a (e_a-e_b)^T$. From @res the first derivative is $v^T T x$, and the mixed second derivative in directions $T,T'$ is $-v^T (T R T'+T'R T)x$. For the power series in $s$ about zero,
$ x_l=-R_0 x_(l-1), quad v_l^T=-v_(l-1)^T R_0, quad R_l=-R_0 R_(l-1) quad (l>=1). $
Thus ordinary coefficient convolution suffices. At $s=ii$ we use $h'(ii)=v^T x$. For an old pair of rates $a,b$, the derivative of $S$ in $a$ is $(log(a/b)+1-b/a)/18$. The Hessian on this pair is $frac(a+b,18) z z^T$, $z=(1/a,-1/b)^T$.

Take $Pi$ to be the midpoint of the computed inverse enclosure of $D F(c)$. Using absolute row sums for the matrix infinity norm, the program verifies
$ norm(Pi F(c))_infinity <4.53 dot 10^(-78), quad
 sup_(z in cal(B)) norm(I-Pi D F(z))_infinity <2.08 dot 10^(-52). $
In particular $Pi$ is invertible. The map $z arrow.r z-Pi F(z)$ is a contraction of $cal(B)$ into itself, so @system has exactly one zero $(q_*,lambda_*)$ there. Set $k_*=(q_*,0)$. All further unmarked derivatives and multipliers refer to that zero.

#sub[Signs, rank and roots]
The box gives $0.0023<q_i<4$ and the stated bounds on $Y_*$. The path gives connectivity. Both deletion inverses exist. At $j=17,s=0$ and $j=4,s=ii$ we have
$ norm(M_*)_infinity<17, quad norm(R)_infinity<28, quad norm(x)_infinity<2, quad norm(v)_1<13, $
$ 44<g_3<45, quad abs(g_4)<207, quad abs(g_5)<847, quad abs(h'(ii))>10. $ <jets>
Thus $p_*(s)=(s+7)(s^2+1)s^3 P(s)$ with $P$ monic of degree 12. The invertible deletion gives nullity one at zero. Synthetic division followed by the Routh test gives a positive first column for $P(s-1)$, proving $re s < -1$ for all roots of $P$. Exact divisibility follows from @system and the constant direction. For clarity, take the alternating rows of descending coefficients of $P(s-1)$, starting with the leading coefficient in the first row. Given successive rows $a,b$ the next has entries $a_(j+1)-b_(j+1) frac(a_0,b_0)$ with zero padding.

Positive pivots in symmetric elimination certify
$ J J^T succ 0, quad U+J^T J succ I/5000 . $ <curv>
Here $succ$ denotes positive definite ordering. In contrast $U_(29,29) < -0.09$ in zero-based indexing. Using the unconstrained Hessian alone would fail.
#pagebreak()
#section[4][Controlling the frequency and the triple root]
Set $w=(q-q_*,y,theta)$, so $norm(w)_2=D$. The matrix change satisfies $norm(M-M_*)_infinity<=2sqrt(17) D_k<=9D_k$, by summing the absolute changes in each row including its diagonal. Put $a=10^(-4)$ and $r_c=10^(-3)$. For complex perturbations of norm at most $a$ and spectral arguments within $r_c$ of the relevant base point, the total change is at most $b=r_c+10a=0.002$. The inverse in @res exists by a geometric series. Both scalar complements have modulus bounded by $26b/(1-28b)<1$. At a common spectral argument the difference due to the rates alone is bounded by
$ frac(26 dot 9 D_k,(1-28b)^2)<=300D_k, $ <move>
using the difference of $T(I+R T)^(-1)$ at the two increments.

#sub[All candidate frequencies in the rate ball]
Suppose $D_k<=10^(-40)$ and $p(ii rho)=0$ with $rho>=1$. Then $rho<=norm(M)_infinity<18$. Replacing rows one at a time and applying Hadamard's determinant bound gives
$ 7(rho-1)<=abs(p_*(ii rho))<=18 dot 9 D_k dot 36^17<7 dot 10^(-6). $
The lower bound follows from $abs(P(ii rho))>=1$ by Section 3. Thus $0<=theta<10^(-6)$. At the unperturbed rates, @res and @jets give
$ abs(h_*(ii rho))>=10theta-frac(26 dot 28 theta^2,1-28theta)>=9theta. $
Since $h(ii rho)=0$, @move yields $theta<=34D_k$ and $D<=35D_k<10^(-36)$. Here the factor 36 bounds every row norm of each matrix at $ii rho$, and the factor 9 bounds the change per unit rate distance. This argument requires no prior selection of a root branch. From now on assume only $D<=10^(-36)$.

#sub[Bounding the factor after splitting]
Write $g_*(s)=s^3 u_*(s)$. By @res the coefficient of order $l>=1$ in $g_*$ is bounded in modulus by $26 dot 28^(l-1)$. On $abs(s)<=r_c$,
$ abs(u_*(s)-g_3)<=207r_c+847r_c^2+frac(26 dot 28^5 r_c^3,1-28r_c)<1. $
In particular $43<abs(u_*)<46$. Put $tau=10^(-11)$. As $300D<43tau^3$, Rouché's theorem on $abs(s)=tau$ gives exactly three roots $s_j$ of $g$ inside, counting multiplicity. They are closed under conjugation. Set
$ C_3 (s)=product_(j=1)^3 (s-s_j)=s^3+d_1s^2+d_2s+d_3, quad u(s)=frac(g(s),C_3 (s)). $
Under weak leadership $re s_j<=0$, so $d_i>=0$ by factoring into real linear and conjugate quadratic factors. We use only necessity. The quotient $u$ is analytic throughout the disk of radius $r_c$, including points of repeated vanishing.
#pagebreak()
#section[5][One-sided bounds at the boundary]
On the circle $abs(s)=r_c$, the distance of $frac(C_3 (s),s^3)$ from one is at most $eta=(1+tau/r_c)^3-1$. By @move,
$ abs(u-u_*) <= frac(300D/r_c^3+46eta,1-eta)<3 dot 10^(-6). $
Cauchy's estimate puts the first three coefficients $u_0,u_1,u_2$ within $3 dot 10^(-6),0.003,3$ of $g_3,g_4,g_5$ at the stationary point. At every feasible point the only possibly nonzero entries of $G$ are
$ u_0 d_3, quad u_0 d_2+u_1 d_3, quad u_0 d_1+u_1 d_2+u_2 d_3 . $ <corig>

#sub[Cost of moving off the tie]
At the stationary point the certificate gives $norm(lambda)_1<2$ and componentwise bounds $(abs(lambda_0),abs(lambda_1),abs(lambda_2))<(0.052,0.010,0.003)$. It also gives
$ -lambda_2 g_3 &>0.12, \
  -lambda_1 g_3-lambda_2 g_4 &>0.96, \
  -lambda_0 g_3-lambda_1 g_4-lambda_2 g_5 &>1.9, \
  L_theta=-2 Y_* -lambda_3 im h'(ii)+lambda_4 re h'(ii)&>0.06 . $ <slope>
Replacing $g_3,g_4,g_5$ by $u_0,u_1,u_2$ in the first three lines and allowing the errors above proves
$ -lambda^T G >=0.1d_1+0.9d_2+1.8d_3, quad norm(G)_2<=2000 sum_j d_j. $ <sign>
For example, the error in the third coefficient is below $0.052 dot 3 dot 10^(-6)+0.010 dot 0.003+0.003 dot 3$. The norm estimate follows by summing absolute column entries in @corig. Only coefficients have been differentiated. Individual roots need not depend smoothly on the rates [4].

#sub[Uniform prices for opening absent pairs]
For each absent pair let $ell_+,ell_-$ be the two components of $L_y$ at $k_*,theta=0$. Write the new rates as $t(1+x),t(1-x)$ with $t>0$ and $-1<x<1$. A pair left absent has $t=0$ and contributes zero. Put
$ b_e (x)=ell_++ell_-+(ell_+-ell_-)x, quad f_e (x)=b_e (x)+4/18 x at x. $
All 123 pairs satisfy
$ f_e (x)>0.00096 quad (-1<x<1). $ <price>
Indeed $f''_e (x)=8/(18(1-x^2)^2)>0$. A tangent at any interior $x_0$ gives the lower bound $f_e (x_0)-x_0 f'_e (x_0)-abs(f'_e (x_0))$. Bisection only proposes a dyadic point. The file #raw("proof/enclosures.json") records both linear coefficients, the point, derivative, value and tangent bound for each pair. For $(5,14)$ the bound exceeds $0.0009622$ and the value is below $0.0009623$. Lowering both prices there by $0.0005$ makes that same direction adverse.
#pagebreak()
#set text(size:11.7pt)
#section[6][Quadratic growth for finite perturbations]
#sub[Uniform remainder bounds]
On the complex ball of radius $a$ in Section 4 the smooth functions $L,G$ have holomorphic extensions. To extend the real and imaginary parts in @constraints use the sum and difference of the evaluations at $plus.minus ii(1+theta)$, divided by $2$ and $2ii$ respectively. Each old rate has positive real part and modulus between $0.002$ and 5. Its principal logarithm has modulus below 9. Extending the entropy by differences of logarithms gives $abs(S/(1+theta)^2)<10^4$.

Each of the first three entries of $G$ is bounded by $r_c^(-2)$ by Cauchy's estimate. The balance entries are bounded by $sqrt(34)a$. Hence $norm(G)_2<=10^7$ and $abs(L)<=10^8$. Cauchy's estimates on complex lines through $w=0$, applied along real unit vectors, give
$ norm(D G_*)<=10^11, quad norm(nabla L_*)<=10^12, quad norm(nabla^2 L_*)<=2 dot 10^16. $
These are Euclidean norms or induced operator norms. For the real symmetric Hessian it suffices to bound unit quadratic forms. Summing the geometric tails yields
$ norm(G-D G_* w)_2 &<=2 dot 10^15 D^2, \
 abs(L-L_*-nabla L_*^T w-frac(1,2) w^T nabla^2 L_* w)&<=2 dot 10^20 D^3. $ <tails>

#sub[Combining all edges and constraints]
The singular entropy of each new pair is retained exactly. Its sum with the linear term in the new rates equals
$ t (rho^(-2) f_e (x)+(1-rho^(-2)) b_e (x))
 >=t (frac(0.00096,(1+D)^2)-4 dot 10^12 D)>=0.0009 t, $
since $abs(b_e)<=2 dot 10^12$ and $1-rho^(-2)<=2theta$. This holds even as the rate ratio tends to zero or infinity. It can be summed for any simultaneous openings.

Write $w=(v,p)$ with $v=q-q_*$ and $p=(y,theta)$. Set
$ Z=d_1+d_2+d_3+theta+sum_(e in.not E)t_e. $
Then $norm(p)<=min(2Z,D)$. From $L_q=0$, @slope, @sign and @tails,
$ Y-Y_*>=0.0009 Z+frac(1,2) w^T nabla^2 L_* w-2 dot 10^20 D^3. $
Replacing the quadratic term by $frac(1,2) v^T U v$ costs at most $4 dot 10^16 D Z$ by the Hessian bound. Also
$ norm(J v)<=10^11 D, quad norm(J v)<=3 dot 10^11 Z+2 dot 10^15 D^2, $
the latter by @sign, @tails and $norm(D G_*) norm(p)$. Multiply the two estimates to bound $norm(J v)^2$. By @curv,
$ frac(1,2) v^T U v>=(D^2-2D Z)/10000-norm(J v)^2/2. $
Thus $Y-Y_*>=(0.0009-2 dot 10^22 D)Z+(1/10000-2 dot 10^26 D)D^2$, proving @growth for $D<=10^(-36)$. $square$
#pagebreak()
#set text(size:12pt)
#section[7][Strict approximation and interpretation]
#sub[Approach by complete generators]
The point itself is weakly leading. It is a limit of complete, strictly leading networks with $rho>1$. To see this, factor the monic polynomial $p_*$ into $s^3$ and its degree-15 cofactor. The factors are coprime. The derivative of multiplication on the spaces of monic factors is invertible. In fact $delta f dot g+f dot delta g=0$ implies $f$ divides $delta f$, which has smaller degree. Both increments vanish and the dimensions agree.

The implicit function theorem therefore gives real analytic cubic coefficients in a neighborhood even at the triple root. The analytic cofactor divided by the deletion determinant gives $u$. Replacing the first three entries of $G$ by $d_1,d_2,d_3$ preserves row rank in $q$, since the coefficient relation in Section 5 has nonzero anti-diagonal $g_3$ at $k_*$. By @curv choose 22 independent rate columns of $J$.

For small $t>0$ prescribe
$ theta=t, quad y_e=t^2 " in each new direction", quad
 C_3 (s)=(s+t)(s+2t)(s+3t). $
Keep the remaining 19 equations in @constraints exact. The implicit function theorem solves for those 22 old rates with the others fixed. Old rates remain positive. The pair stays simple and the twelve fast roots stay to the left by continuity. This proves the assertion. Along this family $Y$ approaches $Y_*$ from above by @growth.

#sub[What the certificate says about search]
A line search near this point faces two difficulties. Testing the target pair alone misses the splitting of the three competing roots. Opening a missing pair introduces an entropy term with no derivative at the origin. The proof handles these two obstructions separately. It gives a linear cost for frequency increase, cluster motion in coefficient space and total newly opened traffic. The remaining rate directions have quadratic growth after allowing for the curvature of the true constraints. No assumption on the direction of a search step or a differentiable path was used.

#boxth[#key[State count.] Newton [1, Proposition 4] asks for the smallest uniformly stationary counterexample with $rho>=1$ and $Y<1$. Let $N_"w"$ and $N_"s"$ denote the minima for weak and strict leadership. The exclusion through ten states and a strict 19-state witness in [2] give
$ 11<=N_"w"<=N_"s"<=19. $
Theorem 1 leaves this interval unchanged. It excludes improvement in a specific normalized neighborhood. It leaves open the existence of 18-state counterexamples elsewhere.]

The objective uses entropy production of the entire stationary process. A mode-dependent bound such as [3] addresses a different question. Even within the present optimization, a positive lower bound on the local increase cannot control distant supports, and no convergence claim is made for a numerical algorithm.
#pagebreak()
#set text(size:11.5pt)
#section[8][Reproduction and a second computation]
Run #raw("python -B replay.py") in the supplement root with Python 3.10 or later and #raw("python-flint 0.9.0"). The certificate starts from the decimal center and requires no optimizer.

#sub[Existence and the finite radius]
#raw("proof/certify.py") proves the contraction, checks the spectrum, signs, augmented Hessian, and all 123 affine supports, then compares the recomputed enclosures to the stored table. An intentional perturbation of the first rate violates balance. Two more controls concern unrestricted curvature and the edge price in Sections 3 and 5. #raw("proof/radius.py") checks the scalar bounds for the full neighborhood with rational arithmetic.

#sub[Polynomial verification]
#raw("proof/polynomial.py") uses a different formula at 430 bits. Replace 8 in the stationary shift by 2 and scale the determinant by $10^(-9)$. Use its first three Taylor coefficients, its real and imaginary parts at $ii$ and all balance rows except row zero. Near $k_*$ this is an invertible smooth recombination of the constraints. The stationary factor changes by $(s+1)/(s+7)$ and the scalar complements are multiplied by nonvanishing minors. Hence the tangent spaces agree. On the tangent space the extra derivative terms in the transformed Lagrangian Hessian vanish by the constraints and their first variations.

At $s=j/10$, $1<=j<=19$, interpolate determinants and their rate derivatives. For a nonsingular sample $A$, put $B=A^(-1)T$ and $B'=A^(-1)T'$. The mixed derivative of its determinant is $det(A)(tr(B)tr(B')-tr(B B'))$. Deflating the known factors gives the same $P$ up to scale. All twelve Hurwitz minors of $P(s-1)$ are positive.

For the new Jacobian $J_D$ recover the multiplier as $-(J_D J_D^T)^(-1) J_D nabla S$. Write $N=J_D^T (J_D J_D^T)^(-1) J_D$. For the new Hessian $U_D$, all 60 leading minors of $(I-N) U_D (I-N)+N-I/4000$ are positive. The four slopes in @slope are recomputed. For the missing pairs replace $x at x$ by $sum_(j=1)^8 x^(2j)/(2j-1)$, a lower bound. The resulting polynomial $p_e$ has $p''_e>=8/18$, so $p_e (z)-frac(18,16) (p'_e (z))^2$ is a global lower bound for any trial $z$. All 123 bounds exceed $0.00096$.

Both paths use Arb [5]. The second checks the signs and restricted curvature at the point proved to exist by the first. A residual interval containing zero alone would not prove existence. The argument combines analytic estimates and numerical certificates and has not been fully formalized.

#sub[References and disclosure]
#set text(size:9.5pt)
#set par(leading:.48em,spacing:.56em)
#let ref(n,t)=grid(columns:(18pt,1fr),[#key[\[#n\]]],t)
#ref(1)[T. Newton. #link("https://doi.org/10.5281/zenodo.25101246")[Spectral Counterexamples to Dissipation–Coherence Bounds in Uniform-Stationary Markov Networks]. Zenodo 25101246 (2026), Proposition 4.]
#ref(2)[#link(base)[Theory Records v1.1.0, Chapter 02] (2026), #raw("08_Dominance") and the ten-state exclusion. The state-count bounds here are inherited.]
#ref(3)[J. Gu. #link("https://doi.org/10.1103/zxw1-zdb7")[Dissipation-coherence tradeoff for stochastic oscillations]. Phys. Rev. E 113 (2026).]
#ref(4)[J. V. Burke and M. L. Overton. #link("https://doi.org/10.1137/S0363012900367655")[Variational Analysis of the Abscissa Mapping for Polynomials]. SIAM J. Control Optim. 39 (2001), 1651–1676.]
#ref(5)[F. Johansson. #link("https://doi.org/10.1109/TC.2017.2690633")[Arb: Efficient Arbitrary-Precision Midpoint-Radius Interval Arithmetic]. IEEE Trans. Comput. 66 (2017), 1281–1292.]

#text(fill:grey)[AI assistance was used for derivation, code, verification and writing. No external peer review is claimed.]
