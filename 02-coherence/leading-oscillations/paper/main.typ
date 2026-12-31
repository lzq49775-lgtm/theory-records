#set document(title: "How small can a leading low-dissipation Markov oscillator be?")
#let accent = rgb("#105968")
#set page(paper:"us-letter", margin:(left:24mm, right:24mm, top:21mm, bottom:21mm),
 header:context if counter(page).get().first() > 1 [#text(size:8.5pt,fill:accent,tracking:.7pt)[STOCHASTIC THERMODYNAMICS #h(1fr) FINITE MARKOV OSCILLATORS]#v(1pt)#line(length:100%,stroke:.4pt+accent)],
 footer:context [#text(size:8.5pt,fill:accent)[Research manuscript   /   Computer-assisted proof #h(1fr) #counter(page).display("1")]])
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
#text(size:9pt,fill:accent,tracking:1pt)[RESEARCH ARTICLE  /  FINITE-STATE DYNAMICS  /  REVISION S3.1]
#v(8pt)
#align(left)[#text(size:23pt,weight:"bold")[How small can a leading low-dissipation \ Markov oscillator be?]]
#v(5pt)
#text(size:13pt,fill:accent)[A spectral obstruction at eleven states and an integer construction at twenty-two]
#v(11pt)

*Abstract.* A finite Markov network can carry an oscillatory eigenmode at low entropy cost by concentrating its amplitude on a driven subnetwork. A slowly relaxing mass imbalance can then prevent that mode from leading the spectrum. We quantify this obstruction for eleven states with uniform stationary law. At frequency-to-decay ratio at least $5/4$ and normalized entropy cost at most one, a competing nonstationary decay rate is strictly less than $0.999$ times the selected one. The new proof on $[1.25,1.35]$ uses a determinant inequality for an ordered Schur basis and tests the complex eigenvalue equation differently on the two sides of a cut. An exhaustive family of real quadratic forms retains the phases of exterior readings. A balanced integer generator on 22 states realizes a strictly leading oscillatory pair above this coherence threshold. Together with earlier exclusions, the state minimum at threshold $5/4$ lies between 12 and 22. At threshold one the question remains open between 11 and 19.

= The state-count problem

Let $Q$ act on functions, with rates $k_(i j)=Q_(i j)$ for $i != j$. We assume irreducibility, zero row and column sums, and $k_(i j)>0$ if and only if $k_(j i)>0$. For an eigenvalue $-r+i omega$ with $omega>0$ define
$ sigma=1/N sum_(i<j) (k_(i j)-k_(j i)) log(k_(i j)/k_(j i)), quad
 rho=omega/r, quad Y=(sigma r)/omega^2. $
The sum omits absent edges. We use natural logarithms and set Boltzmann's constant to one. Let $g$ be the smallest real part of a nonzero eigenvalue of $-Q$, divided by $r$. The minimum $N_("w") (a)$ requires $rho>=a$, $Y<1$ and weak dominance $g=1$. This permits ties and arbitrary Jordan blocks. For $N_("s") (a)$ require the selected pair to be simple and all other nonzero eigenvalues to decay strictly faster. Removing simplicity from this second definition would preserve our two bounds.

#key[*Theorem 1.* On eleven states, $rho>=5/4$ and $Y<=1$ imply $g<999/1000$. There exists a 22-state network with $rho>5/4$, $Y<0.999106$ and strict dominance. Consequently
$ 12 <= N_("w") (5/4) <= N_("s") (5/4) <= 22. $]
The new exclusion includes both boundary equalities. It makes no restriction on topology, on repeated mode values, or on the multiplicity of the putative leading pair. The competing eigenvalue may be real.
#pagebreak()
= What changes when the mode must lead?

The coherence count per decay time is $rho/(2 pi)$ and the entropy per period is $2 pi sigma/omega$. Thus the proposed cost bound of Oberreiter, Seifert and Barato [1] corresponds to $Y>=1$. The spectral formulation has counterexamples [2–4]. Newton's Proposition 4 [4] asks for a minimum at uniform stationarity and gives $5$ to $32$ at threshold one. Restricting the stationary law matters. For instance, in Jason's 12-state example [3, Appendix A], vertex 1 has total outgoing rate $15300+926$ and total incoming rate $1109+15880$, which differ.

#tag[Two different normalizations.] Let $p$ be the smallest stationary probability. The variable-size extremum recorded in [5] for an arbitrary nonreal mode is
$ min sigma/(p r)=frac(rho^2,R(rho)), quad
 R(rho)=max_(n>=5, x_n<1) (cos^2(pi/n))/n x_n/(at x_n), quad x_n=rho tan(pi/n). $
For a uniform law this gives $Y>=1/(N R(rho))$. It constrains the selected eigenvalue without ordering the other rates. Likewise, for $d$ distinct mode values and smallest enclosing disk radius $R_ast$, the spectral inequality of Ma, Zhang and Gu [6, Eqs. 18–22] reads in our units
$ Y >= V/(R_ast^2) 2/(rho sin(2 pi/d)) at(rho tan(pi/d)), quad V=sum_i pi_i abs(z_i)^2. $
Uniform weights need not give equal amplitudes. A mode of Euclidean norm one has $V=1/N$, but its disk factor can be much smaller than one. He [7] distinguishes fixed planar readout costs from feasibility of the mode equation. Our additional constraint comes from the entire nonzero spectrum.

#tag[An explicit control.] At $rho=5/4$ take seven consecutive sites on a ring with forward and backward rates $(a plus.minus b)/2$, and three isolated sites. Add $epsilon (bold(1) bold(1)^T/10-I)$ to the generator, with $epsilon=10^(-4)$,
$ a=(1-epsilon)/(1-cos(2 pi/7)),quad quad b=frac(rho,sin(2 pi/7)). $
This gives a connected uniform chain. The first ring harmonic extended by zeros has decay one and frequency $rho$. All pre-existing mean-zero eigenvalues shift by $-epsilon$, including the extra stationary directions. Hence $g=epsilon$. The added edges increase both ring rates equally and contribute no further current, so
$ Y <= (7 b)/(10 rho^2) log((a+b)/(a-b)) < 0.998. $
The ten-state example shows the force of the spectral condition even at the new endpoint.

#tag[Dependencies.] Chapter 02 of [5] excludes all $N<=10$ at threshold one, gives a strict 19-state witness at $rho<1.001$, proves $g<0.95$ for eleven states at $rho>=1.35$ under $Y<=1$, and excludes weak dominance from $1.29$ upward. We use the first and third results for Theorem 1. Sections 3–7 below prove the eleven-state claim on the whole closed interval $[1.25,1.35]$ independently of those computations. Section 8 gives the upper bound. A scalar real signal as in [8] imposes different data.
#pagebreak()

= Cycle estimates and a trace budget
Scale time so that $r=1$. Write $A=-Q$, $A z=(1-i rho)z$, $sum z_i=0$, $sum abs(z_i)^2=1$. On each edge oriented from $i$ to $j$ put $b=(k_(i j)+k_(j i))/2$, $J=k_(i j)-k_(j i)=2 b x$, $l=abs(z_j-z_i)$ and $[u,v]=im(overline(u)v)$. Stationarity gives zero divergence of $J$. Taking the inner product with $z$ gives
$ D=sum b l^2=1, quad W=sum J [z_i,z_j]=rho, quad S=11 sigma=4 sum b x at x <=11 rho^2. $
Orient nonzero currents positively. Following a positive arc until a vertex repeats and removing the minimum flow on the resulting cycle decomposes them into simple directed cycles of weights $j_C>0$. Each step removes at least one arc. We restate the geometry and trace construction of [5, DominanceLower and ElevenGap] to make the new certificate self-contained.

== Length, area and mass
On a cycle of length $n$ write $L=sum l$, $E=sum l^2$, $q=sum abs(z_i)^2$ on its vertices. For positive signed double area $A_C=sum [z_i,z_(i+1)]$ let
$ e=pi/n, quad h=arctan(E/(2 A_C)), quad a=frac(A_C,sin(2h))=E/(4 sin^2 h), quad
 m= ( (sin(h-e) sin(2e-h))/(sin e sin(2e)) )_+. $
We have
$ e<= h < pi/2, quad L >= 2 sin h sqrt(a pi/h), quad a<= q/(1+m). $ <geom>
Indeed, omit zero steps and give step $i$ duration $pi p_i$ with $p_i=l_i/L$. At the successive times $t_i$ interpolate $exp(-i t_i) z_i$ by solutions of $w''+w=0$ on each interval (here the imaginary unit in the exponential is denoted by $i$). Positive area ensures each duration lies in $(0,pi)$. The two endpoint values are opposite. Antiperiodic extension and Fourier series give $integral_0^pi (abs(w')^2-abs(w)^2) dif t >= 0$. On an interval of length $s$ with endpoints $u,v$ the integral equals
$ (abs(u)^2+abs(v)^2) cot s-frac(2 re(overline(u)v),sin s). $
Summing gives $sum l_i^2 cot(pi p_i)>=2 A_C$. Since $p cot(pi p)$ is concave (its second derivative has the sign of $pi p cot(pi p)-1$), Jensen with weights $p_i$ yields $2 A_C<= E cot(pi E/L^2)$. Thus $h>=pi E/L^2>=e$.

Use the unitary expansion $z_j=n^(-1/2) sum_(k=0)^(n-1)c_k exp(2 i k j e)$. Then
$ sum_k sin^2(k e-h) abs(c_k)^2=sin^2 h (q-a). $ <four>
This follows by expanding the squared differences with phase $2 h$, using $sum overline(z_j) z_(j+1)=q-E/2+i A_C$. In particular $q>=a$. Weighting $cos((2k-3)e)<=cos e$ by $abs(c_k)^2$ also gives
$ a[cos(2h-3e)-cos(3e)] <= q[cos e-cos(3e)]. $
Subtracting $a[cos e-cos(3e)]$ proves the remaining assertion in @geom.

== A family of edge supports
For $0<=epsilon<=5/8$ put $F(x)=at x-epsilon x$. At $x_0 in (0,1)$ let
$ l_0=2x_0 sqrt(frac(F'(x_0),beta)), quad U=frac(4F(x_0),l_0), quad V=2(x_0 F'(x_0)-F(x_0))/l_0^2. $
For $beta>0$, $0<x<1$ and $l>=0$,
$ 2 F(x)+beta l^2/(2 x) >= U l+ V l^2. $ <edge>
#pagebreak()
To verify @edge, view $frac(F(x),x)$ as a function of $F(x)$. Its second derivative has the sign of $F(2F'+x F'')-2x(F')^2$. Multiplication by $(1-x^2)^2/(2x)$ gives, for $t=x^2$,
$ [1-epsilon (1-t)^2] (at x)/x-(1-epsilon+2epsilon t)
 >=t(1/8-2t/15+2t^2/21)>0. $
The linear coefficient is $(1-epsilon)/3$ and that of degree $k>=2$ is $(1-8epsilon/((2k-1)(2k-3)))/(2k+1)$. The tangent inequality at $x_0$ is $4F(x)(beta/x-2V)>=U^2$, giving @edge by completing the square. By @geom the sum of the supports divided by $A_C$ is bounded below by
$ U sqrt(pi/h)/(sqrt(a) cos h)+2 V tan h. $ <area>

== Accounting for the skew part
On the orthogonal complement of constants put $A=B+K$ with $B=B^*>0$ and $K=-K^*$. Here and below $*$ denotes conjugate transpose. Positivity follows from connectivity. Let $a_j+i b_j$ denote the ten eigenvalues counted algebraically. Define
$ M=tr(K^* B^(-1) K), quad Delta=M-sum_j b_j^2/a_j. $
This is an auxiliary matrix functional. The dissipation of the jump process remains $sigma$. Related trace decompositions occur for diffusion models [9].

For incidence vectors $v_e=e_i-e_j$ and $w_e=e_i+e_j$, conservation gives $B=sum b v_e v_e^T$ and $K=-1/2 sum J v_e w_e^T$. In a cycle replace $w_e$ by $w_e-frac(2 bold(1)_C,n)$ since $sum_(e in C)v_e=0$. Give the edge copy in cycle $C$ traffic $b_(C e)=j_C/(2 x_e)$. Make a matrix $H$ with columns $sqrt(b_(C e)) v_e$, retaining the full traffic column for zero current. Then $H H^*=B$ and $K=H Z$, where row $(C,e)$ of $Z$ equals $-j_C (w_e-frac(2 bold(1)_C,n))^T/(2 sqrt(b_(C e)))$, with zero rows for zero current. The projection $H^* B^(-1) H$ gives
$ M<=norm(Z)_F^2=sum_C j_C(1-2/n) sum_(e in C) x_e. $
Take $epsilon=3/2(1/2-1/n)$ and $beta=12.2$. For all $3<=n<=11$ and $e<=h<=pi/2$ the interval check #raw("trace.py") finds a support from $x_0 in {0.32,0.33,dots,0.80}$ with
$ U sqrt((1+m)pi/h)+2 V sin h >16.046 cos h. $
The checker bisects the normalized $h$ interval until the entire interval passes for one support. The test includes the right endpoint without division by zero. Apply @edge and @area to every positive-area cycle. Nonpositive areas satisfy the same lower estimate because the costs are nonnegative. Zero-current edges retain their nonnegative Dirichlet contribution. Thus
$ S-1.5 M+12.2 D >= 16.046 W. $
Keeping the selected conjugate pair in the eigenvalue sum gives
$ Delta <= delta(rho)=2/3 (8 rho^2+12.2-16.046 rho). $ <budget>
The proof also works if that pair is repeated. We show next how the budget forces traffic across a cut even if $A$ is highly nonnormal.
#pagebreak()

= A tilted determinant test for slow directions

Assume for contradiction that $g>=gamma=0.999$ throughout the following argument, with $rho in [1.25,1.35]$ and $Y<=1$. Define $m_0(rho)=0.336-0.18(rho-1.25)$.

#key[*Lemma 2.* For every complex unit vector $f$ perpendicular to the constants,
$ c_f+0.899 l_f>m_0(rho), quad c_f=f^* B f, quad l_f=norm(K f). $ <floor>]

== Two diagonal normalizations
Use an upper triangular unitary Schur form of $A$ on the ten-dimensional space. Choose basis phases so that $f_j>=0$. Write $D_a=diag(a_j)$, $W_a=diag(a_j+b_j^2/a_j)$, and
$ P=D_a^(-1/2) B D_a^(-1/2), quad R=W_a^(1/2) re(A^(-1)) W_a^(1/2). $
Here $re$ of a matrix means its Hermitian part. Both matrices are positive definite with diagonal one. Since $re(A^(-1))=A^(-1) B (A^*)^(-1)$,
$ det P=det R, quad W_a^(1/2) R^(-1) W_a^(1/2)=B+K^* B^(-1) K. $
The inverse of a positive matrix with diagonal one has diagonal at least one by Cauchy–Schwarz. Taking traces gives $0<=gamma (tr R^(-1)-10)<=Delta$.

Take $1<t_ast<10$ such that $1/t_ast+81/(10-t_ast)>10+frac(delta(rho),gamma)$, and put $s=(10-t_ast)/9$. Then $lambda_max (R)<t_ast$ by applying the reciprocal mean inequality to the other nine eigenvalues. Moreover
$ det P >= D_0=t_ast s^9. $ <det>
For completeness, put $z=t_ast/s$, $h=(z-1-log z)/(z+1/z-2) in (0,1)$. For $0<x<=z$ the expression $log x +h(1/x-1)+(h-1)(x-1)$ is nonnegative. It vanishes at 1 and $z$. Its derivative times $x^2$ is a downward quadratic with roots at 1 and between 1 and $z$ by Rolle's theorem. Sum over the eigenvalues divided by $s$ and compare with the list $z,1,dots,1$ of equal sum and larger reciprocal sum. This is the determinant step of [5, DominanceLower].

== The ordered kernel
Let $p_j=f_j^2$, $x_j=sum_(k<j)p_k+p_j/2$, $G_(i j)=f_i f_j sgn(j-i)$, $v=G f$. Then $v_i=(1-2x_i)f_i$, $norm(v)^2=(1-sum p_i^3)/3$ by midpoint integration of $(1-2x)^2$. The diagonal of $G G^*$ equals $p_i(1-p_i)$ and its off-diagonal entries equal $f_i f_j (1-2 abs(x_i-x_j))$. Pairing indices and using $K_(i j)=B_(i j)$ for $i<j$ yields the identity of [5, ElevenGeneral]
$ c_f-2 re(v^* K f)=sum_i a_i p_i^2+tr(B G G^*). $ <ordered>
For example, for $i<j$ the pair contributes $4f_i f_j(x_j-x_i)re B_(i j)$ to $2 re(v^* K f)$. The diagonal of $K$ contributes only an imaginary scalar. The ordering is only that of a Schur basis, so repeated roots cause no change.
#pagebreak()
== Adding a rank-one term
Set $u=7/2$, $X=u^2 G G^*+u f f^*$. Our test uses $I+D_a^(1/2)X D_a^(1/2)/gamma$. Its determinant is at least $det(I+X)$ by exchanging factors and using $D_a>=gamma I$. Define $Pi_(plus.minus)=product_j (1 plus.minus u p_j)$ with corresponding signs and $Phi=(Pi_(+) +Pi_(-))/2$. We have
$ det(I+u G)=Phi, quad det(I+X)=Phi Pi_(+). $ <kernel>
Indeed each even principal minor of the unweighted sign matrix equals one, by Pfaffian expansion along its first row and induction. Odd minors vanish. This gives the first identity, also for zero weights. The symmetric part of $(I+u G)^(-1)$ is $(I+u^2 G G^*)^(-1)$, while $I+u G+u f f^*$ is upper triangular with diagonal $1+u p_i$. The determinant lemma for a rank-one update gives the second identity, since $det(I+u^2 G G^*)=Phi^2$.

Congruence by $P^(1/2)$, the arithmetic-geometric mean inequality and @ordered give
$ c_f + (2u)/((u+1)sqrt(3)) l_f
 >= (gamma u)/(u+1) [ sum p_i^2+10/u^2 ((D_0 Phi Pi_(+))^(1/10)-1) ]. $ <tilt>
Indeed the test trace after congruence is $10+frac(tr(B X),gamma)$. The coefficient of $l_f$ is below $0.899$.

== A rational reduction on the simplex
Use a closed interval $[l,r]$ of length $0.001$ from $1.25$ to $1.35$. Pick $t_ast$ as above using $delta(r)$, since $delta$ increases. With $a=0.1$, $H=1+u a$ choose
$ b=1+u^2/10 ((u+1)/(gamma u) m_0(l)-a), quad 1<b<=1.41, quad b^10<D_0 H^20/2. $
One may take the first $t_ast$ in increments of $10^(-4)$ above one satisfying the reciprocal-trace test. The last two inequalities and all scalar comparisons below are checked in #raw("tilt.py") with rationals and cross-checked in #raw("coefficients.py"). 
For $max_j p_j>=0.66$, use @ordered directly. Since $B>0$, $a_j>=gamma$ and $norm(v)<=1/sqrt(3)$,
#{set math.equation(numbering: none); $ c_f+2/sqrt(3) l_f >= gamma sum_j p_j^2. $}
Set $theta=u/(u+1)=7/9$. We have $0<theta<1$ and $2theta/sqrt(3)<0.899$. Multiplying the entire inequality by $theta$ and using $c_f,l_f>=0$ gives
#{set math.equation(numbering: none); $ c_f+0.899 l_f >= theta (c_f+2/sqrt(3) l_f) >= theta gamma (0.66)^2 =0.3384612>0.336>=m_0(rho). $}
This proves @floor in the large-weight branch. For $max_j p_j<0.66$ put $q=Pi_(-)/Pi_(+)$. Using $exp y >=1+y$ at the reference value $b$ of the tenth root in @tilt, the bracket there minus $(u+1)frac(m_0(l),gamma u)$, multiplied by $u^2$, strictly exceeds
$ sum_j F_0(p_j)+b log(1+q), quad
 F_0(p)=u^2(p-a)^2+2b [ log((1+u p)/H)-u(p-a)/H ]. $
We have $F_0(a)=F_0'(a)=0$ and $F_0''=2u^2(1-b/(1+u p)^2)$ increasing. Thus $F_0(p)>=0.22u^2(p-a)^2$ for $p>=a$. On $[0,a]$ a minimum is at an endpoint by the derivative signs, and $F_0(0)>0$ by the alternating upper sum of degree 11 for $log H$.

Only $q<0$ needs attention. One or three weights then exceed $1/u$. For one such weight the factor magnitude is below $2/5$ and the rest have product at most $exp(-2u(1-0.66))<1/10$. For three, each is at most $3/7$ with factor magnitude at most $1/5$. Hence $log(1+q)>-1/24$. The single contribution $0.22u^2(1/u-a)^2>1.41/24$ suffices. This proves Lemma 2.
#pagebreak()

= The cycle carrying the obstruction

For the rest of the exclusion take $beta=23$, $epsilon=0$ in @edge. Optimizing the left side over the bias gives
$ H(l)=2(ash y+y sqrt(1+y^2)), quad y=sqrt(beta)l/2. $
The optimizer is $y/sqrt(1+y^2)$ for $l>0$ and the limit at zero costs zero. At any reference length $l_0>0$ the lower support coefficients are
$ U=frac(4 ash y_0,l_0), quad V=2(y_0 sqrt(1+y_0^2)-ash y_0)/l_0^2, quad y_0=sqrt(beta)l_0/2. $
Minimize $frac(sum H(l),A_C)$ over positive-area simple cycles on the complete directed graph of the eleven state indices. The existence of such a cycle follows from $W>0$. The minimum $t$ and the directed costs $g_(i j)$ satisfy
$ t <= (S+beta D)/W <= 11 rho+beta/rho <=32.15=:t_max, quad
 g_(i j)=H(l)-t [z_i,z_j]. $
Indeed the first bound follows by summing over actual currents, and the last follows by convexity at the endpoints. Every directed cycle has nonnegative cost. With shortest distances to a fixed sink as potentials, $phi_i-phi_j<=g_(i j)$, including absent edges. On any minimizing cycle $I$ equality holds edge by edge. Normalize $sum_(i in I) phi_i=0$. The construction also allows coincident readings.

== Localization including nine-site cycles
Write $v^2=sum_(j in.not I) abs(z_j)^2=1-q$ and use the expansion from Section 3. Define
$ W_k=(sin^2((k-1)e))/(sin^2 e)+xi (sin(k e)sin((k-1)e))/(sin e), quad
 P_0=v^2+abs(c_0)^2+sum_(k=2)^(n-1) W_k abs(c_k)^2. $
The following table (finite decimals exact) gives the only possible lengths and
$ d P_0<=t-T, quad v<0.32, quad abs(c_1)>=c_min, quad max l_i<=L_max $ <local>
for the minimizing cycle. The bounds in the last two columns can be tightened on a subinterval in $t$.

#align(center)[#text(size:9.5pt,fill:accent)[Table 1. Certified parameters for the minimum cycle.]]
#align(center)[#table(columns:6,inset:(x:10pt,y:4pt),align:right,stroke:none,
fill:(x,y)=>if y==0 {rgb("#e0eeee")} else if calc.odd(y) {rgb("#f6f8fa")},
[$n$],[$T$],[$d$],[$xi$],[$c_min$],[$L_max$],
[6],[30.985],[11.960],[0.570],[0.944],[0.679],
[7],[30.844],[12.880],[−0.300],[0.925],[0.645],
[8],[31.308],[13.760],[−0.990],[0.883],[0.590],
[9],[31.845],[13.600],[−1.400],[0.860],[0.525])]

To justify the table first note the exact identity
$ P_0=1-a+a w, quad w=(sin^2(h-e))/(sin^2 e)+xi (sin h sin(h-e))/(sin e). $ <identity>
Indeed the sums weighted by $sin^2((k-1)e)$ and $sin(k e) sin((k-1)e)$ over all Fourier coefficients equal $(q-a)sin^2 e+a sin^2(h-e)$ and $a sin h sin(h-e)$, respectively. These follow by expanding the adjacent inner product. The zero frequency contributes weight one and the first frequency weight zero.
#pagebreak()
== Verifying the localization continuously
The code #raw("geometry.py") bisects $h$ on $[e,pi/2]$ for each $n=3,dots,11$. Write $a_0=1/(1+m)$ and $p=U sqrt(pi/h)$. Select one positive reference length per interval near $2 sin h sqrt(a_0 h/pi)$, fixed at the midpoint of a ball enclosure. The support holds at every such choice. Terminate an interval by any of the following tests.

+ If $p/sqrt(a_0)+2V sin h>t_max cos h$, @area rules it out.
+ For a tabulated $n$ and positive cosine put $G=p/(sqrt(a_0)cos h)$, $y=a_0-a>=0$. The right side of @area minus $T+d P_0$ is bounded below by $b_0+b_1 y+b_2 y^2$, with
  $ b_0=G+2 V tan h-T-d(1-a_0+a_0 w), quad b_1=G/(2 a_0)-d(1-w), quad b_2=(3G)/(8a_0^2). $
  This uses the degree-two Taylor lower bound for $(1-y/a_0)^(-1/2)$. Check $b_0,b_2>0$ and $4 b_0 b_2>((-b_1)_+)^2$.
+ In $e<h<3e$ put $D_0'=t_max cos h-2V sin h>0$, $a_min=(p/D_0')^2$. Necessarily $a>=a_min$ by @area. Discard if $a_min>1$. Otherwise, by @four with exterior mass added at frequency zero,
  $ abs(c_2)^2 >= y=1-frac(sin^2 h (1-a_min),min(sin^2(h-e),sin^2(3e-h))). $
  Indeed all frequencies other than 2 have circular distance from $h$ modulo $pi$ at least the smaller of $h-e$ and $3e-h$. Taking the second Fourier coefficient of the steps gives $L>=2sqrt(n) sin(2e) abs(c_2)$. If $y>0$ and
  $ (2U sqrt(n y) sin(2e))/a_0 +4V sin^2 h > 2t_max sin h cos h, $
  the cycle costs too much by direct division by $a$.

For the added mass at frequency zero in the last test, the right side of @four becomes $sin^2 h(1-a)$, while the zeroth-frequency term increases by $v^2 sin^2 h$. This justifies the use of the entire norm even when some sites outside the minimizing cycle have nonzero readings. The last test prevents a higher winding from passing on length estimates alone. In order $n=3,dots,11$, the numbers of terminal intervals for that test are $0,0,0,0,0,0,1,7,19$. All other intervals pass the first two tests.

For a box with $t<=t_1$, set $R_0=(t_1-T)/d$. For each row the checker verifies $R_0<0.32^2$ and $W_k>0$ for $k>=2$. The bounds for $c_min,L_max$ follow by verifying
$ c_min^2 < 1- frac(R_0,min(1,min_(k>=2) W_k)), quad
 L_max > 2/sqrt(n) (sin e+sqrt(R_0 sum_(k=2)^(n-1) frac(sin^2(k e),W_k))). $
The first inequality uses Parseval. The second uses weighted Cauchy–Schwarz for the residual steps and $abs(c_1)<=1$. The same checks apply to the local constants stored with each matrix family. This completes the proof of @local.
#pagebreak()

= Potentials and a mixed eigenvector test
Rotate the readings by a common phase so $c_1=c>0$. Index the minimizing cycle from zero and use $U,V$ at $l_0=frac(2 sin e,sqrt(n))$. Define
$ E_j=-i exp(-i(2j+1)e)(z_(j+1)-z_j), quad sum_j E_j=n l_0 c, $
$ M_j=V abs(E_j)^2+U/(2 L_max) (im E_j)^2-t[z_j,z_(j+1)]. $
The inequality $abs(E_j)-re E_j >= (im E_j)^2/(2 L_max)$ follows by factoring the difference of squares, including the zero case. Thus $g_(j,j+1)>=M_j+U re E_j$. Define
$ D_1=sum_j M_j+n l_0 U(c^2+c_min/(1+c_min)(1-c^2)) <=0. $ <residual>
Indeed the cycle costs sum to zero and $c-c^2>=c_min(1-c^2)/(1+c_min)$. The sum of the nonnegative edge remainders is at most $-D_1$.

Taking $a_j=(n-1-2j)/(2n)$, $tau=(n-1)/(2n)$ gives $phi_0=sum_j a_j g_(j,j+1)$ by telescoping. Consequently
$ phi_0<=sum_j a_j [M_j+U frac(re(c (E_j-l_0 c)),c)]-tau D_1=:Psi. $ <potential>
The quotient keeps a factor $c$ in the quadratic form and treats $1/c$ as an independent scalar in $[1,1/c_min]$. The subtracted constant sums to zero.

== Extending the cut to one exterior site
Let $mu=max_(j in.not I) abs(z_j)$ and let $o$ denote both an attaining site and its reading when the meaning is clear. Use $F=I$ or $F=I union {o}$ as specified by the box, and $O$ for its complement. In the latter case choose the point nearest zero in
$ [max_(j in I) (phi_j-g_(j o)), min_(j in I) (phi_j+g_(o j))]. $
The interval is nonempty by the original shortest-path potentials. Only differences inside $F$ need to remain feasible. For a crossing with positive current out of $o$, either $phi_o<=0$ or $phi_o=phi_j-g_(j o)$ for some $j$. Reindex that $j$ to zero. For any complex $theta$ with $abs(theta)<=1$,
$ phi_o<=Psi+t [z_0,o]-V abs(z_0-o)^2-U frac(re(overline(theta c)(z_0-o)),c) $ <extend>
in the second case. This follows by the edge support and projection onto $theta$. The original minimum cycle need not be enlarged to a cycle through $o$.

== Traffic from a spectral constraint
Put $kappa=abs(F)(11-abs(F))/11$ and $C=sum_(partial F)b>0$. For $f=(bold(1)_F-abs(F) bold(1)/11)/sqrt(kappa)$ we have $c_f=C/kappa$. Each side of $K f$ sums to zero and has absolute sum at most $sum_(partial F) b abs(x)/sqrt(kappa)$, by conservation. Each side therefore has squared norm at most half the square of that bound. With expectation using weights $b/C$, Lemma 2 yields
$ 1/C < bb(E) alpha(abs(x),rho), quad alpha(X,rho)=frac(1/kappa+0.899 X/sqrt(kappa),m_0(rho)). $ <traffic>
#pagebreak()
== Testing the eigenvalue equation on both sides
Use six real parameters $lambda,eta,p,q,s,j$ common to a box. Put
$ H_0=(p+i q)c_0+(s+i j)overline(c_2), quad
 y_a=cases((beta+i t)z_a-2H_0 quad & "if" a in F, (lambda+i(t+eta))z_a quad & "if" a in O). $
A cyclic shift of the indexing by $k$ followed by the phase correction $exp(-2i k e)$ multiplies $c_0$ and $overline(c_2)$ by that same phase. Thus the common shift $H_0$ is independent of the choice of initial site in all scalar products. Put $V_O=sum_(a in O) abs(z_a)^2$, $Z_F=sum_(a in F) z_a$. The eigenvalue equation gives
$ S+re(y^* A z)<=G_0=(11 rho^2+beta-t rho)-(beta-lambda+eta rho)V_O
 -2 re(overline(H_0)(1-i rho)Z_F). $ <upper>

Orient every crossing out of $F$ with signed bias $x$. For the unshifted part of $y$, subtract the zero sum $sum b x (beta_i abs(z_i)^2-beta_j abs(z_j)^2)$ over all edges, with $beta_i$ equal to $beta$ or $lambda$ according to its side. Interior edges contribute at least $J(phi_i-phi_j)$ because their terms are $b(4 x at x+beta l^2)-t J [z_i,z_j]$, using the cost in the current direction. Summing the potential terms over the interior gives $-sum_(partial F) J phi_i$ by conservation.

An exterior edge contributes at least
$ b(4x^2+lambda l^2-2 abs(x) abs(t+eta) l sqrt(V_O/2))>=0, $
since $abs([z_i,z_j])<=l abs(z_i+z_j)/2$. For a box $v in [v_0,v_1]$, $mu in [mu_0,mu_1]$ we require $mu_0=0$ on unextended cuts, $eta+T>0$ and $lambda>(t_max+eta)^2 (v_1^2-mu_0^2)/8$. These suffice by a square completion. Finally column balance gives
$ sum_(i in F) (A z)_i=sum_(partial F) b [(1-x)u-(1+x)w] $
for crossing readings $u$ inside and $w$ outside. This accounts for the common shift in $y$. To see the identity, use the zero column sums to change the coefficient of $z_i$ summed inside the cut from its total exit rate minus its internal inflows to its exterior inflow. The coefficient of an exterior $z_j$ is minus the inflow to $j$ from the cut. Combining all terms gives $C bb(E) L<=G_0$, where
$ L=& 4x at x+beta abs(u)^2+lambda abs(w)^2-[beta+lambda+x(beta-lambda)] re(overline(u) w) \
 &+[eta-(2t+eta)x][u,w]-2 re(overline(H_0)((1-x)u-(1+x)w))-2 x phi_u. $ <cross>
The box certificate proves two inequalities, with real $delta_0,delta_1$,
$ L+delta_0 x>0, quad L+delta_1 x>alpha(abs(x),rho)G_0. $ <goal>
Their average uses $bb(E)x=0$. If $G_0<0$ the first inequality contradicts the upper bound. If $G_0>=0$, the second contradicts it by @traffic. This handles signed and vanishing crossing currents, without assuming detailed balance or symmetry of any part of the network.
#pagebreak()

= How the matrix certificate covers all networks

We give the exact recipe for @goal. The data are rational dual coefficients, so verifying them requires no optimization. The universal variables are the cycle coefficients $c,c_2,dots,c_(n-1)$ and all $11-n$ exterior readings. The first entry is real and the others complex, giving 19 real coordinates. The zeroth coefficient is fixed by $sqrt(n)c_0=-sum_(j in.not I) z_j$. Homogenize constants by
$ cal(N)=v^2+sum_(k=0)^(n-1) abs(c_k)^2=1. $
Thus every squared norm or real or imaginary part of a product of linear forms gives a real symmetric matrix. For example the matrix for $im(overline(u)w)$ is the imaginary part of $(u^*w+(u^*w)^T)/2$ using complex row representations of $u,w$.

== Reductions for an individual crossing
Use an arbitrary crossing and denote $x=epsilon X$, $epsilon in {-1,1}$ and $0<=X<=1$. Map the exterior endpoint to the first exterior coordinate, and the added site, if any, to the second. The case $u in I$ uses index zero at that endpoint. If the crossing starts at the added site, use the two bounds in Section 6.1 (zero, or @extend with index zero at the maximizing vertex).

For negative current change the coordinates to $z'_j=overline(z_(-j))$ on $I$ and conjugate exterior readings. The potentials on the reversed cycle are $-phi_(-j)$ and the extended interval is the negative of the old one. The projected point nearest zero therefore changes sign. The coefficient $c$ stays real positive, $c_k$ is conjugated, and all moment constraints hold for the transformed readings. In both signs use the same upper bounds for the transformed potential multiplied by $-2 X$. In the remaining terms of @cross and @upper use
$ x=epsilon X, quad [u,w] arrow.r epsilon [u,w], quad
 H_0 arrow.r (p+i epsilon q)c_0+(s+i epsilon j)overline(c_2), quad
 1-i rho arrow.r 1-i epsilon rho. $
These are changes of variables in scalar products. They do not require a second eigenvector equation. The real parameters themselves remain common to all crossings.

== Certificate rows
Each row of #raw("matrices.json") consists of a header and a list of integers. The header gives
$ (n,v_0,v_1,mu_0,mu_1,t_0,t_1,"aug",r_0,c_min,L_max) $
with all except $n$, the augmentation flag and grid size $r_0$ in thousandths. For each length the checker partitions $[0,0.32] times [T,32.15]$ by the $v,t$ endpoints. For each resulting cell it covers $0<=mu<=v_"right"$ (the upper endpoint in $v$) by ranges contained in covering boxes. Since $mu<=v$, every possible triple is covered. Endpoints belong to closed intervals throughout.

The second list has denominator $10^8$. Its first eight numbers are $lambda,eta,p,q,s,j,delta_0,delta_1$. Subsequent blocks are ordered by crossing type (cycle only on ordinary cuts, then cycle, zero extension and projected extension on augmented cuts), sign $-1,+1$, first and second inequality in @goal, then increasing bias vertex.
#pagebreak()
== Reduction to vertices and verification
For each grid size $r_0$ take tangents at $j/r_0$ for $0<=j<=r_0$ to the convex polynomial
$ P_8(X)=4 sum_(k=1)^4 X^(2k)/(2k-1)<=4X at X quad (0<=X<1). $
Their maximum is a piecewise linear lower bound. Consecutive intersections, computed exactly, together with 0 and 1 give all vertices. For the true crossing formula with the cost replaced by this envelope and the actual potential held fixed, the difference between the two sides of either inequality in @goal is affine on each piece. It therefore suffices to prove positivity at each vertex. This argument permits different bounds for the potential at different vertices. The artificial endpoint 1 uses the finite envelope only.

Each vertex block gives nonnegative multipliers for the following nonpositive forms, in order, homogenized using $cal(N)$,
$ d P_0-(t-T), quad D_1, quad v^2-v_1^2, quad v_0^2-v^2, quad abs(w)^2-mu_1^2. $
On augmented cuts append
$ abs(w)^2-abs(o)^2, quad mu_0^2-abs(o)^2, quad abs(o)^2-mu_1^2. $
For projected extensions the next two numbers give the real and imaginary parts of $theta$ in @extend. Its modulus is verified below one. Replace the potential by its upper bound, then add the indicated linear combination of constraints to the difference. This gives a lower bound on the tested difference for all feasible readings. Each resulting matrix is affine separately in $t$ and the scalar $1/c$ from @potential and @extend. Test both endpoints of each interval, omitting duplicates when the dependence disappears. For the second inequality multiply the matrix by the positive affine function $m_0(rho)$. In every direction the result is concave in $rho$ because the only quadratic term is
$ -11(1/kappa+0.899X/sqrt(kappa)) rho^2 cal(N). $
Thus the two coherence endpoints suffice. This is why a single set of parameters for both endpoints is important.

#tag[Positivity.] The 47 rows give 14,316 real symmetric matrices after these reductions. The checker #raw("verify.py") encloses the coefficients of $det(X I+M)$ at 384-bit working precision for each matrix $M$. Every coefficient is strictly positive, so no root is nonnegative. Symmetry gives real eigenvalues and hence $M>0$. No interval containing zero is accepted as positive.

A second checker #raw("integer.py") scales each matrix by $2^60$ and encloses its entries within two units of a symmetric integer matrix. It subtracts twice the dimension from the diagonal to obtain a lower matrix in semidefinite order by the row-sum bound. With a positive leading pivot, form the Schur complement by rounding each quotient downward and subtracting the remaining dimension from the new diagonal. The entry error before this subtraction is less than one, so each step preserves a lower bound. Induction on the positive pivots proves the result independently of the characteristic polynomial test. Both checks share the formula construction and the initial ball arithmetic.

This proves @goal. The contradiction after @goal completes the eleven-state exclusion on the new interval. Above it the stronger existing high-coherence bound applies.
#pagebreak()

= An integer upper certificate at the same threshold

Table 2 specifies all positive off-diagonal rates on 22 sites. Complete the diagonal by zero row sums. The first eleven sites contain a driven cycle. Paths outside it couple several different points of that cycle. The large nearly symmetric rates facilitate fast exchange at low entropy cost.

#align(center)[#text(size:10pt)[#table(columns:9,inset:(x:6pt,y:4pt),align:right,stroke:none,
fill:(x,y)=>if y==0 {rgb("#e0eeee")} else if calc.odd(y) {rgb("#f6f8fa")},
[$i$–$j$],[$k_(i j)$],[$k_(j i)$],[$i$–$j$],[$k_(i j)$],[$k_(j i)$],[$i$–$j$],[$k_(i j)$],[$k_(j i)$],
[0–1],[41684],[12025],[5–17],[10375],[3540],[11–19],[84349],[71330],
[0–10],[11297],[40956],[6–7],[45454],[14913],[12–13],[32459],[37705],
[1–2],[41399],[11153],[6–21],[4557],[16989],[12–18],[25811],[33584],
[1–19],[8739],[9326],[7–8],[39991],[9450],[13–14],[883498],[883442],
[2–3],[38343],[8097],[8–9],[43243],[12702],[14–15],[883498],[883442],
[3–4],[40276],[10030],[9–10],[46662],[16065],[15–16],[883470],[883470],
[4–5],[54939],[24693],[9–15],[7285],[7341],[17–18],[18347],[11512],
[5–6],[37376],[19267],[10–18],[6075],[5137],[19–20],[54322],[41890],
[5–13],[15106],[9804],[11–12],[225259],[238278],[20–21],[28554],[16122])]]
#align(center)[#text(size:9.5pt,fill:accent)[Table 2. Each edge appears once. Unlisted pairs have zero rates in both directions.]]

The proof uses #raw("witness.py") and #raw("net22.json") with integer and rational arithmetic. It verifies connectivity, bidirectional support and all column sums, hence irreducibility and uniform stationarity. For edge rates $a,b$ put $x=abs(a-b)/(a+b)$. Enclose $abs(log(a/b))=2 at x$ by summing twice the first 33 terms through degree 65 and bounding the remaining tail by $2x^67/(67(1-x^2))$.

Newton's identities on traces of the first 22 powers give the monic characteristic polynomial. Divide out the simple zero root and call the result $P(X)=sum_(k=0)^21 p_k X^k$. The data give 21 Gaussian integers $z$. Put $D=10^6$ and $d=1000$. The coefficients of $D^21 P((z+X)/D)$ are
$ A_j=sum_(k=j)^21 binom(k,j) p_k D^(21-k) z^(k-j). $
For every center the checker verifies
$ d max(abs(re A_1),abs(im A_1)) > sum_(j!=1) d^j (abs(re A_j)+abs(im A_j)). $
Rouché's theorem gives one root counted with multiplicity in the disk of center $z/D$ and radius $d/D$. These disks are pairwise disjoint and avoid zero. They therefore exhaust the nonzero spectrum. The selected centers are $-12620.993016 plus.minus 15779.014742 i$. Every other decay exceeds $12623.370$. Rational endpoint comparisons give
$ 1.25021957<rho<1.25021993, quad 0.99910521<Y<0.99910564, $
$ 1.00018825 < r_"next"/r < 1.00018858. $
This proves strict dominance and completes Theorem 1. The integer rates arose from optimizing rates of a cycle with extra paths under determinant constraints, rounding and restoring balance on a spanning tree. Every inequality above refers to the integer network alone.
#pagebreak()
= Implications, limitations and reproducibility

For thresholds $a$ the minima are nondecreasing in $a$. The inequalities below give the present information at two thresholds. The strict column lists attainable sizes. The weak column gives necessary sizes, hence also lower bounds in the strict case.

#align(center)[#table(columns:4,align:(left,center,center,left),stroke:none,inset:(x:9pt,y:5pt),
fill:(x,y)=>if y==0 {rgb("#e0eeee")} else if calc.odd(y) {rgb("#f6f8fa")},
[Threshold],[Weak minimum],[Strict example],[Input],
[$1$],[$>=11$],[19],[Chapter 02 of [5]],
[$5/4$],[$>=12$],[22],[Theorem 1 and [5]])]
The 19-state example has $rho$ near $1.000132$. It cannot supply the upper bound in the second row. Conversely, the second row does not raise the lower bound in the first. A 90-start search on 18 sites with perturbed cycle networks and determinant constraints returned a best numerical score of about 1.01718 at $rho$ near one. There is no exclusion on the basis of this search.

The determinant argument puts a lower bound on the combination of reversible energy and directed transport for *every* cut vector. The mode equation then limits how cheaply this transport can occur when the cycle concentrates the mode. Keeping the exterior readings and the conjugate second harmonic makes the two estimates compatible. Neither estimate alone asserts that a cheap mode has to lead or that a competing mode has to be real.

The obstruction is quantitative, but the spectral slack $0.001$ has no optimality claim. Decreasing $rho$ below $1.25$ increases $11 rho+23/rho$ locally. The localization and matrices were checked only up to $t=32.15$. Extrapolating them toward one would discard admissible cycles. Any eleven-state violation at threshold one must lie in $[1,1.25)$, and by [5, ElevenState] must have at least two distinct nonzero mode magnitudes. States 12 through 18 are also unresolved at threshold one.

== Replaying the result
Run #raw("python -B replay.py") from the supplement. The scripts for the lower bound use Python with #raw("python-flint 0.9.0") for rigorous real and complex ball arithmetic. Rational determinant and upper-witness checks use only the standard library. The alternate integer elimination and diagnostic tests have separate logs. The diagnostic projection tests compare complex scalar computations against the matrices, and are excluded from the proof. The verifier rejects a missing box, implausible localization constants, a zero matrix, a damaged rate and incorrectly placed conjugate disks.

Candidate coefficients were found by solving convex problems with successively added inequalities from negative eigendirections. No numerical solver output is trusted as a sign test. The numerical inputs to the lower proof are the elementary inequalities and the finite data in Section 7. The code does not formally verify the mathematical reductions. The older ten-state exclusion and the higher-coherence theorem remain cited inputs. No experimental data or assumptions about observability are required.
#pagebreak()

#heading(numbering:none)[References and provenance]
#let ref(n,url,label,body)=block(above:.82em,below:.82em)[#grid(columns:(1.6em,1fr),[#text(fill:accent)[#n.]], [#body #link(url)[#label]])]
#ref(1,"https://doi.org/10.1103/PhysRevE.106.014106","Phys. Rev. E 106, 014106 (2022).")[L. Oberreiter, U. Seifert and A. C. Barato. Universal minimal cost of coherent biochemical oscillations.]
#ref(2,"https://arxiv.org/abs/2609.34352","arXiv:2609.34352.")[N. Shiraishi. Second largest eigenvalue does not bound stationary entropy production. The rare-layer construction concerns the unrestricted stationary law.]
#ref(3,"https://doi.org/10.5281/zenodo.21461547","Zenodo 21461547.")[S. K. Jason. Current-weighted localization and dynamic spectral spacing in a certified counterexample to the dissipation–coherence conjecture. See the edge list in Appendix A.]
#ref(4,"https://doi.org/10.5281/zenodo.25101246","Zenodo 25101246.")[T. Newton. Spectral counterexamples to dissipation–coherence bounds in uniform-stationary Markov networks. Theorem 1 gives a two-ring infimum and a uniform 32-state example. Proposition 4 formulates the state-count question.]
#ref(5,base,"Chapter 02, fixed revision.")[Theory Records, version 1.1.0. Optimal normalized entropy production at fixed coherence in finite Markov networks. Repository record, commit #raw("583dacc6e8848dacb10fdeb5f1a47c3d7dd364b9").]
#ref(6,"https://arxiv.org/pdf/2611.38858#page=6","arXiv:2611.38858, p. 6.")[H. Ma, W. Zhang and J. Gu. Inferring entropy production from correlation asymmetry. The backward observable equation uses the transpose of their probability generator.]
#ref(7,"https://worldresearchstate.com/research/papers/WRS-P009253/v/1/","WRS-P009253-v1.")[Z. He. Entropy cost of planar Markov readouts, cycle mixtures and spectral rigidity. See Sections 2–5 on exact cycle pricing and fixed eigenmode data.]
#ref(8,"https://hexagonmath.org/pdf/2612.01799v1","Hexagon 2612.01799v1.")[D. Goel. One real signal reveals the sharp thermodynamic cost of stochastic clocks. Uses bounded scalar observations and temporal correlations.]
#ref(9,"https://arxiv.org/abs/2606.07263","arXiv:2606.07263.")[R. Nagayama, A. Kolchinsky and S. Ito. Oscillatory-nonnormal decomposition of dissipation in Ornstein–Uhlenbeck processes.]

#heading(level:2,numbering:none)[Inputs from the fixed record]
The exact arbitrary-mode formula is reported in #link(base+"/07_Coherence")[07_Coherence]. The state-count inputs are #link(base+"/08_Dominance")[08_Dominance], #link(base+"/核验/TenState")[TenState] and #link(base+"/核验/ElevenState")[ElevenState]. The geometry, potential method, ordered trace identity and previous $1.29$ exclusion can be located in #link(base+"/核验/DominanceLower")[DominanceLower], #link(base+"/核验/ElevenGeneral")[ElevenGeneral] and #link(base+"/核验/ElevenGap")[ElevenGap]. The tilted determinant test, mixed cut multipliers, continuous certificate on $[1.25,1.35]$ and 22-state rates are the results presented here. These comparisons do not establish priority.

#v(5pt)
#text(size:9.5pt,fill:accent)[AI-assisted research manuscript. No author attribution or peer-review status is asserted. All external materials retain their original rights.]
