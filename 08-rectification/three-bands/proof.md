# Three temperature bands suffice for a sharp topology factor of three

## Theorem

Fix a finite nonempty library of positive conductivities, constant on three common temperature intervals. A rod of material $m$ and multiplier $w>0$ from node $i$ to node $j$ carries the signed pair

$$
 w\big(K_m(u_j)-K_m(u_i),\ K_m(v_i)-K_m(v_j)\big),
 \qquad K_m(x)=\int_0^x k_m(s)\,ds.
$$

The two entries correspond to exchanged terminal temperatures. Each satisfies Kirchhoff balance at internal vertices. Write $\mathcal R=\max(f,r)/\min(f,r)$ for the ratio of the positive terminal currents, $S$ for its two-terminal series-parallel optimum and $G$ for its supremum over finite networks. The two classes use the same library. Parallel rods are allowed.

Then

$$
\boxed{\displaystyle C_3=\sup_{\text{libraries}}\frac{G}{S}=3.}
$$

For every $\varepsilon>0$, three materials on three **unit** intervals admit a finite network with $1\le S<1+\varepsilon$ and $3-\varepsilon<\mathcal R/S<3$. The construction separates the two flow distributions through repeated small differences in branching fractions.

## Upper bound and denominator

We use two established results of *DiodeBounds*, Theorem 1 and its series comparison argument. The first gives $\mathcal R\le3S$ for any three-band table and every finite wiring. Its proof follows a maximizing series path and stacks at most three secant certificates. The second says that a decreasing path $v_*(x)$ between the two terminal states bounds every series-parallel ratio by $s>0$ if $K_m(x)+sK_m(v_*(x))$ is nonincreasing for all labels. Both arguments are included in the Lean dependency chain.

Let $0<a<1/10$, $t=1+a$, and leave $z>0$ free until the network has been specified. Take the rows

$$
 A=(t,z,1),\qquad B=(1,z,t),\qquad C=(z,1,z).
$$

The reflected path $v_*(x)=3-x$ gives $S\le t$ since $k_m(x)\le t k_m(3-x)$ almost everywhere. In fact, for $0<z\le1$,

$$
 S=\frac{2t+z}{2+z}.
$$

Here is a direct check independent of the estimate $S\le t$. Denote the displayed fraction by $s$. On $[0,3/2]$ define $v_*$ by keeping $K_A(x)+sK_A(v_*(x))$ constant from $(0,3)$. The midpoint is $(3/2,3/2)$ by the choice of $s$. Reflect this half in that point to complete the path. The first half visits band pairs $(0,2),(0,1),(1,1)$ in zero-based notation, since $v_*=2$ at $x=s/t<1$. In each cell $A$ maximizes $k_m(x)/k_m(v_*)$, with values $t,t/z,1$. The second half has the reflected property for $B$. Thus the comparison applies, while two rods $A,B$ meeting at the midpoint, each with $w=1/(1+z/2)$, carry $(s,1)$. In the formal proof the formula follows separately from the optimal path identities.

## Realizing the tree

Write $O=(0,3)$, $H=(3,0)$, $M=(1+a,2)$ and $J=(1,1)$ in $(u,v)$ coordinates. For a directed link having positive primitive drops $x_m,y_m$, call $x_m/y_m$ its rate. If two rates strictly bracket a target $f/r$ with $f,r>0$, split $r$ into two positive shares with weighted mean rate $f/r$ and divide each share by its corresponding $y_m$. This gives two positive parallel multipliers shared by the two experiments.

Start at $O$ with currents $(1,1)$. At any node carrying $(f,r)$ maintain the state

$$
 P=(1-bf,\,2+br),\qquad b>0,\quad bf,br\le1 .
$$

The root has $b=1$. Choose $p+q=1$ with $0<q<p<tq$, for example $p=(t+1)/(t+3)$ and $q=2/(t+3)$. Send $(pf,qr)$ to one child and $(qf,pr)$ to the other. Give each child its own sufficiently small positive scale $c$. For a child with shares $(i,j)$ the two rates on the edge from its parent are

$$
 \frac1t\frac fr\frac{b-ci}{b-cj},\qquad
 t\frac fr\frac{b-ci}{b-cj}
$$

using $B,A$. As $c\downarrow0$ their limits strictly bracket $(i/j)(f/r)$. Shrinking $c$ also keeps both drops positive. This verifies each finite generation.

At depth $n$, send leaves with $f<r$ to $M$ and all others to $H$ via $J$. Let $(F,R)$ sum the flows sent to $M$. The two child contributions to $\sqrt{fr}$ add to $2\sqrt{pq}\sqrt{fr}$, whence

$$
 F+(1-R)=\sum_{\text{leaves}}\min(f,r)
 \le\sum_{\text{leaves}}\sqrt{fr}=(2\sqrt{pq})^n .
$$

Since $p\ne q$, take finite $n$ making this less than $a$. In particular $F<a$ and $R>1-a$.

## Exits and closure

Put $x=bf$, $y=br$ at a leaf and $d=f/r=x/y$. The following pairs of rates are in increasing order for sufficiently small $z>0$.

| Link | Materials | Lower rate | Upper rate | Target |
|---|---|---|---|---|
| $P\to M$ | $B,A$ | $(x+za)/(ty)$ | $(tx+za)/y$ | $d<1$ |
| $P\to J$ | $B,A$ | $x/(ty+z)$ | $tx/(y+z)$ | $d\ge1$ |
| $J\to H$ | $A,C$ | $(1+z)/t$ | $(1+z)/z$ | $d\ge1$ |
| $O\to M$ | $B,C$ | $(1+za)/t$ | $(z+a)/z$ | $(D-F)/a$ |

Here $D=(1-2a)(R+a)$. Supply $(D-F,a)$ on the last link, which is possible since $D-F>1-3a>a$. In every row the inequalities are strict as $z$ approaches zero, as seen by cross multiplication. There are only finitely many links. Choose **one** sufficiently small positive $z\le1$ for the entire library. No zero conductivity is used.

Reflect this whole half-network by $(u,v)\mapsto(3-u,3-v)$, reverse each arrow and exchange $A,B$ while fixing $C$. Both primitive drops are preserved. Connect $M$ to its image $(2-a,1)$ with one rod of $C$ and multiplier $R+a$. Its currents are $(D,R+a)$, exactly the total supplied at $M$. All other internal balances follow from the splits, the series links and the reflection. Each tree is finite and connected to its own terminal. Its leaves are attached to the middle junction or the opposite terminal.

The two copies of the bypass current and the middle current give

$$
 f_* =2(1-F)+D,\qquad r_* =2(1-R)+R+a .
$$

Consequently $3-4a<f_*<3$, $1<r_*<1+2a$ and $f_*>r_*$. Thus

$$
 3-16a < \frac{3-4a}{(1+2a)(1+a)}
 < \frac{\mathcal R}{S}<3.
$$

Taking $a=\min(\varepsilon/32,1/20)$ proves the theorem. The finite depth is chosen after $a$, and $z$ after the depth and node scales. No limit of infinite networks is required.

## Scope and related work

This is a supremum over libraries and finite networks, with unrestricted positive rod multipliers. The construction allows unbounded material contrast and growing size. It establishes no attainment at a single table, manufacturing guarantee, fixed-contrast optimum or result for higher odd band counts.

* *How much can network topology improve thermal rectification?*, DiodeBounds, Sections 1–5 and the three-band family in the base manuscript. The same-table comparison, universal upper bound and earlier factor-two family are inputs to this work. The new lower construction uses the binary splitting estimate and the four exit links above.
* C. Lv, [Geometry-independent limits of passive thermal rectification](https://doi.org/10.21203/rs.3.rs-11058050/v1), Research Square v1, [original text](https://assets-eu.researchsquare.com/files/rs-11058050/v1_covered_261361c7-f881-49a0-9318-87ccbbf59bbb.pdf). See Theorems 3.1 and 4.1, Section 5 and Appendix C for the envelope, a bilayer criterion, material diversity and the two-temperature test.
* T.-M. Shih et al., [Maximal rectification ratios for idealized bi-segment thermal rectifiers](https://pmc.ncbi.nlm.nih.gov/articles/PMC4523837/), *Scientific Reports* **5**, 12677 (2015), Eq. (25). The factor three there concerns the rectification ratio of a bi-segment device with linear conductivity laws. Here the quantity is the gain over the entire series-parallel class for each library.
