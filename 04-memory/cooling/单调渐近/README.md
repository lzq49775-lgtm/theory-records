# 双浴单调冷却的极限损失、最优时刻与最终唯一性

若两只热浴都从 1 降到 0，且归一化冷却速率不超过 $P$，则有限制备时间内最优反超的极限为 $3-2\sqrt2$。本节确定接近这个上限的代价，并证明对**充分大的有限 $P$**，最优谱、两条浴温曲线及观测时刻唯一。唯一性采用固定温差正方向、合并同速率且删除零权重的约定。证明没有给出唯一性开始成立的显式预算阈值。

## 1　模型、结果和符号

以制备时长为时间单位，用 $s$ 表示从共同松弛起点向过去回溯的时间，$t>0$ 表示向未来的观测延迟。两浴温度绝对连续，在回溯坐标下均从 0 升到 1，导数几乎处处在 $[0,P]$。温差 $h$ 为 A 浴减 B 浴。两份样品的各对应模态以相同状态开始制备，速率为 $\lambda>0$，在汇合时的模态温差为

$$
 Z_\lambda=\lambda\int_0^1 h(s)e^{-\lambda s}\,ds .
$$

正权有限谱的平均温差为 $\Delta(t)=\sum_i p_i Z_{\lambda_i}e^{-\lambda_i t}$，$\sum_i p_i=1$。在全正速率域联合选择制备、谱和 $t$，记 $\min\{\Delta(0),-\Delta(t)\}$ 的最大值为 $M(P)$。以下仅需 $P\ge 2$。

**证明的起点。** 使用主文的有限维归约。每个正的全局最优解有两个速率 $a<b$。A 浴导数在 $[0,q/P]$、$[1-(1-q)/P,1]$ 为 $P$，B 浴导数在 $[w,w+1/P]$ 为 $P$，其余为零。这里

$$
 0<q<1,\qquad q/P\le w\le 1-(2-q)/P,\qquad \rho=1-q.
$$

$w$ 指 B 浴满速段的回溯起点。两浴温差在这个段内的过零时刻是 $w+q/P$。下文 $A,B$ 单独作为量时分别指慢、快模态的正幅度。记

$$
 A=-Z_a>0,\quad B=Z_b>0,\quad x=e^{-at},\quad y=e^{-bt},\quad
 F(h)=\int_0^1 e^{-h\xi}\,d\xi=\frac{1-e^{-h}}{h},\quad F(0)=1 .
$$

分部积分或直接对三段导数作指数加权，得到

$$
 Z_\lambda=q F(\lambda q/P)+\rho e^{-\lambda}F(-\lambda\rho/P)
                  - e^{-\lambda w}F(\lambda/P).
 \tag{1}
$$

两侧温差在权重 $p_a=B(1+y)/[A(1+x)+B(1+y)]$ 处平衡，最优值是下式 $H$ 的最大值。为便于比较，等价地最小化倒数

$$
 \frac1H=\frac{(1+x)/B+(1+y)/A}{x-y}
   =\frac2B+\frac1A+\left(\frac1B+\frac1A\right)
      \frac{1-x+2y}{x-y}.
 \tag{2}
$$

定义下列无量纲量，所有对数均为自然对数。

$$
\begin{gathered}
 r=\sqrt2-1,\qquad q_0=1-r,\qquad K=\frac1{r\sqrt{q_0}},\\
 c=-\log r+r\log 2,\qquad d=c-\log q_0,\qquad
 N=\sqrt P,\quad L=\log N,\quad z=b/N,\quad u=bw,\quad v=bt.
\end{gathered}
$$

**定理。** 当 $P\to\infty$ 时，

$$
 \boxed{\quad N\left(\frac1{M(P)}-\frac1{r^2}\right)
  =K\left[2L+2+c-\frac{d^2}{4L}+O(L^{-2})\right].\quad}
 \tag{3}
$$

等价地，$r^2-M(P)$ 为右侧乘以 $r^4/N$，其括号内余项阶不变。每个最优点都满足

$$
\begin{aligned}
 q &=q_0-\frac{r(3q_0-1)}{2\sqrt{q_0}}\frac L N+O(N^{-1}),
 &p_a&\longrightarrow r,\\
 a &=L+\tfrac12\log q_0+O(1/L),
 & b/N&=K[L+c/2]+O(1/L),\\
 bw&=L+\log K+O(1/L),
 &bt&=L+\log(2K)+O(1/L).
\end{aligned}\tag{4}
$$

故 $w,t\sim1/(K\sqrt P)$，且 $b(t-w)\to\log2$。使用温差过零时刻代替 $w$，此极限仍成立，因为 $bq/P=O(L/N)$。因此两者首阶相同，观测延迟在更细的时间尺度上较长。进一步，充分大的 $P$ 只有一个最优点。第 5 节给出比式 (3) 更精确的一元近似及误差展开。

## 2　首阶展开和全部最优点的定位

写 $\varepsilon=L/N$，$\alpha=\rho-A$，$\beta=q-B$。由于 $-\rho\le h\le q$ 且制备时长有限，$\alpha,\beta>0$。从式 (2) 减去 $D(q)=2/q+1/\rho$，有非负项分解

$$
 \frac1H-D(q)=\frac{2\beta}{qB}+\frac{\alpha}{\rho A}
              +\left(\frac1B+\frac1A\right)\frac{1-x+2y}{x-y}.
 \tag{5}
$$

$D$ 在 $(0,1)$ 上严格凸，最小点为 $q_0$，最小值 $D(q_0)=1/r^2$。因而任何有限方案严格小于 $r^2$。

先考虑以下范围，以 $\asymp$ 表示比值落在固定正上下界之间。

$$
 q\text{ 位于 }(0,1)\text{ 的固定紧子区间},\quad
 a,z,u,v\asymp L,\qquad e^{-a},e^{-u},e^{-v}=O(\varepsilon).
 \tag{6}
$$

这里 $aw=au/(Nz)$，$at=av/(Nz)$，$b/P=z/N$ 均为 $O(\varepsilon)$，$a/P=O(\varepsilon^2)$。由式 (1) 和 $F(h)=1-h/2+O(h^2)$，

$$
 \alpha=aw+\rho e^{-a}+O(\varepsilon^2),\qquad
 \beta=q^2 b/(2P)+e^{-u}+O(\varepsilon^2).
 \tag{7}
$$

同时 $1-x=at+O(\varepsilon^2)$，$y=e^{-v}$。于是

$$
\begin{aligned}
 \mathcal F&=N(1/H-1/r^2)=N[D(q)-D(q_0)]+G(q,a,z,u,v)+O(L^2/N),\\
 G&=z+\frac{a}{z}\bigg(\frac{u}{\rho^2}+\frac{v}{q\rho}\bigg)
       +\frac{e^{L-a}}{\rho}+\frac{2e^{L-u}}{q^2}
       +\frac{2e^{L-v}}{q\rho}.
\end{aligned}\tag{8}
$$

**余项的导数。** 式 (8) 对五个坐标的一阶、二阶偏导也有同阶的绝对余项界。具体地，在式 (6) 内，$aw,at,b/P,e^{-a},e^{-u},e^{-v}$ 连同任意至二阶的偏导均为 $O(\varepsilon)$，$a/P$ 的对应界为 $O(\varepsilon^2)$。若某项是这些小量的二阶及以上余项，写作小量的两两乘积乘光滑有界系数，其前两阶偏导仍为 $O(\varepsilon^2)$。分母 $A,B,x-y,q,\rho$ 一致远离零。快模态远端项 $\rho e^{-Nz}F(-\rho z/N)$ 连同前两阶偏导至多为常数乘 $(1+N^2)e^{-Nz}$，可纳入同一界。由此可直接对式 (1)、(5) 作带导数的展开。

取 $q=q_0,\ a=u=v=L,\ z=K L$。对充分大的 $P$，窗口间距严格为正，$A,B>0$。式 (8) 给出最小值 $\mathcal F_{\min}\le 2KL+O(1)$。现在仅用这个上界，证明每个全局最优点都满足式 (6)。

由式 (5) 以及 $D$ 的严格凸性，$q=q_0+O(\sqrt\varepsilon)$，同时 $\alpha,\beta,1-x,y=O(\varepsilon)$。在 $[0,w]$ 上 $h\ge0$，全程 $h\ge-\rho$，故

$$
 A\le \rho(e^{-aw}-e^{-a}).
$$

于是 $aw,at,e^{-a},e^{-v}=O(\varepsilon)$。再由 $h\le\min(q,Ps)$ 得 $B\le qF(qb/P)$。函数 $1-F$ 从零严格递增，原点导数 $1/2$，故 $b/P=O(\varepsilon)$。温差过零后非正，给出 $B\le q(1-e^{-u-qb/P})$，从而 $e^{-u}=O(\varepsilon)$。因此 $a,u,v\ge L-\log L-O(1)$，$z=O(L)$。结合 $au,av=O(Lz)$，可知 $z$ 也有正倍数的 $L$ 作下界，且 $a,u,v=O(L)$。已得到式 (6)。

对 $a/L,z/L,u/L,v/L$ 的任一极限点 $(a_1,z_1,u_1,v_1)$，都有 $a_1,u_1,v_1\ge1$，$z_1>0$。利用式 (8) 的非负项和候选上界，

$$
 2K\ge z_1+\frac{a_1}{z_1}\left(\frac{u_1}{r^2}
                  +\frac{v_1}{q_0r}\right)\ge z_1+\frac{K^2}{z_1}\ge 2K.
$$

只有 $z_1=K$ 且 $a_1=u_1=v_1=1$ 才可能相等。这对所有全局最优点成立。

## 3　驻点精化和充分大预算下的唯一性

最优点已在可行域内部，因为 $w\sim1/(K N)$，$q/P=O(N^{-2})$，其他严格约束也满足。五个坐标可独立变化并重算平衡权重。记 $\eta=L^2/N$。由带导数的式 (8) 得

$$
 \begin{aligned}
 0 &= ND'(q)+G_q+O(\eta),\\
 \frac{e^{L-a}}{\rho}&=\frac1z\left(\frac u{\rho^2}+\frac v{q\rho}\right)+O(\eta),\\
 \frac{2e^{L-u}}{q^2}&=\frac a{z\rho^2}+O(\eta),\qquad
 \frac{2e^{L-v}}{q\rho}=\frac a{zq\rho}+O(\eta),\\
 z^2&=a\left(\frac u{\rho^2}+\frac v{q\rho}\right)[1+O(\eta)] .
 \end{aligned}
 \tag{9}
$$

首先 $G_q=O(L)$，故 $q-q_0=O(L/N)$。代入后三行的首阶极限，利用 $q_0^2=2r^2$ 可得

$$
 a=L+\tfrac12\log q_0+o(1),\quad u=L+\log K+o(1),
 \quad v=L+\log(2K)+o(1),\quad z=K[L+c/2]+o(1).
$$

用这些有界偏移量再次代回式 (9)，前三个对数的误差成为 $O(1/L)$，再由最后一行得同阶的 $z$ 误差。记 $K(q)=1/[(1-q)\sqrt q]$，则 $K(q_0)=K$，$G_q=2K'(q_0)L+O(1)$。由于 $D''(q_0)=2/(q_0 r^3)$，

$$
 q-q_0=-\frac{2K'(q_0)}{D''(q_0)}\frac L N+O(1/N)
       =-\frac{r(3q_0-1)}{2\sqrt{q_0}}\frac L N+O(1/N).
$$

式 (2) 前的权重公式给出 $p_a\to q_0/(2r+q_0)=r$，完成式 (4)。

**唯一性。** 取中心为式 (4) 的四个主项 $a,z,u,v$ 及 $q_0$ 的长方体。四个速率和时间坐标的半径取 1，$q$ 半径取 $L^{-1}$。所有最优点最终都在其内部，整个长方体对充分大的 $L$ 都可行。在坐标顺序 $(q,a,z,u,v)$ 下，令 $S=\operatorname{diag}(N^{-1/2},1,\sqrt L,1,1)$。在长方体内考察 $S(\nabla^2\mathcal F)S$。

- $q,q$ 元为 $D''(q)+O(L/N)$，$z,z$ 元为 $2La(u/\rho^2+v/(q\rho))/z^3+O(L\eta)$，分别一致趋于 $D''(q_0)>0$ 和 $2/K>0$。
- 其余三个对角元是式 (8) 对应的正指数项加 $O(\eta)$，在该长方体上一致有正下界。
- 不含 $q$ 的非对角元，含 $z$ 时为 $O(L^{-1/2})$，其余为 $O(1/L)$。含 $q$ 的非对角元为 $O(\sqrt{L/N})$。这些估计直接来自式 (8) 的混合二阶导数，缩放后的总余项为 $O(L\eta)$，亦趋于零。

所以该对称矩阵最终正定，最小特征值有固定正下界。长方体凸，$\mathcal F$ 在其中严格凸，且已包含所有全局最优点。这证明五个参数唯一。权重由式 (2) 前的公式唯一确定，导数曲线除零测集外唯一，积分后的两条浴温曲线在每一点都唯一。

## 4　把所有对数修正放入一个标量方程

固定 $q=q_0$，写其余四个坐标为 $X=(a,z,u,v)$，$G_0(X)=G(q_0,X)$。定义

$$
 U=L+\tfrac12\log q_0,\qquad V=L+\log K+r\log2,\qquad V-U=d.
$$

选择下列方程中趋于零的实根 $\delta$。

$$
 e^{2\delta}(U-\delta)=V+\delta,\qquad R=K e^\delta .
 \tag{10}
$$

除以 $L$ 后，以 $1/L$ 为参数，极限方程 $e^{2\delta}=1$ 在 $\delta=0$ 的导数为 2，因此此局部根唯一且解析，$\delta=d/(2L)+O(L^{-2})$。对应点为

$$
 \widehat a=U-\delta,\qquad \widehat z=R\widehat a,\qquad
 \widehat u=L+\log R,\qquad \widehat v=L+\log(2R).
$$

在式 (9) 后三行去除余项，取 $q=q_0$，可直接核实 $\nabla G_0(\widehat X)=0$，其中 $R=\widehat z/\widehat a$。该点属于上节长方体的四维截面。记

$$
 S_L=G_0(\widehat X)=2R(U-\delta)+R+\frac{K^2}{R}
  =K\left[2\sqrt{(U-\delta)(V+\delta)}+2\cosh\delta\right].
 \tag{11}
$$

若 $X_*$ 为真实最优点的四维部分，则式 (8)、(9) 与 $q-q_0=O(L/N)$ 推出 $\|\nabla G_0(X_*)\|=O(\eta)$。上节正定性证明对 $G_0$ 的四维 Hessian 同样适用，去掉缩放后其最小特征值至少为常数乘 $1/L$。沿连接 $\widehat X$ 和 $X_*$ 的线段积分，得到

$$
 \|X_*-\widehat X\|=O(L\eta),\qquad
 0\le G_0(X_*)-S_L\le
 \nabla G_0(X_*)\cdot(X_*-\widehat X)=O(L\eta^2).
 \tag{12}
$$

所以 $\mathcal F_{\min}=S_L+O(L^2/N)$。这已同时控制任意固定阶的 $1/L$ 误差。利用 $U+V=2L+c$ 以及 $(V+\delta)-(U-\delta)=d+2\delta$ 展开式 (11)，得

$$
 S_L=K\left(2L+c+2-\frac{d^2}{4L}+O(L^{-2})\right).
$$

式 (3) 得证。式 (12) 也给出更细的 $b(t-w)=\log2+O(L^3/N)$。

## 5　标量方程之外的首项误差

下式进一步说明式 (11) 在已保留全部对数修正后还漏掉多少。

$$
 \boxed{\quad N\left(\frac1{M(P)}-\frac1{r^2}\right)
  =S_L+\left(\frac{11}{8}+\frac{17\sqrt2}{24}\right)\frac{L^2}{N}
  +O\left(\frac L N\right).\quad}
 \tag{13}
$$

在真实最优点，记 $h_1=aw,\ h_2=at,\ k=b/P$。三者为 $O(\varepsilon)$，而 $e^{-a},e^{-u},y$ 已降至 $O(1/N)$。由式 (1) 得

$$
 \begin{aligned}
 \alpha &=h_1+\rho e^{-a}-h_1^2/2+O(L/N^2),\\
 \beta &=q^2k/2+e^{-u}-q^3 k^2/6+O(L/N^2),\\
 \frac{1-x+2y}{x-y}&=h_2+2y+h_2^2/2+O(L/N^2).
 \end{aligned}
$$

这里 $a/P=O(L/N^2)$，含任一指数小量与 $\varepsilon$ 的乘积也为 $O(L/N^2)$，$\varepsilon^3$ 更小。将式 (5) 展开至二阶，式 (8) 中 $\mathcal F-N[D(q)-D(q_0)]-G$ 除以 $N$ 为

$$
 \frac q6 k^2+\left(\frac1{\rho^3}-\frac1{2\rho^2}\right)h_1^2
 +\frac{h_2^2}{2q\rho}+\left(\frac k2+\frac{h_1}{\rho^2}\right)h_2
 +O(L/N^2).
$$

代入 $h_i=\varepsilon/K+O(1/N)$、$k=K\varepsilon+O(1/N)$ 和 $q=q_0+O(\varepsilon)$，二次项的系数总和为 $1/(6r^2)+q_0/r+1$，所乘因子为 $\varepsilon^2$。还需计入调节 $q$ 所带来的收益。固定 $X_*$ 在 $q_0$ 处展开，利用 $G_q(q_0,X_*)=2K'(q_0)L+O(1)$ 和 $G_{qq}=O(L)$，

$$
 N[D(q)-D(q_0)]+G(q,X_*)-G_0(X_*)
   =-\frac{2K'(q_0)^2}{D''(q_0)}\frac{L^2}{N}+O(L/N).
$$

由式 (12)，$G_0(X_*)-S_L=O(L^5/N^2)=o(L/N)$。两项合并后的系数为

$$
 \frac1{6r^2}+\frac{q_0}{r}+1-\frac{(3q_0-1)^2}{4r q_0^2}
  =\frac{11}{8}+\frac{17\sqrt2}{24}.
$$

这即式 (13)。该式是极限展开，不提供任何特定有限 $P$ 的显式误差上界。

## 6　刚好能降完温时的另一端极限

单浴恰好用满整个时段才能从 1 降到 0 时，$P=1$，两浴曲线相同，$M(1)=0$。取 $\kappa=P-1>0,\ Q=P/\kappa$。若两浴在回溯坐标下的导数为 $f,g$，定义

$$
 \widetilde f=(P-g)/\kappa,\qquad \widetilde g=(P-f)/\kappa .
$$

两导数都在 $[0,Q]$ 且积分为 1，变换可逆，变换后的温差等于原来的 $1/\kappa$ 倍。因而 $M(P)=\kappa M(Q)$。当 $\kappa\downarrow0$ 时，式 (3) 给出

$$
 M(1+\kappa)=\kappa r^2-
 \frac{r^4 K\kappa^{3/2}}{\sqrt{1+\kappa}}
 \left[\log Q+2+c-\frac{d^2}{2\log Q}
            +O((\log Q)^{-2})\right].
$$

所以 $M'(1+)=r^2$，但减去这条切线后的残差除以 $\kappa^2$ 趋于负无穷。有限的二阶右侧泰勒系数不存在。因变换是双射，充分接近 1 的每个 $P>1$ 也有唯一最优方案。这个结论允许谱随预算变化，制备时长给定时最优速率会随 $\kappa\downarrow0$ 发散。

## 7　高精度交叉检验

运行 [check_asymptotics.py](check_asymptotics.py) 可复现[记录](check.txt)，依赖 Python 及 mpmath 1.3.0。

~~~powershell
python -B check_asymptotics.py --compare
~~~

程序用式 (1) 计算完整目标，用高精度求导解五个驻点方程。式 (10) 只给初值及误差比较基准。为减小尺度差，程序把 $q$ 改写为 $q_0+\tau L/N$，对 $z,\tau$ 两个方向的梯度分别乘 $L,N/L^2$。通过第二种表示将温差直接拆成两个梯形，分别积分复核模态振幅和两侧温差。再检查窗口位置及观测延迟的两个独立等式。七组 $L=4,8,16,32,64,128,256$ 均通过，缩放后的梯度及两个时间方程的最大残差小于 $10^{-26}$，两侧温差与两种计算的模态绝对误差小于 $10^{-46}$。

加上 `--compare` 后，前四组还会把对应速率交给[两速率求解器](../cooling.py)单独计算 $q,w,t,H$。采用 38 位有效数字时，四项最大绝对差小于 $5\times10^{-39}$。该程序的输出字段 `u` 指 $q/P$，本节则用 $u$ 表示 $bw$。去掉该选项即可只运行本目录的高精度检验。

表中 $Y=L[\mathcal F/K-2L-2-c]$，$E=N(\mathcal F-S_L)/L^2$，$\tau=N(q-q_0)/L$。采用局部驻点的 $\mathcal F$ 检查两个不同尺度的修正项。表内所有常数都由推导给定，没有对数值做拟合。

| $L$ | $b(t-w)$ | $\tau$ | $Y$ | $E$ |
|---:|---:|---:|---:|---:|
| 8 | 0.6924099 | −0.2231970 | −0.5428294 | 4.1297071 |
| 32 | 0.6931472 | −0.2089009 | −0.7349784 | 2.7863130 |
| 128 | 0.6931472 | −0.2058944 | −0.7276662 | 2.4773796 |
| 256 | 0.6931472 | −0.2054142 | −0.7264764 | 2.4269111 |
| 解析极限 | 0.6931472 | −0.2049400 | −0.7252946 | 2.3767346 |

有限点的驻点计算仅检查符号、系数、量级与可行性。它无法证明这些具体预算下的全局最优性或唯一性。极大 $P=e^{2L}$ 仅用于检验渐近行为，未指向任何仪器可达的冷却速率。整段证明为手工推导。

## 8　先例和适用范围

原项目已研究可往返调整的浴温差，采用相同的两侧指标。式 (2) 的权重平衡与逐阶定位最优点的方法在前述工作已有使用。单浴单调约束引入了端部份额 $q$，对近端与远端振幅分别给出 $q$ 和 $1-q$ 两个上限，导致不同的最优比例、极限损失和时差。

2026-12-27 定向检索涉及单调冷却、有限速率淬冷、最优热浴历史、正松弛谱与 Kovacs 峰值。值得区分 [Santos 的有限速率淬冷](https://doi.org/10.1103/PhysRevE.111.055402)及[时滞牛顿冷却的制备比较](https://arxiv.org/abs/2611.12328)，这两项采用带时滞的动力学。[正指数记忆谱下的最大 Kovacs 响应](https://arxiv.org/abs/2612.26056)考察匹配后的响应，给出最优等待时刻与后续峰值延迟相等的结果。本节在汇合时仍要求正温差，联合优化单调历史及样品谱，时差首个非零尺度由 $\log2$ 决定。这里的检索只支持问题区分，无法排除存在其他等价先例。
