# 圆周和零读数的全相位排除

证明[定理](README.md)第二项。沿用[第一项证明第 1 节](High.md)的记号。反设 $Y\le1$ 且 $g=1$。第一项已处理 $\rho\ge1.35$，这里只需 $1\le\rho\le1.35$。本节对相位的分析不使用最小环或近正多边形假设。

## 1　恰好一个非零振幅时的割

令 $I=\{i:z_i\ne0\}$，$n=|I|$，则每个 $i\in I$ 有 $|z_i|=1/\sqrt n$。记 $y_i=\sqrt n z_i$，$\sum_{i\in I} y_i=0$。

若 $n=11$，由 $|[z_i,z_j]|\le l_e/\sqrt n$ 及柯西，
$$
 \rho^2\le 4\sum b_e x_e^2\,D/n<S/n,
$$
与 $S\le11\rho^2$ 矛盾。若相位种类至多四个，在圆周上取最大空隙的起始点，正向空隙至少 $\pi/2$。该点本征方程虚部给 $\rho=\sum_{j\in I} k_{ij}\sin(\arg y_j-\arg y_i)$。实部给 $1=\sum_{j\in I}k_{ij}(1-\cos(\arg y_j-\arg y_i))+\sum_{j\notin I}k_{ij}$，均忽略自环。逐项比较得 $\rho\le1$，取等要求空隙恰为 $\pi/2$ 且该点必须有向前 $\pi/2$ 的正速率。此时四种相位等距，每点都是最大空隙起始点，反向边在终点导致严格不等式。故只需讨论 $5\le n\le10$。

将无向边分为内部、跨割、外部三组，下标分别用 $i,c,o$。设 $Z_j=\sum_{e\in j}b_e x_e^2$，$S_j$ 类似。写 $u=\sqrt q$，从而
$$
 Z_c=C u^2,\qquad D_i=1-C/n,\qquad W_i=\rho,\qquad 0<C\le n .
$$
重点是同时求 $S_i$ 和 $S_i-4Z_i$ 的下界。内部正净流未必守恒，在估计中须保留从割一端流向另一端的开路径。

## 2　单步支撑和整环绕数

[角支撑表](circle.txt)各行前三列为 $n,\beta,\epsilon$，其中 $\epsilon=0$ 或 $1$。后五列整数除以 1000，依次为 $T,w,c,M,d$，均为正，$nw<3$。固定一行。令
$$
 F(x)=\operatorname{atanh}x-\epsilon x,\qquad
 H(l)=\inf_{0<x<1}\left(2F(x)+\frac{\beta l^2}{2x}\right).
$$
沿每条正净流内部边，选 $-\pi/2\le t\le\pi/2$ 使 $y_j/y_i=e^{2\mathrm i t}$。定义
$$
 G(t)=H(2\sin |t|/\sqrt n)-T\sin(2t)/n .
$$
对每条正流边，$S_i-4\epsilon Z_i+\beta D_i-T W_i$ 的该边贡献至少为 $J_eG(t)$。零流边贡献非负。下面三条单步下界由 [circle.py](circle.py) 的 angle 复算，对 $0\le t\le\pi/2$ 成立，
$$
 G(t)\ge d(t-\pi/n),\qquad
 G(t)\ge-M+c(t-w)_+^2,\qquad
 G(-t)\ge\min\{2Tt/n,(n-1)M\}. \tag{1}
$$
因 $G(-t)\ge G(t)$ 且 $G(-t)\ge0$，前两式亦可写成对有符号步长 $t$ 的 $d(t-\pi/n)$ 和 $-M+c(|t|-w)_+^2$ 下界。

具体检查时，$F$ 凸，任取 $0<x_0<1$，用 $F$ 的切线再对 $x$ 取下确界可得
$$
 H(l)\ge 2\sqrt{\beta F'(x_0)}\,l+2(F(x_0)-x_0 F'(x_0)).
$$
该式允许 $\epsilon=1$。程序只用浮点猜测 $x_0$，其后以精确的百万分数代入，$\operatorname{atanh} x_0=2\operatorname{atanh}(x_0/(1+\sqrt{1-x_0^2}))$。在角盒上先把正部二次项用最大值代入。其余差式为 $A\sin t+B\pm T\sin(2t)/n-D't+E$，在中点用值减去导数绝对值乘半径及 $(A+4T/n)$ 乘半径平方的一半作下界。逆向步在 $t\le 6\beta/(\pi^2 T)$ 时用
$$
 H(l)\ge\beta l^2/2\ge 8\beta t^2/(n\pi^2),\qquad
 2t-\sin(2t)\le 4t^3/3
$$
直接证明 $G(-t)\ge2Tt/n$。其余区间逐段查逆向两个界至少一个成立。三角函数及反双曲正切采用[前置整数区间](../DominanceLower/verify.py)，任何未证盒都继续二分，过窄时直接报错。

对长 $m\le n$ 的简单有向环，有 $\sum t_j=k\pi$，$k$ 为整数。若 $k\ge1$，第一式相加非负。若 $k\le0$，只要一个逆向步的费用至少为 $(n-1)M$，就能抵消其余步的全部负费用。否则每个逆向步有 $G(t_j)\ge-2Tt_j/n$，每个正向步也有此界，求和非负。故所有简单环费用均非负。

## 3　零质心对开路径的约束

对一条 $m$ 步简单开路径，$1\le m<n$，有 $m+1$ 个不同状态，允许其相位重复。因 $\sum_{i\in I}y_i=0$，路径读数和的模至多为 $n-1-m$。按步长 $2t_j$ 将相位展开到实轴。若 $m$ 偶，取路径中点的相位为参考。若 $m$ 奇，取正中一条边两个展开相位的平均值。

将每个点投影到此参考方向。以每步固定 $2w$ 的对称等距排列为基准，各点到参考方向的基准角距离为 $|2j-m|w$，$j=0,\dots,m$，均小于 $\pi$。基准投影和为 $\sin((m+1)w)/\sin w$。每点的实际角距离至多为基准距离加上从中点到该点沿途各 $2(|t_i|-w)_+$ 之和，正中边只加一半。余弦在 $[0,\pi]$ 递减且 1-Lipschitz，即使实际角距离超过 $\pi$，把它截到 $\pi$ 也给出下界。令 $a_i=\min(i,m+1-i)$，得到
$$
 n-1-m\ \ge\ \frac{\sin((m+1)w)}{\sin w}
       -2\sum_{i=1}^m a_i(|t_i|-w)_+ .
$$
其中奇数步时正中边计入全部 $m+1$ 个端点各一半。由柯西与 (1)，每条开路径费用至少为 $-P$，可取
$$
 P=\max_{1\le m<n}\left[
 mM-c\frac{\left(\sin((m+1)w)/\sin w-(n-1-m)\right)_+^2}{4\sum_{i=1}^m a_i^2}
 \right]_+ .
$$
path 将上界向上取到 $10^{-4}$。例如 $n=7,\beta=20,\epsilon=0$ 时 $M=.231$，只用长度会付出 $6M=1.386$，这里取 $P=857/1250=.6856$。

将内部正流分解为简单环和从正散度顶点到负散度顶点的简单路径。可先减去环，再在有向无环图上逐条提取路径。开路径权重总和正是内部正散度之和，由全图守恒至多为 $\frac12\sum_{\partial I}|J_e|\le Cu$。于是表中每一行给出
$$
 \boxed{ S_i-4\epsilon Z_i\ge s_\epsilon
        :=T\rho-\beta(1-C/n)-PCu .} \tag{2}
$$

## 4　按边组分配迹，并移去指定本征平面

关键是留下与内部熵产同时相容的剩余谱预算。对 $v_e=e_i-e_j,\ w_e=e_i+e_j$ 有
$$
 B=\sum b_e v_e v_e^\top,\qquad
 K=-\frac12\sum J_e v_e (w_e-2\mathbf1_I/n)^\top .
$$
这里 $e_i$ 是标准基。第二式中减去同一向量可行，因为 $\sum J_e v_e=0$。矩阵 $L$ 取列 $\sqrt{b_e}v_e$，则 $L^* B^{-1}L$ 是正交投影，逆取在 $\mathbf1^\perp$。按边组计算右侧向量的模平方，得
$$
 M_K\le a Z_i+2Z_c+b Z_o,\qquad a=2-4/n,\quad b=2+4/n .
$$

令 $E=\operatorname{span}_{\mathbb R}\{\operatorname{Re}z,\operatorname{Im}z\}$。它在 $A$ 下不变，维数为 2。故在 $\mathbf1^\perp$ 内正交分块时 $A$ 为块上三角，压缩到 $E^\perp\cap\mathbf1^\perp$ 的八维矩阵 $A'$ 恰保留剩余根，毋须假定正交补不变。用撇号表示其对应的 $B',K',M'_K,\Delta'$。有
$$
 M_K\ge M_{K,E}+M'_K\ge 2\rho^2+M'_K,\qquad 0\le\Delta'\le M'_K .
$$
第一步对每个基向量 $v$ 应用 $(Kv)^* B^{-1}(Kv)=\max_y(2\operatorname{Re}y^*Kv-y^*By)$，将 $y$ 限制在 $v$ 所属的块。第二步在该块的复 Schur 基中仅取 $y$ 为 $v$ 的复数倍，逐列得 $b_j^2/a_j$。同理适用于压缩。

跨割熵产由幂级数与 Jensen 满足
$$
 S_c\ge C H_0(u^2),\qquad H_0(y)=4\sum_{j=1}^6 y^j/(2j-1).
$$
取 (2) 的 $\epsilon=0,1$ 各一行。由 $4Z_i\le S_i-s_1$，$4Z_c\le S_c$，$4Z_o\le S_o$，推出两个必要条件
$$
 \begin{aligned}
 0 &\le 11\rho^2-s_0-C H_0(u^2),\\
 4\Delta' &\le (11b-8)\rho^2-a s_1-(b-a)s_0-(b-2) C H_0(u^2).
 \end{aligned} \tag{3}
$$
又 $f=\mathbf1_I-n\mathbf1/11$ 正交于 $E$，故可对八维压缩应用[通用谱判据](High.md)式 (1)，取 $d=8,\gamma=1,q=u^2$，其中 $\Delta'$ 的上界由 (3) 给出。

## 5　连续三变量的严格覆盖

[核验程序](circle.py)的 cover 从 $[0,n]\times[0,1]\times[1,1.35]$ 覆盖 $(C,u,\rho)$。固定支撑行，在 (3) 右侧用上端 $u_+$ 代入 $-PCu$，下端 $u_-$ 代入 $H_0(u^2)$。剩余表达式关于 $C$ 仿射、关于 $\rho$ 凸，分别用端点取最大，再对各支撑或支撑对取最小。这样避免将多条支撑的下包络误作凸函数。

若任何一个上界为负，则排除。否则设第二行除以四的上界为 $\delta_0$，当 $\delta_0<5$ 时向上取到 $.001$，令其为 $\delta$。gap 用 $10^{-5}$ 网格二分并复核
$$
 1/t_*+49/(8-t_*)>8+\delta,\qquad
 t_*((8-t_*)/7)^7>h_*^2((8-2h_*)/6)^6.
$$
若 $C_+(1+C_+^2u_+^2/(\kappa h_*^2))\le\kappa/t_*$，则已与割判据矛盾。所有未判定盒继续二分，标量运算均为有理数。

| $n$ | 由 (3) 直接排除的盒数 | 由八维割判据排除的盒数 |
|---:|---:|---:|
|5|5|3|
|6|23|16|
|7|166|154|
|8|62|49|
|9|16|9|
|10|1|0|

见重放结果。至此每种允许的 $n$ 均已排除。若非零振幅有两个不同值，$D_i,W_i$ 与内部转角的关系会改变，且 $f$ 一般不再正交于指定本征平面，故以上证明不能直接排除这一情形。
