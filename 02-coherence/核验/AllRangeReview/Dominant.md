# 全谱主导性对锐界和最少状态数的限制

**审查日期为 2026 年 12 月 27 日。** 设 $G$ 为 $N$ 态有限连通简单无向图，生成元 $Q$ 在每条允许边双向正速率，稳态分布 $\mu$ 严格正。用自然对数，每条无向边计一次。设 $-r+\mathrm i\omega$ 是一个后向本征值，$r,\omega>0$，$\rho=\omega/r$。本文的弱主导要求全部非零本征值的衰减率均至少为 $r$，包括实模态，允许并列。严格主导要求其余非零本征值除所选共轭对以外衰减更快。

**结论。**

1. 固定图和稳态时，在弱主导或严格主导的条件下，[图上截断锐界](Graph.md)能被逼近，当且仅当稳态均匀、图有哈密顿环且 $N$ 本身是截断最优长度。
2. 若稳态均匀，所选模态至少弱主导，且 $\sigma r<\omega^2$，则 $\rho\ge1$ 要求 $N\ge10$。进一步，**$\rho\ge1.2588$ 要求 $N\ge11$**。在 $\rho=1.2588$ 时，无主导性要求的一般界仍允许十态且确有十态见证。改进区间较窄。本文未排除 $1\le\rho<1.2588$ 的十态反例，未确定全局最少状态数。

## 二　主导性排除任意弱的跨割交通

先在稳态内积的零均值空间取 $A=-Q$，$B=(A+A^*)/2$，$K=(A-A^*)/2$。$B$ 正定。记 $L$ 为最长简单环长度。[图上扇区证明](Graph.md)适用于任意读数，故 $S=B^{-1/2}KB^{-1/2}$ 反自伴且 $\|S\|\le\cot(\pi/L)$。有
$$
 \operatorname{Re}A^{-1}=B^{-1/2}(I-S^2)^{-1}B^{-1/2}
 \succeq\sin^2(\pi/L)B^{-1}.
$$
这里 $\operatorname{Re}$ 表示自伴部分。弱主导及共轭对的确切贡献给
$$
 \operatorname{tr}\operatorname{Re}A^{-1}\le\frac{N-3+2/(1+\rho^2)}{r},
 \qquad
 \lambda_{\min}(B)\ge\frac{r\sin^2(\pi/L)}{N-3+2/(1+\rho^2)}. \tag{D1}
$$
因而对任意非空真子集 $I$，以其中心化示性函数作测试，
$$
 \sum_{i\in I,j\notin I}\frac{\mu_i k_{ij}+\mu_j k_{ji}}2
 \ \ge\ \lambda_{\min}(B)\,\mu(I)(1-\mu(I)).
$$

### 主导版逼近判别的证明

取 $0<\rho<\cot(\pi/L)$ 固定，$t=1/\rho$，$R_*=R_{\le L}(\rho)$，$F_*=1/(tR_*)$。设有一列弱主导模态使 $\chi=p\omega^2/(r\sigma)\to R_*$。改变时间单位使 $r=1$，读数满足 $\sum |z_i|^2=1$。沿子列读数收敛到 $z^*$。由[图上逼近判别](Graph.md)，$V=\sum\mu_i|z_i|^2\to p$，非零极限读数均在最小概率点上。并且 $D=V,\ W=\rho V$，$\sigma$ 有界，$\sigma-F_* W\to0$。

对 $G$ 全部简单环的极限读数取同一个几何支撑 $\beta>0$，令 $C=F_*+\beta t$。对每条正面积环，主稿式 (4) 的下界记为 $\mathcal H_\beta$，定义
$$
 u_C=1-C/\mathcal H_\beta.
$$
其中下标指所考察的环。面积为零时约定 $u_C=1$。因为 $\mathcal H_\beta\ge2\sqrt{2\pi\beta/A_C}$，此约定使 $u_C$ 在读数变化下连续。始终有
$$
 \Sigma_C+\beta d_C-C A_C\ \ge\ u_C(\Sigma_C+\beta d_C).
$$
在极限读数处全部 $u_C\ge0$，取零只可能是截断最优长度的标准环。若全正，由环族有限、$\sum_C j_C\Sigma_C=\sigma$ 及 $\lim\sigma>0$，求和后与 $\sigma-F_*W\to0$ 矛盾。故有标准环，设其顶点集为 $I$。它恰包含全部非零极限读数。

若 $I$ 是真子集，跨割的每条环在极限都有 $u_C>0$。沿子列存在统一常数 $c>0$ 使跨割环 $u_C\ge c$，其他环 $u_C\ge-o(1)$。可取 $c<1$。将逐环估计按正流权重求和，并保留零净流边在 $\beta D$ 中的贡献，得
$$
 \sigma-F_* W\ge c\beta D_{\rm cut}-o(1)(\sigma+\beta D),
$$
其中 $D_{\rm cut}$ 是跨割边的全部 Dirichlet 能量。由于极限跨割步长都为 $1/\sqrt{|I|}$，式 (D1) 强制 $D_{\rm cut}$ 一致远离零，矛盾。故 $I$ 遍及全部状态。于是 $\mu$ 均匀、$G$ 含最优长度 $N$ 的哈密顿环。

反向，在该哈密顿环上构造均匀偏置环。第一谐波共轭对除自身外严格领先于所有非零谱。按[图审查第 3 节](Graph.md)加小可逆扰动并用隐函数保持 $\rho$，因原环不再有孤立状态，零本征值简单，严格主导由连续性保持。这样也得严格主导时的充分性。若要求实际取等，仍需全图恰为该近邻环。

## 三　均匀稳态下的加强谱隙估计

现在取均匀稳态，用普通欧氏内积，并把 $A,B,K$ 限制在 $\mathbf1^\perp$。记 $d=N-1$，$a_j+\mathrm i b_j$ 为 $A$ 的本征值，$a_j\ge r$。定义
$$
 M=\operatorname{tr}(K^*B^{-1}K),\qquad
 \sigma_{\rm ps}=\frac1N\sum_{i<j}\frac{(k_{ij}-k_{ji})^2}{(k_{ij}+k_{ji})/2}.
$$
零交通边略去。以下估计适用于非正规生成元。

**流量估计。** 每条无向边任选一个方向，记 $J_e=k_{ij}-k_{ji}$、$b_e=(k_{ij}+k_{ji})/2$，$u_e=e_i-e_j$、$v_e=e_i+e_j-2\mathbf1/N$。由均匀稳态的流守恒，
$$
 B=\sum_e b_e u_eu_e^\top,\qquad
 K=-\tfrac12\sum_e J_e u_e v_e^\top .
$$
设矩阵 $U$ 的列为 $\sqrt{b_e}u_e$，则 $U^*B^{-1}U$ 是正交投影，因 $UU^*=B$。对 $K$ 的分解用投影不增范数和 $\|v_e\|^2=2-4/N$ 得
$$
 M\le \sum_e\frac{J_e^2}{4b_e}\|v_e\|^2
 =(N/2-1)\sigma_{\rm ps}<(N/2-1)\sigma . \tag{D2}
$$
严格号来自非实模态保证有净流，且双向正速率。

**行列式估计。** 在酉 Schur 基中 $A$ 为上三角，$B$ 的对角为 $a_j$。令 $D_a=\operatorname{diag}(a_j)$，$P=D_a^{-1/2}BD_a^{-1/2}$，$Y=A^*B^{-1}A$，$w_j=|a_j+\mathrm i b_j|^2/a_j$。逐列柯西给 $Y_{jj}\ge w_j$，令 $y_j=Y_{jj}-w_j\ge0$。由于 $Y=B+K^*B^{-1}K$，
$$
 \sum_j y_j=M-\sum_j b_j^2/a_j=:\Delta.
$$
另一方面 $\det Y=\prod_j w_j/\det P$。用 Hadamard 行列式界、$w_j\ge r$ 和算术几何均值，
$$
 \frac1{\det P}\le\prod_j(1+y_j/w_j)
 \le\left(1+\frac{\Delta}{dr}\right)^d.
$$
$P$ 的迹为 $d$，若其最小本征值为 $\alpha$，其余的乘积至多 $[(d-\alpha)/(d-1)]^{d-1}\le e^{1-\alpha}<e$。所以
$$
 \boxed{\quad\lambda_{\min}(B)>
 \frac{r}{e}\left(1+\frac{M-\sum_j b_j^2/a_j}{(N-1)r}\right)^{-(N-1)}.\quad} \tag{D3}
$$
特别地，在违反 $\sigma r\ge\omega^2$ 的前提下，保留共轭对并用 (D2)，得 $\Delta/r<(N/2-3)\rho^2$。当 $N=10,\ 1\le\rho\le1.26$，由 $e<11/4$ 有
$$
 \lambda_{\min}(B)/r>
 \tfrac4{11}\left(1+2(1.26)^2/9\right)^{-9}>0.023. \tag{D4}
$$

## 四　定量排除十态的一段相干比

这一节所有有限小数均指有理数。由[任意模态锐界](../../07_Coherence/全相干比精确解.md)及 $R$ 递减，$R(1.26)<1/10$ 已排除 $\rho\ge1.26$。下文只处理
$$
 1.2588\le\rho\le1.26,\qquad N=10,\qquad r=1.
$$
反设存在弱主导模态且 $\sigma<\rho^2$。以下为简化记号，使用未除以 $N$ 的稳态流，即以速率直接分解净流。全图读数仍满足 $\sum|z_i|^2=1$，因此 $D=1,\ W=\rho$，总熵产成本为 $10\sigma$。正流环的 $A,P_C,E,h,a,v,\delta=1-av,\Sigma,d_C$ 均沿用[主稿第 3–6 节](../../07_Coherence/全相干比精确解.md)，周长记作 $P_C$。

固定 $\beta=21.62$。把式 (4) 的几何下界写成
$$
 C(h,\delta)=\frac{2n'}{\sin(2h)}\big(\operatorname{asinh} y+y\sqrt{1+y^2}\big),
 \qquad n'=\frac{\pi}{h(1-\delta)},\qquad y=\sqrt{\beta/n'}\sin h .
$$
记 $H=\pi/7$，$C_7=C(H,0)$。令 $m=y\sqrt{1+y^2}/\operatorname{asinh}y$，$B_0(h)=\cos(2h)+\sin(2h)/(2h)$。这里 $B_0$ 是标量，与对称算子 $B$ 区分。直接求导有
$$
 \partial_{\log\tan h}\log C=\frac{m-B_0(h)}{1+m},
 \qquad
 \partial_\delta\log C=\frac1{(1-\delta)(1+m)}.
$$
固定亏损时 $m-B_0$ 严格递增。所需标量事实如下，文末附独立复算方法。

| 检验位置 | 严格界 |
|---|---|
| $H,0$ | $29.76170<C_7<29.76171$，$m>1.36$，$m-B_0>-0.131$ |
| $h=0.44,0.51,0.58$，均取 $\delta=0$ | $C$ 分别大于 $29.80,29.769,30.37$，导数依次负、正、正，$m(0.51,0)<1.55$ |
| $\delta=0.006$ 全角域 | $\min C>29.774$ |
| $\delta=0.05$ 全角域 | $\min C>30.33$ |

**第一步，低成本环必为七态且几乎用尽全图读数。** 若 $C(h,\delta)\le29.7631$，上表和单峰极小性质给 $0.44<h<0.51,\ \delta<0.006$。设环长为 $n$，$w=nh/\pi\ge1$，由 $n\le10$ 得 $w<1.63$。离散傅里叶支撑给
$$
 \delta\ge\tfrac12 a(w-1)(2-w),\qquad a\ge1-\delta.
$$
这里仅需 $1\le w\le2$，因为在 $n$ 个离散频率上 $\cos((2j-3)\pi/n)\le\cos(\pi/n)$，移项后对正弦用凹性即可。$n\le6$ 与 $h<0.51$ 矛盾。若 $n\ge8$，则 $1.12<w<1.63$，上式强制 $\delta>0.05$，也矛盾。故 $n=7$，$h\ge H$，$w<1.14$，于是 $\delta\ge0.42(w-1)$。

对 $H\le h\le0.51$，零亏损时第一个导数大于 $-0.056$，并且 $2h/\sin(2h)<1.22$。第二个导数在所需范围内大于 $0.39$。代入 $\log(h/H)\le w-1$ 得
$$
 \log(C/C_7)\ge0.39\delta-0.056\cdot1.22(w-1)
 \ge0.22\delta .
$$
因此**所有**正面积环均有 $C\ge C_7$，且 $C\le29.7631$ 的环满足
$$
 \delta\le\frac{29.7631/29.76170-1}{0.22}<0.000225 .
$$
由于 $\rho\mapsto10\rho+\beta/\rho$ 在所需区间递减，最大值小于 $29.7631$。若没有这样的低成本环，按全部正流环求和会给 $10\sigma+\beta D\ge29.7631 W$，违背假设。取其中一条，称其七个状态组成的集合为 $I$。

主稿式 (9) 给 $I$ 上每点 $|z_i|^2\ge(1-\delta-2\pi\sqrt\delta)/7>(0.355)^2$。环外全部模平方之和不超过 $\delta$，故每点模小于 $0.015$。每条跨割边长度严格大于 $0.34$。测试 $B$ 在中心化示性函数上，结合 (D4)，
$$
 D_{\rm cut}=\sum_{i\in I,j\notin I}\frac{k_{ij}+k_{ji}}2 |z_i-z_j|^2
 >(0.34)^2\cdot\frac{7\cdot3}{10}\cdot0.023. \tag{D5}
$$

**第二步，跨割环额外损失不能忽略。** 假若一条正面积跨割环的 $C\le30.33$，上表迫使 $\delta<0.05$ 且 $h<0.58$。按正面积方向记振幅 $r_i=|z_i|$，均值为 $\bar r$。由主稿步差恒等式，
$$
 \sum_i(r_{i+1}-r_i)^2\le4\sin^2h\,(Q_C-a)\le4\sin^2h\,\delta .
$$
在长度 $n$ 的循环上用傅里叶展开及逐项相消，分别有
$$
 \sum_i(r_i-\bar r)^2\le\delta\frac{\sin^2 h}{\sin^2(\pi/n)},\qquad
 \bar r-r_i=\sum_{s=0}^{n-1}\frac{n-1-2s}{2n}(r_{i+s+1}-r_{i+s}).
$$
第二式系数平方和为 $(n^2-1)/(12n)$。因 $Q_C\ge1-\delta$、$\sin(\pi/n)\ge\sin(\pi/10)>0.30$，有
$$
 \sqrt n\,r_i\ge
 \sqrt{1-0.05[1+(0.58/0.30)^2]}-\sqrt{33}\cdot0.58\sqrt{0.05}
 >0.1>0.015\sqrt{10}.
$$
这与跨割环必经过 $I$ 外某点矛盾。因此每条跨割正面积环 $C>30.33$，从而
$$
 \Sigma_C+\beta d_C-C_7 A_C\ge
 (1-C_7/30.33)(\Sigma_C+\beta d_C)>0.018\,\beta d_C .
$$
零面积环的同一弱界显然成立。非跨割环的差非负。按净流权重求和，并保留零净流边的 $\beta D$ 贡献，应用 (D5) 得
$$
 10\sigma+\beta-C_7\rho
 \ \ge\ 0.018\,\beta D_{\rm cut}
 \ > 0.018\cdot21.62\cdot(0.34)^2\cdot2.1\cdot0.023
 \ >0.00217 .
$$
但同一左端由违反条件和第一步的标量上界严格小于
$$
 \rho(10\rho+\beta/\rho-C_7)<1.26(29.7631-29.76170)<0.00177 .
$$
矛盾。故该段十态违反不可能。九态及以下已由一般锐界排除。

## 五　标量复查

下列 Python 片段须在本目录执行，复用[独立定点区间库](direct.py)，其舍入、尾项及角度约定见核验说明。所有判定用整数，给定极小角附近的整数端点由导数异号独立验证。最后两项在 $\rho=1.2588,1.26$ 处验证连续峰位在六、七态角之间，并分别比较 $F_j(1/\rho)$ 与 $10\rho$。前者七态严格胜过 $1/10$，后者六、七态均低于 $1/10$。

~~~python
from direct import box, Box, cost, PI, ring, trig, require
def v(a): return box(a)/10**6
beta = v(21620000)
def test(a,d): return cost(beta,v(a),v(d))
for a,d,goal in [(478564,6000,29774000),(482511,50000,30330000)]:
    require(test(a-1,d)[1].hi<0<test(a+1,d)[1].lo,"bracket")
    h = Box(v(a-1).lo,v(a+1).hi)
    value = 2*cost(beta,h,v(d))[0]
    require(value.lo>v(goal).hi,"min")
for a,sign,minimum in [(440000,-1,29800000),(510000,1,29769000),(580000,1,30370000)]:
    c,g=test(a,0)
    require((sign*g).lo>0 and 2*c.lo>v(minimum).hi,"angle")
H=PI/7
c,g=cost(beta,H,box(0))
require(2*c.lo>v(29761700).hi and 2*c.hi<v(29761710).lo,"ring")
require(g.lo>-v(131000).lo,"slope")
for h,sign,bound in [(H,1,1360000),(v(510000),-1,1550000)]:
    _,g=cost(beta,h,box(0))
    s,u=trig(h)
    m=g+u*u-s*s+s*u/h
    require((sign*(m-v(bound))).lo>0,"m")
for rr in [1258800,1260000]:
    r=v(rr)
    f6,_,g6=ring(6,r)
    f7,_,g7=ring(7,r)
    require(g6.lo>0>g7.hi and 2*f6.lo>10*r.hi,"6")
    require(2*f7.lo>10*r.hi if rr==1260000 else 2*f7.hi<10*r.lo,"7")
print("PASS")
~~~

本节已实跑通过。有限标量程序不替代一般线性代数、傅里叶估计及环分解的手证。本文没有断言该阈值最优，也未做全面优先权检索。
