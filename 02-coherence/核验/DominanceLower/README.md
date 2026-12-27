# 十态均匀稳态的主导模态若有 $Y<1$，则 $\rho<1.22$

设 $Q$ 是有限不可约连续时间跳跃生成矩阵，双向支持，行和、列和均为零。稳态均匀，熵产率用自然对数，每条无向边计一次，$k_B=1$。设 $-r+\mathrm i\omega$ 是后向本征值，$r,\omega>0$，写 $\rho=\omega/r$、$Y=\sigma r/\omega^2$。弱主导指所有非零本征值的衰减率均至少为 $r$，允许并列和非平凡 Jordan 块。

**定理。** 若 $Y<1$，则

- $\rho\ge1$ 时，任意模态需要 $N\ge10$。
- $\rho\ge1.26$ 时，任意模态需要 $N\ge11$。
- **$\rho\ge1.22$ 时，弱主导模态需要 $N\ge11$。**
- 若 $N=10,\ \rho\ge1$ 且所选模态弱主导，加法可逆化的谱隙必须严格大于 $0.14r$。特别地，对任意非空真子集 $I$，跨割交通量满足
  $$
  \sum_{i\in I,j\notin I}\frac{k_{ij}+k_{ji}}2>0.14r\,\frac{|I|(10-|I|)}{10}.
  $$

第三条把[此前排除起点](../AllRangeReview/Dominant.md)从 $1.2588$ 下移到 $1.22$。第一、二条是已有结论，在这里用同一套初等证明重验。四条均不依赖全相干比定理及其相邻支撑证明。十态的 $1\le\rho<1.22$ 仍未排除。结合十九态证例，全区间最少态数范围仍是 $10\le N_{\min}\le19$。

**复算。** 在本目录执行 `python -B verify.py`。仅用 Python 3.10 或更新版本的标准库。见[程序](verify.py)和输出。程序验证全部有限标量界，以下环分解、几何与谱论步骤为手证。另可用 `python -B recheck.py` 调用[交叉检查](recheck.py)，需 mpmath 1.3.0。该程序另用对数、余弦和归一化角坐标复算支撑，47 组角区间在 873 个子区间上均通过。两套程序共用数学推导。

## 1　与先例的关系

- [Newton 命题 4](https://zenodo.org/records/25101246/files/Spectral_Counterexamples_to_Dissipation_Coherence_Bounds_in_Uniform_Stationary_Markov_Networks.pdf#page=5)的条件与本文弱主导版本一致。原文口径根据本地先例核验 §4，本轮网页工具未直接载入该 PDF。[Goel 第 1 页](https://hexagonmath.org/pdf/2612.01799v1#page=1)另记载 Newton 的 32 态例。
- [Nagayama、Kolchinsky、Ito，式 (3)、(10)、(14)–(15)](https://arxiv.org/pdf/2606.07263#page=4)在白化的 Ornstein–Uhlenbeck 模型中研究同型的矩阵迹、振荡与非正规分解，及含最大扩散特征值的谱隙比较。[Kolchinsky、Ohga、Ito](https://arxiv.org/pdf/2304.01714#page=2)已研究跳跃链与加法可逆化的谱差及热力学代价。本文的迹只用作辅助量，不能与跳跃链的真实熵产等同。
- [Maze 与 Wagner 定理 1.2](https://arxiv.org/abs/0910.0948)已给定算术、调和平均时的几何平均锐界。下文对所需数字给出短证明。几何、正流分解和逐边消元的其他先例见现有查新及[全相干比稿](../../07_Coherence/全相干比精确解.md)。
- 本文在同时使用 $A$ 与 $A^{-1}$ 的两个单位对角矩阵后，把谱隙比较化为一项迹预算。再按净流环长扣除该预算，且在边长中保留截断振幅的 Dirichlet 能量。上述先例中未见由这些步骤直接给出 $1.22$ 这一十态排除范围。检索限于公开索引及已核读的相关材料，不据此断言优先权。

## 2　统一记号与环几何

缩放时间使 $r=1$，选复后向本征向量 $z$ 使 $\sum_i|z_i|^2=1$。对每条边选取 $J=k_{ij}-k_{ji}\ge0$ 的方向，令
$$
 b=(k_{ij}+k_{ji})/2,\qquad x=J/(2b),\qquad \ell=|z_j-z_i|.
$$
用未除以 $N$ 的速率作权。由均匀稳态和本征方程，
$$
 D=\sum b\ell^2=1,\qquad W=\sum J\,\operatorname{Im}(\bar z_i z_j)=\rho,\qquad
 S=N\sigma=2\sum J\operatorname{atanh}x<N\rho^2.
$$
沿正净流分解成正权 $j_C$ 的简单有向环。对单环记 $n$ 为长度，$L=\sum\ell$，$E=\sum\ell^2$，$A_C=|\sum\operatorname{Im}(\bar z_i z_j)|$，$q=\sum_{i\in C}|z_i|^2$。有 $\sum_C j_C A_C\ge W$。零面积环的非负成本可留可舍，零净流边对 $D$ 仍有贡献。

以下设面积正，用共轭使环的有向面积为正。置
$$
 h=\arctan\!\frac{E}{2A_C},\quad
 a=\frac{A_C}{\sin(2h)}=\frac E{4\sin^2 h},\quad
 \eta=\frac{\pi}{n},\qquad
 u=\frac{q-a}{a},\qquad p_h=\sqrt{\pi/h}.
$$
需要四个几何事实
$$
 L\ge 2\sin h\sqrt a\,p_h,\qquad h\ge\eta,\qquad
 \sum_{i\in C}|z_{i+1}-e^{2\mathrm ih}z_i|^2=4\sin^2h\,(q-a),
$$
$$
 u\ \ge\ d(h):=\max\left(0,\frac{\sin(h-\eta)\sin(2\eta-h)}{\sin(2\eta)\sin\eta}\right). \tag{1}
$$

第一式可直接用反周期函数证明。取 $p_i=\ell_i/L$，给每条非零边分配间隔 $\pi p_i$，节点时刻从 0 累加到 $\pi$。把 $e^{-\mathrm it_i}z_i$ 在各区间用 $w''+w=0$ 的解插值，端点反号，作反周期延拓。由傅里叶级数
$\int_0^\pi(|w'|^2-|w|^2)\,dt\ge0$。分段分部积分恰给 $\sum\ell_i^2\cot(\pi p_i)\ge2A_C$。零步略去。函数 $p\cot(\pi p)$ 在 $(0,1)$ 上凹，以 $p_i$ 为权作 Jensen，得 $2A_C\le E\cot(\pi E/L^2)$，即 $h\ge\pi E/L^2$。再由 $L^2\le n E$ 得第二式。第三式直接展开，也给 $q\ge a$。

对最后一式，用离散傅里叶变换的模平方为权，将 $\cos((2j-3)\eta)\le\cos\eta$ 求和。利用相邻内积之和为 $q-E/2+\mathrm i A_C$，得到
$$
 a[\cos(2h-3\eta)-\cos(3\eta)]\le q[\cos\eta-\cos(3\eta)].
$$
减去右边中系数为 $a$ 的项并化简即得 (1)。

## 3　逐边二次支撑

给定 $\beta>0$、$0\le\gamma\le0.36$，令 $F(x)=\operatorname{atanh}x-\gamma x$。选 $0<x_0<1$，置
$$
 l_0=2x_0\sqrt{F'(x_0)/\beta},\qquad
 U=\frac{4F(x_0)}{l_0},\qquad
 V=\frac{2(x_0F'(x_0)-F(x_0))}{l_0^2}.
$$
对 $0<x<1,\ l\ge0$，
$$
 2F(x)+\frac{\beta l^2}{2x}\ge U l+V l^2 . \tag{2}
$$
事实上 $F(x)/x$ 视作 $F(x)$ 的函数为凸函数。其二阶导数符号由
$F(2F'+xF'')-2x(F')^2$ 决定。乘 $(1-x^2)^2/(2x)$，设 $t=x^2$，结果为
$$
 [1-\gamma(1-t)^2]\frac{\operatorname{atanh}x}{x}-(1-\gamma+2\gamma t).
$$
常数为零，一次系数 $(1-\gamma)/3$，$k\ge2$ 的系数为
$[1-8\gamma/((2k-1)(2k-3))]/(2k+1)>0$。
在 $x_0$ 处的切线正是
$4F(x)(\beta/x-2V)\ge U^2$，用配方得 (2)。

取 $l=\ell$，则环上 (2) 右端总和除以 $A_C$ 至少为
$$
 G(h)=\frac{U p_h\sqrt{1+d(h)}+2V\sin h}{\cos h}, \tag{3}
$$
因为 $1/a=(1+u)/q\ge1+u$。以下五条支撑均在整个 $\eta\le h<\pi/2$ 上用区间法验证 $G(h)>T$。所有有限小数均指有理数。trace 各行的 $x_0$ 按 $n$ 递增列出。

| 标记 | $n$ | $\beta$ | $\gamma$ | $x_0$ | $T$ |
|---|---|---:|---|---|---|
| small | 3 至 9 | 12 | 0 | 0.577 | 21 |
| high | 3 至 10 | 21.62 | 0 | 六态 0.680，其余 0.606 | $12.6+21.62/1.26$ |
| trace1 | 3 至 10 | 10.5 | $0.9(1/2-1/n)$ | 0.800、0.769、0.678、0.593、0.519、0.456、0.435、0.658 | 17.05 |
| trace2 | 3 至 10 | 13 | $0.9(1/2-1/n)$ | 0.800、0.799、0.713、0.631、0.557、0.492、0.437、0.598 | 19.285 |
| trace3 | 3 至 10 | 15 | $0.9(1/2-1/n)$ | 0.780、0.800、0.730、0.656、0.582、0.517、0.461、0.558 | 20.97 |

**第一、二条结论。** 若 $\rho\ge\rho_0$，将全部 $J$ 乘以 $s=\rho_0/\rho$，保留 $b,z$。于是 $W'=\rho_0,\ D'=1,\ S'\le s^2 S<N\rho_0^2$，这里用了 $\operatorname{atanh}(sx)\le s\operatorname{atanh}x$。缩放后只用读数和守恒流，无需保持本征方程。按环求和得 $S'+\beta D'\ge T\rho_0$。small 取 $\rho_0=1$ 排除 $N\le9$，high 取 $\rho_0=1.26$ 排除 $N\le10$。

## 4　十态假设强制对称部分的谱隙下界

以下只处理 $N=10,\ 1\le\rho\le1.26$ 的原始生成元。在 $\mathbf 1^\perp$ 用普通欧氏内积，设
$$
 A=-Q=B+K,\qquad B=(A+A^*)/2,\quad K=(A-A^*)/2,\qquad
 M=\operatorname{tr}(K^*B^{-1}K).
$$
不可约性给 $B>0$。

**按单环扣除迹预算。** 每条有向边令 $e_i$ 为标准基，$v_e=e_i-e_j,\ w_e=e_i+e_j$。由净流守恒
$B=\sum b v_ev_e^\top,\ K=-\tfrac12\sum J v_e w_e^\top$。
每个净流环内将 $w_e$ 改成 $w_e-2\mathbf 1_C/n$，因沿环 $\sum v_e=0$ 而不改变 $K$。把每条正流边的 $b=J/(2x)$ 分给经过它的各环，每份 $b_{Ce}=j_C/(2x_e)$。构造矩阵 $H$，以 $\sqrt{b_{Ce}}v_e$ 为列，零流边另加 $\sqrt b v_e$ 列。则 $HH^*=B$，$H^*B^{-1}H$ 为正交投影。$K=HZ$，其中相应行是
$-j_C(w_e-2\mathbf1_C/n)^\top/(2\sqrt{b_{Ce}})$，零流行取零。于是
$$
 M\le\|Z\|_F^2=\sum_C j_C(1-2/n)\sum_{e\in C} x_e .
$$
将三条 trace 支撑中的任意一条代入 (2) 按环求和，得到
$$
 S-0.9 M+\beta D\ \ge\ TW.
$$
记 $A$ 的特征值为 $a_j+\mathrm i b_j$，弱主导给 $a_j\ge1$。保留共轭对，得
$$
 \Delta:= M-\sum_j b_j^2/a_j
 < \frac{8.2\rho^2+\beta-T\rho}{0.9} . \tag{4}
$$
在 $[1,1.12]$、$[1.12,1.22]$、$[1.22,1.26]$ 依次用 trace1、trace2、trace3。由凸性只需检查端点，分别得 $\Delta<1.88,\ 1.88,\ 1.802$。

**同时看 $A$ 和 $A^{-1}$。** 在复酉 Schur 基中，$A$ 上三角。记 $D_a=\operatorname{diag}(a_j)$，$D_w=\operatorname{diag}((a_j^2+b_j^2)/a_j)$，定义
$$
 P=D_a^{-1/2} B D_a^{-1/2},\qquad
 R=D_w^{1/2}(\operatorname{Re} A^{-1}) D_w^{1/2}.
$$
$\operatorname{Re}$ 表示自伴部分。两矩阵都正定且对角均为 1。因
$\operatorname{Re}A^{-1}=A^{-1}B A^{-*}$，有
$$
 \det R=\det P,\qquad
 D_w^{1/2}R^{-1}D_w^{1/2}=A^*B^{-1}A=B+K^*B^{-1}K.
$$
每个 $(R^{-1})_{jj}\ge1$，而每个 $w_j\ge1$，故
$$
 \operatorname{tr}R^{-1}-9\le\operatorname{tr}\big[D_w(R^{-1}-I)\big]=\Delta.
$$

给出行列式比较的细节。前两段取 $(t,m)=(2.93,0.14)$，第三段取 $(t,m)=(2.88,0.15)$。令 $s=(9-t)/8$。由 $1/t+64/(9-t)>9+\Delta$，最大特征值 $x_{\max}$ 不到 $t$，否则用其余八项的倒数和至少为 $64/(9-x_{\max})$ 即矛盾。置 $z_*=t/s>1,\ b_*=(z_*-1-\log z_*)/(z_*+1/z_*-2)$。在 $0<y\le z_*$，有
$$
 \log y+b_*(1/y-1)+(b_*-1)(y-1)\ge0 .
$$
左端在 1 相切、在 $z_*$ 为零。$0<b_*<1$，导数乘 $y^2$ 后是开口向下的二次式，一个根是 1，另一个根由 Rolle 定理在 $(1,z_*)$ 内，故所述符号成立。对 $R$ 的特征值除以 $s$ 后求和，与 $t,s,\ldots,s$ 比较，迹相同而倒数和更小，得到
$$
 \det P=\det R\ge t s^8>m\left(\frac{9-m}{8}\right)^8 .
$$
若 $P$ 最小特征值 $\alpha\le m$，其行列式至多为 $\alpha((9-\alpha)/8)^8$，矛盾。由 $D_a\succeq I$ 知
$$
 \boxed{B\succ m I\quad\text{在 }\mathbf1^\perp.} \tag{5}
$$
取中心化的集合示性函数作测试，恢复时间尺度即得前述割界。这里没有把非正规矩阵的最小实部误作 Rayleigh 极小值。下文只处理 $1.22\le\rho\le1.26$，使用 $m=0.15$。

**任意维度的谱隙比较。** 上面的矩阵步骤不要求图结构。设 $d\ge2,\ B=\operatorname{Re}A\succ0,\ r=\min_j a_j>0$，用原时间单位定义 $\Delta$。若 $1<t<d,\ 0<m<1$ 满足
$$
 \frac1t+\frac{(d-1)^2}{d-t}\ \ge\ d+\frac{\Delta}{r},
 \qquad
 t\left(\frac{d-t}{d-1}\right)^{d-1}>
 m\left(\frac{d-m}{d-1}\right)^{d-1},
$$
则 $\lambda_{\min}(B)>mr$。证明只需将 $A$ 除以 $r$，并在两个单位对角矩阵及平均值比较中把 9、8 换为 $d,d-1$。首式允许相等，此时只需 $x_{\max}\le t$。这一表述也可用于任意给定上界 $\Delta\le\Delta_0$。

## 5　从边长中保留振幅能量

令 $c=0.4,\ r_0=0.31,\ D_0=1-\sqrt{1-c}$，取
$$
 f(r)=\int_0^r\min(1,\sqrt{s/r_0})\,ds,\qquad y_i=\sqrt c\, f(|z_i|),
 \qquad \mathcal V=\sum_i(y_i-\bar y)^2 .
$$
这里 $f$ 在 $r\le r_0$ 时为 $2r^{3/2}/(3\sqrt{r_0})$，之后为 $r-r_0/3$。令 $\ell'=\sqrt{\ell^2-(y_i-y_j)^2}$，则 $\ell'\ge\sqrt{1-c}\,\ell$，且由 (5)
$$
 D'=\sum b(\ell')^2\le1-0.15\,\mathcal V. \tag{6}
$$

**环内损失。** 单环仍以原始读数定义 $a,h,q,u$。令 $R_e=|z_j-e^{2\mathrm ih}z_i|^2$，记 $r_i=|z_i|$。取复乘积 $\overline{(z_j-z_i)}e^{-\mathrm ih}(z_j-e^{2\mathrm ih}z_i)$ 的虚部，得
$$
 |r_j^2-r_i^2|\sin h\le\ell\sqrt{R_e},\qquad |r_j-r_i|\le\sqrt{R_e}.
$$
由积分柯西，$(f(r_j)-f(r_i))^2\le (r_i+r_j)(r_j-r_i)^2/(2r_0)$。结合 $f$ 为 1-Lipschitz，逐边有
$$
 \ell-\ell'\le D_0\min\left(\ell,\frac{R_e}{2r_0\sin h}\right),\qquad
 \ell^2-(\ell')^2\le c\min(\ell^2,R_e).
$$
零步也成立。记 $L'=\sum\ell',\ E'=\sum(\ell')^2$，$Y_u=p_h\sqrt{1+u}$。用 (1) 和 $L/(2a\sin h)\ge Y_u/\sqrt q$ 得
$$
 \frac{L'}{2a\sin h}\ \ge\
 Y_u-D_0\min(Y_u,u/r_0)+\sqrt{1-c}\,p_h(1-q)/2,
 \qquad \frac{E'}{4a\sin^2 h}\ \ge\ 1-c\min(1,u). \tag{7}
$$
第一式用 $v\mapsto v-D_0\min(v,u/r_0)$ 的最小斜率为 $\sqrt{1-c}$，以及 $q^{-1/2}-1\ge(1-q)/2$。

**环外振幅。** 置 $\delta=1-q$，
$$
 \mathcal V_n^0=\frac{c n(10-n)}{10}f(1/\sqrt n)^2.
$$
则
$$
 \mathcal V\ge\mathcal V_n^0-
 c\left(2\delta+\frac{2}{3\sqrt{r_0}}\delta^{3/4}\right). \tag{8}
$$
具体地，$\mathcal V$ 为减常数后的平方和最小值。对环内外两组分别取欧氏范数，用反三角不等式后最小化该常数，得 $\mathcal V\ge(\sqrt{10-n}\,\|y_C\|-\sqrt n\,\|y_{C^c}\|)^2/10$。函数 $v\mapsto f(\sqrt v)^2$ 凸，按分段公式求导可见。环内范数除以 $\sqrt c$ 后至少是 $\sqrt n f(\sqrt{q/n})\ge\sqrt n f(1/\sqrt n)-\delta$。环外相应范数至多为 $2\delta^{3/4}/(3\sqrt{r_0})$，因 $f(r)\le 2r^{3/2}/(3\sqrt{r_0})$。代入下界时先取正部再平方，使用 $(a-b)_+^2\ge a^2-2ab$、$\sqrt n f(1/\sqrt n)\le1$ 和 $2\sqrt{n(10-n)}\le10$，即得 (8)。

## 6　十态矛盾及标量认证

在 (2) 取 $\beta=20.4,\ \gamma=0,\ x_0=0.594,\ l=\ell'$。令 $\rho_0=1.22,\ k=0.15\beta/\rho_0=153/61$，并令
$$
 G_*(h,u)=\frac{U[Y_u-D_0\min(Y_u,u/r_0)]+2V\sin h\,[1-c\min(1,u)]}{\cos h}.
$$
由 (7)、(8) 有
$$
 \frac{UL'+VE'}{A_C}+k\mathcal V
 \ge G_*(h,u)+k\mathcal V_n^0-0.003 . \tag{9}
$$
确实，$p_h/\cos h\ge\sqrt{2\pi}>2.5$，这是由 $\tan h\ge h$ 及 $h/(1+h^2)\le1/2$ 得到的。(7) 的最后一项贡献至少 $7.1\delta$。式 (8) 乘 $k$ 的损失不超过 $2.1\delta+1.25\delta^{3/4}$。二者之差至少 $-0.003$，对 $\delta^{1/4}$ 的四次式直接取极小值即可。

程序的 radial 检查给出
$$
 G_*(h,u)+k\mathcal V_n^0-0.003>10\rho_0+\beta/\rho_0
 \qquad (\eta\le h<\pi/2,\ u\ge d(h)). \tag{10}
$$
只需检查一维区间。固定 $h$，按两个最小值的切换点分段，每段分子是凹函数，最后一段递增。故只需检查 $u=d(h)$、$u=1$ 及
$$
 u=\frac{v^2+\sqrt{v^4+4v^2}}2,\qquad v=r_0 p_h .
$$
后两项即使小于 $d(h)$ 也一并检查。程序将 (3)、(10) 乘 $\cos h$，在闭区间 $[\eta,\pi/2]$ 直接检验严格正余量。

由 (9)–(10)，每条环的成本面积比严格超过 $10\rho_0+\beta(1-0.15\mathcal V)/\rho_0$。因 $0\le\mathcal V\le1$，函数 $10\rho+\beta(1-0.15\mathcal V)/\rho$ 在 $[1.22,1.26]$ 上递减。用 (2) 按正流环加权，并在 $D'$ 中保留零净流边，得到
$$
 S+\beta D'\ge [10\rho+\beta(1-0.15\mathcal V)/\rho]W
 =10\rho^2+\beta(1-0.15\mathcal V).
$$
这与 (6) 和 $S<10\rho^2$ 矛盾。定理得证。

**计算范围。** 区间程序用 $10^{22}$ 为分母的整数端点向外舍入。由 $\pi=4(\arctan(1/2)+\arctan(1/3))$ 和交错级数夹住圆周率。三角函数用区间中点的 35 阶泰勒多项式及 1-Lipschitz 性，反双曲正切用 140 项正级数和几何尾界。每个初始角区间递归二分，只有整段正余量才接受。输出的最小数是乘余弦后各叶区间的下界再乘 $10^9$ 向下取整，不能当作实际最小值。未做端到端形式化，也没有最优阈值声明。
