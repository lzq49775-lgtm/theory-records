# 最小环、傅里叶预算和顶点势

沿用[定理与谱引理](README.md)的十态反设，$r=1$。取复后向本征向量 $z$，$Az=(1-\mathrm i\rho)z$，归一化为 $\sum_i |z_i|^2=1$。均匀稳态给出 $\sum_i z_i=0$。用 $[a,b]=\operatorname{Im}(\bar a b)$ 表示有向面积，$l_e=|z_i-z_j|$。则
$$
 S=10\sigma=4\sum_e b_e u_e\operatorname{atanh}u_e<10\rho^2,\quad
 \sum_e b_e l_e^2=1,\quad \sum_e J_e[z_i,z_j]=\rho .
$$

## 1　选择使约束恰好取等的环

定义
$$
 H(l)=\inf_{0<u<1}\left(2\operatorname{atanh}u+\frac{14l^2}{2u}\right)
 =2(\operatorname{asinh}y+y\sqrt{1+y^2}),\qquad y=\sqrt{14}\,l/2 .
$$
对任意正面积简单有向环 $I$，置 $A_I=\sum_{i\to j\in I}[z_i,z_j]$。在全部十点的完全有向图上取
$$
 t=\min_{I:A_I>0}\frac{\sum_{e\in I}H(l_e)}{A_I},
 \qquad g_{ij}=H(l_{ij})-t[z_i,z_j] .
$$
实际正净流守恒，分解后至少有一条正面积环。逐边下界随环相加给 $S+14\ge t\rho$。故
$$
 t<10\rho+14/\rho\le24 \quad(1\le\rho\le1.26).
$$
最后一步由凸性查两端。每一环的 $g$ 和都非负，包括非正面积环。

固定任一最小环，沿正向记其顶点为 $0,\ldots,n-1$，下标按 $n$ 循环。存在实顶点势满足
$$
 g_{ij}\ge\phi_i-\phi_j\quad\text{对所有点对},\qquad
 g_{j,j+1}=\phi_j-\phi_{j+1},\qquad \sum_{j\in I}\phi_j=0. \tag{2}
$$
取从各点到一个固定点的最短路长度，利用无负环即可。最小环费用和为零，所以其中每条边都紧。减去环上势均值后，(2) 在环上唯一确定，尤其
$$
 \phi_0=\sum_{j=0}^{n-1} t_j g_{j,j+1},\qquad
 t_j=\frac{n-1-2j}{2n},\qquad \tau=\frac{n-1}{2n}.
$$
把任何一个环顶点编为 0 均可使用该式。

## 2　长度筛选和第一谐波之外的总成本

写 $A_I=A_c$，$E=\sum_I l_e^2,\ L=\sum_I l_e$。置
$$
 \eta=\pi/n,\quad s=\sin(2\eta),\quad
 h=\arctan(E/(2A_c)),\quad a=A_c/\sin(2h),\quad p=1-a .
$$
[已有几何引理](../DominanceLower/README.md)第 2–3 节给
$$
 h\ge\eta,\qquad E=4a\sin^2h,\qquad
 L\ge2\sin h\sqrt{a\pi/h},\qquad
 p\ge p_m=\frac{\delta}{1+\delta},\quad
 \delta=\max\left(0,\frac{\sin(h-\eta)\sin(2\eta-h)}
 {\sin\eta\sin(2\eta)}\right).
$$
另对任意 $0<x_*<1$ 取
$$
 l_*=\frac{2x_*}{\sqrt{14(1-x_*^2)}},\quad
 U=\frac{4\operatorname{atanh}x_*}{l_*},\quad
 V=\frac{2(x_*/(1-x_*^2)-\operatorname{atanh}x_*)}{l_*^2}.
$$
有 $H(l)\ge Ul+Vl^2$，在 $l_*$ 取等，因而
$$
 t\ge \frac{B}{\sqrt{1-p}}+W,\qquad
 B=U\sqrt{\pi/h}/\cos h,\quad W=2V\tan h. \tag{3}
$$
后文的固定 $U,V$ 取 $l_*=2\sin\eta/\sqrt n$。筛选时还可同时使用其他切点。

令 $c_k=n^{-1/2}\sum_{j=0}^{n-1}z_j e^{-2\mathrm i k j\eta}$，用 $k=n$ 代表 $k=0$。记 $v=\|z_{I^c}\|_2$。由 Parseval 和相邻内积和为 $1-v^2-E/2+\mathrm i A_c$，有
$$
 \sum_{k=1}^n \sin^2(k\eta-h)|c_k|^2=\sin^2h(1-v^2-a).
$$

**筛选。** [constants.py](constants.py) 的 geometry 用 $p\ge p_m$ 逐段检验 (3)。对 $n=3,4,9$ 得 $t>24$。十点时，还要处理 $.55<h<.67$ 中靠近第二谐波的区间。此时 $v=0$，令 $w=\min_{k\ne2}\sin^2(k\eta-h)$。由 $t<24$ 可得
$$
 a\ge a_0=\max_{U,V}\frac{U^2\pi/h}{(24\cos h-2V\sin h)^2},
 \qquad
 |c_2|^2\ge 1-\sin^2h(1-a_0)/w .
$$
只在分母底数为正的区间使用。将边增量投影到第二谐波，
$L\ge2\sqrt n\sin(2\eta)|c_2|$。程序查得 $UL+4V\sin^2h-48\sin h\cos h>0$，其中 $L$ 代入该下界。后两项之和若负，则再乘 $a\le1$ 只会增大。若非负则直接有 $UL+VE>24A_c$。十点环同样排除。

**其余四个环长。** 定义
$$
 a_k=\frac{\sin^2((k-1)\eta)}{\sin^2\eta},\qquad
 h_k=\frac{\sin(k\eta)\sin((k-1)\eta)}{\sin\eta},
$$
$$
 P=v^2+\sum_k a_k|c_k|^2
   =p+(1-p)\frac{\sin^2(h-\eta)}{\sin^2\eta},\qquad
 D=\sum_k h_k|c_k|^2
   =(1-p)\frac{\sin h\sin(h-\eta)}{\sin\eta}. \tag{4}
$$
两式均由相邻内积的实、虚部得到。第一式保留偏角二次项，在 $h\ne\eta$ 时不能把 $P$ 写成 $p$。由于
$$
 a_k-h_k/s=\frac{\sin((k-1)\eta)\sin((k-2)\eta)}{2\cos\eta\sin^2\eta}\ge0
 \quad (2\le k\le n)
$$
且 $a_n=1,h_n=0$，有 $P-D/s\ge v^2+|c_0|^2$。

下表各列除 $\ell$ 外，依次对应 [table.txt](table.txt) 每行整数除以 1000。$T$ 是支撑高度的下界，$t$ 为真实最小值。

| $n$ | $\ell$ | $T$ | $d$ | $w$ | $w_r$ | $C_r$ | $b_2$ | $A_r$ | $m_2$ | $m_v$ | $q_r$ | $j_r$ | $s_+$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|5|1.0940|23.650|9.144|2.040|3.658|.319|.430|1.741|−7.68|−8.23|−2.25|3.30|.952|
|6|.0875|23.073|9.756|1.075|3.075|.384|1.342|1.517|2.73|−8.00|−1.60|1.89|.867|
|7|−.6505|23.285|10.394|.491|2.104|.443|1.725|1.364|8.81|−7.69|−.92|2.81|.782|
|8|−1.2496|23.853|11.014|.116|1.281|.508|1.764|1.259|12.12|−7.37|.87|4.99|.708|

对 $n=5,6,7,8$，在不能由 $t>24$ 直接排除的角区间，验证
$$
 B/\sqrt{1-p}+W \ >\ T+d(P+\ell D)+5(P-D/s)^2. \tag{5}
$$
固定 $h$，$P,D$ 对 $p$ 仿射。在 $p_m$ 处对 $(1-p)^{-1/2}$ 取二阶泰勒下界，三阶导数正。两侧之差从下方由 $a' y^2+b'y+c'$ 控制，$y=p-p_m\ge0$。程序的 triangle_cert 查 $a',c'>0$ 且 $4a'c'>(-b')_+^2$。整个角区间自适应二分，端点均向外取整。

共同旋转令 $c_1=c\ge0$。以下采用非负标量
$$
 x=|c_2|,\quad Z=|c_0|,\quad
 W_k=a_k+\ell h_k,\quad
 R^2=\sum_{k=3}^{n-1}W_k|c_k|^2 .
$$
有 $W_2\ge w,\ W_k\ge w_r$ 对 $3\le k<n$。故
$$
 \boxed{t>T+d(v^2+Z^2+w x^2+R^2)+5(v^2+Z^2)^2,}\tag{6}
$$
$$
 c\ge c_-=\sqrt{(1-v^2-Z^2-x^2-R^2/w_r)_+}.
$$
又由零均值，$nZ^2\le(10-n)v^2$。代入 (6) 可得 $v<.305,\ x<.43,\ Z<.25,\ R<.33$。后续有限覆盖只在证实 $c_->.9$ 后才接受相应参数盒，其他盒继续拆分或由必要条件排除。

## 3　分离常数频率、线性势和二次势

置 $r_0=1/\sqrt n$，$\delta_0=r_0 c_0$，
$$
 y_j=z_j-\delta_0=r_0 c\,e^{2\mathrm i j\eta}+e_j,\qquad
 e_j=r_0\sum_{k=2}^{n-1}c_k e^{2\mathrm i k j\eta}.
$$
若用 $y$ 的边费用确定零均值势 $\phi^\circ$，则
$\phi_j=\phi_j^\circ+t[\delta_0,y_j]$，因为平移不改变环总面积。设
$$
 L_0=2\sqrt n\sin\eta\,U,\quad
 T_0=(L_0+4V\sin^2\eta)/s,\quad
 B_j=e^{-\mathrm i(2j+1)\eta}(-\mathrm i)(y_{j+1}-y_j).
$$
固定切点的 $T_0$ 为单位范数正多边形的真实费用面积比。把非负余项写作
$$
 R_j=H(|B_j|)-U\operatorname{Re} B_j - V|B_j|^2,\qquad
 M=\sum_j R_j=t A_c-VE-L_0 c .
$$
下标 $j$ 的 $R_j$ 是边余项，无下标的 $R$ 是傅里叶加权范数。展开 $A_c,E$ 并用 $1-c=(1-c^2)/(1+c)$，有
$$
 M\le(t-T_0)s+m_v(v^2+Z^2)+m_2 x^2+\sum_{k=3}^{n-1} m_k |c_k|^2 ,
$$
其中对 $3\le k<n$ 用
$$
 m_k=t(\sin(2k\eta)-s)-4V(\sin^2(k\eta)-\sin^2\eta)+L_0/1.9 .
$$
同一表达式在 $k=2,n$ 分别由表中 $m_2,m_v$ 上界。这里 $c\ge.9$。

从 $\phi_0^\circ$ 中先去掉 $\sum t_j R_j$。剩余部分对 $e$ 恰为常数、一次、二次多项式。常数部分因 $\sum t_j=0$ 而消失。记
$$
 G_1=U+4Vr_0 c\sin\eta,\quad
 X=G_1\sin\eta-tr_0 c s,\quad
 Y_0=G_1\cos\eta-tr_0 c\cos(2\eta).
$$
若 $\xi_j+\mathrm i\zeta_j=e_j e^{-2\mathrm ij\eta}$，一次边费用为 $X(\xi_j+\xi_{j+1})+Y_0(\zeta_{j+1}-\zeta_j)$。求势差的逆时，频率 $f=k-1$ 的乘子为 $\mathrm i(X\cot(f\eta)+Y_0)$。故势在点 0 的一次项为 $-\sum_{k=2}^{n-1}p_k\operatorname{Im}c_k$，其中 $p_k=r_0(X\cot((k-1)\eta)+Y_0)$。程序检查
$$
 |p_2|\le b_2,\quad \sum_{k=3}^{n-1}p_k^2/W_k\le A_r^2,\quad
 \sum_{k=3}^{n-1}r_0^2/W_k\le C_r^2.
$$
对 $t,c$ 分别仿射的量取范数后只需查 $t=T,24$ 和 $c=.9,1$ 各组合。

二次项的 Hermitian 矩阵记为 $\mathcal Q$。对 $a=(c_2,\ldots,c_{n-1})$ 有
$$
 a^*\mathcal Q a
 =\sum_j t_j\big(V|e_{j+1}-e_j|^2-t[e_j,e_{j+1}]\big).
$$
系数取共轭相当于把 $e_j$ 换成 $\overline{e_{-j}}$。反序和共轭使面积项保持符号，边权 $t_{n-1-j}=-t_j$，故二次型反号。这证明矩阵纯虚、对角为零。写 $K=\{3,\ldots,n-1\}$，程序按上式累加虚部并验证
$$
 4\sum_{k\in K}|\mathcal Q_{2k}|^2/W_k \le j_r^2,\qquad
 \mathcal Q_{KK}+\tau\operatorname{diag}(m_k)_{K}
 \preceq q_r\operatorname{diag}(W_k)_{K}.
$$
第一项为范数界，第二项为仿射矩阵不等式，查两个 $t$ 端点即可。对 $-\mathcal Q$ 同样成立。用实分块矩阵逐次取正主元的 Schur 补，所有主元下端点均为正。

因此，把 $\sum t_j R_j$ 的绝对值先粗估为 $\tau M$ 后，势中除一次项外的贡献的绝对值至多为
$$
 P_b=\tau\big((t-T)s_++m_v(v^2+Z^2)+m_2 x^2\big)+q_r R^2+j_r R x . \tag{7}
$$
这里 $T_0>T,\ s_+\ge s$，即使 $t<T_0$，仍可用 $(t-T)s_+$ 作上界。

## 4　七态环的横向余量

当 $n=7$ 时要改进 $\tau M$。由 (6) 之前的 (5) 及傅里叶反演，
$$
 |B_j|\le 2r_0\left(\sin\eta+\sqrt{\frac{24-T}{d}
 \sum_{k=2}^{n-1}\frac{\sin^2(k\eta)}{W_k}}\right)<.625.
$$
故 $R_j\ge U(|B_j|-\operatorname{Re}B_j)\ge U(\operatorname{Im} B_j)^2/1.25$，对零步也成立。

记 $Y_j=\operatorname{Im} B_j$，$\theta_j=(2j+1)\eta$，
$f_j=(\sin\theta_j,\cos\theta_j)^\top$。由
$B_j=2r_0\sum_{k=1}^{n-1}\sin(k\eta)c_k e^{\mathrm i(k-1)\theta_j}$ 及 $c_1$ 为实数，
$$
 \sum_jY_j=0,\qquad
 \sum_j Y_j f_j=\sqrt n\,s\,(\operatorname{Re}c_2,\operatorname{Im}c_2)^\top.
$$
频率 $-1$ 对应常数读数，取差后消失。对 $d_j=\tau-t_j=j/n$，定义
$$
 G=\sum_{j=1}^{n-1}(f_j-f_0)(f_j-f_0)^\top/d_j,\qquad
 G\prec \frac{U n s^2}{1.25}
       \operatorname{diag}(1/2.1,1/.85).
$$
最后的不等式由二阶行列式检查。将 $f_j$ 减去 $f_0$，用加权柯西，或最小化具有上述两个矩约束的 $\sum d_jY_j^2$，得
$$
 \sum_j d_j R_j\ \ge\
  2.1(\operatorname{Re}c_2)^2+.85(\operatorname{Im}c_2)^2 .
$$
改取 $d_j=\tau+t_j$ 时，作 $j\mapsto n-1-j$，$f_j$ 的第一坐标反号，矩阵界不变。因此 $\big|\sum t_jR_j\big|$ 至多为 $\tau M$ 减去这一余量。将其写成 $2.1x^2-1.25(\operatorname{Im}c_2)^2$，最后的平方上界用 $x|\operatorname{Im}c_2|$。统一置
$$
 P_*=\max(0,P_b-2.1x^2\,\mathbf1_{n=7}),\qquad
 b_*=b_2+1.25x\,\mathbf1_{n=7}.
$$
于是
$$
 |\phi_0^\circ|\le
 P_*+b_*|\operatorname{Im}c_2|+
 \left|\sum_{k=3}^{n-1}p_k\operatorname{Im}c_k\right| .\tag{8}
$$
对每个端点以该点为 0 重排，并把整体相位转回 $c_1\ge0$，所有标量 $x,Z,v,R$ 均不变。下一步在[跨割证明](Cuts.md)中把 (8) 的虚部与同一傅里叶系数的实部合并。
