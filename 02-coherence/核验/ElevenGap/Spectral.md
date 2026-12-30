# 谱约束与最小环定位

[主命题](README.md)的新证段假设 $1.29\le\rho\le1.35$，反设 $g=1$、$Y\le1$。缩放为 $r=1$，取 $\sum|z_i|^2=1$。置 $A=-Q$，$Az=(1-\mathrm i\rho)z$，故 $\sum z_i=0$。对各无向边任选方向 $i\to j$，记
$$
 b_e=(k_{ij}+k_{ji})/2,\quad J_e=k_{ij}-k_{ji},\quad x_e=J_e/(2b_e),
 \quad l_e=|z_i-z_j|,\quad [u,v]=\operatorname{Im}(\bar u v).
$$
由本征方程和守恒，
$$
 S=11\sigma=4\sum b_e x_e\operatorname{atanh}x_e\le11\rho^2,
 \qquad D=\sum b_e l_e^2=1,\qquad W=\sum J_e[z_i,z_j]=\rho.
$$

## 1　按环约束矩阵迹

在常数正交补上记 $B=(A+A^*)/2>0,\ K=(A-A^*)/2$，本征值为 $a_j+\mathrm i b_j$。设
$$
 M=\operatorname{tr}(K^*B^{-1}K),\qquad
 \Delta=M-\sum_j b_j^2/a_j .
$$
按[净流环分解](../DominanceLower/README.md)第 4 节，将正向净流分解为带权简单环 $\mathcal C$，流量 $j_{\mathcal C}$，环长 $n$。由分环减去常数投影，
$$
 M\le\sum_{\mathcal C}j_{\mathcal C}(1-2/n)
          \sum_{e\in\mathcal C}|x_e|.
$$
取 $\theta=3/2$，$\epsilon=\theta(1/2-1/n)\le5/8$，$F(x)=\operatorname{atanh}x-\epsilon x$。对 $\beta>0,\ 0<x_0<1$ 置
$$
 l_0=2x_0\sqrt{F'(x_0)/\beta},\quad
 U=4F(x_0)/l_0,\quad V=2(x_0 F'(x_0)-F(x_0))/l_0^2.
$$
则
$$
 H_{\beta,\epsilon}(l):=\inf_{0<x<1}(2F(x)+\beta l^2/(2x))
      \ge Ul+Vl^2 . \tag{1}
$$
这里把上引第 3 节的 $\epsilon$ 范围扩至 $5/8$。沿用其凸性判据，令 $u=x^2$，
$$
 [1-\epsilon(1-u)^2]\frac{\operatorname{atanh}x}{x}
   -(1-\epsilon+2\epsilon u)
 \ge u(1/8-2u/15+2u^2/21)>0.
$$
前三级取系数下界，四次及以上系数均非负。右侧括号的判别式为负，故原切线及配方仍成立。

对有向面积 $A_{\mathcal C}=\sum [z_i,z_j]>0$ 的环，写 $L=\sum l_e,\ E=\sum l_e^2,\ e=\pi/n$，
$$
 h=\arctan(E/(2A_{\mathcal C})),\quad a=A_{\mathcal C}/\sin(2h),\quad
 m=\left(\frac{\sin(h-e)\sin(2e-h)}{\sin e\sin(2e)}\right)_+ .
$$
上引第 2 节给出 $h\ge e,\ a\le1/(1+m),\ E=4a\sin^2h,\ L\ge2\sin h\sqrt{a\pi/h}$。[geom.py](geom.py) 的 angular 对 $\beta=12.2$ 及 $n=3,\ldots,11$ 的 $[e,\pi/2]$ 逐段选 $x_0\in\{.32,.33,\ldots,.80\}$ 使
$$
 U\sqrt{(1+m)\pi/h}+2V\sin h>16.046\cos h.
$$
因此 $\sum H_{\beta,\epsilon}(l_e)\ge16.046 A_{\mathcal C}$。非正面积环也满足此式，零净流边保留非负的 $b_e l_e^2$。合并得 $S-1.5M+12.2D\ge16.046 W$。保留指定共轭对，故
$$
 0\le\Delta\le\delta(\rho):=
 (8\rho^2+12.2-16.046\rho)\,2/3\le\delta(1.35)<3.413 . \tag{2}
$$
非负性见下一节。$\delta$ 在新证段递增。


## 2　保留衰减率及幂迹的 Schur 估计

取任一单位向量 $f\perp\mathbf1$，记 $c_f=f^*Bf,\ l_f=\|Kf\|$。在常数正交补取复酉 Schur 基，使 $A$ 上三角且调列相位使 $f_i\ge0$。令
$$
 p_i=f_i^2,\quad x_i'=\sum_{j<i}p_j+p_i/2,\quad
 G_{ij}=f_i f_j\operatorname{sgn}(j-i),\quad
 L=\operatorname{diag}(\mathrm i b_i/a_i),\quad
 W_0=\sum b_i^2 p_i/a_i.
$$
由配方，$M\ge2\operatorname{Re}\operatorname{tr}(X^*K)-\operatorname{tr}(X^*BX)$。用 $X=L$ 得 $\Delta\ge0$。用 $X=L-sG$，$s>0$，代入[有序 Schur 恒等式](../ElevenGeneral/Spectral.md)的式 (3) 第一行，保留 $\sum a_i p_i^2$，得
$$
 \Delta\ge 2s(1-c_f+W_0)
   -s^2(c_f-\sum a_i p_i^2)
   -2s l_f\sqrt{s^2/3+W_0}. \tag{3}
$$
这里用到 $a_i\ge1$，$(Gf)_i=(1-2x_i') f_i$，故 $\|Gf\|^2\le1/3$，且 $Gf$ 为实向量、$Lf$ 为纯虚向量。

令 $\tau$ 为指定共轭对所占 $p_i$ 之和，$H$ 为余下八个 $1/a_i$ 之和，$\xi=\sum(a_i-1)$。则
$$
 W_0\ge\rho^2\tau,\qquad
 \sum a_i p_i^2\ge\tau^2/2+(1-\tau)^2/H .
$$
回到原状态基，$A$ 此处包含常数方向。利用 $A_{ij}A_{ji}\ge0$ 和 $\sum(a_i-1)^2\le\xi^2$ 得
$$
 \frac{(10+\xi)^2}{11}\le\sum_i A_{ii}^2
     \le\operatorname{tr} A^2=\sum_{j=1}^{10}(a_j^2-b_j^2)
     \le10+2\xi+\xi^2-2\rho^2 .
$$
右端减左端随 $\xi\ge0$ 递增，$\xi=1.5,\ \rho=1.29$ 时仍负。因此 $\xi>1.5$。指定对实部均为 1，余下位置所占总增量为 $\xi$。由 $x\mapsto1/(1+x)$ 在非负半轴凸，增量都集中到一项给出和的上界，故 $H\le7+1/(1+\xi)<37/5$。在 (3) 取 $s=4$，用
$\sum a_i p_i^2\ge(5/37)(1-2W_0/\rho^2)$。
若 $l_f\le3$，则
$$
 (8-160/(37\rho^2))W_0-8 l_f\sqrt{16/3+W_0}
$$
在非负半轴递增，因 $8-160/(37\rho^2)>3\sqrt3$。取零处值得
$$
 \boxed{\Delta\ge 8+80/37-24 c_f-32 l_f/\sqrt3 .} \tag{4}
$$
若 $l_f>3$，右端负，结论仍成立。式 (3)、幂迹比较及带实际 $H$ 的估计也可用于更低相干比段，(4) 在此仅按新证段使用。

取 $n$ 点非空真子集 $I$，$\kappa=n(11-n)/11$，$C=\sum_{\partial I} b_e>0$，$f=(\mathbf1_I-n\mathbf1/11)/\sqrt\kappa$，有 $c_f=C/\kappa$。若 $\Delta\le\delta<8+80/37$ 且 $l_f\le C u/\sqrt\kappa$，则
$$
 \boxed{\frac1C\le\alpha_\delta(\kappa,u):=
 \frac{24/\kappa+32u/\sqrt{3\kappa}}{8+80/37-\delta}.} \tag{5}
$$
[配对](Pairs.md)给出 $u=\mathbb E_{\rm pair}\chi y$，或较粗的 $u=\sqrt{\mathbb E_{\rm edge} x_e^2}$。第一种选择可把 $\alpha_\delta$ 精确拆成配对均值。


## 3　环长筛选与二次几何界

以后 $\beta=25,\ \epsilon=0$，置
$$
 H(l)=H_{25,0}(l)=2(\operatorname{arsinh}u+u\sqrt{1+u^2}),\quad u=5l/2.
$$
按[十态几何证明](../TenState/Geometry.md)第 1 节，在十一点完全有向图中取正面积简单环的最小比
$$
 t=\min_{A_I>0}\frac{\sum_{e\in I}H(l_e)}{A_I}
     \le\frac{S+25D}{W}\le11\rho+25/\rho<\mathcal T=33.570 .
$$
首个不等式由净流分环与逐边极小化得到，末式由凸性查端点。令 $g_{ij}=H(l_{ij})-t[z_i,z_j]$，因无负费用环，可取势 $\phi$ 使 $g_{ij}\ge\phi_i-\phi_j$，最小环逐边取等。最小环可能包含实际网络没有的边。以后按环顺序用 $0,\ldots,n-1$ 编号，$\phi$ 在环上取均值零。写
$$
 r_0=1/\sqrt n,\quad c_k=r_0\sum_{j=0}^{n-1}z_j e^{-2\mathrm i kje},
 \quad s=\sin(2e),\quad e=\pi/n.
$$

沿用第 1 节的 $a,h,m$。若某角段有支撑使
$$
 U\sqrt{(1+m)\pi/h}+2V\sin h>\mathcal T\cos h,
$$
则该段不能出现。[geom.py](geom.py) 对 $n=3,\ldots,11$ 还在 $n=11$ 的部分角段用以下补充。由所有选定的支撑得
$$
 a\ge a_0=\max_{U,V}
   \frac{U^2\pi}{h(\mathcal T\cos h-2V\sin h)^2}
$$
其中仅取分母内括号严格正的项，空集取 0。若 $a_0>1$ 则排除。否则设 $e<h<3e$，$d_*=\min(\sin^2(h-e),\sin^2(3e-h))>0$。[环几何恒等式](../DominanceLower/README.md)第 2 节第三式用傅里叶系数写为
$$
 \sum_k\sin^2(ke-h)|c_k|^2
    =\sin^2 h(\sum_k|c_k|^2-a).
$$
十一点全在环上，故 $\sum |c_k|^2=1$。除 $k=2$ 外的权均至少 $d_*$，于是 $|c_2|^2\ge1-\sin^2 h(1-a_0)/d_*$。投影环边到第二谐波，$L\ge2\sqrt{11}\sin(2e)|c_2|$。若有支撑满足
$$
 U L+4V\sin^2h-2\mathcal T\sin h\cos h>0,
$$
则 $UL/a\ge UL$ 给出矛盾。

余下仅 $n=6,7,8$。共同旋转使 $c_1=c\ge0$，令 $v=\|z_{I^c}\|,\ Z=|c_0|$，以及
$$
 W_k=\frac{\sin^2((k-1)e)}{\sin^2 e}
       +\ell\frac{\sin(ke)\sin((k-1)e)}{\sin e},
 \qquad R^2=\sum_{k=2}^{n-1}W_k|c_k|^2 .
$$

| $n$ | $T$ | $d$ | $\ell$ | $w$ | $c_{\min}$ | $m_v$ |
|---:|---:|---:|---:|---:|---:|---:|
|6|32.620|12.390|.680|1.588|.960|−10.500|
|7|32.384|13.375|−.213|.833|.945|−10.160|
|8|32.810|14.310|−.915|.352|.921|−9.700|

用 [High.md 第 3 节](../ElevenState/High.md) 的推导，将 $\beta$ 换成 25，取 (1) 中 $l_0=2r_0\sin e$ 的 $U,V$。具体地，设 $p=1-a,\ w'=\sin^2(h-e)/\sin^2e,\ m'=\sin h\sin(h-e)/\sin e$。相邻内积展开给
$$
 p+a(w'+\ell m')=v^2+Z^2+R^2,\qquad
 p+a(w'-m'/s)\ge v^2+Z^2 .
$$
程序将
$$
 \frac{U\sqrt{\pi/h}}{\cos h\sqrt{1-p}}+2V\tan h
    -T-d[p+a(w'+\ell m')]-5[p+a(w'-m'/s)]^2
$$
在 $p_m=m/(1+m)$ 处取二阶泰勒下界，$p\ge p_m$ 时第一项的三阶导数为正，其余至多二次。对 $y=p-p_m\ge0$ 的所得二次式 $Ay^2+By+C$ 验证 $A,C>0,\ 4AC>(-B)_+^2$。由此
$$
 \boxed{t>T+d(v^2+Z^2+R^2)+5(v^2+Z^2)^2.} \tag{6}
$$
[matrices.py](matrices.py) 核对 $W_k>w$，$v,Z,R<.30$，$c\ge\sqrt{1-v^2-Z^2-R^2/w}>c_{\min}$。全局零均值另给 $nZ^2\le(11-n)v^2$。七点环由 $T+d(10/\mathcal T)^2>\mathcal T$ 得 $v<10/\mathcal T$。

