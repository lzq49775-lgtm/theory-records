# 十一态高相干比段的慢谱证明

本节证明[定理](README.md)第一项。所有小数代表有理数。所用的十态引理中，几何部分依赖单环长度，矩阵部分依赖所取空间的维数。这里写出十一态所用参数、不同的傅里叶估计以及复算方法。

## 1　记号及通用谱判据

缩放到 $r=1$，归一化 $\sum|z_i|^2=1$。在 $\mathbf1^\perp$ 上置 $A=-Q=B+K$，$B$ 为正定自伴部分，$K$ 为反自伴部分。由均匀稳态，$\sum z_i=0$。每条存在的无向边任选方向，记
$$
 b_e=(k_{ij}+k_{ji})/2,\quad J_e=k_{ij}-k_{ji},\quad
 x_e=J_e/(2 b_e),\quad l_e=|z_i-z_j|,\quad [u,v]=\operatorname{Im}(\bar u v).
$$
假定 $Y\le1$。本征方程及稳态给
$$
 S=11\sigma=4\sum b_e x_e\operatorname{atanh}x_e\le 11\rho^2,\qquad
 D=\sum b_e l_e^2=1,\qquad W=\sum J_e[z_i,z_j]=\rho .
$$
对于一个有 $n$ 个点的真非空子集 $I$，置
$$
 f=\mathbf 1_I-n\mathbf1/11,\quad \kappa=n(11-n)/11,\quad
 C=\sum_{\partial I} b_e,\quad q=\frac1C\sum_{\partial I} b_e x_e^2 .
$$

谱步骤同时用于下文的十维空间和[圆周情形](Circle.md)的八维压缩。对实矩阵 $A$ 或其所用压缩，以对应的 $B,K$ 和本征值 $a_j+\mathrm i b_j$ 定义
$$
 M_K=\operatorname{tr}K^*B^{-1}K,\qquad
 \Delta=M_K-\sum b_j^2/a_j .
$$
若维数为 $d$，$a_j\ge\gamma>0$ 且 $\Delta\le\delta$，取 $1<t_*<d,\ 0<h_*<1$ 满足
$$
 \frac1{t_*}+\frac{(d-1)^2}{d-t_*}>d+\frac\delta\gamma,\qquad
 t_*\left(\frac{d-t_*}{d-1}\right)^{d-1}>
 h_*^2\left(\frac{d-2h_*}{d-2}\right)^{d-2}.
$$
由[跨割谱引理第 2 节](../DominantReduction/README.md)，
$B+K^*B^{-1}K\succ(\gamma/t_*)I$ 且 $B$ 最小两个本征值之积大于 $(\gamma h_*)^2$。该节证明中单位对角矩阵的阶数换为 $d$，控制最大本征值和最小两个本征值时余项个数分别取 $d-1,d-2$，参见[任意维度的行列式比较](../DominanceLower/README.md)第 4 节。上面第一式取严格不等号，故允许下面的 $\alpha,p$ 取等。

若 $f$ 在该空间内，则 $\|f\|^2=\kappa$，$f^*Bf=C$。原空间的 $Kf$ 在割两侧分别零和，绝对值之和在每侧均至多 $C\sqrt q$，故总平方和至多 $C^2 q$。压缩后范数不会增加。若 $Kf\ne0$，将 $B$ 的二阶 Gram 行列式用于 $f/\sqrt\kappa$ 和任意 $y$，得到
$(C/\kappa)y^*By\ge p|(Kf)^*y|^2/\|Kf\|^2$。取上确界后以 $f$ 测试上述矩阵界，即有
$$
 \boxed{ C\left(1+\frac{C^2 q}{\kappa p}\right)>\alpha\kappa,\qquad
 0<\alpha\le\gamma/t_*,\quad 0<p\le(\gamma h_*)^2. } \tag{1}
$$
$Kf=0$ 时直接成立。

## 2　排除最高段及估计非正规代价

采用[按净流环分解的支撑](../DominanceLower/README.md)第 2–4 节。对长度 $n=3,\ldots,11$ 的环，以 $\theta\in\{0,.86\}$，$\epsilon=\theta(1/2-1/n)\le.36$，置
$$
 H_{\beta,\epsilon}(l)=\inf_{0<x<1}
 \left(2F(x)+\frac{\beta l^2}{2x}\right),\qquad
 F(x)=\operatorname{atanh}x-\epsilon x .
$$
在 $x_*$ 处取 $l_*=2x_*\sqrt{F'(x_*)/\beta}$，$U=4F(x_*)/l_*$，$V=2(x_* F'(x_*)-F(x_*))/l_*^2$，则 $H_{\beta,\epsilon}(l)\ge Ul+Vl^2$。记 $\eta=\pi/n$，
$$
 d_m(h)=\left(\frac{\sin(h-\eta)\sin(2\eta-h)}
 {\sin\eta\sin(2\eta)}\right)_+ .
$$
[constants.py](constants.py) 的 angle 对 $\eta\le h\le\pi/2$ 自适应细分，逐段找切点使
$$
 U\sqrt{(1+d_m(h))\pi/h}+2V\sin h>T'\cos h.
$$
下表前三行即全部环长通过的组合。正净流按环拆分，沿每个环对 $e_i+e_j$ 减去该环上的常数投影，得到 $M_K\le\sum_{\cal C}j_{\cal C}(1-2/n)\sum_{e\in{\cal C}}|x_e|$，其中 $j_{\cal C}$ 为环流量。因此 $S-\theta M_K+\beta D\ge T' W$。

| $\theta$ | $\beta$ | $T'$ | 适用段 |
|---:|---:|---:|---|
|0|42|44.2|$\rho\ge1.55$|
|.86|22|26.46|$1.35\le\rho\le1.45$|
|.86|27.5|30.24|$1.45\le\rho\le1.55$|

第一行保持 $b_e,z$，把所有净流乘 $1.55/\rho$。守恒与 $D=1$ 不变，$W'=1.55$，$S'\le(1.55/\rho)^2 S$。因 $11(1.55)+42/1.55<44.2$，矛盾。此处缩放后只用守恒和给定读数。因而十一态任一违反均有 $\rho<1.55$。

其余两行保留原矩阵及指定共轭对的贡献，查两个区间各自的端点得
$$
 \Delta \le ((11-2\cdot .86)\rho^2+\beta-T'\rho)/.86<3.72 .
$$
反设 $g\ge.95$。在 (1) 中用
$$
 d=10,\quad \gamma=.95,\quad\delta=3.72,\quad
 t_*=4.075,\quad h_*=.1413,\quad \alpha=.233,\quad p=.018 .
$$
所有标量不等式由 spectral 核对。

## 3　最小几何环与剩余频率

在所有十一点的完全有向图上按[最小环证明](../TenState/Geometry.md)第 1 节取
$$
 H=H_{30,0},\qquad t=\min_{I:A_I>0}
 \frac{\sum_{e\in I}H(l_e)}{A_I},\qquad A_I=\sum_{i\to j\in I}[z_i,z_j].
$$
最小值在简单环上取，允许选到实际图中不存在的边。正净流分解保证正面积环存在，且
$$
 t\le(S+30)/\rho\le 11\rho+30/\rho<37.073
$$
由凸性查 $1.35,1.55$。设 $g_{ij}=H(l_{ij})-t[z_i,z_j]$。每个环总费用非负，故有势 $\phi_i$ 使 $g_{ij}\ge\phi_i-\phi_j$，所选最小环上逐边取等。将环上势均值平移到零。以任一端点为 0 编号，得
$$
 \phi_0=\sum_{j=0}^{n-1}t_jg_{j,j+1},\quad
 t_j=(n-1-2j)/(2n),\quad \tau=(n-1)/(2n).
$$

[常数表](table.txt)每行对应 $n=6,7,8$ 之一，整数除以 1000 依次为
$T,d_0,\ell,w,C_r,A_r,m_v,Q_r,s_+$。该处 $d_0$ 是几何系数。令 $s=\sin(2\eta)$，$v=\|z_{I^c}\|$，$c_k=n^{-1/2}\sum_{j\in I}z_j e^{-2\mathrm ikj\eta}$，$Z=|c_0|$。共同旋转令 $c_1=c\ge0$。合并所有 $2\le k<n$ 的频率，取
$$
 W_k=\frac{\sin^2((k-1)\eta)}{\sin^2\eta}+
 \ell\frac{\sin(k\eta)\sin((k-1)\eta)}{\sin\eta},\qquad
 R^2=\sum_{k=2}^{n-1}W_k|c_k|^2 .
$$

程序继续取 $\beta=30,\epsilon=0,T'=37.073$ 筛选。全部环长中仅 $n=6,7,8$ 有未通过的角区间。在这些区间中依照[最小环证明](../TenState/Geometry.md)第 2 节式 (3)–(5)，固定 $l_*=2\sin\eta/\sqrt n$ 及相应 $U,V$。具体地，令 $h=\arctan(\sum l_e^2/(2A_I))$，$p_0=1-A_I/\sin(2h)$，
$$
 P=p_0+(1-p_0)\frac{\sin^2(h-\eta)}{\sin^2\eta},\qquad
 D_0=(1-p_0)\frac{\sin h\sin(h-\eta)}{\sin\eta}.
$$
由相邻内积展开，$P+\ell D_0=v^2+Z^2+R^2$，$P-D_0/s\ge v^2+Z^2$。证明
$$
 t\ge\frac{U\sqrt{\pi/h}}{\cos h\sqrt{1-p_0}}+2V\tan h
   >T+d_0(P+\ell D_0)+5(P-D_0/s)^2
$$
时，将 $(1-p_0)^{-1/2}$ 在下界 $p_m=d_m/(1+d_m)$ 处取二阶泰勒下界。程序验证两侧差的下界为 $a'y^2+b'y+c'$，$y=p_0-p_m\ge0$，其中 $a',c'>0$ 且 $4a'c'>(-b')_+^2$。从而
$$
 \boxed{t>T+d_0(v^2+Z^2+R^2)+5(v^2+Z^2)^2 .}\tag{2}
$$
各 $W_k>w>0$。由 (2) 与 $t<37.073$ 得 $v,Z,R<.27$，$c\ge c_-=\sqrt{1-v^2-Z^2-R^2/w}>.94$，另有 $nZ^2\le (11-n)v^2$。

## 4　联合势界

下文使用[十态几何证明第 3 节](../TenState/Geometry.md)的恒等展开。置 $r_0=1/\sqrt n$，
$y_j=z_j-r_0 c_0=r_0 c\,e^{2\mathrm i j\eta}+e_j$。记平移后的势为 $\phi^\circ$，于是 $\phi_j=\phi_j^\circ+t[r_0 c_0,y_j]$。置 $L_0=2\sqrt n\sin\eta\,U$，$T_0=(L_0+4V\sin^2\eta)/s>T$。先从费用中分离非负余项
$$
 H(l_j)-U\operatorname{Re}\big(-\mathrm i e^{-\mathrm i(2j+1)\eta}(y_{j+1}-y_j)\big)-Vl_j^2 .
$$
这些余项对势的绝对贡献至多为 $\tau(tA_I-V\sum l_j^2-L_0 c)$。用 $1-c=(1-c^2)/(1+c)$，括号上界为
$$
 (t-T_0)s+m_v(v^2+Z^2)+\sum_{k=2}^{n-1} m_k|c_k|^2,\qquad
 m_k=t(\sin(2k\eta)-s)-4V(\sin^2(k\eta)-\sin^2\eta)+L_0/1.94 .
$$
表内 $m_v$ 上界该表达式的 $m_n$。余项去掉后，$\phi_0^\circ$ 的常数项消失，一次项为 $-\sum_{k=2}^{n-1}p_k\operatorname{Im} c_k$。令 $G=U+4Vr_0c\sin\eta$，则
$$
 p_k=r_0((G\sin\eta-tr_0 c s)\cot((k-1)\eta)+G\cos\eta-tr_0 c\cos(2\eta)).
$$
二次项为 $a^*\mathcal Q a=\sum_j t_j(V|e_{j+1}-e_j|^2-t[e_j,e_{j+1}])$，$a=(c_2,\ldots,c_{n-1})^\top$。系数共轭使二次项反号，所以 Hermitian 矩阵 $\mathcal Q$ 为纯虚矩阵。

本次用完整剩余频率矩阵，直接检验
$$
 \sum_{k=2}^{n-1}r_0^2/W_k\le C_r^2,\qquad
 \sum_{k=2}^{n-1}p_k^2/W_k\le A_r^2,\qquad
 \pm\mathcal Q+\tau\operatorname{diag}(m_k)\preceq Q_r\operatorname{diag}(W_k).
$$
只需查 $t=T,37.073$ 和 $c=.94,1$ 各组合，因一次项系数分别仿射，矩阵对 $t$ 仿射，正负号互为共轭。matrices 对实分块矩阵以正主元作 Schur 补。于是
$$
 |\phi_0^\circ|\le P_*+\left|\sum p_k\operatorname{Im}c_k\right|,\qquad
 P_*=\big[\tau((t-T)s_++m_v(v^2+Z^2))+Q_r R^2\big]_+ .
$$
每个盒中用 $t\le t_+$。给定 $J>0$，设 $m_0=r_0c_-$。若 $J\ge 2t_+ r_0Z$，令 $m_1=m_0$，否则令 $m_1=r_0+C_r R$。对 $0\le u\le2$ 有
$$
 J|z_i|-u|\phi_i|\ge
 \Psi(J,u)=Jm_0-u P_*-Zr_0\sqrt{J^2+u^2t_+^2m_1^2}
                    -R\sqrt{J^2 C_r^2+u^2 A_r^2}.\tag{3}
$$
在[联合端点估计](../TenState/Cuts.md)第 1 节中，平移的两项按正交方向合并。第一种情形利用 $J|y|-Zr_0\sqrt{J^2+u^2t_+^2|y|^2}$ 随 $|y|$ 非减且斜率至多 $J$，第二种用 $|y|\le r_0+C_r R$。对全部频率的实部和虚部一起用加权柯西即得 (3)。每个端点均能重新编号为 0。

## 5　一次取割与有限覆盖

直接取最小环为割内。令 $v_-\le v\le v_+\le.271$，$t_-\le t\le t_+$。取 $20\le T_o\le36$，$\lambda=T_o^2 v_+^2/8$，环内用 $(\beta_i,T_i)=(30,t)$，外部用 $(\lambda,T_o)$。有
$$
 \mathcal E=S+\operatorname{Re}\sum_i\overline{(\beta_i+\mathrm iT_i)z_i}(Az)_i
 =S+30-t\rho-(30-\lambda+(T_o-t)\rho)v^2 .
$$
用 $S\le 11\rho^2$，因 $36.080-18\cdot .271^2>11(1.35+1.55)$，上界二次式的端点最大值在 $\rho_0=1.35$。程序只接受 $30-\lambda+(T_o-t_+)\rho_0\ge0$ 的取值，故
$$
 \mathcal E\le V_*=
 \left[11\rho_0^2+30-t_-\rho_0-(30-\lambda+(T_o-t_+)\rho_0)v_-^2\right]_+ .
$$

按[逐边展开及配方](../TenState/Cuts.md)第 3–4 节，内部贡献至少 $-\sum_{\partial I}J_e\phi_i$，跨割边取从内到外的方向。外部由 $|[z_i,z_j]|\le v l_e/\sqrt2$ 配方非负。跨割混合项的系数长度 $F_e$ 满足
$$
 F_e^2=(30+\lambda+(30-\lambda)x_e)^2+(t-T_o+(t+T_o)x_e)^2
 \ge \frac{4(30T_o+\lambda t)^2}{(30-\lambda)^2+(t+T_o)^2}\ge120\lambda .
$$
末步用 $.271^2(38^2+30^2)<240$。故对外端振幅上界 $M$ 有
$$
 30|z_i|^2+\lambda|z_j|^2-|z_i||z_j|F_e
 \ge J|z_i|+\lambda M^2-(J+M F_e)^2/120 .
$$
定义
$$
 H_0(y)=4\sum_{a=1}^6 y^a/(2a-1),\qquad
 \mathcal F(y)^2=(30+\lambda)^2+(t_+-T_o)^2+
 ((30-\lambda)^2+(t_++T_o)^2)y .
$$
跨割按 $b_e/C$ 平均时，$\mathbb E x_e=0$，故 $\mathbb E F_e\le\sqrt{\mathbb E F_e^2}\le\mathcal F(q)$。由 (3) 和 $H_0(y)+\Psi(J,2\sqrt y)$ 的凸性，
$$
 \mathcal E/C\ \ge\
 H_0(q)+\Psi(J,2\sqrt q)+\lambda M^2-(J+M\mathcal F(q))^2/120 .
$$
记 (1) 取等的正根为 $C_0(q)$，则 $C>C_0(q)$。只需将上式右侧减去 $V_*/C_0(q)$ 后在 $[0,1]$ 上证明为正。$Y_*=\alpha\kappa/C_0(q)\ge1$ 满足 $Y_*^2(Y_*-1)=L_*q$，$L_*=\alpha^2\kappa/p$。任取 $Y_0\ge1$，用
$$
 Y_*\le Y_0+\frac{L_*}{3Y_0^2-2Y_0}
       \left(q-\frac{Y_0^2(Y_0-1)}{L_*}\right)
$$
得到仿射上界。其余凸函数在同一正点取下切线，检查合成直线在 0 和 1 两处皆严格为正。

[cover.cpp](cover.cpp) 在 $[0,.27]^3$ 覆盖 $(v,Z,R)$。由零均值收紧盒子。写 $L=11-n$，则
$$
 M=\min\left(v_+,\frac{\sqrt n Z_*}{L}+
 \sqrt{1-1/L}\sqrt{v_+^2-nZ_*^2/L}\right),
$$
其中 $Z_*$ 为 $v_+/\sqrt n$ 截至 $Z$ 区间。此上界来自外部常数分量加零和分量，右侧取最大时正对应这一截取。用 (2) 下界至 $37.073$ 等分八段，分别验证上式，统一使用 $c_->.94$ 的区间下界。所有子段通过才接受该盒，其余盒继续沿最长边二分或按必要条件剔除。propose 的浮点只猜参数，verify 以[向外舍入二进有理数](../TenState/interval.hpp)重查。分母为 $2^{38}$，各环长通过的非空参数盒依次为 8、2245、218。最小切线余量见运行记录，单位为 $2^{-38}$，不表示 $Y$ 的差值。至此每个可能的最小几何环均与 (1) 矛盾，故 $g<.95$。
