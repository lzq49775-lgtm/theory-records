# 交点切线给出的整数环精确最优区间

**结论。** 按[相干主稿](../../07_Coherence/定理与证明.md)的假设和记号，所有 $0<\rho\le\rho_{13}$ 都有
$$
M(\rho)=R(\rho)=\max_{\substack{n\ge5\\ \rho\tan(\pi/n)<1}}
\frac{\cos^2(\pi/n)}{n\,g(\rho\tan(\pi/n))}.
$$
$\rho_{13}$ 由 $m(\rho_{13}\tan(\pi/13))=B(\pi/13)$ 唯一定义。最优链恰为最优整数对应的均匀偏置近邻环，取第一谐波。相邻两环的唯一交点允许两种最优长度，其余位置长度唯一。下面的**交点转移引理**对任意相邻长度成立。本目录的有理证书处理 $k=5,\dots,12$ 的两个端点角 $H_k,H_{k+1}$，即八个相邻区间。更大 $k$ 的标量估计和全区间结论见[全相干比证明](../../07_Coherence/全相干比精确解.md)。

末端位置的严格有理夹逼为 $3.118441614215<\rho_{13}<3.118441614216$。

## 1. 依据与记号

参见[相邻环交点与连续包络](../Envelope/README.md)及[先前切线证明](../Coherence/Tangent.md)。均匀环公式、连续峰值位置、相邻整数的比较、逐边费用最小化和单环傅里叶支撑线均沿用前述资料。这里要排除的是任意网络通过不同长度的正流环混合而胜过最优整数环。以往仅由 $R/U$ 的下界不能完成这一步。本文件是纸笔证明及有理标量复核，未进行形式化或外部同行评审，不据此作优先权主张。

记 $H_j=\pi/j$，$t=1/\rho$，
$$
F_j(t)=\frac{2j}{\sin(2H_j)}\operatorname{atanh}\left(\frac{\tan H_j}t\right),\qquad
\beta_j(t)=-F_j'(t)>0.
$$
在 $t>\tan H_j$ 时，$F_j(t)$ 为正 $j$ 环的单环熵产与双倍有向面积之比，$\chi_j=1/(t F_j(t))$。$F_j$ 严格凸，$\beta_j$ 严格递减，且
$$
\frac{\beta_j(t)t}{F_j(t)}=m\left(\frac{\tan H_j}t\right),\qquad
m(x)=\frac{x}{(1-x^2)\operatorname{atanh}x},\quad
B(h)=\cos(2h)+\frac{\sin(2h)}{2h}.
$$
固定 $\rho\in[\rho_k,\rho_{k+1}]$。按[相邻环比较](../Envelope/README.md)，只需在 $k,k+1$ 中选最佳可行者。设两者交点为 $\rho_\times$，$t_\times=1/\rho_\times$，$F_\times=F_k(t_\times)=F_{k+1}(t_\times)$。简记 $\beta_j^\times=\beta_j(t_\times)$。由 $m$ 严格递增，
$$
\beta_k^\times>\beta_{k+1}^\times .
$$
不需要预设当前 $\beta_j(t)$ 与另一端的交点斜率有固定大小顺序。

## 2. 对环长和形状都适用的费用下界

设 $Q=\sum_i|z_i|^2=1$，并对正净流作简单环分解，使用主稿的 $W,D,J,x,V$。对一条环记
$$
A=\left|\sum_i[z_i,z_{i+1}]\right|,\quad
L=\sum_i\ell_i,\quad E=\sum_i\ell_i^2,\quad
d=\sum_i\frac{\ell_i^2}{2x_i},\qquad
\Sigma=2\sum_i\operatorname{atanh}x_i .
$$
对 $A>0$ 令
$$
h=\arctan\frac E{2A},\qquad
a=\frac A{\sin(2h)},\quad N=\frac{L^2}{E},\quad
Y=\frac Na,\quad \epsilon=1-\frac{\pi}{hY}.
$$
由[主稿式 (8)](../../07_Coherence/定理与证明.md)有 $a\le Q_c\le1$、$N\ge\pi/h$，其中 $Q_c$ 是环上顶点模平方和。因此 $0\le1-a\le\epsilon<1$。

令 $\beta=4q^2>0$，$\psi(v)=\operatorname{asinh}v+v\sqrt{1+v^2}$。由[逐边最小化及凸性](../Coherence/Tangent.md)可知 $\Sigma+\beta d\ge2\sum_i\psi(q\ell_i)$，且 $\psi(v)/v$ 严格凸。以 $\ell_i/L$ 为权对后者应用 Jensen，得
$$
\frac{\Sigma+\beta d}{A}\ge
\frac{2L^2}{AE}\psi(qE/L)
=\mathcal H_q(h,Y)
:=\frac{2Y}{\sin(2h)}\psi\left(\frac{2q\sin h}{\sqrt Y}\right). \tag{1}
$$
零长度边对 Jensen 的权为零。面积为零的正流环始终有 $\Sigma+\beta d>0$，不用参与筛选。

记 $\mathcal H_{q,j}=\mathcal H_q(H_j,j)$。对任意可行的 $t$，
$$
\mathcal H_{q,j}=\min_{\tau>\tan H_j}\{F_j(\tau)+\beta\tau\}
\le F_j(t)+\beta t. \tag{2}
$$
确实，正 $j$ 环取等边长 $2\sin H_j/\sqrt j$，逐边取费用最小值即取得左式。由严格凸性，等号当且仅当 $\beta=\beta_j(t)$。写 $q_j(t)=\sqrt{\beta_j(t)}/2$，则
$$
q_j(t)=\frac{x_j\sqrt j}{2\sin H_j\sqrt{1-x_j^2}},\qquad x_j=\tan H_j/t .
$$

若 $j$ 是当前最佳环且某链 $\chi\ge R(\rho)$，则对**每个** $\beta>0$，至少有一条正面积环满足
$$
\mathcal H_q(h,Y)\le F_j(t)+\beta t. \tag{3}
$$
事实上相反时，按正流分解系数求和 (1)，利用 $\sum_c j_c d_c\le D=t|W|$、$\sum_c j_c A_c\ge|W|$，有 $\sigma>F_j(t)|W|$，这与 $\chi=(p/V)|W|/(t\sigma)\le |W|/(t\sigma)$ 矛盾。若所有环均满足 (3) 的反向弱不等式，则 $\chi\le R$，且 $\chi=R$ 要求每条正流环在该式及 (1) 均取等。

### 两个单调性

以 $v=2q\sin h/\sqrt Y$ 记。由
$$
\frac{v\psi'(v)}{\psi(v)}=\frac{2m(x)}{1+m(x)},\qquad x=\frac v{\sqrt{1+v^2}},
$$
上式随 $v$ 严格递增，且小于 2。因此 $\mathcal H_q(h,Y)$ 随 $Y$ 严格递增。固定 $0\le\epsilon<1$ 时，
$$
\frac{d\log\mathcal H_q(h,\pi/[(1-\epsilon)h])}{d\log\tan h}
=\frac{m(x)-B(h)}{1+m(x)}. \tag{4}
$$
右侧分子随 $h$ 严格递增，在 $(0,\pi/2)$ 有一个零点。又有
$$
\mathcal H_q(h,Y)=4q^2\tan h\,\frac{\psi(v)}{v^2}.
$$
因此对固定环，$\mathcal H_q(h,Y)/\mathcal H_{q,j}$ 随 $q$ 的严格单调方向由
$2\sin h/\sqrt Y-2\sin H_j/\sqrt j$ 的符号决定，正为递增，负为递减。

当 $\beta=\beta_j(t)$，(3) 的右边恰是 $\mathcal H_{q,j}$。若 $h=H_j$，则 $Y=j$，故 $a=1$、$Q_c=1$、$N=j$。中点柯西取等使读数逐步乘 $e^{2iH_j}$ 或其共轭，等边性与 $N=j$ 给出恰好走一圈的正 $j$ 边形。以下称这种几何形状为标准环。若 (3) 成立而该环非标准，则

* $j=k$ 时，由 $\rho\ge\rho_k$ 及 (4)，有 $h<H_k$，并且 $2\sin h/\sqrt Y<2\sin H_k/\sqrt k$。
* $j=k+1$ 时，由 $\rho\le\rho_{k+1}$ 及 (4)，有 $h>H_{k+1}$，并且 $2\sin h/\sqrt Y>2\sin H_{k+1}/\sqrt{k+1}$。最后一步用 $\psi(v)/v^2$ 严格递减，若长度项不更大，$\tan h$ 更大将与 (3) 矛盾。

## 3. 交点转移引理

记 $q_j^\times=q_j(t_\times)$。若同一归一化读数集合中**不可能同时**存在两条环，分别满足
$$
\begin{aligned}
h<H_k,\qquad &\mathcal H_{q_k^\times}(h,Y)\le\mathcal H_{q_k^\times,k},\\
h>H_{k+1},\qquad &\mathcal H_{q_{k+1}^\times}(h,Y)\le\mathcal H_{q_{k+1}^\times,k+1},
\end{aligned} \tag{5}
$$
则整个 $[\rho_k,\rho_{k+1}]$ 上都有 $M=R$，且仅最佳整数环取等。这里两条环允许相同，(5) 中的弱号不能改成严格号。

**证明。** 取任一 $\chi\ge R$ 的链。在交点时，由互斥性，至少一个端点的 (3) 只有标准环可能满足。该端点的每条环费用均至少为对应水平，取等时所有正流环都标准。

不在交点时，以 $j$ 表示较优环，$i$ 表示另一环。先看 $\beta=\beta_j(t)$。若没有非标准环满足 (3)，同样得出结论。否则取这样一个非标准环。若 $j=k$，则 $t>t_\times$ 和 $\beta_j(t)<\beta_j^\times$；若 $j=k+1$，则 $t<t_\times$ 和 $\beta_j(t)>\beta_j^\times$。按上一节的单调性，这条环向 $\beta_j^\times$ 移动时 $\mathcal H_q/\mathcal H_{q,j}$ 严格减小，故它满足 (5) 中的 $j$ 端条件。需再找一条满足 $i$ 端条件的环。

1. 若 $\beta_j(t)$ 在两交点斜率组成的闭区间内，则
$$
F_j(t)+\beta_i^\times t
<F_j(t_\times)+\beta_i^\times t_\times
=\mathcal H_{q_i^\times,i}.
$$
这是因为左侧作为 $t$ 的函数导数为 $\beta_i^\times-\beta_j(t)$。在两个 $t$ 之间导数为负且 $t>t_\times$，或为正且 $t<t_\times$，端点处导数可为零。对 $\beta=\beta_i^\times$ 用 (3)，所得环严格低于交点 $i$ 端水平，必非标准，故满足 (5) 的另一端条件。
2. 若 $\beta_j(t)$ 在该闭区间外，则 $\beta_i^\times$ 严格位于 $\beta_j(t)$ 与 $\beta_j^\times$ 之间。将原先那条环的比值沿同方向移到 $\beta_i^\times$，得
$$
\mathcal H_{q_i^\times}(h,Y)<\mathcal H_{q_i^\times,j}
<F_j(t_\times)+\beta_i^\times t_\times=\mathcal H_{q_i^\times,i}.
$$
中间严格不等式由 (2) 和 $\beta_j^\times\ne\beta_i^\times$ 得到。故同一条环就满足另一端条件。此处无须另一环在当前 $t$ 可行。

两种情况都与 (5) 的互斥性矛盾。因而总有一个支撑使每条环费用至少为对应水平，仅标准环可以取等。若 $\chi=R$，则按 (1)–(3) 的取等要求，所有正流环方向一致、顶点模平方和为 1，且所有正交通量的零净流边长度为零。任取一个标准环，其外状态模为零。跨出边长度非零，必须落在另一标准环上，矛盾。不可约性遂要求该环遍及所有状态。由 $V=p$ 知稳态概率均匀，由取等方向知只含近邻正净流边，守恒令各边净流相等，而逐边最小化使偏置 $x_i$ 相等。故链为均匀偏置环，并取第一谐波。反向由均匀环公式成立。证毕。

## 4. 八个交点的有理数证书

本节与下节只处理 $5\le k\le12$。写 $D_0=1/80$。执行 [certify.py](certify.py) 得输出文件。每个交点及 $j\in\{k,k+1\}$ 都满足以下三条，$q=q_j^\times$。
$$
\begin{aligned}
\min_{0<h<\pi/2}\frac{\mathcal H_q(h,\pi/[(1-D_0)h])}{\mathcal H_{q,j}}&>1.0004,\\
\mathcal H_q(\pi/18,18)&>\mathcal H_{q,j},\\
\left.\frac{d}{dh}\mathcal H_q(h,\pi/h)\right|_{h=\pi/18}&<0 .
\end{aligned}
$$
由 (4) 与 $Y$ 方向的严格单调性，满足 (5) 任一端条件的环必有
$$
\epsilon<D_0,\qquad h>\pi/18. \tag{6}
$$

| $k$ | $\rho_\times$ 的下端点 | $j=k$ 截面最小比的下界 | $j=k+1$ 截面最小比的下界 |
|---|---:|---:|---:|
| 5 | 0.7482618573 | 1.0004444 | 1.0005763 |
| 6 | 1.1921112404 | 1.0005219 | 1.0008524 |
| 7 | 1.5371165946 | 1.0007593 | 1.0011401 |
| 8 | 1.8477820975 | 1.0011029 | 1.0014613 |
| 9 | 2.1413905540 | 1.0014621 | 1.0017752 |
| 10 | 2.4249790748 | 1.0017949 | 1.0020603 |
| 11 | 2.7020645422 | 1.0020877 | 1.0023104 |
| 12 | 2.9746398179 | 1.0023396 | 1.0025260 |

每个交点上端点为表中下端点加 $10^{-10}$。本地执行命令为 Python 3 运行本目录的 certify.py，使用标准库及[相邻环证书](../Envelope/certify.py)提供的有理初等函数界。程序逐项核验交点两端的符号，$B(H_{k+1})-m(\rho_\times\tan H_{k+1})\in(0,0.19)$，另一端的同类差值为负。对每个 $D_0$ 截面，先核验 (4) 分子在两个试探角的符号，再用区间代入这两个角之间的整段，得到最小比的下界。试探角均为有理数，不要求预先知道最小点小数。程序自动检查反双曲函数的参数域，以 $\operatorname{asinh}v=\operatorname{atanh}(v/\sqrt{1+v^2})$ 复用带尾项的级数。所有区间运算向外舍入。脚本验证的是上述标量步骤，其余几何及网络推导由本文给出。

## 5. 同一读数集合不能同时容纳两端的非标准竞争环

设环有 $n$ 步，按正面积方向记顶点读数 $z_i$，令 $r_i=|z_i|$、$M_c=\max_i r_i$、$m_c=\min_i r_i$。记
$$
e_i=z_{i+1}-z_i,\qquad w=e^{2ih},\qquad a=A/\sin(2h).
$$
由 $E=2A\tan h$ 及 $\sum_i\bar z_i e_i=-E/2+iA$，
$$
\sum_i |z_{i+1}-wz_i|^2=4\sin^2h(Q_c-a),\qquad
\operatorname{Re}\sum_i\overline{(w-1)z_i}\,e_i=E .
$$
于是 $2\sin h\sum_i r_i\ell_i\ge E$，从而 $M_c\ge E/(2L\sin h)=1/\sqrt Y$。按模平方的总变差估计并用柯西，
$$
M_c^2-m_c^2
\le\frac12\sum_i|r_{i+1}^2-r_i^2|
\le2\sin h\sqrt{Q_c(Q_c-a)}
\le 2h\sqrt\epsilon .
$$
由 (6) 及 $1/Y=(1-\epsilon)h/\pi$，
$$
m_c^2\ge\frac h\pi(1-\epsilon-2\pi\sqrt\epsilon)>1/80,\qquad
1-Q_c\le\epsilon<1/80. \tag{7}
$$
因此任意两条竞争环经过同一批状态，环长相同。由 $N\le n$ 及 $N\ge\pi/h$，(5) 的 $k$ 端需要 $n\ge k+1$。只需证明另一端需要 $n\le k$。

### 5.1 排除 $n\ge k+2$

先给出一个角度估计，也可参照另一支的更一般论证。由上式
$$
\frac{m_c^2}{M_c^2}\ge1-\frac{2\pi\sqrt\epsilon}{1-\epsilon}>\frac14 .
$$
设向量 $(r_i)$ 与全一向量之间的夹角为 $\theta$，与 $(\ell_i)$ 之间的夹角为 $\varphi$。由 $\sum_i(r_i-m_c)(M_c-r_i)\ge0$ 和算术几何平均得 $\cos\theta\ge2\sqrt{m_cM_c}/(m_c+M_c)$，故 $\sin\theta\le1/3$。又 $2\sin h\sum_i r_i\ell_i\ge E$ 给出 $\cos\varphi\ge\sqrt{a/Q_c}$，故 $\sin\varphi\le\sqrt\epsilon<1/8$。三角不等式或向全一向量的正交补投影，得
$$
\sqrt{1-N/n}\le\sin\theta+\sin\varphi <11/24 .
$$
写 $g_n=\pi/n,\ \zeta=h/g_n$，则
$$
1\le\zeta=\frac nN\,\frac{Nh}{\pi}
\le\frac{1}{(1-(11/24)^2)(1-D_0)}<\frac43 .
$$
若 $n\ge k+2\ge7$，下面用一个更强的离散限制。对正向顶点作酉 Fourier 展开，式中平方谱系数的和为 $Q_c$。用
$\cos((2j-3)g_n)\le\cos g_n$ 加权求和，和[单环支撑线式 (T8)](../Coherence/Tangent.md)同理，得
$$
a\big(\cos(2h-3g_n)-\cos(3g_n)\big)
\le Q_c\big(\cos g_n-\cos(3g_n)\big).
$$
因此
$$
\frac{\epsilon}{1-\epsilon}\ge \frac{Q_c-a}{a}
\ge\frac{\sin(h-g_n)\sin(2g_n-h)}{\sin g_n\sin(2g_n)}
\ge\frac{(\zeta-1)(2-\zeta)}2.
$$
最后一步用正弦在 $[0,\pi]$ 的凹性。第二个端点条件要求 $h>H_{k+1}$，所以 $\zeta-1>1/(k+1)\ge1/13$。右侧严格大于 $1/39$，左侧小于 $1/79$，矛盾。

### 5.2 排除 $n=k+1$

这里给出独立的同长环证明，尤其处理 $m(x_n)<5/3$ 时旧支撑线的条件不足。取 $n=k+1$、$q=q_n^\times$，令
$$
A_n=\sin(2H_n),\quad \ell_0=2\sin H_n/\sqrt n,\quad
L_n=n\ell_0,\quad E_n=n\ell_0^2,\quad
R_c=A/A_n,\qquad b=\frac{m(x_n)-1}{m(x_n)+1},
$$
其中 $x_n=\rho_\times\tan H_n$。直接对 $\psi(v)/v$ 在 $v=q\ell_0$ 作切线，代入 (1) 的 $v=qE/L$，得到
$$
R_c\frac{\mathcal H_q(h,Y)}{\mathcal H_{q,n}}
\ge(1-b)L/L_n+bE/E_n . \tag{8}
$$
这一步特意保持了 Jensen 后的几何费用 $\mathcal H_q$，因为仅对原始物理费用证明 (8) 不足以排除 (5)。

经典多边形等周界给 $L/L_n\ge\sqrt{R_c}$，再用柯西得 $E/E_n\ge R_c$。当 $0<R_c\le1$，(8) 右侧至少为 $R_c$，仅在 $R_c=1,\ E=E_n$ 时可能取等。若 $n=5$ 或 $6$，离散 Fourier 展开中 $\max_j|\sin(2jH_n)|=\sin(2H_n)$，故总有 $R_c\le1$。

当 $n\ge7,\ R_c>1$ 时，由同一 Fourier 支撑线，
$$
E/E_n\ge1+c_n(R_c-1),\quad c_n=\tan(3H_n)/\tan H_n.
$$
因 $A\le Q_c\le1$，
$$
\sqrt{R_c}\ge1+p_n(R_c-1),\qquad
p_n=\frac1{1+\sqrt{1/A_n}}.
$$
[标量证书](certify.py)同时核验了所用每个 $n\ge7$ 的 $(1-b)p_n+b c_n>1$。故 (8) 右侧严格大于 $R_c$。综上 $\mathcal H_q(h,Y)\le\mathcal H_{q,n}$ 必有 $A=A_n,E=E_n$，即 $h=H_n$，与 (5) 第二端的严格角度条件矛盾。这也给出对任何固定 $n\ge7$ 均可直接检验的充分条件。

至此 (5) 所列两环长度不可能相同，而 (7) 强制长度相同，证明互斥。应用第 3 节，再接上[主稿定理 2](../../07_Coherence/定理与证明.md)中 $0<\rho\le\rho_5$ 已知的精确段，即得本稿开头的结论。
