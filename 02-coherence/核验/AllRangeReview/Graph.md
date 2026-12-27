# 固定图、固定稳态分布及最少态数的推导

本文依赖[全相干比精确解](../../07_Coherence/全相干比精确解.md)的几何支撑结论。

**结论**　最长简单环截断的上界和固定稳态的逼近充要条件。固定均匀稳态、图可选、存在某一非实模态严格违反 $\omega^2\le r\sigma$ 时，给定 $\rho$ 的最小态数确为 $\lfloor1/R(\rho)\rfloor+1$。$\rho=1$ 时是 10，限制 $\rho\ge1$ 后再取最小仍是 10。这一结论不适用于要求该共轭对实现全谱谱隙的问题。

## 二　截断后的上界

设 $G$ 为有限连通简单无向图，恰在 $G$ 的边上有双向正速率。给定严格正概率向量 $\mu$，$p=\min_i\mu_i$。记 $L$ 为最长简单环所含顶点数，环的周长另写 $P_C$。树上守恒净流必为零，故 $W>0$ 时必有 $L\ge3$。以全图 $Q=1$ 的复读数记 $\rho=W/D>0$。对后向本征模态才进一步写 $\chi=p\omega^2/(r\sigma)$。令
$$
 R_n(\rho)=\frac{\cos^2(\pi/n)}{n\,g(\rho\tan(\pi/n))},\qquad
 R_{\le L}(\rho)=\max_{\substack{3\le n\le L\\ \rho\tan(\pi/n)<1}} R_n(\rho),
$$
其中 $g(x)=\operatorname{atanh}(x)/x$。下标 $\le L$ 用来区分截断最大值和恰为 $L$ 的单环值。这里取遍所有整数长度，尚未断言每个长度在 $G$ 中存在。

对分解中每条 $A_C>0$ 的简单环，有
$$
 d_C>E_C/2=A_C\tan h_C\ge A_C\tan(\pi/L).
$$
严格性来自 $0<x_e<1$ 且有至少一条非零步。$W>0$ 保证其中至少一环面积非零。加权求和即得 $D>W\tan(\pi/L)$，所以 $L$ 项可行。下面证明
$$
 \chi\le\frac{W^2}{D\sigma}\le R_{\le L}(\rho).
$$
只对本征模态使用第一步。非模态读数同样享有第二步。

**若全局最优长度中至少一个不超过 $L$**，则 $R_{\le L}=R$。在主稿第 4–7 节将待检查的几何环族换为 $G$ 上全部简单环即可。证明逐环做几何筛选、对同一读数比较两环，过程中无须其属于某一指定流分解。交点两侧只要有一端没有非标准候选即可。如果选中的那一端长度大于 $L$，该长度标准环不可能在图上出现，所得不等式全部严格，同样有效。

**若全局最优长度都大于 $L$**，记连续峰位为 $\widehat h$，$H=\pi/L$。当 $L\ge5$ 时若 $H\le\widehat h$，则 $\pi/\widehat h\le L$，连续峰位两侧至少一个最优整数必不超过 $L$，矛盾。所以 $H>\widehat h$。$L=3,4$ 时有 $H>\pi/5$。这些情形均有 $m(\rho\tan H)> B(H)$，小环情形直接用 $B(\pi/4)=2/\pi<1$ 和 $B$ 递减。令 $t=1/\rho$、$\beta=\beta_L(t)>0$。对任意 $A_C>0$ 的简单环，$h_C\ge H$ 且 $Z_C\le s(h_C)$。主稿式 (4) 的固定零亏损导数为
$$
 \frac{d\log\mathcal H_\beta(h,s(h))}{d\log\tan h}
 =\frac{m(x(h))-B(h)}{1+m(x(h))},\qquad
 y=\sqrt{\beta h/\pi}\sin h,\quad x(h)=y/\sqrt{1+y^2}.
$$
在 $h=H$ 时 $x(H)=\rho\tan H$，之后分子严格递增，故
$$
 \mathcal H_\beta(h_C,Z_C)\ge\mathcal H_\beta(h_C,s(h_C))
 \ge\mathcal H_\beta(H,s(H))=F_L(t)+\beta t.
$$
只有 $h_C=H$ 且 $av=1$ 才能取等，即标准 $L$ 环。$R_{\le L}=R_L$ 也由 $B(h)-m(\rho\tan h)<0$ 对可行 $h\ge H$ 成立而得。这里不把主稿式 (7) 中 $c>0$ 的前提延伸到三、四态。

两种情形共同得到一个更强的几何命题。对每组归一化读数，存在一个 $\beta>0$，使图上所有正面积简单环均满足
$$
 \mathcal H_\beta(h_C,Z_C)\ge F_*+\beta t,\qquad F_*=\frac1{tR_{\le L}}.
$$
若取等，该环必为某个截断最优长度的标准环。求和即得上界。

## 三　固定 $\mu$ 的逼近判别

令 $S=\{i:\mu_i=p\}$。对 $0<\rho<\cot(\pi/L)$，下述两件事等价。

1. 存在一列支撑恰为 $G$、稳态恰为 $\mu$ 的生成元及后向非实本征模态，每项的相干比都恰为 $\rho$，且 $\chi\to R_{\le L}(\rho)$。
2. 诱导子图 $G[S]$ 含有一个实现 $R_{\le L}(\rho)$ 的长度的简单环。

**必要性。** 归一化各读数到 $Q=1$，以 $V=\sum_i\mu_i|z_i|^2$ 记，有
$$
 \chi=\frac pV\,\frac{W^2}{D\sigma}\le\frac pV R_{\le L}\le R_{\le L}.
$$
故 $V\to p$。在有限维单位球面抽收敛子列，极限 $z^*$ 满足 $\sum_i(\mu_i-p)|z^*_i|^2=0$，其非零读数只在 $S$ 上。

若条件 2 不成立，在 $z^*$ 上没有允许取等的标准环。固定目标 $t$ 不动，对 $G$ 所有简单环应用上节几何命题选一个 $\beta>0$。这一操作直接针对读数和图，不需要极限处存在生成元或 $W^*>0$。极限正面积环处的不等式均严格，且成本连续。零面积环可按扩展值 $+\infty$ 处理，因为 $\psi(y)\ge2y$ 和普通等周界给
$$
 \mathcal H_\beta(h_C,Z_C)
 \ge\frac{2\sqrt\beta\,P_C}{A_C}
 \ge2\sqrt{\frac{2\pi\beta}{A_C}}\longrightarrow+\infty
 \quad(A_C\downarrow0).
$$
即使 $P_C$ 同时趋于零也成立。始终零面积的环只需 $\Sigma_C+\beta d_C\ge0$。图上简单环有限，故存在 $\eta>0$ 使子列充分靠后时每条正面积环统一满足 $\mathcal H_\beta\ge F_*+\beta t+\eta$。代回每一项自己的流分解得
$$
 \sigma\ge(F_*+\eta)W,\qquad
 \chi\le1/[t(F_*+\eta)]<R_{\le L},
$$
与逼近矛盾。证明无需速率有界、同一分解或极限链不可约。

**充分性。** 在条件 2 的环上设 $\theta=2\pi/n$，基准正反向速率为 $(1\pm x)/2$，其余状态先孤立，记后向生成元为 $G_0(x)$。环上 $\mu_i=p$，故 $\mu^\top G_0(x)=0$。对图的每条边任选 $c_{ij}=c_{ji}>0$，令可逆生成元 $K$ 的非对角元为 $c_{ij}/\mu_i$，图外为零。则 $G_\varepsilon(x)=G_0(x)+\varepsilon K$ 在 $\varepsilon>0$ 时有精确的图和稳态。

在 $x_0=\rho\tan(\pi/n)\in(0,1)$ 处，第一谐波本征值 $\lambda_0=-(1-\cos\theta)+\mathrm i x_0\sin\theta$ 代数简单。环谐波的实部和虚部共同确定频率，孤立状态仅贡献零本征值。由特征多项式的简单根可延拓局部解析分支 $\lambda(x,\varepsilon)$。对
$$
 \operatorname{Im}\lambda(x,\varepsilon)+\rho\operatorname{Re}\lambda(x,\varepsilon)=0
$$
应用实隐函数定理，因在基准点对 $x$ 的偏导为 $\sin\theta>0$，可取 $x(\varepsilon)\to x_0$ 且每项相干比精确不变。新开的边都是零净流，原环各边的熵产连续，故 $\sigma\to2np x_0\operatorname{atanh}x_0$。代入得到 $\chi\to R_n=R_{\le L}$。环外没有状态时构造仍有效。

**实际达到更严格。** 每条允许边都必须正速率时，原稿取等刚性同样适用。图必须恰为单个最优长度的无弦近邻环，稳态均匀，偏置及各方向速率恒定，模态为第一谐波。只在诱导子图中找到最优环通常仅保证逼近。若条件 2 失败，上界不能逼近，尚未据此求得具体较小的最优值。给定 $\mu$ 时也不由扇区单独断言整个区间均有相应模态。

## 四　均匀稳态下严格违反无概率因子式的最少状态数

此处允许选图，固定状态数 $N$ 和均匀稳态。问题是是否存在某个非实模态满足 $\rho=|\omega|/r$ 且 $\omega^2/(r\sigma)>1$。因 $p=1/N$，必要条件是 $N R(\rho)>1$。若该条件成立，任选最优整数 $n$，有 $R_n<1/n$，所以 $N>n$。完全图及均匀稳态满足上节逼近条件，严格违反可在有限小扰动下实现。于是
$$
 N_{\min}(\rho)=\left\lfloor 1/R(\rho)\right\rfloor+1.
$$
严格号使 $1/R$ 恰为整数时仍需加一。每个可行环的收益随 $\rho$ 严格递减，比较较大 $\rho$ 下的最大项即知 $R$ 严格递减。

**直接证明 $\rho=1$ 时恰为十态。** 三、四态不可行。$g(1/\sqrt3)>1+1/9+1/45=17/15$，且 $g(1/\sqrt3)<1+1/6=7/6$，上界由除常数项外各分母以 3 代替而得。故
$$
 m(1/\sqrt3)<45/34<1/2+3\sqrt3/(2\pi)=B(\pi/6).
$$
中间严格号可用 $\sqrt3>173/100,\ \pi<22/7$。连续收益在 $0<h\le\pi/6$ 严格增，故所有 $n\ge6$ 中六态最优。五态有 $\tan^2(\pi/5)=5-2\sqrt5>1/2$，故
$$
 R_5<\frac{21/160}{1+1/6+1/20+1/56}<3/28<R_6 .
$$
于是 $9<8\cdot17/15<1/R=8g(1/\sqrt3)<8\cdot7/6<10$。本计算不依赖数值交点。由 $R$ 递减，允许任意 $\rho\ge1$ 时最少仍为十态。

**显式见证与谱排序。** 在 $N$ 态上取 $n$ 态环与 $N-n$ 个孤立状态，如上定义 $G_0(x)$。再作均匀可逆重置
$$
 G_\varepsilon=G_0(x)+\varepsilon(\mathbf1\mathbf1^\top/N-I),\qquad
 x=\rho\,\frac{1-\cos(2\pi/n)+\varepsilon}{\sin(2\pi/n)} .
$$
充分小的 $\varepsilon>0$ 使 $x<1$。所有非对角速率均正，稳态均匀。零和子空间上重置项恰为 $-\varepsilon I$。环的非恒定谐波本征值整体平移 $-\varepsilon$，余下有 $N-n$ 个实本征值 $-\varepsilon$ 和一个零值。所选谐波的相干比精确为 $\rho$，它在非实本征值中有最慢衰减。环上反向和正向率分别另加 $\varepsilon/N$，其余边零净流，因此
$$
 \sigma=\frac{2n}{N}x\operatorname{atanh}\!\left(\frac{x}{1+2\varepsilon/N}\right).
$$
取 $N=10,n=6,\varepsilon=1/100,\rho=1$。有 $x=51/(50\sqrt3)$，$r=\omega=51/100$ 及
$$
 \sigma=\frac65 x\operatorname{atanh}(500x/501)
 <\frac65x^2\left(1+\frac{x^2}{3(1-x^2)}\right)
 =\frac{2499561}{5103125}<\frac{49}{100}<r .
$$
所以 $\omega^2/(r\sigma)>1$。该例有四个衰减率 $1/100$ 的实模态，所选共轭对不实现全谱谱隙。它证明的是存在某一非实模态的最小态数，亦可要求该模态在非实谱中最慢。它没有给出要求全部非零谱中最慢者为这一共轭对时的最小态数。

上述审查为条件性手证。依赖原稿共同支撑引理，未对其余全部步骤另做形式化验证。
