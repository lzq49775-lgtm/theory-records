# 十一态近圆周模态的衰减率间隔

[基础定理](../ElevenGeneral/README.md)的补充论证。数表最后一栏给出进一步排除范围。

设 $Q$ 为十一态有限不可约、双向支持、稳态均匀的连续时间跳跃链的后向生成元。取 $Qz=(-r+\mathrm i\omega)z$，$r,\omega>0$，$\|z\|_2=1$。以自然对数和每条无向边一次计算稳态熵产率 $\sigma$。写
$$
 \rho=\omega/r,\qquad Y=\sigma r/\omega^2,\qquad
 g=\min_{\lambda\in\operatorname{spec}(-Q),\,\lambda\ne0}\operatorname{Re}\lambda/r.
$$
取任意非空子集 $I$，$n=|I|$，满足
$$
 \max_{i\in I}\big|\sqrt n\,|z_i|-1\big|\le D,\qquad
 \|z_{I^c}\|_2\le v.
$$

| $n$ | $D$ | $v$ | $\rho\ge1$ 时衰减率约束 |
|---:|---:|---:|---|
| 1 | .080 | .080 | 零质心已矛盾 |
| 2、3、4 | .080 | .080 | $Y\ge111/110$ |
| 5 | .040 | .040 | $Y\le1\ \Rightarrow\ g<.95$ |
| 6 | .016 | .016 | $Y\le1\ \Rightarrow\ g<.975$ |
| 7 | .010 | .010 | $Y\le1\ \Rightarrow\ g<.999$ |
| 8 | .010 | .010 | $Y\le1\ \Rightarrow\ g<.99$ |
| 9 | .025 | .025 | $Y\le1\ \Rightarrow\ g<.95$ |
| 10 | .060 | .080 | $Y\ge223/220$ |
| 11 | .100 | 0 | $Y\ge45/44$ |

具体地，若 $\rho\ge1,\ Y\le1$，某组内点相对误差不超过 1%，外点**合计**欧氏范数不超过 .01，就有非零谱的衰减率严格小于 $.999r$。不能据此确定慢根是否实数。指定共轭对允许并列、重根和非平凡 Jordan 块。相位任意，不要求原图中存在相应多边形。表中 $n=5,\ldots,9$ 的 $\rho\ge1.35$ 部分沿用[既有高相干比定理](../ElevenState/High.md)，其独立证书已重放。其余各行的新界不依赖高相干比定理。

若 $g\ge.999,\ Y\le1,\ \rho\ge1$，则每个归一化的指定本征向量满足
$$
 \min_{\varnothing\ne I\subseteq[11]}
 \left\||z|-\frac{\mathbf 1_I}{\sqrt{|I|}}\right\|_2>\frac{.01}{\sqrt8}.
$$
否则内点的逐点相对误差至多 $.01\sqrt{n/8}$，外部范数至多 $.01/\sqrt8$，逐行都在表中。各行 $(1-D)/\sqrt n>v$，故检查给定振幅时可以直接取最大的 $n$ 点。$n=1$ 用 $.92>\sqrt{10}\cdot .08$ 和 $\sum z_i=0$。上述界均为充分排除条件，未做最优性声明。结合十态复审和[十九态见证](../../08_Dominance/README.md)，本次复审本身不改变全段主导违例的 $11\le N_{\min}\le19$。

## 2　相位、路径与七点系数

时间缩放至 $r=1$。记 $b_e=(k_{ij}+k_{ji})/2$，$J_e=k_{ij}-k_{ji}=2b_e x_e$，$\ell_e=|z_j-z_i|$，$[z_i,z_j]=\operatorname{Im}(\bar z_i z_j)$。守恒消去对角反对称项，给出
$$
 S=11\sigma=4\sum b_e x_e\operatorname{atanh}x_e,\quad
 \mathcal D=\sum b_e\ell_e^2=1,\quad
 W=\sum J_e[z_i,z_j]=\rho,\quad Z=\sum b_e x_e^2.
$$
分内部、跨割、外部为 $i,c,o$，令 $C=\sum_\partial b_e$，$u^2=Z_c/C$。内部正流去环后的正散度总和至多 $\tfrac12\sum_\partial |J_e|\le Cu$，所以每条简单开路径只需证明费用不低于 $-P$。零净流边的弦长成本非负。取
$$
 H(\ell)=\inf_{0<x<1}\{2(\operatorname{atanh}x-\epsilon x)+\beta\ell^2/(2x)\},
 \qquad g_T(i,j)=H(\ell_e)-T[z_i,z_j].
$$
单边贡献至少 $J_e g_T$，求和得 $S_i-4\epsilon Z_i+\beta\mathcal D_i-TW_i\ge-PCu$。

**独立环检验。** [前稿环几何](../DominanceLower/README.md)的弦长下界使用 $\pi\ell_e/\sum\ell$ 分段的反周期插值及凹函数 $p\cot(\pi p)$，允许重复点和非凸、自交环。傅里叶不等式中的系数为 $\cos((2j-3)\pi/k)\le\cos(\pi/k)$。令 $h=\arctan(E/(2A))$，$E=\sum\ell^2$，$A=\sum[z_i,z_j]>0$，$a=A/\sin(2h)$，$t=h/\pi$。当 $\epsilon=0$，另可用 $H'(\ell)=\sqrt\beta\sqrt{4+\beta\ell^2}$ 得 $H(\ell)/\ell=\int_0^1 H'(q\ell)\,dq$ 凸。以 $\ell/\sum\ell$ 为权作 Jensen 后，用 $H(\ell)/\ell^2$ 非增将周长代为下界。$\epsilon=1$ 直接用 $H$ 的凸性。两者令 $N=1/t$ 或 $k$，均得
$$
 \sum H(\ell)\ge N H(L_0/N),\qquad L_0=2\sin h\sqrt{a/t}.
$$
由 $H(\sqrt y)$ 凹且原点为零，除以 $a$ 后对 $a$ 非增。在一段 $t$ 区间内固定 $a$ 为宽松上界，使用
$$
 d_k(h)=\frac{[\cos(2h-3\eta)-\cos\eta]_+}{2\sin\eta\sin(2\eta)},\qquad \eta=\pi/k
$$
的端点下界以及 $a(1+d_k)\le 1-(n-k)(1-D)^2/n$。最后用 $H(\ell)/\ell$ 非降，比较 $H(L_0/N)/(L_0/N)>T\cos h\sqrt{at}$。这一路径无需原支撑的浮点切点。非正面积环直接成立。$n\ge9,\epsilon=0$ 沿用送审稿的绕数和径向补偿式 (4)，另外复算其两端 $\alpha$。非正绕数用反向步的严格余量抵消正向步。

**数值包围。** 取 $q=\beta\ell^2/4$。内点最优 $x$ 满足 $x^2=q/(1+q)$ 或 $x^2=2q/(\sqrt{q^2+4q}+q)$，分别对应 $\epsilon=0,1$。直接计算
$$
 H=\log\frac{1+x}{1-x}-2\epsilon x+\frac{2q}{x},\qquad H'=\beta\ell/x.
$$
独立实现用 $2^{68}$ 整数刻度向外舍入，Machin 公式计算 $\pi$，三角函数先除 4，用 21 阶 Taylor 和 $1/22!$ 余项后再做两次倍角。对数提取 2 的整数次幂，将余下 $u$ 约至 $[1,2]$，用 $2\operatorname{atanh}((u-1)/(u+1))$ 的 41 次截断和几何尾界。开路径的正半角步用 $H$ 在中点弦长的凸支撑。记 $A_0=2\sqrt{\alpha/n}H'(\ell_{\rm mid})$，扣去目标后的函数 $f$ 在半宽 $a_0$ 上有下界
$$
 f(t_{\rm mid})-a_0|f'(t_{\rm mid})|-(A_0/2+c)a_0^2 .
$$
这是因为 $-\sin(2t)$ 凸、$\sin t$ 二阶导数不低于 $-1$，正部平方的导数为 2-Lipschitz。线性目标取 $c=0$，七点加强取 $c=4$。用 $t/\pi$ 的有理端点恰好覆盖正半角范围。对 $\alpha$ 的凹性由 $H(\sqrt y)$ 给出。

**开路径。** 零质心给单位方向和的上界 $U=nD+\sqrt{n(11-n)}v$。含 $m+1$ 个点的路径方向和的模至多 $n-1-m+U$。以展开角中点作参考，直接求基准投影 $\sum_{j=0}^m\cos((2j-m)w)$。逐顶点计算路径从中点经过边 $i$ 的长度权，累加恰为 $\min(i,m+1-i)$。奇数步中央边对每个顶点取 $1/2$，没有漏倍。参考角距小于 $\pi$，真实角距过大时截在 $\pi$ 仍给余弦下界。将[原式 (5)](../ElevenGeneral/Angles.md)的柯西扣量向下取界，反解出同时适用于全部 $m$ 的 $M$，再完成前述单步检查。反向时面积项变号，直径步两种符号均可。

**七点。** 在内点完全图选最大 $s\in[0,.24]$。若 $s<.24$，有限个环中必有正面积环达到界限。非正绕数有严格余量。原式 (6) 对负步用常数 $.8$ 替换二次项后仍成立。其求和排除短环、含负步环和多重正绕环，剩下七步、绕数 1，$4\sum(t_j-\eta)^2\le s$。因此最小间隔大于 $.2$。对连续 $r$ 个偏差之和减去全体均值，指标向量平方范数为 $r(7-r)/7$，故望远镜项的平方系数至多 $1.94^2\cdot3/7<1.614$。跨过周期端点时按该顺序向前取 $r$，总半角 $\pi$，正向边的半角仍为 $r\eta+\delta_j-\delta_i$。负向边有 $|t|>.2$，费用超过 1，足以覆盖 $.63+1.197(1-.99^2)$。对每个路径长度 $1,\ldots,6$ 复核径向损失小于 $.073$，面积绝对值小于 $.88$。$s=.24$ 时原支撑 $P=.65143<.69$ 已足够。由此得到 $.073+\sqrt{1.614s}+.88s$。配方扣量只在 $1-v^2-.38vC_+-.88C_+u_+>0$ 时启用。

## 3　对五类点数免除相干比上限

这里给出表中 $n=2,3,4,10,11$ 的新推论。固定 $\beta=15,\epsilon=0$。保留原环支撑和 $T$。$n=3,4$ 的路径改用 $w=.36,c=8,P=4.48$，用上述独立单步方法重证。其他点数用原 $P$。

把全部净流乘 $1/\rho$，保留 $b_e$ 和 $z$，改后的量加帽。守恒仍在，$\widehat{\mathcal D}=1,\ \widehat W=1,\ \widehat S\le S/\rho^2=11Y$。仅用守恒流和固定读数，不要求改后仍满足本征方程。内部贡献 $\widehat S_i+\beta\mathcal D_i-T\widehat W_i\ge-PC\widehat u$。外部边除以 $b_e$ 后至少为
$$
 4\widehat x^2+\beta\ell^2-2T|\widehat x|v\ell\ge0,
$$
因为 $|[z_i,z_j]|\le v\ell$ 且 $4\beta>T^2v^2$。

跨割边两端振幅为 $a\ge m=(1-D)/\sqrt n$、$0\le b\le v$。弦长和面积的混合项按实虚系数的欧氏长度取界。由 $\beta m>v\sqrt{\beta^2+T^2}$，先对 $a$ 再对 $b$ 取极值得
$$
 \beta\ell^2-2T\widehat x[z_i,z_j]
 \ge \beta(a^2+b^2)-2ab\sqrt{\beta^2+T^2\widehat x^2}
 \ge\beta(m-v)^2-\frac{mvT^2}{\beta}\widehat x^2 .
$$
加上跨割熵产并求和，因而
$$
 \widehat S+\beta-T\ \ge\
 C\{\beta(m-v)^2-P\widehat u+(4-mvT^2/\beta)\widehat u^2\}\ge0.
$$
[程序](cover.py)逐行复核 $4(m-v)^2(4\beta-mvT^2)>P^2$。$n=11$ 直接取内部环分解，不出现跨割项。故 $11Y\ge T-\beta$。将 $T=26.1,26.15,26.25$ 分别代入即得表中三组严格超过 1 的下界。该推论也解释了为何不能直接对原局部本征方程缩放净流。

## 4　谱界、复数符号与分层覆盖

**局部方向。** 以 $Az=(1-\mathrm i\rho)z$ 配乘 $\overline{(\beta+\mathrm iT)z_i}$，左边的标量系数为 $\beta-T\rho$。内部两方向的虚部系数合成 $-TJ_e[z_i,z_j]$。先在全图消去 $\sum J_e(\beta_i|z_i|^2-\beta_j|z_j|^2)/2$，跨割向外后混合项系数为 $-(1+x_e)(\beta,T)$。由 $\beta m>v\sqrt{\beta^2+T^2}$ 及 $\sum_\partial b_e x_e=0$ 得原式 (2)。$T\rho-\beta$ 可能变号，故保留 $\min(T\rho-\beta,(1-v^2)(T\rho-\beta))$。

**有序 Schur。** [原谱证](../ElevenGeneral/Spectral.md)采用复酉上三角基，将每列旋相使 $f_i$ 实非负。$G_{ij}=f_i f_j\operatorname{sgn}(j-i)$，$K_{ij}=\operatorname{sgn}(j-i)B_{ij}$ 仅对非对角成立。因此
$$
 (G^*B)_{ii}=-f_i\overline{(Kf)_i}-\mathrm i b_i p_i,\qquad
 \operatorname{Re}\operatorname{tr}G^*BL=W_0-\operatorname{Re}(Lf)^*Kf.
$$
将 $GG^*$ 的非对角项与转置项合并，损失恰为 $2\operatorname{Re}(Gf)^*Kf$。这给出原式 (3) 的 $+2s\operatorname{Re}(sGf-Lf)^*Kf$。$Gf$ 实，$Lf$ 纯虚，两者实内积为零。十维中保留指定共轭对的权重和 $\tau$，有 $\sum p_i^2\ge \tau^2/2+(1-\tau)^2/8\ge1/8-W_0/4$。

**两种维数。** 设 $g\ge\gamma$，$0<\gamma\le1$。只在谱步骤将 $A$ 变为 $A/\gamma$。此时 $c,l,\Delta$ 分别除以 $\gamma$，指定对贡献给 $W_0\ge(\rho^2/\gamma)\tau\ge\tau$。用 $s=2$，令 $\kappa=n(11-n)/11,\ c=C/\kappa,\ k=Cu/\sqrt\kappa$。割两侧各自零和给 $l=\|Kf\|\le k$。若 $k^2\le3\gamma^2$，则
$$
 \Delta\ge \tfrac92\gamma-8c-8k/\sqrt3.
$$
程序先检查右侧扣除上界后根号外部分为正，再平方比较。

令 $P$ 为去掉指定实二维不变平面的正交投影。$PA=A'P$，故对 $A^*B^{-1}A$ 的变分测试限制到 $\operatorname{ran}P$ 后有 $f^*\mathcal Zf\ge (Pf)^*\mathcal Z'(Pf)$。同理按块限制每一列测试，得 $\Delta'\le\Delta$。旋转 $z$ 使正交实虚部质量为 $a,b$，$B_E$ 非对角为 $\rho(b-a)/(2\sqrt{ab})$，其正定性给 $\min(a,b)>1/7$。故 $\|(1-P)f\|^2\le77v^2/n<1$。

对 $\Delta\le\delta$，按[既有矩阵引理](../DominantReduction/README.md)取 $1<t_d<d$ 使 $1/t_d+(d-1)^2/(d-t_d)>d+\delta/\gamma$。由八维压缩得 $\mathcal Z'\succ\gamma I/t_8$。由十维全矩阵取 $0<h<1$ 使 $h^2((10-2h)/8)^8<t_{10}((10-t_{10})/9)^9$，得 $\lambda_1(B)\lambda_2(B)>(\gamma h)^2$。这里使用 $A$ 及 $A^{-1}$ 经对角归一化后的自伴部分有相同行列式，后者逆迹超出维数的部分至多 $\delta/\gamma$。对原十维的 $f$ 与任意实 $y$ 作二阶 Gram 估计，因 $Kf\perp f$，得
$$
 t_8 c\left(1+\frac{k^2}{(\gamma h)^2}\right)>\gamma(1-77v^2/n).
$$
这一步不能把 $PKf$ 直接换成 $K'Pf$。独立程序将上式反解为对 $h^2$ 的阈值，向上取平方根后检查所有严格比较。完全没有用原证书的 $\delta$ 网格和 $h$ 的搜索方式。

**层次与分盒。** 由流守恒统一减去 $2\mathbf1_I/n$，三类边对 $M_K$ 的上界系数是 $a=2-4/n,2,b=2+4/n$。代入 $4Z_i\le S_i-s_1,\ 4Z_o\le S_o,\ Z_c=Cu^2$，保留指定对的 $2\rho^2$，得到[原式 (3)](../ElevenGeneral/README.md)。$\Delta$ 是全空间上界，先给十维使用，再由 $\Delta'\le\Delta$ 给八维使用。程序用前八个正项下界跨割熵产，分别取 $H(u)$ 和 $bH(u)-8u^2$ 的下切线。每个固定行或行对先在盒上取上界，然后才在候选之间择优。按 $2,3,5$ 加权的边宽二分 $(C,u,\rho)$。根号、分盒和谱比较均用精确整数或分数。

| $n$ | $\gamma=1$ 终止盒 | 加强的 $\gamma$ | 熵产 | 负迹 | 有序 Schur | 压缩及行列式 |
|---:|---:|---:|---:|---:|---:|---:|
| 5 | 15 | .95 | 11 | 0 | 5 | 2 |
| 6 | 102 | .975 | 90 | 0 | 20 | 59 |
| 7 | 2698 | .999 | 1793 | 0 | 22 | 1699 |
| 8 | 660 | .99 | 1033 | 0 | 7 | 1004 |
| 9 | 60 | .95 | 46 | 0 | 7 | 16 |
