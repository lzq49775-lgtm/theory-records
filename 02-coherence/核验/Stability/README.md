# 竞争环的逐点振幅下界与端点互斥

2026 年 12 月 27 日。参见[亏损吸收](../../07_Coherence/大相干精确解.md)、[切线证明](../Coherence/Tangent.md)及[连续包络与整数环的比较](../Envelope/README.md)。下文单独证明适用于任意环长的几何估计及其在切线端点的用途。只调用[主稿](../../07_Coherence/定理与证明.md)式 (8) 的普通等周与中点柯西、式 (12) 的恒等式和切线证明 (T7) 的边代价估计。这里不依赖大相干极限，也不调用 (T6)。

## 1　几何量和结论

全图复读数缩放到 $Q=1$。对正面积的简单状态环，按双倍有向面积为正的方向排列 $n$ 个读数 $z_i$。允许读数重合、折线自交。记
$$
A=\sum_i\operatorname{Im}(\bar z_i z_{i+1}),\quad
\ell_i=|z_{i+1}-z_i|,\quad L=\sum_i\ell_i,\quad E=\sum_i\ell_i^2,\quad
r_i=|z_i|,\qquad Q_c=\sum_i r_i^2\le1 .
$$
置
$$
\eta=\frac\pi n,\quad h=\arctan\frac E{2A},\quad
a=\frac A{\sin(2h)},\quad v=\frac{\pi E}{hL^2},\quad
\delta=1-av,\qquad w=\frac{nh}\pi .
$$
于是 $E=4a\sin^2h$，$0<a\le Q_c\le1$、$0<v\le1$，后两者由主稿式 (8) 给出。另有 $wv=nE/L^2\ge1$，从而 $w\ge1$。

**几何引理**　只要 $\delta\le0.02$，就有
$$
\boxed{\quad 1\le w<1.043,\qquad
\delta\ge0.46893(w-1),\qquad
\min_i r_i^2>\frac{0.50}{n}>0.479\frac h\pi .\quad} \tag{S1}
$$
此处小数均作精确有理数。证明分三步。

### 第一步　振幅与弦长的夹角

令 $u=e^{2\mathrm ih}-1$。展开得到
$$
\operatorname{Re}\sum_i\overline{u z_i}(z_{i+1}-z_i)=E,\qquad
\sum_i|z_{i+1}-e^{2\mathrm ih}z_i|^2=4\sin^2h\,(Q_c-a).
$$
写 $M=\max r_i$，$l=\min r_i$。由第一式 $2\sin h\,M L\ge E$，故 $M^2\ge av h/\pi$。由第二式与沿环往返总变差，
$$
2(M^2-l^2)\le\sum_i |r_{i+1}^2-r_i^2|
\le 4\sin h\sqrt{Q_c(Q_c-a)}.
$$
因此
$$
\frac{l}{M}\ge\sqrt{1-\frac{2\pi\sqrt{\delta}}{1-\delta}}>0.30 .
$$
令 $\theta$ 为 $(r_i)$ 与全一向量的夹角，$\varphi$ 为 $(r_i)$ 与 $(\ell_i)$ 的夹角。对 $(r_i-l)(M-r_i)\ge0$ 求和后用算术几何均值，得 $\cos\theta\ge 2\sqrt{lM}/(l+M)$。由投影恒等式又有 $\cos\varphi\ge\sqrt{a/Q_c}$。于是
$$
\sqrt{1-\frac1{wv}}
=\sqrt{1-\frac{L^2}{nE}}
\le\sin\theta+\sin\varphi
\le\frac{M-l}{M+l}+\sqrt\delta<0.681.
$$
第一处不等式也可直接由相对单位振幅向量的正交分解得到。代入 $v\ge1-\delta\ge0.98$ 得 $w<1.91$。

### 第二步　离散频率排除多重绕行

取复读数的酉离散傅里叶系数 $\hat z_j$。直接展开有
$$
\begin{aligned}
a\cos(2h-3\eta)+(1-a)\cos(3\eta)
&=(1-E/2)\cos(3\eta)+A\sin(3\eta)\\
&=(1-Q_c)\cos(3\eta)+\sum_j|\hat z_j|^2\cos((2j-3)\eta)
\le\cos\eta.
\end{aligned}
$$
各余弦的角度均为 $\eta$ 的奇数倍，且权重总和为 1。因 $1\le w<2$，移项给
$$
\frac{\delta}{1-\delta}\ge\frac{1-a}{a}
\ge\frac{\sin(h-\eta)\sin(2\eta-h)}{\sin\eta\sin(2\eta)}
\ge\frac{(w-1)(2-w)}2 . \tag{S2}
$$
末步用 $[0,\pi]$ 上正弦的凹性。在 $1.043\le w\le1.91$，右端最小值在两端之一，均大于 $0.02/0.98$。所以 $w<1.043$，再代回即得 $\delta\ge0.98(2-1.043)(w-1)/2$。

### 第三步　把二次平均误差转成逐点下界

记 $\bar r=n^{-1}\sum r_i$。由离散傅里叶展开，零均值序列的一阶差分平方和至少为原平方和的 $4\sin^2\eta$ 倍。故
$$
\sum_i(r_i-\bar r)^2\le\frac{\sum_i(r_{i+1}-r_i)^2}{4\sin^2\eta}
\le \frac{\sin^2 h}{\sin^2\eta}(Q_c-a)\le w^2\delta.
$$
对固定 $i$，沿环逐项相消得
$$
\bar r-r_i=\sum_{s=0}^{n-1}\frac{n-1-2s}{2n}(r_{i+s+1}-r_{i+s}).
$$
系数的平方和为 $(n^2-1)/(12n)$，由柯西和 $Q_c\ge1-\delta$ 得
$$
\sqrt n\,r_i\ge
\sqrt{1-(1+w^2)\delta}-\pi w\sqrt{\delta/3}
>0.71 .
$$
平方并用 $w<1.043$，便得到 (S1)。

## 2　对同一读数的多条竞争环

环 $C$ 漏掉的全部状态模平方之和为 $1-Q_c\le\delta_C$。若一族环都满足 $\delta_C\le0.02$，且有共同上界 $\delta_C\le D$ 和共同下界 $h_C\ge h_{\min}>0$，只要
$$
D\le0.479\,h_{\min}/\pi , \tag{S3}
$$
则每个环内的每个状态模平方都大于 $D$，故所有环都经过相同的状态集合，且简单性使环长相同。允许顺序不同。也可分别对每条环检验 $D n_C\le0.50$。

**量词**　仅 $\delta\le0.02$ 不足以使 $\min r_i^2>\delta$ 对所有环长成立。例如一个中心在原点的正 $n$ 边形取 $Q_c=0.98$，环外放一状态的模平方为 $0.02$，则 $\delta=0.02$ 而 $\min r_i^2=0.98/n$。因此跨环使用时需要 (S3) 或其他足以压低遗漏量的条件。单环端点排除无需 (S3)。

## 3　相邻整数端点的互斥

固定参考角 $0<H<\pi/2$、$m\ge1$，令 $b=(m-1)/(m+1)$。若竞争条件给出
$$
(1-b)\frac{\cos H}{\cos h}\sqrt{\frac Hh}\frac1{\sqrt{av}}
+b\frac{\tan h}{\tan H}\le1 ,\tag{S4}
$$
则下面的推导适用。式 (S4) 正是将切线证明 (T7) 右侧除以 $A/\sin 2H$ 后要求不超过 1。若原竞争条件更严格，(S4) 亦可改为严格小于。

写 $B(s)=\cos(2s)+\sin(2s)/(2s)$、$y=\log(\tan h/\tan H)$，将 (S4) 改写成
$$
(av)^{-1/2}\le
\mathcal L(h):=
\sqrt{h/H}\,\frac{\cos h}{\cos H}
\left[1-\frac{m-1}{2}(e^y-1)\right].
$$
这里方括号是乘因子，且必须为正。$\log\mathcal L$ 对 $y$ 严格凹，其前两因子的对数导数之和为 $(B(h)-1)/2$，严格递减，最后一因子的对数导数非增。在 $y=0$，函数值为 0，导数为 $(B(H)-m)/2$。故
$$
\delta\le-\log(av)\le 2\log\mathcal L(h)
\le (B(H)-m)\log\frac{\tan h}{\tan H}. \tag{S5}
$$
最后一步在 $h\ne H$ 时严格。

* **较短参考环**　若 $H=\pi/k$ 且 $m\ge B(H)$，严格竞争强制 $h<H$。由 $w\ge1$ 得实际环长 $n\ge k+1$。弱竞争允许 $h=H$，此时 $av=1$。
* **较长参考环**　若 $H=\pi/(k+1)$，$k\ge5$，$0\le B(H)-m\le0.35$，且 $\delta\le0.02$，严格竞争强制 $h>H$。反设 $n\ge k+1$，则 $1<h/H\le w<1.043$，故 $2h<1.043\pi/3$。由 $\sin z\ge z-z^3/6$ 得区间 $H\le s\le h$ 上 $2s/\sin(2s)<1.26$。因而
$$
\delta\le0.35\log\frac{\tan h}{\tan H}
\le0.35\cdot1.26\log\frac hH
\le0.441(w-1)<0.46893(w-1),
$$
与 (S1) 矛盾。因此 $n\le k$。弱竞争若 $n\ge k+1$ 则只可能 $h=H$ 且 $av=1$。

当 $h=H$、$av=1$ 时，由 (S1) 有 $w=1$，且 $Q_c=a=1$。第一步的第二个恒等式令每一步恰为乘 $e^{2\mathrm ih}$，因此为中心在原点的正多边形沿边界一周。若还需给出速率取等条件，须回到边代价极小化及链的守恒关系。

## 4　用于连续变化的支撑线

若同一有限图上的有限族环由同一个连通参数区间筛选，且每个参数至少有一条严格竞争环，单环的严格竞争条件对参数为相对开集，则在每个参数上验证 (S3) 后，所有严格竞争环的环长在整个区间恒定。理由是按环长分组的相对开集两两不交且覆盖区间。若两端分别满足第 3 节的两类严格竞争条件，便产生矛盾。

判定取等时也可以使用弱竞争。若每条环的弱竞争参数集相对闭，且每个参数都有弱竞争环，则按环长分组得到有限个两两不交的相对闭集，覆盖整个区间。连通性同样强制共同环长恒定。较短端点要求 $n\ge k$，较长端点要求 $n\le k+1$。所以 $n$ 为两个相邻整数之一。在对应的那个端点，任何弱竞争环都必须有 $h=H$、$av=1$。若两端的弱竞争环已能直接用同一组 (S3) 界比较，则只需比较这两端，无须检查区间内部。

这给出一个条件式结论。使用时仍须单独证明筛选区间、各处的 $\delta$ 与 $h$ 控制及端点的 $m$ 范围。算术放宽见[有理数复核](check.py)，几何与连通性论证由以上手证承担。
