# 切线证明的一个显式充分阈值

这里量化[切线证明](Tangent.md)第 2、4、5 节中的“充分小”。结论是 **$\rho\ge10^{50}$ 足以保证 (T1)**。数值刻意留有很大余量，仅用于给出可核对的存在性上界，不能据此估计真实转折位置。下述有限小数均指精确有理数。

取 $t=1/\rho\le10^{-50}$。[有理证书](../../07_Coherence/constant.py)给出
$$
0.79<x_*<0.80,\qquad 0.18<C_*<0.19 .
$$

## 1. 量化一条候选环

沿用切线证明第 2 节全部记号，设
$$
t\le\epsilon\le10^{10}t,\qquad
\mathcal P\ge C_*-\epsilon^2,\qquad
|y/t-1|\le\epsilon .
$$
尤其 $\epsilon^2/t\le10^{-30}$。以下证明
$$
Q_c\ge1-24\epsilon^2,\qquad
\min_{i\in c}|z_i|^2\ge t/50,\qquad
n\ge7,\qquad |x_n-x_*|\le100\epsilon. \tag{E1}
$$

由 $\mathcal P=\xi/(\pi\mathbb E_\nu g)$、$\xi\le m\le1$ 知 $\mathbb E_\nu g\le2$。结合 $m/(\pi\mathbb E_\nu g)\le C_*$，得 $\xi/m\ge1-6\epsilon^2$。用 $g''\ge2/3$ 在 $x_*$ 处的支撑抛物线，
$$
\frac{\pi C_*}{3}\mathbb E_\nu(x_i-x_*)^2
\le \pi C_*\mathbb E_\nu g-m
\le\pi\epsilon^2\mathbb E_\nu g .
$$
于是 $\mathbb E_\nu(x_i-x_*)^2\le36\epsilon^2$、$|m-x_*|\le6\epsilon$ 及 $|\xi-x_*|\le7\epsilon$。第 2 节的 Hölder 估计给
$$
\mathbb E_\nu q_i\sqrt{x_i/m}\ge\sqrt{\xi/m}\ge1-6\epsilon^2.
$$
故 $\mathbb E_\nu(q_i-\sqrt{x_i/m})^2\le12\epsilon^2$。由 $m>0.7$ 及 $\mathbb E_\nu(\sqrt{x_i/m}-1)^2\le36\epsilon^2/m^2$，
$$
\mathbb E_\nu(q_i-1)^2\le300\epsilon^2,\qquad
1-150\epsilon^2\le\mathbb E_\nu q_i\le1.
$$

代入 $L_0^2=4\xi y^3/\pi$、$z_c=\xi y/[\pi(\mathbb E_\nu q_i)^2]$，得
$$
L_0\le2t^{3/2},\qquad
|z_c-x_* t/\pi|\le5t\epsilon,\qquad
t/10\le z_c\le t,\qquad s\le20/t .
$$
这里最后一式用 $z_c\le1/[s(\mathbb E_\nu q_i)^2]$。因此
$$
\sum_i x_i[(x_i-x_*)^2+(q_i-1)^2]\le10^4\epsilon^2/t\le10^{-26}.
$$
令 $a_i=x_i q_i$，可知 $|a_i-x_i|\le10^{-13}$。边分为两类。若 $x_i<0.01$，则 $a_i<0.02$。其余边有 $|x_i-x_*|\le10^{-12}$，故 $x_i,a_i\in[0.75,0.85]$。因 $m>0.7$，后一类至少有一条。

在 (T3) 中，
$$
\frac{(2\pi A^3)^{1/4}}{H^{3/4}}\ge (\xi/m)^{1/4}\ge1-6\epsilon^2 .
$$
因此 $Q_c\ge1-24\epsilon^2$ 且 $\sum_i(\sqrt{b_i}-\sqrt{w_i})^2\le24\epsilon^2$。因 $u=H/(sL_0^{4/3})\in[1/2,1]$，
$$
\left|\sqrt s\,|z_i|-a_i^{2/3}/\sqrt u\right|
\le\sqrt{20/t}\,(5\epsilon+2t^{3/2})<10^{-6}.
$$
两类边分别对应 $\sqrt s\,|z_i|<0.2$ 和 $\sqrt s\,|z_i|>0.7$，而相邻差至多 $2\sqrt{20}\,t$。故只有后一类，每个顶点模平方至少 $0.49/s\ge t/50$。

所有 $x_i\ge0.75$ 后有 $\sum_i(a_i-x_*)^2\le1000 n\epsilon^2$，由 $a_i\ge0.75$、
$z_c\le\sum a_i^2/(\sum a_i)^2$ 及第 2 节的反向等周估计，
$$
1-6\epsilon^2\le n z_c\le1+2000\epsilon^2.
$$
下界直接使用 $2\pi A^3/H^3\ge\xi/m$。由此 $|1/n-x_* t/\pi|\le6t\epsilon$，因此 $n\ge7$、$h_n=\pi/n\le2t$。最后 $0\le\tan h-h\le2h^3$ 对 $0\le h\le2t$ 成立，故 $|x_n-x_*|\le100\epsilon$。这就证明 (E1)。因为 $24\epsilon^2<t/50$，满足此节假设的两条候选环必定经过同一批状态，即使各自取用的 $\epsilon$ 不同。

## 2. 两次支撑线筛选

令 $1\le k\le10^9$，假定
$$
|P_0-C_*|\le k^2t^2,\qquad |m_0-2|\le k t .
$$
若一条环满足 (T9)，则满足第 1 节的假设，取 $\epsilon=10kt$ 即可。确实，由切线证明第 4 节，
$$
F(r_*)-1=\frac{(m_0-2)^2(4m_0+1)}{27m_0^2}\le k^2t^2,\qquad
F(r_c)\ge P_0/C_*\ge1-6k^2t^2.
$$
由于 $1.99<m_0<2.01$，$m_0(r_c+r_*/2)\ge1/2$。利用该节差值恒等式，$|r_c-r_*|\le4kt$ 且 $|r_*-1|\le kt$。同时 $\mathcal P\ge P_0/F(r_*)\ge C_*-2k^2t^2$。这验证筛选条件。

为选初始系数，注意对 $0.7\le x\le0.9$，
$$
|G''(x)|\le500,\qquad
\left|\frac d{dx}\frac{x}{(1-x^2)\operatorname{atanh}x}\right|\le200 .
$$
直接对 $G=x^2/(\pi u)$ 与 $xu'/u$ 求导，使用 $u=\operatorname{atanh}x\ge0.7$、$u'\le6$、$u''\le60$ 即可。又对 $0\le h\le2t$，$0\le1-K(h)\le2h^2$，因为 $h\cot h\ge\cos h$。

* 第一次取 $k=100$、$P_0=C_*-10^4t^2$、$m_0=2$。$N_0=\pi/\arctan(x_*t)>3/t$，其最近整数 $n\ge2/t$ 满足 $|h_n-\arctan(x_*t)|\le t^2/3$，故 $|x_n-x_*|\le t$，$h_n\le2t$。由 $G'(x_*)=0$ 与上述导数界，最近整数环有 $P_n\ge C_*-300t^2>P_0$。对任何优于 $P_0$ 的链，第 5 节选出的第一条环满足 (E1)，其中 $\epsilon=10^3t$。
* 以第一条环的长度 $n$ 为准，$|x_n-x_*|\le10^5t$ 且 $h_n\le2t$。故 $|P_n-C_*|\le10^{13}t^2$、$|m_n-2|\le2\cdot10^7t$，特别是 $m_n\ge5/3$。第二次取 $k=10^9$，以 $P_n,m_n$ 作为 (T9) 参数。所有满足它的环都满足 (E1)，其中 $\epsilon=10^{10}t$，因而均与第一条环同长，适用 (T6)。

至此切线证明第 5 节的求和及取等论证可原样使用，得到 $\rho\ge10^{50}$ 时的精确最优式和取等必要性。

## 3. 算术复核

本地执行 [check_explicit.py](check_explicit.py) 会先复跑主稿的有理根区间证书，再用 Python 标准库的有理数运算复核上述常数的放宽、两类边之间的间隔、支撑线参数范围及导数上界。结果见 check_explicit.log。脚本只检查标量比较，几何与近取等论证仍以正文的纸笔证明为准。
