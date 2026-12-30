# 跨割配对与内端势差

沿用[谱与几何界](Spectral.md)。内点为最小环上的点，外点为其余点。跨割边的方向全部固定为从内到外。

## 1　把有符号偏置拆成两边一组

按 $b_e/C$ 给跨割边赋概率，$x_e$ 均值为零。将正偏置边和负偏置边按质量 $(b_e/C)|x_e|$ 配平，每个正负匹配量 $m$ 给出原边概率 $m/x_+$ 与 $m/|x_-|$ 的两点分布，再将这两个概率归一。原分布即这些分布按两概率之和加权的混合。零偏置边单列，每组作同一条边的两个相同副本，权各半。

一组内记两边偏置为 $a,-b$，概率为 $g,1-g$，$a,b>0$ 时
$$
 y=2ga=2(1-g)b=\mathbb E_{\rm group}|x|,\quad
 h=|2g-1|,\quad
 q=\mathbb E_{\rm group}x^2=ab=\frac{y^2}{1-h^2}.
$$
这两个变量 $h,g$ 只在配对中使用。由 $a,b<1$ 得 $y+h\le1,\ q\le y/(1+h)$。零组取 $y=h=q=0$。熵产按组的下界为
$$
 \mathbb E_{\rm group}4x\operatorname{atanh}x
    \ge H_0(q)=4q(1+q/3+q^2/5+q^3/7).
$$
这是正项级数截断并对 $x^2$ 用 Jensen 不等式的结果。

重新编号使正边内端为 $0$，负边内端为 $j\in\{0,\ldots,n-1\}$。令 $o$ 指示两外端是否相异，$\chi=\sqrt{(\mathbf1_{j>0}+o)/2}$。对[谱证明](Spectral.md)的割向量 $f$，用 $K\mathbf1=0$ 把 $K f$ 写成跨割各边在两端同号的分量，每端为 $b_e x_e/\sqrt\kappa$。因此单组对 $(\sqrt\kappa/C)K f$ 的向量贡献在每一侧为大小 $y/2$ 的一正一负，同端点时相消。该向量范数为 $\chi y$。合并后
$$
 \|Kf\|\le C\,\mathbb E_{\rm pair}\chi y/\sqrt\kappa
    \le C\sqrt{\mathbb E_{\rm edge}x^2}/\sqrt\kappa .
$$
这里 $\mathbb E_{\rm pair}$ 是按各组混合权取均值。

## 2　从整段势差扣除横向余量

记 $\delta_0=r_0 c_0$，下标按 $n$ 取模，
$$
 z_i=\delta_0+y_i,\qquad y_i=r_0 c e^{2\mathrm i i e}+u_i,\qquad
 u_i=r_0\sum_{k=2}^{n-1}c_k e^{2\mathrm i k i e}.
$$
其中 $e=\pi/n$，指数中的直立 $\mathrm i$ 表示虚数单位。定义
$$
 B_i=-\mathrm i e^{-\mathrm i(2i+1)e}(y_{i+1}-y_i)
   =2r_0\sum_{k=1}^{n-1}\sin(ke)c_k e^{\mathrm i(k-1)(2i+1)e}.
$$
沿用 $l_0=2r_0\sin e$ 处的支撑 $U,V$。记 $b_*=.626,.601,.529$，依次对应 $n=6,7,8$。[matrices.py](matrices.py) 验证
$$
 l_i=|B_i|\le 2r_0\left(\sin e+
   \sqrt{\frac{\mathcal T-T}{d}\sum_{k=2}^{n-1}\frac{\sin^2(ke)}{W_k}}\right)<b_* .
$$
支撑余项满足
$$
 D_i=H(l_i)-U\operatorname{Re} B_i-Vl_i^2
    \ge U(l_i-\operatorname{Re}B_i)\ge\frac{U}{2b_*}(\operatorname{Im}B_i)^2.
$$
因环上费用和为零，记 $L_0=2\sqrt n U\sin e,\ T_0=(L_0+4V\sin^2e)/s>T$，有
$$
 \sum_i D_i=tA_I-V\sum_i l_i^2-L_0 c
 \le(t-T)s+m_v(v^2+Z^2)+\sum_{k=2}^{n-1}m_k |c_k|^2,
$$
$$
 m_k=t(\sin(2ke)-s)-4V(\sin^2(ke)-\sin^2 e)+L_0/(1+c_{\min}).
$$
这里用 $1-c=(1-c^2)/(1+c)$ 及表中 $m_v\ge m_n$。

平移后令 $\phi_i=\phi_i^\circ+t[\delta_0,y_i]$，$\phi_i^\circ$ 为以 $y_i$ 计算的均值零的环势。则
$$
 \phi_0^\circ-\phi_j^\circ=\sum_i w_i\{H(l_i)-t[y_i,y_{i+1}]\},
 \qquad w_i=\mathbf1_{i<j}-j/n.
$$
方向由正边起点 $0$ 沿最小环走到负边起点 $j$。令 $\pi_j=\max_i w_i$。若 $j=0$ 则 $\pi_j=0$，若 $j>0$ 则 $\pi_j=(n-j)/n$。于是
$$
 \sum_i w_i D_i
 \le\pi_j\sum_i D_i-\mathbf1_{j>0}\frac{U}{2b_*}
                     \sum_{i=j}^{n-1}(\operatorname{Im} B_i)^2. \tag{1}
$$


去掉 $D_i$ 后费用的常数部分对零和权 $w_i$ 无贡献。写 $f_k=k-1$，
$$
 G=U+4V r_0 c\sin e,\qquad
 p_k=r_0\frac{G\sin(ke)-t r_0 c\sin((k+1)e)}{\sin(f_ke)}.
$$
费用的一次项为
$$
 \sum_{k=2}^{n-1} 2p_k\sin(f_ke)
       \operatorname{Re}(c_k e^{\mathrm i f_k(2i+1)e}).
$$
这是势的一次项 $-\sum_k p_k\operatorname{Im}(c_k e^{2\mathrm i f_k i e})$ 在 $i$ 与 $i+1$ 的差。二次项连同 (1) 的频率项用一个实矩阵界
$$
 \sum_i w_i(V|u_{i+1}-u_i|^2-t[u_i,u_{i+1}])
 +\pi_j\sum_{k=2}^{n-1}m_k|c_k|^2
 -\mathbf1_{j>0}\frac{U}{2b_*}\sum_{i=j}^{n-1}(\operatorname{Im}B_i)^2
 \le Q_j R^2. \tag{2}
$$
具体地，设 $\zeta=\exp(2\mathrm i e)$，左侧首项用 $c_k$ 的 Hermitian 矩阵，其 $(k,l)$ 元为
$$
 \frac1n\sum_i w_i \zeta^{(l-k)i}
 \left[V(\zeta^{-k}-1)(\zeta^l-1)
       -\frac{t}{2\mathrm i}(\zeta^l-\zeta^{-k})\right].
$$
[matrices.py](matrices.py) 按先实后虚排列，实分块为 $[\operatorname{Re},-\operatorname{Im};\operatorname{Im},\operatorname{Re}]$，再加对角项，减去横向实向量的外积。矩阵对 $t$ 仿射，$t=T,\mathcal T$ 两端用严格正主元的 Schur 补认证右减左正定。程序二分选择 $Q_j$，二分起点不要求失败，最后对选取值重新检查。$Q_j$ 可以为负。

## 3　联合投影两个端点

置 $\theta=2je$，求和下标固定 $k=2,\ldots,n-1$。定义
$$
 C_2=\sum_k r_0^2/W_k,\qquad
 D_j=\sum_k r_0^2\sin^2(f_k\theta/2)/W_k,\quad
 P_j=4\sum_k p_k^2\sin^2(f_k\theta/2)/W_k,\quad
 E_j=-r_0\sum_k p_k\sin(f_k\theta)/W_k .
$$
$P_j,E_j$ 的上界只需检查 $t=T,\mathcal T$ 和 $c=c_{\min},1$ 四个角点，因 $p_k$ 分别仿射。对任意 $J>0$，取
$$
 \begin{aligned}
 L_R^2={}&J^2(C_2-(1-h^2)D_j)+2Jy E_j+y^2 P_j,\\
 L_Z^2={}&r_0^2\left[J^2(1-(1-h^2)\sin^2(\theta/2))
     +2Jy t c r_0\sin\theta+4y^2(tc r_0)^2\sin^2(\theta/2)\right].
 \end{aligned}
$$
则内端项满足
$$
 \begin{aligned}
 &J(g|z_0|+(1-g)|z_j|)-y(\phi_0-\phi_j)\\
 &\ \ge Jr_0 c-L_R R-L_Z Z\\
 &\qquad -y\left\{\pi_j[(t-T)s+m_v(v^2+Z^2)]
                 +Q_j R^2+2\mathcal T r_0\sqrt{D_j} ZR\right\}. \tag{3}
 \end{aligned}
$$

为核对交叉项，将 $z_0,z_j$ 分别投影到单位方向 $1,e^{\mathrm i\theta}$。每个 $c_k$ 的实、虚部在减去势差一次项后，系数为
$$
 Jr_0(g+(1-g)\cos(f_k\theta),-(1-g)\sin(f_k\theta))
       -yp_k(\sin(f_k\theta),\cos(f_k\theta)-1).
$$
模平方除以 $W_k$ 后求和正是 $L_R^2$。$c_0$ 的系数为
$$
 Jr_0(g+(1-g)\cos\theta,(1-g)\sin\theta)
     +y t r_0^2 c(\sin\theta,1-\cos\theta),
$$
模平方给 $L_Z^2$。其余平移混合项用 $|u_0-u_j|\le2\sqrt{D_j}R$。应用柯西不等式、(1)、(2) 即得 (3)。每组可独立重新编号和旋转，$v,Z,R,c$ 均不变。

[params.txt](params.txt) 的各组表头为 $n$、[几何表](Spectral.md)六个参数乘 $10^3$、$C_2,s$ 的上界乘 $10^5$。对每个 $j$ 后列八个整数，除以 $10^5$ 分别为 $D_j$ 的下上界、$P_j,E_j,Q_j$ 的上界、$\sin^2(\theta/2)$ 的下上界、$\sin\theta$ 的上界。计算 $L_Z^2$ 中的有符号一次项时，程序对 $tc\in[Tc_{\min},\mathcal T]$ 取区间乘积上端。

