# 七点环高段的增广割

只处理[配对证书](Certificate.md)尚余的 $n=7,\ v\ge D_7=\lfloor2^{38}/7\rfloor2^{-38},\ V<0$。这一段在配对证书取 $\eta=0,\ \rho_-=\rho_0=1.29$。因此
$$
 t>\frac{11\rho_0^2+25-(25-\mathcal T^2 v^2/8)v^2}{\rho_0}. \tag{1}
$$
以下允许重新选割和外部乘子。此前的负上界只用于得到 (1)。

## 1　单端横向余量与共同支撑

沿用[配对证明](Pairs.md)中的 $B_i,D_i,m_k,p_k,u_i$。将任一内端重新编号为 0。取
$$
 w_i=(n-1-2i)/(2n),\quad \tau=(n-1)/(2n)=3/7,\qquad
 C_r=.574,\quad A_r=2.85,\quad Q_r=.9,\quad b_*=.57.
$$
此时 $v\ge D_7>.1428$，[谱证明式 (6)](Spectral.md)允许用 $R^2\le(\mathcal T-T)/d-.1428^2$。由 [transverse.py](transverse.py) 核对 $|B_i|\le b_*$，以及
$$
 \sum_{k=2}^{n-1}r_0^2/W_k\le C_r^2,\qquad
 \sum_{k=2}^{n-1}p_k^2/W_k\le A_r^2 .
$$
因 $\phi^\circ$ 在环上均值为零，$\phi_0^\circ$ 等于用上述 $w_i$ 对平移后费用加权的和。类似配对证明式 (1)，上界 $\sum w_iD_i$ 时，$\tau-w_i=i/n$。因此使用矩阵界
$$
 \sum_i w_i(V_\ell|u_{i+1}-u_i|^2-t[u_i,u_{i+1}])
 +\tau\sum_{k=2}^{n-1} m_k|c_k|^2
 -\frac{U}{2b_*}\sum_i\frac in(\operatorname{Im} B_i)^2
 \le Q_rR^2 . \tag{2}
$$
$V_\ell$ 是边长支撑中二次项的系数。首项矩阵为纯虚 Hermitian 矩阵，因为系数 $c_k$ 同时共轭使 $u_i$ 变为 $\overline{u_{-i}}$，把边 $i$ 变到边 $n-1-i$，面积保持，权反号。程序保留其虚部并加上余下实二次型，在 $t=T,\mathcal T$ 以正主元 Schur 补验证 (2)。同一共轭反序将 $\phi_0^\circ$ 变为 $-\phi_0^\circ$，$\operatorname{Im}B_i$ 变号并换序，因此同样的上界适用于反号后的势。令
$$
 P_*=\left[\tau((t-T)\cdot .782+m_v(v^2+Z^2))+Q_r R^2\right]_+ .
$$
于是 $|\phi_0^\circ|\le P_*+|\sum p_k\operatorname{Im}c_k|$，其中 $.782\ge s$。

令 $c_-$ 为 $c$ 的下界。给定 $J\ge0,\ 0\le u\le U_0\le2$，取 $m_0=r_0c_-$。当 $J\ge\mathcal T r_0 Z U_0$ 时置 $m_1=m_0$，其余情况 $m_1=r_0+C_r R$。则任一环内点满足
$$
 \begin{aligned}
 J|z_i|-u|\phi_i|&\ge\Psi(J,u;U_0),\\
 \Psi(J,u;U_0)&=Jm_0-uP_*-
    Zr_0\sqrt{J^2+u^2\mathcal T^2 m_1^2}
    -R\sqrt{J^2 C_r^2+u^2 A_r^2}.
 \end{aligned} \tag{3}
$$
这沿用[十态联合支撑](../TenState/Cuts.md)第 1 节。将 $|y_i+\delta_0|$ 投影到 $y_i$ 的方向，平移项 $t[\delta_0,y_i]$ 方向垂直，故合并为 $J|y_i|-Zr_0\sqrt{J^2+u^2\mathcal T^2 |y_i|^2}$ 的下界。$y_i=0$ 时亦成立。第一种情形该函数随 $|y_i|$ 非降且斜率至多 $J$，第二种直接用 $|y_i|\le r_0+C_r R$ 控制根号。将 $y_i$ 的投影实部与势的一次项虚部合并用加权柯西，得到 (3)。盒内 $Z,R,P_*$ 用上界，$c_-$ 用下界，$m_1$ 的分支在整段 $0\le u\le U_0$ 保持不变。


## 2　把一个外点并入

令 $\mu=\max_{j\notin I}|z_j|$，选取达到最大值的外点 $a$。七点环由[谱证明](Spectral.md)知 $\mu\le v<10/\mathcal T$。有 $H(l)\ge10l$，这是由 $\operatorname{atanh}x\ge x$ 后配方得到。再用 $|[z_i,z_a]|\le\mu l_{ia}$，对 $0\le D\le10-\mathcal T\mu$ 得
$$
 g_{ia},g_{ai}\ge D(|z_i|-\mu).
$$
取 $D$ 为 $(10-\mathcal T\mu_+)_+$ 向下舍入的值，$\mu_+$ 是 $\mu$ 的盒上端。原有可行势保证所有内点给出的区间 $[\phi_i-g_{ia},\phi_i+g_{ai}]$ 交集非空。将 $\phi_a$ 改为交集中最接近零的点，由 (3)
$$
 |\phi_a|\le P_a=[D\mu_+-\Psi(D,1;1)]_+ .
$$
这样 $I^+=I\cup\{a\}$ 内的所有边满足势差约束。外部不需要使用该势。

## 3　逐边切线和统一的割上界

取 $F=I$ 或 $I^+$，$m=|F|,\ \kappa=m(11-m)/11$，$C$ 取新割的总交通量。外部范数 $v_F$ 对应为 $v$ 或 $\sqrt{v^2-\mu^2}$，其区间记 $[v_-,v_+]$。外部振幅上界 $M$ 对应为 $\mu_+$ 或 $\min(\mu_+,v_+)$。设 $t_-\le t\le t_+$。取整数 $19\le T_o\le32$，置
$$
 \lambda=T_o^2 v_+^2/8,\qquad
 (\beta_i,T_i)=\begin{cases}(25,t)&i\in F,\\(\lambda,T_o)&i\notin F.\end{cases}
$$
按[配对证书第 1 节](Certificate.md)重新定义 $\mathcal E$。因 $t+(T_o-t)v_F^2>11(1.29+1.35)$，且程序要求 $25-\lambda+(T_o-t_+)\rho_0\ge0$，
$$
 \mathcal E\le V_*=
 [11\rho_0^2+25-t_-\rho_0-(25-\lambda+(T_o-t_+)\rho_0)v_-^2]_+ .
$$
仍按跨割边从内到外取向，内部贡献至少 $-\sum_{\partial F}J_e\phi_i$，外部贡献非负。

跨割混合项系数长度满足
$$
 \begin{aligned}
 F_e^2&=(25+\lambda+(25-\lambda)x_e)^2+
        (t-T_o+(t+T_o)x_e)^2\\
 &\ge\frac{4(25 T_o+\lambda t)^2}{(25-\lambda)^2+(t+T_o)^2}
 \ge100\lambda.
 \end{aligned}
$$
第一步对 $x_e$ 在实轴取极小。第二步清分母后差为 $4(25-\lambda)[25 T_o^2-\lambda t^2-25\lambda(25-\lambda)]$，程序检查 $\lambda<25,\ v_+^2(\mathcal T^2+625)<200$。所以[配对证书](Certificate.md)第 1 节的跨割配方下界关于外端振幅非增，可以逐边用 $M$ 代替实际振幅。

对跨割边按 $b_e/C$ 取均值，令 $q=\mathbb E x_e^2$。因 $\mathbb E x_e=0,\ T_o<t\le t_+$，
$$
 \mathbb E F_e\le\sqrt{\mathbb E F_e^2}\le
 \mathcal F(q)=
 \sqrt{(25+\lambda)^2+(t_+-T_o)^2+((25-\lambda)^2+(t_++T_o)^2)q}.
$$
使用[谱式 (5)](Spectral.md)及 $\delta=3.413$。设
$$
 \begin{aligned}
 G(q)&=\lambda M^2-(J+M\mathcal F(q))^2/100-
         V_* \alpha_{3.413}(\kappa,\sqrt q),\\
 h_i(y)&=4y+4y^2/3+4y^3/5+
 \begin{cases}
 \Psi(J,2\sqrt y;2)&i\in I,\\
 J\mu_--2\sqrt y P_a&i=a\text{ 且 }F=I^+ .
 \end{cases}
 \end{aligned}
$$
那么 $\mathcal E/C-V_*/C\ge G(q)+\mathbb E h_i(x_e^2)$。$G$ 与每类 $h_i$ 均为凸函数，因负的非负仿射函数平方根凸。对 $G$ 在 $0<q_0<1$ 作公共下切线 $L$，对 $h_i$ 分别在正点 $y_i<1$ 作下切线 $l_i$。程序仅在每类都满足 $L(0)+l_i(0)>0,\ L(1)+l_i(1)>0$ 时接受。如此逐边为正，平均后 $\mathbb E L(x_e^2)=L(q)$，与 $\mathcal E\le V_*$ 矛盾。


## 4　盒子覆盖

[exterior.cpp](exterior.cpp) 在
$$
 (v,Z,R,\mu)\in[D_7,.30]\times[0,.23]\times[0,.30]^2
$$
中验证。$7 Z^2\le4v^2$ 保证第二个上界。利用 $v/2\le\mu\le v$ 及[配对证书](Certificate.md)第 2 节外部均值上界收紧盒子。后者在固定 $v$ 上端时，对 $Z$ 的最大值位于 $Z=v_+/\sqrt7$ 截到本盒区间的位置。对 $t$ 取[谱式 (6)](Spectral.md)及 (1) 两个下界的较大者。(1) 的减项中 $(25-\mathcal T^2v^2/8)$ 用 $v$ 下端，末乘 $v^2$ 用上端。若 $t$ 下界达到 $\mathcal T$ 则舍去。

对其余盒要求 $\sqrt{1-v^2-Z^2-R^2/w}$ 的下界至少 $.945$。将 $t$ 下界到 $\mathcal T$ 等分六段，各段按 $t_+$ 和 $R$ 上端、$v,Z$ 下端求 $P_*$ 上界。先试原割，再试增广割。每段至少一个割通过才接受该盒。否则沿一维二分，共用切点，深度超限或无法细分时会报错。propose 只生成候选，verify 以二进有理区间检查。结果见[重放日志](certificate.txt)，七点环高段负上界分支由此闭合。

