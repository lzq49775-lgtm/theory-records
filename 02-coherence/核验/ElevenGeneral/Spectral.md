# 有序 Schur 估计与非正交割的压缩

沿用[正文](README.md)的记号。设 $g=1$，故每个 $a_i\ge1$。任一单位向量 $f\in\mathbf 1^\perp$ 给出 $c=f^*B f,\ l=\|Kf\|$。割向量取
$$
 f=(\mathbf1_I-n\mathbf1/11)/\sqrt\kappa,\qquad \kappa=n(11-n)/11.
$$
此时 $c=C/\kappa$ 且 $l\le k=Cu/\sqrt\kappa$。后者由 $Kf$ 在割两侧各自零和、每侧绝对值和至多 $k$ 得到，每侧平方和至多 $k^2/2$。

## 1　由 Schur 位置的有序性提取方向约束

先在任意维对 $A=B+K$ 取复酉 Schur 基，$A$ 上三角，通过每列相位调整使 $f_i$ 非负实数。记
$$
 p_i=f_i^2,\quad x_i=\sum_{j<i}p_j+p_i/2,\quad
 G_{ij}=f_i f_j\operatorname{sgn}(j-i),\quad
 v=Gf,\quad L=\operatorname{diag}(\mathrm i b_i/a_i).
$$
这里 $x_i$ 是一维质量区间的中点，区别于边偏置 $x_e$。于是 $v_i=(1-2x_i)f_i$。逐段积分 $(1-2x)^2$ 给出
$$
 \|v\|^2=(1-\sum_i p_i^3)/3\le1/3 .
$$
由于 $K_{ij}=\operatorname{sgn}(j-i)B_{ij}$ 对 $i\ne j$ 成立，
$$
 \operatorname{Re}\operatorname{tr}G^*K=c-\sum_i a_i p_i,\qquad
 (G^*B)_{ii}=-f_i\overline{(Kf)_i}-\mathrm i b_i p_i . \tag{1}
$$
第二式在全列求和后去掉 $K_{ii}$ 的贡献。矩阵 $GG^*$ 的对角为 $p_i(1-p_i)$，非对角为 $f_i f_j(1-2|x_i-x_j|)$。将非对角的 $(i,j),(j,i)$ 配对，得到
$$
 \operatorname{tr}G^*BG=c-\sum_i a_i p_i^2-2\operatorname{Re} v^*Kf . \tag{2}
$$

对 $s>0$，将 $X=L-sG$ 代入配方下界
$$
 M_K\ge 2\operatorname{Re}\operatorname{tr}X^*K-\operatorname{tr}X^* B X.
$$
只用 $X=L$ 便得 $\Delta\ge0$。代入 (1)、(2)，记 $W_0=\sum_i b_i^2p_i/a_i$，便有
$$
\begin{aligned}
\Delta\ge{}&2s(\sum_i a_i p_i-c+W_0)-s^2(c-\sum_i a_i p_i^2)\\
&+2s\operatorname{Re}(s v-Lf)^*K f\\
\ge{}&2s(1-c+W_0)-s^2(c-\sum_i p_i^2)
       -2s l\sqrt{s^2/3+W_0}. \tag{3}
\end{aligned}
$$
最后一步中 $v$ 实、$Lf$ 纯虚，$\|Lf\|^2\le W_0$。上式没有用到指定本征平面的维数，适用于实部谱隙至少 1、$B>0$ 的任意阶矩阵。

现在取维数十，用 $\tau$ 表示指定共轭对所在两处 $p_i$ 之和。$W_0\ge\rho^2\tau\ge\tau$，且
$$
 \sum_i p_i^2\ge\tau^2/2+(1-\tau)^2/8\ge1/8-W_0/4.
$$
取 $s=2$，若 $l\le\sqrt3$，则 $3W_0-4l\sqrt{4/3+W_0}$ 对 $W_0\ge0$ 非降。因而
$$
 \boxed{\Delta\ge4(1-c)-4(c-1/8+2l/\sqrt3).} \tag{4}
$$
程序仅在 $k^2\le3$ 时用 $k$ 代 $l$，用 $1.155$ 上界 $2/\sqrt3$。这个判据不依赖割与指定平面的夹角。

## 2　压缩后保留整个方向二次型

定义 $\mathcal Z=B+K^*B^{-1}K=A^*B^{-1}A$。令 $E$ 为指定本征向量实虚部张成的二维实不变平面，$P$ 为 $\mathbf 1^\perp$ 内向 $E^\perp$ 的正交投影。压缩到后者的矩阵用撇号表示。因为 $E$ 不变，
$$
 P A f=A'P f,\qquad
 (P f)^*\mathcal Z' (P f)
 =\max_{y\in\operatorname{ran}P}(2\operatorname{Re}y^* A f-y^*B y)
 \le f^*\mathcal Z f. \tag{5}
$$
这一步允许 $f\not\perp E$，也不需要把 $P K f$ 看成 $K'P f$。对 $M_K$ 的各列使用同一变分式，把测试限制到列所属的块，得 $M_K\ge M_{K,E}+M'_K$。两块的谱按重数合成全谱，且每块各有非负的 $\Delta$，故 $\Delta'\le\Delta$。

若 $\Delta\le\delta$，按[十态跨割谱引理第 2 节](../DominantReduction/README.md)与[任意维版本](../ElevenState/High.md)，对 $d=8,10$ 分别取 $1<t_d<d$ 使
$$
 1/t_d+(d-1)^2/(d-t_d)>d+\delta.
$$
另取 $0<h<1$ 使
$$
 h^2((10-2h)/8)^8 < t_{10}((10-t_{10})/9)^9,\qquad p_{10}=h^2.
$$
由八维参数得 $\mathcal Z'\succ I/t_8$，由十维参数得 $\lambda_1(B)\lambda_2(B)>p_{10}$，本征值升序排列。将后者的二阶 Gram 不等式用于实割向量 $f$ 和任意实向量 $y$，因 $Kf\perp f$，得
$$
 |y^*K f|^2 \le \frac{c\,l^2}{p_{10}} y^*B y.
$$
结合 (5)，只要 $P f\ne0$，
$$
 \|P f\|^2 < t_8 c(1+l^2/p_{10}).
$$

最后估计 $E$ 上损失的质量。将 $z$ 整体旋转到实虚部正交，令它们的平方范数为 $a,b$，$a+b=1$。在对应单位向量基下，$B_E$ 的对角为 1，两个非对角为 $\rho(b-a)/(2\sqrt{ab})$。其正定性给出
$$
 (a-b)^2<1/(1+\rho^2)\le1/2,\qquad \min(a,b)>1/7 .
$$
由割向量定义和零质心，
$$
 \|(1-P) f\|^2\le7|f^*z|^2
 \le7(11-n)v^2/\kappa=77v^2/n.
$$
因此在正文使用的 $5\le n\le9$ 区间内，
$$
 \boxed{t_8 c(1+k^2/p_{10})>1-77v^2/n.} \tag{6}
$$
这里十维的二阶 Gram 与八维的压缩下界分别取自不同的矩阵。若将两个参数都从八维矩阵代入前面的未压缩 Gram 估计，需要额外论证。
