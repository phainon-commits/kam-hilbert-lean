# 分离角权与状态权后的任意正拉伸指数

## 定理

给定 $\beta>0$，任意固定实裸谱 $\nu_j$ 满足 $|\nu_j|\le C_\nu j^m$，其中 $m\ge0$ 有限。考虑

$$
H=\sum_{j\ge1}\left(\nu_j I_j+\tfrac12I_j^2\right)
+\varepsilon P(z,\bar z),\qquad I_j=|z_j|^2/2,\quad
z_j=\sqrt{2I_j}\,e^{i\varphi_j}.
$$

采用 $\lambda=-\sum_j I_j\,d\varphi_j$、$\iota_{X_H}d\lambda=dH$。设 $c_{pq}=\overline{c_{qp}}$，且对某 $h>0$ 有

$$
\mathfrak B=\sum_{p,q}|c_{pq}|8^{|p+q|_1}
\exp\!\left(2h\sum_j j^\beta(p_j+q_j)\right)<\infty .
\tag{1}
$$

这是对发生在各模上的总次数加权的拉伸指数条件。下文证明对任意 $\beta>0$ 均可用。选整数 $A\ge8$、$A>2m+1$、$A\ge\beta$，再取整数 $B\ge A+2$、$B\ge m$、$B\ge\beta$。分别设置

$$
a_j=j^{-A},\qquad b_j=j^\beta,\qquad w_j=j^B .
$$

取产品均匀参数 $\xi\in[0,1]^\mathbb N$、$d(\xi,\xi')=\sup_jj^{-2}|\xi_j-\xi'_j|$，$I_j^0=a_j(1+\xi_j)$，$\omega_j=\nu_j+I_j^0$。

下文给出只依赖 $(\beta,m,C_\nu,A,B,h)$ 的正阈值 $\eta_0$。若 $0<\gamma\le1$ 且 $|\varepsilon|\mathfrak B/\gamma^2\le\eta_0$，则在补产品概率 $O(\gamma)$ 的紧参数集上存在联合积连续的解析整图

$$
\varphi=\theta+u,\qquad I=I^0+\gamma v,
$$

所有轨道是全时间 Hilbert 强解，并按 $\theta(t)=\theta(0)+t\omega$ 在各自的紧环面上等分布。图的有限角方向各向同性。在物理初值的每个固定真实相位上，独立均匀 $I_j\in[a_j,2a_j]$ 的补概率也是 $O(\gamma)$。角和作用量的联合可测性同样成立。

## 三种权重分别负责的量

参考作用量衰减 $a_j$ 保证物理强域，因为 $\sum_j j^{2m}a_j<\infty$。角权 $b_j$ 只放进 $e^{s|k|_b}$，$|k|_b=\sum b_j|k_j|$，由它决定扰动必须付出的高模解析权。状态权 $w_j$ 放进向量、矩阵和张量的空间指标绝对和，允许它比 $b_j$ 大很多。该分离使 $a_jw_j\ge j^2$，所以物理归一化作用量的第 $j$ 坐标位移仍可用 $j^{-2}$ 求和。角微分在此代价改变为一个固定的幂次损失。

$I^0$ 并不需要属于状态加权空间，$\omega$ 也不需要。状态变量是平移后的 $y=(I-I^0)/\gamma$，缺陷先取消两边共同的 $\omega$。被积的线性能量项 $\sum_j\omega_j v_j$ 仍绝对收敛，因为 $B\ge m$。

## 非共振概率与广义反演

对非零有限支撑 $k$ 定义

$$
\mathfrak D_A(k)=\prod_{k_j\ne0}(1+j^{A+4}|k_j|^2),\qquad
G_\gamma=\{\xi:\ |k\cdot\omega|\ge\gamma/\mathfrak D_A(k)\ \text{对所有 }k\ne0\}.
$$

条件于除一个活动参数外的其余参数，坏区宽度至多
$2\gamma j^{A}/(|k_j|\mathfrak D_A(k))$。
再对活动坐标求和，各坐标的末端代价至多 $j^{-4}$，其余指数因子形成收敛乘积。由此得 $\mu(G_\gamma^c)\le8e^{48/11}\gamma$，与平方谱无关，裸谱也无需成对分离。

记 $M=|k|_b$，$u_0=1/(1+\beta)$，$v_0=(1+u_0)/2<1$，$Q_0=\max(2,(A+4)/\beta)$。若支撑数为 $r$，则 $r\le[(1+\beta)M]^{u_0}$，并且 $j^{A+4}|k_j|^2\le M^{Q_0}$。利用 $\log M\le M^a/(ea)$ 对 $M\ge1,a>0$，得到

$$
\log\mathfrak D_A(k)\le C_\beta M^{v_0},\qquad
C_\beta=(1+\beta)^{u_0}
  \left[\log2+\frac{Q_0}{e(v_0-u_0)}\right].
$$

因为 $A\ge8$，两个参数间有 $|k\cdot(\omega-\omega')|\le M d(\xi,\xi')$。逐模除法与端点差商给出总乘子界
$(\mathfrak D_A+M\mathfrak D_A^2)/\gamma\le\exp(C_D M^{v_0})/\gamma$，可取 $C_D=2C_\beta+\log2+1/(e v_0)$。对带损失 $a>0$ 最大化 $C_D M^{v_0}-aM$，得到零平均逆的界

$$
\begin{gathered}
\|L^{-1}g\|_{s-a}^\gamma\le\gamma^{-1}L_a\|g\|_s^\gamma,\quad
L_a=\exp(K a^{-r_0}),\\
r_0=\frac{v_0}{1-v_0},\quad K=(1-v_0)C_D(C_Dv_0)^{r_0}.
\end{gathered}
\tag{2}
$$

使用的是 Wiener 空间值的上确界加 $\gamma$ 倍参数 Lipschitz 范数。没有要求把频率参数在好集补隙中延拓。

## 微分损失与原扰动估计

令 $p_0=B/\beta\ge1$，$D_0=\max(1,(p_0/e)^{p_0})$，$\mathcal D_a=D_0a^{-p_0}$。对每个 Fourier 模态有

$$
\sum_j w_j|k_j|\le M^{p_0},\qquad
\|Dg\|_{s-a}^\gamma\le\mathcal D_a\|g\|_s^\gamma .
\tag{3}
$$

事实上在支撑上 $j^{B-\beta}\le M^{(B-\beta)/\beta}$，再对 $\sum b_j|k_j|$ 求和。$L$ 的同类估计仅多一个与 $C_\nu$ 有关的固定因子，因为 $|\omega_j|\le(C_\nu+2)w_j$，而参数差仍由 $M$ 控制。

设 $y=(I-I^0)/\gamma$，修正 $U=(u,v)$。在 $\|U\|^\gamma_s\le1/8$、$s\le h$ 时，按单项在角位移上加半径 $1/4$ 的常偏移，并在实际作用量上加半径 $a_i/4$ 的常偏移。因为 $\gamma\|v_i\|\le a_i/8$，平方根用同一 Wiener 二项级数。固定单项的尺度仍为 $8^N e^{sM}$，其中 $M=\sum_j j^\beta(p_j+q_j)$。Cauchy 的每个作用量因子至多 $4j^A\le4M^{A/\beta}$。到四阶共给 $24\cdot4^4 M^{4A/\beta}$。至多三个张量指标的权给 $M^{3B/\beta}$，有限支撑的计数给 $8M^3$。

取参数差商时，在两个端点的裸中心与修正之间作线段插值，并沿用相同的 Cauchy 余量。第四阶界已包含新增微分指标的代价，只需对位移取未加权的坐标绝对和。乘 $\gamma/d$ 后，裸作用量位移至多为 $\gamma\sum_j j^{2-A}$，角与缩放作用量的修正位移合计至多为 $1/4$。合并上确界和差商时乘 $4$ 足够。

设 $N_*=\lceil 4A/\beta+3B/\beta+3\rceil$，以及

$$
C_h=2^{24}N_*!\max(1,h^{-N_*}).
$$

对平移并除 $\gamma$ 后的真实 Hamilton 向量场
$X=(\omega+\gamma y,0)+Y$，由 (1) 和 $M^{N_*}e^{-hM}\le N_*!h^{-N_*}$，得到

$$
\|D_{\rm st}^{j}Y(\theta+u,v)\|^\gamma_s
\le C_h|\varepsilon|\mathfrak B/\gamma,\qquad j=0,1,2 .
\tag{4}
$$

此处状态向量空间用 $\sum w_i|v_i|$，矩阵用 $\sum w_iw_j|M_{ij}|$，两分块单位化与审稿所述一致。Cauchy 第四阶只用于二阶向量导数的参数差。每个原单项只含有限坐标，所有逐项运算由刚给出的统一和界传递。

## 无维数因子的校正步骤

记 $K=(\theta+u,v)$，$E=X(K)-LK$，$e=\|E\|_s^\gamma/\gamma$。设
$\|U\|_s^\gamma+\|DU\|_s^\gamma\le1/16$，并设 (4) 的右端不超过 $\gamma/16$。以 $A_1=\mathbf1+Du,\ B_1=Dv$，取

$$
N=\begin{pmatrix}A_1&0\\B_1&A_1^{-T}\end{pmatrix},\quad
\mathcal J=A_1^TB_1-B_1^TA_1,\quad
T=A_1^{-1}\mathscr H_{yy}A_1^{-T},
$$

其中 $\mathscr H$ 是平移并除以 $\gamma$ 后的 Hamilton 量。由 Neumann 级数得到
$\|N\|,\|N^{-1}\|\le3$，
$\|T/\gamma-\mathbf1\|<1/4$，
$\|T/\gamma\|,\|(\langle T\rangle/\gamma)^{-1}\|\le2$。

从 $L(DK)=D_{\rm st}X(K)DK-DE$ 得

$$
\begin{aligned}
L\mathcal J&=-(DE_1)^TB_1-A_1^TDE_2+(DE_2)^TA_1+B_1^TDE_1,\\
\langle\mathcal J\rangle&=0,\qquad
\langle A_1^TE_2-B_1^TE_1\rangle=0.
\end{aligned}
$$

第一条由 Hamilton 矩阵条件消去切向二次项。第二条的两个平均恒等式分别由交换混合偏导和 $L$ 后的分部积分得出。另有

$$
\begin{gathered}
N^{-1}(D_{\rm st}X(K)N-LN)
=\begin{pmatrix}0&T\\0&0\end{pmatrix}+\mathcal R,\\
\mathcal R_{\bullet1}=N^{-1}DE,\quad
\mathcal R_{12}=0,\quad
\mathcal R_{22}=-\mathcal JT-(DE_1)^TA_1^{-T}.
\end{gathered}
$$

第一列由切向方程识别。第二列下块先使用
$-A_1^T L(A_1^{-T})=(LA_1)^T A_1^{-T}$，
再以 $LA_1=\mathscr H_{y\varphi}A_1+\mathscr H_{yy}B_1-DE_1$ 代入即可。用 (2)、(3) 得

$$
\|\mathcal J\|^\gamma_{s-2a}\le3L_a\mathcal D_a e,\qquad
\|\mathcal R\|^\gamma_{s-2a}\le12\gamma L_a\mathcal D_a e .
$$

令 $g_1=A_1^{-1}E_1,\ g_2=A_1^TE_2-B_1^TE_1$。先取

$$
w=L^{-1}g_2,\quad
c=-\langle T\rangle^{-1}\langle g_1+Tw\rangle,\quad
\xi_2'=w+c,\quad \xi_1'=L^{-1}(g_1+T\xi'_2),
\quad \Delta U=N\xi'.
$$

两个逆的右端都严格零均值。和范数预算直接给
$\|w\|\le2L_a e,\ \|c\|\le12L_a e,\ \|\xi'\|\le30L_a^2e$，
故 $\|\Delta U\|_{s-2a}\le90L_a^2e$。再用 (3)，

$$
\|\Delta U\|^\gamma_{s-3a}+\|D\Delta U\|^\gamma_{s-3a}
\le180L_a^2\mathcal D_a e .
$$

线性剩余项为 $N(\mathcal R\xi'+(0,-\mathcal Jg_1))$，范数至多 $1098\gamma L_a^3\mathcal D_a e^2$。真实非线性沿 $U+t\Delta U$ 的 Taylor 余项由 (4) 至多为 $4050\gamma L_a^4e^2$。于是

$$
e_{\rm new}\le8192 L_a^4\mathcal D_a e^2.
\tag{5}
$$

这里真正的新损失全部在 (2)、(3)，没有增添模态数。

## 明确的小性阈值和求和

令 $a_0=\min(1,h)/16$、$a_n=a_0/(n+1)^2$，$s_0=h,\ s_{n+1}=s_n-3a_n$。最终带宽超过 $h/2$。置

$$
t_*=\max(1,\lceil2r_0\rceil),\qquad
C_*=\max\{1,\ 4K a_0^{-r_0}+\log(8192D_0a_0^{-p_0})+2p_0\}.
$$

线性校正系数及 (5) 的二次系数都不超过 $e^{C_*(n+1)^{t_*}}$。记

$$
S_*=\sum_{j\ge0}(j+1)^{t_*}2^{-j-1},\quad
T_*=\sup_{j\ge0}(j+1)^{t_*}2^{-j},\qquad
\eta_0=C_h^{-1}e^{-C_*(S_*+T_*+4)} .
$$

若 $|\varepsilon|\mathfrak B/\gamma^2\le\eta_0$，则初始 $U=0$ 时
$e_0\le e^{-C_*(S_*+T_*+4)}$。展开二次递推逐步给

$$
e_n\le e^{-C_* (T_*+4)2^n}.
$$

而本轮修正及角导数的和至多 $e^{-4C_*2^n}$。全部修正和小于 $1/16$，因为 $C_*\ge1$。这个和包含当前修正，故可先验证真实 Taylor 线段再用 (5)。由此得到收敛的实解析极限、精确缺陷零和有限角方向的 $\mathcal J=0$。

## 物理概率及强流

Wiener 级数给实角积连续，反解的收缩常数小于 $1/16$。物理归一化作用量位移满足
$|g_i|\le c\gamma/(a_i w_i)$、$\operatorname{Lip}_d g_i\le c/[(1-c)a_iw_i]$，其中 $c=1/16$。由 $B\ge A+2$，两个界均为 $O(i^{-2})$。对非空好集用[有限截断的产品像估计](product-measure.md)，坏参数概率和箱边缘概率均为 $O(\gamma)$。若好集为空，坏参数概率已经为 $1$，同一补概率界随即成立。

在真实角上 $I_j$ 一致与 $a_j$ 同阶，因此 $\sum_j|\nu_j|^2|z_j|^2$ 的尾和一致趋零。沿底流逐模求导并用精确作用量方程，Cartesian 状态在裸谱图域连续。扰动的 Hilbert 梯度连续、局部 Lipschitz，可用 Bochner 积分把坐标方程提升为全时间强方程。全部有限整数关系均被排除，故底流及环面轨道等分布。

## 放宽条件的准确界限

任意 $\beta>0$ 可用，阈值会随 $\beta\downarrow0$ 变得很小。关键是 (2) 的对数损失仍只是 $(n+1)$ 的某有限幂，二次递推可吸收它。条件 (1) 是多项式系数中按每个参与模态及出现次数累计的角解析权，不只按最大模编号控制。

两个反例说明为什么不能保持原迭代的所有权重不变。若角权仍是 $j^{10}$，对 $0<\beta<10$ 的扰动 $\sum_j e^{-c j^\beta}\operatorname{Re} z_j$，其在角模 $e_j$ 的项即使乘上参考幅度 $j^{-A/2}$，加权 $e^{s j^{10}}$ 后仍不可和。若为此把原来共用的角与状态权统统降成 $j^\beta$，归一化作用量位移仅有 $j^{A-\beta}$ 上界，不能给产品箱边缘的可和估计。这里分别保留独立的状态权 $w_j$。此外，若裸谱增长超过原参考作用量所支持的图域，就必须增大 $A$。例如 $\nu_j=j^4$、$a_j=j^{-8}$ 时，连未扰动整图都不在 $D(\operatorname{diag}\nu_j)$。
