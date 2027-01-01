# 对数角权下的无穷作用量 KAM

以下给出一个独立的加权 Wiener 证明。角权降到 $b_j=\log(ej)^p$，其中 $p>2$。作用量空间另用多项式权，故小除数及角微分的代价与物理初值补概率的权彼此分开。

## 1．模型和适用条件

给定实裸谱 $|\lambda_j^0|\le C_\lambda j^m$，$m<\infty$，取整数
$A\ge8$ 且 $A>2m+1$。令

$$
a_j=j^{-A},\qquad w_j=j^A=a_j^{-1},\qquad b_j=\log(ej)^p .
$$

取

$$
H=\sum_{j\ge1}\left(\lambda_j^0 I_j+\tfrac12 I_j^2\right)
 +\varepsilon P(z,\bar z),\quad z_j=\sqrt{2I_j}e^{i\varphi_j},\quad
\lambda=-\sum_j I_j\,d\varphi_j,\quad \iota_{X_H}d\lambda=dH.
$$

因此 $\dot\varphi=H_I,\ \dot I=-H_\varphi$。设 $\xi\in X=[0,1]^{\mathbb N}$ 带产品均匀概率，$d(\xi,\xi')=\sup_jj^{-2}|\xi_j-\xi_j'|$，并置
$I_j^0=a_j(1+\xi_j)$、$\omega_j=\lambda_j^0+I_j^0$。
以下两类扰动可以叠加。

**净角系数类。** 先固定实工作域。取全部实角、所有参考参数 $\xi\in X$ 及 $I=I^0+\gamma y$、$\|y\|_{\ell^1_w}\le1/8$，并取这些点用于有限坐标微分的实邻域。假定原函数 $P$ 在该实工作域的 Hilbert 邻域实解析，给定的实值 Fourier–Taylor 级数在该工作域等于 $P$。因此候选图及其修正线段上的各个有限坐标导数都可和原函数核对。对非负有限支撑指标 $\mu,\nu$，记

$$
N=|\mu+\nu|_1,\qquad J=\max(\{j:\mu_j+\nu_j>0\}\cup\{1\}),\qquad
M_d=\sum_j b_j|\mu_j-\nu_j|.
$$

对某个 $h>0$，要求

$$
\mathfrak B_{\rm net}=
\sum_{\mu,\nu}|c_{\mu\nu}|16^N J^{6A+2} e^{2hM_d}
         \prod_j a_j^{(\mu_j+\nu_j)/2}<\infty,\qquad
c_{\mu\nu}=\overline{c_{\nu\mu}} .
\tag{1}
$$

常数项可省略。指数只付净角指标。复角与复作用量偏移按同一单项公式计算，收敛由加权 Wiener 估计保证。实工作域上的函数同一性和原方程局部唯一性分别使用上述实域假设和 Hilbert 实解析性。

**低作用量与线性高作用量的耦合类。** 取有限的 $R$，允许有限和的

$$
P=Q(I_1,\ldots,I_R)\sum_{j>R}c_j I_j,\qquad
Q\ \text{为实多项式},\qquad \sum_{j>R}j^A|c_j|<\infty .
\tag{2}
$$

还允许任意只含有限个作用量的实多项式。这一类可直接估计，不需要满足 (1) 中为一般单项预留的较粗多项式权。

存在由 $p,A,C_\lambda,m,h$ 及扰动解析预算决定的小性阈值，使对
$0<\gamma\le1$、$|\varepsilon|\mathfrak B/\gamma^2$ 足够小成立如下结论。这里 $\mathfrak B$ 可取 (1) 的范数和 (2) 的导数预算之和。对一个补产品概率 $O(\gamma)$ 的紧参数集，每个参数有保持 $\omega$ 的解析整图

$$
\varphi=\theta+u(\theta;\xi),\qquad I=I^0+\gamma v(\theta;\xi).
$$

它给出原 Hilbert 方程的全时间强解。在积拓扑中是紧嵌入，轨道等分布并稠密。有限角切向量的拉回二形式为零。固定任意物理角后，实际作用量箱 $[a_j,2a_j]$ 的独立均匀初值补概率亦为 $O(\gamma)$，并可对任意独立相位分布积分。

## 2．对数角权和缩带逆

对非零整数有限列 $k$，记

$$
M=|k|_b=\sum_j b_j|k_j|,\qquad
\mathfrak D(k)=\prod_{k_j\ne0}(1+j^{A+4}|k_j|^2).
$$

固定除活动参数 $\xi_i$ 外的参数，排除 $|k\cdot\omega|<\gamma/\mathfrak D(k)$ 的条件概率至多 $2\gamma i^A/(|k_i|\mathfrak D(k))$。先对活动 $i$ 求和再展开其余坐标的乘积。活动坐标贡献 $i^{-4}$，其余乘积由 $\sum_j j^{-A-4}$ 控制，故补概率至多 $C_0\gamma$，其中 $C_0=8e^{48/11}$。记所得紧好集为 $G_\gamma$。

设支撑数为 $r$。至少一半的支撑指标 $\ge r/2$，故有
$M\ge 2^{-p-1}r\log(er)^p$，对 $r=1$ 也成立。
分成 $r\ge \sqrt M$ 与 $r<\sqrt M$ 两种情形，得

$$
r\le C_p M/\log(eM)^p.
$$

在后一情形使用 $\sup_{M\ge1}M^{-1/2}\log(eM)^p<\infty$。再由 Hölder，

$$
\sum_{j\in\operatorname{supp}k}\log j
\le r^{1-1/p}\left(\sum_{j\in\operatorname{supp}k}b_j\right)^{1/p}
\le C_p' M/\log(eM)^{p-1}.
$$

$\sum_{j\in\operatorname{supp}k}\log|k_j|\le r\log(eM)$ 也有同阶界。于是

$$
\log\mathfrak D(k)\le C M/\log(eM)^{p-1}.
\tag{3}
$$

端点差满足 $|k\cdot(\omega-\omega')|\le M d(\xi,\xi')$。因此非零模的逆乘子上界加 $\gamma$ 倍差商至多
$(\mathfrak D+M\mathfrak D^2)/\gamma$。
取 $H_a=(2C'/a)^{1/(p-1)}$，其中 $C'$ 吸收 $\log(1+M)$ 及 (3) 中的常数。若 $\log(eM)\ge H_a$，扣去 $aM$ 后的指数非正。若 $\log(eM)<H_a$，则 $M<e^{H_a}$。于是带损失 $a$ 上的逆界可取

$$
\|L^{-1}g\|_{s-a}\le\gamma^{-1}L_a\|g\|_s,\quad
L_a=\exp(C'e^{H_a}),\qquad L=\omega\cdot\partial_\theta .
\tag{4}
$$

零模取零，右端要求零均值。以上只比较好集内的两个端点。

## 3．系数包络范数和净角扰动估计

对角级数 $g=\sum_k g_k e^{ik\cdot\theta}$，用两个半范数

$$
|g|_{s,0}=\sum_k e^{s|k|_b}\sup_{\xi\in G_\gamma}|g_k(\xi)|,\qquad
|g|_{s,1}=\gamma\sum_k e^{s|k|_b}\operatorname{Lip}_{d,G_\gamma}g_k .
$$

状态向量及张量进一步在指标上乘 $w_i$ 再取绝对和。总范数 $\|\cdot\|_s$ 为两半范数之和。这里上确界在 Fourier 和状态指标求和之内。于是连各坐标的独立上确界都可和，后面可直接控制物理箱的边缘带。卷积和差分乘积式给出 Banach 代数及 tame 估计

$$
|fg|_0\le |f|_0|g|_0,\qquad
|fg|_1\le |f|_1|g|_0+|f|_0|g|_1 .
$$

矩阵单位化为 $c\mathbf1+M$，矩阵及张量用空间权 $w_i$，两分块用最大行和。有限模和有限状态指标的绝对逼近保证实角的积拓扑连续性。对固定参数，较小加权复带内有全纯 Fourier 延拓。这里无需把裸 Cartesian 坐标在整个加权复带上看作 Hilbert 向量。

角微分在空间权中另付代价。因 $w_j\le e^{A M^{1/p}}$ 对支撑内每个 $j$ 成立，

$$
\begin{gathered}
\sum_jw_j|k_j|\le M e^{A M^{1/p}},\qquad
\|Dg\|_{s-a}\le \mathcal D_a\|g\|_s,\\
\mathcal D_a=\max(1,2/a)\exp\!\left(K_Aa^{-1/(p-1)}\right).
\end{gathered}
\tag{5}
$$

这里把 $M e^{-aM/2}$ 与 $\exp(A M^{1/p}-aM/2)$ 分开取上界。$L$ 的导数估计只另多一个固定常数，因为 $|\omega_j|\lesssim w_j$。

作 $I=I^0+\gamma y$，把 Hamilton 量除以 $\gamma$ 并去常数。实际场写成
$X=(\omega+\gamma y,0)+Y$，其中 $Y=(\varepsilon P_I,-\varepsilon P_\varphi/\gamma)$。
下面的估计只处理 $Y$。既不要求 $I^0$ 属于状态加权空间，也不对裸 $\omega$ 取状态范数。

设 $K=(\theta+u,v)$ 和 $\|U\|_s\le1/8$，$s\le h$。为对净角级数使用 Cauchy，在 $u_j$ 上加常数复偏移 $|\upsilon_j|\le1/4$，在实际 $I_j$ 上加 $|\zeta_j|\le a_j/4$。设 $t_j=(\gamma v_j+\zeta_j)/I_j^0$。则

$$
|t_j|_0\le3/8,\qquad |t_j|_1\le1/8+(3/8)\gamma j^2 .
$$

第二项可以随 $j$ 增长，不能把总范数误当成小于 1。用 tame 公式 $|t^n|_1\le n|t|_0^{n-1}|t|_1$ 处理二项式级数。于是 $\sqrt{2I_j^0}(1+t_j)^{1/2}$ 的 $0$ 半范数至多 $4\sqrt{a_j}$，$1$ 半范数至多 $4(1+\gamma j^2)\sqrt{a_j}$。再乘 $e^{\pm i(u_j+\upsilon_j)}$，相应上界可取 $8\sqrt{a_j}$ 和 $16(1+\gamma j^2)\sqrt{a_j}$。

同一单项须先合并裸角因子，得到 $e^{i(\mu-\nu)\cdot\theta}$，然后才能计带权。乘积的完整包络范数于是至多

$$
6(1+N)J^2 8^N e^{sM_d}\prod_j a_j^{(\mu_j+\nu_j)/2}.
$$

对单项应用总阶至三的 Cauchy。每个实际作用量偏移成本 $4/a_j\le4J^A$，每个角偏移成本 4。空间张量至多三个指标，权重积至多 $J^{3A}$，分量数至多 $(2N)^3$。用 $(1+N)^4 8^N\le512\cdot16^N$，得到

$$
\|D_{\rm st}^jY(K)\|_s\le 2^{24}|\varepsilon|\mathfrak B_{\rm net}/\gamma
\qquad(j=0,1,2).
\tag{6}
$$

三阶 Cauchy 已包括所需参数差商，因为 Cauchy 本身在包络代数中做。单项的状态导数和 Hilbert 解析 $P$ 的有限方向导数一致，再由可和界推广到完整的加权张量。

对 (2) 不用粗的 $J^{6A+2}$ 条件。令 $S(I)=\sum_{j>R}c_j I_j$。它的标量包络范数受 $\sum w_j|c_j|$ 控制，因为裸 $I_j^0$ 的范数至多 $a_j(2+\gamma j^2)$。高指标输出 $P_{I_j}$ 等于 $c_j Q$。低指标输出是 $S(I)$ 乘对应的 $Q$ 导数。对场继续作至二阶状态导数时，涉及高指标的张量项至多只有一个高指标，故只付 $\sum w_j|c_j|$ 一次。固定低指标多项式的各阶范数是有限常数。于是 (2) 也给与 (6) 同形的预算，并可以线性叠加这些预算。

## 4．Newton 递推和固定频率

记 $E=X(K)-LK$，$e=\|E\|_s/\gamma$。假定 $\|U\|_s+\|DU\|_s\le1/16$，并把 (6) 的场导数上界限制到 $\gamma/16$ 以下。置

$$
A=\mathbf1+Du,\quad B_1=Dv,\quad
N=\begin{pmatrix}A&0\\B_1&A^{-T}\end{pmatrix},\quad
\mathcal J=A^TB_1-B_1^TA,\quad
T=A^{-1}\mathscr H_{yy}(K)A^{-T}.
$$

由 Neumann 级数有 $\|N\|,\|N^{-1}\|\le3$，
$\|T/\gamma-\mathbf1\|<1/4$，
$\|T/\gamma\|,\|(\langle T\rangle/\gamma)^{-1}\|\le2$。
所有转置只用于单个加权空间矩阵块。

从 $L(DK)=D_{\mathrm{st}}X(K)DK-DE$ 及 Hamilton 矩阵条件，

$$
\begin{gathered}
L\mathcal J=-(DE_1)^TB_1-A^T DE_2+(DE_2)^TA+B_1^T DE_1,\\
\langle\mathcal J\rangle=0,\qquad
\langle A^TE_2-B_1^TE_1\rangle=0 .
\end{gathered}
$$

前一平均恒等式由交换混合偏导。后一等式展开为周期标量 $\mathscr H(K)$ 的角导数与
$-Lv_j-\sum_i(\partial_j u_i)Lv_i+\sum_i(\partial_j v_i)(\omega_i+Lu_i)$。
取平均后两个乘积经分部积分相消，其余项各自平均为零。这里 $\sum_i\omega_i v_i$ 绝对收敛。可先对有限 Fourier 和及有限矩阵截断证明平均和转置公式，缩带后用绝对和传递。

设 $0<3a<s$、$a\le1$。由 (4)、(5)，
$\|\mathcal J\|_{s-2a}\le3L_a\mathcal D_a e$。
逐块相乘得到

$$
\begin{gathered}
N^{-1}(D_{\mathrm{st}}X(K)N-LN)
=\begin{pmatrix}0&T\\0&0\end{pmatrix}+\mathcal R,\\
\mathcal R_{\bullet1}=N^{-1}DE,\quad
\mathcal R_{12}=0,\quad
\mathcal R_{22}=-\mathcal JT-(DE_1)^TA^{-T}.
\end{gathered}
$$

因此 $\|\mathcal R\|_{s-2a}\le12\gamma L_a\mathcal D_a e$。令 $g_1=A^{-1}E_1,\ g_2=A^TE_2-B_1^TE_1$，依次取

$$
w=L^{-1}g_2,\quad
c=-\langle T\rangle^{-1}\langle g_1+Tw\rangle,\quad
\xi_2'=w+c,\quad \xi_1'=L^{-1}(g_1+T\xi_2'),\quad \Delta U=N\xi'.
$$

两个逆的均值条件均由上述构造保证。预算为
$\|w\|\le2L_a e,\ \|c\|\le12L_a e,\ \|\xi'\|_{s-2a}\le30L_a^2e,\ \|\Delta U\|_{s-2a}\le90L_a^2e$。
故在 $s-3a$ 上连同角导数的成本至多 $180L_a^2\mathcal D_a e$。

线性残余等于 $N(\mathcal R\xi'+(0,-\mathcal Jg_1))$，范数由
$1098\gamma L_a^3\mathcal D_a e^2$ 控制。实际 Taylor 余项由 (6) 及小性条件至多 $4050\gamma L_a^4e^2$。于是

$$
e_{\rm new}\le8192 L_a^4\mathcal D_a e^2 .
\tag{7}
$$

这个式子由实际缺陷得到，未预先假定拉回二形式为零。

取 $1<r<p-1$，$a_n=a_0(n+1)^{-r}$，可选
$a_0=\min(1,h)/[16(1+(r-1)^{-1})]$，则 $s_\infty=h-3\sum a_n>h/2$。令

$$
B_n=\log(8192 L_{a_n}^4\mathcal D_{a_n}),\qquad
S_*=\sum_{j\ge0}B_j2^{-j-1},\qquad T_*=\sup_j B_j\,2^{-j}.
$$

由 (4)、(5)，$B_n\le C\exp(C(n+1)^{r/(p-1)})$，所以 $S_*,T_*$ 有限。若初始有

$$
\|Y(\theta,0)\|_h/\gamma\le \exp[-S_*-T_*-4],
$$

并且 (6) 的场导数预算满足上述 $\gamma/16$ 界，则 (7) 给出
$e_n\le\exp[-(T_*+4)2^n]$。本轮修正及其导数至多 $e^{-4\cdot2^n}$。总和小于 $1/16$。每步先用旧缺陷估计包括本次修正在内的整段，因而 Taylor 区域由归纳在应用 (7) 前得到。极限是实解析整图，缺陷和 $\mathcal J$ 同时趋零。

具体地，若把 (6) 和 (2) 的总场预算写成 $|\varepsilon|\mathcal P/\gamma$，可用的充分小性条件是
$|\varepsilon|\mathcal P/\gamma^2\le e^{-S_*-T_*-4}$。该数小于 $1/16$，同时给出初始缺陷与 Hessian 所需的小性。当 $|\varepsilon|\mathcal P>0$ 时，对固定扰动取足够大的常数倍 $\gamma\asymp\sqrt{|\varepsilon|\mathcal P}$，物理初值补概率为 $O(\sqrt{|\varepsilon|})$。当 $|\varepsilon|\mathcal P=0$ 时，直接使用未扰动图。每个非零有限整数关系可在一个活动参数坐标中切出零概率集，所以排除所有这类关系后仍为满产品测度。

## 5．产品概率与原 Hilbert 解

强包络范数允许取 $w_j=a_j^{-1}$。固定物理角反解 $\theta=\varphi+w(\varphi,\xi)$ 后，实际归一化作用量是
$t_i=\xi_i+g_i(\varphi,\xi)$，$g_i=\gamma v_i(\theta(\varphi,\xi),\xi)/a_i$。
若极限的向量和角导数预算之和为 $c<1/16$，角反解关于参数的上确界 Lipschitz 常数至多 $c/[\gamma(1-c)]$。于是用包络范数逐坐标再求和得

$$
\sum_i \sup_{\varphi,\xi}|g_i|\le\gamma c,\qquad
\sum_i \sup_\varphi\operatorname{Lip}_d g_i(\varphi,\cdot)
\le c/(1-c).
\tag{8}
$$

第二式的直接参数差由向量的单独坐标 Lipschitz 和控制，经角反解的一项由逐行角导数上确界和控制。若好集为空，坏参数概率 $1\le C_0\gamma$ 已给出所需界。以下取好集非空。对每个实际相位，裁剪 McShane 延拓后在 $\prod_i[r_i,1-r_i]$ 上解逆，$r_i=\sup|g_i|$。收缩常数至多 $c/(1-c)$。仅固定实际尾坐标的有限截断逆收敛到真逆。用对角缩放 $x_i\mapsto i^{-2}x_i$ 后的方盒覆盖，前 $N$ 维像体积增益至多 $\prod_{i\le N}(1+i^{-2}\operatorname{Lip}_d g_i)$。这个乘积由 (8) 一致有界。条件于实际尾，配合开坏参数集上的 Fatou，即得物理补概率 $\le 2\gamma c+C_0e^{c/(1-c)}\gamma$。联合接受集是紧图族的像与采样箱的交，因此 Borel。

实图上的 $I_j\asymp a_j$ 使状态和自由谱作用的平方尾均一致趋零。每个有限头沿轨道连续，故状态在自由谱图范数中连续。角 Fourier 绝对和及缩带导数界给出逐坐标运动方程。原方程右端在 Hilbert 空间中连续，逐坐标积分识别其 Bochner 积分为状态差，因此轨道在 Hilbert 空间中为 $C^1$，且全时处于自由强域。温和唯一性在原解析邻域内由相互作用表象的局部 Lipschitz 积分方程给出。因为 $G_\gamma$ 排除所有非零有限整数关系，有限坐标投影的非平凡特征标平均都趋零，从而得到积角及各物理嵌入环面的等分布。

## 6．示例、自然门槛及适用边界

固定任意 $p>2,h>0$、$\delta_0>0$。允许对下列三项作任意实线性组合

$$
\begin{aligned}
P_{\rm act}&=I_1 I_2\sum_{j\ge3}j^{-A-1-\delta_0} I_j,\\
P_{\rm spec}&=\operatorname{Re}(z_1^2\bar z_2^2)\sum_{j\ge3}I_j^7,\\
P_{\rm ex}&=\sum_{j\ge3}e^{-5h b_j}\operatorname{Re}(z_1^2\bar z_j^2).
\end{aligned}
$$

第一项满足 (2)，并且只需高模的多项式系数衰减。第二项的高模只以纯作用量的方式参与，净角权只涉及位置 1、2。其 (1) 中的高指标成本至多 $j^{6A+2}a_j^7=j^{2-A}$，可和。高模系数可以恒为一。第三项的净角代价为 $e^{4h(b_1+b_j)}$，与给定系数相乘后留下 $e^{-hb_j}$，足够覆盖所有固定多项式权。这一项使低模与任意高模之间真正发生作用量交换。

三个 $P$ 都是 Hilbert 空间上的实连续多项式。对第二项，$\sum I_j^7$ 可看成一条由 Hölder 控制的有限阶连续多线性型在对角线的取值。原单项和未必在整个 Hilbert 球内用绝对上确界一致收敛，但有限方向微分在真实图及其有限坐标邻域由 (1) 的绝对级数保证。这个例子说明为什么应允许给定的 Hilbert 解析性与图上的加权单项和分别核验。

对线性高作用量耦合还有一个实际的覆盖门槛。取

$$
P=I_1\sum_{j\ge2}j^{-T}I_j,\qquad T\ge0,\qquad \varepsilon>0 .
$$

若保持逐模目标频率 $\omega_j=\lambda_j^0+a_j(1+\xi_j)$，且角图的绕数为恒等，那么在稠密底流上守恒的 $I_j$ 必在每个环面为常数。对其角速度取平均得到

$$
I_j=a_j(1+\xi_j)-\varepsilon j^{-T}I_1 \qquad(j\ge2).
\tag{9}
$$

当 $T<A$，对任意 $I_1>0$，足够大的 $j$ 使右边为负，正作用量图不存在。当 $T\le A+1$，对实际采样箱内的点 $I_1\ge1$，必要条件变成
$t_j\le1-\varepsilon j^{A-T}$ 对所有 $j\ge2$。这些同时条件的产品均匀概率为零，因为 $\sum_{j\ge2}j^{A-T}$ 发散。这说明只删除净角指数后对纯作用量完全不作高模控制，会破坏这里的固定目标和物理补概率结论。

在充分方向 $T>A+1$，条件 (2) 成立，且 $\sum_{j\ge2}j^{-2T}<\infty$。取 $\varepsilon$ 足够小使下式分母严格为正。将 (9) 代回第一个频率方程时级数绝对收敛，可解出

$$
I_1=
\frac{I_1^0-\varepsilon\sum_{j\ge2}j^{-T}I_j^0}
     {1-\varepsilon^2\sum_{j\ge2}j^{-2T}},
$$

由于 $I_1^0\in[1,2]$，再减小 $\varepsilon$ 可使 $I_1$ 一致为正且 $\varepsilon I_1\sup_{j\ge2}j^{A-T}<1/2$。代回 (9) 给出一致正的近邻整图。故 $\sum_j j^A|c_j|<\infty$ 是线性高作用量家族的自然条件。

最后，$p>2$ 是本证明所用算术主控与可求和带损失的门槛。令 $k_j=1$ 对 $1\le j\le n$，其它为零，则 $M\asymp n\log(en)^p$，而 $\log\mathfrak D(k)\asymp n\log(en)$。所以只依赖 $\mathfrak D(k)$ 的逆预算，在 $1<p\le2$ 时其二重对数一般至少为常数倍 $a^{-1/(p-1)}$。要让每轮逆预算的对数被 $O(2^n)$ 吸收，便需 $a_n\gtrsim n^{-(p-1)}$，带损失不可和。当 $p\le1$ 时，这一主控甚至不能保证任意小带损失下的逆有界。这里的障碍只针对从这些乘积小除数下界出发的统一估计和当前迭代。它不排除改变非共振集或改用逐模截断后还能处理更弱角权。
