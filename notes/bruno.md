# 无限维固定频率归约的布鲁诺半径预算

本节将对数角权的论证推广到

$$
b_j=[\log(ej)]^2[\log\log(e^e j)]^p .
$$

在原有乘积非共振条件和净角扰动假设下，充分阈值是 $p>1$。它也是本文使用的统一乘积乘子主控和可和牛顿缩带的精确阈值。文末区分这一预算障碍与原 Hamilton 方程是否可归约。对一般角权，[截断定理](truncation.md)会用一个更弱的积分条件替代本章的全模逆预算。

## 1　模型与结论

取实裸谱 $|\lambda_j^0|\le C_\lambda j^m$，其中 $m<\infty$。取整数 $A\ge8$ 且 $A>2m+1$，置

$$
a_j=j^{-A},\qquad w_j=j^A,\qquad
I_j^0=a_j(1+\xi_j),\qquad \omega_j=\lambda_j^0+I_j^0 .
$$

参数 $\xi$ 在产品均匀箱 $X=[0,1]^{\mathbb N}$ 中，距离为
$d(\xi,\xi')=\sup_j j^{-2}|\xi_j-\xi'_j|$。这个距离诱导积拓扑。研究

$$
H=\sum_{j\ge1}\bigl(\lambda_j^0 I_j+\tfrac12 I_j^2\bigr)
+\varepsilon P(z,\bar z),\qquad
z_j=\sqrt{2I_j}\,e^{i\varphi_j},\qquad
\lambda=-\sum_j I_j\,d\varphi_j,\qquad
\iota_{X_H}d\lambda=dH .
$$

令 $\mathcal Z$ 为有限支撑整数列，并记 $|k|_b=\sum_j b_j|k_j|$。对非负有限支撑指标 $\mu,\nu$ 置
$N=|\mu+\nu|_1$ 与 $J=\max(\{j:\mu_j+\nu_j>0\}\cup\{1\})$。保留以下两类原扰动，可以相加。

**第一类扰动**　预先取全部实角、所有参考参数 $\xi\in X$ 及 $I=I^0+\gamma y$、$\|y\|_{\ell^1_w}\le1/8$ 的实点，连同有限坐标微分所用的实邻域。要求原函数 $P$ 在该实工作域的 Hilbert 邻域实解析，并在工作域中等于 $c_{\mu\nu}z^\mu\bar z^\nu$ 的级数，$c_{\mu\nu}=\overline{c_{\nu\mu}}$。对某个 $h>0$ 有

$$
\mathfrak B_{\rm net}
=\sum_{\mu,\nu}|c_{\mu\nu}|\,16^N J^{6A+2}
e^{2h|\mu-\nu|_b}\prod_j a_j^{(\mu_j+\nu_j)/2}<\infty .
$$

**第二类扰动**　$P$ 可含 $Q(I_1,\ldots,I_R)\sum_{j>R} c_j I_j$ 的有限和，其中 $Q$ 为实多项式，$c_j$ 实且 $\sum_{j>R} w_j|c_j|<\infty$。也可含任意只涉及有限个作用量的实多项式。

**定理。** 若 $p>1$，则存在与数据有关的正小性阈值。对 $0<\gamma\le1$、$|\varepsilon|\mathcal P/\gamma^2$ 小于该阈值，有补产品概率 $O(\gamma)$ 的紧参数集。这里 $\mathcal P$ 是第 5 节给出的扰动预算。每个好参数有一个固定频率整图

$$
\varphi=\theta+u(\theta;\xi),\qquad I=I^0+\gamma v(\theta;\xi).
$$

整图解析于固定正宽加权角带，在参数上 Lipschitz，实角上是积拓扑的紧嵌入。原 Hilbert 轨道全为强解，在各自的环面中等分布。有限角方向上的拉回二形式为零。固定任意实际物理角后，独立均匀选 $I_j\in[a_j,2a_j]$，未覆盖概率至多 $O(\gamma)$。同一结论可对任意独立相位律积分。若 $|\varepsilon|\mathcal P>0$，取 $\gamma$ 为足够大的固定倍数乘 $\sqrt{|\varepsilon|\mathcal P}$，得到平方根补概率。若 $|\varepsilon|\mathcal P=0$，直接使用未扰动图。每个非零有限整数关系的参数零集在某个活动坐标上为零概率，排除这些可数的零集后仍为满产品测度。

## 2　可直接检查的一般权条件

下面的证明允许以任意 $b_j\ge1$、$b_j\to\infty$ 替代上述角权。定义

$$
\mathfrak D(k)=\prod_{j:k_j\ne0}(1+j^{A+4}|k_j|^2),\qquad
G_\gamma=\{\xi\in X\mid |k\cdot\omega|\ge\gamma/\mathfrak D(k)
\text{ 对所有 }0\ne k\in\mathcal Z\}.
$$

固定非零 $k$ 的任一个活动参数 $\xi_i$，条件坏窗长度至多 $2\gamma i^A/(|k_i|\mathfrak D(k))$。可将此界对活动 $i$ 求和，再交换非负和。第 $i$ 项用
$\sum_{l\ne0}|l|^{-1}(1+i^{A+4}|l|^2)^{-1}\le3 i^{-A-4}$，
其余各项的乘积由 $\prod_j(1+4j^{-A-4})\le e^{48/11}$ 控制。故

$$
\mu(X\setminus G_\gamma)\le C_{\rm res}\gamma,\qquad
C_{\rm res}=8e^{48/11}.
$$

该集由闭柱条件定义，因而紧。若其为空，概率上界取平凡的 $1$。

对 $k\ne0$ 记

$$
M_k=|k|_b,\qquad S_k=\sum_j w_j|k_j|,\qquad
\mathcal M(k)=2+S_k+\mathfrak D(k)+M_k\mathfrak D(k)^2 .
$$

设空集合的最大值为零，并定义

$$
\Phi(T)=\max_{0<M_k\le T}\log\mathcal M(k),\qquad
R(T)=\sup_{U\ge T}\frac{\Phi(U)}{U},\qquad T\ge1 .
$$

每个 $T$ 的 Fourier 次水平集有限。可直接检查的充分条件是布鲁诺积分

$$
\int_1^\infty R(T)\,\frac{dT}{T}<\infty .
\tag{1}
$$

例如令 $L_b(T)=\max\{r:\sum_{j=1}^r b_j\le T\}$，
$J_b(T)=\max\{j:b_j\le T\}$，并令
$\Psi_b(T)=\sup_{j>T}\log(ej)/b_j$。若 $b_j$ 单调，则原乘积权给出可用于 (1) 的上界

$$
\begin{aligned}
\Phi(T)\le C_A\big[&
 L_b(T)\log(eT)+T\Psi_b(T)\\
 &+\log(eT)+\log(e\max(1,J_b(T)))\big].
\end{aligned}
\tag{2}
$$

因为支撑数至多 $L_b(T)$，$\sum_{\mathrm{supp}\,k}\log|k_j|\le L_b(T)\log(eT)$。把 $\sum_{\mathrm{supp}\,k}\log j$ 按 $j\le T$ 与 $j>T$ 分开，分别给出前两项。状态微分因子满足 $S_k\le T J_b(T)^A$。因此只需对 (2) 除以 $T$ 的递减尾包络检查一次积分。

## 3　可和缩带和乘积主控的边界

对带损失 $a>0$ 定义

$$
E(a)=\sup_{T\ge1}(\Phi(T)-aT)_+,\qquad L_a=\exp(E(a)).
$$

这等于 $\sup_k(\log\mathcal M(k)-aM_k)_+$。取 $0<\vartheta<\log2$，令 $T_n=e^{\vartheta(n+N_0)}$，并设置

$$
a_n=R(T_n)+T_n^{-1}.
\tag{3}
$$

因 $R$ 递减，(1) 等价于 $\sum_n R(e^{\vartheta n})<\infty$。可让 $N_0$ 足够大，使 $3\sum_n a_n<h/2$ 且 $a_n\le1$。对 $T\ge T_n$，有 $\Phi(T)-a_nT\le0$。对 $T\le T_n$，则 $\Phi(T)\le\Phi(T_n)\le R(T_n)T_n$。从而

$$
E(a_n)\le R(T_n)T_n,\qquad
\sum_{n\ge0}2^{-n}E(a_n)<\infty .
\tag{4}
$$

这给出所需的半径预算。其逆命题对这种乘积主控也成立。若有 $\sum_n a_n<\infty$ 及 $\sum_n 2^{-n} E(a_n)<\infty$，则对 $T\ge4^n$ 有 $\Phi(T)/T\le a_n+C2^{-n}$，所以 $\sum_n R(4^n)<\infty$。因而 (1) 正是这个上界允许可和带损失且 Newton 对数代价按 $2^{-n}$ 可和的判据。此必要性针对逐轮使用全部模态的这套乘子上界。

## 4　临界对数权的阈值

对 $x\ge1$ 写 $L(x)=\log(ex)$，$\ell(x)=\log(e+\log x)$。所研究的角权正是 $b_j=L(j)^2\ell(j)^p$。先考虑任意固定 $p\ge0$。对支撑数 $r$，至少一半指标 $\ge r/2$，所以

$$
M=|k|_b\ge c_p\,r\,L(r)^2\ell(r)^p .
$$

将 $r\ge\sqrt M$ 与 $r<\sqrt M$ 分开，利用 $L(M)^2\ell(M)^p=o(M^{1/2})$，得
$r\le C_p M/[L(M)^2\ell(M)^p]$。
支持中的低指标 $j\le M$ 贡献 $\sum\log j\le r\log(eM)$。高指标满足
$\log j/b_j\le C/[L(M)\ell(M)^p]$，所以其 $\log j$ 之和也由 $CM/[L(M)\ell(M)^p]$ 控制。结合 $\sum\log |k_j|\le r\log(eM)$，得到

$$
\log\mathfrak D(k)\le \frac{CM}{L(M)\ell(M)^p}.
$$

状态微分的对数代价相比之下较低。因 $b_j\ge L(j)^2$，有 $\log S_k\le\log M+A\sqrt M$。乘积主控的整体包络于是满足

$$
\Phi(M)\le \frac{CM}{L(M)\ell(M)^p}\qquad(M\ge2).
\tag{5}
$$

下界取前 $r$ 个分量均为 $1$ 的 Fourier 模。其角质量 $M_r\asymp rL(r)^2\ell(r)^p$，而 $\log\mathfrak D(k)\asymp r\log(er)$。又 $M_{r+1}/M_r\to1$，故 (5) 在任意充分大的 $M$ 上都有同形反向不等式。若 $p<0$，可有限调整角权使其单调且至少为 $1$。相同推导成立，因为 $b_j$ 最终超过 $cL(j)^{3/2}$，且 $L(j)\ell(j)^p$ 最终递增。有限调整不改变大质量的上下界。

因此 $R(M)\asymp[L(M)\ell(M)^p]^{-1}$。积分 (1) 的收敛阈值恰为 $p>1$。等价地，小损失 $a$ 下

$$
\log(1+E(a))\asymp \frac1{a[\log(1/a)]^p}.
\tag{6}
$$

为见 (6)，取 $M=\exp(c/[a(\log(1/a))^p])$。当 $a\downarrow0$，
$L(M)\ell(M)^p\asymp c/a$。取足够小的 $c$，包络至少为 $2aM$，给出下界。取足够大的 $c$，在该 $M$ 以后的包络斜率至多 $a$，给出上界。特别地，可取形如

$$
a_n\asymp \frac{1}{(n+N_0)[\log(e(n+N_0))]^p}
$$

的预算。先选预算常数以压低每轮的对数代价，再增大 $N_0$ 使总代价满足给定的有限带宽。$p=1$ 时单个任意正带损失仍可得到有限逆界，障碍在于无法把该乘积主控分配给可和的全部牛顿步骤。

同一计算还给出一类更一般的直接判据。取最终非减的正函数 $\Psi\ge1$，并假定 $\Psi(t+1)\le C\Psi(t)$，把角权换成 $L(j)^2\Psi(\ell(j))$。此条件使 $\Psi(\ell(j))$ 至多是 $L(j)$ 的固定幂。比较 $r$ 与 $M_r\asymp r b_r$ 时，两者的 $\ell$ 相差有界，所以相应的 $\Psi$ 可比。沿用上述支撑估计与前缀下界，

$$
R(M)\asymp \frac1{L(M)\Psi(\ell(M))},\qquad
\int_1^\infty R(M)\frac{dM}{M}<\infty
\quad\Longleftrightarrow\quad
\int^\infty \frac{dt}{\Psi(t)}<\infty .
$$

例如 $\Psi(t)=t[\log(et)]^q$ 在 $q>1$ 时仍满足该准则，其权比每个固定 $p>1$ 的 $L(j)^2\ell(j)^p$ 更弱。

## 5　解析空间与原扰动估计

对每个 Fourier 系数取参数上确界加 $\gamma$ 倍 Lipschitz 半范数，再乘 $e^{s|k|_b}$ 求和。向量和张量另对空间指标乘各 $w_i$ 后取绝对和。分块向量取最大块范数，分块算子取对应最大行和。矩阵允许恒等的单位化，范数为恒等系数的绝对值加剩余矩阵的加权绝对和。记总范数为 $\|\cdot\|_s$。卷积、参数差分和每个收缩内指标上的 $w_i\ge1$ 给出所需的乘积界。这一范数是逐系数包络，特别控制各状态坐标各自的上确界和 Lipschitz 半范数之和。

在每个更窄加权复带内，有限 Fourier 和一致收敛。实角上由此有积拓扑连续性。全纯性可以在角的加权 $\ell^\infty$ 局部位移中理解。整个复角带上的笛卡儿坐标不必是一个 Hilbert 向量。

归一化逆只作用于零平均函数。分母条件与
$|k\cdot(\omega(\xi)-\omega(\xi'))|\le M_k d(\xi,\xi')$
给出

$$
\|L^{-1}g\|_{s-a}
\le \gamma^{-1}L_a\|g\|_s,\qquad
\|Dg\|_{s-a}\le L_a\|g\|_s,\qquad
\|Lg\|_{s-a}\le C_\omega L_a\|g\|_s .
\tag{7}
$$

这里 $L=\omega\cdot\partial_\theta$，$D$ 为各角导数。第一个界的通常乘子是 $\mathfrak D/\gamma$，参数差商乘 $\gamma$ 后由 $M_k\mathfrak D^2/\gamma$ 控制。第二个界付出 $S_k$。第三个界用 $|\omega_i|\lesssim w_i$ 和同一参数差商。转置只在单个空间矩阵块内使用，保持相应的范数。

令 $I=I^0+\gamma y$，把 Hamilton 量除以 $\gamma$ 并去常数。写

$$
X=(\omega+\gamma y,0)+Y,\qquad
Y=(\varepsilon P_I,-\varepsilon P_\varphi/\gamma),\qquad
K=(\theta+u,v),\quad U=(u,v).
$$

若 $\|U\|_s\le1/8$ 且 $s\le h$，则有场的统一预算 $\mathcal P$

$$
\|D_{\rm st}^j Y(K)\|_s\le|\varepsilon|\mathcal P/\gamma,
\qquad j=0,1,2 .
\tag{8}
$$

下面核实净角级数的界。对原单项在实际 $I_j$ 上加入模小于 $a_j/4$ 的复偏移，在角位移上加入模小于 $1/4$ 的复偏移。相对平方根扰动 $t_j$ 的系数上确界范数至多 $3/8$，其 $\gamma$ 加权差商范数至多 $1/8+(3/8)\gamma j^2$。二项式幂采用
 $\lvert t^n\rvert_1\le n\lvert t\rvert_0^{n-1}\lvert t\rvert_1$
的 tame 界。于是连同角偏移的单个振幅因子的两半范数分别由
$8\sqrt{a_j}$ 和 $16(1+\gamma j^2)\sqrt{a_j}$ 控制。先合并裸角指数再取范数，整个单项至多

$$
6(1+N)J^2\,8^N e^{s|\mu-\nu|_b}\prod_j a_j^{(\mu_j+\nu_j)/2}.
$$

场与其前两阶状态导数共用至多三次 Cauchy 微分。每个实际作用量偏移付出 $4/a_j$，角偏移付出 $4$。至多三个状态指标各付 $w_i\le J^A$，指标分量数至多 $(2N)^3$。用 $(1+N)^4 8^N\le512\cdot16^N$ 可取上述净角类的预算为 $2^{24}\mathfrak B_{\rm net}$。Cauchy 估计在包络代数里做，所以已包括所用参数差商。实际作用量变为 $y$ 后，每个这样的链式因子额外乘 $\gamma\le1$。复偏移按单项公式定义。实工作域上的函数同一性允许在每个有限坐标方向逐项微分并识别为原函数的导数，绝对和界再将这些等式传给加权张量。

对低模作用量和线性高模作用量的耦合，$S(I)=\sum_{j>R}c_j I_j$ 的标量包络由 $\sum_{j>R}w_j|c_j|$ 控制。任何场导数中至多出现一个高指标，因为 $S$ 关于高作用量线性。低指标由 $Q$ 的有限个多项式导数控制。因而这部分亦满足 (8)，其预算可以与净角预算相加。整个论证未把平移中心 $I^0$ 或裸频率当成状态加权向量。

## 6　牛顿校正与可和收敛

在当前带上，令 $E_{\rm def}=X(K)-LK$，$e=\|E_{\rm def}\|_s/\gamma$。先在切向表达中消去 $L\theta=\omega$ 的共同无界项。假设 $\|U\|_s+\|DU\|_s\le1/16$ 和 (8) 的右侧至多 $\gamma/16$。令

$$
A_1=\mathbf1+Du,\quad B_1=Dv,\quad
N=\begin{pmatrix}A_1&0\\B_1&A_1^{-T}\end{pmatrix},\quad
\mathcal J=A_1^TB_1-B_1^TA_1,\quad
T=A_1^{-1}\mathscr H_{yy}(K)A_1^{-T} .
$$

$\mathscr H$ 是平移除以 $\gamma$ 后的能量。Neumann 级数给
$\|N\|,\|N^{-1}\|\le3$、
$\|T/\gamma-\mathbf1\|<1/4$、
$\|T/\gamma\|,\|\langle T/\gamma\rangle^{-1}\|\le2$。

记 $\mathcal B=D_{\rm st}X(K)$。由 $L(DK)=\mathcal B DK-DE_{\rm def}$ 和 Hamilton 矩阵条件，

$$
\begin{aligned}
L\mathcal J&=-(DE_1)^TB_1-A_1^TDE_2+(DE_2)^TA_1+B_1^TDE_1,\\
\langle\mathcal J\rangle&=0,\qquad
\langle A_1^TE_2-B_1^TE_1\rangle=0 .
\end{aligned}
$$

第一个零均值式由交换混合角导数和分部积分得到。第二个式子的第 $j$ 项为

$$
-\partial_{\theta_j}(\mathscr H(K))
-Lv_j-\sum_i(\partial_j u_i)Lv_i
+\sum_i(\partial_j v_i)(\omega_i+Lu_i).
$$

各纯导数项平均为零，两个乘积经分部积分抵消。能量中的线性和 $\sum_i\omega_i v_i$ 绝对收敛。所有这些运算可先截断，再利用缩带后的绝对和传递。

当 $0<3a<s$ 时，(7) 给
$\|\mathcal J\|_{s-2a}\le3L_a^2e$。逐块相乘得到

$$
\begin{gathered}
N^{-1}(\mathcal B N-LN)
=\begin{pmatrix}0&T\\0&0\end{pmatrix}+\mathcal R,\\
\mathcal R_{\bullet1}=N^{-1}DE_{\rm def},\qquad
\mathcal R_{12}=0,\quad
\mathcal R_{22}=-\mathcal JT-(DE_1)^TA_1^{-T}.
\end{gathered}
$$

第一列来自切向方程。第二列下方由
$-A_1^TL(A_1^{-T})=(LA_1)^TA_1^{-T}$
与 $LA_1=\mathscr H_{y\varphi}A_1+\mathscr H_{yy}B_1-DE_1$ 得到。因此 $\|\mathcal R\|_{s-2a}\le12\gamma L_a^2e$。

取 $g_1=A_1^{-1}E_1,\ g_2=A_1^TE_2-B_1^TE_1$，再取

$$
w'=L^{-1}g_2,\quad
c'=-\langle T\rangle^{-1}\langle g_1+Tw'\rangle,\quad
\xi_2'=w'+c',\quad
\xi_1'=L^{-1}(g_1+T\xi_2'),\qquad \Delta U=N\xi'.
$$

两次逆的右端都为零均值。逐项得到
$\|w'\|\le2L_a e,\ \|c'\|\le12L_a e,\ \|\xi'\|_{s-2a}\le30L_a^2 e$。
因此 $\|\Delta U\|_{s-2a}\le90L_a^2e$，再缩一次带有
$\|\Delta U\|+\|D\Delta U\|\le180L_a^3e$。

因 $N^{-1}E_{\rm def}=(g_1,g_2-\mathcal Jg_1)$，实际线性余项恰为
$N(\mathcal R\xi'+(0,-\mathcal Jg_1))$，至多 $1098\gamma L_a^4e^2$。
整条校正线段留在估计区域时，Taylor 余项由 (8) 至多 $4050\gamma L_a^4e^2$。故可用

$$
e_{\rm new}\le8192L_a^5e^2 .
$$

取 (3) 的半径损失，$s_{n+1}=s_n-3a_n,\ s_0=h$。置

$$
B_n=\log8192+5E(a_n),\qquad
S_*=\sum_{n\ge0}2^{-n-1}B_n,\qquad
T_*=\sup_n 2^{-n}B_n .
$$

由 (4) 两者有限。若

$$
|\varepsilon|\mathcal P/\gamma^2\le e^{-S_*-T_*-4},
$$

则 $U_0=0$ 有 $e_0\le e^{-S_*-T_*-4}$，逐步展开对数递推给 $e_n\le e^{-(T_*+4)2^n}$。已经求得的误差界保证本轮增量及角导数至多 $e^{-4\,2^n}$。全部这类增量的和小于 $1/16$。故可以先验证本轮整条 Taylor 线段，再用二次递推，归纳没有循环。

固定最终带宽下，角导数和 $L$ 导数由 (7) 与预留短带一致收敛。缺陷趋零给 $X(K)=LK$，而 $\|\mathcal J\|\le3L_a^2 e$ 趋零给图上有限角方向的二形式消失。所有对象保持实 Fourier 对称性。

## 7　物理初值与强解

极限的 Fourier 包络给出实角与参数的联合积连续性。设图和一阶导数的总范数至多 $c<1/16$。对固定物理角 $\varphi$，方程 $w=-u(\varphi+w;\xi)$ 在有界实位移中是收缩。对只在有限角不同的两点先用有限方向的微分估计，再由积连续性传到所有角。Picard 迭代一致收敛，反解在积拓扑连续。

实际归一化作用量为 $t_i=\xi_i+g_i(\varphi,\xi)$，其中
$g_i=\gamma v_i(\theta(\varphi,\xi),\xi)/a_i$。
角反解关于参数的上确界 Lipschitz 常数至多 $c/[\gamma(1-c)]$。逐坐标用系数包络求和，得到

$$
\sum_i r_i\le\gamma c,\qquad
\sum_i L_i\le c/(1-c),
$$

其中 $r_i=\sup_{\varphi,\xi}|g_i|$、$L_i=\sup_\varphi\operatorname{Lip}_{d,G_\gamma} g_i$。第二界包括 $v$ 的直接参数变动与反解角变化。若 $G_\gamma$ 为空，其补概率已为 $1\le C_{\rm res}\gamma$，故物理补概率结论成立。对非空好集，用裁剪的 McShane 延拓将每个 $g_i$ 延到整个箱 $X$，保持振幅、Lipschitz 界和联合连续性。

除去总概率至多 $2\sum r_i$ 的箱边缘后，固定 $t$ 以 $x=t-g(\varphi,x)$ 反解。全映射在 $d$ 上收缩，且把箱送回自身。有限截断只解前 $n$ 个坐标，实际尾 $t_{>n}$ 保持固定。截断逆一致趋于全逆。条件于实际尾，把前 $n$ 个坐标以 $i^{-2}$ 缩放。在缩放方盒中，第 $i$ 个像边扩张至多 $1+i^{-2}L_i$ 倍。由方盒覆盖得到有限维像体积界，累积倍率至多 $\exp(\sum_i i^{-2}L_i)$。坏参数集相对开，故 Fatou 将有限逆的估计传到全逆。总补概率因此至多

$$
2\gamma c+\exp(c/(1-c))C_{\rm res}\gamma .
$$

联合可用集是紧图族的像与采样箱的交，因而 Borel。可以对任何独立物理角律积分。每个固定好参数的环面由积角连续嵌入，注入性来自物理角的全反解和正模态振幅。

在实角上 $I_j\asymp a_j$，所以状态和自由谱作用的平方尾均一致趋零。有限头沿轨道连续，故状态在自由谱图范数中连续。沿底角轨道逐坐标由 $L$ 求导，(7) 保证校正导数一致存在。原坐标方程的右端在 Hilbert 空间连续，其 Bochner 积分逐坐标给出状态差，故轨道在 Hilbert 空间中为 $C^1$，且全时处于自由强域。温和唯一性在原解析邻域内由相互作用表象的局部 Lipschitz 积分方程给出。最后，任何有限角组都没有整数关系。其特征标时间平均识别有限 Haar 测度，再用有限角连续函数在积空间的一致稠密性，得到约化环面及其物理像上的等分布。

## 8　自治球面耦合与适用边界

对[原自治模型](autonomous.md)，保留固定正紧质量区间、非零 Gram 半径及实工作域的假设。在 $0<r<16\gamma$ 时，整个高度区间的长度已为 $O(\gamma)$。需要构造图时取 $r\ge16\gamma$，保留极点边带条件 $r\pm4t\ge8\gamma$。对 $I_0=-D/4$ 在角权与状态权各补一个常数位置，有限参数方向采用普通距离。把除数权乘 $1+l^2$ 给 $\Phi$ 增加 $O(\log(1+M))$，因此仍满足 (1) 的同一积分条件。实域上的 Gram 框架、极点边带内的缩放 Cauchy 界与该方向的切片估计由自治章给出。Newton 校正的扭转 $\mathbf1$ 改为单位化代数中的固定可逆对角块，只改变常数。由此对该自治系统也得到 $p>1$ 的临界权结果。

净角指数可以保留一类与所有高模相耦合的多项式扰动。例取

$$
I_1I_2\sum_{j\ge3}j^{-A-1-\delta_0}I_j,\qquad
\operatorname{Re}(z_1^2\bar z_2^2)\sum_{j\ge3} I_j^7,\qquad
\sum_{j\ge3} e^{-5h b_j}\operatorname{Re}(z_1^2\bar z_j^2),
\qquad \delta_0>0.
$$

第一项只需多项式衰减。第二项的净角位移一直在两个低模。第三项允许任意高模交换作用量，在新角权下仍满足净角判据。

净角衰减不能替代作用量方向的控制。若 $P=I_1\sum_{j\ge2}j^{-T}I_j$，$\varepsilon>0$，则固定目标频率的整图在高指标必须满足

$$
I_j=a_j(1+\xi_j)-\varepsilon j^{-T}I_1 .
$$

若 $T<A$ 且 $I_1>0$，高模作用量最终变负。即使 $A\le T\le A+1$，在实际采样箱中也必须同时有 $t_j\le1-\varepsilon j^{A-T}$，其产品概率为零。与之相对，$T>A+1$ 可用低作用量耦合类。

当 $p\le1$，前缀模给出了当前统一乘积主控的严格预算障碍。原方程在这些权下是否仍可归约，需对实际逆另作分析。若能够为实际乘子得到更小的单调尾包络，仍可用 (1) 直接检查。逐模截断、改变乘积非共振条件或获得附加结构都超出这里的下界范围。
