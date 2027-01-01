# 连通链上的固定频率整图

[连通链定理](chain-theorem.md)经过[中点变换](chain-midpoint.md)和[系数合成](chain-synthesis.md)，得到单列 Hamilton 量
$$
 H(v)=\sum_j\mu_j J_j+N(J)+\widetilde R(v),\qquad
 N(J)=\tfrac12\sum_j J_j^2+Z(J),\qquad J_j=|v_j|^2/2 .
$$
本章冻结谱参数，使用原链权 $a_j$、$r_j=\sqrt{a_j}$ 和 $w_j=a_j^{-1}$。$Z$ 的常数与一次作用量项为零。$\widetilde R$ 满足前章的正带系数预算，预算为 $O(|\varepsilon|)$。现在用[截断迭代](truncation.md)构造固定频率的整图。$Z''$ 可以连接任意两个指标，因而须在无穷加权矩阵代数中控制扭转。

## 1　局域系数与加权矩阵范数

对 $i,j\ge1$ 置 $\vartheta_{ij}=\max(w_i/w_j,w_j/w_i)$。取加权行列绝对和范数
$$
 \|A\|_{\mathfrak S}=\max\left\{
 \sup_i\sum_j\vartheta_{ij}|A_{ij}|,\
 \sup_j\sum_i\vartheta_{ij}|A_{ij}|\right\} .
$$
由 $\vartheta_{ij}\le\vartheta_{i\ell}\vartheta_{\ell j}$，逐行及逐列求和给 $\|AB\|_{\mathfrak S}\le\|A\|_{\mathfrak S}\|B\|_{\mathfrak S}$。矩阵乘积逐项绝对收敛，转置等距。Cauchy 列逐项收敛后，对各行各列应用 Fatou 不等式可传递范数界，故代数完备。这个含单位的代数同时作用于 $\ell^1_w$ 和三种上确界空间 $X_d=\{v:\sup_j |v_j|/d_j<\infty\}$，其中 $d=1,a,r$。例如 $d_j/d_i\le\vartheta_{ij}$，故 $|(Av)_i|/d_i\le\|A\|_{\mathfrak S}\|v\|_{X_d}$。由普通行列绝对和的 Schur 界，它也作用于 $\ell^2$。

另记 $\mathfrak I$ 的范数为 $\sum_{i,j}w_iw_j|B_{ij}|$。因为 $\vartheta_{ij}\le w_iw_j$，$\mathfrak I$ 连续包含于 $\mathfrak S$。左乘 $A\in\mathfrak S$ 时，$\sum_i w_i|A_{i\ell}|\le w_\ell\|A\|_{\mathfrak S}$，右乘有相应的行界。于是 $AB,BA\in\mathfrak I$，范数由 $\|A\|_{\mathfrak S}\|B\|_{\mathfrak I}$ 控制。这个双侧理想将用于图的角导数和缺陷导数。

对 $Z''$ 的每个矩阵元，把幂级数系数取绝对值，并在逐坐标半径 $10a$ 上代入求和，所得非负矩阵记为 $H^\#$。同样对 $\partial_{J_\ell}Z''$ 作绝对系数和，再乘 $r_\ell$ 并对 $\ell$ 求和，所得矩阵记为 $D^\#$。我们证明
$$
 \|H^\#\|_{\mathfrak S}+\|D^\#\|_{\mathfrak S}\le C|\varepsilon| .
 \tag{1}
$$
设一个作用量单项的次数为 $d$，最小活动指标为 $n$，活动直径为 $D$。中点构造的保留项满足 $D\le b_n$。$d=2$ 项的系数为 $O(|\varepsilon|e^{-cD})$，其一次 Hessian 导数为零。$d\ge3$ 时，物理次数为 $2d$，前章的系数界为 $C|\varepsilon|e^{C d\rho_n-cD}$。取两次作用量导数后，留下 $d-2$ 个作用量因子。取三次后再乘 $r_\ell$，作用量因子加半次振幅因子的总指数为 $d-5/2$。所有活动指标至少为 $n$，故统一可用 $a_n^{d-5/2}=e^{-8(d-5/2)(\sigma_n-1)}$。系数微分和半径 $10a$ 至多另给 $C^d d^3$。

固定参与矩阵元的指标和直径 $D$，含该指标的次数 $d$ 单项至多有 $(D+1)^{d+1}$ 种。左端点至多有 $D+1$ 种，随后可用 $d$ 个带重复的指标列编码。对第三次导数的活动指标求和至多再加一个 $d$ 因子。由于 $D\le b_n$ 且 $\rho_n,\log(1+b_n)=o(\sigma_n)$，取高指标阈值足够大，$a_n^{d-5/2}$ 吸收这些支出后仍留有 $2^{-d}$ 的因子。这里 $d-5/2\ge d/6$。再用慢变性给 $\vartheta_{ij}\le C_\eta e^{\eta |i-j|}$，取 $\eta<c/2$。对 $d$ 及 $D\ge|i-j|$ 求和后，两个加权矩阵元都至多为 $C|\varepsilon|e^{-c'|i-j|}$。$d=2$ 的计数只给直径的固定幂，也可由同一指数余量吸收。于是行和、列和一致有限，得到 (1)。

## 2　固定频率中心与参数距离

取 $\xi\in[-1/4,5/4]^{\mathbb N}$，设 $\Omega_j=\mu_j+a_j(1+\xi_j)$。要解的是
$$
 J^0+\nabla Z(J^0)=a(1+\xi) .
 \tag{2}
$$
由 $\nabla Z(0)=0$ 和 (1)，$\nabla Z(J)=\int_0^1 Z''(tJ)J\,dt$ 在 $X_a$ 中良定义，且在 $|J_j|\le3a_j$ 上其 $X_a$ 值与 Lipschitz 常数均为 $O(|\varepsilon|)$。以 $a(1+\xi)$ 为中心，在 $X_a$ 半径 $1/12$ 的球中把 (2) 改写成收缩方程，便得唯一的中心以及 $J_j^0/a_j\in[2/3,7/3]$。

参考参数距离取
$$
 d_r(\xi,\xi')=\sup_j r_j|\xi_j-\xi'_j| .
$$
该距离在参考盒上诱导积拓扑。用 $Z''$ 在 $X_r$ 上的算子界比较 (2) 的两端，得到
$$
 \|J^0(\xi)-J^0(\xi')\|_{X_r}\le C d_r(\xi,\xi') .
 \tag{3}
$$
因为 $a_j/r_j=r_j$，右端正是参考作用量差的 $X_r$ 范数。中心因此积连续。

## 3　从绝对系数界到逐模 Wiener 包络

令 $J=J^0+\gamma y$。对任一 Banach 值角函数，采用[原截断迭代](site-kam.md)的逐模包络，每个系数取上确界加 $\gamma$ 倍 $d_r$ 差商，再乘 $e^{s L_c(k)}$ 求和。$L_c$ 为[链角计数](chain-entropy.md)的子可加角质量。向量用 $\ell^1_w$，角导数与衰减矩阵用 $\mathfrak I$，完整 Hessian 用 $\mathfrak S$。

先把 Hessian 关于 $J^0$ 作齐次展开。其第 $m$ 阶系数是从 $m$ 个 $X_a$ 方向到 $\mathfrak S$ 的对称多线性算子。对原次数 $d$ 的项，抽出 $m$ 个方向至多给 $\binom d m3^{d-m}$，方向按 $a$ 归一。乘以预留半径 $2^m$ 后可由 $5^d$ 控制，故由 (1)，每阶多线性范数至多 $C|\varepsilon|2^{-m}$。沿中心的一个 $X_r$ 方向求差商时，同样的展开对 $D^\#$ 使用，得到同一界乘 $\|\Delta J^0\|_{X_r}$。无限指标和由绝对系数主控，按次数的级数在更小相对盘中一致收敛。

现在在每个多线性槽代入 $\gamma y$，再按 Fourier 卷积求和。因为 $\ell^1_w$ 连续嵌入 $X_a$，代入所耗至多为 $\gamma\|y\|_s$ 的相应幂。参数差商可分配到中心系数或任一个输入槽，前者用 (3)，后者用图的逐模包络。于是 $\|Z''(J^0+\gamma y)\|_s\le C|\varepsilon|$。这里先估各阶多线性算子，再对 Fourier 模求和，得到的是 $\sum_k e^{sL_c(k)}\|\widehat{Z''}_k\|_{\mathfrak S}$ 及其参数部分。

二阶状态导数还需要 $DZ''(J)$ 作用于一个 $\ell^1_w$ 方向。$\ell^1_w$ 也嵌入 $X_r$，故由 $D^\#$ 可估这一槽，再由 $\mathfrak S$ 的作用界控制第二个状态方向。若对这个状态导数取中心差商，一个方向是 $X_r$ 中的中心差，另一个是 $X_a$ 中的状态方向。对 $DZ''$ 的上述绝对系数展开在普通 $a$ 半径内再取一次导数，便给这一混合界。交换两个作用量微分方向，可使 $X_r$ 方向始终占据 (1) 中的加权槽。因此所需二阶场导数及参数差商均由同一对系数界控制。

在 $\|y\|_{1,w}\le1/8$ 内用半径 $a_j/8$ 作复作用量 Cauchy 微分。因中心的归一化下界为 $2/3$，根的相对偏移至多 $3/8$，故平方根、有限角位移和扰动级数均有统一展开。在 $d_r$ 的一次差商中，(3) 使每个活动的归一化根至多付 $Cw_j^{1/2}$。三次状态 Cauchy 微分及三个状态指标权至多付 $w_{\max}^6$，一次参数差只在一个系数因子上付代价。因此前章的 $w_{\max}^M$ 预算取 $M=7$ 已覆盖本章所需估计。角复合只付 $e^{|k|_1\|u\|_s}$，可由 $|k|_1\le L_c(k)$ 的带宽余量吸收。

平移并除能量以 $\gamma$ 后，场写成
$$
 X=(\Omega,0)+\big(\nabla N(J^0+\gamma y)-\nabla N(J^0),0\big)+Y,
$$
其中 $Y$ 来自 $\widetilde R/\gamma$。由前述估计，$Y$ 及至二阶状态导数的原包络均至多为 $C|\varepsilon|/\gamma$。积分 Hessian 给出扭转速度差的 $\ell^1_w$ 界。写 $\mathcal B=D_{\mathrm{st}}X$，其非衰减部分只是右上块 $\gamma N''(J^0+\gamma y)$，其余矩阵部分在 $\mathfrak I$。固定 $|\varepsilon|/\gamma^2$ 足够小，有 $\|\mathcal B\|+\|D^2_{\mathrm{st}}X\|\le C\gamma$，且 $\mathcal B$ 的右上块除以 $\gamma$ 后近于恒等。

## 4　截断 Newton 步及其闭合

在扩大参考盒中保留 $|k\cdot\Omega|\ge\gamma/\mathfrak D_c(k)$ 的标签，$\mathfrak D_c$ 取[链角计数](chain-entropy.md)给出的模式权。该条件逐模闭，故好集紧。按最小活动指标的原参考直线切片，斜率模为 $|k_j|a_j$，壳计数给参考坏概率 $O(\gamma)$。此外
$$
 |k\cdot(\Omega(\xi)-\Omega(\xi'))|\le |k|_1 d_r(\xi,\xi') .
$$
令 $S_k=\sum_j w_j|k_j|$，$W(T)=\max(\{w_j:b_j\le T\}\cup\{1\})$。在 $L_c(k)\le T$ 上有 $S_k\le T W(T)$，且 $|k\cdot\Omega|\le C S_k$。故截断乘子 $D\Pi_T,L\Pi_T,L^{-1}\Pi_T$ 分别可用 $M,CM,M/\gamma$ 作界，其中 $M=e^{\Phi(T)}$，$\Phi$ 可取 $2+S_k+\mathfrak D_c(k)+L_c(k)\mathfrak D_c(k)^2$ 在低模上的最大对数。$L=\Omega\cdot\partial_\theta$，逆取零均值输入。$\log W(T)$ 和链模式计数的积分给 $\int_1^\infty\Phi(T)T^{-2}\,dT<\infty$。

图写成 $K=(\theta+u,v)$，当前 $U=(u,v)=\Pi_T U$，且图及其一阶角导数的包络足够小。令 $E=X(K)-LK$、$e=\|E\|_s/\gamma$、$\delta=e^{-\ell T}$。$\mathcal B(K)$ 的非衰减块在乘 $DK$ 时仅作用于 $Dv$，故 $\mathcal B(K)DK\in\mathfrak I$ 且旧带范数至多 $C\gamma$。$LDK$ 只有低模，于是
$$
 \|\Pi_T DE\|_s\le\gamma Me,\qquad
 \|(1-\Pi_T)DE\|_{s-\ell}\le C\gamma\delta .
 \tag{4}
$$
取 $A_1=\mathbf1+Du$、$B_1=Dv$、$\mathcal J=A_1^TB_1-B_1^TA_1$ 和[截断迭代](truncation.md)的框架
$$
 \mathcal N=\begin{pmatrix}A_1&0\\B_1&A_1^{-T}\end{pmatrix} .
$$
$\mathcal N$ 及逆由矩阵代数控制。有效扭转 $T_*=A_1^{-1}\mathscr H_{yy}(K)A_1^{-T}$ 除以 $\gamma$ 后在矩阵包络中近于恒等。因此其均值的逆由 Neumann 展开控制，范数至多 $C/\gamma$。

Hamilton 矩阵恒等式依旧在有限角方向成立，所有乘积由 $\mathfrak S,\mathfrak I$ 的界传递。$L\mathcal J$ 是 $DE$ 与 $A_1,B_1$ 的四项乘积之和。以 (4) 先估完整右端，再取低模反演，高模直接缩带，得 $\|\mathcal J\|_{s-\ell}\le C(M^2e+M\delta)$。框架中的线性化于是等于右上块 $T_*$ 加误差 $\mathcal R$，其中首列为 $\mathcal N^{-1}DE$，右下块为 $-\mathcal J T_*-(DE_1)^TA_1^{-T}$。所以 $\|\mathcal R\|_{s-\ell}\le C\gamma M^2(e+\delta)$。

令 $g_1=A_1^{-1}E_1$、$g_2=A_1^TE_2-B_1^TE_1$。$g_2$ 的均值为零，由能量的角导数与分部积分得到。线性能量的配对 $\sum_j\Omega_jv_j$ 绝对收敛，因为 $|\Omega_j|\le Cw_j$。依次取
$$
 \begin{aligned}
 z_2&=L^{-1}\Pi_Tg_2,\qquad
 c=-\langle T_*\rangle^{-1}\langle g_1+T_*z_2\rangle,\\
 \xi_2&=z_2+c,\qquad g_+=g_1+T_*\xi_2,\qquad
 \xi_1=L^{-1}\Pi_Tg_+,\qquad Z_{\mathrm{lin}}=\mathcal N\xi .
 \end{aligned}
$$
均值补偿使用完整乘积。由两次截断反演，$\|Z_{\mathrm{lin}}\|_s\le CM^2e$，$\Delta U=\Pi_T Z_{\mathrm{lin}}$ 同样大小，其角导数至多为 $CM^3e$。未投影校正的线性缺陷为 $\mathcal N$ 乘以 $\mathcal R\xi$、$-(0,\mathcal Jg_1)$ 及 $g_+,g_2$ 的高模之和。由于 $L$ 与截断对易，实际校正的线性缺陷在其低模之外只增加
$$
 QE+Q(\mathcal B(K)Z_{\mathrm{lin}})-\mathcal B(K)QZ_{\mathrm{lin}},
 \qquad Q=1-\Pi_T .
$$
各项均保留 $\gamma$ 因子。修正线段上的二阶场界给 $C\gamma M^4e^2$ 的 Taylor 余项，故
$$
 e_{\mathrm{new}}\le C M^4(e^2+\delta e) .
 \tag{5}
$$
这与[截断日程](truncation.md)的递推相同。取 $u_n=U_*(3/2)^n$，并取非减 $T_n$ 满足 $\Phi(T_n)\le u_n/32$、$\ell_n=u_n/T_n$ 和 $\sum_n\ell_n$ 小于预留带宽。这个选择由 $\Phi$ 的积分给出。若 $e_n\le e^{-u_n}$，(5) 至多为 $2C e^{-15u_n/8}$，小于下一轮门槛。校正和角导数的总和可在启动前取得任意小。取 $\gamma$ 为足够大的固定倍数乘 $\sqrt{|\varepsilon|}$，使 $e_0\le C|\varepsilon|/\gamma^2\le e^{-U_*}$，即完成归纳。

## 5　给原坐标反解的整图

图和角导数在同一正带上按逐系数包络收敛。$E\to0$ 给真实不变方程，$\mathcal J\to0$ 给有限角方向的各向同性。$L u,L v$ 可由缺陷方程或预留的正缩带传递。各轮有限角模对标签积连续，统一收敛给联合紧的真好图族。图上的 $J_j\asymp a_j$ 给出平方图范数尾界 $C\sum_{j>n}j^4a_j$。沿底角旋转，$\dot J_j=\gamma L v_j$，$\dot\varphi_j=\Omega_j+L u_j$。前者除以 $\sqrt{J_j}$ 后由加权作用量范数控制，后者乘以 $\sqrt{J_j}$ 后由图域尾界与角速度改正控制，因而沿图轨道在底层 Hilbert 空间中强可微。整个迭代在相对作用量盘及绝对 Fourier 包络中进行。

在实际谱坐标角 $\varphi$ 上解 $\varphi=\theta+u(\theta;\xi)$，得到
$$
 \frac{J_j}{a_j}-1=\frac{J_j^0(\xi)}{a_j}-1+g_j(\varphi,\xi),\qquad
 g_j=\gamma v_j(\theta(\varphi,\xi);\xi)/a_j .
$$
角反解是有界位移中的收缩。逐系数状态和参数包络于是给出
$$
 \|g\|_1\le C\gamma,\qquad
 \|\Delta g\|_1\le c\,d_r(\xi,\xi')+C\gamma\operatorname{dist}_\infty(\varphi,\varphi') .
$$
这里 $c$ 可以取得任意小，因为角、参数图校正及其角导数的总包络可以先取足够小。固定谱参数后若需在整个参考盒反解，可先延拓各实、虚 Fourier 系数并裁剪，再统一解角逆，正如[原物理抽样](full-sampling.md)所做。由此同时得到可和的逐坐标改正与逐模差商预算。[链的原坐标抽样](chain-physical.md)将用这一真整图和连通链的物理变换作反解。
