# 原坐标扭转后的整图迭代

[原坐标扭转定理](site-theorem.md)经过[逐块平均](site-pair.md)后，把单列 Hamilton 量化为
$$
 H(q,v)=\sum_j\mu_j(q)J_j(v)+\sum_b N_b(q,J_b(v))
                       +\varepsilon\widetilde P(q,v) .
$$
块 $b$ 为单点或双点，同块指标的比有统一上界。记 $a_j=j^{-8}$、$w_j=a_j^{-1}$。$N_b$ 在统一作用量复盘上解析，和 $\sum_{j\in b}J_j^2/2$ 的差至少为作用量二次，其解析范数为 $O(|\varepsilon|)$。下文使用[支撑角权](site-weight.md)给出的净角预算，次数因子取 $128^N$，最大活动物理指标因子统一取 $J^{56}$。角质量和参考参数距离分别为
$$
 L_\flat(k)=\sum_{j:k_j\ne0}(b_j+|k_j|),\qquad
 d_a(\xi,\xi')=\sup_j a_j|\xi_j-\xi'_j| .
$$
参数差商使用 $d_a$。在 $q$ 导数预算的共同邻域内，也可并入 $d(q,\xi;q',\xi')=\|q-q'\|_1+d_a(\xi,\xi')$。同一参数段上的差商由积分导数得到；对任意紧参数集，可用开邻域内的近点估计和有界包络给出远点估计。只需固定 $q$ 的差商时，联合连续性直接由每轮的连续性与一致收敛得到。

## 1　固定频率的块中心和原场估计

取 $\xi\in[-1/4,5/4]^{\mathbb N}$，设频率 $\Omega_j=\mu_j(q)+a_j(1+\xi_j)$。在每块解
$$
 \nabla N_b(q,J_b^0)=\big(a_j(1+\xi_j)\big)_{j\in b} .
 \tag{1}
$$
令 $J_j^0=a_j z_j^0$。归一化映射 $z_b\mapsto(a_j^{-1}\partial_{J_j}N_b(q,(a_i z_i)_{i\in b}))_{j\in b}$ 是恒等加一个 $O(|\varepsilon|)$ 的 $C^1$ 小量。这里同块的 $a_i/a_j$ 有界，且 $\nabla N_b(q,0)=0$。在以 $1+\xi_b$ 为中心、上确界半径为 $1/12$ 的闭盒内，恒等近似的反解方程把盒送入自身并收缩。由此 $J_j^0/a_j\in[2/3,7/3]$。直接在未归一化的 (1) 中比较两端，再用块 Hessian 近于恒等，得到
$$
 \sup_j|J_j^0(q,\xi)-J_j^0(q',\xi')|\le C d(q,\xi;q',\xi') .
$$
这里 $q$ 的贡献用 $\partial_q\nabla N_b$ 的统一界，固定 $q$ 时只用同一块 Hessian 的逆界。各块中心由收缩和一致界给出联合积连续性。

写 $J=J^0+\gamma y$，取 $0<\gamma\le1$。平移后的能量除以 $\gamma$，其 Hamilton 场可写成
$$
 X=(\Omega,0)+\left(\nabla N(q,J^0+\gamma y)-\nabla N(q,J^0),0\right)+Y ,
$$
其中 $Y$ 来自 $\varepsilon\widetilde P/\gamma$。扭转的速度差是 $\gamma\int_0^1 N''(q,J^0+t\gamma y)y\,dt$，因此取值于 $\ell^1_w$。这个表达只在加权空间中使用作用量校正。若 $\|y\|_{1,w}\le1/8$，取作用量复 Cauchy 半径 $a_j/8$。中心加两种偏移后的相对偏移至多 $(1/8+1/8)/(2/3)=3/8$，故同一个平方根支和统一根界适用于所有活动坐标。

按[振子场估计](bruno.md)在逐系数包络中求导。一次 $d_a$ 参数差商处，活动坐标的归一化根最多付 $C J^8$。在乘积差分中这个代价只出现于一个因子。三次状态 Cauchy 微分和状态权合计仍至多付 $J^{48}$。较小的复半径只改变固定常数。对 $q$ 的系数差商直接用给定的净角导数预算，经 $J^0$ 进入的 $q$ 差商同样至多再付一个 $J^8$。有限次数因子由 $128^N$ 的余量吸收。以 $\mathcal P$ 记所得统一预算，则
$$
 \|D_{\rm st}^{r}Y\|_s\le C|\varepsilon|\mathcal P/\gamma,
 \qquad r=0,1,2 .
$$
参数差商照旧乘 $\gamma$ 后计入。$|\varepsilon|\mathcal P/\gamma^2$ 的小性保证一、二阶场估计满足 Newton 步所需的 $O(\gamma)$ 界。

## 2　块矩阵与双指标绝对和

令 $\mathfrak I$ 为双指标绝对和有限的矩阵理想，范数为 $\sum_{i,j}w_iw_j|E_{ij}|$。对块对角矩阵 $D$，用范数
$$
 \|D\|_{\rm bl}=\max\left\{
        \sup_i\sum_j |D_{ij}|\frac{w_j}{w_i},\quad
        \sup_j\sum_i |D_{ij}|\frac{w_i}{w_j}\right\} .
$$
由于块大小至多二且同块权比有界，它与各块算子范数的上确界一致等价。它在转置下不变，对乘法次可乘。左乘 $D$ 时，$\sum_i w_i|D_{ij}|\le\|D\|_{\rm bl}w_j$；右乘时用相应的行界，故两种乘法都保持 $\mathfrak I$。$\mathfrak I$ 自身的乘积由 $w_j\ge1$ 控制。取块对角部分作为规范分解，矩阵范数为块范数加块外绝对和。对于 $E\in\mathfrak I$，其块对角范数和块外绝对和之和至多为原理想范数。由此得到有单位的完备矩阵代数，转置、作用于 $\ell^1_w$ 及理想乘积都有上述界。在块部分，对每个 Fourier 系数取全部参数及块的一致上界，加 $\gamma$ 倍的统一差商，再求正带角模绝对和。对理想部分则仍先在每个矩阵元和角模上取参数上确界与差商，再作绝对和。每块至多两个指标，且同块状态权之比有界，所以这两种包络的混合乘法仍满足固定常数倍的乘积估计。也可直接用逐元上确界组成非负矩阵，在每个模式上取其块行列范数，保持次乘性。

在状态球上，$N''(q,J^0+\gamma y)-\mathbf1$ 在块矩阵包络中为 $O(|\varepsilon|)$。可在固定作用量复盘内先对每块展开，再用一致 Cauchy 界求和。$J^0$ 的差商按 (1) 估计，$y$ 的包络差商已乘 $\gamma$。相应的 $N'''$ 是逐块有界的双线性映射，在 $\ell^1_w$ 上由块大小和同块权比控制。于是 $\mathcal B=D_{\rm st}X$ 的扭转部分和二阶状态导数满足
$$
 \mathcal B=\begin{pmatrix}0&\gamma N''(q,J^0+\gamma y)\\0&0\end{pmatrix}+D_{\rm st}Y,
 \qquad \|D_{\rm st}^2X\|\le C\gamma .
$$
这里 $D_{\rm st}Y$ 属于双指标理想，二阶界为作用于两个加权方向的张量界。对图 $K=(\theta+u,v)$，因下半切向列是 $Dv$，非衰减块在 $\mathcal B(K)DK$ 中只乘 $Dv$。所以该积本身仍在双指标理想。这给出截断步骤所需的缺陷角导数估计。

## 3　好标签与截断的角乘子

取 $\mathfrak D_*(k)$ 为[支撑角权](site-weight.md)的非共振权，在扩大参考盒上要求
$$
 |k\cdot\Omega(q,\xi)|\ge \gamma/\mathfrak D_*(k)\qquad(k\ne0).
$$
每个条件只用有限个频率分量，故给出联合紧好集。按[重排共振窗](rank-windows.md)逐模式固定一个活动坐标时，频率组合沿该坐标的斜率恰为 $k_j a_j$，因此参考坏集仍有 $O(\gamma)$ 的逐 $q$ 概率界。固定 $q$ 的频率差商至多 $L_\flat(k)d_a$。若并入 $q$，由 $D_q\mu_j=O(|\varepsilon|(1+j))$，可统一用
$$
 |k\cdot(\Omega-\Omega')|\le C S_k d,
 \qquad S_k=\sum_j w_j|k_j| .
$$
于是同调逆的差商乘回 $\gamma$ 后至多为 $CS_k\mathfrak D_*(k)^2/\gamma$。把 $S_k$ 及上述乘积的对数加入截断包络 $\Phi(T)$ 即可。因为 $S_k\le T J(T)^8$ 于 $L_\flat(k)\le T$，这只用[支撑角权](site-weight.md)已预算的最大物理编号积分。此处 $J(T)$ 指该次水平集的最大活动编号。$D\Pi_T$、$L\Pi_T$、$L^{-1}\Pi_T$ 的界分别为 $M,CM,M/\gamma$，其中 $M=e^{\Phi(T)}$，$L=\Omega\cdot\partial_\theta$，$\Pi_T$ 截到 $L_\flat(k)\le T$。同调逆取零均值输入。非减包络 $\Phi$ 仍满足 $\int_1^\infty\Phi(T)T^{-2}\,dT<\infty$。

## 4　非线性块扭转的截断 Newton 步

写 $U=(u,v)$，$E=X(K)-LK$，$e=\|E\|/\gamma$。在当前带宽 $s$ 上，归纳假设 $U=\Pi_T U$ 且 $\|U\|+\|DU\|$ 足够小。常数裸速度在 $E$ 中抵消。令 $Q=1-\Pi_T$，缩带 $\ell>0$，记 $\delta=e^{-\ell T}$。缺陷导数满足
$$
 DE=\mathcal B(K)DK-LDK,\qquad
 \|\Pi_T DE\|_s\le\gamma Me,\qquad
 \|QDE\|_{s-\ell}\le C\gamma\delta .
 \tag{2}
$$
最后一式成立是因为 $LDK$ 已截断，且 $\mathcal B(K)DK$ 如第 2 节所证属于理想，旧带范数至多 $C\gamma$。

令 $A_1=\mathbf1+Du$、$B_1=Dv$，并采用[截断迭代](truncation.md)的框架
$$
 N=\begin{pmatrix}A_1&0\\B_1&A_1^{-T}\end{pmatrix},\qquad
 \mathcal J=A_1^TB_1-B_1^TA_1,
 \qquad T_*=A_1^{-1}\mathscr H_{yy}(K)A_1^{-T} .
$$
$\mathscr H$ 为平移并除以 $\gamma$ 的能量。上节的代数给 $N,N^{-1}$ 统一界。$\mathscr H_{yy}(K)/\gamma$ 是 $N''(q,J^0+\gamma v)$ 加小的理想项。故 $T_*/\gamma$ 在矩阵包络中近于恒等，尤其 $\|\langle T_*\rangle^{-1}\|\le C/\gamma$，包括乘 $\gamma$ 的参数差商。平均扭转的逆由同一代数中的 Neumann 级数给出。

自动约化的恒等式来自 Hamilton 矩阵关系与 $L(DK)=\mathcal B(K)DK-DE$。它给出
$$
 \begin{aligned}
 L\mathcal J&=-(DE_1)^TB_1-A_1^TDE_2+(DE_2)^TA_1+B_1^TDE_1,\\
 N^{-1}(\mathcal B(K)N-LN)&=\begin{pmatrix}0&T_*\\0&0\end{pmatrix}+\mathcal R,\\
 \mathcal R_{\bullet1}&=N^{-1}DE,\qquad \mathcal R_{12}=0,\\
 \mathcal R_{22}&=-\mathcal J T_*-(DE_1)^TA_1^{-T} .
 \end{aligned}
$$
这些是有限方向上的乘积恒等式，由块代数与理想界传到完整矩阵。$\langle\mathcal J\rangle=0$ 来自交换混合角导数和分部积分。先用 (2) 在新带估计完整的 $L\mathcal J$，再取低模反演，取得 $\|\mathcal J\|_{s-\ell}\le C(M^2 e+M\delta)$，因为高模直接由旧带范数给 $O(\delta)$。这里完整乘积的高模也可能卷回低模。于是 $\|\mathcal R\|_{s-\ell}\le C\gamma M^2(e+\delta)$。

定义 $g_1=A_1^{-1}E_1$、$g_2=A_1^TE_2-B_1^TE_1$。由 $\mathscr H(K)$ 的周期性及角向分部积分，$\langle g_2\rangle=0$。其中 $\sum_j\Omega_jv_j$ 可由 $|\Omega_j|\le Cw_j$ 去掉截断，非线性块的均值恒等式仍是同一个 Hamilton 链式法则。取
$$
 \begin{aligned}
 w&=L^{-1}\Pi_T g_2,qquad
 c=-\langle T_*\rangle^{-1}\langle g_1+T_*w\rangle,\\
 \xi_2&=w+c,qquad g_+=g_1+T_*\xi_2,qquad \xi_1=L^{-1}\Pi_T g_+,\\
 Z&=N\xi,qquad \Delta U=\Pi_T Z .
 \end{aligned}
$$
常数 $c$ 消去的是完整乘积的均值。由两次截断反演，$\|Z\|_s+\|\Delta U\|_s\le CM^2e$，$\|D\Delta U\|_s\le CM^3e$。未投影的线性缺陷为
$$
 \mathcal E_*=E+\mathcal B(K)Z-LZ
       =N\big(\mathcal R\xi+(0,-\mathcal Jg_1)+(Qg_+,Qg_2)\big) .
$$
因此 $\|\mathcal E_*\|_{s-\ell}\le C\gamma M^4(e^2+\delta e)$。实际投影后的线性缺陷等于
$$
 \Pi_T\mathcal E_*+QE+Q(\mathcal B(K)Z)-\mathcal B(K)QZ .
$$
这使用了 $L\Pi_T=\Pi_TL$，右端后三项都保有 $\gamma$ 和高模缩带因子。修正线段上的二阶状态界给 Taylor 余项 $C\gamma\|\Delta U\|_s^2$，故
$$
 e_{\rm new}\le C M^4(e^2+e\delta) .
 \tag{3}
$$
这一步的扭转只通过逐块的 $N''$、它的平均逆和二阶场界进入。

## 5　收敛、强轨道及实际角图

如[截断日程](truncation.md)，取 $u_n=U_*(3/2)^n$，$D(v)=\inf\{t\ge1:\Phi(t)>v\}$，再取 $T_n=D(u_n/32)/2$、$\ell_n=u_n/T_n$。增大 $U_*$ 后，$T_n$ 非减，$\Phi(T_n)\le u_n/32$，且 $\sum_n\ell_n$ 可小于初始带宽的一半。这由 $\int^{\infty}dv/D(v)<\infty$ 及在各段 $[u_n/48,u_n/32]$ 上的比较给出。由 (3)，若 $e_n\le e^{-u_n}$，则 $e_{n+1}\le2C e^{-15u_n/8}\le e^{-u_{n+1}}$。每步的增量及一阶角导数至多 $Ce^{-29u_n/32}$。先把这些上界的总和取得足够小，再以 $e_0\le C|\varepsilon|\mathcal P/\gamma^2\le e^{-U_*}$ 启动。每一步在使用 Taylor 公式前即可确认整个线段处于估计球内。预算固定后，可取 $\gamma$ 为充分大的固定倍数乘 $\sqrt{|\varepsilon|}$，再缩小扰动门槛。

图和一阶角导数在统一正带上按逐系数参数包络收敛。每轮的角模截断有限，极限仍为联合积连续的整图。由 (2) 和自动约化估计有 $\mathcal J\to0$，给出有限角方向的各向同性。[物理展平](physical-flatten.md)的构造在此仍适用，因活动坐标上有 $b_j\le L_\flat(k)$、$\log(e+j)=o(b_j)$，反解角时的复合代价只用 $\sum_j |k_j|\le L_\flat(k)$。裸积环面的有限角切向量闭张成是 Lagrange 子空间，物理展平的有界辛微分与逐块物理坐标变换将这一性质传给实际图。

缺陷消失给原不变方程。$L$ 的作用可从缺陷传递，也可在预留正缩带用 $|k\cdot\Omega|\le CS_k$ 逐模传递。沿底角强流，作用量 $J_j\asymp a_j$ 给出平方图范数的统一尾界 $C\sum_{j>N}j^4a_j$。角与作用量速度在有限头连续，$L u,L v$ 的加权包络给出完整 Hilbert 速度，因而图上的运动是原单列的强解。逐块图域保持将轨道送回原坐标。原方程以固定的 $A+\varepsilon V(q)$ 为静态自伴主部，余下物理向量场局部 Lipschitz，由相互作用表象的积分方程得到局部唯一性。非共振底角的特征标时间均值识别积 Haar 测度，给出相应等分布结论。

实际角 $\varphi=\theta+u(\theta;q,\xi)$ 可按[物理角反解](full-sampling.md)在实有界位移中收缩求逆。令
$$
 g_j(\varphi;q,\xi)=\gamma v_j(\theta(\varphi;q,\xi);q,\xi)/a_j .
$$
则实际归一化作用量为 $J_j^0(q,\xi)/a_j-1+g_j$。固定 $q$ 时，逐系数状态包络给出
$$
 \|g\|_1\le C\gamma,\qquad
 \|\Delta g\|_1\le c\,d_a(\xi,\xi')+C\gamma\operatorname{dist}_\infty(\varphi,\varphi') .
$$
确切地，$u,v$ 的角 Lipschitz 常数在对应空间中为任意小的量，参数 Lipschitz 常数至多同一小量除以 $\gamma$。角反解只再付倒数 $1/(1-\|Du\|)$，随后乘回 $\gamma$ 即得任意小的 $c$。真实 $g$ 在联合好参考集上连续。对[原位置抽样](site-sampling.md)所用的固定 $q$ 扩盒，可先延拓实、虚 Fourier 系数并裁剪，再重新取角逆。这里中心仍由 (1) 的块反解给出。
