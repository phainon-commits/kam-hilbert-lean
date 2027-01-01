# 正规质量闭包的局部密度

记 $S_x,S_x^{\rm reg},K_x$ 如[正规质量的定义](winding-approx.md)。给定 $m_0\in S_x$ 及其框架 $V_0$。这里允许任意实解析波形 $f$ 和任意固定实 $x$。另允许取 $m_0=0$，此时要求 $f$ 具有上述半周反对称性，令 $V_0=\mathbf1$，并在对称子空间工作。基准频隙 $\lambda_0$ 在前者取 $\delta=1/2$，在后者取 $0$。

**局部密度定理**　每个这样的点有一个在零点消失的实解析标量函数 $h_0(t)$，其中 $t=m-m_0$。它的消失阶决定下列结论。

- 若 $h_0(t)=c_p t^p+O(t^{p+1})$，$p\ge1$ 为整数且 $c_p\ne0$，则存在 $C,c,r_0>0$，对 $0<r<r_0$ 有
$$
 \big|\big((m_0-r,m_0+r)\cap(0,\infty)\big)\setminus K_x\big|
 \le C\exp(-c/r^p).
 \tag{1}
$$
- 若 $h_0$ 在原点邻域上恒为零，则邻域中所有正质量都有到同一目标的解析框架，且它们的物理质量响应全为零。

这里长度是 Lebesgue 测度。$p=1$ 恰好对应正规正质量，零质量基点也给 $p=1$。下章证明双频曲线的简单折点给 $p=2$。常数可依赖参考框架、波形和固定的 $x$，不要求跨越不同质量点统一。式 (1) 中取得闭包至关重要。正规质量本身是可数集，测度为零。

## 1　真实质量和人工反项

以 $V_0$ 为坐标，真实系数恰为 $A_{\lambda_0}+A(tQ)$，其中 $Q=\operatorname{Ad}_{V_0^{-1}}C_x$。只在证明中加入轴项 $A(h e)$，寻求把
$$
 A_{\lambda_0}+A(tQ+h e)
       =A_{\lambda_0+\Delta}+A(tQ+s e),\qquad s=h+\Delta,
 \tag{2}
$$
归约到 $A_{\lambda_0+\Delta}$ 的近恒等框架 $W$。每当 $h=0$ 时，原物理方程完整恢复。

取 $\Delta=0$。用[局部迭代引理](winding-approx.md)在固定小复盘 $|t|\le\rho$ 求解，调节方向是 $e$，其轴均值为 $1$。这给出在实轴上为实的解析函数 $h_0(t)$，以及随 $t$ 解析的 $W$，$W(0)=\mathbf1$。同一 $t$ 和目标的两个近恒等解有相同的 $h$，因为两方程的有限差分给出
$$
 (h_2-h_1)\langle\ell(W_1^{-1}A(e)W_2)\rangle=0,
$$
而后一因子接近 $1$。因此不同精度或角带的构造在公共参数小盘上给出同一个 $h_0$。替换正质量参考框架的常角右轴相位只给这个方程施加常共轭，也不改变 $h_0$。

首步修正以及其后纯二次的误差给
$$
 h_0(0)=0,\qquad h_0'(0)=-\langle Q_D\rangle .
$$
若 $m_0=0$，后一个量是 $\sqrt2$。若 $m_0>0$，它等于 $-g(V_0)$。更一般地，固定目标和 $\Delta$ 对解关于 $t$ 微分，将 $W^{-1}\partial_t W$ 的同调方程取轴向平均，得到
$$
 \langle(\operatorname{Ad}_{W^{-1}}Q)_D\rangle
 =-h_t(t,\Delta)\langle(\operatorname{Ad}_{W^{-1}}e)_D\rangle .
 \tag{3}
$$
后一平均接近 $1$。若反项在原点附近恒为零，取 $\Delta=0$ 即得定理第二项。以下只讨论有限阶情形。

## 2　保留一个固定的参数盘

设 $a=r^p$，$D>2|c_p|+2$，$J=[-Da,Da]$。目标是在一大组 $\Delta\in J$ 上得到反项，且有
$$
 h(t,\Delta)=h_0(t)-\Delta+E(t,\Delta),\qquad E(t,0)=0,
 \qquad \operatorname{Lip}_\Delta E(t,\cdot)\le C|t|.
 \tag{4}
$$
$t$ 的复盘将始终保持一个与 $r$ 无关的正半径。只在 $t$ 缩小的实区间上控制函数值，不能保证下文的割线估计。

置 $K=\lfloor c_0/a\rfloor$。基准目标的移位小除数不小于 $c_1/(1+|k|)$，在零质量情形只取许可模式。先固定充分小的 $c_0>0$，再缩小 $r_0$，令 $Da(1+K)\le c_1/2$。于是对 $|k|\le K$，新目标在整个 $J$ 上保留原下界的一半。对同一个分母 $d_k$ 有
$$
 \left|\frac1{d_k(\Delta_1)}-\frac1{d_k(\Delta_2)}\right|
 \le C(1+|k|)^2|\Delta_1-\Delta_2|.
$$
故低模同调逆在角损失 $\sigma$ 下的代价至多 $C(1+\sigma^{-2})$。这里用关于 $\Delta$ 的上界加**未加权** Lipschitz 半范数，再对 $|t|\le\rho$ 取上确界。常数不随 $K,J$ 或 $r$ 增长。

## 3　把高模余项单独传递

选 $\rho_\theta>0$ 使 $Q$ 在角带 $4\rho_\theta$ 上的 Wiener 范数有限。低模迭代从这个带宽出发，损失 $\sigma_i=\rho_\theta 2^{-i-1}$，始终留下至少 $3\rho_\theta$。另外在固定的 $2\rho_\theta$ 上保存真实高模余项。初始 $P_0=tQ,\ Q_0=e,\ R_0=0$。每一步的真实系数写为
$$
 A_{\lambda_0+\Delta}+A(P_i+R_i+\xi Q_i).
$$
其中 $\xi$ 表示还要加到既有 $s$ 上的标量。按 $P_i,Q_i$ 选
$$
 \zeta_i=-\langle P_{i,D}\rangle/\langle Q_{i,D}\rangle,\qquad
 X_i=P_i+\zeta_i Q_i,\quad
 X_i^{\rm lo}=\Pi_{\le K}X_i,\quad X_i^{\rm hi}=X_i-X_i^{\rm lo}.
$$
用 $X_i^{\rm lo}$ 解同调方程得到矩阵 $S_i$。记 $\mathcal C_\sigma Z=e^{-\sigma S_i} Z e^{\sigma S_i}$。以 $\xi=\zeta_i+\xi'$ 代入，变换后各部分满足精确恒等式
$$
 \begin{aligned}
 A(P_{i+1})&=\int_0^1 \sigma\mathcal C_\sigma[A(X_i^{\rm lo}),S_i]\,d\sigma,\\
 A(Q_{i+1})&=\mathcal C_1 A(Q_i),\\
 A(R_{i+1})&=\mathcal C_1 A(R_i+X_i^{\rm hi}).
 \end{aligned}
 \tag{5}
$$
第三式保留整个共轭后的余项，包括被卷积重新送回低频的部分。下一轮继续只用 $P_i,Q_i$ 调参。这是使前两式保持纯二次收敛的原因。

令 $p_i$ 为 $P_i$ 在当步大带上的参数范数。由第 2 节和交换子预算得
$$
 p_{i+1}\le C4^i p_i^2,\qquad
 |\zeta_i|_{\rm par}\le Cp_i,\qquad
 \|S_i\|_{\rm par}\le C4^i p_i.
$$
这里矩阵范数取在缩带后。取固定 $\rho$ 足够小，和上一章式 (4) 相同的归纳给 $p_i\le C e^{-c_2 2^i}$，并使 $Q_i$ 始终接近 $e$。由于大带和保存余项的带之间至少相差 $\rho_\theta$，有
$$
 \|X_i^{\rm hi}\|_{2\rho_\theta,{\rm par}}\le C e^{-\rho_\theta K}p_i.
$$
式 (5) 第三行的共轭因子范数之积有统一上界 $\exp(C\sum_i4^i p_i)$，故 $\|R_N\|_{2\rho_\theta,{\rm par}}\le C e^{-\rho_\theta K}$，与 $N$ 无关。选择 $2^N\ge1/a$，得到
$$
 \|P_N+R_N\|_{2\rho_\theta,{\rm par}}\le C e^{-c_3/a}.
 \tag{6}
$$
所有估计都在原来固定的小复 $t$ 盘上。有限和 $s_{\rm lo}=\sum_{i<N}\zeta_i$ 在 $t=0$ 消失，其一次项为 $-t\langle Q_D\rangle$，与 $\Delta$ 无关。在两个不同的 $\Delta$ 处取差商，得到在该复盘上一致有界且在 $t=0$ 至少二阶消失的解析函数。缩小固定比例的盘后，$\operatorname{Lip}_\Delta s_{\rm lo}\le C |t|^2$。

## 4　在保留的频隙上做全模校正

固定 $\tau=3$，$\gamma=\exp(-c_4/a)$，其中 $0<c_4<c_3$。在 $J$ 内保留闭集 $F$，要求所有许可的横向模满足
$$
 |k\cdot\Omega\pm(\lambda_0+\Delta)|\ge\gamma(1+|k|)^{-3}.
$$
基准下界给 $0\in F$。两号排除的长度之和至多为 $4\gamma\sum_{k\in\mathbb Z^2}(1+|k|)^{-3}\le C\gamma$。无移位小除数与 $\Delta$ 无关。

在 $F$ 上采用 $\sup+\gamma\operatorname{Lip}$ 参数范数。第 3 节的未加权估计控制它，$Q_N$ 仍靠近 $e$。由 (6)，初始余项除以 $\gamma$ 仍指数小。用上一章第 3 节的全模引理，从 $2\rho_\theta$ 缩到 $\rho_\theta$，得到
$$
 \|s_{\rm end}\|^*\le C e^{-c_3/a},\qquad
 h(t,\Delta)=-\Delta+s_{\rm lo}+s_{\rm end}.
$$
在 $t=0$，所有余项、生成元与两段的 $s$ 修正均为零。再缩小固定比例的 $t$ 盘，得到 $\operatorname{Lip}_\Delta s_{\rm end}\le C|t|e^{-(c_3-c_4)/a}$。在 $\Delta=0$，由反项唯一性，所得反项就是 $h_0(t)$。这证明了式 (4)。在一切步骤中都可以继续缩小初始 $\rho$，使最终框架与恒等足够近而可使用 (3)。

## 5　从频隙长度回到物理质量

在 $J\setminus F$ 的内部缺口上线性插值 $E$，在端部缺口上延续最近端点值。记延伸结果为 $\widetilde E$。这一步仅用于估计长度。插值权重不依赖 $t$，故保持复 $t$ 解析性和式 (4) 的 Lipschitz 界。由 $\widetilde E(t,0)=0$ 和固定盘的 Cauchy 估计，有
$$
 |\widetilde E(t,\Delta)|\le C|t|\,|\Delta|,\qquad
 |\partial_t\widetilde E(t,\Delta)|\le C|\Delta|.
$$
记 $\widetilde h=h_0(t)-\Delta+\widetilde E$。在 $r/2\le|t|\le r$，对固定实 $t$，$\widetilde h$ 关于 $\Delta$ 的每条割线斜率为 $-1+O(r)$。两端 $\Delta=\pm Da$ 的值异号，故有唯一实根 $\Delta(t)$。对任一固定 $\Delta\in J$，
$$
 \partial_t\widetilde h(t,\Delta)=p c_p t^{p-1}+O(r^p).
$$
它在正负两个半环段上分别保持符号，绝对值在 $c' r^{p-1}$ 与 $C' r^{p-1}$ 之间。先固定一个质量比较两频隙，再固定一个频隙比较两质量，得到每个半环段上的两点估计
$$
 c''r^{p-1}|t_2-t_1|\le
 |\Delta(t_2)-\Delta(t_1)|\le C''r^{p-1}|t_2-t_1|.
$$
当 $\Delta(t)\in F$ 时，人工轴项确实消失，式 (3) 还说明物理质量响应非零。取正质量部分，应用[频隙逼近](winding-approx.md)第 4 节，得 $m_0+t\in K_x$。故每个半环段上不在 $K_x$ 的长度至多
$$
 C r^{1-p}|J\setminus F|\le C r^{1-p} e^{-c_4/r^p}.
$$
将幂因子吸收进略小的指数常数，再对 $r, r/2, r/4,\ldots$ 求和得到 (1)。这个估计也保证每个充分小的非空半环段内都有正规质量，因为其内部与正规质量的闭包相交。

## 6　整个质量集合的结构

令 $U$ 为所有反项局部恒零的正质量的集合。它在质量轴上开。事实上，沿局部恒零支连续选择框架，以其中任一邻点的框架重新作参考，附近真解仍与该框架接近，故重新构造的反项仍由唯一性恒为零。式 (3) 和框架刚性还给出 $U\cap K_x=\varnothing$。对任一有限阶的正质量点，式 (1) 给 $m_0\in K_x$。于是
$$
 \overline{S_x}=\overline{U}\ \cup\ K_x .
$$
这里没有假设平坦情形一定存在。

进一步，$S_x\setminus U$ 至多可数。对有限阶点，先把允许的 $m$ 限制在 $h_0(t)$ 只有零点 $t=0$ 的邻域内。若另一框架在实角一致范数下充分接近 $V_0$，它便在参考坐标中给一个小的、反项恰为零的框架。和第 1 节的近恒等解比较，强迫 $h_0(t)=0$，所以 $t=0$。这次在质量和连续矩阵函数的乘积空间上用可数基即可。这也确定了 $U$ 正好是 $S_x$ 的内部。若 $S_x$ 的某个开区间中含有限阶点，则由式 (1)，该区间与 $K_x$ 的交有正测度。但这个交集包含于至多可数的 $S_x\setminus U$，矛盾。

因而在每个有限阶点附近，$S_x$ 本身的长度也至多为 $C e^{-c/r^p}$，而其闭包的补长度至多为同一量级。对于零基准点只看右侧，结论相同。$K_x$ 每个非空的相对开集都有正测度，因为它含有正规点，且可在该点应用 (1)。它没有孤立点。由精确质量的收敛序列本身，不能推断极限质量仍有到 $\delta$ 的解析框架。

还可以从构造中读出更多信息。每个半环段上的好频隙图给出真实解析归约。删除可数个满足 $k\cdot\Omega+j\lambda=0$、$j\ne0$ 的频隙，逆像在每个半环段上仍至多可数。对于留下的频隙，$(\Omega,\lambda)$ 有理无关。若同一质量还允许到 $\delta$ 的框架，则两个框架的比值满足常系数方程。它的某个非零 Fourier 矩阵元迫使 $2k\cdot\Omega=\pm\lambda\pm\delta$，与 $2\delta=\Omega_1$ 矛盾。故在上述质量邻域中，除去长度至多 $C e^{-c/r^p}$ 的部分，实际系统可解析归约到与外频有理无关的频隙，同时可被**精确归约到 $\delta$ 的其他质量**任意逼近。

本章的估计只需在给定框架附近追踪反项。加入[全频隙分层](global-mass.md)后，在上述有限阶点的充分小邻域内，正规闭包覆盖整个邻域，精确集合本身至多可数。
