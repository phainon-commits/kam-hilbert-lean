# 双无界谱的能量稳定时间

[双无界谱定理](unbounded-tangent.md)的稳定性部分可在整个法向半阶空间证明，不必要求切向初始能量有定义。核心是只微分经过修正的法向能量，避免对两个可能发散的量作差。

**能量稳定定理。** 固定任一保留环面，取 $z_0=\mathcal F(y_0)$，记
$$
 P(y)=\sum_j\big||y_j|^2/2-c_j\big|,\quad
 E(u)=\|(1+A)^{1/2}u\|^2,\qquad M=P+E .
$$
$y_0$ 在展平管内，$u_0$ 只要求有限半阶能量。存在统一的 $b,C,\eta_*>0$。若 $0<\eta=M(y_0,u_0)\le\eta_*$，则至少有一条解，每条解都能延至 $|t|\le b/\eta$，且在这段时间上
$$
 \begin{aligned}
 P(y(t))+E(u(t))&\le C\eta,\\
 \operatorname{dist}_{\mathcal X}(z(t),\mathcal F(\mathcal C))&\le C\sqrt{\eta},\\
 \|y(t)-e^{it\omega}y_0\|&\le C\eta |t|.
 \end{aligned}
 \tag{1}
$$
$\eta=0$ 时为零截面上的环面解。满足[半阶唯一性条件](energy-solutions.md)时，这是唯一的能量解。若另取 $\mathfrak h_\sigma$ 初值且 $W\le C(1+A)^\sigma$，则在该较强解类有[旋转流定理](rotating-flow.md)的唯一性及连续依赖。条件 (1) 中的常数不依赖初始的高阶范数。

## 1　有界转速与一个无界方向

以下把 $H(y)=\alpha A+\varepsilon V(\mathcal F(y))$ 用作法向算子。对 $\|\zeta\|_\infty\le1$ 以及单独的一个方向 $\zeta=\omega$，重作[法向修正](normal-connection.md)，均用增强角权 $L'$。三处角微分的依据如下。

第一，$|k\cdot\zeta|\le2L'(k)$，故在酉框 $T$ 上形成 $q_\zeta=-i(\partial_\zeta T)T^*$ 的导数估计与恒等式仍成立。无界 $\omega$ 的实平移在每个坐标连续，沿它的差商由上述逐模界控制。

第二，物理延拓的柱函数满足
$$
 E_k(U(t)y)=e^{it k\cdot\lambda^0}E_k(y).
$$
在邻域上沿裸谱旋转微分延拓项，只需多付固定次幂的 $|k\cdot\lambda^0|$。瞬时框 $S(y)$ 与对角 $d(y)$ 来自 $V(\mathcal F(y))$ 的光滑固定点。由[旋转展平](rotating-chart.md)，代入 $U(t)y$ 后它们仍对 $t,y$ 光滑，所需导数界统一。

第三，$\omega=\lambda^0+\beta$，$\beta$ 有界。于是
$$
 D_\omega B(y):=\left.\frac{d}{dt}B(e^{it\omega}y)\right|_{t=0}
$$
对 $B=Q_\zeta,H-\alpha A$ 都是在 $\mathcal P_W$ 中存在的光滑物理函数。它对一般 $y$ 的定义无需使用 $D_0 y$。由相同的瞬时对角延拓和径向估计，
$$
 \mathcal R_\zeta=D_\omega Q_\zeta+i[Q_\zeta,H]-D_\zeta H,
 \qquad \|\mathcal R_\zeta(y)\|_{\mathcal P_W}\le C P(y).
 \tag{2}
$$
特别地，$Q_\omega$ 是单独构造的矩阵，并非把任意有界列的范数估计用于一个无界列。

## 2　在给定的能量解上求导

沿给定的解，由展平积分式有
$$
 y(t+h)=e^{ih\omega}y(t)+h f(y(t),u(t))+o(h),
 \qquad \|f\|\le C M .
$$
这对任意半阶解都成立，因为[旋转展平](rotating-chart.md)的坐标方程只在旋转切向变量上求导，法向项只通过连续二次型进入。对上述 $B$ 作差，先比较 $y(t+h)$ 和 $e^{ih\omega}y(t)$，再比较后者与 $y(t)$。于是沿轨道
$$
 \frac d{dt}B(y(t))=D_\omega B(y(t))+DB(y(t))[f].
$$
该式在 $\mathcal P_W$ 中连续。

对任意有界转速 $\|\zeta\|_\infty\le1$ 取
$$
 L_\zeta=\sum_j\zeta_j (|y_j|^2/2-c_j)
             +\tfrac12\langle u,Q_\zeta(y)u\rangle .
$$
取 $\kappa$ 充分大，另定义
$$
 E^\sharp=\tfrac12\langle u,(H(y)-Q_\omega(y)+\kappa I)u\rangle .
$$
$H-\alpha A$ 及 $Q_\omega$ 是临界阶，$w_l/(1+a_l)\to0$，故 $c E\le E^\sharp\le C E$。沿解有
$$
 \begin{aligned}
 \dot L_\zeta
 &=-D_\zeta R+
      \tfrac12\langle u,(\mathcal R_\zeta+DQ_\zeta[f])u\rangle,\\
 \dot E^\sharp
 &=\tfrac12\langle u,(-\mathcal R_\omega
                     +D(H-Q_\omega)[f])u\rangle .
 \end{aligned}
 \tag{3}
$$
第一式中作用量配对在 $e^{ih\omega}$ 下严格不变，所以只需用 $f$ 计其一阶变化。第二式中，$H$ 与自己的交换子为零，余下交换子为 $-i[Q_\omega,H]$。由 (2) 正好与 $D_\omega H-D_\omega Q_\omega$ 配成 $-\mathcal R_\omega$。

为说明 (3) 的域问题，固定实际解的整条 $y$ 路径和对应的 $f$，只在法向线性传播中用强域初值逼近。对所传播的向量，分别对 $Q_\zeta$、$H-Q_\omega+\kappa I$ 的二次型作图域差商求导。右侧涉及的交换子均按临界阶形式表示，$[H,H]$ 这一项已在强域计算中消去。先积分，再由半阶范数中的传播连续性及 (2) 传递到极限。切向配对仍在实际路径上计算。两者合并后给 (3) 的积分式，而两个右端都连续。此论证不要求给定的非线性能量解是某列完整非线性强解的极限。

## 3　时间窗与延拓

由 (3) 以及 $|D_\zeta R|\le CP^2$ 得
$$
 |\dot L_\zeta|\le C M^2,\qquad |\dot E^\sharp|\le C M E .
$$
又由对偶性及 $Q_\zeta$ 的半阶二次型界，
$$
 C^{-1}M\le\sup_{\|\zeta\|_\infty\le1}|L_\zeta|+E^\sharp\le C M.
$$
所以再次得到[连续积分屏障](feedback-stability.md)的假设。取 $b=1/(8ad)$，其中 $a,d$ 是该积分不等式的统一常数。由同一首达论证，在 $|t|\le b/\eta$ 内只要解存在，就有 $M(t)\le 2a\eta$。

$P$ 控制同相点的距离平方，故小 $\eta$ 保证实际路径留在统一管内。有界半阶范数使旋转切向速度一致有界。于是[半阶延拓](energy-solutions.md)给出整个区间。在更强 $\mathfrak h_\sigma$ 拓扑下，给定路径的插值传播子在每个有限时间段都有界，故同一时间窗内也不会在该层发生爆破。最后由展平积分式直接估计 $f$ 的时间积分，得到 (1)。

这里从未使用 $\sum_j\omega_j (|y_j|^2/2-c_j)$ 在一般初值上的收敛性。因此 $\lambda_j^0$ 无界时，小性量仍只含物理作用量总偏差和法向半阶能量，不必再给切向偏差乘裸频率权。
