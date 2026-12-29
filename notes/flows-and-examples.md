# 强流、温和流和无界角作用量

沿用 [半阶归约](half-order-reducibility.md) 的 $\dot y=+iH(\theta,\alpha)y$ 约定。记 $\theta_t=\theta_0+t\Omega$，固定一个保留参数。

## 强域和温和方程

全时间状态流是

$$
y(t)=U(\theta_t)e^{it\Lambda_\infty}U(\theta_0)^*y_0 .
\tag{1}
$$

若 $y_0\in\mathfrak h^2=D(D_2)$，归约式和图域保持性给出强方程，且轨道在图范数下连续。反之，若轨道在某一时刻于 $\mathfrak h$ 强可微，去掉可微可逆的 $U(\theta_t)$ 后，自治对角群的轨道也在 $\mathfrak h$ 强可微。由生成元定义，这要求 $U(\theta_0)^*y_0\in D(\Lambda_\infty)=\mathfrak h^2$，等价于 $y_0\in\mathfrak h^2$。

对一般 $y_0\in\mathfrak h$，温和方程用连续 Hilbert 状态及负尺度积分来定义，即

$$
y(t)=e^{it\alpha D_2}y_0+
i\varepsilon\int_0^t e^{i(t-r)\alpha D_2}V(\theta_r,\alpha)y(r)\,dr
\quad\text{于 }\mathfrak h^{-\sigma}.
\tag{2}
$$

因 $V:\mathfrak h\to\mathfrak h^{-\sigma}$ 有界连续，积分为 Bochner 积分，负时间取有向区间。以域内向量逼近 $y_0$ 并用酉性，(1) 在紧时间区间从强解一致收敛到连续 Hilbert 状态。故可从强方程传递 (2)。

唯一性不能直接诉诸以 Hilbert 范数控制的有界扰动。若 $y$ 满足 (2)，将公式从 $t$ 写到 $t+\eta$，有
$(y(t+\eta)-e^{i\eta\alpha D_2}y(t))/\eta\to i\varepsilon V(\theta_t,\alpha)y(t)$
于 $\mathfrak h^{-\sigma}$。自由群差商对 $y(t)\in\mathfrak h$ 于 $\mathfrak h^{-2}$ 收敛。因此 $y$ 在 $\mathfrak h^{-2}$ 中 $C^1$，且满足原线性方程。由于 $U$ 和 $U^*$ 在正图域保持且可微，取对偶给出它们在负图域的可微延拓。共轭恒等式由稠密性延至 $\mathfrak h\to\mathfrak h^{-2}$。在负图域用乘积法则，$z=U(\theta_t)^*y(t)$ 满足 $z'=i\Lambda_\infty z$。逐坐标积分即得 (1)，证明 (2) 的唯一性。

若需要中间尺度，Hilbert 与图域的有界性给出 $U,U^{-1}$ 对所有 $\mathfrak h^r,\ 0\le r\le2$ 有界，且局部一致解析。可先对有限截断使用三线定理，估计 $N^z U N^{-z}$ 在 $0\le \Re z\le2$ 的矩阵元，再传递有限截断极限。负尺度由对偶得到。故 (1) 对这些尺度中的初值也保持尺度，轨道在相应尺度内连续。

## 双通道能量、正合辛提升和作用量

把 (1) 同时作用于两个空间通道 $x_0,x_1$，并加上只通过 $M,D,R,I$ 依赖状态的有界光滑非线性 $F(\theta,M,D,R,I)$。采用

$$
\lambda=A(d\theta)-\tfrac12\operatorname{Im}\sum_{j=0}^1\langle x_j,dx_j\rangle,
\qquad \iota_{X_H}d\lambda=dH,
$$

内积对第一参量共轭线性。原 Hamilton 量的公共部分为
$-A(\Omega)+\frac12\sum_j \langle x_j,H(\theta,\alpha)x_j\rangle$。
完整公共二次能量在 $\mathfrak h^1$ 解释为闭形式。无界角依赖部分单独具有自然的较弱连续形式域 $\mathfrak h^{\sigma/2}$。确实，对 $V$ 或 $\partial_{\theta_\ell}V$，有限截断后在宽为 1 的复条带对 $N^{-\sigma z} V N^{-\sigma(1-z)}$ 用三线估计，得到

$$
\|N^{-\sigma/2}VN^{-\sigma/2}\|
\le\|VN^{-\sigma}\|^{1/2}\|N^{-\sigma}V\|^{1/2}.
\tag{3}
$$

角导数同理，先留固定缩带。相应带范数亦可用两个侧范数的算术平均结合逐 Fourier 模估计控制。

令 $x_j=U(\theta,\alpha)z_j$。定义

$$
\eta_\ell(\theta,\alpha,z)
=-\tfrac12\operatorname{Im}\sum_j
\langle z_j,U^*\partial_{\theta_\ell}U\,z_j\rangle,\qquad
A_{\rm old}=A_{\rm new}-\eta .
\tag{4}
$$

状态 Liouville 一形式拉回后增加 $\eta(d\theta)$，故 (4) 使总一形式精确相等。它在 Hilbert 状态、角和作用量上联合实解析，对好参数 Lipschitz。令 $C_\ell=U^*\partial_\ell U$。由正号归约式 $C_\Omega=i(U^*HU-\Lambda_\infty)$，$\eta(\Omega)$ 等于负的公共能量差。因此变换后的公共能量是

$$
-A_{\rm new}(\Omega)+\tfrac12\sum_j\langle z_j,\Lambda_\infty z_j\rangle .
\tag{5}
$$

先在 $\mathfrak h^2$ 上得到能量恒等式，再由尺度 $\mathfrak h^1$ 上的连续性传到共同形式域。由于 $U$ 逐通道施加同一个空间酉算子，Gram 量和 $F$ 全部保留。

作用量速度可直接核对。令 $\mathcal B=U^*HU$，从
$\partial_\Omega C_\ell=\partial_\ell C_\Omega+[C_\ell,C_\Omega]$、
$\partial_\ell\mathcal B=U^*(\partial_\ell H)U+[\mathcal B,C_\ell]$
得到图域上的恒等式

$$
\partial_\Omega C_\ell
=iU^*(\partial_\ell H)U+i[\Lambda_\infty,C_\ell].
$$

这里两个右项都只需作为 $\mathfrak h^2\to\mathfrak h$ 的算子理解。沿强解对 (4) 求导，自治公共项与交换子抵消。共享的空间矩阵 $C_\ell$ 又与通道非线性矩阵交换，故在两支求和中它们也抵消。最后得到

$$
\dot\eta_\ell=-\frac{\varepsilon}{2}
\sum_j\langle x_j,(\partial_\ell V)x_j\rangle.
\tag{6}
$$

对 $\mathfrak h^{\sigma/2}$ 初值，用图域内强初值逼近。共同流在此尺度上连续，Gram 型通道非线性由有限通道线性组合给出，对强与中间域同样局部连续依赖。由 (3)，角能量的形式在该尺度连续，所以 (6) 的积分式及原作用量方程仍成立。对任意 Hilbert 初值，(4) 可给出一个连续的配套作用量。原角导数作为经典形式一般只在所述形式域中定义，故超出其域时不以经典作用量微分表述结论。

## 非平衡 Gram 机制

在 (5) 上使用独立构造的非平衡 Gram 图。令图上的通道矩阵 $T(\theta,\vartheta)$、作用量原函数 $\mathcal A(\theta,\vartheta)$ 及相位修正 $\rho_\pm$ 如常系数共同模型。对具有平方范数 $(m\pm r)/2$ 的正交正常状态 $w_\pm$，原嵌入为

$$
x=U(\theta,\alpha)^{\oplus2}T(\theta,\vartheta)w,\qquad
A_{\rm old}=\bar A+\mathcal A(\theta,\vartheta)-\eta(\theta,\alpha,w).
$$

$\eta$ 在通道酉变换下不变，因此可直接用 $w$ 计算。正常模态相位速度为 $\lambda_k^\infty+\rho_\pm$。重叠支撑按正常相对行相位和共同模态相位参数化，不交支撑按各模态参数化。可数相位的 $\ell^2$ 尾和对全部相位一致，保证紧积拓扑嵌入。有 $\sum k^4(|w_{+,k}|^2+|w_{-,k}|^2)<\infty$ 时得到完整强环面。只具 $\sum (1+k)^\sigma(|w_{+,k}|^2+|w_{-,k}|^2)<\infty$ 时也可恢复经典作用量方程，但状态一般是温和解。光有平方可和时仍有状态环面及连续的共轭作用量坐标。共同的空间酉变换不改变通道 Gram 概率。

## 例子及边界

**无 Toeplitz 结构的无界跨谱矩阵。** 将正整数划成二进区块 $[2^\ell,2^{\ell+1})$。取任意序列的厄米块矩阵 $K_\ell$，范数一致有界，且每块对角为零。令
$V(\theta)=f(\theta)N^{\sigma/2}(\bigoplus_\ell K_\ell)N^{\sigma/2}$，
其中 $f$ 实解析 Wiener。每个区块上 $N_i/N_j$ 一致有界，故两侧阶 $\sigma$ 权都满足假设。$K_\ell$ 可以在块内连任意能级。若在每个块的一对相距和 $2^\ell$ 同阶的坐标上放单位交换，$V$ 在 $\sigma>0$ 时确实无界，且所耦合的裸谱间距为 $2^{2\ell}$ 量级。

**作用量形式域确实用到。** 令 $S e_j=e_{j+1}$，取 $V(\theta)=\sin\theta_1(SN^\sigma+N^\sigma S^*)$，$0<\sigma\le1/2$。这是允许的非对角扰动。对正坐标 $x_j\asymp (1+j)^{-(1+\sigma)/2}$，有 $x\in\ell^2$，但角导数在 $\theta_1=0$ 的形式和含 $\sum_j n_j^\sigma x_jx_{j+1}$，与调和级数同阶发散。因此原经典作用量不能在全部 Hilbert 初值上仅靠当前假设定义。

**超过半阶时一次换框失败。** 对每个相邻不交坐标对 $(j,j+1)$ 取常系数互换，耦合幅度 $j^\sigma$。裸差 $\Delta=\alpha(2j+1)$。第一次消去非对角的斜对称矩阵幅度为 $\varepsilon j^\sigma/\Delta$，因而 $[\varepsilon V,X]$ 的对角幅度与 $\varepsilon^2 j^{2\sigma-1}$ 同阶。在 $1/2<\sigma<1$ 这已无界。精确二阶静态本征值改变量为
$(\sqrt{\Delta^2+4\varepsilon^2j^{2\sigma}}-\Delta)/2$，
同样无界。这个例子排除“一次换框后只剩有界余项”的无结构路线。它不排除再吸收静态无界谱偏移或使用更多结构。

**时变无界对角与通常近恒等拓扑。** 取 $V=\cos\theta\,N^\sigma$、$\sigma>0$ 和非零一维 $\Omega$。显式对角相位含 $e^{i\varepsilon n_j^\sigma\sin\theta/\Omega}$，并不在实角上形成算子范数近恒等族。若某周期矩阵归约一致距恒等小于 $1$，其每个对角元处处非零且无绕数。逐项求解对角元的标量方程便再次强制同一振荡相位。当 $j$ 大时取到相反的两个相位，与近恒等矛盾。故本稿对时变对角有界性的假设在所选拓扑中有实际内容。

## 校核源码

[有限维脚本](../certificates/check_half_order.py) 使用标准库，包含正号同调方程、首次精确 Ad 余项、带权 Schur 高行支、相邻二模在 $1/2$ 与 $3/4$ 阶的定量区分。无界算子域与参数补长由解析证明处理。
