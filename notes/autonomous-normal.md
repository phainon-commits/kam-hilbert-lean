# 同一自治系统的切向环面与法向归约

**联合定理。** 考虑[反馈系统](autonomous-domain.md)及下面的扭转、谱隙和解析性条件。固定实际初相，在零法向截面独立均匀抽取各个切向作用量，并独立均匀抽取 $\alpha\in[1,2]$。对充分小的 $|\varepsilon|$，除去概率至多 $C\sqrt{|\varepsilon|}$ 的初值，每个保留点都在一个全时等分布的无穷维不变环面上。沿该环面的法向变分传播酉等价于实常对角生成的演化，在 $D(A)$ 上全时一致有界。对每一个保留的切向频率参数，失去的 $\alpha$ 长度至多为 $C|\varepsilon|$。

这两种尺度来自两个独立的除数问题。第一种控制扭转振子的图，第二种控制不同法向能级之间的转移。它们共用同一列角频率。
 
## 1　模型和适用域

记 $\rho=|\varepsilon|$。取

$$
H(z,u)=H_t(z)+\tfrac12\langle u,(\alpha A+\varepsilon V(z))u\rangle,
\qquad \alpha\in[1,2].
$$

采用共同空间章的内积和 Hamilton 规范，故法向方程使用正号 $i$。切向 Hamilton 为 [振子定理](bruno.md)的扭转振子，记作用量箱的左端点 $a_j^t=j^{-A_t}$，整数 $A_t\ge8$，状态权 $(a_j^t)^{-1}$，并要求 $\lambda_j^0$ 有界。切向扰动场的实际振幅为 $O(\rho)$，预算常数固定。取 $L(k)=\sum b_j|k_j|$，其中 $b_j\ge1$、$b_j\to\infty$ 满足[截断定理](truncation.md)的原始积分条件。特别可取 $b_j=\log^2(\mathrm e j)[\log\log(\mathrm e^{\mathrm e}j)]^p$，$p>1$。法向 $A,W$ 满足 [临界阶定理](endpoint.md)的逐对谱隙条件以及 $\int_1^\infty\log(1+N(t))\,dt/t^2<\infty$，其中 $N(t)=\#\{j:w_j\le t\}$。

令 $\mathcal P_W$ 为相容的两侧临界矩阵类，范数为 $\|VW^{-1}\|+\|W^{-1}V\|$。要求 $V$ 为实 Hilbert 解析的 $\mathcal P_W$-值函数，实点上形式对称。另需对切向图的统一净角预算。仅有 Hilbert 解析不能直接把可数复角图代入 Hilbert 解析邻域。一个充分而可核对的条件是，在切向实工作域 $V$ 等于 $\sum_{\mu,\nu} C_{\mu\nu}z^\mu\bar z^\nu$，系数在 $\mathcal P_W$ 中，且某个 $h>0$ 上有

$$
\sum_{\mu,\nu}\|C_{\mu\nu}\|_{\mathcal P_W}\,
16^{|\mu+\nu|_1} J^2 e^{2h L(\mu-\nu)}
\prod_j(a_j^t)^{(\mu_j+\nu_j)/2}<\infty ,
$$

其中 $J$ 为该单项非零指标的最大值，空支撑取一。对称性可由配对系数互为共轭转置保证。若 $V$ 是只含有限个切向坐标的 $\mathcal P_W$-值多项式，这条预算自动成立。

在 $u=0$ 上，二次耦合的切向导数、法向导数及混合线性项均消失，故该截面不变，切向系统恰为 $H_t$。沿其中的切向环面，法向变分方程是

$$
\dot u=i(\alpha A+\varepsilon V(z_\xi(\theta)))u,
\qquad \theta=\theta_0+t\omega(\xi).
$$

这是零截面的精确法向线性方程。对于 $u\ne0$，切向方程通常已有二次回馈，下面的结论不赋予一般非零法向初值同样的非线性归约或覆盖。

## 2　切向图和统一的法向输入

以下取 $\rho>0$。先固定 $K_t$ 使切向截断定理的小性条件成立，置 $\gamma_t=K_t\sqrt{\rho}$。得到紧的好集 $G_t\subset X=[0,1]^{\mathbb N}$，补概率 $O(\gamma_t)$。在该集上

$$
\omega_j(\xi)=\lambda_j^0+a_j^t(1+\xi_j),\qquad
|k\cdot\omega(\xi)|\ge\gamma_t/\mathfrak D(k)\quad(k\ne0).
$$

记 $d_t(\xi,\eta)=\sup_j j^{-2}|\xi_j-\eta_j|$。切向图给出 $I_j^\xi\asymp a_j^t$，且角、作用量修正有固定正带上的统一逐系数包络，参数差商乘 $\gamma_t$。由有界裸频率及 $a_j^t j^2\le1$，

$$
|k\cdot\omega(\xi)|\le C L(k),\qquad
|k\cdot(\omega(\xi)-\omega(\eta))|\le L(k)d_t(\xi,\eta).
$$

这两项是法向高空间块截断和联合参数 Schur 差商所用的界。若切向裸频率可无界，旧切向定理仍可能适用，但第一项不能从这里选定的轻角权推出。

净角单项式的复角求值按代数公式进行。先合并裸角指数 $e^{i(\mu-\nu)\theta}$，再用切向图上平方根的 Wiener 二项级数。[净角估计](bruno.md)第 5 节给出每项的统一上界加 $\gamma_t$ 倍差商，至多为

$$
C(1+|\mu+\nu|_1)J^2 8^{|\mu+\nu|_1}
e^{sL(\mu-\nu)}\prod_j(a_j^t)^{(\mu_j+\nu_j)/2}.
$$

该计算只用标量 Wiener 乘积及差商公式，故乘上 $\|C_{\mu\nu}\|_{\mathcal P_W}$ 后仍适用。由预算加总，在共同的固定小正带上 $F_\xi(\theta)=V(z_\xi(\theta))$ 有统一 Wiener 界及统一的 $\gamma_t$ 加权参数差商。实角上的等式来自对 $V$ 的独立实工作域假设，复延拓使用单项式。

此外

$$
M(t)\le
\left(\sum_k\mathfrak D(k)^{-1}\right)
\max_{L(k)\le t}\mathfrak D(k).
$$

故 $g_0(t)=\log^+\max_{0<L(k)\le t}\mathfrak D(k)$、$\log(1+M(t))$ 都受与 $\rho$ 无关的 Bruno 包络控制。真正裸逆的对数可达 $g_0(t)+\log\gamma_t^{-1}$。常数 $\gamma_t^{-1}$ 应抽出为乘法因子，不进入选择截断的包络。

## 3　两种联合参数尺度

临界预处理在整个紧乘积 $G_t\times[1,2]$ 上进行，便利的参数距离是

$$
d_*( (\xi,\alpha),(\eta,\beta))
=|\alpha-\beta|+\gamma_t^{-1}d_t(\xi,\eta).
$$

用不另加权的 $d_*$-Lipschitz 范数。这样既保留同一 $\xi$ 上未加权的 $\alpha$ 差商，也容许切向图给出的 $\gamma_t^{-1}$ 尺度。若一开始把所有差商统一乘 $\gamma_t$ 或仅比较当前集合中的水平和竖直端点，分别会丢失 $\alpha$ 的割线预算或无法保证迭代后联合连续。

高空间截断只用公共常数 $C$ 和 $L(k)$，故掩码不依赖 $(\xi,\alpha)$。在保留支撑上，$L(k)\le C' \max(w_i,w_j)\le C''|a_i-a_j|$。因此

$$
|d_{ij,k}(\xi,\alpha)-d_{ij,k}(\eta,\beta)|
\le C |a_i-a_j| d_*((\xi,\alpha),(\eta,\beta)),
$$

其中 $d_{ij,k}=k\cdot\omega(\xi)-\alpha(a_i-a_j)$。远区两个分母同阶，故 [高空间消去](endpoint-block.md)的首轮 Schur 逆和固定点均以同一常数在 $d_*$ 的 Wiener 范数中成立。所得对角项 $\Sigma$ 及低空间余项 $R$ 的双侧范数为 $O(\rho)$。特别地，$\langle\Sigma_j\rangle$ 在固定 $\xi$ 时的未加权 $\alpha$ 差商为 $O(\rho w_j)$，关于 $d_t$ 的差商为 $O(\rho w_j/\gamma_t)$。

求解对角相位时，在 $d_*$ 下每个裸逆的大小加差商至多

$$
\gamma_t^{-1}\big(\mathfrak D(k)+L(k)\mathfrak D(k)^2\big).
$$

这是将 $|k\cdot(\omega(\xi)-\omega(\eta))|$ 的差商用 $\gamma_t L(k)$ 控制后的结果。在固定缩带上，归一到空间权 $W$ 的整个相位 $\phi$ 的 Wiener 范数加 $d_*$ 差商为 $O(\rho/\gamma_t)$。对原 $R_k$ 的有限支撑块只需限制 $w_j\le C L(k)$。共轭这一整项时，两侧相位的指数成本为 $\exp(C(\rho/\gamma_t)L(k))$，差商再乘 $C(\rho/\gamma_t)L(k)$，而相对阶变成有界阶另乘 $C L(k)$。因 $\rho/\gamma_t\to0$，这些成本都可吸收进一个预留的固定角带。故法向预处理留下有界余项 $O(\rho)$，仍以 $d_*$ 测量。新的常对角初谱为

$$
\lambda^0_j(\xi,\alpha)=\alpha a_j+\langle\Sigma_j\rangle(\xi,\alpha).
$$

上述估计必须逐原输入 Fourier 模做；共轭后不能断言同编号输出模仍支撑在原有限低块。

## 4　联合闭好集和每条 $\alpha$ 切片

取 $\gamma_n=K_n \rho$，常数 $K_n$ 足够大后再缩小 $\rho$，保证 $\gamma_n\le\gamma_t\le1$。这里 $\gamma_n$ 是固定的法向总体尺度，以下用 $\nu$ 编号 Newton 步。法向有界迭代从紧集 $K_0=G_t\times[1,2]$ 出发，使用

$$
d((\xi,\alpha),(\eta,\beta))=d_t(\xi,\eta)+|\alpha-\beta|,
\qquad \sup+\gamma_n\operatorname{Lip}_{d}.
$$

这是现存闭集上所有成对端点的度量，剔除后也照此测量。因 $\gamma_n d_*\le d$，预处理后的余项在此范数仍为 $O(\rho)$。初谱的同 $\xi$ 参数割线为 $(a_i-a_j)+O(\rho)(w_i+w_j)$，误差能被裸谱差吸收。其全联合差商按 $|a_i-a_j|$ 控制，因为 $\rho/\gamma_t\le C$；其中驱动差还另付 $L(k)$。后继有界对角校正的未加权联合差商至多 $C\sum_\nu p_\nu/\gamma_n$。取 $K_n$ 足够大，使这个和在 Newton 归纳中足够小，保住同一 $\xi$ 切片的严格割线横截及谱差下界。

固定 $K_\nu$ 上的当前谱。取与 $\rho,\xi,\alpha$ 无关的非减分子包络 $\Phi_0$，包含裸角的 $\log(\mathfrak D+L\mathfrak D^2)$、角计数、法向低块计数及多项式因子。它满足原始 Bruno 积分。用[截断日程](endpoint-kam.md)选择 $T_\nu$ 和角带损失，完全不把 $\log\gamma_t^{-1}$ 或 $\log\gamma_n^{-1}$ 纳入该包络。对 $L(k)\le T_\nu$、$i\ne j$，在 $K_\nu$ 中要求当前法向除数的模至少为

$$
\gamma_n 2^{-\nu-1}e^{-\Psi(L(k))},\qquad
\Psi(t)=2\log(e+t)+\log(1+M(t+1))+2\log(1+N(C(2+t))).
$$

新集合 $K_{\nu+1}$ 由闭不等式定义。如果某窗口实际非空，候选对只有 $w_i,w_j\le C(1+L(k))$。固定 $\xi$ 后，两个允许 $\alpha$ 的割线给坏窗口径至多阈值的 $C/|a_i-a_j|$ 倍。按整数角壳求和时 $\Psi$ 抵消模式和候选对计数，故本步每条 $\alpha$ 切片的坏长度至多 $C\gamma_n2^{-\nu}$，常数与 $\xi$ 无关。

联合闭性要与同调解一并归纳。每步远谱分母对成对联合参数的差商由谱差控制，近谱分母另付 $C(1+L(k))$。近谱倒数差商的两个阈值分母用回乘的 $\gamma_n$ 吸收一个，故法向同调逆的整体前因子为 $\gamma_n^{-1}$。对角的裸逆在此度量中满足

$$
\sup|d^{-1}|\le\gamma_t^{-1}\mathfrak D,\qquad
\gamma_n\operatorname{Lip}_{d}(d^{-1})
\le(\gamma_n/\gamma_t^2)L\mathfrak D^2 .
$$

两项之和都可由 $\gamma_n^{-1}e^{\Phi_0(T_\nu)}$ 控制，因为 $\gamma_n\le\gamma_t$。因此每个舒尔反演、指数积和静态修正在允许闭集上都是真正的联合 Lipschitz Wiener 映射，坐标频率联合连续。下一步的允许闭集确实闭。截断余项递推只需

$$
p_{\nu+1}\le e^{-a_\nu T_\nu}p_\nu
 +C\gamma_n^{-1}e^{\Phi_0(T_\nu)+c(\nu+1)}p_\nu^2 .
$$

这里没有额外的 $\gamma_t^{-1}$。按[截断日程](endpoint-kam.md)先固定有限角带预算和共同初始指数，再取 $K_n$ 足够大使 $p_0/\gamma_n$ 小到启动 Newton。最终 $K_\infty=\bigcap_\nu K_\nu$ 紧，且对每个 $\xi\in G_t$ 有

$$
|[1,2]\setminus(K_\infty)_\xi|\le C\gamma_n=O(\rho).
$$

有界换框及对角谱修正在同一正带上联合收敛，图域估计见[强解证明](endpoint-flow.md)。对角相位在实角和联合参数上由有限头与一致尾得到强连续。$w_j/(1+a_j)\to0$ 给出其沿底流从 $D(A)$ 到 Hilbert 空间的导数。故每条保留切向轨道的法向方程在共同 $D(A)$ 上强归约，任意法向 Hilbert 初矢有强连续酉传播。这仍是该截面上的变分传播。

## 5　实际初态与总补概率

令 $\varphi$ 为固定的实际振子相位，$t_j=(I_j-a_j^t)/a_j^t$ 为归一化实际作用量。切向角反解给出 $F_\varphi(\xi)=\xi+g(\varphi,\xi)$。[振子定理](bruno.md)的逐行预算保证位移在 $d_t$ 下是严格收缩，故 $F_\varphi$ 在 $G_t$ 上单射，且联合连续。映入实际箱 $X$ 的图像补概率 $O(\gamma_t)$。联合接受集可写成

$$
\{(\varphi,F_\varphi(\xi),\alpha):(\xi,\alpha)\in K_\infty\}
 \cap(\mathbb T^{\mathbb N}\times X\times[1,2]).
$$

相位环面紧且采用积拓扑，因此这是紧集的连续像与闭箱的交，特别为 Borel。对每个已覆盖的 $(\varphi,t)$，对应的好 $\xi$ 唯一。在给定该实际相角与作用量的条件下，若 $\alpha$ 服从 Lebesgue 概率，其坏概率至多 $C\rho$。再用 Fubini，实际初值在零法向截面的总补概率至多

$$
C_t\gamma_t+C_n\gamma_n=O(\sqrt{\rho}).
$$

不必把法向坏切片用作用量参数变换再作体积失真估计。该步骤允许任意预定的实际相角，也允许独立实际相角律。若只给 $\alpha$ 的边缘均匀律而容许它依赖实际初值，此条件估计不能直接积分。零法向截面上的概率也不是全 Hilbert 相空间的体积概率。

## 6　同时含非局部矩阵和振荡对角的例子

取 $A e_\ell=\ell^2 e_\ell$、$W e_\ell=(1+\ell)e_\ell$。选互不相交的模式对 $j_r=4^r,k_r=2\cdot4^r$，令 $T e_{j_r}=w_{j_r}e_{k_r}$、$T e_{k_r}=w_{j_r}e_{j_r}$，其余模式为零。两侧临界范数各至多一，然而 $\|Te_{j_r}\|\to\infty$，耦合的空间距离也趋于无穷。可取

$$
V(z)=\operatorname{Re}(z_1\bar z_2)T+\operatorname{Re}(z_3)W .
$$

它是实 Hilbert 解析的 $\mathcal P_W$-值多项式，满足上述净角条件，且同一个例子兼有无界非 Toeplitz 耦合和达到临界阶的角振荡对角。

当 $\varepsilon=0$ 时，法向本已对角，切向按未扰动图处理，排除可数个零概率的整数关系即可。若要考察统一非共振下界的补概率，取 $V=0$ 并令切向采用[单模例](sharp-action.md)，法向参数不能减少该例的切向损失。
