# 真实变分的常剪切与适配度量

沿用[线性传播定理](linear-theorem.md)。固定一张允许的整图及参数，记 $x$ 为最终振子坐标，$z=\Phi(x)$ 为原物理坐标。记 $\mathcal L=D\Phi(0)$，在平方谱链上是实化的线性谱基，在位移链上是[线性辛变换](spring-linear.md) $\operatorname{diag}(P_x,P_y)$。以下有界性和迹类界均对固定扰动及振幅下的保留图统一。

物理辛型取 $\sum_j d(\operatorname{Im}z_j)\wedge d(\operatorname{Re}z_j)$。在实部、虚部坐标中，$\iota_{X_H}\omega=dH$ 对应 $\dot x=-H_y$、$\dot y=H_x$。因此作用角坐标的辛型是 $\sum_j d\varphi_j\wedge dJ_j$，角速度为 $H_J$。

## 1　从相对坐标得到 Hilbert 框架

沿用[图旁坐标](tail-chart.md)，置 $A=\operatorname{diag}(a_i)$、$R=\operatorname{diag}(r_i)$，故 $A=R^2$。实际角为 $\varphi=\theta+u(\theta)$，$B=1+Du$，图上作用量为 $J_*=J^0+\gamma A v$。相对作用量 $p$ 满足

$$
J=J_*+B^{-T}A p,\qquad
x_j=\sqrt{2J_j}\,e^{i\varphi_j}.
$$

先对有限支撑变分取 $a=R\delta\theta$、$b=R\delta p$，再记 $\rho_j=\sqrt{2J_{*,j}}$，用 $\rho$ 同时表示此对角矩阵。微分在 $p=0$ 给出

$$
\begin{aligned}
\delta J&=D J_* R^{-1}a+B^{-T}R b,\\
\delta x&=e^{i\varphi}
       \big(\rho^{-1}\delta J+i\rho B R^{-1}a\big).
\end{aligned}
\tag{1}
$$

这里的 $R^{-1}$、$\rho^{-1}$ 只在所示乘积内出现。相对辛型 $\sum_j a_j\,d\theta_j\wedge dp_j$ 在 $(a,b)$ 中成为 $\sum_j d(a)_j\wedge d(b)_j$。圆括号表示变分列的分量，与固定的尺度 $a_j=r_j^2$ 分开。

令 $G=\operatorname{diag}(\sqrt{2J^0_i}/r_i)$，$G_\theta=\operatorname{diag}(\rho_i/r_i)$。它们和逆均有统一界，而且

$$
\sum_i |(G_\theta-G)_{ii}|
\le C\gamma \sum_i |v_i(\theta)| .
$$

作常量辛缩放 $a'=Ga$、$b'=G^{-1}b$。记由 (1) 得到的振子框架为 $\mathcal E_\theta$。其三个非零矩阵块在乘去 $e^{i\varphi}$ 后为

$$
\begin{aligned}
M_1&=\gamma G_\theta^{-1}R Dv R^{-1}G^{-1},\\
M_2&=G_\theta^{-1}R^{-1}B^{-T}R G,\\
M_3&=G_\theta R B R^{-1}G^{-1},
\end{aligned}
$$

从而 $\delta x=e^{i\varphi}(M_1a'+M_2b'+iM_3a')$。逐元的半径比 $r_i/r_j$ 或其逆由[整图的指标比值预算](pure-newton.md)支付。$M_1$、$M_2-1$、$M_3-1$ 的全矩阵元绝对和因而一致有界。对 $B^{-T}-1$，可先用同一比值下的 Neumann 逆，再将 $B-1$ 作为逐元可和的因子。于是

$$
\mathcal E_\theta=\mathcal O_\theta+\text{迹类},\qquad
\mathcal O_\theta(a',b')=e^{i\varphi}(b'+ia').
\tag{2}
$$

这里用到逐元绝对可和的矩阵是迹类，因为可按坐标秩一算子作绝对和。$\mathcal O_\theta$ 是实正交辛同构。$M_2$ 和 $M_3$ 的逆分别由同一组比值控制的 $B^T$ 和 $B^{-1}$ 表示，故三角框架 $\mathcal E_\theta$ 双向有界。有限坐标上的辛等式由图旁坐标给出，再由有界性传到整个实 Hilbert 空间。

## 2　相对扭转与正迹类剪切

令 $H_{JJ}(\theta)$ 是振子 Hamilton 量在实际作用角坐标中、沿整图的作用量 Hessian。图旁能量从常数与 $\sum_i a_i\Omega_i p_i$ 开始，余项从 $p$ 的二次起。因此在 $(\delta\theta,\delta p)$ 中，变分方程为

$$
\delta\dot p=0,\qquad
\delta\dot\theta=B^{-1}H_{JJ}B^{-T}A\,\delta p .
$$

所用二阶矩阵来自 $p$ 方向的仿射关系，其 $pp$ 块为 $A B^{-1}H_{JJ}B^{-T}A$。将两份 $R$ 和 $G$ 放回，得到

$$
\dot b'=0,\qquad
\dot a'=K(\theta)b',\qquad
K(\theta)=G R\,B^{-1}H_{JJ}B^{-T}R G.
\tag{3}
$$

正号对应上面的 Hamilton 约定。

在 $J=J^0+\gamma A y$ 的场线性化中，右上块是 $\gamma H_{JJ}A$。[平方谱扭转界](pure-field.md)和[位移链扭转界](spring-graph.md)控制 $A^{-1}H_{JJ}A-1$ 的带比值 Schur 范数。将第 $(i,j)$ 元乘回 $a_i/a_j$，只花一份已有的比值权，故 $H_{JJ}-1$ 在普通 Hilbert 算子范数中一致小。$B-1$ 也小，从而

$$
W(\theta)=B^{-1}H_{JJ}B^{-T},\qquad
\|W(\theta)-1\|\le\tfrac14
$$

可由原整图门槛取得。有限位置的 Hessian 对称性传给有界算子 $H_{JJ}$，所以 $W$ 实自伴。由 $G$ 正对角且双向有界，(3) 给出

$$
c\|R h\|_2^2\le
  \langle h,K(\theta)h\rangle
\le C\|R h\|_2^2 .
\tag{4}
$$

由于 $RG$ 是 Hilbert–Schmidt 算子，$K$ 为正迹类。角均值 $\overline K$ 满足同样的二次型夹逼，尤其在每个非零方向上严格正。式 (4) 使用 $A=R^2$ 的尺度。

## 3　相对同调与常剪切

将 $H_{JJ}$ 写成角无关的 $1+Z''$ 与其余部分之和。$1+Z''$ 在标记 Schur 范数中有界。余项 Hessian 的全指标 Fourier 绝对和来自[余项场界](pure-field.md)：在其速度块中撤回 $\gamma A$ 的缩放时，只需再用一份尺度比。位移链还有对角项 $E_i''(J_{*,i})$，其第 $i$ 行正带界为 $C a_i$，见[单振子和中心估计](spring-graph.md)，所以这些行可和。再用 $B^{-1}-1$ 和 $B^{-T}-1$ 的标记绝对和，沿共享指标相乘，可见 $W$ 的非零角模满足

$$
\sum_{k\ne0}\sum_{i,j}
 |(\widehat W_k)_{ij}|\,e^{s\lambda(k;\{i,j\})}<\infty
$$

于某条固定正带。这里的标记含两个矩阵位置。角无关的 $1+Z''$ 只需有界的行列和。

令 $C$ 为零均值的实矩阵函数，对 $k\ne0$ 取

$$
(\widehat C_k)_{ij}
=\frac{g_i^0 g_j^0 r_i r_j\,(\widehat W_k)_{ij}}
       {i\,k\cdot\Omega},
\qquad g_i^0=G_{ii}.
$$

这是相对同调。确切地，$r_i r_j/(k\cdot\Omega)$ 是 $a_i/(k\cdot\Omega)$ 乘 $r_j/r_i$。由[相对逆和直径权比](pure-count.md)，两个因子均可由标记长度上的固定正损耗支付。于是 $C$ 的全矩阵元和全部角模在较窄正带上绝对可和。它逐点实对称，且沿真实底角流有

$$
LC=K-\overline K,\qquad L=\Omega\cdot\partial_\theta .
$$

这条导数恒等式在迹范数中成立。对有限 Fourier 和逐项积分，再用 $C$ 与 $LC$ 的绝对和传到极限即可，因而允许无界 $\Omega$。令

$$
a'=q+C(\theta)p',\qquad b'=p' .
$$

对称性保证这个有界剪切辛且可逆。代入 (3) 得 $\dot q=\overline K p'$、$\dot p'=0$。

## 4　与真实解算子微分的吻合

原物理方程是静态线性群加底层 Hilbert 解析非线性。在位移链中线性群由 $\mathcal L$ 与旋转群相似；平方谱链使用酉谱基。对固定有限正负时间，沿紧整图可以用积分方程逐段构造附近的局部解算子。比较两个积分方程并使用非线性的二阶 Taylor 界，得到解算子在该轨道上的底层 Fréchet 微分；其作用是线性化积分方程的唯一温和解。

要把 (3) 识别为这个微分，先用有限支撑的初始 $(a,b)$。其 $\delta\theta,\delta p$ 起初有界，变分方程中 $\delta p$ 恒定，$\delta\theta$ 在每个有限时间区间仍有界，因为 $B^{-1}H_{JJ}B^{-T}A$ 有一致行和。可因而在真实相对角图中使用这些方向。具体地，把 $\theta(t)=\theta_0+t\Omega$ 代入图旁坐标，记

$$
Y_t(\zeta,p)=x(\theta(t)+\zeta,p)
$$

为从有界角位移和相对作用量到振子强域的映射。它在这些有界增量上可微入强域：各位置函数及其微分都带有 $r_i$，而 $\sum_i(1+i^4)a_i<\infty$。显含时间的微分保留裸相位因子 $i\Omega_i$，其余项由正带上的 Fourier 乘子 $ik\cdot\Omega$ 控制。一次有界增量微分之后同样如此，裸相位项用 $\sum_i(1+i^4)(1+|\Omega_i|^2)a_i<\infty$ 控制。故可在底层 Hilbert 空间中微分图旁向量场恒等式

$$
X_H(Y_t)=\partial_t Y_t+
D Y_t\big(A^{-1}\mathcal Q_p,-A^{-1}\mathcal Q_\theta\big)
$$

于 $(\zeta,p)=(0,0)$。这里 $\mathcal Q$ 是拉直后的高次余项，右端两个有界速度在图上为零。沿上述有界变分代入此微分，便知 (1) 的推送满足真实的振子线性化方程。再经 $\Phi$ 的微分传到原物理变量，得到强变分，故也满足唯一温和变分方程。

有限 $(a,b)$ 稠密，框架及剪切的算子界把等式传给所有 Hilbert 初变分。这条识别不要求把经 $R^{-1}$ 缩放的角变量用作 Hilbert 开集上的坐标。

## 5　原框架和适配度量

记 $T_C(\theta)(q,p')=(q+C(\theta)p',p')$。原物理空间的常剪切框架为

$$
F_\theta=D\Phi(x_*(\theta))\,\mathcal E_\theta\,T_C(\theta).
$$

它是双向有界辛同构。扣出线性部分，写 $\Phi=\mathcal L\Psi$。链的真实正规变换保证 $\Psi-\mathrm{id}$ 有固定正半径的带输出锚定级数，且从物理二次起。其在实图上的导数差有全矩阵元绝对和。为见此点，对一个 $m\ge2$ 次的导数贡献，保留一个未微分的输入位置 $j$，用 $|x_{*,j}|\le C r_j$；余下 $m-2$ 个因子用图的较小球界。对输出 $i$，从带输出直径取 $e^{-c|i-j|}$。先对所有可微输入和其他槽求和，每个单项最多计 $m$ 次；再对 $i,j$ 求和，代价由 $\sum_j r_j<\infty$ 控制。半径余量吸收 $m$。因此 $D\Psi(x_*)-1$ 为一致迹类。此论证适用于[平方谱中点变换](pure-quartic.md)和[位移链的组合变换](spring-cubic.md)。

结合 (2) 和 $C$ 的迹类界，得到

$$
\mathcal L^{-1}F_\theta=\mathcal O_\theta+\text{一致迹类}.
$$

其逆与 $\mathcal O_\theta^{-1}$ 的差也一致为迹类，由逆的差恒等式得到。等价地，在适配范数 $\|z\|_{\mathcal L}=\|\mathcal L^{-1}z\|_2$ 下，$F_\theta$ 拉回的度量与常 Hilbert 度量相差迹类算子。

真实变分传播因而具有精确表达

$$
P_\theta(t)=F_{\theta+t\Omega}
  \begin{pmatrix}1&t\overline K\\0&1\end{pmatrix}
  F_\theta^{-1}.
$$

在适配度量中，对每个固定 $t$，$\mathcal L^{-1}P_\theta(t)\mathcal L$ 与 $\mathcal O_{\theta+t\Omega}\mathcal O_\theta^{-1}$ 之差为迹类。这里只用中心剪切的非恒等块 $t\overline K$ 为迹类。后一正交算子是各位置按相角差 $\varphi_i(\theta+t\Omega)-\varphi_i(\theta)$ 旋转。由于 $\sum_i|\Omega_i-\mu_i|\le C\sum_i a_i$，且 $u$ 在逐位置绝对和中一致有界，该算子与 $\mathcal R_\mu(t)=\operatorname{diag}(e^{it\mu_i})$ 也只相差迹类。故在原度量中仍有 $P_\theta(t)-\mathcal L\mathcal R_\mu(t)\mathcal L^{-1}$ 为迹类。下一章由精确剪切式分析[常剪切的奇异值](linear-shear.md)。
