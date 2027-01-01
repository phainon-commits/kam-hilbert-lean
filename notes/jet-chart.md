# 整图附近的物理展平与有限阶角展开

沿用[高阶稳定定理](jet-theorem.md)的两列振子。经[整图接合](full-embedding.md)所用的瞬时谱坐标，可以分别处理两列振子。对其中一列，固定一张保留环面，设
$$
 H_h(z)=\sum_j\Lambda_j(h)I_j(z)+\tfrac12\sum_j I_j(z)^2+\varepsilon P(h,z),
 \qquad \Lambda(h)=\lambda+\Delta(h) .
$$
切向列取 $\lambda_j=j^2$ 且 $h=0$。另一列取 $\lambda_j=\mu_j(q_*)$、$h=q-q_*\in\ell^1$，其中 $q_*$ 是所选环面的质量，$q$ 是待研究轨道的质量。这里 $\Delta_j(h)=\mu_j(q_*+h)-\mu_j(q_*)$。由[静态消去](full-symplectic.md)，$h\mapsto\Delta(h)$ 光滑取值于范数为 $\sup_j|\Delta_j|/(1+j)$ 的序列空间，范数至多 $C|\varepsilon|\|h\|_1$，各固定阶导数在所用质量邻域上一致有界。频率 $\omega_j=\lambda_j+a_j(1+\xi_j)$ 取自 $h=0$ 的保留环面，$a_j=j^{-8}$。第二列的外系数 $\alpha$ 只改变时间尺度。

## 1　展平在薄域上的精确表达

使用[物理展平](physical-flatten.md)的两段 Hamilton 流，固定 $h=0$ 的整图和相应中心。写实际图为 $\varphi=\theta+u(\theta)$、$I=I_*(\theta)$。令 $\Phi_s(\theta)=\theta+su(\theta)$、$A_s=\mathbf1+sDu$，并取 $J(\varphi)=I_*(\Phi_1^{-1}(\varphi))$ 的角均值为 $c$。于是 $c_j\asymp a_j$，且在正带 Wiener 范数中，$I_*-c$ 有加权绝对和界。记
$$
 r_j=\sqrt{2c_j},\qquad x_j(\theta)=r_je^{i\theta_j},\qquad
 w_j=a_j^{-1},\qquad \|p\|_{1,w}=\sum_j w_j|p_j| .
$$
裸环面记为 $\mathcal C$。所谓薄域，由 $\theta\in\mathbb T^{\mathbb N}$ 和 $\|p\|_{1,w}<\rho$ 参数化，物理点为 $y_j=\sqrt{2(c_j+p_j)}e^{i\theta_j}$。对固定小的 $\rho$，全部根均为正。令 $M=A_1^{-T}$，则物理变换 $\mathcal F$ 在薄域上精确给出
$$
 \varphi=\theta+u(\theta),\qquad I=I_*(\theta)+M(\theta)p .
 \tag{1}
$$

为证 (1)，用原 Wiener 矩阵范数估计 $Du$，即在两个物理指标上分别乘以 $w_j,w_i$ 后作绝对和。因 $Du$ 足够小且 $w_j\ge1$，Neumann 展开给 $A_s^{-T}-\mathbf1$ 同一类界，对 $s\in[0,1]$ 一致。故 $A_s^{-T}$ 在 $\ell^1_w$ 上有统一界，也在无权 $\ell^1$ 上有统一界。原图的 $I_*-I^0$ 及其与角逆的复合均有加权绝对和界，所以 $c-I^0$ 也在 $\ell^1_w$，并给出所述的 $I_*-c$ 正带估计。

第一段试取 $\varphi_s=\Phi_s(\theta)$、$I_s=c+A_s^{-T}p$。其角速度为 $U_s=u\circ\Phi_s^{-1}$，且
$$
 \frac{d}{ds}(A_s^{-T}p)=-DU_s(\varphi_s)^T A_s^{-T}p .
$$
把 $\rho$ 缩小，可使整条试取路径的 $I_{s,j}/c_j$ 一致落在径向截断的平台内部。于是在这条路径上，[物理延拓](physical-flatten.md)的每一项径向截断恒等于一，各径向导数为零。Hamilton 量 $\sum_j(I_j-c_j)(\mathcal E U_s)_j$ 的方程恰是上述角速度和作用量速度。第二段试取角为 $\Phi_1(\theta)$，作用量从 $c+Mp$ 沿直线增加至 $J(\Phi_1(\theta))+Mp$。因为 $|J_j-c_j|/c_j$ 一致小，这条路径也在同一平台内部。第二段生成元 $-\mathcal E f$ 满足 $\partial_\varphi f=J-c$，正好给出这段平移。

两条试取路径都在 $\mathcal X=\ell^2(\mathbb C)$ 中强可微。角速度有界，作用量速度在 $\ell^1_w$ 中连续，除以 $\sqrt{I_{s,j}}\asymp\sqrt{a_j}$ 后仍给出连续的 Hilbert 速度。各生成元逐模的 $C^1$ 收敛把路径上的角和径向计算传给原 Hamilton 向量场。由物理流的唯一性，这就是两段流在整张薄域上的作用。坐标式 (1) 仅在上述薄域使用，$\mathcal F$ 及其逆仍是物理 Hilbert 邻域中的光滑辛变换。

## 2　参数化无界能量的光滑差

写 $Q_h(y)=\sum_j\Lambda_j(h)I_j(y)$，$D_h=\operatorname{diag}\Lambda_j(h)$。图域 $D(D_h)$ 与 $D(A)$ 相同，$A=\operatorname{diag}j^2$，图范数一致等价。记 $U_h(t)=e^{itD_h}$。用于构造 $\mathcal F$ 的每个径向截断在 $U_h(t)$ 下不变，其角模延拓满足
$$
 E_k(U_h(t)y)=e^{itk\cdot\Lambda(h)}E_k(y) .
$$
任意固定阶的 $t$ 导数或 $h$ 导数只给有限个多项式增长的频率因子，后者在有界 $t$ 区间上一致控制。加上固定阶物理导数造成的半径损失，全部因子仍可由任意预留宽度的 $e^{aL(k)}$ 吸收。这用到 $\log(e+j)=o(b_j)$ 和活动指标的 $b_j\le L(k)$。所以对每段生成元 $K_s$，$K_s\circ U_h(t)$ 关于 $(h,t,y)$ 光滑，所用各阶界一致。作用量因子 $I_j-c_j$ 与球截断均旋转不变。

按[旋转展平](rotating-chart.md)的图域论证，若 $\Psi_s$ 是一段生成流，则 $U_h(-t)\Psi_s U_h(t)$ 是光滑带参 Hamilton 流。由 $U_h(t)\Psi_s(y)=\big(U_h(t)\Psi_s U_h(-t)\big)(U_h(t)y)$ 在 $t=0$ 的差商，得到 $\Psi_s$ 保持图域，且在图范数中连续。逆流给出逆向的图域保持。对图初值沿同伦求二次能量导数，得到
$$
\begin{gathered}
 Q_h(\Psi_1(y))-Q_h(y)
   =-\int_0^1 (D_{\Lambda(h)}K_s)(\Psi_s(y))\,ds,\\
D_{\Lambda(h)}K_s(z)=\left.\partial_t K_s(U_h(t)z)\right|_{t=0} .
\end{gathered}
 \tag{2}
$$
求导可把二次项差分写成线性项加余项 $\tfrac12\operatorname{Re}\langle\delta z,D_h\delta z\rangle$。图连续性与 Hilbert 强可微性使余项除以时间步后趋于零。两段右端复合相加，给出 $G_h=Q_h\circ\mathcal F-Q_h$ 在完整物理 Hilbert 邻域上的光滑延拓，关于 $h$ 也光滑。此论证只沿旋转微分构造变换的生成元。用[形式域的旋转差商](rotating-chart.md)还可把二次型等式延拓到 $D(A^{1/2})$。

令 $S_h=G_h+\tfrac12\sum_j I_j(\mathcal F(y))^2+\varepsilon P(h,\mathcal F(y))$。令 $s_*(h)$ 是 $S_h(x(\theta))$ 的角均值，定义
$$
 R_h(y)=S_h(y)-s_*(h)-\sum_j(\omega_j-\lambda_j)(I_j(y)-c_j) .
$$
$\omega-\lambda$ 有界，故 $R$ 在完整物理管及质量邻域中联合光滑。在二次型定义域内有
$$
 H_h(\mathcal F(y))=Q_h(x)+s_*(h)
         +\sum_j(\omega_j+\Delta_j(h))(I_j(y)-c_j)+R_h(y) ,
 \tag{3}
$$
其中 $Q_h(x)=\sum_j\Lambda_j(h)c_j$，与角无关。$h=0$ 时，裸环面在图域中，旋转轨道及其像均为强轨道。由展平保留底角，$H_0\circ\mathcal F$ 沿环面的向量场为 $i\omega y$。在图方向使用 (2) 的二次型链式法则，再由图方向稠密，得 $D_yR_0=0$ 于 $\mathcal C$。沿有限坐标角路径积分，并利用其在 $\mathcal C$ 中稠密，得 $R_0=0$ 于 $\mathcal C$。

## 3　无权作用量张量的 Wiener 界

写 $B(\theta)=M(\theta)-\mathbf1$。在 (1) 中，延拓的能量差可直接写为
$$
 G_h(\theta,p)=\sum_j\Lambda_j(h)(I_{*,j}(\theta)-c_j)
                   +\sum_{j,i}\Lambda_j(h)B_{ji}(\theta)p_i .
 \tag{4}
$$
薄域的物理点在图域中，所以此式由原二次型相减而来。第一项的角 Wiener 界来自 $I_*-c$ 的加权绝对和。第二项的每个 $h$ 导数均为无权 $\ell^1$ 上的有界协向量，其角 Fourier 系数的范数有正带绝对和。具体地，$\Lambda_j(h)$ 及其各固定阶 $h$ 导数的范数都由 $Cw_j$ 控制，故可先对 $j,i$ 用 $B_{ji}$ 的双指标加权绝对和。四次扭转项只需 $\ell^1\times\ell^1$ 上有界的配对 $(v_1,v_2)\mapsto\sum_j v_{1,j}v_{2,j}$。因而 (4) 与扭转项均有无权作用量张量的 Wiener 界。

对净角项，取一个单项的总次数 $N=|\mu+\nu|_1$、角模 $k=\mu-\nu$，以及最大活动物理指标 $J$。令 $C_j(\theta)=I_{*,j}(\theta)/a_j$，$\ell_j(\theta)[p]=a_j^{-1}(M(\theta)p)_j$。$C_j$ 是 $I_j^0/a_j\in[3/4,9/4]$ 的小正带 Wiener 扰动。于是 $C_j^{1/2-r}$ 的 Wiener 范数对每个固定整数 $r\ge0$ 一致有界。无权协向量 $\ell_j$ 的 Wiener 范数至多 $Cj^8$。单个根的 $r$ 阶作用量导数在 $p=0$ 为
$$
 \sqrt{2a_j}\,(1/2)_{\underline r}\, C_j^{1/2-r}\,\ell_j^{\otimes r} ,
$$
其中 $(1/2)_{\underline r}$ 是下降阶乘。其张量范数的角 Wiener 和至多 $C_r\sqrt{a_j}j^{8r}$。对单项中的根因子用 Leibniz 规则。每次微分只击中原活动坐标，$r$ 次微分因而最多给 $J^{8r}$ 及 $N$ 的固定幂。其余根的 Wiener 范数可取 $4\sqrt{a_j}$。记 $\mathcal W_\sigma$ 为宽 $\sigma$ 的角 Wiener 范数。角替换满足
$$
 \|e^{ik\cdot(\theta+u(\theta))}\|_{\mathcal W_\sigma}
     \le e^{(\sigma+\|u\|_{\mathcal W_\sigma(\ell^\infty)})L(k)} .
$$
取更窄正带，使该指数由原净角权控制。$s$ 次质量微分使用原单项系数在 $s$ 个 $\ell^1$ 方向上的多线性范数。这里各步均先在张量值 Wiener 代数中作乘积，使用张量乘积范数不超过因子范数之积。所得是每个 Fourier 系数的张量范数之和。

结合全阶净角预算，对每个固定的 $(r,s)$，薄域中的 $R$ 在 $(p,h)=(0,0)$ 处的 Taylor 系数，均为对 $r$ 个无权 $\ell^1$ 作用量方向和 $s$ 个 $\ell^1$ 质量方向的有界多线性张量，并有正带 Wiener 界。所有常数可在保留环面族上一致选取。固定角导数可在更窄正带中取得。混合小除数在这些估计中不出现。

## 4　薄域 Taylor 余项

在 $\ell^1_w$ 的小球中，所有 $\ell_j(\theta)[p]$ 的 Wiener 范数由同一个 $C\|p\|_{1,w}$ 控制。缩小球半径后，根展开在整个球上绝对收敛。由同一乘积估计及各阶质量导数预算，$R_h$ 在薄域参数中具有全阶光滑性，各固定阶角、作用量和质量导数在更小薄域中一致有界。这里作用量导数的余项估计采用 $\ell^1_w$ 拓扑。

赋 $p$ 权一、$h$ 权二。对任意固定整数 $D\ge2$，有加权 Taylor 式
$$
 R_h(\theta,p)=\sum_{2\le r+2s\le D} R_{r,s}(\theta)[p^r,h^s]
                   +\mathcal R_{>D}(\theta,p,h) .
$$
最低权来自 $R_0=D_yR_0=0$。质量的一次项仍可带角依赖，进入权二。在每个固定角导数下，余项至多为
$$
 C_D\big(\|p\|_{1,w}+\sqrt{\|h\|_1}\big)^{D+1} .
$$
为见该界，写 $(p,h)=(\tau p_*,\tau^2 h_*)$，其中 $\tau=\|p\|_{1,w}+\sqrt{\|h\|_1}$，两归一方向的范数至多为一。对这条曲线作一变量 Taylor 即得。对有限个作用量和质量导数作相同步骤，余项的次数分别减去对应的权重。无权张量系数与这里的薄域余项属于同一 Taylor 式，因为有限支撑作用量方向在两个序列空间中都稠密。[有限阶角消去](jet-normal.md)将利用无权系数完成各阶同调求解，并用薄域余项跟踪有限阶组合。
