# 近似作用量在物理轨道上的漂移

沿用[定量稳定](effective-time.md)的单列记号。$h$ 是冻结的质量偏差，$p_j(y)=|y_j|^2/2-c_j$，$w_j=j^8$，裸环面为 $\mathcal C=\{p=0\}$。采用[薄域坐标](jet-chart.md)所给的初始物理展平，忽略与物理状态无关的常数，Hamilton 量为 $Q_h+B$，其中
$$
 Q_h(y)=\sum_j\nu_j(h)p_j(y),\qquad \nu(h)=\omega+\Delta(h) .
$$
$B$ 在完整物理管上光滑。在薄域 $\|p\|_{1,w}<\rho_*$ 中，以 $p$ 为权一、$h$ 为权二，$B(\theta,p,h)$ 从权次数二起。以下只用有限阶 Hamilton–Jacobi 计算得到的近似作用量。

## 1　有限形式逆与输运恒等式

在[Hamilton–Jacobi 递推](effective-series.md)中，记 $\sigma=\partial_\theta F$，令 $p=P+\sigma(\theta,P,h)$。其形式逆为 $P=p+\rho(\theta,p,h)$，其中 $\sigma,\rho$ 均从权次数二起。固定 $R\ge2$，以下薄域等式取权次数至 $R$ 的部分。系数按[角延拓估计](effective-smooth.md)给出的有界张量 Wiener 范数计算。

Hamilton–Jacobi 方程表明，下式关于角的非常量部分至 $R$ 次均为零，
$$
 K(\theta,P,h)=\langle\nu(h),P+\sigma(\theta,P,h)\rangle
                 +B(\theta,P+\sigma(\theta,P,h),h) .
$$
薄域内 $P$ 和 $\sigma$ 都取值于 $\ell^1_w$，而 $\nu_j/w_j$ 有界，故这些配对绝对收敛。$\langle\nu,P\rangle$ 与角无关，且 $\langle\omega,\sigma\rangle=\partial_\omega F$。对角在固定 $P,h$ 下微分，得到
$$
 B_\theta(\theta,P+\sigma,h)
   +D_\theta\sigma[\nu(h)+B_p(\theta,P+\sigma,h)]=0\pmod{>R} .
 \tag{1}
$$
这里 $D_\theta\sigma$ 的转置可由 $\sigma=\partial_\theta F$ 的对称性去掉。对无界的 $\nu$，这一等式按 Fourier 模理解。若 $F$ 的一个角模为 $k$，该模的角 Hessian 是标量乘 $k\otimes k$，故将 $\nu$ 配到任一侧都只给 $k\cdot\nu$。乘上 $\sum_j w_j|k_j|$ 后，仍可用正带的一次固定缩带控制。因而 $D_\theta\sigma[\nu]$ 在这里是有意义的加权绝对和。

记薄域内按 Hamilton 方程计算的导数为
$$
 \mathscr X f=\partial_{\nu(h)} f+D_\theta f[B_p]-D_p f[B_\theta] .
$$
第一项不降低权次数，$B_p$ 从权次数一开始，$B_\theta$ 从权次数二开始。故后两项均至少提高一次数，$\mathscr X$ 保持模 $>R$ 的等式。特别地，即使 $D_p\rho_{R+1}$ 从 $R$ 次开始，它与 $B_\theta$ 的乘积也高于 $R$ 次。

对有限次数恒等式 $p=P+\sigma(\theta,P,h)$ 施加 $\mathscr X$。参数 $h$ 冻结，且 $\mathscr X p=-B_\theta$，由 (1) 及形式逆关系得到
$$
 (\mathbf1+D_P\sigma)\mathscr X P
   =-B_\theta-D_\theta\sigma[\nu+B_p]=0\pmod{>R} .
$$
$D_P\sigma$ 从权次数一开始。其有限 Neumann 展开在这个截断次数内给出 $\mathbf1+D_P\sigma$ 的逆。因此
$$
 \mathscr X(p+\rho_{\le R})=0\pmod{>R} .
 \tag{2}
$$
这一推导只取有限多个次数，适用于任何满足递推条件的截断阶 $R$。

## 2　物理延拓和真实漂移

将每个 $\rho_d$ 写为按 $(p,h)$ 双次数分组的角 Fourier 张量。定义实际物理改正和近似作用量
$$
 C_R(h,y)=\sum_{d=2}^R\sum_{r+2s=d}\sum_k
   E_k(y)\widehat\rho_{r,s,k}[p(y)^r,h^s],
 \qquad \mathcal P_R(h,y)=p(y)+C_R(h,y) .
$$
这里 $E_k$ 是[物理展平](physical-flatten.md)的柱状角模延拓，径向截断取非负且至多一。$p(y)$ 是从实 Hilbert 空间到 $\ell^1$ 的连续二次映射，故上述改正在完整物理管有定义，取值于 $\ell^1_w$。固定 $h$ 对自由群 $U_\nu(t)=e^{it\operatorname{diag}\nu(h)}$ 求导时，$p$ 不变，$E_k$ 乘以 $e^{itk\cdot\nu}$。记由此得到的物理函数为 $\partial_{\nu(h)} C_R$。定义
$$
 \mathcal D_R(h,y)=\partial_{\nu(h)} C_R(h,y)
                    +D_y\mathcal P_R(h,y)[i\nabla_y B(h,y)] .
 \tag{3}
$$
两项均在完整物理管上光滑，取值于 $\ell^1$。对图域强解，生成元差商和链式法则给 $\frac{d}{dt}\mathcal P_R=\mathcal D_R$。自由旋转下 $p$ 恒定，故 (3) 的自由项只来自 $C_R$。真实时间若在该列乘以 $\alpha$，等式右端相应乘以 $\alpha$。

在薄域上，逐模的全部径向因子都位于平台内部。物理梯度项可以在有限坐标上用极坐标链式法则计算。为传递到无限列，先注意[薄域能量公式](jet-chart.md)也给出该域内 $B_p\in\ell^\infty$ 和 $B_\theta\in\ell^1_w$。前者来自在 $C_j+a_j^{-1}(Mp)_j$ 的统一根邻域内作一次作用量微分，代价 $j^8$ 由净角预算吸收。后者来自保留正带后支付 $\sum_j w_j|k_j|$。因此 $i\nabla B$ 在薄域的径向速度为 $-B_\theta$ 所给的作用量速度，角速度为 $B_p$。回到 Hilbert 坐标时，$B_{\theta,j}$ 除以 $|y_j|\asymp\sqrt{c_j}$ 仍为平方可和列，有界角速度乘 $|y_j|$ 也平方可和。各方向导数的有限坐标等式遂由连续性传给实际 Hilbert 向量场。$\nu$ 的贡献仍直接按 Fourier 乘子计算。由此 (3) 在薄域上精确等于
$$
 -B_\theta+\partial_\nu\rho_{\le R}
        +D_\theta\rho_{\le R}[B_p]-D_p\rho_{\le R}[B_\theta] .
$$
这与 (2) 一致。故 $\mathcal D_R$ 的薄域 Taylor 系数在每个权次数不超过 $R$ 时均为零。

固定 $x\in\mathcal C$，在 $x$ 处只改变任意给定的有限个物理坐标。所有活动半径严格正，故可在该有限切片上的一个邻域内求极坐标导数，并使 $\|p\|_{1,w}$ 小到留在薄域。$r$ 个物理微分产生至多 $r$ 个作用量微分，其余为角微分。由于低次系数对每个角都恒零，对其求角导数仍为零。因此
$$
 D_y^rD_h^s\mathcal D_R(0,x)=0\qquad(r+2s\le R)
 \tag{4}
$$
先对有限支撑物理方向成立，再由 (3) 的 Hilbert 光滑性和有限截断的稠密性传给所有方向。各有限切片可以使用各自的极坐标邻域。

## 3　物理导数的定量估计

从[张量逆递推](effective-series.md)取某个固定正带 $s_*$。在该带中，$\rho_d$ 的双次数张量 Wiener 和至多 $\exp(Cd A_d)$，目标空间为 $\ell^1_w$。用 $|E_k|\le1$ 直接得到各次物理改正的幅度界
$$
 \left\|\sum_{r+2s=d}\sum_k E_k(y)
     \widehat\rho_{r,s,k}[p(y)^r,h^s]\right\|_{1,w}
 \le e^{Cd A_d}\big(\|p(y)\|_1+\sqrt{\|h\|_1}\big)^d .
 \tag{5}
$$
这里保留每个 $d$ 自己的常数指数。特别地，$d=2$ 只有 $p$ 的二次项与 $h$ 的一次项，改正由 $C(\|p(y)\|_1^2+\|h\|_1)$ 控制，常数与最终截断阶 $R$ 无关。

对混合物理导数，在固定缩带中使用[计量延拓](effective-smooth.md)对 $E_k$ 和 $(ik\cdot\nu(h))E_k$ 的界。给定 $m\le R+2$，将导数分配到角因子和各个张量输入。每个 $p(y)$ 输入只有零、一、二阶导数，每个 $h$ 输入只有零、一阶导数；这些导数在统一有界管中有固定界。对 $d\le R$ 的一项，至多有 $R$ 个输入，故逐次分配的项数至多 $(R+1)^m$。与这些输入界相乘后，额外代价至多 $\exp(CR\log(e+R))$。角因子消耗预留指数带，剩下的逐模绝对和由 $\rho_d$ 的张量界控制。最终对 $d\le R$ 作有限和。这样 $C_R$ 和 $\partial_{\nu(h)}C_R$ 的 $R+2$ 阶以内混合导数均由 $\exp(CRA_R)$ 控制。

具体地，对数角权下，物理因子的代价为 $\exp(C(R+2)^{a'})$，已收入 $\exp(CRA_R)$。在两种更快角权下，物理因子代价为 $\exp(C(R+2)\log(e+R))$，也已收入该界，因为 $A_R$ 至少控制 $\log(e+R)$。取 $A_R$ 的非减上包络即可在 $d\le R$ 中统一使用 $dA_d\le CRA_R$。对 (3) 使用一次 Leibniz 规则，结合 $B$ 的 $R+2$ 阶物理导数界和实 Hilbert 梯度的表示，得到常数 $C$ 与 $R$ 无关的估计
$$
 \|\mathcal D_R\|_{C^{R+1}(h,y;\ell^1)}\le\exp(CRA_R) .
 \tag{6}
$$
这一导数界只用一次固定的角带预算和一次有限次数的物理微分估计。

## 4　从 Taylor 消失到轨道估计

取 $x\in\mathcal C$ 为与 $y$ 同相的最近点。置 $\tau=\operatorname{dist}(y,\mathcal C)+\sqrt{\|h\|_1}$。若 $\tau>0$，写 $y=x+\tau v$、$h=\tau^2 b$，其中 $\|v\|_2,\|b\|_1\le1$。在该管内对 $u\mapsto\mathcal D_R(u^2b,x+uv)$ 作一变量 Taylor。由 (4)，直到 $R$ 阶的导数在零点均消失。曲线只有一、二阶导数，分配 $R+1$ 个导数的组合代价至多为 $\exp(CR\log(e+R))$，由 (6) 吸收。故
$$
 \|\mathcal D_R(h,y)\|_1
 \le e^{CRA_R}\big(\operatorname{dist}(y,\mathcal C)+\sqrt{\|h\|_1}\big)^{R+1} .
 \tag{7}
$$
$\tau=0$ 时由 (4) 直接成立。式 (7) 在完整物理管内适用，包括某些物理坐标为零的点。

沿留在该管内的强轨道，积分 (3) 得到
$$
 \|\mathcal P_R(h,y(t))-\mathcal P_R(h,y(0))\|_1
 \le2|t| e^{CRA_R}
 \sup_{s\text{ 在 }0\text{ 与 }t\text{ 之间}}
       \big(\operatorname{dist}(y(s),\mathcal C)+\sqrt{\|h\|_1}\big)^{R+1} .
$$
系数二允许第二列的时间倍数。用[静态传播](jet-flow.md)的强解逼近，在工作管内可将积分恒等式及其界传给所讨论的温和解。这里用到 $\mathcal P_R$ 和 $\mathcal D_R$ 在底层 Hilbert 拓扑中的连续性。于是[稳定时间](effective-stability.md)可把实际作用量变化分为两部分，一部分来自 (5) 控制的加权修正差，另一部分来自 (7) 控制的累积漂移。
