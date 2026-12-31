# v40 平衡壳的解析换框与精确方程

令 $X=\ell^2(\mathbb N;\mathbb C)^2$，内积对第一参量共轭线性。取 $\theta\in\mathbb T^d=\mathbb R^d/(2\pi\mathbb Z)^d$，$A\in(\mathbb R^d)^*$。定义

$$
\begin{gathered}
M=\|x_0\|^2+\|x_1\|^2,\quad R=\|x_0\|^2-\|x_1\|^2,\quad
D=2\operatorname{Re}\langle x_0,x_1\rangle,\quad I=-2\operatorname{Im}\langle x_0,x_1\rangle,\\
\Sigma_m=\{M=m,\ D=R=I=0\},\qquad
H_0=-\sqrt2 MD+\tfrac{2+\sqrt2}{2}D^2+4\varepsilon f(\theta)MR .
\end{gathered}
$$

在 $H_0$ 中还原四倍缩放后，原能量为

$$
\begin{aligned}
\mathcal H_0&=-A(\Omega)+\mathcal L(\theta,x)+W(M)+H_0/4,\\
W(M)&=\operatorname{pot39}(M,0)+rM^2/4
     =\bigl[(6+\sqrt2)/8+r/4\bigr]M^2 .
\end{aligned}
\tag{1}
$$

由 $\omega_X(u,v)=\operatorname{Re}\langle-iu,v\rangle_X$ 定义 $\lambda_X(x)[v]=\omega_X(x,v)/2$ 和 $\lambda=A(d\theta)+\lambda_X$。软件中的 $\iota_{X_{\mathcal H}}d\lambda=d\mathcal H$ 给出状态速度 $i\nabla_{\mathbb R,x}\mathcal H$、$\dot\theta=\Omega$、$\dot A=d_\theta\mathcal H$。公共项 $\mathcal L=\tfrac12\operatorname{Re}\langle-iL(\theta)x,x\rangle_X$ 里的原生成元 $L$ 已包含 $i$，见后续强流的规范。

写

$$
S_D=\begin{pmatrix}0&1\\1&0\end{pmatrix},\quad
S_R=\begin{pmatrix}1&0\\0&-1\end{pmatrix},\quad
S_I=\begin{pmatrix}0&i\\-i&0\end{pmatrix}.
$$

对 $J=D,R,I$，有 $J(x)=\langle x,S_Jx\rangle_X$ 和 $\nabla_{\mathbb R}J=2S_Jx$。三矩阵满足 $S_DS_R=iS_I,\ S_RS_I=iS_D,\ S_IS_D=iS_R$ 并且互相反对易。对 $x\in\Sigma_m$，$\operatorname{Re}\langle S_Jx,S_Kx\rangle_X=m\,\mathbf 1_{J=K}$，所以 $m>0$ 时三个轴的微分独立。原四倍能量在壳上取零，且在整个角和状态乘积空间的微分是 $dH_0=-\sqrt2\,m\,dD+4m\varepsilon f\,dR$。

## 一步换框和提升的符号

对轴 $J$ 和实角函数 $v$，取四次生成元 $F_J=MJ$ 和运行时间 $\tau=v/(4m)$。由 $X_{F_J}=2i(Jx+MS_Jx)$ 得

$$
T_{J,v}(\theta,x)=e^{2i\tau J(x)}e^{2i\tau M(x)S_J}x .
\tag{2}
$$

两个指数酉且与 $S_J$ 交换，因此保持 $M,J$，逆映射由 $v\mapsto-v$ 给出。壳上 (2) 化为 $U_{J,v}=e^{ivS_J/2}$。它保持壳，因为 Gram 矩阵为 $(m/2)\mathbf1$。完整提升和一形式是

$$
\widetilde T_{J,v}(\theta,A,x)
=(\theta,A+F_J(x)d_\theta\tau,\ T_{J,v}(\theta,x)),\qquad
\widetilde T_{J,v}^{\,*}\lambda=\lambda-d(\tau F_J).
\tag{3}
$$

四次齐次性给出 $\lambda_X(X_{F_J})=-dF_J(x)[x]/2=-2F_J$，故固定流时的 Lie 导数为 $-dF_J$。变量流时额外贡献 $-2F_Jd\tau$，故状态一形式的改变量为 $-\tau dF_J-2F_Jd\tau$。补上作用量改变量 $F_Jd\tau$ 便得到 (3)。壳上 $F_J=0$，所以逐点保持整个 $A$。

用迹零矩阵 $K=\sum_J u_JS_J$ 记录某轮四倍能量的壳微分 $dH=\sum_Ju_JdJ$。拉回能量为 $H\circ T_{J,v}-4F_J\partial_\Omega\tau$。在 $D,R,I$ 与 (2) 的复合中，可把指数的 $M/m$ 置为 1 以计算壳微分。系数差在壳上为零，又乘以壳上为零的轴量。作用量项在壳上的微分是 $-(\partial_\Omega v)dJ$。于是单步更新为

$$
K^{\rm new}=U_{J,v}^{-1}K U_{J,v}
+2iU_{J,v}^{-1}\partial_\Omega U_{J,v}.
\tag{4}
$$

第二项等于 $-(\partial_\Omega v)S_J$。直接对换元 $x=U_{J,v}(\theta)z$ 求导也得到 (4)。有界的物理状态速度为 $iKx/2$，其中 $1/2$ 来自原能量 $H/4$ 与 $\nabla J=2S_Jx$。

## 沿用原质量和有限轮迭代

令 $\mu>0$、$\delta=\sqrt2\mu$，$h,\gamma,\gamma_0>0$。使用 v40 的两种非共振假设

$$
|k\cdot\Omega||k|_1^6\ge3\gamma_0\ (k\ne0),\qquad
|k\cdot\Omega\pm\delta|(|k|_1+1)^6\ge3\gamma\ (k\in\mathbb Z^d).
$$

波形 $f$ 在 $2h$ 带宽的 v40 代价为 $B_f$。令

$$
\begin{gathered}
L(s)=1+\frac{2\cdot720e^s}{3\gamma s^6}+\frac{720}{3\gamma_0s^6},
\quad L=L(h/2),\quad E=16|4\mu\varepsilon|B_f,\\
8192\cdot64(1+\delta)L^2E\le1,\qquad E\le2\delta,\qquad
\rho_n=h+h/2^n,\quad E_n=E/8192^n,\quad g_n=LE/128^n .
\end{gathered}
$$

用 $\|g\|_\rho=\sum_k |\widehat g(k)|e^{\rho|k|_1}$ 表示 Fourier Wiener 范数，正弦代价是它的上界。由原 $\mathrm{Wiener40.original}$、$\mathrm{Chain40.bare\_model}$ 以及链的生成角估计，存在一个固定 $m>0$，
$\sqrt2|m-\mu|\le256(1+\delta)(LE)^2$。
对该同一个 $m$，第 $n$ 轮生成角 $a_n,b_n,c_n$ 在带 $\rho_{n+1}$ 上各有范数上界 $g_n$。真实壳系数为

$$
-\delta e_D+P_n+\kappa_n Q_n,\qquad
\kappa_n=\sum_{j\ge n}\zeta_j,\qquad
\|P_n+\kappa_nQ_n\|_{\rho_n}\le E_n .
\tag{5}
$$

初始 $q_0=4\mu\varepsilon f$，$P_0=(0,q_0,0)$，$Q_0=(1,-q_0/\delta,0)$，$m=\mu(1-\kappa_0/\delta)$，故

$$
(-\sqrt2 m,4m\varepsilon f,0)=-\delta e_D+P_0+\kappa_0Q_0 .
$$

第 $n$ 轮用 $-\delta e_D+P_n+\zeta_n Q_n$ 解 (4) 所对应的小除数方程，附带行 $\kappa_{n+1}Q_n$ 只共轭。因此原无反项方程的真实壳矩阵 $K_n$ 服从 (4)，并由 (5) 一致趋向 $-\delta S_D$。若 $E=0$，则 $m=\mu$，生成角均为零。

## 全角解析极限

从新状态依次绕 $D,R,I$ 轴，所以

$$
U_n=e^{ib_n S_I/2}e^{ia_n S_R/2}e^{ic_n S_D/2},\qquad
\mathscr U_N=U_0\cdots U_{N-1}.
$$

各生成角在闭复带 $|\operatorname{Im}\theta|_\infty\le h$ 的绝对值至多 $g_n$。故 $\|U_n^{\pm1}\|\le e^{3g_n/2}$，且
$\|U_n^{\pm1}-\mathbf1\|\le e^{3g_n/2}-1$。
$\sum g_n<\infty$ 给出矩阵乘积和逆乘积在闭带上的一致收敛。乘积极限 $\mathscr U$ 在开带内全纯，在实角上取值于 $SU(2)$。给定 $0\le s<h$ 和任意多重指标 $\beta$，Cauchy 积分给出

$$
\sup_{|\operatorname{Im}\theta|_\infty\le s}
\|\partial_\theta^\beta(\mathscr U_N-\mathscr U)\|
\le \beta!\left(\tfrac2{h-s}\right)^{|\beta|}
\sup_{|\operatorname{Im}\theta|_\infty\le h}\|\mathscr U_N-\mathscr U\|.
$$

因此每个角的任意阶导数都在固定较窄带上一致收敛。有限轮用 (4) 和乘法法则得到
$K_N=\mathscr U_N^{-1}K_0\mathscr U_N+2i\mathscr U_N^{-1}\partial_\Omega\mathscr U_N$。
传极限得到

$$
\mathscr U^{-1}K_0\mathscr U+
2i\mathscr U^{-1}\partial_\Omega\mathscr U=-\delta S_D,\qquad
K_0=-\sqrt2\,m S_D+4m\varepsilon f S_R .
\tag{6}
$$

式 (6) 由有限换框、真实残余预算及解析估计建立，随后才用于真轨道和流。
