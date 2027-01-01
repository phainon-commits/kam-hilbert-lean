# 临界谱隙阶与可数个外角

[半阶归约](half-order-reducibility.md)在二次谱下处理一般矩阵。[Toeplitz 例子](toeplitz.md)进一步处理一阶结构。这里改变消去顺序，允许一般的非局部矩阵达到谱隙阶，振荡对角也可以达到同一阶。全换框的角正则性需要相应区分。

## 1　空间谱、扰动和驱动

在 $\mathfrak h=\ell^2(\mathbb N_0;\mathbb C)$ 上取两个实对角算子 $A=\operatorname{diag}(a_j)$、$W=\operatorname{diag}(w_j)$。假设 $a_0\ge0$、$1\le w_j\uparrow\infty$，且存在 $c>0$ 使
$$
 a_i-a_j\ge c(i-j)w_i\qquad(i>j).
 \tag{1}
$$
若 $a_0<0$，可先减去共同常量。记 $\mathfrak h_W=D(W)$，负权空间 $\mathfrak h_{-W}$ 是按 $\|W^{-1}u\|$ 的完备化。$D(A)$ 取图范数 $\|(1+A)u\|$。由 (1)，$w_j/(1+a_j)\to0$。

研究
$$
 \dot u=i(\alpha A+\varepsilon V(\theta,\alpha))u,\quad
 \theta(t)=\theta(0)+t\Omega,\quad \alpha\in[1,2].
 \tag{2}
$$
$\varepsilon$ 实。角空间可为有限环面，也可为可数个圆的乘积。模式群 $\mathcal Z$ 由有限支撑整数列组成。以 $D_\Omega$ 表示沿驱动的导数。给定角权 $L:\mathcal Z\to[0,\infty)$，要求
$$
 \begin{gathered}
 L(0)=0,\quad L(-k)=L(k),\quad L(k+l)\le L(k)+L(l),\\
 L(k)\ge1,\quad 0<|k\cdot\Omega|\le C_\Omega L(k)\quad(k\ne0).
 \end{gathered}
$$
每个 $L\le t$ 只有有限多个模式。定义计数和裸角除数的代价
$$
 M(t)=\#\{k:L(k)\le t\},\quad N(t)=\#\{j:w_j\le t\},\quad
 g(t)=\max_{0<L(k)\le t}\log^+|k\cdot\Omega|^{-1}.
$$
空集的最大值取零。只要求以下 Bruno 积分收敛，
$$
 \int_1^\infty
 \frac{g(t)+\log(1+M(t))+\log(1+N(t))}{t^2}\,dt<\infty .
 \tag{3}
$$
对任意一个非减非负分子项 $b$，在 $[t,2t]$ 上积分即知 $b(t)=o(t)$。对自变量作固定正倍伸缩或加固定正数也保持收敛性。

对 Banach 空间值矩阵用角 Wiener 范数和参数范数
$$
 \begin{aligned}
 |F(\alpha)|_h&=\sum_{k\in\mathcal Z}e^{hL(k)}
                    \|\widehat F_k(\alpha)\|,\\
 \|F\|_{h,S,\gamma}&=\sup_{\alpha\in S}|F(\alpha)|_h+
 \gamma\sup_{\alpha\ne\beta\in S}\frac{|F(\alpha)-F(\beta)|_h}{|\alpha-\beta|}.
 \end{aligned}
$$
差商先固定两个参数再求和。$V$ 由一组相容矩阵元给定，实角为 Hermitian，要求对某个 $h>0$，
$$
 \|V W^{-1}\|_{h,[1,2],1}+\|W^{-1}V\|_{h,[1,2],1}<\infty ,
 \tag{4}
$$
其中 Fourier 系数用 $\mathfrak h$ 有界算子范数。这样 $V$ 同时给出 $\mathfrak h_W\to\mathfrak h$ 与 $\mathfrak h\to\mathfrak h_{-W}$ 的映射。两侧都指向同一矩阵。对角或非对角元都不要求只依赖指标差，也不要求远离对角线时额外衰减。

## 2　临界阶归约定理

在 (1)、(3)、(4) 下，对充分小 $|\varepsilon|$，存在闭集 $S\subset[1,2]$，满足
$$
 |[1,2]\setminus S|\le C|\varepsilon|.
$$
对每个 $\alpha\in S$ 有周期酉矩阵 $T$ 和实对角 $\Lambda$，使原方程的传播子为
$$
 U_\alpha(t,r)=T(\theta_t,\alpha)e^{i(t-r)\Lambda(\alpha)}
            T(\theta_r,\alpha)^*,\qquad
 \lambda_j(\alpha)=\alpha a_j+O(|\varepsilon|w_j).
 \tag{5}
$$
余项关于指标及保留参数一致。$D(\Lambda)=D(A)$。$T,T^{-1}$ 在 $\mathfrak h,\mathfrak h_W,D(A)$ 上一致有界，在实角与允许参数上强连续。$U_\alpha(t,r)$ 在这三个空间上也有与 $t,r$ 无关的界。在 $D(A)$ 中的初值给出全时强解，反之只要轨道在某个时刻有 $\mathfrak h$ 强导数，初值就在 $D(A)$。

换框有分解 $T=B G Z$。$B^{\pm1}, Z^{\pm1}$ 在三种空间上都有正带宽的 Wiener 界，$B-I$ 在原参数范数中为 $O(|\varepsilon|)$，$Z-I$ 在加权参数范数中可预先要求小于任一给定正数。此时 $C$ 和允许的扰动门槛随精度改变。$G$ 是一个实角酉对角相位。它保持所有这些空间的范数，但可能缺少 $\mathfrak h$ 算子范数连续性。一般角权下，Wiener 正带指指数权绝对收敛。$L(k)=\sum b_j|k_j|$ 时还给出相应加权复角带的解析性。

若 $\varepsilon=0$ 直接取全参数区间。非零情形的证明分成[临界阶的精确消去](endpoint-block.md)、[小除数截断迭代](endpoint-kam.md)和[传播及图域](endpoint-flow.md)。

## 3　适用的谱与驱动

**任意固定幂阶。** 取 $a_j=j^{1+s}$、$w_j=(1+j)^s$，$s>0$。因 $i^{1+s}-j^{1+s}\ge(i-j)i^s$，(1) 中可取 $c=2^{-s}$。有限维 Diophantine 驱动配 $L(k)=|k|_1$ 时，(3) 的分子为 $O_s(\log(2+t))$。特别地 $a_j=j^2$ 允许一阶扰动。常数不要求在 $s\to0$ 时一致。

**接近对数的谱隙。** 写 $L_j=\log(e+j)$，取 $w_j=L_j[\log(e+L_j)]^p$，$a_j=j w_j$，$p>1$。单调性给 (1)。当 $t$ 大且 $w_j\le t$，若 $L_j\le\sqrt t$ 则直接有 $L_j\le C t/(\log t)^p$，否则用 $\log(e+L_j)\ge(\log t)/2$ 得到同一估计。因此 $\log(1+N(t))\le C t/(\log t)^p$ 满足 (3)。

**可数个驱动。** 取 $L(k)=\sum b_j|k_j|$，角指标从 $1$ 开始，令 $b_j=\log^2(ej)[\log\log(e^e j)]^p$，$p>1$。由[乘积主控](bruno.md)，$\sum_k1/\mathfrak D(k)<\infty$。于是
$$
 M(t)\le \left(\sum_k1/\mathfrak D(k)\right)
             \max_{L(k)\le t}\mathfrak D(k).
$$
该章对右端最大值的对数估计满足 (3)。若各 $\Omega_j$ 在 $[1,2]$ 独立均匀，对每个非零模固定其余坐标，在一条活动坐标上的坏概率至多为 $2\eta/\mathfrak D(k)$，这里坏窗为 $|k\cdot\Omega|<\eta/\mathfrak D(k)$。求和再让 $\eta\downarrow0$ 得几乎每个驱动都有某个正下界常数。$g$ 满足同一积分，且 $|k\cdot\Omega|\le2L(k)$。定理可在选定这样的一个驱动后，仅沿 $\alpha$ 这一条实参数轴排除共振。
