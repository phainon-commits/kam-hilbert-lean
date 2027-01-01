# 同一频隙下有多少个质量壳

[双频折点](critical.md)在一条实参数曲线上数出了两个质量。现在允许任意周期解析换框，仍固定同一个原方程、扰动强度和目标相对频隙。这个集合可以大得多。下文先给出一族显式的频隙，再解释怎样把它们都标成 $1/2$。

## 1　频隙的两种读法

写 $\Omega=(1,\sqrt2)$、$L=\partial_\Omega$、$\delta=1/2$、$e=e_D$。设 $x$ 是固定的有符号实扰动，$f$ 为实解析波形，记

$$
 C_x=-\sqrt2 e+4x f e_R,\qquad B_x(m)=A(m C_x),\qquad A_\lambda=A(-\lambda e).
$$

剥去公共空间运动与各壳自己的标量相位后，平衡壳上的方程为 $\dot y=B_x(m)y$。若 $LV=B_x(m)V-VA_\lambda$，则 $V$ 在时刻 $t$ 把两个 Hadamard 通道中相位速度为 $-\lambda/2,\lambda/2$ 的运动带回原方程。先规定 $V$ 周期、实角上取值于 $SU(2)$，再区分是否要求靠近恒等。

对 $k\in\mathbb Z^2$，令
$$
 R_k(\theta)=\exp[-i(k\cdot\theta)S_D],\qquad
 \lambda=\delta+2 k\cdot\Omega.
$$
则 $LR_k=A_\lambda R_k-R_kA_\delta$。因此 $VR_k$ 将**同一个物理壳**的频隙标成 $\delta$。这是全时解析共轭。若 $k\ne0$，$R_k$ 在某些角上等于负单位矩阵，不保持小距离要求。这里的绕行指两个本征行各自沿圆群转过相反的整数圈数，无须给 $SU(2)$ 自身指定绕数。

对于经过给定初值的紧环面，令 $\chi_k(q)$ 是外角 $q$ 上的第 $k$ 个特征标，$b$ 是该初值的外角。用下列同胚预合成原来的嵌入。

$$
 (q,p_+,p_-)\longmapsto
 \big(q,p_+\chi_k(b)/\chi_k(q),p_-\chi_k(q)/\chi_k(b)\big).
$$

它固定 $(b,1,1)$，逆映射由 $-k$ 给出。在外角速度 $\Omega$ 下，两条附加相位分别增加 $-k\cdot\Omega$ 和 $k\cdot\Omega$。所以原来以 $\lambda$ 标注的运动变为以 $\delta$ 标注的运动。闭嵌入、紧性、环面像集和经过给定点的性质全部保留。频隙重标没有改变物理质量。下文中质量不同来自先构造不同的近恒等归约。

## 2　一列共用小除数常数的标签

令 $v=17-12\sqrt2$。它在 $(0,1/4)$ 内，共轭数为 $v^{-1}$。取
$$
 \lambda_n=\frac12+2v^{n+1},\qquad n=0,1,\ldots .
$$
于是 $\lambda_n$ 两两不同，属于 $[1/2,1]$，且趋于 $1/2$。因 $v^{n+1}$ 在 $\mathbb Z[\sqrt2]$ 内，存在 $k_n$ 使 $\lambda_n=1/2+2k_n\cdot\Omega$。

对 $j=(a,b)\in\mathbb Z^2$ 写 $N=1+|a|+|b|$、$z=a+b\sqrt2$。若 $y\in\frac12+\mathbb Z[\sqrt2]$，则 $(z-y)(\bar z-\bar y)$ 是一个奇整数除以四，绝对值至少 $1/4$。此处横线仅表示代数共轭。取 $y=1/2$ 得 $|z-1/2|\ge1/(8N)$。令 $d_n=2v^{n+1}$。分两种情况。

- 若 $d_n N\le1/16$，三角不等式给 $|z-\lambda_n|\ge1/(16N)$。
- 若 $d_n N>1/16$，则 $\bar d_n=4/d_n<64N$，故 $|\bar z-\bar\lambda_n|\le66N$。再用一次奇整数下界。

将 $j$ 换为 $-j$，得到包含零模的统一界
$$
 |j\cdot\Omega\pm\lambda_n|\ge\frac1{264 N}.
$$
这蕴含第 1 部所用的移位条件，指数为 $6$，$\gamma=1/1000$。无移位条件仍可取 $\gamma_0=1/6$。关键是这些常数与 $n$ 无关。

## 3　一个共同的扰动区间

**定理**　设 $h>0$、$\|f\|_{2h}\le B$。这里的波形采用第 1 部的实 Fourier Wiener 约定。令 $L_*$ 为该部的 $L(h/2)$，常数取 $\gamma=1/1000,\ \gamma_0=1/6$。若

$$
 |x|\le \frac1{67\,108\,864\,L_*^2(1+B)},
$$

则存在单射 $n\mapsto m_n\in(0,\infty)$。对每个 $n$，在质量 $m_n$ 上有原方程的全时间归约。平衡壳上的每个初值都落在一个紧不变环面上，环面上的实际约化运动共轭于外频 $\Omega$ 和通道速度 $\mp1/4$ 的共同转动。这个断言包括非零扰动。对 $f=\cos\theta_1\cos\theta_2$ 可取 $B=e^{4h}$。

取 $\mu_n=\lambda_n/\sqrt2$、$E_n=16|4\mu_n x|B$。因 $\mu_n\le1$ 和 $L_*\ge1$，有
$$
 2^{20}L_*^2 E_n\le1,\qquad E_n\le2\lambda_n,\qquad L_* E_n\le1/1024.
$$
前两式满足[$\lambda_n$ 处的原方程小性条件](01-matrix-reduction.md)。分别应用全时间定理，得到质量 $m_n$ 和换框。由第 1 节的同胚，每个环面的目标值都可标成 $1/2$。

还须排除不同指标选择了相同质量。固定任一所得的质量 $m$，用 $U_b$ 表示外角 $b$ 上将实际状态带回常系数状态的映射。令 $H$ 为通道 Hadamard 矩阵。几何级数预算给出
$$
 \|U_b y-y\|\le\frac{\sqrt m}{16},\qquad
 \|(H U_b y)_+-(H y)_+\|\le\frac{\sqrt m}{8}.
$$
这里使用两支范数的最大值。具体说，三种 Hamilton 流的时间参数绝对值之和至多为 $3(4m)^{-1}\cdot2 L_* E_n$。每个时间参数为 $a$ 的因子移动量至多 $16|a|m^{3/2}$，各步总质量不变。故总移动量至多 $24 L_* E_n\sqrt m$，且 $H$ 的最大值范数不超过 $\sqrt2$。这个证明不需要在整条轨道上比较两个高阶余项。

沿真实约化轨道 $y(t)$，起点和终点的上述误差相加，得到
$$
 \|(Hy(t))_+-e^{-i\lambda_n t/2}(Hy(0))_+\|\le \frac{\sqrt m}{4}
 \qquad(t\in\mathbb R).
$$
若两种标签对应同一质量，则原方程的唯一性给同一条轨道。取 $t=2\pi/(\lambda_n-\lambda_j)$。此时两个预测值相反，距离为 $2\sqrt{m/2}$，而两项误差总和至多 $\sqrt m/2$，矛盾。这里用到了平衡壳保证每个 Hadamard 分量的质量等于 $m/2$。

## 4　形式化范围

[统一小除数](../src/WindingLabels.lean)、[真实轨道的相位比较](../src/WindingNear.lean)、[环面角变换](../src/WindingTorus.lean)在[无穷族定理](../src/WindingFamily.lean)中合并。`Wiener40.winding_family` 采用宽度、Wiener 波形和上式的小性条件，`double40_winding` 给出指定双频波形的实例。每个指标的 `Return41` 保留原标签下的流与空间演化结论，`WoundTori41` 在同一个链上保留经过给定点、闭嵌入、紧性和重标后的全时间转动。固定目标的断言涉及相对通道与外角，各质量壳的公共标量相位速度可以不同。

这个小性区间没有覆盖 $x=0.30$。该数值下的无穷多解由后文的局部解析论证给出。限定在第 28 章的曲线上恰有两个交点。放开换框的绕行数后，[正轴上的结论](global-mass.md)进一步给出可数稠密性。
