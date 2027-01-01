# 如何只改变一个实波形

下面将构造一个固定波形，使许多不同质量的相对算子都没有本征向量。难点是原模型只允许改变 $m$ 和实波形 $f$。本章先证明，在固定非零 $x$ 时，一般小矩阵变动可以通过解析旋转放回这个模型。所有解析带损失都可事先指定得任意小。

## 1　局部实现引理

固定 $x\ne0$、$m_0>0$。设 $f_0$ 在角 Wiener 带 $h$ 内，给定 $0<h'<h$。取解析系数向量 $(D,R,I)$，实角取实值，且在带 $h$ 上满足
$$
 \left\|(D,R,I)-(-\sqrt2\,m_0,\,4xm_0 f_0,\,0)\right\|_h<\eta .
$$
这里 $D,R,I$ 表示系数的三个分量。令 $B=A(D,R,I)$。当 $\eta$ 足够小时，存在 $m>0$、实解析 $f$ 和周期解析矩阵 $G$，使
$$
\begin{gathered}
 (LG)G^{-1}+G B G^{-1}=A(-\sqrt2\,m e_D+4xm f e_R),\\
 |m-m_0|+\|f-f_0\|_{h'}+\|G-I_2\|_{h'}\le C\eta .
\end{gathered}
 \tag{1}
$$
$G$ 在实角取值于 $SU(2)$。常数可依赖 $x,m_0,h,h',f_0$。特别地，若 $\widetilde V$ 是输入系数的框架，$G\widetilde V$ 就是新物理方程到同一目标的框架。

## 2　将三分量条件化成一个标量方程

取 $G=\exp(\phi A(e_R))\exp(\psi A(e_D))$。第一步绕 $D$ 轴旋转后系数为
$$
 D+L\psi,\qquad R_* = R\cos\psi+I\sin\psi,\qquad
 I_*=I\cos\psi-R\sin\psi.
$$
记 $a_0=\sqrt2 m_0$，以正数 $a$ 作为待调常量。要求
$$
 L\psi=F(\theta,\psi,a):=-D-\sqrt{a^2-I_*^2}.
 \tag{2}
$$
平方根在 $(I_*,a)=(0,a_0)$ 附近按正支展开。若已解出小 $\psi$ 及近于 $a_0$ 的 $a$，令
$$
 d=\sqrt{a^2-I_*^2},\qquad
 \phi=\arctan(I_*/d),\qquad
 m=a/\sqrt2,\qquad f=(R_*+L\phi)/(4xm).
$$
第二步绕 $R$ 轴使 $(-d,I_*)$ 变成 $(-a,0)$。其导数只贡献 $R$ 方向的 $L\phi$。这样就得到 (1) 的等式。还需在留有正角带余量的条件下解出 (2)。

## 3　标量线性步和实平均

把 $h-h'$ 的一半用于解 (2)。在 $|\psi|_s+|a-a_0|$ 的固定小球内，$F$ 的前两阶导数在带 $s\le h$ 上一致有界。这里 $|\psi|_s$ 指 Wiener 范数。其理由是 $a$ 有正下界，$\|I_*/a\|_s<1/2$，故二项级数及导数绝对收敛。

令 $r=F_\psi$，$b=F_a=-a/\sqrt{a^2-I_*^2}$，$E=F-L\psi$。牛顿方程为
$$
 (L-r)\Delta\psi=b\Delta a+E.
$$
取均值为零的 $q$，解 $Lq=r-\langle r\rangle$，置 $\Delta\psi=e^q v$。则
$$
 (L-\langle r\rangle)v=e^{-q}(b\Delta a+E),\qquad
 \Delta a=-\frac{\langle e^{-q}E\rangle}{\langle e^{-q}b\rangle}.
$$
因为实角上 $q$ 实，$b\le-1$，分母的模至少为 $\langle e^{-q}\rangle>0$，且 $|\Delta a|\le\|E\|_s$。这一选择使右端均值为零。可令 $v$ 均值为零，非零模除以 $ik\cdot\Omega-\langle r\rangle$，其模至少为 $|k\cdot\Omega|$。这里无需 $\langle r\rangle$ 离零。只规定本次 $v$ 的均值，无须给累计 $\psi$ 规定均值。

## 4　允许任意预定带损失

给本步两次带损失，各为 $0<\sigma\le1$。由外频下界，$\|q\|_{s-\sigma}\le C/\sigma$。两个指数乘子的代价各至多 $e^{C/\sigma}$，第二次求逆的代价为 $C/\sigma$。放大常数得
$$
 \|\Delta\psi\|_{s-2\sigma}+|\Delta a|\le e^{C/\sigma}\|E\|_s,\qquad
 \|E_{\rm new}\|_{s-2\sigma}\le e^{C'/\sigma}\|E\|_s^2 .
$$
第二式只展开 $F$，因为 $L\psi$ 是线性的。迭代从 $(0,a_0)$ 出发，$\|E_0\|_h\le C_0\eta$。取 $\sigma_j=\sigma_*/(j+1)^2$，使 $2\sum_j\sigma_j<(h-h')/2$。把单步常数统一写成 $e^{B_j}$，$B_j=C_1(j+1)^2$。令 $S=\sum_j 2^{-j-1} B_j<\infty$。只要行进线段留在小球中，反复代入得
$$
 \|E_j\|_{s_j}\le(e^S C_0\eta)^{2^j}.
$$
当 $\eta$ 充分小时，$\sum_j e^{B_j}(e^S C_0\eta)^{2^j}\le C_2\eta$。在使用二阶余项之前，先用第一式估本次修正，故所有线段留在小球中。这样得到极限 $\psi,a$。在任一略窄带上传递 $L$，即得 (2)。

还剩一半角带余量，足以控制 $L\phi$ 在带 $h'$ 上的范数。$\psi,\phi,a-a_0$ 和 $R_*-4xm_0 f_0$ 的范数均为 $O(\eta)$，于是 (1) 的估计成立。固定 $x$ 后，此实现引理不保留波形的特定 Fourier 支撑或半周对称性。
