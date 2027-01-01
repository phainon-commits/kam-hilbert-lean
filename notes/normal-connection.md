# 从法向换框得到物理邻域内的修正

用[拉直引理](physical-flatten.md)的坐标，切向记 $y$，法向记 $u$。写
$$
 H(y)=\alpha A+\varepsilon V(\mathcal F(y)),\qquad
 H_*(\theta)=H(x(\theta)).
$$
本章 $H$ 仅表示法向算子。记 $\mathcal P_W$ 为[联合定理](autonomous-normal.md)的双侧临界阶矩阵空间。对实有界列 $\eta$，以 $\partial_\eta$ 表角方向导数，以 $D_\eta f(y)=Df(y)[i\eta y]$ 表物理旋转导数。下面的常数对 $\|\eta\|_\infty\le1$ 一致，所有修正均对 $\eta$ 实线性。

**修正引理。** 在 $\mathcal C$ 的统一物理邻域存在光滑 Hermitian 矩阵函数 $Q_\eta(y)$，使 $Q_\eta$ 与 $[Q_\eta,H]$ 都光滑取值于 $\mathcal P_W$，且
$$
 \mathcal R_\eta(y)=D_\omega Q_\eta(y)+i[Q_\eta(y),H(y)]-D_\eta H(y),
 \qquad \mathcal R_\eta|_{\mathcal C}=0 .
 \tag{1}
$$
交换子按 $D(A)$ 上的形式理解。例如
$\langle v,[Q,H]u\rangle=\langle Qv,Hu\rangle-\langle Hv,Qu\rangle$。
结论中各固定阶导数界统一。只要求临界谱隙条件，无需假设 $W^2\le C(1+A)$。

只把环面上的修正逐项延拓到邻域，会遇到两个临界阶算子的乘积。下面先在每一点把瞬时算子对角化，再选择延拓所用的坐标。

## 1　换框中最后一个因子的空间衰减

由[临界阶归约](endpoint.md)，环面上的法向框架是 $T=B G Z$，其中 $G=e^{i\Phi}$。先补充一个关于 $Z$ 的估计。取 $E=e^{\kappa W}$，$\kappa>0$ 足够小。在[高空间消去](endpoint-block.md)的最后一步，对每一输入角模留下的块可在两侧各乘 $E$，代价为 $e^{2\kappa C L(k)}$。在联合定理中，另外两侧相位的代价为 $e^{C|\varepsilon| L(k)/\gamma_t}$。先定 $\kappa$ 再缩小 $|\varepsilon|$，总成本仍由固定角带吸收。因此可从
$$
 \|E P_0 E\|_{h_0}\le C|\varepsilon|
$$
启动[有界余项的截断迭代](endpoint-kam.md)。本节只取各允许参数的统一上确界。额外要求初始小性时，可预先放大法向排除尺度的常数。

将该迭代中余项的范数改为 $\|E P_n E\|_{h_n}$。这种范数次乘，因为乘积中间只需插入 $E^{-2}$。取对角、取角截断和同调逐元除法都与两侧权交换。因此原 Schur 界也逐项控制 $\|E X_n E\|_{h_n}$，指数减恒等算子后的级数及共轭差的证明不变。同一可和估计给出某个 $s>0$ 使
$$
 \|E(Z-I)E\|_s+\|E(Z^{-1}-I)E\|_s<\infty .
 \tag{2}
$$
这里没有在迭代中反复花费新的空间指数宽度。每个有限步的 $X_n$ 与原迭代完全一致。

## 2　环面上的导数恒等式

在实角，先定义
$$
 \begin{aligned}
 q_\eta&=-i(\partial_\eta T)T^*\\
 &=-i(\partial_\eta B)B^{-1}+B(\partial_\eta\Phi)B^{-1}
    -iB G(\partial_\eta Z)Z^{-1}G^{-1}B^{-1}.
 \end{aligned}
$$
第一行在 $\mathfrak h_W$ 上逐向量理解。沿 $\eta$ 的角微分只多付 $|k|_1\le L(k)$，缩小正带即可。第二行前两项在 $\mathcal P_W$ 中有正带 Wiener 界，因为 $B$ 及逆有正负一层的界，而 $\Phi W^{-1}$ 在固定带为 $O(|\varepsilon|/\gamma_t)$。第三项也有正带界。事实上，记 $Y=(\partial_\eta Z)Z^{-1}$，由 (2) 有 $\|EYE\|_{s'}<\infty$。在更窄的共同带上，
$$
 GYG^{-1}=(GE^{-1})(EYE)(E^{-1}G^{-1}).
$$
两端因子由指数级数控制。若 $b=\|\Phi W^{-1}\|_{s'}<\kappa/2$，则第 $l$ 次项的范数至多
$b^l\sup_{w\ge1} w^l e^{-\kappa w}/l!\le (b/\kappa)^l$。
故 $q_\eta$ 是正带的 $\mathcal P_W$ 值函数。实角 Hermitian 性由酉性求导得到。这个论证始终允许 $G$ 本身在底层算子范数中不连续。

对参考传播 $u(t)=T(\theta+t\omega)e^{it\Lambda}v$，$v\in D(A)$，有
$$
 \frac{d}{dt}\langle u(t),q_\eta(\theta+t\omega)u(t)\rangle
   =\langle u(t),(\partial_\eta H_*)(\theta+t\omega)u(t)\rangle .
$$
证明与[传播公式的角微分](endpoint-flow.md)相同。将初角改为 $\theta+\tau\eta$，保持 $v$ 固定，先对两强解的内积作时间积分，再取虚部除以 $\tau$ 并令 $\tau\to0$。移角后的解在 $D(A)$ 中逐向量连续，移角差商在底层空间存在，$H_*$ 的角差商在 $\mathcal P_W$ 中收敛，紧时间段上可由一致界控制。因此有限角数的限制可以去掉。

左侧可直接用图域连续与底层空间可微展开。固定时刻的 $u(t)$ 遍及 $D(A)$，极化得
$$
 i[q_\eta,H_*]=\partial_\eta H_*-\partial_\omega q_\eta .
 \tag{3}
$$
特别地，左侧虽按形式定义，却由正带的临界阶矩阵表示。

## 3　把交换子界带到整个邻域

对每个物理点 $y$，只在空间上对角化
$$
 S(y)^* H(y) S(y)=D(y)=\alpha A+d(y).
$$
使用[精确消去](endpoint-block.md)的常角模证明。取 $\omega=0$，掩码保留全部非对角，故一次压缩固定点后余项只有实对角。$\|d W^{-1}\|=O(|\varepsilon|)$。$S,S^{-1}$ 在底层、正负一层和 $D(A)$ 上均有统一界。固定点的右侧是有界线性算子、乘积与收敛指数级数的复合，对未知量的导数范数严格小于一。对方程微分时用 Neumann 级数求逆，逐阶得到关于 $y$ 的统一光滑界。 在 $x(\theta)$ 上也可直接在正带 Wiener 代数内做这个无时间导数的压缩。由逐点唯一性，所得限制就是同一个 $S$。

在环面上令 $M=S^*q_\eta S$、$Y=[M,D]$。$M$ 与 $Y$ 都在 $\mathcal P_W$ 中有正带界，后者由 (3) 及 $S$ 保持共同域得到。除去 $M$ 的对角，记余下部分为 $N$。下面还需 $N$ 在 $\mathfrak h,\mathfrak h_W,\mathfrak h_{-W}$ 上都是有界算子的 Wiener 函数。

令 $\mathscr L$ 为解 $[N,\alpha A]=Y_{\rm off}$ 的零对角逐元逆。[行平方和估计](endpoint-block.md)表明它把 $\mathcal P_W$ 映到上述三层有界类。就在这三层有界类的交中解
$$
 \widetilde N=\mathscr L\big(Y-[\widetilde N,d]\big).
$$
右端关于未知量的 Lipschitz 常数为 $O(|\varepsilon|)$。解的每个非对角元由 $D_i-D_j\ne0$ 唯一确定，故 $\widetilde N=N$。特别有
$$
 \alpha[M,A]=Y-[N,d]\quad\text{在 }\mathcal P_W\text{ 中有正带界}.
$$
这一步不需要对两倍临界阶的乘积作估计。

现在才用[物理延拓](physical-flatten.md)，令
$$
 Q_\eta(y)=S(y)(\mathcal E M)(y)S(y)^* .
$$
因为延拓对各角模使用相同的标量截断，$[\mathcal E M,A]=\mathcal E[M,A]$，可先逐空间矩阵元核对。另一方面，$[\mathcal E M,d(y)]=[\mathcal E N,d(y)]$。因此
$$
 [Q_\eta,H]=S\big(\alpha\mathcal E[M,A]+[\mathcal E N,d(y)]\big)S^* .
$$
右侧光滑取值于 $\mathcal P_W$。在对角坐标中，逐元等式先对有限支撑测试向量成立，再按图范数逼近到整个 $D(A)$。最后用 $S$ 保持图域传回原坐标。$Q_\eta(x(\theta))=q_\eta(\theta)$，故沿裸环面求导并代入 (3) 得 (1)。

由[径向估计](radial-jet.md)的 Banach 值版本，光滑性和环面上的消失进一步给出
$$
 \|\mathcal R_\eta(y)\|_{\mathcal P_W}
       \le C\sum_j\big||y_j|^2/2-c_j\big|.
 \tag{4}
$$
这个界关于有界序列 $\eta$ 一致，将用于同时控制可数个作用量。


**形式化接口。** 在可作乘积微分的代数中，记 $A_0=iH$、$U=(\partial_\eta T)T^{-1}$。换框方程及其混合导数给
$\partial_\omega U+UA_0-A_0U=\partial_\eta A_0$。`KAMFeedback.connection_jet` 验证这条非交换恒等式，`connection_diagonal_gap` 给出有限矩阵的谱差式。对本章的无界算子，(3) 用两条真实轨道的内积证明，因而不假定整个换框的混合算子导数存在。