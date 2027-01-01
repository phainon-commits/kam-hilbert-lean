# 切向与法向同时含无界谱

现在允许切向裸频率也像 $j^2$ 一样增长。作用量的衰减仍取多项式，角权可以只按对数的幂增长。直接用角代价控制时间频率一般会失败。例如 $k=e_j$ 时，$j^2$ 可远大于 $b_j$。下面把已知的自由旋转本身纳入分析，保留相互抵消的高频组合。

## 1　假设与结论

在切向实化复 Hilbert 空间 $\mathcal X$ 上令
$$
 D_0=\operatorname{diag}(\lambda_j^0),\quad
 |\lambda_j^0|\le C j^m,\quad m\ge0,\qquad U(t)=e^{itD_0}.
$$
取整数 $A_t\ge8$ 且 $A_t>2m+1$，$a_j^t=j^{-A_t}$。在强域上写
$$
 \begin{aligned}
 \mathscr H(z,u)&=\tfrac12\langle z,D_0 z\rangle+P_0(z)
             +\tfrac12\langle u,(\alpha A+\varepsilon V(z))u\rangle,\\
 P_0(z)&=\tfrac12\sum_j I_j^2+\varepsilon P(z),\qquad I_j=|z_j|^2/2 .
 \end{aligned}
 \tag{1}
$$
切向扰动满足[振子定理](bruno.md)的物理及净角条件，角权 $b$ 满足[重排非共振窗](rank-windows.md)的积分 (1)。记 $L(k)=\sum b_j|k_j|$。法向 $A,W$、$V$ 与 $\alpha$ 满足[联合定理](autonomous-normal.md)的条件，包括原来的 $L$ 净角预算。这里用重排窗代替原乘积窗。法向仍可达到临界谱隙阶。

另取如下物理条件。对覆盖切向实工作集的旋转不变开邻域，在实时间零附近，两个映射
$$
 (t,z)\longmapsto P(U(t)z),\qquad (t,z)\longmapsto V(U(t)z)
 \tag{2}
$$
联合实解析。算子值取 $\mathcal P_W$ 范数。只需在工作集附近有统一复化半径和界。实工作集可取为紧集，其坐标模长均由 $C j^{-A_t/2}$ 控制，且允许全部相位。对任意实时间再用群律及 $U(t)$ 等距性平移即可。这里不要求 $U(t)$ 本身能在整个 Hilbert 空间上延拓到复时间。$P_0$ 中的扭转项保持不变，自动满足 (2)。

**双无界谱定理。** 在以上假设及充分小的 $|\varepsilon|$ 下，[联合定理](autonomous-normal.md)仍成立。每个保留切向图在 $D(D_0)$ 中给出全时强轨道，法向换框与传播保留 $D(A)$。固定任意实际初相，在零法向截面上，实际作用量与 $\alpha$ 的联合补概率至多 $C\sqrt{|\varepsilon|}$。每个好切向参数上，法向排除长度至多 $C|\varepsilon|$。

还有非零法向初值的结论。设 $1/2\le\sigma\le1$，$w_l\le C(1+a_l)^\sigma$。可取任意 $u_0\in D((1+A)^\sigma)$，切向初值只需属于 $\mathcal X$。在第 66 章同一小性量和同一时间阶内，原稳定估计仍成立，解按[旋转解](rotating-flow.md)理解。特别是双二次谱可取 $\sigma=1/2$，不需法向强域初值。[旋转流](rotating-flow.md)和[能量解](energy-solutions.md)分别给出解的定义与唯一性范围。[物理展平](rotating-chart.md)和[能量稳定](energy-stability.md)给出统一估计。

## 2　从物理时间解析性得到增强角权

切向部分已由[截断定理](truncation.md)及重排窗给出。以下固定 $\varepsilon\ne0$，取 $\gamma_t=K_t\sqrt{|\varepsilon|}$。写
$$
 \omega(\xi)=\lambda^0+\beta(\xi),\qquad
 \beta_j(\xi)=j^{-A_t}(1+\xi_j),\qquad
 L'(k)=L(k)+|k\cdot\lambda^0|.
$$
$L'$ 对称、次可加、具有有限次水平集，并且 $|k\cdot\omega|\le2L'$。这里用的是频率组合的绝对值，允许相反方向的高频贡献精确抵消。

令 $F_\xi(\theta)=V(z_\xi(\theta))$。按照[联合定理](autonomous-normal.md)第 2 节的单项代入，已知它在角权 $L$ 下具有某个正带宽 $h$ 的 Wiener 界，包含 $\gamma_t$ 倍参数差商。以下用 $\|\,\cdot\,\|_*$ 记单个矩阵系数的参数上确界加 $\gamma_t\operatorname{Lip}_{d_t}$，距离 $d_t(\xi,\xi')=\sup j^{-2}|\xi_j-\xi'_j|$，矩阵取 $\mathcal P_W$ 范数。因而
$$
 \|\widehat F_k\|_*\le C e^{-h L(k)}.
 \tag{3}
$$
另一方面，对每个实角，$z_\xi(\theta)$ 在物理 Hilbert 空间也满足统一的加权参数界。各坐标的模长和加权差商由 $C j^{-A_t/2}(1+j^2)$ 控制，平方和有限。

对实 $t$ 置 $X(t)=U(-t) z_\xi(\theta+t\omega(\xi))$。由切向强方程，$X$ 满足
$$
 \dot X=i\nabla_X [P_0(U(t)X)],\qquad X(0)=z_\xi(\theta).
$$
这里先取实梯度，再在实化 Hilbert 空间的复化中延拓向量场。由 (2) 得到统一小复时间盘上的解析解。在较小的复化管中取场与一阶导数上界，把盘半径缩到积分映射留在管内且收缩，便同时得到解及其对初值的一致 Lipschitz 界。对不在同一局部球内的两初值，利用统一函数界和正的分离距离即可。

代回 (2) 中的 $V$，在复时间盘内得到 $F_\xi(\theta+t\omega)$ 的解析延拓和统一加权差商界。对初角积分，先在实时间再由解析唯一性，得
$$
 \left\|e^{it k\cdot\omega}\widehat F_k\right\|_*\le C
 \qquad (|t|\le\tau).
$$
记 $a=\operatorname{sgn}(k\cdot\lambda^0)$，取 $t=-i\tau a$。分离 $\beta$ 的因子，利用 $|k\cdot\beta|\le2 L(k)$ 和 $|k\cdot(\beta(\xi)-\beta(\xi'))|\le L(k)d_t(\xi,\xi')$，得到
$$
 \|\widehat F_k\|_*
 \le C(1+\tau L(k))\exp(2\tau L(k)-\tau |k\cdot\lambda^0|).
 \tag{4}
$$
取 $\tau<h/8$。将 (3)、(4) 取几何平均，吸收一次多项式因子后，存在 $\rho>0$ 使 $\|\widehat F_k\|_*\le C e^{-2\rho L'(k)}$。由熵积分，$\log M(t)=o(t)$，逐整数壳求和即得 $\sum_k e^{-\rho L'(k)}<\infty$。因而 $F$ 在增强角权上仍具有正带 Wiener 界及所需联合参数界。这一步允许原空间的 $U(t)$ 对任何非实时间都缺少双向有界延拓。

## 3　法向迭代及物理图

把法向迭代中的角代价换为 $L'$。其计数至多为 $M$，且 $\{L'\le t\}\subseteq\{L\le t\}$。在这个模式集上，$\log\mathfrak D_*(k)$ 的上界仍受[重排窗](rank-windows.md)的分子控制。对参数差商仍用
$|k\cdot(\omega(\xi)-\omega(\xi'))|\le L(k)d_t(\xi,\xi')$。因此联合定理第 3、4 节的两种参数距离、固定高空间掩码、相位代价及截断日程都可原样使用。固定 $\xi$ 上谱差的 $\alpha$ 割线保持横截，坏长度仍为 $O(|\varepsilon|)$。整个联合好集紧，全部真实初值结论由同一角反解和条件概率给出。

切向图仍用原角权。由于 $\omega$ 现在可能无界，要对法向修正使用 $\partial_\omega$ 时，由 $|k\cdot\omega|\le2L'$ 花费少量增强角带即可。对于物理空间的延拓，$L'$ 的正带也必然是 $L$ 的正带。[旋转后的展平](rotating-chart.md)及[能量稳定](energy-stability.md)将处理离开图后的情况。$\varepsilon=0$ 时两组振子直接解耦，取未变形的环面和恒等法向框架。

