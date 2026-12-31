# 可跟踪质量的全区间渐近式

本节讨论[约化的平衡壳](single-exponential.md)。公共复 Hilbert 空间 $\mathcal H$ 的维数至少为二，使正质量的平衡壳非空。固定 $J=[m_-,m_+]\subset(0,\infty)$，$m_-<m_+$。外频具有无移位的多项式小除数下界，$f$ 为实解析，具有正带宽的 Wiener 范数。整个讨论中，误差是在实角上、按单位质量归一化后的状态范数。目标频隙允许随质量移动。

## 1　两个可用集与结论

给定 $\varepsilon\ne0$，$0<\eta\le1/4$。令 $\mathcal T_\eta$ 为存在一对单位平衡初值、外相位和自由频隙，使实际与自由轨道在每一实时间的距离都不超过 $\eta$ 的质量集合。令 $\mathcal U_\eta$ 为有周期解析 $SU(2)$ 归约、实角上距恒等至多 $\eta$ 且目标为正频隙的质量集合。则
$$
 \mathcal U_\eta\subset\mathcal T_\eta\subset J .
$$
左端提供整个平衡壳上、每个外相位的同精度跟踪。以下的 $B_\eta$ 可以取任一集合在 $J$ 内的补集。

对 $k\cdot\Omega>0$ 写 $m_k=(k\cdot\Omega)/\sqrt2$。令 $\omega_J(m)$ 在区间内部取 $1$，端点取 $1/2$，在其余地方取 $0$，定义
$$
 \mathcal M_J=\sum_{k\cdot\Omega>0}
 \omega_J(m_k)\,m_k\,|\widehat f(k)| .
$$
此级数绝对收敛。每对正负模只出现一次。令
$q_\eta=1-2\eta^2+\eta^4/2$，$p=|\varepsilon|/\eta$。

**定理 3**　在 $p\to0$ 时，
$$
 |B_\eta|=4\sqrt2\,\frac{q_\eta}{\sqrt{1-q_\eta^2}}\,
           \mathcal M_J |\varepsilon|+o(p).
\tag{19}
$$
固定 $\eta$ 得到关于 $|\varepsilon|$ 的线性首项。若 $\eta\to0$，则
$|B_\eta|=2\sqrt2\,\mathcal M_J p+o(p)$。即使 $\mathcal M_J=0$，式中 $o(p)$ 结论依然成立。它没有给出高阶窗口的首个非零项。

以 $f=\cos\theta_1\cos\theta_2$，$\Omega=(1,\sqrt2)$，$J=[1/4,2]$ 为例。两个正频共振质量是 $1\pm1/\sqrt2$，振幅都为 $1/4$，故 $\mathcal M_J=1/2$。要求坐标误差为 $\eta=\sqrt{|\varepsilon|}$ 时有
$$
 |B_\eta|=\sqrt{2|\varepsilon|}+o(\sqrt{|\varepsilon|}).
$$
这个量针对允许变频的平衡壳，与非平衡球面整图的面积口径不同。

两个集合都可测。实际和参考初值共含四支 Hilbert 向量，两套约化运动都只在它们张成的空间内。取 $q=\min(4,\dim_{\mathbb C}\mathcal H)$。这个张成空间可等距嵌入 $\mathbb C^q$，而 $\mathbb C^q$ 也可等距嵌入原空间。这样得到等价的有限维见证。有限维单位平衡初值、外相位、质量和限制到 $[-N,N]$ 的参考频隙构成紧集。对每个有理时刻施加距离至多 $\eta$ 的闭条件，与对全部实时间施加条件等价。投影后再按 $N$ 并起来得到 $\mathcal T_\eta$ 是 $F_\sigma$ 集。对 $\mathcal U_\eta$ 可将正频隙穷尽为 $[1/N,N]$，归约矩阵限制在 $1/N$ 带上 Wiener 范数至多 $N$。每列这样的矩阵可按所有 Fourier 系数抽对角子列，在半带上连同导数一致收敛，原带的范数界由有限部分和传递。方程、酉性和距离界均封闭。于是投影为紧集，再按 $N$ 作并。每个实解析周期矩阵都在某个小带内有有限 Wiener 范数。

## 2　固定截断，在所有窗外只做一次估计

取有限截断 $f_K$，只保留 $|k|_1\le K$ 的模。固定一条初始正带宽，记尾范数为 $t_K\to0$。对 $\widehat f(k)\ne0$ 且 $m_k\in J$ 的每个保留正频模，取相对开窗
$|m-m_k|<L p$，$L\ge1$。其余质量组成一个闭集 $D$。固定 $K,L$ 后，让 $p$ 足够小。外频无整数关系，有限个窗遂两两不交。中心在 $J$ 外的保留模距离 $J$ 有严格正下界，零模由 $m_->0$ 处理。因而所有实际使用的截断移位分母，在 $D$ 上至少为 $\sqrt2 Lp$。

记 $a=L^{-1}+t_K$，$\gamma=p\sqrt a$，取 $K,L$ 足够大使 $a\le1$。以下范数均为 $\sup+\gamma\operatorname{Lip}_D$ 的 Wiener 范数。原频隙 $d(m)=\sqrt2 m$，先求解
$$
 \partial_\Omega g-d(m)e\times g=
 P_K,\qquad P_K=4m\varepsilon f_K e_R .
$$
只使用截断横向模。差商的两个分母在端点均有下界，故
$$
 \|g\|^\gamma\le
 C\frac{|\varepsilon|}{Lp}\Big(1+\frac{\gamma}{Lp}\Big)
 \le C\eta/L .
$$
这里及以下窗外常数 $C$ 可随固定区间、带宽、外频和波形范数变化，独立于 $K,L$。用单指数法 (5) 消掉 $P_K$，另把高频尾直接共轭，得到初始频率仍为 $d(m)$ 的系统及真实误差
$$
 \|R\|^\gamma\le C|\varepsilon|(\eta/L+t_K)
                 \le C|\varepsilon|a,\qquad
 \|R\|^\gamma/\gamma\le C\eta\sqrt a .
$$

接着在整个 $D$ 上同时用[局部共振证明](leading-gap.md)中原系统匹配上界的变频迭代。可将初参数改写成 $b=-\sqrt2 m$，只是固定的线性缩放。单个分母阈值为 $3\gamma 2^{-n}(1+|k|_1)^{-\tau}$，$\tau>d$。迭代误差记为 $r_n$，以固定 $C_0,D_0$ 取 $b_n^*=(C_0D_0^n/\gamma)r_n$，则 $b_{n+1}^*\le3D_0(b_n^*)^2$。起始量为 $O(\eta\sqrt a)$，故每一历史频率修正的 Lipschitz 常数总和不超过 $C\eta\sqrt a$，保持正常频率割线斜率绝对值至少为 $1/2$。在整个闭参数集上每个新坏窗的直径至多 $12\gamma2^{-n}(1+|k|_1)^{-\tau}$，求和后失去的质量长度至多 $C\gamma$。这里用的是两端点的直接比较，**不需要乘以旧窗数目**。换框总距离至多 $C\eta(1/L+\sqrt a)$，可严格小于 $\eta$。极限物理频隙仍为正。

## 3　先收小窗口，再增加截断

固定一个中心 $m_k$，记 $a_k=|\widehat f(k)|$。在窗内作[局部最优旋转](leading-gap.md)。令 $\lambda=(m_k-m)/(2\sqrt2 m\varepsilon)$，则
$$
 |m-m_k|<Lp\quad\Longleftrightarrow\quad
 |\eta\lambda|<L/(2\sqrt2 m).
$$
最优阈值为 $\lambda_\eta=a_kq_\eta/\sqrt{1-q_\eta^2}$。$\eta\lambda_\eta$ 在 $0<\eta\le1/4$ 上有界，其在零处的极限是 $a_k/2$。所以可统一选 $L$ 使窗口包含两边阈值并留有余量。因 $m_-\le m\le m_+$，物理窗口夹在两个固定的 $|\eta\lambda|$ 窗之间，二者均严格包含阈值。局部上下界给出同一首项。中心为端点时只保留一侧，由 $m=m_k/(1+2\sqrt2\varepsilon\lambda)$ 的导数在两侧绝对值同阶同系数，贡献减半。

对固定正 $\eta$ 或 $\eta\to0$，先让 $p\to0$。有限个局部首项可直接相加。下界对 $\mathcal T_\eta$ 的补集成立，上界由 $\mathcal U_\eta$ 的实际解析构造给出。若 $\eta$ 沿某列趋于介于 $0$ 与 $1/4$ 间的正值，可用这点两侧的固定精度夹逼和系数连续性，或直接在两侧固定外片用同一余量。端点 $1/4$ 也可用后者。由子列判别这覆盖任意 $p\to0$ 的取法。

最后把误差除以 $p$。窗外至多贡献 $C\sqrt{1/L+t_K}$，未列出的预期首项至多贡献 $C\sum_{|k|_1>K}|\widehat f(k)|$。先取上述极限，再让 $K,L\to\infty$，两者均消失，故得 (19)。这里不要求高模局部共振定理的常数对 $a_k\to0$ 一致。先固定截断再取极限正是为了解决这一点。

## 4　跨窗口的参数正则性

[频隙差商](frequency.md)给出近恒等解析归约上目标频隙的唯一性和全局双 Lipschitz 性。若要求目标频隙还有给定指数的移位非共振下界，可按那一节再去掉 $O(\gamma_{\rm out})$ 质量，取 $\gamma_{\rm out}=o(p)$。这不改变 (19)。下面给出对应换框的全局拼接。每个固定的小扰动可选紧的好质量集，渐近损失保持 (19)。例如对 $K,L$ 和局部余量逐级选定见证，再对足够小的 $p$ 取下一层。也可用 $\mathcal U_\eta$ 的紧穷尽在每个 $p$ 额外损失至多 $p^2$。因非共振条件闭且频隙连续，交集仍紧。每个固定 $p$ 因此可以在所取好集上要求统一的带宽 $s>0$ 和矩阵 Wiener 界 $M<\infty$。数值允许依赖 $p$。

在 $S_D$ 本征基中，以右乘常数对角 $SU(2)$ 使 $a_i=\langle(V_i)_{++}\rangle$ 正实。这种规范不会改变归约方程，且 $a_i\ge1-\eta^2/2$。对两个质量点，令 $H=V_1^*V_2$，$B_j=A(-\delta_j e)$。星号以实角共轭反射延拓。则
$$
 LH-[B_1,H]=H(B_1-B_2)+(m_2-m_1)V_1^* A(-\sqrt2e+4\varepsilon f e_R)V_2 .
$$
右端的 $s$ 带范数至多为 $C(M)|m_2-m_1|$。设 $\Pi_0 H$ 是对角常项，利用点 $1$ 的移位下界和无移位外频界，对其余模逐个求逆。这给出
$$
 \|H-\Pi_0 H\|_{s/2}\le C(s,M,\gamma_{\rm out})|m_2-m_1|=:\xi .
$$
因 $SU(2)$ 结构，$\Pi_0 H=\operatorname{diag}(u,\bar u)$，$|u|\le1$。取 $V_2=V_1 H$ 的正对角元平均，得 $|a_2-a_1u|\le \xi$。又由实角酉性，$1-|u|\le \xi$。若 $\xi<1/4$，则 $\Re u>0$ 且 $|\Im u|\le2\xi$，故 $|1-u|\le5\xi$。否则平凡地 $|1-u|\le8\xi$。这就补上了中央化子方向，得到规范化 $V$ 在整个紧好集上取值于较窄带的 Lipschitz 性。同一质量给出唯一的规范化矩阵。实角上的原始阈值是对存在某个规范的换框而言，任意重新定相后未必保留原阈值。取上述正平均规范至少有 $O(\eta)$ 的实角距离界，因为常对角相位角由原平均值的虚部 $O(\eta)$ 控制。所有这些界都没有声称当 $\varepsilon\to0$ 时存在统一的参数 Lipschitz 常数。

