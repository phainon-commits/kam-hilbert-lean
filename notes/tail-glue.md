# 尾段的径差与物理空间中的延续

沿用[前段控制](tail-front.md)的全部截点及假设。令 $P_0$ 限制到 $j\ge N_0$，$v=P_0 x$。本章仍用 $w_j=j^s$ 表示范数的权，用 $y=W(v)$ 表示[尾部正规形](tail-normal.md)的振子。记
$$
 Y(\varphi)=W(P_0 X(\varphi)).
$$
以下先选各个固定阶数，再令 $\delta$ 趋于零。

## 1　逐点与总量的漂移

由第 133 章式 (3)、(5)、(6)，$v$ 与 $P_0X$ 的带权范数均至多为 $\delta^{1/16-o(1)}$，对任何固定 $M$ 都落在 $W$ 的内部工作球中。此处 $N_2^{C_M}=\delta^{-o(1)}$。所以 $W-\mathrm{id}$ 在该尾球内的带权 Lipschitz 常数为 $o_D(1)$，$y$ 也有同一大小的上界。在真图上由第 130 章式 (2) 沿径向积分，有
$$
 |Y_j(\varphi)-X_j(\varphi)|
       \le o(1)\sum_{l\ge N_0} e^{-c|j-l|}r_l
       \le o(1)r_j .
 \tag{1}
$$

给定任意 $K>0$，取 $M$ 充分大。第 130 章式 (3)、(4) 在 $j\ge N_1$ 上给出
$$
 \begin{aligned}
 \|(e_j)_{j\ge N_1}\|_w
 &\le \delta^{M/16-o(1)}
     +\delta^{-o(1)} e^{-cN_0^\kappa}\\
 &\quad+C_{M,s} N_1^s e^{-c'(N_1-N_0)}
 \le\delta^K .
 \end{aligned}
 \tag{2}
$$
例如取 $M>16(K+1)$。无论 $\kappa=1/(4(M+2))$ 多小，$N_0^\kappa$ 对固定 $M$ 仍增长得比 $U$ 快。短程保留多项式的净角矩为零，因此
$$
 \begin{aligned}
 |\dot J_j(y)|&\le\delta^K\qquad (N_1\le j\le N_2),\\
 \left|\frac{d}{dt}\sum_{j>N_2} w_j^2 J_j(y)\right|
                       &\le\delta^K .
 \end{aligned}
 \tag{3}
$$
以上同时适用于任意真图轨道，且在真图上不需要限制观察时间。

## 2　从真轨道到整张图

对 $N_1\le j\le N_2$，取
$$
 F_j(\theta)=J_j(Y(\theta+u(\theta))).
$$
我们需要 $\operatorname{osc} F_j=\sup_{\theta,\theta'}|F_j(\theta)-F_j(\theta')|$ 的上界。不能把 (3) 直接积分到任意远的回归时刻。

有一个与 $M$ 无关的固定 $s_1>0$，使
$$
 \sum_k |(F_j)_k|e^{s_1\lambda(k;\{j\})}
               \le\delta^{-o(1)} .
 \tag{4}
$$
先在原图的每一个输入 $l\ge N_0$ 上估计 $X_l(\theta+u)$。标记 $l$ 后的 Fourier 绝对和至多为 $C r_l e^{s_1\sigma_l}$。这由第 131 章式 (1) 在 $p=0$ 时的平方根及指数展开得到，基本角字符只额外花费 $e^{s_1\sigma_l}$。若 $s_1<1$，右侧在该尾段上小于 $\delta^{1/32}$。它比 $W$ 的工作半径还小。

代入带输出的 $W$ 系数，各输入的标记支撑与该系数的区间相交，得到第 130 章第 3 节的复合估计。最后相乘的两份 $Y_j$ 又有共同标记 $j$。第 130 章保留了独立于 $M$ 的空间指数，故可以在选择 $M$ 以前固定 $s_1$，得到 (4)。

由 (3)，$\|\Omega\cdot\partial_\theta F_j\|_{\rm sup}\le\delta^K$。缩带后逐模微分和 Haar 积分合法，见[标记计数](pure-count.md)的正向频率界。于是每个 $k\ne0$ 有
$$
 |(F_j)_k|\le \delta^K/|k\cdot\Omega|.
$$
对 $\lambda(k;\{j\})\le A_0 U$ 的非零模，其最小活动位置 $l$ 有 $\sigma_l\le A_0 U$。由第 115 章式 (4) 及计数，
$$
 |k\cdot\Omega|^{-1}\le C D(k)e^{8 A_0 U}
          \le\delta^{-8 A_0-o(1)},\qquad
 \#\{k:\lambda(k)\le A_0 U\}=\delta^{-o(1)} .
$$
这里 $A_0$ 是固定常数，$C$ 可依赖固定的 $\eta,\gamma$。其余模式直接用 (4)。常数模相消，故
$$
 \operatorname{osc} F_j
 \le 2\delta^{K-8 A_0-o(1)}
                +2\delta^{s_1 A_0-o(1)}\le\delta^6 .
 \tag{5}
$$
可依次取 $s_1 A_0>8$，$K>8 A_0+L+10$，最后选 $M$。该次序也满足前段对 $M$ 的要求。

## 3　返回复振子

对每个时刻取 $\varphi(t)=\arg x(t)$，以 $Y(t)$ 记 $Y(\varphi(t))$。由 (3) 积分以及 (5)，在 $N_1\le j\le N_2$，
$$
 \big||y_j(t)|-|y_j(0)|\big|
       +\big||Y_j(t)|-|Y_j(0)|\big|\le C\delta^3 .
$$
这里用了非负数的差平方至多为平方差的绝对值，因而无须除以小半径。该段 $w_j$ 的平方和至多为 $\delta^{-o(1)}$，故这部分变化在带权范数下是 $o(\delta)$。初时由第 133 章式 (3) 的同向比较点估计及 $W$ 的 Lipschitz 界，有 $\|y(0)-Y(0)\|_w\le C\delta$。

在 $j>N_2$ 上，由 (1) 与第 133 章的尾界，$Y(t)$ 的带权范数至多为 $\delta^{4-o(1)}$。由初值比较及 (3) 的第二式，$y(t)$ 在这段的带权范数至多为 $C\delta$。合并可得
$$
 \big\|(|y_j(t)|-|Y_j(t)|)_{j\ge N_1}\big\|_w
                   \le C\delta+o_D(\delta).
 \tag{6}
$$

还需去掉 $W$。在任一尾位置写 $z=x_j=t_* Z$，其中 $Z=X_j(\varphi)$，$t_*\ge0$。写 $v_*=y_j-z$，$V_*=Y_j-Z$。加减 $t_*|Z+V_*|$ 并用反三角不等式，得
$$
 \begin{aligned}
 \big|(|z+v_*|-|Z+V_*|)-(|z|-|Z|)\big|
 &\le |v_*-t_* V_*|+|t_*-1||V_*|\\
 &\le |v_*-V_*|+2|t_*-1||V_*| .
 \end{aligned}
 \tag{7}
$$
第一项的带权范数至多为 $o_D(1)\|x-X(\varphi)\|_w$，第二项由 (1) 与 $|Z|\ge c r_j$ 也有同样的界。即使 $t_*=0$ 也可用 (7)。由暂设与第 133 章式 (3)，这些误差为 $o_D(\delta)$，所以 (6) 可直接换成振子径差。

## 4　闭合与原方程

把第 133 章式 (9) 和刚得到的估计放在一起，则在暂设成立的区间上，
$$
 d(x(t))\le\|x(t)-X(\varphi(t))\|_w
               \le C_0\delta+o_D(\delta).
$$
先取 $D>2(C_0+1)$，再取小 $\delta$。右端严格小于 $D\delta$。距离连续，故不可能在所给时间内首次达到 $D\delta$。


为说明延续不需要额外的正则性条件，注意本章的工作坐标仅用到原变换 $\Phi$。第 130 章临时使用的 $W$ 可在估计完毕后丢掉。在任意略小的底层工作球中，$X_Q$ 的局域导数给 $\|X_Q(x)\|_w\le C\|x\|_w$ 及局部 Lipschitz 界。对角旋转在该空间强连续且等距。不变图在球内有统一余量，故暂设改善后，积分方程可在每个端点向外延续。图范数用同一估计取 $w_j=j^2$，在任意有限时间至多指数增长。于是初始强解保持强域，且只在底层空间的初值也有上述温和解。

最后，$\Phi$ 与其逆的导数局域性在 $h^s$ 和强域上都给出有界算子，工作图附近的双 Lipschitz 常数记为 $C_1\ge1$。在强域上由能量恒等式与辛性得到真实原方程。对较低正则性的初值取强域逼近，原线性群在 $h^s$ 上由[指数局域的谱变换](spring-linear.md)或纯链的酉换基共轭到等距群，非线性在共同域内局部 Lipschitz，故可将两向共轭传给温和解。

原初值距离若为 $\delta_{\rm phys}$ 以内，取 $\delta=C_1\delta_{\rm phys}$，$T_0=C_1^L$，就覆盖 $|t|\le\delta_{\rm phys}^{-L}$。乘回另一个 $C_1$ 即证第 128 章式 (1)。整个估计只使用存在定理已经得到的除数窗和两个固定谱的尾部性质。

