# 原始 Bruno 积分下的截断迭代

沿用[精确消去](endpoint-block.md)后的 $\Lambda^0=\alpha A+\langle\Sigma\rangle$ 和 $P_0$。以下只使用有界的算子余项。我们将同时确定每一步需要排除的参数、消去的模式和角带损失。

## 1　沿一个标量参数估计全部共振

取 $0<\gamma\le \min(1,c/4)$。第 $n$ 步初有闭集 $S_n$，$S_0=[1,2]$，对角算子 $\Lambda^n$ 的第 $i$ 项为 $\lambda_i=\alpha a_i+d_i(\alpha)$。归纳条件为
$$
 |d_i(\alpha)|\le(c/8)w_i,\qquad
 |d_i(\alpha)-d_i(\beta)|\le(c/8)w_i|\alpha-\beta|.
 \tag{1}
$$
初始由 $O(|\varepsilon|)$ 临界阶界成立，后续在第 4 节闭合。

对 $i\ne j$ 写 $\Delta=a_i-a_j$。有 $|\lambda_i-\lambda_j|\ge3|\Delta|/4$。两端点之间的谱差割线与 $\Delta$ 同号，其绝对值在 $3|\Delta|/4$ 与 $5|\Delta|/4$ 之间。这是因为两个修正的界之和至多为 $c\max(w_i,w_j)/4$。对 $\omega=k\cdot\Omega$，若
$$
 |\omega-\lambda_i+\lambda_j|<r,\quad r\le c/4,
$$
则 $\max(w_i,w_j)\le4|\omega|/c$。由割线下界，同一对、同一模式的窗口直径至多 $4r/c$，即使用其中一点为中心覆盖也只需长度 $8r/c$。估计适用于有缺口的旧参数集。

取足够大的 $C_0\ge1+4C_\Omega/c$，记
$$
 \begin{aligned}
 p(k)&=(e+L(k))^{-2}(1+M(L(k)+1))^{-1},\\
 N_k&=N(C_0(1+L(k))),\\
 r_{n,k}&=\frac{\gamma\,p(k)}{(n+1)^2(1+N_k)^2}.
 \end{aligned}
$$
在 $l\le L(k)<l+1$ 中有至多 $M(l+1)$ 个模式，故 $\sum p(k)\le\sum_{l\ge0}(e+l)^{-2}\le2$。只对 $L(k)\le T_n$ 的模式和不同的两个指标要求分母绝对值至少为 $r_{n,k}$。所有可能违反条件的指标对都来自前 $N_k$ 个坐标。这些闭条件定义 $S_{n+1}\subseteq S_n$。允许集外的谱修正无需定义，特别不要求把差商延拓到已删区间。

当前步的坏长度至多 $(8/c)\sum_k N_k^2 r_{n,k}$，故所有步骤的总坏长度至多
$$
 (16\gamma/c)\sum_k p(k)\le32\gamma/c .
 \tag{2}
$$
这一预算也适用于其他非负可和、逐项不超过 $1$ 的 $p(k)$。形式化的单窗及可数并入口是 `KAMEndpoint.melnikov_window_volume`、`badRay_bound` 和 `rayExclusion_bound`。例如角从 $1$ 编号，取 $p(k)=\prod_{j\in\mathrm{supp}\,k}(1+j^{12}|k_j|^2)^{-1}$，`lattice_ray_bound` 给出总长度上界 $16e^{48/11}\gamma/c$。用替代权进行下面的求逆时，另需将 $\log(1/p(k))$ 的上界计入 Bruno 积分。

## 2　只求截断内的逆

以 $p_n=\|P_n\|_{h_n,S_n,\gamma}$ 表示算子余项大小，$h_0$ 取上一章最后的固定正带。记 $D_n=\mathcal D\langle P_n\rangle$，$Y_n=\Pi_{\le T_n}P_n-D_n$，$\Pi_{\le T}$ 表示角模截断。令反厄米矩阵 $X_n$ 解
$$
 D_\Omega X_n-[i\Lambda^n,X_n]=iY_n .
$$
对角零模和高模置零，其余矩阵元除以 $k\cdot\Omega-\lambda_i+\lambda_j$。该规则在 $S_{n+1}$ 上成立。取
$$
 \begin{aligned}
 \Phi(t)=C_1\big[1&+\log(e+t)+g(t)+\log(1+M(t+1))\\
                         &+\log(1+N(C_2(2+t)))\big].
 \end{aligned}
$$
下文可以取足够大的固定 $C_2\ge C_0$、$C_1$。$\Phi$ 非减、无界，且 $\int_1^\infty\Phi(t)t^{-2}\,dt<\infty$。存在常数 $c_1$ 使
$$
 \|X_n\|_{\rm ctl}
 \le \gamma^{-1}\exp(\Phi(T_n)+c_1(n+1))\,p_n.
 \tag{3}
$$
左侧包括在 $\mathfrak h,\mathfrak h_W,D(A)$ 上的算子范数和 $D_\Omega X_n$ 的 $\mathfrak h$ 算子范数，都取当前带和新参数集上的 $\sup+\gamma\operatorname{Lip}$。

证明 (3) 时，对角非零模使用 $e^{g(T_n)}$。非对角分为以下两块。

当 $|\Delta|>4(1+C_\Omega L(k))$，分母模至少为 $|\Delta|/2$，其倒数及参数差商即使乘以 $w_i$ 或 $w_j$，仍以 $C/|i-j|$ 控制。逐行平方和给出统一 Schur 界。该区域只由裸谱差和模式确定。

当 $|\Delta|\le4(1+C_\Omega L(k))$，两个权至多为 $C_2(1+L(k))$，每行参与的列数至多为 $N(C_2(1+L(k)))$。倒数的界为 $r_{n,k}^{-1}$，差商的界为 $C(1+L(k))r_{n,k}^{-2}$。乘回参数权 $\gamma$，只留下一个 $\gamma^{-1}$。再乘以列数的平方根和上述两个权中的任一个，就能用行平方和估计带权 Schur 范数。增加 $C_1,c_1$ 后，所有因子都由 (3) 吸收。

这样同时控制了 $W X_{n,\rm off}, X_{n,\rm off}W$，而对角部分与 $W$ 交换。$D_\Omega$ 在截断内只多付 $C_\Omega T_n$。由同调式，
$$
 i\alpha[A,X_n]=D_\Omega X_n-iY_n-i[\operatorname{diag}d,X_n] .
$$
最后一项只涉及非对角部分，由 (1) 和刚得到的两个带权界控制。按上一章的闭性论证得到图域界。全部估计逐对允许参数完成后再取上确界，证毕。

## 3　用积分直接选择截断高度

给定一个待放大的 $U>0$。令
$$
 \begin{aligned}
 u_n&=U(3/2)^n,\qquad D(v)=\inf\{t\ge1:\Phi(t)>v\},\\
 T_n&=\tfrac12 D(u_n/8),\qquad \sigma_n=u_n/T_n .
 \end{aligned}
$$
放大 $U$ 后 $T_n\ge1$，且 $\Phi(T_n)\le u_n/8$，即使 $\Phi$ 有跳跃也成立。由分层积分，
$$
 \int_1^\infty\frac{\Phi(t)}{t^2}\,dt=\int_0^\infty\frac{dv}{D(v)} .
$$
因为 $\{\Phi>v\}$ 从 $D(v)$ 起为一条尾区间，是否包含端点不影响积分。在 $[u_n/12,u_n/8]$ 上，$1/D(v)\ge1/D(u_n/8)$。相邻小段首尾相接，所以
$$
 \sum_{n\ge0}\sigma_n\le48\int_{U/12}^\infty\frac{dv}{D(v)} .
$$
可以使总损失小于 $h_0/2$。取 $h_{n+1}=h_n-\sigma_n$。下文所有对 $U$ 的要求可以同时满足。

## 4　余项、累积差商与收敛

以 $e^{X_n}$ 换框，把 $D_n$ 并入 $\Lambda^{n+1}$。记 $\mathcal C_v Y=e^{-vX_n}Y e^{vX_n}$。精确的新余项是
$$
 P_{n+1}=(1-\Pi_{\le T_n})P_n+(\mathcal C_1-1)P_n
                 -\int_0^1(\mathcal C_v-1)Y_n\,dv .
$$
因 $T_n\sigma_n=u_n$，在生成元范数小于 $1$ 时，由 (3) 和乘法估计，
$$
 p_{n+1}\le e^{-u_n}p_n+\gamma^{-1}e^{u_n/4}p_n^2 .
 \tag{4}
$$
已取 $U$ 足够大，将固定乘法常数的对数与 $c_1(n+1)$ 一起压在 $u_n/8$ 内。令 $U\ge4$。若 $p_0\le\gamma e^{-U}$，则
$$
 p_n\le\gamma e^{-u_n},\qquad
 \sum p_n\le2\gamma e^{-U},\qquad
 \sum \gamma^{-1}e^{u_n/4}p_n\le2e^{-3U/4}.
 \tag{5}
$$
第一式代入 (4) 后两项之和至多为 $\gamma(e^{-2u_n}+e^{-7u_n/4})\le\gamma e^{-3u_n/2}$。其余两式用 $u_n\ge U+nU/2$ 及几何求和。标量递推见 `KAMBruno.truncated_newton_le` 及两个求和引理。

准确的归纳次序是先用截至 $n-1$ 的对角修正界检查 (1)。其幅度和与普通 Lipschitz 半范数和分别至多为 $2\gamma e^{-U}$ 和 $2e^{-U}$，因为普通差商只需将 $p_l$ 除以 $\gamma$。连同初始 $O(|\varepsilon|)w_i$ 界，放大 $U$ 并缩小 $|\varepsilon|$ 即可。接着作参数排除，再由本步的 $p_n$ 上界及 (3) 知生成元足够小，从而使用 (4)。归纳无须先假定所有步骤收敛。

取 $\gamma=K|\varepsilon|$。上一章给 $p_0\le C|\varepsilon|$。在确定 $U$ 后取 $K\ge C e^U$，最后再缩小 $|\varepsilon|$。这样 (5) 可以启动。令 $S=\bigcap S_n$。由 (2) 其补长为 $O(|\varepsilon|)$。由 (3)、(5)，有序乘积 $Z=\prod_{n\ge0}e^{X_n}$ 及逆在保留的正角带上收敛，$Z-I$ 在三层空间上的加权参数范数至多 $C e^{-3U/4}$。实角上 $Z$ 酉。极限对角的第 $i$ 项为 $\alpha a_i+O(|\varepsilon|w_i)$。从任意有限步到极限的静态对角差是趋于零的有界算子。由图域收敛、余项趋零和角方向导数收敛，可把有限步恒等式传到极限。
