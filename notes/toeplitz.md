# 一阶无界跨谱耦合的共同归约

在半轴空间中，一阶耦合的矩阵元可随模编号线性增大。本章用空间 Toeplitz 结构处理这类无界项。关键是在 KAM 迭代前先作两次精确换元，利用卷积交换性和半轴边界余项把剩余扰动降到有界阶。这给出一类能直接接回双通道模型的例子。

本章保留 Toeplitz 消去给出的显式平移相位。对没有这一结构的一般临界阶矩阵，另见[高空间精确消去](endpoint-block.md)。

## 1　模型与结论

在 $\mathfrak h=\ell^2(\mathbb N_0;\mathbb C)$ 上置 $J e_j=j e_j$，$H^r=D((1+J)^r)$，$r\ge0$。主算子的共同强域是 $H^2$。外频 $\Omega$ 满足[有界情形](linear-reducibility.md)的式 (3)，$\alpha\in[1,2]$。考虑
$$
 \dot\theta=\Omega,\qquad \dot y=i\mathcal L(\theta,\alpha)y,
 \quad
 \mathcal L=\alpha J^2+\varepsilon b J+
  \frac{\varepsilon}{2}\{J,T_a\}+\varepsilon B .
\tag{1}
$$
这里花括号表示反对易子 $CD+DC$，$T_a$ 的矩阵为 $(a_{i-j})_{i,j\ge0}$，其中 $a(\theta,x)=\sum_{\ell\ne0} a_\ell(\theta)e^{i\ell x}$ 是空间平均为零的实函数。$b=b(\theta,\alpha)$ 为实标量，$B$ 在实角自伴。参数依赖在记号中省略。$h,r>0$，假设
$$
 \|b\|_h+\sum_{\ell\ne0} e^{r|\ell|}\|a_\ell\|_h
     +\sum_{\ell\in\mathbb Z} e^{r|\ell|}\|B^{(\ell)}\|_h<\infty .
\tag{2}
$$
$\|\cdot\|_h$ 是角 Wiener 范数的参数上确界加 Lipschitz 半范数，算子系数用算子范数。$B^{(\ell)}$ 只保留 $i-j=\ell$ 的矩阵元。若 $b$ 与角无关，最后一项可改成 $\|B\|_h$，允许任意有界的解析自伴余项。$T_a$ 在 $H^s$ 上有界，对任意固定 $s\ge0$ 只需在系数上付出 $(1+|\ell|)^s$。由 $J$ 对 $J^2$ 的任意小相对界，(1) 的实角算子在 $H^2$ 上自伴。

**定理。** 记 $b_0=\langle b\rangle_\theta$。存在只依赖上述数据的常数 $K,C>0$。对充分小的 $|\varepsilon|$ 和 $K|\varepsilon|\le\gamma\le \min(1,\gamma_0,1/(2C))$、$\gamma>0$，有补长至多 $C\gamma$ 的闭参数集。其上有实对角
$$
 \Lambda_\infty e_j=(\alpha j^2+\varepsilon b_0 j+\mu_j^\infty)e_j,
 \qquad \sup_j|\mu_j^\infty|\le C|\varepsilon|,
$$
及实角酉算子 $U$，保持 $H^2$ 且逆亦然，使
$$
 y(t)=U(\theta_0+t\Omega)\exp(it\Lambda_\infty)U(\theta_0)^*y(0).
\tag{3}
$$
这是全体 $H^2$ 初值的强解公式，也是任意 $\ell^2$ 初值的强连续酉延拓。取 $\gamma=K|\varepsilon|$ 得到线性补长。若 $\varepsilon=0$，直接取全参数区间。

换元分成 $U=e^{igJ}U_b$。$g$ 为实角上的实标量，解析范数为 $O(|\varepsilon|)$，$U_b$ 在较窄带上对 $\mathfrak h$ 和 $H^2$ 都算子解析，在允许集上 Lipschitz，$\|U_b-\mathbf1\|_{\mathcal B(\mathfrak h)}\le C|\varepsilon|/\gamma$。若 $b$ 与角无关，取 $g=0$。一般情况下，$e^{igJ}$ 只有强拓扑下的实角连续性保证，不能把整个换元称作算子范数近恒等。


## 2　沿空间圆周的平移

写 $L=\partial_\Omega$。取角平均为零的实解
$$
 Lg=\varepsilon (b-b_0),\qquad
 g_k=\varepsilon b_k/(ik\cdot\Omega)\quad(k\ne0).
$$
无移位条件给出 $\|g\|_{3h/4}\le C|\varepsilon|$，这里及以下的常数可以依赖固定数据。置 $G=e^{igJ}$。在实角上，$G$ 在全部 $H^s$ 等距，且从 $H^2$ 到 $\mathfrak h$ 可按算子范数求一阶角导数，$iG^* LG=-(Lg)J$。这一结论可对每个标量指数使用 Taylor 二阶余项并除以 $(1+j)^2$ 直接得到。

写 $y=Gu$。新方程保留 $\varepsilon b_0 J$，$T_a$ 换为 $T_c$，其中 $c(\theta,x)=a(\theta,x-g(\theta))$，$B$ 换为 $B'=\sum_\ell e^{-i\ell g}B^{(\ell)}$。这些式子先对实角逐矩阵元计算。系数乘子在角 Wiener 代数的范数至多为 $\exp(|\ell|\|g\|_{3h/4})$，故在小扰动下都保留至少一半的空间指数权。这样得到了 $c$ 和 $B'$ 的复带延拓，全程不必在复角上定义 $G$ 为有界算子。

## 3　消掉一阶非对角项

定义
$$
 V=\tfrac12\{J,T_c\},\quad \partial_x q=-c/(2\alpha),
 \quad q_0=0,\qquad X=i\varepsilon T_q .
$$
$q_0$ 是空间平均，$q$ 为实符号。$X$ 在实角上斜自伴，在 $\mathfrak h$ 和 $H^2$ 上解析有界。因为 $[J,T_q]=-iT_{\partial_x q}$，在 $H^2$ 上恰有
$$
 [\alpha J^2,X]=-\varepsilon V.
\tag{4}
$$
$[V,X]$ 从 $H^2$ 延拓为有界算子是此处的核心。展开
$$
 [V,X]=\frac{i\varepsilon}{2}
 \left(\{J,[T_c,T_q]\}+\{[J,T_q],T_c\}\right).
\tag{5}
$$
第二项显然有界。第一项在双边全卷积下为零，半轴压缩只留下通过负下标的卷积。具体地
$$
 [T_c,T_q]_{ij}=\sum_{l<0}
       (q_{i-l}c_{l-j}-c_{i-l}q_{l-j}) .
$$
因此其每个矩阵元的角 Wiener 参数范数至多为 $C e^{-r(i+j)/2}$。乘上 $i+j$ 后仍可按 $i,j\ge0$ 绝对求和。这里 $i,j$ 为非负空间编号。故 (5) 给出 $\|[V,X]\|_{3h/4}\le C|\varepsilon|$。若不利用对易子的抵消，仅估计 $VX$ 和 $XV$，则一般得不到这个结论。


令 $u=e^X v$，记 $\mathcal A_t(C)=e^{-tX} C e^{tX}$。在共同强域内微分，应用 (4) 并对 $t$ 积分，得到第二次换元后的精确算子
$$
 \begin{aligned}
 \mathcal L'&=\alpha J^2+\varepsilon b_0 J+R,\\
 R&=\varepsilon\mathcal A_1(B')+
     \varepsilon\int_0^1 t\,\mathcal A_t([V,X])\,dt\\
   &\quad+\int_0^1 \mathcal A_t(\varepsilon b_0[J,X]+iLX)\,dt .
 \end{aligned}
\tag{6}
$$
第二个积分中的 $iLX$ 来自时间变化的换框。第一个积分前的权为 $t$，因为要计算 $\mathcal A_1(V)-\int_0^1\mathcal A_t(V)dt$。所有因子在相应的图域算子空间内有界，所以积分恒等式先在 $H^2$ 上成立。由 (5) 与一次角缩带，右端 $R$ 实角自伴，且 $\|R\|_{h/2}\le C|\varepsilon|$，这里用未乘 $\gamma$ 的参数 Lipschitz 范数。原来无界的项至此只有常对角部分。

## 4　移动主谱时的有界迭代

为完整说明接入点，记 $\Delta=i^2-j^2$ 和
$$
 d_{ij,k}=\alpha\Delta+\varepsilon b_0(i-j)
            +\mu_i-\mu_j-k\cdot\Omega .
$$
取 $|\varepsilon|(\sup |b_0|+\operatorname{Lip} b_0)\le1/8$，并将每轮累计有界修正的上确界和 Lipschitz 半范数分别保持在 $1/8$ 以下。因 $|i-j|\le|\Delta|$，谱的邻项距离至少为 $5/8$。对 $i\ne j$，
$$
 \begin{aligned}
 |d_{ij,k}(\alpha)-d_{ij,k}(\alpha')|
   &\ge\tfrac58|\Delta|\,|\alpha-\alpha'|,\\
 |\Delta| &\le\tfrac87(|d_{ij,k}|+|k\cdot\Omega|+1/4).
 \end{aligned}
$$
因此[有界迭代](linear-reducibility.md)的行估计 (8) 原样成立。倒数差商分子至多为 $(11/8)|\Delta|$ 乘参数距离，代入第二式后 (9)、(10) 只需将常数放大固定倍数。$i=j$ 的小除数完全未动。坏窗宽度仍至多为 $4\delta_{n,k}/|\Delta|$，出现的谱差仍至多是 $C(1+|k|_1)$，按相同的调和级数计数得到总补长 $O(\gamma)$。


具体地，固定 $q=2\tau+1$、$W=2^{q+2}$，按有界迭代取损失 $\sigma_n=2^{-n}\min(1,h/2)/8$。新的同调估计具有形式 $x_n\le M W^n p_n/\gamma$，这里 $M$ 为与 $\varepsilon,\gamma$ 无关的常数。余项式未变，故 $p_{n+1}\le16 x_n p_n$ 当 $x_n\le1/2$。取 $K$ 足够大使 $p_0/\gamma\le\min(1/16,1/(32MW))$，则
$p_n\le p_0(2W)^{-n}$、$x_n\le M(p_0/\gamma)2^{-n}$。因此累计有界修正的上确界与 Lipschitz 半范数各至多为 $1/8$，上述归纳闭合。新对角与 $1+J^2$ 的图范数一致等价，且参数差商从 $H^2$ 到 $\mathfrak h$ 有界。图域差商还需考察移动主谱。写 $\Lambda_{\rm st}(\alpha)=\alpha J^2+\varepsilon b_0(\alpha)J$ 和 $C_n(\alpha)=[\Lambda_{\rm st}(\alpha),X_n(\alpha)]$。同调方程给出 $C_n=-R_n-i\partial_\Omega X_n-[\operatorname{diag}\mu_n,X_n]$，其中 $R_n$ 是该步去掉平均对角的余项。在固定的更窄带上，这三项在算子 Wiener 参数范数中皆可求和。取 $Z=X_n(\alpha)-X_n(\alpha')$，则
$$
 [\Lambda_{\rm st}(\alpha),Z]=C_n(\alpha)-C_n(\alpha')
       -[\Lambda_{\rm st}(\alpha)-\Lambda_{\rm st}(\alpha'),X_n(\alpha')] .
$$
先由共同域的闭性与一致等价的图范数得
$\|X_n\|_{H^2\to H^2}\le C(\|X_n\|+\|C_n\|)$。上式末项作为 $H^2\to\mathfrak h$ 算子至多为 $C|\alpha-\alpha'|(\|X_n(\alpha')\|_{H^2\to H^2}+\|X_n(\alpha')\|)$。对 $Z$ 再用图范数等价，便得可和的图域参数差商。这些估计可以逐 Fourier 模求和。因此无穷乘积及逆在同一图域算子代数收敛。

设得到的有界扰动换元为 $U_\infty$，则 $U_b=e^X U_\infty$。合并两次预处理即得 (3)。

## 5　相空间和原双通道模型

(3) 在强域上可直接求导。任意初值的强连续性由稠密逼近和酉性得出。若需在域外识别方程，可取 $H^{-s}$ 为 $H^s$ 对 $\mathfrak h$ 的对偶。扰动从 $\mathfrak h$ 到 $H^{-1}$ 有界，$J^2$ 从 $\mathfrak h$ 到 $H^{-2}$ 有界。故强逼近在每一紧时间区间上给出 $H^{-2}$ 中的微分方程和 $H^{-1}$ 中相对于 $\alpha J^2$ 的 Duhamel 公式。对连续 $\mathfrak h$ 值的任意另一弱解，将它与任意强测试轨道配对，时间导数为零。乘积法则可用前一差商对固定的 $H^2$ 测试向量、后一差商在 $\mathfrak h$ 中取极限来验证。以终点的稠密强测试向量任意，得唯一性。


将同一 $U$ 用于两个通道，共同换元保持所有 Gram 量。记 $y_\sigma=G u_\sigma$、$u_\sigma=U_b z_\sigma$。在强域上依次拉回两个换元的状态一形式，得到原作用量 $A_{\rm old}=A_{\rm new}-\eta$，其中
$$
 \begin{aligned}
 \eta_\ell
  &=-\tfrac12\operatorname{Im}\sum_{\sigma=1}^2
       \langle z_\sigma,U_b^*(\partial_\ell U_b)z_\sigma\rangle\\
  &\quad-\tfrac12(\partial_\ell g)\sum_{\sigma=1}^2
           \|J^{1/2}U_b z_\sigma\|^2 .
 \end{aligned}
\tag{7}
$$
$\sigma$ 为通道下标。先核对平移对作用量速度的贡献。记 $H=\mathcal L$、$H_G=G^*HG-(Lg)J$，在强轨道上置 $Q_J(u)=\langle u,Ju\rangle$。轨道在 $H^2$ 连续且在 $\mathfrak h$ 可微，所以二次型的 Taylor 余量满足
$$
|\langle\Delta u,J\Delta u\rangle|
\le \|\Delta u\|\|J\Delta u\|=o(|\Delta t|).
$$

记 $Q=\sum_\sigma Q_J(u_\sigma)$。通道项是斜自伴通道矩阵，并与逐通道的 $J$ 交换，故在求和中抵消。由内积第一参量共轭线性得到
$$
\dot Q=-i\sum_\sigma\langle u_\sigma,[H_G,J]u_\sigma\rangle.
$$
这里先将交换子理解为二次型差。当 $g\ne0$ 时，空间指数权还给该交换子一个 $H^1\to\mathfrak h$ 的有界代表，因为逐矩阵元只多付一次 $|i-j|$。直接微分第 2 节的平移公式得
$$
\partial_\ell H_G=G^*(\partial_\ell H)G
  +i(\partial_\ell g)[H_G,J]-(L\partial_\ell g)J.
$$
因此平移部分 $\eta_\ell^G=-(\partial_\ell g)Q/2$ 满足
$$
\dot\eta_\ell^G
=\tfrac12\sum_\sigma\langle u_\sigma,(\partial_\ell H_G)u_\sigma\rangle
 -\tfrac12\sum_\sigma\langle y_\sigma,(\partial_\ell H)y_\sigma\rangle.
$$
在 $g=0$ 的分支，$H_G=H$ 且 $\eta_\ell^G=0$，这个等式直接成立。

然后对 $U_b$ 使用[正合辛提升](hamilton-and-boundaries.md)式 (4) 的图域恒等式，其中 $\partial_\ell H_G$ 在 $H^2\to\mathfrak h$ 意义下求导。$U_b$ 及其角导数保持 $H^2$，所以同一乘积法则给出 (7) 第一项的时间导数为 $-\tfrac12\sum_\sigma\langle u_\sigma,(\partial_\ell H_G)u_\sigma\rangle$。两步相加便恢复原作用量速度。依赖 Gram 量的非线性保留原值及其显式角导数。

由 $U_b$ 在 $H^0,H^2$ 上的界和加权 Hilbert 空间插值，它及其逆在 $H^{1/2},H^1$ 上也解析有界。(7) 第一项在 $\ell^2$ 上连续，第二项在 $H^{1/2}$ 上连续。原角导数的公共能量项在 $H^{1/2}$ 上亦连续，因为 $T_{\partial_\ell a}$ 保持 $H^{1/2}$，反对易子的每个二次型可将 $J^{1/2}$ 分置于两个向量上。完整能量的自然形式域为 $H^1$。由 (3) 和通道酉运动的连续性，强轨道逼近在每个紧时间区间上以 $H^{1/2}$ 范数收敛，故 (7) 及原作用量积分传到 $H^{1/2}$。在更低正则性上只断言状态运动。在上述范围内，[平衡壳轨道](02-flow-and-tori.md)和[非平衡图](spin.md)的通道结论都可经此共同空间换元传回。

例如取 $b=\sin\theta_1$，$a=2\cos x\cos\theta_1$，$B=0$，则
$$
 V^{\rm old}_{j+1,j}=(j+1/2)\cos\theta_1 .
$$
这里 $V^{\rm old}$ 是原来的反对易项去掉 $\varepsilon$ 后的算子。一般角上，它和 $(1+J)^{-1/2}$ 的乘积仍无界。式 (5) 利用的是空间结构。若丢掉结构，半阶的估计不能直接推广到这里。另一方面，$g$ 非常数时，$G$ 的算子范数近恒等估计确实会失败。对任意趋于零的非零相移 $\Delta g$，取最接近 $\pi/|\Delta g|$ 的整数 $j$，则 $|e^{ij\Delta g}-1|\to2$。这和每个给定向量的强连续性相容。

形式域也有可见的边界。在 $\partial_\ell g(\theta_*)\ne0$ 处取 $u_j=(1+j)^{-5/4}$。则 $u\in H^{1/2}\setminus H^1$，但 $G(\theta)u$ 不能有 Hilbert 值的角导数，因为坐标导数的模为 $|\partial_\ell g|j|u_j|$，并不平方可和。改取 $u_j=(1+j)^{-3}$，则 $u\in H^2\setminus H^3$，第三阶角导数已因最高阶项 $j^3u_j$ 不可和而失败。因此 (7) 的连续延拓本身不提供整个物理嵌入的实解析性。[有理数校核脚本](../certificates/check_toeplitz.py) 核对边界符号、(4) 以及 (6) 的八阶展开。

