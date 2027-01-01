# 重排非共振窗与最小活动指标

[角模计数](entropy.md)给出一个不依赖物理编号的量。实际扭转的强度却随物理编号变化。以前使用的乘积除数在每个活动位置都支付一次物理编号的代价。现在在选取一维切片时，只支付一次。

## 1　新的充分条件

保留[振子定理](bruno.md)的全部物理假设，特别是 $a_j=j^{-A}$，$\omega_j=\lambda_j^0+a_j(1+\xi_j)$。给定不必单调的 $b_j\ge1$、$b_j\to\infty$，记
$$
 \begin{aligned}
 L(k)&=\sum b_j|k_j|,\qquad M(t)=\#\{k:L(k)\le t\},\\
 J(t)&=\max(\{j:b_j\le t\}\cup\{1\}).
 \end{aligned}
$$
$J(t)$ 是最大物理编号。假设
$$
 \int_1^\infty
 \frac{\log(1+M(t))+\log(1+J(t))}{t^2}\,dt<\infty .
 \tag{1}
$$
则[截断定理](truncation.md)的各项结论成立。将切向裸谱限制为有界并加入临界法向条件后，[联合定理](autonomous-normal.md)与[非线性稳定时间](feedback-stability.md)仍成立。好参数集按下文重新选取。

当 $b_j$ 单调时，$M(t)$ 已控制 $J(t)$，因而 (1) 等价于
$$
 \sum_{j\ge2}\frac{\log j}{j b_j}<\infty .
$$
由[计数下界](entropy.md)，这是存在多项式增长频率列且其真实角逆满足 Bruno 积分的必要条件。充分性甚至能对任意给定的多项式增长裸谱及本章的独立扭转，给出几乎处处满足积分的频率。

## 2　每个角模只用一条切片

对 $k\ne0$ 取 $i(k)=\min\{i:k_i\ne0\}$，令
$$
 \mathfrak D_*(k)=i(k)^A(1+L(k))^2 M(L(k)+1),\qquad
 G_*=\bigcap_{k\ne0}\{\xi:|k\cdot\omega|\ge\gamma/\mathfrak D_*(k)\}.
$$
固定除 $\xi_{i(k)}$ 外的参数，这个频率组合的斜率模为 $|k_{i(k)}|i(k)^{-A}$。所以相应坏概率至多
$$
 \frac{2\gamma}{|k_{i(k)}|(1+L(k))^2 M(L(k)+1)} .
$$
在壳 $l\le L(k)<l+1$ 内有至多 $M(l+1)$ 个模式。由 $L(k)\ge1$，得到
$$
 \mu(X\setminus G_*)\le 2\gamma\sum_{l\ge1}(1+l)^{-2}\le2\gamma .
 \tag{2}
$$
这里没有把模式本身当成独立事件。近似判据由逐个有限支撑条件的交构成，故好集紧。取 $\gamma\downarrow0$ 可知对几乎所有参数，都有某个正的共同常数。

## 3　重新估算逆与参数差商

在 $G_*$ 上角逆的上界是 $\gamma^{-1}\mathfrak D_*(k)$。两点差商的界乘回 $\gamma$ 后至多为
$\gamma^{-1}L(k)\mathfrak D_*(k)^2$，因为 $j^2a_j\le1$。对 $0<L(k)\le t$ 有
$$
 \begin{aligned}
 S_k=\sum_j j^A|k_j|&\le tJ(t)^A,\\
 \mathfrak D_*(k)&\le J(t)^A(1+t)^2 M(t+1).
 \end{aligned}
$$
所以
$$
 \Phi_*(t)=\max_{0<L(k)\le t}
 \log\big(2+S_k+\mathfrak D_*(k)+L(k)\mathfrak D_*(k)^2\big)
$$
满足截断迭代的积分条件。还可加入 $\log(1+|k\cdot\omega|)$，因为多项式增长给 $|k\cdot\omega|\le Ct J(t)^{\max(m,0)}$。吸收高角余项与控制前一步图的有限角导数都可沿用相同日程，只将原分子换为新分子。在非线性乘积中卷积用 $L$ 的次可加性。$\mathfrak D_*$ 只在逐模求同调逆时使用，不需要是乘积权或具有次乘性。物理初态的概率传递将原坏参数概率换成 (2) 即可。

反过来，$S_{e_j}=j^A$。又由同一壳计数有 $\sum_{k\ne0}\mathfrak D_*(k)^{-1}\le1$，故
$$
 M(t)-1\le\max_{0<L(k)\le t}\mathfrak D_*(k).
$$
于是 $\Phi_*$ 的积分条件等价于 (1)。甚至对任何满足 $\sum_{k\ne0}1/\widetilde D(k)<\infty$ 的模式预算，若仍用 $S_k$ 控制状态导数，(1) 都是这套积分预算的必要条件。

在[联合定理](autonomous-normal.md)中，只需用上述 $\mathfrak D_*$ 给出 $\gamma_t$ 与 $\gamma_n$ 两种参数范数下的角逆估计。$M$ 的积分由 (1) 直接得到，$N$ 的空间计数条件不变。单指标模又给出 $\log j=o(b_j)$，足以完成物理延拓。因此切向坏概率、各条法向切片的坏长度以及非零法向的稳定时间保持原阶。

还有一项精确的算术结论。令所有 $\lambda_j^0=0$，则对任意 $\xi$，$0<\omega_j\le2j^{-A}$。如果有一条这种频率序列的真实裸逆满足 Bruno 积分，单坐标模给
$g(t)\ge A\log J(t)-\log 2$。有界频率又可用[熵下界](entropy.md)控制 $M$。故即使不假设 $b$ 有序，这个零裸谱族也有严格的二分结论。满足 (1) 时几乎每个参数都通过真实逆积分，否则没有一个参数能通过。

## 4　一簇很远的低代价角

从足够大的 $n$ 开始置
$$
 t_n=\exp(2^n),\qquad j_{n,r}=\lceil\exp(t_n/n^2)\rceil+r,\qquad
 1\le r\le 2^n.
$$
取 $b_{j_{n,r}}=t_n$，其余 $b_j=j^2$。到 $t$ 为止能使用的坐标数至多 $\sqrt t+C\log(e+t)$。各分量至多有 $1+2\lfloor t\rfloor$ 种选择，故 $\log(1+M(t))$ 的积分收敛。又
$$
 \log(1+J(t))\le C\log(e+t)+C\sum_{t_n\le t}t_n/n^2,
$$
积分也收敛。

若用[原乘积除数](bruno.md)，在 $t_n\le t\le2^n t_n$ 上取 $r=\lfloor t/t_n\rfloor$ 个簇内坐标都为一，其余为零。旧的 $\Phi(t)\ge c r t_n/n^2\ge c't/n^2$。每段对原始 Bruno 积分贡献至少 $c''/n$，各段互不相交。故连截断后的旧乘积条件也失败。

这个差别能落实到同一个物理扰动上。令
$$
 P_{\rm pert}=\operatorname{Re}z_1\sum_{n,r}
        j_{n,r}^{-(6A+3)}e^{-4h t_n}\operatorname{Re}z_{j_{n,r}}.
$$
它是连续二次多项式，净角预算由 $\sum_{n,r} j_{n,r}^{-1}e^{-2h t_n}$ 的常数倍控制。 在 $I_j=a_j$ 上，模 $e_1+e_{j_{n,r}}$ 的绝对系数为
$\tfrac12 j_{n,r}^{-(6A+3+A/2)}e^{-4h t_n}$。因 $\log j_{n,r}=O(t_n/n^2)$，在任何能承载该扰动的正宽加权 Wiener 带上，必须有 $\widetilde b_{j_{n,r}}\le C t_n$。将每个积分段的两端乘同一个 $C$，旧预算的下界仍发散。因此这里扩大的是可处理的扰动类。
