# 标记直径的计数与相对同调逆

沿用[固定链定理](pure-theorem.md)与[四次消去](pure-quartic.md)的尺度。记

$$
L_j=\log(ej),\qquad \ell_j=\log(eL_j),\qquad
\sigma_j=L_j\ell_j^p,\qquad
w_j=\exp(8(\sigma_j-1)),\qquad a_j=w_j^{-1}.
$$

实际构造取 $p>2$。对有限支撑整数列 $k$ 及有限外指标集 $S$，定义

$$
\lambda(k;S)=\sum_j |k_j|\sigma_j+
       \operatorname{diam}(\operatorname{supp}k\cup S),
\qquad \lambda(k)=\lambda(k;\varnothing).
$$

空集的直径为零。这一长度的空间支出只有活动位置与外指标并集的直径。

若两份标记支撑 $\operatorname{supp}k\cup S$ 和 $\operatorname{supp}k'\cup S'$ 有共同位置，则其并集的直径至多为两个原直径之和。因此对 $U\subseteq S\cup S'$，

$$
\lambda(k+k';U)\le \lambda(k;S)+\lambda(k';S').
\tag{1}
$$

这里利用 $\operatorname{supp}(k+k')\subseteq\operatorname{supp}k\cup\operatorname{supp}k'$ 及频率项的三角不等式。角导数 $\partial_{\theta_j}$ 在 $k_j=0$ 时为零，在 $k_j\ne0$ 时可将 $j$ 添入外指标集，长度保持不变。式 (1) 用于沿共享指标的卷积。两个远隔单点的标量模式相乘会新增二者间的距离。

## 1　固定锚区间的计数

记 $M(t)=\#\{k:\lambda(k)\le t\}$，$J(t)=\max(\{1\}\cup\{j:\sigma_j\le t\})$。对 $t$ 足够大，设

$$
B_t=\log t\,(\log\log t)^p,\qquad
H_p(t)=\frac{t}{\log t\,(\log\log t)^{p-1}} .
$$

当 $p>1$ 时，

$$
\log M(t)\asymp H_p(t).
\tag{2}
$$

先估 $J(t)$。若 $L_j\ell_j^p\le t$ 且 $L_j>\sqrt t$，则 $\ell_j\ge\frac12\log t$，因而 $L_j\le C t/(\log t)^p$。在 $L_j\le\sqrt t$ 时同一上界成立。因此

$$
\log J(t)\le \frac{C t}{(\log t)^p}=o(H_p(t))
\qquad(p>1).
\tag{3}
$$

非零模式的最小活动位置至多为 $J(t)$。固定这个锚点后，其全部支撑位于同一段长度至多 $t$ 的整数区间。头部 $j\le\sqrt t$ 的模式数至多为 $(2\lfloor t\rfloor+1)^{\lfloor\sqrt t\rfloor}$。对尾部 $j>\sqrt t$，有 $\sigma_j\ge c B_t$，故尾部的绝对系数总和至多 $S_t=\lceil C t/B_t\rceil$。固定锚区间后，至多 $\lfloor t\rfloor+1$ 个整数位置可用。把各处绝对值按总和不超过 $S_t$ 的弱合成计数，再对非零位置选符号，尾部的候选数至多

$$
2^{S_t}\binom{\lfloor t\rfloor+1+S_t}{S_t}.
$$

这个数的对数至多 $C S_t\log(e t/S_t)\le C H_p(t)$。头部的 $O(\sqrt t\log t)$ 和锚点的 $\log J(t)$ 都可吸收，得上界。

下界固定一个整数区间，例如 $[\lceil t\rceil,\lceil t\rceil+\lfloor t/4\rfloor]$。从中任取 $s=\lfloor c t/B_t\rfloor$ 个位置，各处系数为一。区间内 $\sigma_j\le C B_t$，而直径至多 $t/4$，故 $c$ 足够小时这些模式的长度都至多 $t$。若区间内有 $N$ 个位置，模式数为 $\binom Ns\ge(N/s)^s$，其对数至少为 $c'H_p(t)$。这同时给出下文用于鸽巢原理的同一锚区间子族。

由 (2)，角熵的 Bruno 积分在 $p>1$ 的范围内等价于

$$
\int^\infty \frac{dt}{t\log t\,(\log\log t)^{p-1}},
$$

故阈值为 $p>2$。在 $0\le p\le1$ 时，单位置模式已经给 $\log M(t)\ge\log J(t)\gtrsim t/(\log t)^p$，因而积分发散。后一不等式可取 $j=\lfloor\exp(c t/(\log t)^p)\rfloor$，使 $\sigma_j\le t$。

## 2　参考参数窗

令 $\Omega_j(\xi)=\mu_j+a_j(1+\xi_j)$，其中 $|\mu_j|\le Cj^2$。对 $k\ne0$，令 $i(k)=\min\operatorname{supp}k$，并取

$$
D(k)=(1+\lambda(k))^2M(\lambda(k)+1).
$$

在参考盒内保留满足下式的参数：

$$
|k\cdot\Omega(\xi)|\ \ge\ \frac{\gamma a_{i(k)}}{D(k)}
\qquad(k\ne0).
\tag{4}
$$

这些是闭的有限坐标条件，因此保留集紧。固定其余参数，沿 $\xi_{i(k)}$ 的直线，频率组合的斜率模为 $|k_{i(k)}|a_{i(k)}$，坏窗长度至多 $2\gamma/(|k_{i(k)}|D(k))$。对 $n\le\lambda(k)<n+1$，候选模式数至多 $M(n+1)$，而每个 $D(k)$ 至少为 $(1+n)^2M(n+1)$。故每壳坏概率至多 $2\gamma/(1+n)^2$，求和为 $O(\gamma)$。扩大参考盒只改变统一常数。

若[原物理抽样](pure-physical.md)已把参数反解在某条坐标直线上的误差差列控制在切片增量的一半以内，可按[原位置采样](site-sampling.md)的割线估计选取最大 $|k_j|a_j$ 的坐标。斜率下界至少为该最大值的一半，且最大值不小于 $a_{i(k)}$。所以原样本切片上的坏窗也至多为 $4\gamma/D(k)$，适用同一壳预算。

## 3　标量相对乘子

把 $\sigma_j$ 按同一公式延伸到实数 $j\ge1$。$\sigma$ 最终递增且凹。具体地，令 $f(\ell)=\ell^p+p\ell^{p-1}$，则

$$
\sigma'(x)=x^{-1}f(\ell_x),\qquad
\sigma''(x)=x^{-2}\big(f'(\ell_x)/L_x-f(\ell_x)\big).
$$

后一式在 $x$ 足够大时为负。故有固定常数 $C$，使

$$
|\sigma_i-\sigma_l|\le C\sigma_{1+d}\quad (|i-l|\le d),\qquad
\max\{w_i/w_l,w_l/w_i\}\le \exp(C\sigma_{1+d}).
\tag{5}
$$

事实上，起点超过凹性阈值时，固定长度 $d$ 的增量由阈值处开始的增量控制；起点较小时，可直接用 $\sigma$ 在稍长区间上的值。固定平移下 $\sigma$ 的比值有界，给出 (5)。

令 $t$ 控制 $\lambda(k;S)$，其中 $k\ne0$、$S\ne\varnothing$。对 $i\in S$，位置 $i$ 与 $i(k)$ 的距离至多 $t$，于是 $a_i/a_{i(k)}\le e^{C\sigma_{1+t}}$。同时 $k$ 的所有活动指标至多为 $J(t)$。以 $d_2(\xi,\xi')=\sup_j j^{-2}|\xi_j-\xi'_j|$ 计，

$$
\begin{aligned}
|k\cdot(\Omega(\xi)-\Omega(\xi'))|
&\le \sum_j |k_j|a_j j^2 d_2(\xi,\xi')\\
&\le t\,a_{i(k)}J(t)^2 d_2(\xi,\xi').
\end{aligned}
$$

对两组保留参数，用 (4) 估计两个分母，得到

$$
\begin{aligned}
\left|\frac{a_i}{k\cdot\Omega(\xi)}\right|
&\le\frac{D(k)}{\gamma}\frac{a_i}{a_{i(k)}},\\
\gamma\left|\frac{a_i}{k\cdot\Omega(\xi)}
       -\frac{a_i}{k\cdot\Omega(\xi')}\right|
&\le\frac{tJ(t)^2D(k)^2}{\gamma}\frac{a_i}{a_{i(k)}}d_2(\xi,\xi').
\end{aligned}
\tag{6}
$$

记 $D_t=(1+t)^2M(t+1)$。右侧因此由 $\gamma^{-1}M_0(t)$ 及其乘 $d_2$ 的版本控制，其中可取

$$
M_0(t)=C(1+t)J(t)^2 D_t^2\exp(C\sigma_{1+t}).
$$

由 (2)、(3) 及 $\sigma_{1+t}=O(\log t(\log\log t)^p)$，有 $\log M_0(t)=O(H_p(t))$，故 $p>2$ 时满足 Bruno 积分。取固定次数的比值幂或指标幂，仍属同一对数阶。

正向频率乘子 $|k\cdot\Omega|\le C t J(t)^2$，角微分的绝对系数和至多为 $|k|_1\le t$。插入活动指标的角微分保持原标记长度。若 $k=0$，这些频率和角微分乘子皆为零；(6) 只作用于非零模。这个预算只使用活动指标的固定幂和有限直径内的权比。

## 4　绝对裸逆的范围

对固定频率列，记 $g_\Omega(t)=\max_{0<\lambda(k)\le t}\log^+(1/|k\cdot\Omega|)$，有精确共振时约定为无穷。在第 1 节的固定区间下界族中，所有频率组合落在长至多 $C t^3$ 的实区间内。两个模式即使支撑不交，它们也位于同一给定的物理区间，因此两者之差的长度至多 $2t$。若频率值有重合，差即共振；否则对这些值取相邻最小间距，给出 $g_\Omega(2t)\ge cH_p(t)$。固定锚区间在此保证了差模式的长度。

相反，(4) 对绝对逆只能直接给 $D_t w_{J(t)}/\gamma$。$\sigma_{J(t)}\sim t$，因为 $\sigma_j$ 递增无界且相邻增量趋于零。因此 $\log w_{J(t)}\asymp t$；这个因子若放入 Bruno 包络，所得积分发散。[主定理第 2 节](pure-theorem.md)的六波例子说明，精确平方裸谱上确实可能出现这种绝对逆障碍。该例未判定实际非零扰动三对角谱的绝对逆。后续[带标记的估计](pure-algebra.md)所需的是 (6) 的相对逆。
