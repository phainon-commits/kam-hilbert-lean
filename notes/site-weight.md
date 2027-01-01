# 每个活动位置只计一次

[原坐标扭转定理](site-theorem.md)使用 $L_\flat(k)=\sum_{k_j\ne0}(b_j+|k_j|)$。本章解释为什么需要修改角权，以及修改后小除数与角代入的估计如何同时成立。

## 1　角带的含义

$L_\flat$ 对称、次可加，且有限次水平集只含有限多个模式。以下所说的宽 $s$ 是指
$$
 \|F\|_s=\sum_k e^{sL_\flat(k)}\|\widehat F_k\|.
$$
它保证在 $\|\operatorname{Im}\theta\|_\infty<s$ 上全纯，并且额外要求高编号活动位置的 Fourier 系数衰减。这个宽度不再表示各个 $\operatorname{Im}\theta_j$ 能独立增大到 $s b_j$。全部迭代用次可加性估卷积，用 $\sum_j |k_j|\le L_\flat(k)$ 控制有界角位移。具体地，
$$
 \|e^{ik\cdot(\theta+u)}\|_s
 \le\exp\left(sL_\flat(k)+\|u\|_{s,\infty}\sum_j|k_j|\right).
$$
对矩阵、带状态权的角校正和带参数差商的范数亦然，使用逐 Fourier 系数的乘积估计即可。这允许把[二元解析变换](site-pair.md)的无穷多个内部谐波都代回余项。高指标同一个位置出现 $n$ 次只产生通常解析圆盘中的指数代价，另付一次支撑代价。

## 2　模式计数

令 $M(t)=\#\{k:L_\flat(k)\le t\}$，$J(t)=\max(\{1\}\cup\{j:b_j\le t\})$。对 $t\ge2$ 分三种情形估计。

**I。** 头部 $j\le\sqrt t$ 的每个整数位至多 $1+2\lfloor t\rfloor$ 种取值。尾部 $j>\sqrt t$ 的支撑 $S$ 满足
$$
 \sum_{j\in S}\log(ej)\le
       C t/(\log(e+t)[\log\log(e^e+t)]^{p_0})=:F(t).
$$
给每个模式赋权 $\prod_{j\in S}(ej)^{-5}$。尾部所有允许模式的权和至多
$$
 \prod_{j>\sqrt t}\big(1+2\lfloor t\rfloor(ej)^{-5}\big)\le C ,
$$
因为 $\sum_{j>\sqrt t} j^{-5}\le Ct^{-2}$。每项至少为 $e^{-5F(t)}$。头部的对数计数 $O(\sqrt t\log(e+t))$ 也可吸收，故 $\log M(t)\le C F(t)$。

**IIa。** 若支撑大小为 $n$，至少一半位置的编号不小于 $n/2$。由 $b_j=j^\beta[\log(ej)]^{1+\beta}$ 得
$$
 n^{1+\beta}[\log(e+n)]^{1+\beta}\le C t .
$$
这给 $n\le C t^{1/(1+\beta)}/\log(e+t)$。可按 $n\le t^{1/(2+2\beta)}$ 与否分开验证。至多 $t^{1/\beta}$ 个位置可用，每个位置至多 $2t$ 种非零值。故 $\log M(t)\le C t^{1/(1+\beta)}$。

**IIb。** 指标至多 $1+(\log t)^{1/\beta}$，逐个整数位计数得 $\log M(t)\le C[\log(e+t)]^{1+1/\beta}$。

这些上界的阶数也是下界。I 中在 $j\le\lfloor t^2\rfloor$ 中选
$n=\lfloor c t/[(\log t)^2(\log\log t)^{p_0}]\rfloor$
个位置，每处置一。$c$ 小时总长度不超过 $t$，组合数至少为 $(\lfloor t^2\rfloor/n)^n$。IIa 中取前 $n=\lfloor c t^{1/(1+\beta)}/\log t\rfloor$ 个指标，IIb 中取前 $n=\lfloor c(\log t)^{1/\beta}\rfloor$ 个指标。两者在 $c$ 小且 $t$ 大时都满足 $\sum_{j\le n}b_j\le t/2$。各位置独立填入从 $1$ 到 $\lfloor t/(2n)\rfloor$ 的整数，计数对数至少为正倍数的 $n\log t$。

## 3　实际同调逆的双边估计

记 $H(t)$ 为上述各自的对数计数阶，亦即
$$
 H(t)=
 \begin{cases}
 t/(\log t\,(\log\log t)^{p_0}),&{\rm I},\\
 t^{1/(1+\beta)},&{\rm IIa},\\
 (\log t)^{1+1/\beta},&{\rm IIb}
 \end{cases}
 \qquad(t\text{ 充分大}).
$$
在 $L_\flat(k)\le t$ 上，若 $|\Omega_j|\le C j^m$、$m\ge0$，所有 $k\cdot\Omega$ 都落在长度至多 $2Ct J(t)^m$ 的区间内。两个不同模式之差的长度至多 $2t$。若存在重合，则有精确共振。否则对 $M(t)$ 个值按序取最小间距，得到
$$
 \max_{0<L_\flat(k)\le 2t}\log^+\frac1{|k\cdot\Omega|}
 \ge\log(M(t)-1)-\log(2Ct J(t)^m)\ge cH(t) .
$$
最后一项用 $\log(1+t)+\log J(t)=o(H(t))$。对[迭代](site-kam.md)所选的好标签，取
$$
 D_*(k)=(\min\operatorname{supp} k)^8(1+L_\flat(k))^2 M(L_\flat(k)+1)
$$
并规定 $|k\cdot\Omega|\ge\gamma/D_*(k)$。这给相同阶的上界，因为 $\log M(t+1)=O(H(t))$。该好集的概率会用[原抽样切片](site-sampling.md)证明。用 $H(2t)\asymp H(t)$ 得到下式，对每一条被保留的实际角速度都成立，
$$
 \max_{0<L_\flat(k)\le t}\log^+\frac1{|k\cdot\Omega|}
 \asymp H(t).
 \tag{1}
$$

(1) 的右端满足 Bruno 积分。状态角微分的代价 $\sum j^8|k_j|$ 至多 $tJ(t)^8$，故[截断日程](truncation.md)的全部乘子仍可用。第 92 章对乘子用 $s_0/(C_0R)$ 缩带时的估计只依赖这些上界，因而得到完全相同的 $A_R$。

还有一条只针对线性同调逆的精度结论。令
$$
 D(a)=\sup_{k\ne0} e^{-a L_\flat(k)}/|k\cdot\Omega|.
$$
它是相差 $a$ 的两个 Wiener 空间之间零均值角逆的算子范数，下界可在单个模式上实现到任意精度。由 (1) 取上包络有
$$
 \begin{array}{ll}
 {\rm I}:&\log\log D(a)\asymp 1/(a[\log(1/a)]^{p_0}),\\
 {\rm IIa}:&\log D(a)\asymp a^{-1/\beta},\\
 {\rm IIb}:&\log D(a)\asymp [\log(1/a)]^{1+1/\beta}
 \end{array}
 \qquad(a\downarrow0).
$$
上界已在第 92 章的乘子估计中给出。下界分别在 (1) 中取 $t=\exp(c/(a[\log(1/a)]^{p_0}))$、$t=c a^{-(1+\beta)/\beta}$、$t=1/a$，再减 $at$。前两式的 $c$ 充分小，均可保留正倍数的 $H(t)$。这是单次反演代价的双边结论，不由此反推真实轨道的最短失稳时间。

## 4　物理级数经过非线性块变换

记 $\Phi_q$ 为[二元块](site-pair.md)的直和变换。复坐标把 $v_i,\bar v_i$ 当作独立的两个变量。固定一个统一的参数复邻域和每个二元块坐标半径为 $1$ 的复多圆盘。将初始复半径取得足够大后，每个输出坐标函数及其共轭复化在这组盘上的模都可取至多 $2$，且常数项为零。这由它们与恒等的统一小差得到。对其幂级数取绝对值，并给输入的每个坐标放权
$$
 x_i=128 e^{2h_0}\sqrt{a_i}.
$$
对于高二元块 $\{l,j\}$，增大 $L_0$ 使 $x_l\le1/4$。每个位置的两个输入都按该位置的 $x_i$ 计。由四变量 Cauchy 系数估计，这些加权绝对系数之和至多为
$$
 2\big((1-x_l)^{-4}-1\big)\le32x_l
        \le 32\cdot128 e^2 B^4\sqrt{a_i}\qquad(i=l,j).
$$
单点的权恰是 $x_i$。因此第 97 章中可以取 $C_B=2^{14}e^2 B^4$。这些估计是每个系数先取整个复参数邻域上的一致上界，再对系数求和。直接对单个输出系数用参数 Cauchy 界及多线性极化，$s$ 阶参数导数的上界比原来至多多付 $C^{s+1}s!$。$C$ 可依赖参数邻域。

对原来的一个单项，变换后任一单项的支撑都包含于原来的整块并 $S$。写其净角模为 $k$，新次数为 $N'$，则
$$
 e^{2h_0 L_\flat(k)}\le
 e^{2h_0\sum_{j\in S}b_j} e^{2h_0 N'}.
$$
右边第二个因子已经放在 $x_i$ 中。最大活动位置不超过 $J$。于是乘法绝对和界给出
$$
 \sum_{\mu',\nu'}|\widetilde c_{\mu'\nu'}|\,
   128^{N'}(J')^M e^{2h_0 L_\flat(\mu'-\nu')}
   \prod_i a_i^{(\mu'_i+\nu'_i)/2}\le\mathfrak P_{0,M},
$$
其中 $\widetilde c$ 为 $\widetilde P=P\circ\Phi_q$ 的系数，$J'$ 是变换后的最大指标。这里把不同原单项对同一系数的贡献也按绝对值相加。

把 $s$ 个参数微分分配给原系数和 $N$ 个块输出。对各因子用上述阶乘界，Leibniz 的多项式系数与各阶阶乘相乘后最多给 $s!$。非零阶因子的个数至多 $s$。分配的数目为 $\binom{N+s}{s}\le2^{N+s}$，其中 $2^N$ 已由 $C_B$ 的预留吸收。故新系数的相同 $s$ 阶预算至多
$$
 C^{s+1}s!\sum_{r=0}^s\mathfrak P_{r,M}.
$$
这保持第 92 章的两类增长界，允许增大固定指数。对于 $\partial_q P$ 的实函数同一性，在所用有界归一振幅下可由同一绝对和逐项微分。所用实工作集应包括这些点在 $\Phi_q$ 下的像及其有限坐标变分。只含有限个低坐标的变化可直接在相应收敛半径之内进行。这里的幂级数估计不要求整个复角带上的点都属于物理 Hilbert 空间。

