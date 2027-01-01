# 两个以上外频与指定目标的算术

本章说明[分层约化](strata-step.md)、[全壳判据](shell-analytic.md)和[异常谱构造](singular-cantor.md)中哪些地方真正需要二次无理数。

## 1　有限维 Diophantine 外频

令 $\Omega\in\mathbb R^d$，$2\le d<\infty$，存在 $c>0,\sigma\ge1$，
$$
 |k\cdot\Omega|\ge c(1+|k|_1)^{-\sigma}\qquad
 (0\ne k\in\mathbb Z^d).
$$
好目标继续按[共振步骤](strata-step.md)中包含零模的移位条件定义。令 $\Gamma=\mathbb Z^d\cdot\Omega$。以这个 $\Gamma$ 和相应的好目标替换双频定义后，[正质量轴结论](global-mass.md)中的典型可约、任意好目标的可数稠密性及维数等式均成立。独立标签的例外清单改取 $\bigcup_{n\ge1}\Gamma/n$。

在 $P_\delta$ 与 $S_x(\delta)$ 的比较中，若好目标 $\delta$ 在 $\mathbb R/(2\Gamma)$ 中为无限阶或有限阶 $q$ 满足每个模 $q$ 单位都为 $\pm1$，则 $P_\delta$ 与解析框架存在性等价。其余好目标保留两个包含式。一般 $\Omega$ 下 $1/2$ 可能根本不满足好目标条件。

## 2　两侧逼近不依赖 Pell 公式

前两分量之比无理。对每个整数 $H\ge2$，将 $0,\Omega_2/\Omega_1,\ldots,H\Omega_2/\Omega_1$ 的小数部分放入 $H$ 个等长小格。由两个同格项之差并选择符号，得到 $l\in\mathbb Z^d$ 使
$$
 |l|_1\le C H,\qquad c' H^{-\sigma}\le l\cdot\Omega\le |\Omega_1|/H .
$$
取 $l$ 的整数倍 $w_H$，令 $\lambda_H=\delta_*+2w_H\cdot\Omega$ 严格位于所需的 $\lambda$ 的上侧或下侧，误差不超过 $2l\cdot\Omega$。若恰好命中，就往相应一侧多走一格。于是 $|w_H|_1\le C H^{\sigma+1}$。

设 $\lambda,\delta_*$ 分别是指数 $\tau,q\ge1$ 的好目标。在 $L_k^\tau\le c_0 H$ 的模式上，$L_k=1+|k|_1$，取 $c_0$ 小到使误差不超过 $\lambda$ 下界的一半。其余模式上
$$
 1+|k\pm 2 w_H|_1\le C L_k^{\tau(\sigma+1)}.
$$
故所有 $\lambda_H$ 有统一的 $q\tau(\sigma+1)$ 阶下界。这样即可重复[两侧逼近证明](dense-targets.md)，包括正规质量的保持。双频的特殊单位公式改善了这里的指数，并便于给出明确常数。

## 3　其余估计中的依赖

分层时，长度不超过 $N_j$ 的非零频率与相异频率的间距下界都可以用 $c'(1+N_j)^{-\sigma}$。所以单一共振仍成立，复管上的谱平方根和投影扰动至多多付 $C(1+N_j)^{C\sigma}$，其对数受 $C L_j$ 控制。等待不等式 (5) 改为 $a_i\le C+\sigma\log(1+N_j)$，仍推出同样的倍增间隔。每层模式数至多为 $(2N_j+1)^d$，只改变分支数估计的常数。移位下界失败的标签用 $as>d$ 的 Hausdorff 费用估计，仍是零维。半角校正向量取在 $\{0,1\}^d$ 中。

零端和反项有限阶正规形只需有限次多项式带损失。大质量端仍取 $K=\lfloor\kappa M\rfloor$，$\kappa\|\Omega\|_\infty\le\sqrt2/8$。后续轴向求逆由 $C2^j$ 改为 $C 2^{j\sigma}$。把 $b_j$ 换成 $D_0 2^{(j+1)\sigma}p_j$ 仍得 $b_{j+1}\le b_j^2$。常频压缩可用第一频率，选整数 $n$ 使
$$
 1\le d_N(M)-2n\Omega_1<1+2|\Omega_1|.
$$
$|n|=O(M)$，同一窄带吸收指数代价。

全壳相位圆和 $L^2$ 解的判据只需外频流稠密与目标的多项式下界。有限阶时把移位乘以 $q$ 后，使用 $c(1+|k|_1)^{-\sigma}$ 代替代数共轭估计即可。第 $j$ 层[谱测度覆盖](spectral-cover.md)的区间数改为 $C(1+H_j)^d$，故上盒维数仍为零。物理实现引理的代价可取 $e^{C/\sigma_j^\sigma}$，其中 $\sigma_j$ 是带损失，其对数仍只按 $j$ 的固定多项式增长。在[纯奇异连续谱构造](singular-cantor.md)中，两倍外频群仍稠密，任意小非零好目标存在。若从零波形开始，取任意正好目标 $\lambda_0$ 和 $m_0=\lambda_0/\sqrt2$。

这章的结论没有包括单外频。单外频的整数组合是离散的，不能用于第 2 节的逼近或第 3 节的反复混合。对无限多个外频也不能照抄有限维模式计数。后面的算子定理将采用独立的计数条件。
