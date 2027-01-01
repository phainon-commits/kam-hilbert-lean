# 从频隙的坏集到质量轴的补测度

## 1　估计哪一段质量

现在重新固定 $\Omega=(1,\sqrt2)$，取任意 $h>0$ 和宽度 $2h$ 上的实 Wiener 波形 $f$，范数上界为 $B$。令
$$
 I=[1/2,1],\qquad J=[1/(2\sqrt2),1/\sqrt2],\qquad
 T=\operatorname{toll}_{40}(\gamma,1/6,h/2).
$$
沿用小变换标签的定义，记 $\mathcal T$ 为存在 $\tau\in I$ 使 `TrackedMass41` 成立的所有质量。这里和下文用 $|\cdot|^*$ 表示 Lebesgue 外测度。记
$$
 E=64|\varepsilon|(1+B),\qquad M=512(TE)^2 .
$$
**质量轴估计。** 若 $\gamma>0$ 且 $2^{20}T^2E\le1$，则
$$
 |J\setminus\mathcal T|^*\le 2M+600\gamma .
$$
对这个结论不需要先假设 $\mathcal T$ 可测。我们将证明一个稍强的事实，即有限区间上所选质量的像本身就满足这个估计。即便有些选出的质量落在 $J$ 外，结论仍成立。

## 2　标签轴上的删去长度

记 $L_k=1+|k_1|+|k_2|$。要求所有 $k\in\mathbb Z^2$ 和两种符号均满足
$$
 |k\cdot\Omega\pm\tau|\,L_k^6\ge 3\gamma.
$$
用 $S_\gamma$ 表示实轴上符合这些条件的集合。每个模式、每种符号删去一个长度 $6\gamma L_k^{-6}$ 的开区间。零模也计入。由
$$
 L_k^{-6}\le (1+|k_1|)^{-3}(1+|k_2|)^{-3},
 \qquad \sum_{a\in\mathbb Z}(1+|a|)^{-3}\le4
$$
得到 $|\mathbb R\setminus S_\gamma|^*\le192\gamma\le300\gamma$。最后稍放宽以便统一后面的常数。这个求和没有利用两个符号能通过 $k\mapsto-k$ 互换。

## 3　不填造缺口中的解

给每个 $\tau\in I\cap S_\gamma$ 取中心质量 $\mu=\tau/\sqrt2$。此时 $0<\mu\le1$，$e=16|4\mu\varepsilon|B\le E$，$T\ge1$。小性条件给出
$$
 8192\cdot64(1+|\tau|)T^2 e\le1,\qquad
 e\le 2\tau,\qquad Te\le 1/4096,\qquad
 4|\varepsilon| B\le1 .
$$
所以 `Wiener40.kam41` 给出真实质量 $m(\tau)$，上章的割线定理适用。令 $d(\tau)=\sqrt2\,m(\tau)$。原方程的选择界给出
$$
 |d(\tau)-\tau|\le256(1+|\tau|)(Te)^2\le M .
$$
割线界给出 $\operatorname{Lip}d\le2$。将 $d$ 延拓为实轴上的 $2$-Lipschitz 函数 $F$，再取
$$
 G(t)=\min\{\max\{t-M,F(t)\},t+M\}.
$$
它保持同一 Lipschitz 常数和原集上的值，且对所有实数有 $|G(t)-t|\le M$。对 $I$ 中距两端均大于 $M$ 的任一值，由介值定理必有一个 $I$ 中的原像。若该值不在 $d(I\cap S_\gamma)$ 中，这个原像只能在 $S_\gamma$ 外。
因此遗漏集由总长至多 $2M$ 的两端和 $G(\mathbb R\setminus S_\gamma)$ 覆盖。实线上一维 Hausdorff 测度等于 Lebesgue 测度，后者的外测度至多 $2\cdot300\gamma$。最后把频隙刻度缩回质量刻度至多再乘 $1/\sqrt2$。前面陈述取了较松的上界。

## 4　同一组常数也给绕行逼近留出余量

下一章的算术构造会把 $\gamma$ 改成 $\gamma/4096$。原来保留的 $\tau$ 满足这个较弱的条件。在较弱条件下作质量选择，仍只对原集 $I\cap S_\gamma$ 做上面的长度估计。此时 $T$ 与 $M$ 都要用较小下界重算，删去的长度仍按 $300\gamma$ 控制。

令
$$
 \begin{aligned}
 Q&=\operatorname{toll}_{40}(1/4096,1/6,h/2),\qquad E_0=64(1+B),\\
 A&=1+2^{20}Q^2E_0,\qquad \eta=A^{-2},\\
 C&=1024(QE_0/A)^2+600A .
 \end{aligned}
$$
当 $0<|\varepsilon|\le\eta$，取 $\gamma=A\sqrt{|\varepsilon|}\le1$。由代价中关于第一个参数的常数项与倒数项得到
$$
 T'=\operatorname{toll}_{40}(\gamma/4096,1/6,h/2)\le Q/\gamma.
$$
于是 $2^{20}(T')^2E\le (A-1)/A^2\le1$，而 $T'E\le(QE_0/A)\sqrt{|\varepsilon|}$。代入长度界得到 $C\sqrt{|\varepsilon|}$。这个平方根来自原三次旋转迭代的预算。用[单指数迭代](single-exponential.md)做解析估计时，在其假设下已有线性阶的遗漏长度。这里的证明将 v40 原有的链、原方程的全时轨道以及质量轴的 Lebesgue 外测度放在同一份形式化证明里。

形式化入口为 `LabelMeasure`、`LabelTransfer`、`LabelBudget` 中的三个独立估计，以及 `Wiener40.mass_estimate`。
