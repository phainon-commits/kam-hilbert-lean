# 从任意幂次到显式的稳定时间

[有限阶定理](jet-theorem.md)先固定阶数，再缩小初始半径。现在把两者联系起来。目标是给同一张环面、同一组图和同一个距离常数，算出随半径缩小而增长的时间。为此需要控制每一阶的代价。仍按两列分开处理，不增加任何联合非共振条件。

## 1　三种角权

保持[双列全维定理](full-theorem.md)的结构和[有限阶定理](jet-theorem.md)的初值空间。允许用下列任意一条角权从头选择好标签和构造图。按第 69 章的[最小活动指标权](rank-windows.md)取每一列的小除数。三种角权都满足该章的积分，因为它们都非减，且 $\sum_{j\ge2}(\log j)/(j b_j)<\infty$。因此单列迭代、双列接合与原物理概率均不变。

用 $B_{s,M}$ 表示[全阶预算](jet-theorem.md)式 (1) 的左边，$s$ 为质量导数阶数，$M$ 为最大物理指标的幂次。要求存在固定 $a\ge2,C\ge1$，使下列与角权配套的上界成立。记 $n=1+s+M$。取 $p_0>1$ 或 $\beta>0$。
$$
 \begin{array}{c|c|c}
 &b_j& B_{s,M}\text{ 的上界}\\ \hline
 {\rm I}&\log^2(ej)[\log\log(e^e j)]^{p_0}&\exp(Cn^a)\\
 {\rm IIa}&j^\beta&C^n(n!)^a\\
 {\rm IIb}&\exp(j^\beta)&C^n(n!)^a
 \end{array}
$$

**定量稳定定理。** 给定充分小的固定 $0<|\varepsilon|$。存在 $c,C_*,\delta_*>0$，对以上相应构造中的全部保留环面和所有 $\alpha\in[1,2]$ 一致。令 $0<\delta\le\delta_*$，$U=\log(1/\delta)$。若初值到所选环面的底层 Hilbert 距离至多为 $\delta$，则在 $|t|\le T(\delta)$ 内唯一温和解存在且
$$
 \begin{aligned}
 d_{\mathcal T}(z(t),u(t))&\le C_*\delta,\\[2pt]
 T(\delta)&=
 \begin{cases}
 \exp\!\big(c U\log U\,(\log\log U)^{p_0}\big),&{\rm I},\\
 \exp\!\big(c U^{1+\beta}\big),&{\rm IIa},\\
 \exp\!\big(\exp(c U^{\beta/(1+\beta)})\big),&{\rm IIb}.
 \end{cases}
 \end{aligned}
 \tag{1}
$$
$\delta_*$ 取到各个对数都为正。结论包括任意改变守恒质量的允许初值。上式给出可证明的时间下界，未断言它是最优尺度。三个情形中的额外衰减只针对角余项。临界空间矩阵仍按原假设取，全部原物理坐标的抽样补概率仍为 $O(\sqrt{|\varepsilon|})$。

## 2　按阶数分配角带

给定固定的 $s_0>0$ 和 $C_0>0$。设 $R\ge2$，每次用去 $s_0/(C_0 R)$ 的角带。对任一列的中心速度 $\omega$，有
$$
 \sup_{k\ne0}e^{-s_0 L(k)/(C_0 R)}
   \left(1+\sum_j j^8|k_j|\right)
   (1+|k\cdot\omega|)(1+|k\cdot\omega|^{-1})\le e^{A_R}.
$$
可以选择
$$
 A_R=
 \begin{cases}
 \exp(C R/[\log(e+R)]^{p_0}),&{\rm I},\\
 C\big(R^{1/\beta}+\log(e+R)\big),&{\rm IIa},\\
 C[\log(e+R)]^{1+1/\beta},&{\rm IIb}.
 \end{cases}
 \tag{2}
$$
以下可对 $C$ 作与数据有关的有限次增大。在 I 中，$A_R$ 可以取截至 $R$ 的递增上包络，它在充分大 $R$ 时不改变表达式。三者均控制 $\log(e+R)$ 的固定倍数。

确实，置 $t=L(k)\ge1$。令 $M(t)$ 为角模数，$J(t)$ 为可活动的最大指标，空集取 $1$。因 $\omega$ 至多二次增长，且逆由 $\gamma^{-1}\mathfrak D_*(k)$ 控制，所需乘子对数至多为
$$
 C\left(1+\log(1+t)+\log J(t)+\log M(t+1)\right).
 \tag{3}
$$
对 I，[计数上界](entropy.md)的头尾估计给出
$$
 \log M(t+1)\le C\left(1+\sqrt t\log(e+t)
          +\frac{t}{\log(e+t)[\log\log(e^e+t)]^{p_0}}\right).
$$
同时 $\log J(t)\le\sqrt t$。故对充分大的 $t$，(3) 由右端的最后一项乘常数控制。若
$$
 t\ge\exp\big(C' R/[\log(e+R)]^{p_0}\big),
$$
则取充分大的 $C'$，(3) 即被 $s_0t/(C_0 R)$ 抵消。因为在该阈值处 $\log t$ 与 $R/[\log(e+R)]^{p_0}$ 同阶，$\log\log t$ 与 $\log(e+R)$ 同阶。阈值以下用 (3) 的单调上界，便得 (2)。

对 IIa，在 $0<\tau\le1$ 下作正项估计，
$$
 \begin{aligned}
 \log M(t)
 &\le\tau t+2\sum_{j\ge1}\sum_{m\ge1}\frac{e^{-m\tau j^\beta}}m\\
 &\le\tau t+C_\beta\tau^{-1/\beta}.
 \end{aligned}
$$
第一行用 $\sum_{n\in\mathbb Z}x^{|n|}=(1+x)/(1-x)$ 的对数级数，先有限乘积后取极限。第二行用递减函数的积分控制 $j$ 和，再求和 $m^{-1-1/\beta}$。取 $\tau=t^{-\beta/(1+\beta)}$ 得 $C t^{1/(1+\beta)}$。$J(t)\le t^{1/\beta}$，所以 (3) 的幂次不变。将 $t=R^{(1+\beta)/\beta}x$ 代入 (3) 减去缩带代价后的上界，提取 $R^{1/\beta}$，余下 $C x^{1/(1+\beta)}-s_0x/C_0$ 有限上界。

对 IIb，$J(t)\le 1+(\log t)^{1/\beta}$，每个活动整数坐标至多有 $2\lfloor t\rfloor+1$ 种取值。于是 (3) 至多为 $C[\log(e+t)]^{1+1/\beta}$。在 $t\le R^2$ 这已足够，$t\ge R^2$ 时 $t/R\ge\sqrt t$ 抵消整个对数幂至多余下一个常数。三种情形的证明都允许在乘子上加固定次幂，只需把损耗再等分有限次。

## 3　非局部模型和证明路线

在[远距离谱块](full-example.md)的例子中，把 $c_j$ 里的角权换成对应一行，保持原矩阵和守恒量。每个旋转块关于实质量的一个统一复邻域解析有界。故任一固定物理单项展开后的 $s$ 阶质量导数至多多付 $C^{s+1}s!$。除去净角指数和次数后，只需控制
$$
 \sum_{l\ge1} (3l+3)^M \exp(-4h_0 b_{3l+3}).
$$
I 中用 $b_j\ge\log^2(ej)$，取一半指数完成平方，另一半求和，得到 $\exp(C(1+M)^2)$。II 中用 $b_j\ge j^\beta$，把指数同样分成两半，$x^M e^{-2h_0 x^\beta}$ 的最大值至多为 $C^{1+M}(M!)^{1/\beta}$。因此三种模型都满足对应预算，可以预先固定 $\alpha$，包括 $\alpha=1$。

证明 (1) 改用一组近似守恒量。先在[角级数递推](effective-series.md)中解到有限阶，再在[漂移估计](effective-transport.md)中把角级数转成真正的物理作用量修正。[物理导数界](effective-smooth.md)给出前两步所用的统一高阶估计。最后在[半径与时间](effective-stability.md)中直接比较两个时刻的振幅。整个推理只需最初的物理展平这一次固定的辛变换，随 $R$ 增长的是修正量的次数。

