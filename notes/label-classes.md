# 频隙的精确分类与正测度的康托集

## 1　整数绕行是否用尽了所有可能

如果同一个壳有两种周期同胚，把原方程分别归约到 $\delta$ 与 $\tau$，则[上章](label-limits.md)已经证明 $\tau$ 只能取可数多个值。现在进一步辨认这些值。

**半频隙分类。** 在 $\Omega=(1,\sqrt2)$ 下，若 $P_{1/2}(m)$，则对每个实数 $\tau$，
$$
 P_\tau(m)\quad\Longleftrightarrow\quad
 \tau\in \{1/2,-1/2\}+2(\mathbb Z+\sqrt2\,\mathbb Z).
$$
结论只用到这两个全壳共轭，不要求小扰动，也不要求它们是线性矩阵。充分性由相反的两个整数绕行和通道交换给出。后一个操作在原来的通道坐标中就是把第二通道乘以 $-1$。它在 Hadamard 坐标中交换两行，从而翻转频隙的符号。

必要性先对一般 $\Omega,\delta$ 证明
$$
 P_\delta(m),\,P_\tau(m)\quad\Longrightarrow\quad
 \tau=2k\cdot\Omega+n\delta,\qquad (k,n)\in\mathbb Z^d\times\mathbb Z .
 \tag{1}
$$
系数 $n$ 不预先限制为 $\pm1$。这是因为连续观测量可以是任意非线性函数。

## 2　从一致逼近中读出一个精确频率

若有限和 $p(t)=\sum_j c_j e^{iw_jt}$ 满足
$$
 |p(t)-e^{iut}|<1\quad(t\in\mathbb R),
$$
则至少有一个 $w_j=u$。证明只需有限次平均。先乘以 $e^{-iut}$，使目标变成 $1$。若某项的频率差 $a=w_j-u$ 非零，就把当前函数 $g$ 换成
$$
 \frac12\big(g(t)+g(t+\pi/a)\big).
$$
这一步保持常数项，消除指定项，不增加频率，且仍在以 $1$ 为中心的开单位圆盘内。若全部项都能消除，最后得到的 $0$ 不在这个圆盘内，矛盾。

沿 $z_\delta(t)$ 可写成有限谐波和，且频率都属于 $k\cdot\Omega+n\delta/2$ 的连续复函数，组成含常数、对复共轭封闭的子代数。它包含环面的每一个坐标函数，因此分离点。由复 Stone–Weierstrass 定理，可用这样的函数在整个紧环面上一致逼近上一章的 $F$，误差严格小于 $1$。限制到这条轨道，再用上面的消项引理，得到 $-\tau/2$ 必等于其中一个真实频率。取相反指标即得 (1)。不需要假定该轨道在整个环面上稠密。

在 $\delta=1/2$ 时，(1) 给 $\tau=2k\cdot\Omega+n/2$。若 $n$ 偶，则 $\tau\in\mathbb Z+\sqrt2\mathbb Z$。交换两个换框再用 (1)，会强迫 $1/2\in\mathbb Z+\sqrt2\mathbb Z$，矛盾。因此 $n$ 奇。按模 $4$ 分成两类，把偶整数平移吸收到 $2k_1$ 中，就得到所列的两个符号。

反过来，若先给出小变换的频隙 $\tau$ 和质量 $m$，则同一个算术判据精确刻画 $P_{1/2}(m)$。这一步同时用了大变换的充分性和同胚框架下的必要性。形式化入口为 `FixedGap41.necessary`、`FixedGap41.half_class`、`TrackedMass41.half_iff`。

## 3　实际能保留一个多大的闭集

沿用上章的 $C,\eta$。给定可数集 $D$，将 $1/2$ 加入清单，记结果为 $D'$。对所有充分小的非零扰动，都有一个质量集
$$
 K\subset J\cap\mathcal G_{D'},\qquad
 |J\setminus K|\le(C+1)\sqrt{|\varepsilon|}.
$$
它紧、完美且内部为空，并有正测度。特别地，它是实轴上的正测度康托集。常数和允许的扰动范围对 $D$ 一致。

确切地说，取
$$
 0<|\varepsilon|\le\min\{\eta,[8(C+1)]^{-2}\}.
$$
以开集盖住 $J\setminus\mathcal G_{D'}$，开集测度比原外测度多不到 $\sqrt{|\varepsilon|}$。从 $J$ 去掉这个开集，剩下紧集。用 Cantor–Bendixson 分解再去掉至多可数个点，得到完美核 $K$，不损失测度。上界至多 $1/8$，小于 $|J|=1/(2\sqrt2)$。所以 $K$ 测度为正。

如果 $K$ 包含一个开区间，取其中一点。它是 $\mathcal W$ 的聚点，故区间中也有实现 $1/2$ 的质量，而 $K$ 排除了这种质量。矛盾。这个空内部的理由来自运动方程本身。`Wiener40.mass_cantor` 给出紧性、完美性、空内部、正测度与遗漏界。

## 4　保留集上每个壳的全部标签

上述论证还能同时指定另一种排除清单。取
$$
 D=\{-k\cdot\Omega/n:k\in\mathbb Z^2,\ n\in\mathbb Z\setminus\{0\}\}
       \cup\{0\} .
$$
$1/2$ 已在其中。这样所得 $K$ 上，每个质量都有一个小换框标签 $\delta\in[1/2,1]$，且 $(1,\sqrt2,\delta)$ 在整数上无非平凡关系。

若另有 $P_\tau(m)$，由 (1) 及反向关系，有
$$
 \tau=2k\cdot\Omega+n\delta,\qquad
 \delta=2l\cdot\Omega+j\tau.
$$
代回即得 $jn=1$，故 $n=\pm1$。反方向如第 1 节。因此这个壳的全部周期同胚标签恰为
$$
 (\delta+2\mathbb Z+2\sqrt2\,\mathbb Z)
 \ \cup\
 (-\delta+2\mathbb Z+2\sqrt2\,\mathbb Z).
$$
它是可数稠密集，但没有 $1/2$。对这里的稠密性，只需用无理数 $\sqrt2$ 的整数倍模 $1$ 稠密，或用趋向零的正单位 $(17-12\sqrt2)^n$ 的整数倍。

这就区分了两种逼近。固定一个 $m\in K$，其标签可以逼近 $1/2$。固定标签为 $1/2$，又有一列其他的壳逼近 $m$。形式化入口为 `FixedGap41.independent_class` 和 `Wiener40.free_mass_cantor`。后者把正测度核、补测度界、壳的逼近及其所有标签的判据放在同一个量词内。
