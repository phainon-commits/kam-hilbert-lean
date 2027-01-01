# 谱测度的两种局部维数与回归

固定[上一章](digit-dimension.md)构造的某个 $s\in[0,1]$。对法向直和的任一非零向量，令 $\mu$ 为其谱测度。下文证明，对 $\mu$ 几乎每个 $x$，
$$
 \begin{aligned}
 \liminf_{r\downarrow0}\frac{\log\mu([x-r,x+r])}{\log r}&=s,\\
 \limsup_{r\downarrow0}\frac{\log\mu([x-r,x+r])}{\log r}
     &=q,\qquad q=(1+s)/2 .
 \end{aligned}
 \tag{1}
$$
特别地，$s=1$ 给出几乎处处局部维数等于一、仍承载于零长度集合的谱测度。对于 $s<1$，在小尺度之间还会看到另一种增长速率。

## 1　区间数随尺度怎样变化

沿用 $H_m,B_m,S_m,R_m,\tau_m$ 和限制测度 $\nu$ 的记号。固定一份允许的整数尾集及前缀，也允许平移。除已有的 $S_m/B_m\to s$，还有
$$
 S_m/H_m\longrightarrow q,\qquad
 S_{m+1}-S_m=H_{m+1}-B_m+O(\log(m+1)).
$$
第一式由几何求和得到，$s=0$ 时最后一个 $H_m$ 独占主项。第二式由 $R_m\asymp(m+1)^2|V_{m+1}|$ 和 $\tau_{m+1}\asymp e^{-H_{m+1}}$ 得到。

把实轴分成长度 $r$ 的半开格子，$N(r)$ 记与固定紧载集相交的格子数。令 $a=-\log r$，当 $B_m\le a\le B_{m+1}$ 时，
$$
 \log N(r)\le
 \min\{S_m+a-B_m,\ S_{m+1}\}+O(m\log m).
 \tag{2}
$$
第一项将上一章的第 $m$ 层区间分割成格子，第二项直接用第 $m+1$ 层覆盖。$a\le H_{m+1}$ 时用第一项，除以 $a$ 后其上界由 $a=B_m$ 和 $a=H_{m+1}$ 两端控制。$a\ge H_{m+1}$ 时用第二项。于是
$$
 \log N(r)\le(q+o(1))a,\qquad
 \log N(R_m)\le(s+o(1)) B_m.
 \tag{3}
$$
对限制测度 $\nu$，上一章还给出任意 $u<s$、$u>0$ 的界 $\nu([x-r,x+r])\le C_u r^u$。在 $r=\tau_m$ 处，由于前缀的间隔至少 $4\tau_m/5$，任何固定倍数长度的格子只遇到有界多个前缀。故对任意固定 $c>0$，
$$
 \nu([x-c\tau_m,x+c\tau_m])
 \le C_c\exp(-S_m+O(m\log m))
 =\tau_m^{\,q+o(1)}\quad\text{作为上界}.
 \tag{4}
$$

## 2　把覆盖与质量估计传给任一向量

先证两个上界。对固定紧载集 $K$ 上的 $x$，长度为 $r$ 且包含 $x$ 的格子含于 $[x-r,x+r]$。因此使 $\mu([x-r,x+r])<r^v$ 的点在 $K$ 内的总质量至多 $N(r)r^v$。对 $r=2^{-n}$、$v>q$，由 (3) 该上界可和。取 $r=R_m$、$v>s$ 也可和。由可数次求交及相邻二进尺度的单调比较，得上极限至多 $q$ 和下极限至多 $s$。可数个 $K$ 的并承载 $\mu$。

反向要允许 $\mu$ 与单个 $\nu$ 不同。若 $\mu([x-r,x+r])>r^v$，则 $x$ 所在格子及左右相邻格子的总质量大于 $r^v$。这样的格子至多 $3\mu(\mathbb R)r^{-v}$ 个。在 $r=2^{-n}$ 处取 $0<v<u<s$，这些格子的总 $\nu$ 质量为 $O(r^{u-v})$。在 $r=\tau_m$ 处取 $0<v<q$，由 (4) 总 $\nu$ 质量至多 $C r^{q-v+o(1)}$。两列都可和。因此这两类事件无限次出现的集合，对每个限制测度及其所需的平移均为零集。$s=0$ 时下极限非负直接由 $\mu$ 有限得到。

在同一构造中 $\tau_m$ 与法向块号 $l$ 无关。上述例外事件只用 $\mu$、$v$ 和共同尺度定义。由[上一章](digit-dimension.md)末尾的谱投影论证，例外集也被 $\mu$ 赋予零质量。让 $v$ 沿可数列分别趋向 $s$ 和 $q$，得到 (1)。

## 3　无点谱也能有共同的回归时刻

这里给出一条与维数独立的动力学结论。对同一个 $\alpha$ 和同一条有理独立的切向频率列，可选 $t_m\to\infty$，使所有块组成的扩展酉群强收敛回恒等。对物理法向传播子 $U(t,\theta)$，每个固定的 $u$ 都满足
$$
 \sup_\theta\|U(t_m,\theta)u-u\|\longrightarrow0 .
 \tag{5}
$$
这在底层及图空间各自的范数中都成立。时刻的选择无需依赖初角、法向指标或扰动幅度。

记 $D_h^0=2^{-n_h}\sqrt{2/\tau_h}$，$V_h^0=\tau_h D_h^0$。先对 $\alpha,\omega_1,\ldots,\omega_m$ 的每个坐标，把单位区间等分为 $\lceil m^2\rceil$ 份。另对所有已选的 $\tau_h$、$h\le m$，各等分为 $\lceil m^3(1+D_h^0)\rceil$ 份。把这列实数的连续整数倍取小数部分。由格子总数加一的抽屉原理，存在正整数 $b_m$ 满足
$$
 \begin{gathered}
 \log b_m\le S_m+O(m\log m),\\
 \|b_m\alpha\|_{\mathbb R/\mathbb Z},
 \quad \max_{j\le m}\|b_m\omega_j\|_{\mathbb R/\mathbb Z}\le m^{-2},\\
 \|b_m\tau_h\|_{\mathbb R/\mathbb Z}\le
          m^{-3}/(1+D_h^0)\qquad(h\le m).
 \end{gathered}
$$
首式中从固定 $m_0$ 之前改变有限项及去掉 $|\varepsilon|(l+1)$ 的因子至多改变 $O(m)$。若 $b_m$ 有有界子列，则有固定正整数同时将全部 $\omega_j$ 变成整数，这与 $\omega_j>0$ 且 $\omega_j\to0$ 矛盾。故 $t_m=2\pi b_m\to\infty$。

对每个固定 $l$，常相位 $\alpha l^2 t_m$ 趋近 $2\pi\mathbb Z$。把变相位写成各个余弦的时间积分。在前 $m$ 项上，正弦的平移差乘 $D_h^0$ 后总计至多 $2\pi/m^2$。余下部分不除以小频率，直接界为 $t_m\sum_{h>m}|V_h^0|$，由上一章 (3) 趋零，具体为
$$
 t_m\sum_{h>m}|V_h^0|
 \le C\exp(S_m+O(m\log m)-B_m)\longrightarrow0 .
$$
乘回固定的 $|\varepsilon|(l+1)$ 后仍趋零，估计对初角一致。先用有限个法向坐标，再用酉性和逐模保范控制尾部，得到 (5)。扩展传播还含有角平移。在每一个有限字符上该平移趋于恒等，故在整个 $L^2$ 上强收敛。

因此，尽管各块没有本征函数，任意非零向量沿这列时刻与自身的相关仍趋于其范数平方。[所有选定角都激活的例子](digit-spectrum.md)则有绝对连续谱，相关随时间趋零。
