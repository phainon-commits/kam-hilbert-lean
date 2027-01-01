# 闭切空间与联合小除数

先补全[双列全维定理](full-theorem.md)中的几何结论，再从逐个整数关系升级到控制所有关系的小除数估计。

## 1　物理振幅与闭切空间

对第二列写 $R=D_a^{-1}(S^*-\mathbf1)D_a$。按[原坐标抽样](full-sampling.md)的行和界，$\|R\|_{\infty\to\infty}=O(|\varepsilon|)$。于是对有界列 $c$ 有
$$
 S^*D_a c=D_a(\mathbf1+R)c,\qquad
 S D_a c=D_a(\mathbf1+R)^{-1}c .
$$
第一式由有限截断求极限，第二式把第一式用于 $(\mathbf1+R)^{-1}c$，逆由 Neumann 级数给出。$Y_{q,\eta}(\psi)=D_a c$ 的归一振幅在两个固定的正数之间，乘逆只使每个归一分量改变 $O(|\varepsilon|)$。第一列只附加块旋转，故两列物理坐标在所有相位都满足所述上下界。这也说明，若去掉额外行列条件，第二列的直接保证应改为本征投影的振幅界。

取 Hilbert 实化及其强辛形式。对复线上的裸圆，实切线是 $i x_j\mathbb R$。单列裸积环面在给定点的有限方向导数的闭张成是
$$
 \mathscr L_x=\{h\in\ell^2:\operatorname{Re}(\overline x_j h_j)=0\text{ 对所有 }j\}.
$$
这是因为每个 $x_j$ 都非零，可逐坐标表示有限截断。用仅含一个坐标的向量做辛配对，立即得到 $\mathscr L_x^{\perp_{\rm sp}}=\mathscr L_x$。

对每张固定的单列图应用[物理展平](physical-flatten.md)中两段光滑 Hamilton 流的构造。这里只用角带界、$c_j\asymp a_j$、有限方向各向同性与 $\log j=o(b_j)$，与裸谱是否有界无关。具体说，用反解后的实作用量均值定裸圆半径，先做底角变换再加周期势的精确微分。各 Fourier 模在活动半径上的光滑截断只付固定次的 $j^4$，正带余量吸收每阶代价。两段流的微分是有界可逆辛算子。因此每列实际图的闭切空间分别为 $\mathscr L_t,\mathscr L_n$，均等于各自的辛正交补。

将联合参数化暂时拉回到 $\Psi$ 前。由块等变性，切向部分是 $Z_\xi(\theta+f(\psi)^\uparrow)$。其对 $\theta$ 的有限方向已经张成稠密于 $\mathscr L_t$ 的子空间。每一条 $\psi$ 方向附加在切向的导数是 $i\beta^\uparrow y$，$\beta$ 有界。它与 $\mathscr L_t$ 辛正交，因为 $q$ 在整张切向图上是常量。于是它自身属于 $\mathscr L_t$。在闭张成中扣除这些附加向量可得到全部纯正常有限方向。因此联合闭切空间恰是 $\mathscr L_t\times\mathscr L_n$。再推过 $D\Psi$ 就得到物理闭切空间与其辛正交补相等。这里的 Lagrange 性质只指上述导数的闭张成，没有将紧积环面当作开 Hilbert 图册中的嵌入子流形。

## 2　同一初态上的速度切片

指定两列各用[最小活动指标权](rank-windows.md)，记为 $D(k),E(m)$，并取 $D(0)=E(0)=1$。各权至少为 $1$，且
$$
 \sum_{k\ne0}D(k)^{-1}\le1,\qquad
 \sum_m E(m)^{-1}\le2 .
$$
在一张保留图上，设 $0<\gamma_c\le\min(\gamma_t/2,\gamma_n)$。要求对所有 $(k,m)\ne(0,0)$ 成立
$$
 |k\cdot\omega+\alpha(k\cdot\nu^\uparrow+m\cdot\Omega)|
       \ge\frac{\gamma_c}{D(k)^2 E(m)} .
 \tag{1}
$$
$k=0$ 时这是法向单列估计的推论。$k\ne0$ 时令 $a=k\cdot\omega$，$b=k\cdot\nu^\uparrow+m\cdot\Omega$，$d=\gamma_c/(D(k)^2 E(m))$。若某个 $\alpha\in[1,2]$ 使 $|a+\alpha b|<d$，则
$$
 2|b|\ge |a|-d\ge \gamma_t/(2D(k)).
$$
因此这一条坏窗的长度至多为 $2d/|b|\le 8\gamma_c/(\gamma_t D(k) E(m))$。求和后，保留图上使 (1) 失败的速度集长度至多为
$$
 16\gamma_c/\gamma_t .
 \tag{2}
$$
此估计完全允许 $b$ 很小甚至为零，因为这时对应的坏窗可能为空。

取 $\gamma_c=|\varepsilon|$。式 (2) 与原作用量抽样的坏概率同为 $O(\sqrt{|\varepsilon|})$。设 $T=L(k)+L(m)$，$M,J$ 取共同角权的计数与最大指标。两种权在长度不超过 $T$ 时都由
$J(T)^8(1+T)^2 M(T+1)$ 控制。由[重排积分](rank-windows.md)，
$$
 \int_1^\infty
 \max_{0<L(k)+L(m)\le t}
 \log^+\!\frac{1}{|k\cdot\widetilde\omega+m\cdot\widetilde\Omega|}
 \,\frac{dt}{t^2}<\infty .
$$
这里 $\log^+x=\max(0,\log x)$。所以真联合角逆具有 Bruno 积分。特别地，在任意正带上给定零平均的 Banach 值 Wiener 右端，沿联合角流的同调方程在每个较窄带有唯一零平均 Wiener 解。因为积分中的非减分子是 $o(t)$，每个非零模式的逆都可由一次任意小的缩带吸收。

## 3　初态选择和可测性

这套构造在原好集上给出唯一的标签。固定实物理角，切向标签是[反解方程](full-sampling.md)的唯一不动点。读出 $q(z)$ 后，固定瞬时物理角，正常标签也是如此。角反解唯一，最后的相位恢复唯一。也可直接由图族得到连续性。好标签和两列底角组成紧集，联合参数化在此集上连续单射，故在其像上有连续逆。单射性只使用真好图上的收缩估计，与延拓方式无关。

因而把 (1) 写在好初态与 $\alpha$ 的乘积上时，每一项都是连续函数的闭条件。交集紧，Fubini 可直接用于 (2)。若连同物理相角一起考虑，实初态映射由一致平方尾给出积连续性，所以相同论证对任意独立相位律都有效。在每个好标签上只要求无整数关系时，令 $\gamma_c\downarrow0$ 可得到满长度结论。[联合嵌入](full-embedding.md)中逐关系的论证还将例外集缩小到至多可数。

