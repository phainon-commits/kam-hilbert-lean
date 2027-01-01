# 强解、参数割线及公共空间传播

## 1　真正的定义域

沿用[临界阶定理](endpoint.md)。记 $H_\alpha(\theta)=\alpha A+\varepsilon V(\theta,\alpha)$。它在 $D(A)$ 上对称。由 $w_j/(1+a_j)\to0$，
$$
 \|\varepsilon V(\alpha A\pm iR)^{-1}\|
 \le C|\varepsilon|\sup_j\frac{w_j}{|\alpha a_j\pm iR|}
 \longrightarrow0\quad(R\to\infty).
$$
先取高指标尾部，再处理有限头部，收敛一致。对大 $R$，Neumann 级数给 $H_\alpha\pm iR$ 从 $D(A)$ 到 $\mathfrak h$ 满射，故 $H_\alpha$ 自伴。相同尾部界给图范数与 $\|(1+A)u\|$ 一致等价。极限对角也有同一强域。

两侧有界因子 $B,Z$ 及逆均由 Wiener 收敛得到。对角相位 $G$ 在实角对各坐标模为一。先看有限个坐标再估尾部，得在 $\mathfrak h,\mathfrak h_W,D(A)$ 各层的强连续性。沿任一实轨道，对 $u\in\mathfrak h_W$，
$$
 \frac{d}{dt}G(\theta_t)u=i(D_\Omega\Phi)(\theta_t)G(\theta_t)u
 \qquad\text{在 }\mathfrak h\text{ 中}.
$$
逐坐标差商由 $C|\varepsilon|w_j|u_j|$ 支配，故可在 $\ell^2$ 中传递。在 $D(A)\to\mathfrak h$ 的算子范数中还可用高指标上的 $w_j/(1+a_j)$ 一致趋零传递。

令 $T=BGZ$，直接对[传播公式](endpoint.md)求导。各因子保持 $D(A)$ 且逆同样保持，得到全时间强解，在图范数下连续。实角上三个因子及对角群都是酉的，故轨道保持 $\mathfrak h$ 范数。后者在另两层等距，换框及其逆有统一界，故在另两层也得到与时间无关的有界传播。

## 2　一般初值的唯一性

对 $u(r)\in\mathfrak h$，用强域初值逼近，传播式给出 $\mathfrak h$ 中连续的轨道。对每个 $v\in D(A)$，它满足
$$
 \frac d{dt}\langle v,u(t)\rangle
       =i\langle H_\alpha(\theta_t)v,u(t)\rangle .
$$
这是固定测试向量下的弱方程。对任一终点取图域终值，从该点反向传播，得到强测试轨道 $v(t)$。先以其有限坐标投影作测试并用乘法法则，再在紧时间段上利用 $v(t)$ 的图范数连续性和 $v'(t)$ 的 Hilbert 连续性传极限。配对导数为零。终值稠密，故连续弱解唯一。

反过来，若 $u(t)$ 在某一时刻有 Hilbert 强导数，上式说明该时刻作用于 $v$ 的线性或共轭线性泛函由 Hilbert 范数控制。故当时状态属于 $H_\alpha$ 的伴随域，即 $D(A)$。再由逆传播保持图域得初值同样在 $D(A)$。这一步不能预先对不知是否属于强域的向量求逆换框导数。

## 3　实际传播的两个割线估计

在图域中取初值，用 Duhamel 恒等式比较自由传播，再由 $\mathfrak h_W$ 中的密度得到
$$
 \|(U_\alpha(t,r)-e^{i(t-r)\alpha A})u\|
       \le C|\varepsilon|\,|t-r|\,\|Wu\| .
$$
另取相同外角轨道和 $\alpha,\beta\in S$。由于原算子之差在 $D(A)\to\mathfrak h$ 上至多为 $C|\alpha-\beta|$，对
$U_\alpha(t,s)U_\beta(s,r)u$ 求 $s$ 导数后积分，得
$$
 \|(U_\alpha(t,r)-U_\beta(t,r))u\|
       \le C|t-r|\,|\alpha-\beta|\,\|(1+A)u\|.
$$
反向变量的导数用传播组合律和正向强方程即可证明。两个常数对固定精度和足够小的扰动一致。后一估计并未对换框作参数微分，所需差商只在两个真实允许端点计算。

单个换框的普通 Lipschitz 常数可以更大。例如 $Z-I$ 的加权参数界 $O(p_0/\gamma)$ 转回普通半范数需再除以 $\gamma$。相位 $G$ 的差商在 $\mathfrak h_W\to\mathfrak h$ 上由 $C|\varepsilon|$ 控制。即使对自由群，在整个 $\mathfrak h$ 的算子范数中也不能期待参数连续。固定 $t\ne r$，取 $|\alpha-\beta_j|=\pi/(|t-r|a_j)$，第 $j$ 个坐标的相位差为 $\pi$。

## 4　有限维基角的作用量提升

设 $L(k)=|k|_1$ 或更一般地 $|k_l|\le C_l(1+L(k))^a$。取一次较窄角带，$B,Z$ 的第 $l$ 个角导数在 $\mathfrak h,\mathfrak h_W$ 上有界，$\partial_l\Phi\,W^{-1}$ 有界。逐项乘法和有限头逼近给出 $\partial_lT$ 在 $\mathfrak h_W\to\mathfrak h$ 的一致界及逐向量连续性。对一条空间轨道 $u(t)=T(\theta_t)z(t)$，$z(t)=e^{it\Lambda}z_0$，有
$$
 \frac{d}{dt}\operatorname{Im}\langle T(\theta_t)z(t),\partial_l T(\theta_t)z(t)\rangle
   =\langle u(t),(\partial_l H_\alpha)(\theta_t)u(t)\rangle .
 \tag{6}
$$
这里 $H_\alpha$ 是原空间算子。该式对 $z_0\in\mathfrak h_W$ 也成立。

先取 $z_0\in D(A)$，将初角改为 $\theta_0+s e_l$，保持同一 $z(t)$，得另一强解 $u_s$。因两者有共同域，
$$
 \frac d{dt}\langle u,u_s\rangle
   =i\langle u,(H_\alpha(\theta_t+s e_l)-H_\alpha(\theta_t))u_s\rangle .
$$
先积分，再除以 $s$ 取虚部，最后令 $s\to0$，即得 (6) 的积分式。两边在紧时间段上以 $\mathfrak h_W$ 范数连续依赖 $z_0$，故可稠密延拓，右边连续给出微分式。这避免了要求 $\partial_lT$ 保持无界算子的图域。

## 5　与两个通道同时使用

取[双通道 Hamilton 量](branch-tori.md)的公共空间能量为 $\tfrac12\sum_{b=1}^2\langle y_b,H_\alpha y_b\rangle$。此处为区别空间权，仍把质量势的公共速率写为 $c(m)=m((6+\sqrt2)/2+r)$。令通道扰动 $x$ 和空间扰动 $\varepsilon$ 可独立选取。若频隙 $\delta$ 的解析框架为 $V$，则在相应壳上
$$
 y(t)=T(\theta_t)^{\oplus 2}V(\theta_t)
   \exp\big(it(\Lambda^{\oplus 2}+c(m)I-\delta S_D/2)\big)z_0 .
$$
两因子分别作用在空间和通道上，彼此交换。通道 Gram 矩阵保持 $(m/2)I$。对自由坐标 $z(t)$，取
$$
 A_{{\rm ext},l}(t)=\bar A_l+\frac12\operatorname{Im}\sum_{b=1}^2
          \langle T(\theta_t)z_b(t),\partial_lT(\theta_t)z_b(t)\rangle .
$$
因通道部分的 $V^*\partial_lV$ 无迹，其期望和在平衡壳上为零。公共部分由 (6) 给出原作用量方程。该公式在 $\mathfrak h_W$ 上有意义。状态本身取强解则用 $D(A)$。

因而对每个允许的空间参数，同一个公共算子可同时用于[正质量轴定理](global-mass.md)给出的全部解析精确质量。取互不交的空间支撑和平方可和的图域振幅，按[分支环面](branch-tori.md)构造紧相位环面。实角上的强连续性和统一尾界足以给出连续嵌入。轨道是否稠密仍由整个频率列的整数关系决定。不同质量的标量相位必须各自计算。
