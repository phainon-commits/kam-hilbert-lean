# 无限作用量整图的物理初值补概率

本文以已构造的无限角整图为输入，证明其图族对实际归一化作用量的产品概率估计。整图存在及其运动方程是独立的动力学输入。

令

$$
X=[0,1]^{\mathbb N},\quad \mu=\bigotimes_{j\ge1}\operatorname{Unif}[0,1],
\quad a_j=j^{-8},\quad b_j=j^{10},\quad
d(x,y)=\sup_{j\ge1}j^{-2}|x_j-y_j|.
$$

这个度量在 $X$ 上诱导积拓扑，因为截断到前 $N$ 个坐标后，尾部度量至多 $(N+1)^{-2}$。因此 $X$ 紧且完备。实角空间为 $\mathbb T^{\mathbb N}$，取积拓扑，各角周期为 $2\pi$。

## 1．产品好参数集

对 $0<\gamma\le1$，定义 $I_j^0(\xi)=a_j(1+\xi_j)$，$\omega_j(\xi)=j^2+I_j^0(\xi)$。对每个具有有限支撑的非零整数列 $k$，令

$$
D(k)=\prod_{k_j\ne0}(1+j^{12}|k_j|^2),\qquad
O_k=\{\xi\in X:\ |k\cdot\omega(\xi)|<\gamma/D(k)\}.
$$

$O_k$ 是相对开的柱集。好集 $G=X\setminus\bigcup_k O_k$ 因此紧。若 $i$ 属于 $k$ 的支撑，固定其余坐标后，$k\cdot\omega$ 关于 $\xi_i$ 的斜率绝对值为 $|k_i|a_i$。由一次变量区间长度及 Fubini，

$$
\mu(O_k)\le \frac{2\gamma i^8}{D(k)|k_i|}.
$$

可将右边再对支撑中的 $i$ 求和后交换非负和。对每个 $j$，

$$
\sum_{\ell\in\mathbb Z\setminus\{0\}}(1+j^{12}|\ell|^2)^{-1}
\le 4j^{-12},\qquad
\sum_{\ell\ne0}\frac1{|\ell|(1+j^{12}|\ell|^2)}
\le 3j^{-12}.
$$

这分别用 $\sum_{n\ge1}n^{-2}\le2$、$\sum_{n\ge1}n^{-3}\le3/2$ 得到。于是

$$
\mu(X\setminus G)
\le 6\gamma\,\zeta(4)\exp(4\zeta(12))
\le C_0\gamma,\qquad C_0=8e^{48/11}.
\tag{1}
$$

在交换和式时，允许每个其余坐标取零或任一个非零整数，得到的无限乘积可先对有限坐标展开，再单调取极限。特别地，$\gamma<C_0^{-1}$ 时 $G$ 非空且有正产品概率。

## 2．实角反解与物理作用量位移

假设对 $\xi\in G$ 有位移 $u,v$，其整图为

$$
\varphi=\theta+u(\theta;\xi)\pmod {2\pi},
\qquad I_i=a_i(1+\xi_i)+\gamma v_i(\theta;\xi).
\tag{2}
$$

取 $0<c\le1/4$。假设 $u,v$ 在积拓扑下连续，关于有限组角坐标可微，并在实角上满足

$$
\|u\|_b^\gamma,\|v\|_b^\gamma\le c,\qquad
\sup_{\theta,\xi}\sum_{i,j}b_i b_j|\partial_{\theta_j}u_i|,
\ \sup_{\theta,\xi}\sum_{i,j}b_i b_j|\partial_{\theta_j}v_i|
\le c.
\tag{3}
$$

这里向量范数 $\|\cdot\|_b^\gamma$ 是 $\sup_{\theta,\xi}\sum_i b_i|\cdot_i|$ 加 $\gamma$ 倍对于 $d$ 的加权向量 Lipschitz 半范数。可数模定理中矩阵的加权 Lipschitz 界足以推出 (3) 所用部分。若图来自有限 Fourier 模的统一极限，角上的积连续性自动成立。另一充分条件是导数作为真正的 Fréchet 导数由所给绝对可和矩阵表示，此时沿尾方向积分给出积连续性。

这项拓扑前提有实质作用。若仅在 $\ell^\infty$ 的上确界拓扑中解析，再只约束坐标偏导，取一个延拓通常极限且在 $c_0$ 上为零的有界线性泛函 $L_0$。函数 $L_0((\sin\theta_j)_j)$ 在该 Banach 拓扑解析，所有坐标偏导为零。取前 $N$ 个角为零、尾角均为 $\pi/2$，可见它在零角处并非积连续。因此应用时须通过有限模逼近、真实矩阵导数或直接假设排除这种额外依赖。

从 (3) 有 $\sum_j|\partial_{\theta_j}u_i|\le c/b_i$，$v$ 亦同。先对只在有限组坐标相异的两个角沿最短圆弧积分，再由积连续性取极限，得到每个分量关于角的上确界距离的 Lipschitz 常数至多 $c/b_i$。对给定 $(\varphi,\xi)$ 取实位移反解

$$
w=-u(\varphi+w;\xi),\qquad
\theta(\varphi,\xi)=\varphi+w\pmod{2\pi}.
\tag{4}
$$

右边在实 $\ell^\infty$ 的上确界范数中是收缩常数 $c$ 的映射，故有唯一解。这也证明 $\theta\mapsto\varphi$ 是全角双射。Picard 迭代从 $0$ 开始，每步在 $(\varphi,\xi)$ 的积拓扑下逐坐标连续，收敛在上确界范数中对所有输入一致，所以反解在积拓扑下联合连续。对相同的物理角，两参数之间的估计为

$$
\|w(\varphi,\xi)-w(\varphi,\xi')\|_\infty
\le\frac{c}{\gamma(1-c)}d(\xi,\xi').
$$

令 $t_i=I_i/a_i-1=\xi_i+g_i(\varphi,\xi)$，其中 $g_i=\gamma v_i(\theta(\varphi,\xi);\xi)/a_i$。由 $a_i b_i=i^2$ 得

$$
|g_i|\le r_i=\gamma c\,i^{-2},\qquad
\operatorname{Lip}_{d,G}g_i(\varphi,\cdot)
\le L_i=\frac{c}{1-c}i^{-2}.
\tag{5}
$$

后一界的第一部分来自 $v_i$ 的直接参数差，第二部分来自 (4) 的反解差。两部分之和为 $c/(a_i b_i)+c^2/[(1-c)a_i b_i]$。这些常数与物理角无关。

## 3．闭箱上的延拓和有限截断反解

若 $G=\varnothing$，由 (1) 已有 $1\le C_0\gamma$，故空图族满足后面的补概率界。以下取 $G$ 非空，仅需在 $X$ 上延拓。对每个 $i$，先用

$$
\inf_{\xi\in G}\bigl[g_i(\varphi,\xi)+L_i d(x,\xi)\bigr],
$$

再裁剪到 $[-r_i,r_i]$，记结果为 $\widetilde g_i(\varphi,x)$。公式在 $G$ 上等于原位移，保留了 (5)。原位移联合连续、参数集紧且不依赖 $\varphi$，故延拓在 $(\varphi,x)$ 上逐坐标联合连续。由 (5)，它作为 $d$ 度量下的向量位移，收缩常数至多

$$
q=\sup_i i^{-2}L_i=\frac{c}{1-c}<1.
$$

令 $E=\prod_i[r_i,1-r_i]\subset X$。对 $t\in E$，映射 $x\mapsto t-\widetilde g(\varphi,x)$ 将 $X$ 送回 $X$，所以在完备的 $X$ 上有唯一不动点 $x(\varphi,t)$。这个反解属于 $G$ 当且仅当 $t$ 落在原好参数图的像。逐坐标定义的 Picard 迭代在 $(\varphi,t)$ 上连续，并在统一的 $d$ 度量中收敛，因此整个反解在积拓扑中连续。

对 $N$ 定义 $x^{(N)}(\varphi,t)$ 只解前 $N$ 个坐标的不动点，尾部固定为 $t_{>N}$。这同样是在 $X$ 上以至多 $q$ 为常数的收缩。两个映射在任一点的距离至多 $\sup_{i>N} i^{-2}r_i$。故

$$
d(x^{(N)}(\varphi,t),x(\varphi,t))
\le\frac{\gamma c}{1-q}(N+1)^{-4}.
\tag{6}
$$

这个截断保留的是实际作用量 $t$ 的尾部，从而可以对产品概率中的实际尾坐标直接作条件化。

## 4．有限切片的体积上界及极限

固定 $\varphi$ 和尾 $y=t_{>N}$。写 $s=(x_1,\ldots,x_N)$，考虑有限维映射

$$
F_{N,y}(s)=s+(\widetilde g_i(\varphi,(s,y)))_{i\le N}.
$$

以 $z_i=i^{-2}s_i$ 缩放坐标。若一个缩放坐标方盒的边长为 $\ell$，其中任意两点的 $d$ 距离至多 $\ell$。第 $i$ 个缩放输出坐标的振幅至多 $(1+i^{-2}L_i)\ell$。所以每个这样的方盒内的像可被体积至多

$$
D_N\ell^N,\qquad D_N=\prod_{i\le N}(1+i^{-2}L_i)
$$

的长方盒覆盖。在有限维中先取体积任意接近的开超集，再以包含于该开集的最大半开二进方盒分割。每个方盒只对其与待估集合的交应用直径界，因此方盒可跨出缩放后的定义域。由此得到外测度上界，并可将线性缩放的体积因子约去。对任一可测 $A\subset[0,1]^N$ 有

$$
\bigl|F_{N,y}(A)\bigr|_{\rm out}\le D_N |A|.
\tag{7}
$$

这一覆盖只依赖坐标直径界，不要求 Jacobian 或光滑延拓。缩放下保持的统一增益为

$$
D_N\le D_\infty\le
\exp\!\left(\frac{c}{1-c}\zeta(4)\right).
\tag{8}
$$

通常未缩放的方盒也给出 $\prod_i(1+L_i)$ 的有界估计。(8) 稍强，且能推广到 $\sum L_i=\infty$ 但 $\sum i^{-2}L_i<\infty$ 的情形。

设 $O=X\setminus G$，固定尾 $y$ 时的坏切片为 $O_y=\{s:(s,y)\in O\}$。若 $t\in E$ 且 $x^{(N)}(\varphi,t)\in O$，则 $t_{1:N}\in F_{N,y}(O_y)$。故先对实际尾坐标 $y$ 条件化并用 (7)，再由 Fubini 得

$$
\mu\{t\in E:x^{(N)}(\varphi,t)\in O\}
\le D_\infty\int |O_y|\,d\mu_{>N}(y)=D_\infty\mu(O).
\tag{9}
$$

这里反解事件是可测的，因 $x^{(N)}$ 由统一收敛的 Picard 迭代给出连续函数。条件像即使只使用外测度界也足够。由 (6)，若 $x(\varphi,t)\in O$，由于 $O$ 相对开，$x^{(N)}(\varphi,t)$ 对所有充分大的 $N$ 都在 $O$。于是 Fatou 将 (9) 传到完整反解。最后

$$
\begin{aligned}
\mu\{t\in X:t\notin\{\xi+g(\varphi,\xi):\xi\in G\}\}
&\le\mu(E^c)+D_\infty\mu(O)\\
&\le\gamma\left[2c\,\zeta(2)+
 e^{c\zeta(4)/(1-c)}\,C_0\right].
\end{aligned}
\tag{10}
$$

这里边缘带由可数并集界给出 $\mu(E^c)\le2\sum_i r_i$。例如 $c\le1/4$ 时，右端的常数可用 $C_1=1+e^{4/9}C_0$。因此当 $\gamma\le(2C_1)^{-1}$，每个固定物理角的覆盖概率至少 $1/2$。这一步估计的是实际作用量的产品均匀概率。

## 5．联合物理角与真实 Hilbert 初值

联合接受集可写为

$$
\mathcal C=\{(\varphi,t)\in\mathbb T^{\mathbb N}\times X:
\exists \xi\in G,\ t=\xi+g(\varphi,\xi)\}.
$$

映射 $(\varphi,\xi)\mapsto(\varphi,\xi+g(\varphi,\xi))$ 从紧的 $\mathbb T^{\mathbb N}\times G$ 连续到带稍大坐标箱的积空间。其像是紧的，再与 $\mathbb T^{\mathbb N}\times X$ 相交即 $\mathcal C$，故 $\mathcal C$ 紧且 Borel。每个固定物理角的截面同样紧。对任意固定的 Borel 相位分布 $\lambda_\angle$，若实际作用量 $t$ 条件于相位仍服从产品均匀，则 Fubini 给出

$$
(\lambda_\angle\otimes\mu)(\mathcal C^c)\le C_1\gamma.
$$

可取相位为独立 Haar，亦可固定在任意相位。只有指定边缘分布而允许任意角与作用量相关时，(10) 本身不提供联合估计。

采用 $z_i=\sqrt{I_i}e^{i\varphi_i}$ 的物理规范，可将 $(\varphi,t)$ 映入 $\ell^2$，其中 $I_i=a_i(1+t_i)$。若 Hamilton 约定使用 $\sqrt{2I_i}$，整体比例相应调整。所有坐标振幅均严格正，且 $\sum_i I_i\le2\sum_i a_i$。由一致 $\ell^2$ 尾界和逐坐标逆，这个映射是到其 Hilbert 像的拓扑嵌入。由于 $\sum_i i^4 I_i$ 的尾界也一致，该映射对自由生成元 $\operatorname{diag}(i^2)$ 的图范数亦连续。把产品律推进后，估计正是 Hilbert 初值环形箱中的补概率。整图自身可略越过采样箱的边缘，所覆盖的是其与初值箱的交。

当各相位独立 Haar 时，每个复坐标由归一化平面面积均匀分布在 $\sqrt{a_i}\le|z_i|\le\sqrt{2a_i}$ 的环带内，因为 $dI_i=2|z_i|\,d|z_i|$。所以联合物理初值律也可直接描述为这些独立均匀环带的产品律，且它支持在上述 Hilbert 图域的紧集上。

固定 $\xi$ 的完整嵌入仍在物理正作用量区，因为

$$
a_i(1-\gamma c)\le I_i\le a_i(2+\gamma c).
$$

并且 (4) 给出相位分量的拓扑逆。故每个固定好参数对应一个连续嵌入的完整积环面。不同的 $\xi\in G$ 若在相同物理角上有相同实际作用量，(5) 的收缩性强制两个参数相同。因此这些环面彼此不交。每个单独环面在上述产品初值律中为零概率，因为固定相位时仅留一个 $t$。正概率属于整个可测图族。

## 6．稠密轨道和强解接口

对每个 $\xi\in G$，(1) 之前的好集定义确保所有非零有限支撑整数 $k$ 都有 $k\cdot\omega(\xi)\ne0$。在任意有限坐标投影中，非恒定特征标沿正时间平移的平均趋零。由三角多项式一致逼近，每个非空开柱集都被轨道访问。因此从任意初相位出发的平移轨道在积拓扑中稠密。通过 (2) 的连续嵌入，其物理像轨道稠密于对应完整环面。这里使用的是动力学构造给出的原方程与底流的共轭。

若还需核实强解的正则性，可对坐标偏导使用其积连续性，例如由 Wiener 形式的解析收敛获得。虽然 $\omega_j$ 随 $j$ 无界，但 $\sup_j |\omega_j|/b_j\le3$，且此比的尾上确界趋零。因此对底流先仅让有限个角随时间变化，再沿每个分量用链式法则，便可一致传递导数

$$
L_\omega u_i=\sum_j\omega_j\partial_{\theta_j}u_i,\qquad
L_\omega v_i=\sum_j\omega_j\partial_{\theta_j}v_i,\qquad
|L_\omega u_i|, |L_\omega v_i|\le 3c/b_i .
$$

其理由是固定有限组偏导沿截断角轨道在紧时间区间上一致收敛，余下项由 $\sup_{j>N}|\omega_j|/b_j$ 一致控制。由正振幅下界，$\gamma L_\omega v_i/(2\sqrt{I_i})=O(i^{-6})$，并且 $\sqrt{I_i}(\omega_i+L_\omega u_i)=O(i^{-2})$。所以物理状态及其逐坐标时间导数的截断在 Hilbert 范数上一致收敛，给出 Hilbert 强时间微分。若构造已验证了坐标 Hamilton 方程及有界非线性接口，该轨道因此是相应的强原方程解。概率证明与这一步强解提升相互独立。

## 7．可复用的产品像估计

将 $j^{-2}$ 替换为任意正权 $\beta_j\to0$。对归一化箱 $X$ 使用 $d_\beta(x,y)=\sup_j\beta_j|x_j-y_j|$。设全箱连续位移的第 $i$ 坐标振幅 $\le r_i<1/2$，关于 $d_\beta$ 的 Lipschitz 常数 $\le L_i$，并且

$$
\sup_i\beta_i L_i<1,\qquad
\sum_i r_i<\infty,\qquad
\sum_i\beta_i L_i<\infty.
$$

则同一截断法表明，若好集补概率为 $\delta$，像在产品均匀箱内的补概率至多 $2\sum_i r_i+\exp(\sum_i\beta_i L_i)\delta$。若好集为空，$\delta=1$，直接用补概率 $1$。若位移只定义在非空闭好集上，先用裁剪的 McShane 延拓。

给定全箱位移和 Borel 好集时，$x\mapsto x+g(x)$ 因位移的收缩性而单射，且是从紧箱到其像的连续同胚，故接受集为 Borel。对坏集先取开超集，再应用截断与 Fatou，最后让超集概率趋于坏集概率。这里的体积界用于各归一化坐标服从均匀律的产品概率。

[有理数校核脚本](../certificates/check_product_estimates.py) 检查有限截断、加权方盒和单坐标共振切片。可测性及无穷极限由上面的论证承担。
