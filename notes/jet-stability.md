# 从有限坐标变分到全空间稳定

先对单列的强解证明[任意幂次稳定定理](jet-theorem.md)。固定 $N\ge1$，取 $R=2N+5$。用[有限阶正规形](jet-normal.md)的物理坐标变换，连同初始展平，记合成为 $z=\mathcal B_h(y)$。在图域中，忽略与 $y$ 无关的常数，能量具有形式
$$
 \begin{aligned}
 H_h\circ\mathcal B_h(y)
    &=\sum_j(\omega_j+\Delta_j(h))p_j(y)+Z(h,p(y))+\mathcal R(h,y),\\
 p_j(y)&=|y_j|^2/2-c_j,\qquad r_j=\sqrt{2c_j},\qquad
 \mathcal C=\{x:|x_j|=r_j\}.
 \end{aligned}
 \tag{1}
$$
$Z$ 是不依赖角的有限和，关于 $p$ 的系数为 $\ell^1$ 上的有界多线性型。$\mathcal R$ 在 $h=0$ 和 $\mathcal C$ 的统一乘积邻域中光滑，任一固定阶的导数一致有界。这里及下文的一致性均指固定 $\varepsilon,R$ 和全部保留参数。$\mathcal B_0$ 将 $\mathcal C$ 恰送到中心单列图。$\mathcal B_h$ 与逆在相应管内对 $h$ 和物理变量有统一的一阶界，均保持图域。

## 1　消失条件传到全部物理方向

在[薄域](jet-chart.md)中，$\mathcal R$ 的 $p,h$ 混合 Taylor 系数在权次数 $r+2s\le R$ 时都为零。这个结论对每个角成立。我们证明对每个 $x\in\mathcal C$ 有
$$
 D_y^rD_h^s\mathcal R(0,x)=0\qquad(r+2s\le R).
 \tag{2}
$$

首先把 $y$ 限于从 $x$ 只改变一个给定有限坐标集的情形。各活动半径严格正，所以在这个有限维切片上的某个邻域内可以使用光滑极坐标，且 $\|p\|_{1,w}$ 任意小。固定任意 $s$ 个 $h$ 方向，链式法则将 $r$ 阶物理导数写成若干项。每项涉及至多 $r$ 次 $p$ 导数，以及若干次角导数。相应低阶系数关于角恒为零，所以这些角导数也为零。由此 (2) 在有限坐标方向上成立。因 $\mathcal R$ 在物理空间中已经光滑，取有限截断逼近每一个 Hilbert 方向即可。整个推理只传递零等式，不要求各个极坐标邻域的半径有共同正下界。

取任意实有界列 $\eta$，$\|\eta\|_\infty\le1$。定义
$$
 \mathcal A_\eta(h,y)=D_y\mathcal R(h,y)[i\eta y].
$$
在同一个管中，该函数的各固定阶导数对 $\eta$ 一致有界。它也满足 (2)。实际上，$e^{it\eta}\mathcal C=\mathcal C$，所以 (2) 经这个有界线性旋转预合成后仍成立。对 $t$ 在零点求导即得所需结论。这里允许 $\eta$ 有无穷支撑。

## 2　一个带参数的 Taylor 估计

记 $d(y)=\operatorname{dist}(y,\mathcal C)$。同相点是最近点，故
$$
 d(y)^2=\sum_j (|y_j|-r_j)^2.
$$
设 $x$ 为一个这样的同相点，$\sigma=d(y)+\sqrt{\|h\|_1}>0$。写 $y=x+\sigma v$，$h=\sigma^2 b$，则 $\|v\|\le1$、$\|b\|_1\le1$。
对一元函数 $u\mapsto\mathcal A_\eta(u^2 b,x+u v)$ 在 $u=0$ 作 Taylor 展开。直到 $R$ 阶的每一项都由 (2) 的对应权次消去，余项由统一导数界控制。于是
$$
 \sup_{\|\eta\|_\infty\le1}|\mathcal A_\eta(h,y)|
 \le K_R\left(d(y)+\sqrt{\|h\|_1}\right)^{R+1}.
 \tag{3}
$$
$\sigma=0$ 已包括在 (2) 中。此时即使 $y$ 有无穷多个零坐标，(3) 的右端也不需补上逐角半径的倒数。

在图域强解上，$I(y)$ 是 $\ell^1$ 值的 $C^1$ 曲线。对 (1) 中的两项纯作用量能量，沿 $i\eta y$ 的微分都为零，包括无界的对角项。故在本书的辛约定下
$$
 \frac{d}{dt}\sum_j\eta_j I_j(y(t))=-\mathcal A_\eta(h,y(t)).
$$
若原方程乘了 $\alpha$，右端同乘 $\alpha$。积分后对 $\eta$ 取上确界，对正负时间均得
$$
 \|I(y(t))-I(y(0))\|_1
 \le 2K_R |t|
 \sup_{\tau\text{ 在 }0\text{ 与 }t\text{ 之间}}
       \left(d(y(\tau))+\sqrt{\|h\|_1}\right)^{R+1}.
 \tag{4}
$$
不需要选择关于时间变化的符号函数，也不对无界线性能量沿弱轨道求导。

## 3　直接比较振幅，保住线性距离

由初态的距离、参数偏差及坐标变换的逆界，取统一的 $A_0\ge1$ 使
$$
 d(y(0))\le A_0\delta,\qquad \|h\|_1\le A_0\delta .
$$
只要 $d(y(\tau))\le2A_0\delta$，且 $\delta\le1$、$|t|\le\delta^{-N}$，(4) 给出
$$
 \|I(y(t))-I(y(0))\|_1
 \le K'_R\delta^{(R+1)/2-N}=K'_R\delta^3 .
$$
由
$$
 \begin{aligned}
 |d(y(t))-d(y(0))|
 &\le\left(\sum_j (|y_j(t)|-|y_j(0)|)^2\right)^{1/2}\\
 &\le\sqrt{2\|I(y(t))-I(y(0))\|_1},
 \end{aligned}
$$
取足够小的 $\delta_N$ 即得 $d(y(t))\le3 A_0\delta/2$。第二行使用了非负实数的 $(a-b)^2\le|a^2-b^2|$。这里控制的是作用量相对初值的变化。若只控制相对于中心作用量的偏差之和，初值本身可能已有 $O(\delta)$ 的偏差，直接开平方就会损失半个幂次。

连续性排除首次达到 $2A_0\delta$ 的时刻。单列物理方程的线性主部静态自伴，非线性在对应工作管内有统一的值界与一阶界。这就排除了在管内的有限时间终止。具体地，乘自由逆群后的解在有限端点前 Lipschitz，故有物理极限。初值足够靠近中心时，估计保证极限仍在开工作管内。图域传播可由时间差商线性积分方程的 Gronwall 界得到，或直接使用[静态流的延拓](jet-flow.md)。反向时间相同。

将 $y(t)$ 与一个同相裸点 $x$ 比较，物理空间内与中心图的距离至多为
$$
 \|\mathcal B_h(y(t))-\mathcal B_0(x)\|
 \le C\big(d(y(t))+\|h\|_1\big)\le C_N\delta .
$$
两个单列的估计合并，扣回的块旋转不改变到第一列图的距离，再施加 $\Psi$，得到双强域上的结论。[分数域传播](jet-flow.md)给出该结论向所述温和解的传递。若预先要求更高次的作用量变化界，只要相应提高正规形的有限阶数，(4) 也能给出所需的额外幂次。此时比较的是相应阶数变换后的作用量。

