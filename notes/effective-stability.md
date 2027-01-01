# 修正作用量的误差与时间下界

下面证明[定量稳定定理](effective-time.md)。所有参数按该章选取，$C$ 可随行变化。记 $U=\log(1/\delta)$，将 $U$ 取得充分大。先对任一单列的强解工作，时间倍数允许在 $[1,2]$ 内变化。沿用[初始展平](jet-chart.md)的裸圆积 $\mathcal C$，只在这一次固定的物理变换后计算。

## 1　高阶修正不能破坏线性半径

记 $p_j(y)=|y_j|^2/2-c_j$，$r_j=\sqrt{2c_j}\asymp j^{-4}$，$w_j=j^8$。设
$$
 d(y)=\left(\sum_j(|y_j|-r_j)^2\right)^{1/2},\qquad
 d(y(0))\le A_0\delta,\qquad\|h\|_1\le A_0\delta .
$$
$A_0\ge1$ 由两列的逆变换和质量映射的一阶界决定，独立于所选阶数。对 $\|p(y)\|_1$ 用两个模长平方之差与 Cauchy–Schwarz，得在固定物理管内 $\|p(y)\|_1\le C d(y)$。

令 $K\ge A_0$ 是稍后确定的常数。在 $d(y)\le K\delta$ 的时间段内使用[近似守恒量](effective-transport.md)
$$
 \mathcal P_R(h,y)=p(y)+V_R(h,y),\qquad
 V_R=\sum_{d=2}^R\mathcal E\rho_d .
$$
这里 $d$ 在求和中表示权次数。取 $R\ge16$，使
$$
 C_1 A_R\le U/32 ,
 \tag{1}
$$
$C_1$ 同时覆盖系数界和漂移界中的固定常数，$A_R$ 用单调上包络。

二次修正只含 $p^2$ 型和 $h$ 型项。它是固定次数的表达式，故
$$
 \|\mathcal E\rho_2\|_{1,w}\le C(\|p\|_1^2+\|h\|_1)
                  \le C(K^2\delta^2+A_0\delta).
$$
对 $d\ge3$ 使用各自的次数界。先固定 $K$，再取充分大的 $U$，使 $CK\delta+\sqrt{A_0\delta}\le e^{-15U/32}$。由 (1) 得
$$
 \|\mathcal E\rho_d\|_{1,w}
 \le e^{C_1 d A_d}(\|p\|_1+\sqrt{\|h\|_1})^d
 \le e^{-7d U/16}.
$$
从三次起求和至多为 $2\delta^{21/16}$。因此，一旦 $\delta$ 对给定的 $K$ 足够小，
$$
 \|V_R(h,y)\|_{1,w}\le C_2\delta ,
 \tag{2}
$$
其中 $C_2$ 与 $K$、$R$ 均无关。这里分出低阶项至关重要，尤其 $h$ 在整条轨道上只是 $O(\delta)$。

## 2　累计漂移和距离估计

由[漂移余项](effective-transport.md)，在所考虑的时间段上，
$$
 \left\|\frac{d}{dt}\mathcal P_R(h,y(t))\right\|_1
 \le 2\,e^{C_1 R A_R}\left(d(y(t))+\sqrt{\|h\|_1}\right)^{R+1}
 \le 2\,e^{-7R U/16}.
$$
如有必要再增大 $U$ 使 $K\delta+\sqrt{A_0\delta}\le e^{-15U/32}$。所以到 $|t|\le e^{R U/8}$，累计漂移不超过 $2e^{-5R U/16}\le\delta^2$。
由 (2) 得
$$
 p(y(t))-p(y(0))=v+e,\qquad
 \|v\|_{1,w}\le2C_2\delta,\qquad \|e\|_1\le\delta^2 ,
 \tag{3}
$$
取 $v=V_R(h,y(0))-V_R(h,y(t))$。

要从 (3) 恢复线性距离，需要分别处理两个误差。固定一个坐标，记 $a=|y_j(t)|$，$b=|y_j(0)|$，$r=r_j$，置 $c=\sqrt{\max(0,b^2+2v_j)}$。正部函数是 $1$-Lipschitz，所以
$$
 |a-c|\le\sqrt{2|e_j|},\qquad
 |c^2-b^2|\le2|v_j|.
$$
若 $\max(b,c)\ge r/2$，则 $|c-b|\le4|v_j|/r$。若两者都小于 $r/2$，则 $|c-r|\le2|b-r|$。因此总有
$$
 |a-r|\le2|b-r|+4|v_j|/r+\sqrt{2|e_j|}.
$$
取 $\ell^2$ 范数。由 $r_j^{-1}\le Cw_j$，得到
$$
 d(y(t))\le2A_0\delta+C\|v\|_{1,w}+\sqrt{2\|e\|_1}
             \le K_0\delta .
$$
$K_0$ 与 $K$ 和 $R$ 无关。先取 $K>2K_0+A_0$，再按上述要求缩小 $\delta_*$。连续性即排除了首次到达 $K\delta$ 的可能。上述两种误差的量级分别匹配高指标加权振幅与无权模长平方，证明并未把高指标的相对作用量误差假设为小量。

## 3　按初始半径选择截断

分别按[角带代价](effective-time.md)式 (2) 取
$$
 R=\left\lfloor
 \begin{cases}
 c_0\log U\,(\log\log U)^{p_0},&{\rm I},\\
 c_0 U^\beta,&{\rm IIa},\\
 \exp(c_0 U^{\beta/(1+\beta)}),&{\rm IIb}.
 \end{cases}\right\rfloor
$$
$c_0>0$ 为足够小的固定常数。I 中 $\log(e+R)\sim\log\log U$。所以 $C R/[\log(e+R)]^{p_0}\le(\log U)/2$，(1) 随即成立。IIa 中 $R^{1/\beta}\le c_0^{1/\beta} U$，额外的 $\log(e+R)$ 是 $o(U)$。IIb 中 $[\log(e+R)]^{1+1/\beta}\sim c_0^{1+1/\beta}U$。因此在三种情形中都能同时满足 (1) 和 $R\ge16$。

把 $R$ 代回 $e^{R U/8}$ 即得定理中的三个下界，取整仅需相应减小 $c$。在这段时间上，固定物理变换与其逆的 Lipschitz 界、两列的分组旋转等变性及[静态流的延拓与逼近](jet-flow.md)，将单列估计送回最初的强解及温和解。$\delta$ 一经固定，近似积分的阶数和时间端点即固定，强解逼近所用的截断不会改变它们。距离常数对所有这些阶数一致。

对于[显式非局部模型](full-example.md)，还可在抽到好中心后，让法向第 $l$ 个物理坐标增加 $\delta\zeta_l/(4l^{3/2})$，其中 $|\zeta_l|=1$，切向不变。
 这个偏移的 $\ell^2$ 范数小于 $\delta$，并且
$$
 \sum_{l\ge1}(1+l)\frac{\delta^2}{16l^3}<\infty,\qquad
 \sum_{l\ge1}l^2\frac{\delta^2}{16l^3}=\infty .
$$
原中心在双强域中，故偏移后的初态属于 $D(W^{1/2})$，却不属于 $D(A^{1/2})$。即便此时裸二次能量不是有限实数，临界二次型的质量导数仍有意义，定理给出的三个时间下界照常适用于相应的模型。

