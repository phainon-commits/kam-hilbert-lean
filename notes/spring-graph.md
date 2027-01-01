# 振幅与耦合强度的共同估计

沿用[位移链定理](spring-theorem.md)。本章给出一个略灵活的判据。它分开处理三次、四次以及更高次数的余项。这样可以看出对振幅有影响的是哪一组系数。

## 1　分次的余项界

写 $\bar a_i=e^{-8(\sigma_i-1)}$，$a_i=\eta\bar a_i$，$A=\operatorname{diag}(a_i)$，$0<\eta\le1$。令 $J_i$ 为[两次消去](spring-cubic.md)之后的作用量。能量为
$$
 \begin{aligned}
 H_\sharp&=\sum_i\mu_i J_i+N(J)+R_3+R_4+R_{\ge5},\\
 N(J)&=\tfrac12\sum_i J_i^2+\sum_i E_i(J_i)+Z(J).
 \end{aligned}
$$
$E_i$ 从作用量三次起，在统一小盘上有共同的解析界。$Z$ 是作用量二次式，$H_0=Z''$ 的指数行列和至多为 $C|\varepsilon|$。$R_3$、$R_4$ 的每个单项都满足 $n<N_*$ 或 $d>n^{1/4}$，其中 $n$ 是支撑最小位置，$d$ 是直径，$N_*$ 是固定门槛。设三个余项在某固定 $B,c>0$ 下的锚定绝对系数和各以 $b_3,b_4,b_5$ 为上界。这里 $b_5$ 包括所有高阶。定义
$$
 \mathcal D_\eta=b_3/\sqrt\eta+b_4+\sqrt\eta\, b_5 .
 \tag{1}
$$

对任意预定大常数 $B_0$，先取 $\eta_0$ 足够小。则第 117 章式 (2) 对 $R=R_3+R_4+R_{\ge5}$ 成立，使用此处的 $r_i=\sqrt{a_i}$、$w_i=a_i^{-1}$，右端为 $C\mathcal D_\eta$。确切地，设 $S$ 为单项位置集合，$j_*=\max S$、$m_i=\alpha_i+\beta_i$、$m=\sum_i m_i$。左端是
$$
 \sum_{\alpha,\beta}|R_{\alpha\beta}|B_0^m j_*^8 w_{j_*}^2 B(S)^{12}
      e^{4s_0(d+\sum_i m_i\sigma_i)}\prod_i r_i^{m_i},
$$
$B(S)=\max_{i,j\in S}a_i/a_j$ 与 $\eta$ 无关。

证明时先取出 $\eta^{m/2-2}$。在 $m=3,4$ 上它分别为 $\eta^{-1/2},1$。三次情形按最小位置 $n$ 分组，多出的因子至多为 $C n^8 e^{C\sigma_n-cd/2}$。当 $n\ge N_*$ 时由长距离条件使其可和，有限头部用固定常数。四次同理。对 $m\ge5$ 有
$$
 (e^4 B_0)^m \eta^{m/2-2}\le C_{B,B_0}\sqrt\eta\, B^m
$$
只需 $\sqrt{\eta_0}e^4 B_0\le B$。第 117 章证明中剩余的 $n^8 e^{-3\sigma_n}$ 可和界不变。这里可以先把实坐标展开成独立的复共轭坐标，所增加的每次固定常数用再缩一次 $B$ 吸收。

## 2　非线性的中心反演

令 $p^0=A^{-1}J^0$，中心方程 $\nabla N(J^0)=A(1+\xi)$ 等价于
$$
 p^0=1+\xi-\mathcal B(p^0),\qquad
 \mathcal B_i(p)=\big(A^{-1}H_0 A p\big)_i+
                        E_i'(a_i p_i)/a_i .
 \tag{2}
$$
$|p_i|\le3$ 上末项及其关于 $p_i$ 的任意固定阶导数均为 $O(a_i)$，由统一盘上的 Taylor 级数直接得到。$A^{-1}H_0 A$ 与 $\eta$ 无关的尺度比只损失一小部分指数。因此 $\mathcal B$ 的上确界范数与它在 $\ell^\infty,d_2$ 及可和差中的 Lipschitz 常数均至多为 $C(\eta+|\varepsilon|)$。

固定 $\xi$ 在扩大盒中，在以 $1+\xi$ 为中心、半径 $1/12$ 的上确界闭球上作 (2) 的压缩。由此
$$
 2/3\le p_i^0\le7/3,\qquad
 |\Delta p_i^0|\le C i^2 d_2(\xi,\xi').
$$
此处 $\eta_0$ 与线性耦合门槛可先固定。中心由逐步积连续的迭代一致收敛给出。

## 3　场和截断中的一致性

令 $J=J^0+\gamma A y$，写 $\varphi=\theta+u$。扣去 $\Omega=\mu+A(1+\xi)$ 后，作用量函数贡献的角速度为
$$
 \gamma(1+H_0)Ay+
    \left(E_i'(J_i^0+\gamma a_i y_i)-E_i'(J_i^0)\right)_i.
 \tag{3}
$$
第二项除以 $a_i$ 后的表达为
$$
 \gamma y_i\int_0^1 E_i''\big(a_i(p_i^0+t\gamma y_i)\big)\,dt.
$$
在 $|p_i^0|\le 7/3$、$|y_i|\le 1/4$ 上，被积函数的绝对级数及两个 $y_i$ 导数是 $O(a_i)$。再对中心作一次差分至多花 $C a_i i^2 d_2$。这里 $\sum_i i^2 a_i\le C\eta$。代入整图时，每个因子都与外位置 $i$ 相接，标记长度的加法界保持。故相应的一、二阶场导数在绝对和理想的速度范数中至多为 $C\gamma\eta$，包含 $\gamma$ 倍参数差商。对于零阶场，前面的 $y_i$ 给出图上所需的可和性，且 $y=0$ 时这一项完全消失。

第 1 节的结论配合第 117 章式 (3)、(4) 给出 $R$ 的零至二阶场导数的速度范数上界 $C\mathcal D_\eta/\gamma$。因此在第 118 章的记号下，初始误差及相对扭转满足
$$
 e_0\le C\mathcal D_\eta/\gamma^2,\qquad
 |A^{-1}\mathcal B_{12}/\gamma-1|_{0,3}
      \le C(\eta+|\varepsilon|+\mathcal D_\eta/\gamma^2).
 \tag{4}
$$
这里 $\mathcal B_{12}$ 表示场线性化的右上块，与式 (2) 的中心修正函数分开使用。

取 $i(k)=\min\operatorname{supp}k$。保留的条件使用
$$
 |k\cdot\Omega|\ge\gamma a_{i(k)}/D(k).
$$
第 115 章的除数证明涉及 $a_i/a_{i(k)}$，参数差分涉及同一比值再乘 $J(T)^2$，故 $M(T)$、Bruno 缩带和所有低模反演费用可以共同取定。正向频率满足 $|\Omega_i|\le C i^2$，常数也一致。第 116 章的 $B(S)$ 和标记直径不受 $\eta$ 缩放影响。这是采用相对速度估计的另一项好处。

按[带权迭代](pure-newton.md)取小性门槛 $\delta_0>0$。在 $\eta_0$ 及 $|\varepsilon|$ 充分小、$0<\gamma\le\gamma_0$ 且 $\mathcal D_\eta/\gamma^2\le\delta_0$ 时，整图及所有实际角差商估计均成立，常数可与 $\eta$ 无关。由第 123 章，三个 $b$ 均可取 $C|\varepsilon|$，于是
$$
 \gamma=C_1\sqrt{|\varepsilon|/\sqrt\eta}
$$
满足要求，只需先放大 $C_1$ 再取 $|\varepsilon|\le c_0\sqrt\eta$。若 $P$ 无三次项，线性变换与单振子的原点切恒等变换均不引入三次项，第一步三次消去为空，$b_3=0$。此时 $\gamma=C_1\sqrt{|\varepsilon|}$，扰动门槛与 $\eta$ 独立。

