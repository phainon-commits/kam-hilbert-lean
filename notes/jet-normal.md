# 薄域中的有限阶 Hamilton 正规形

沿用[任意幂次稳定定理](jet-theorem.md)和[薄域坐标](jet-chart.md)。这里对其中任一列振子工作。参数 $h$ 冻结，属于 $\ell^1$，切向情形取 $h=0$。记 $p_j(y)=|y_j|^2/2-c_j$，$c_j\asymp j^{-8}$，$w_j=j^8$，裸环面为 $\mathcal C=\{p=0\}$。在实薄域 $\|p\|_{1,w}<\rho$ 内以 $\theta$ 表示相位。忽略与状态无关的常数，拉直后的 Hamilton 量具有形式

$$
Q_h(y)+B(h,y),\qquad
Q_h(y)=\sum_j\big(\omega_j+\Delta_j(h)\big)p_j(y).
$$

$Q_h$ 定义在裸谱的形式域上，$B$ 在全物理 Hilbert 邻域光滑。设 $\|v\|_{\infty,1}=\sup_j |v_j|/(1+j)$，则 $\Delta(0)=0$，$\Delta$ 在此范数下有各固定阶的统一导数界。薄域 Taylor 展开中给 $p$ 权一、$h$ 权二。次数 $d$ 的项为若干 $2s+r=d$ 的项之和，每项对 $p$ 有 $r$ 重、对 $h$ 有 $s$ 重。$B$ 从次数二起，其每个有限 Taylor 系数在正角带上是 Wiener 函数，取值于 $\ell^1(p),\ell^1(h)$ 上的有界多线性张量。薄域的 Taylor 余项以 $\|p\|_{1,w}$ 和 $\|h\|_1$ 控制。这些性质来自前一章的展平公式。

固定整数 $R\ge2$。下文构造全物理空间中的光滑辛变换 $\mathcal T_h$，使拉回后的 Hamilton 量为

$$
Q_h(y)+\sum_{d=2}^R N_d(p(y),h)+\mathcal R_R(h,y),
$$

其中 $N_d$ 与角无关，$\mathcal R_R$ 在薄域的全部权次数至多 $R$ 的 Taylor 系数为零。$\mathcal T_0$ 逐点固定 $\mathcal C$，且变换与逆均保持强域。所有界可对同一保留图族统一。

## 1　张量同调与物理生成元

对角模 $k$ 写 $L(k)=\sum_j b_j|k_j|$。设某一次数 $b$ 的系数为 $B_b$。用原振子的非共振频率 $\omega$，取零平均解

$$
\partial_\omega G_b=B_b-\langle B_b\rangle,\qquad
\widehat G_b(k)=\frac{\widehat B_b(k)}{i\,k\cdot\omega}\quad(k\ne0).
$$

[布鲁诺乘子界](bruno.md)在任意固定正缩带后控制此反演。反演逐模只乘一个标量，所以在多线性张量范数中有同样的界，且保留共轭对称性。$G_b$ 是实的齐次多项式，权次数为 $b$。

角导数可取值于 $\ell^1_w$。在 Fourier 模 $k$ 上，代价为 $\sum_j w_j|k_j|$，由 $b_j\ge1$ 和 $\log(e+j)=o(b_j)$ 吸收于任意给定的正缩带。同理，$\partial_\omega$ 和 $\partial_{\Delta(h)}$ 的代价分别为 $|k\cdot\omega|$ 和 $|k\cdot\Delta(h)|$。频率及 $\Delta$ 的各固定阶参数导数至多多项式增长，故这些代价也可用正缩带支付。这里的除法始终用 $k\cdot\omega$。

取[物理展平](physical-flatten.md)的角模延拓 $E_k(y)$。将 $G_b$ 的每个 Fourier 张量作用于 $p(y),h$，再乘 $E_k(y)$ 后求和，并在所用统一有界球外加光滑球截断，记为 $\widehat G_{b,h}(y)$。球截断在所选管上等于一。$y\mapsto p(y)\in\ell^1$ 是光滑二次映射。$E_k$ 的每个固定阶 Hilbert 导数只需支付 $L(k)$ 和活动指标半径倒数的固定次幂。因为 $c_j\asymp j^{-8}$，这些代价也由正带吸收。故级数在截断球上连同任意固定阶的 $(h,y)$ 导数绝对一致收敛，生成光滑实 Hamilton 量。其向量场全局有界，且在小参数球内有一致 Lipschitz 界。记双向流为 $\Phi_{b,h}^{s}$。在 $h=0$ 时，$b\ge2$ 使生成元及其一阶物理微分在 $\mathcal C$ 上均为零，所以整条同伦逐点固定 $\mathcal C$。

## 2　强域与无界二次型

写 $\nu(h)=\omega+\Delta(h)$、$U_h(t)=\operatorname{diag}(e^{it\nu_j(h)})$。对实 $t$ 有

$$
E_k(U_h(t)y)=e^{it k\cdot\nu(h)}E_k(y),\qquad p(U_h(t)y)=p(y).
$$

因此 $\widehat G_{b,h}\circ U_h(t)$ 在 $(t,h,y)$ 上光滑。在有界实时间内，每个固定阶混合导数只给角模增加有限个多项式因子。这里的光滑性是生成元的性质，用实旋转的逐模恒等式证明。于是共轭流 $U_h(-t)\Phi_{b,h}^{s}U_h(t)$ 是这族生成元的 Hamilton 流，关于 $(t,h,y)$ 有相应的光滑和统一导数界。

$\nu_j(h)=j^2+O(1+j)$，其强域与 $D(\operatorname{diag}(j^2))$ 相同。对强域初值，在 $t=0$ 处对

$$
U_h(t)\Phi_{b,h}^{s}(y)
=\big(U_h(t)\Phi_{b,h}^{s}U_h(-t)\big)(U_h(t)y)
$$

求导，可知 $\Phi_{b,h}^{s}(y)$ 仍在强域。右端的导数由 Hilbert 微分和共轭流的时间导数组成，故流对强域图范数连续。逆流给出反向包含。

沿强域轨道可对 $Q_h$ 求导。二次增量中的余项为 $\frac12\operatorname{Re}\langle v,\operatorname{diag}(\nu(h))v\rangle$，其中 $v$ 是轨道增量。因为 $v=O(|\Delta s|)$ 且 $\operatorname{diag}(\nu(h))v\to0$，该项为 $o(|\Delta s|)$。在 $X_G=i\nabla G$ 的约定下，积分得到

$$
Q_h(\Phi_{b,h}^{1}(y))-Q_h(y)
=-\int_0^1
\left.\partial_t(\widehat G_{b,h}\circ U_h(t))(\Phi_{b,h}^{s}(y))\right|_{t=0}\,ds .
$$

右端在全 Hilbert 管内关于 $(h,y)$ 光滑，构成无界二次型差的物理延拓。若从形式域读这个等式，[实旋转的形式域论证](rotating-chart.md)也适用。共轭流的有界时间导数给出旋转差分中一个 $O(|t|)$ 项；其余项由 $U_h(t)y-y$ 控制。以 $dt/t^2$ 积分平方差可知流和逆保持形式域，含混合一阶空间微分的同一估计给出形式域连续性，故强域恒等式可由稠密性传递。

## 3　薄域内的精确流

先在 $\ell^\infty$ 的实角位移与 $\ell^1_w$ 的作用量变量上解方程

$$
\dot\theta=\partial_p G_b,\qquad
\dot p=-\partial_\theta G_b .
$$

每次从给定积角起步，用有界实位移作局部变量。正带上的绝对和及张量界给出光滑向量场，作用量速度属于 $\ell^1_w$。若 $\sigma=\|p\|_{1,w}+\sqrt{\|h\|_1}$ 小，则右端分别为 $O(\sigma^{b-1})$ 和 $O(\sigma^b)$。取较小的初始薄域与参数球，可使 $|s|\le1$ 内的路径留在预定薄域，包括逆时方向。由于 $|p_j|/c_j\le C\|p\|_{1,w}$，每个坐标都留在径向截断的平台内，整条路径也留在球截断的平台内。

将此解送回 $y_j=\sqrt{2(c_j+p_j)}\,e^{i\theta_j}$。它在 Hilbert 空间为 $C^1$，因为 $\dot p_j/\sqrt{c_j+p_j}$ 的模由 $C\sqrt{c_j}\,\|\dot p\|_{1,w}$ 控制，角速度有统一上界，而 $\sum_j c_j<\infty$。在平台上的每个有限坐标方向，物理生成元的导数就是角作用量生成元的导数。角模级数的物理 $C^1$ 收敛及有限坐标方向的稠密性把等式传给整个 Hamilton 向量场。于是由 Hilbert 常微分方程的唯一性，这条路径恰为 $\Phi_{b,h}^{s}$ 的物理轨道。后续薄域计算因此使用真实的拉回。

## 4　分次递推

对薄域函数记 $\mathcal L_G B=DB[X_G]$。对两个有限次数的齐次系数，

$$
\mathcal L_G B
=\langle\partial_\theta B,\partial_p G\rangle
-\langle\partial_p B,\partial_\theta G\rangle .
$$

角导数为 $\ell^1$ 值，$p$ 导数为 $\ell^\infty$ 值，收缩绝对收敛。Fourier 卷积与角导数的乘子界给出较窄带上的张量范数界。如果 $G$ 次数为 $b$，$B$ 次数为 $d$，则这个括号次数为 $b+d-1$，因为只对一个 $p$ 因子求导，参数 $h$ 冻结。对二次型的薄域表达式有

$$
\mathcal L_{G_b} Q_h=-\partial_\omega G_b-\partial_{\Delta(h)}G_b .
$$

第二项至少为 $b+2$ 次，因 $\Delta(0)=0$ 且 $h$ 权二。它的每个有限 Taylor 系数仍按张量与角模估计。

有限 Lie 计算可以用确切的缩放说明。令 $S_\sigma(\theta,p,h)=(\theta,\sigma p,\sigma^2h)$。在薄域角作用量方程中，齐次性给出

$$
\Phi_b^s(S_\sigma(\theta,p,h))
=S_\sigma\big(\Phi_b^{s\sigma^{b-1}}(\theta,p,h)\big).
$$

此式中的流把 $h$ 当作不变坐标。右端可在未缩放的薄域方程中取短时流。沿缩放路径，$B$ 的有限 Taylor 余项仍为 $O(|\sigma|^{R+1})$，因为未缩放的 $p,h$ 在有界集内。对显式的各阶 Taylor 多项式，按短时间 $s\sigma^{b-1}$ 对流取有限 Taylor 展开，每求一次时间导数便施加一次 $\mathcal L_{G_b}$。对 $Q_h$，先使用第 2 节的差积分，再用同一短时间展开，并将 $\Delta(\sigma^2h)$ 作有限参数展开。这样得到新的权次数至 $R$ 的系数

$$
\left[
\sum_{m\ge0}\frac{\mathcal L_{G_b}^{m} B_{\le R}}{m!}
-\sum_{m\ge0}\frac{\mathcal L_{G_b}^{m}
             (\partial_{\omega+\Delta(h)}G_b)}{(m+1)!}
\right]_{\le R}.
$$

括号表示仅取 Taylor 次数至 $R$，两处求和按次数截断。这个公式只用有限时间 Taylor 公式及其余项。变换后的物理余项本身光滑，代入有限个作用角偏移或薄域变量的光滑图后，标量缩放展开唯一，故上述多项式确为其薄域 Taylor 系数。

在第 $b$ 步之前，次数小于 $b$ 的项已与角无关。$B$ 从次数二起，故它的括号修正从 $b+1$ 次起。二次型差的唯一 $b$ 次项是 $-\partial_\omega G_b$，恰将 $B_b$ 替换为 $\langle B_b\rangle$。低次系数保持，所有所需高次系数仍有正带上的张量界。每一步只作有限次卷积、取导、反演及参数 Taylor 展开。可在该步的输入与输出带之间给这些操作分配有限个正损耗，例如令输出带为输入带的一半。做到固定 $R$ 后仍有正带宽。

## 5　组合与统一邻域

按 $b=2,\ldots,R$ 依次拉回，物理变换为 $\mathcal T_h=\Phi_{2,h}^{1}\circ\cdots\circ\Phi_{R,h}^{1}$。每一步所得的无界二次型差以光滑函数加入余项。最后的角无关多项式用 $p(y)$ 直接定义在物理空间，因此相减所得 $\mathcal R_R$ 在全 Hilbert 管内光滑，并具有所述的薄域消失阶。

各次小除数只用保留环面的原频率和给定下界。常数可依 $R$、固定的 $\varepsilon$ 及两列的原非共振常数。给定这些数据，所有张量界、平台和缩带可在同一保留图族上统一。每个单步流在 $h=0$ 逐点固定裸环面，且其变换和逆有统一的 Hilbert 微分与参数导数界。因此通过有限次缩小物理管和参数球，可令所有中间轨道留在各自的定义域内。特别地，$\mathcal T_0$ 逐点固定 $\mathcal C$，$\mathcal T_h^{\pm1}$ 在 $\mathcal C$ 上只移动 $O(\|h\|_1)$。

[稳定估计](jet-stability.md)将这个薄域消失阶传给真正的物理 Hilbert 余项，再控制初值附近的作用量漂移。
