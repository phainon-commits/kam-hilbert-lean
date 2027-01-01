# 在物理 Hilbert 空间中展平切向环面

取[联合定理](autonomous-normal.md)中零法向截面的切向环面。沿用[截断积分](truncation.md)和[无限维固定频率归约](bruno.md)的切向 Hamilton 量 $H_t$、作用量权及角 Wiener 范数。本章取有界裸频率，并对满足 $\log(e+j)=o(b_j)$ 的角权工作。这个条件已由截断积分推出。因为 $\Phi(t)=o(t)$，取仅第 $j$ 位为 $1$ 的模式，得到 $A_t\log j\le\Phi(b_j)=o(b_j)$。

把 $\mathcal X=\ell^2(\mathbb C)$ 看作实 Hilbert 空间，采用原辛形式。可以缩小扰动门槛，使下列构造在保留的切向参数上使用统一的正带宽和小性界。具体地，可预先放大 $\gamma_t/\sqrt{|\varepsilon|}$，使图修正小于预留带宽。固定一个这样的参数，写环面为
$$
z_{*,j}(\theta)=\sqrt{2I_j(\theta)}\,e^{i(\theta_j+u_j(\theta))},
\qquad I=I^0+\gamma_t v .
$$
存在正半径 $r_j\asymp j^{-A_t/2}$ 及实 $C^\infty$ 辛变换 $\mathcal F$，将裸积环面
$$
x_j(\theta)=r_j e^{i\theta_j},\qquad
\mathcal C=\{x(\theta):\theta\in\mathbb T^{\mathbb N}\}
$$
按原来的底角参数送到实际环面，即 $\mathcal F(x(\theta))=z_*(\theta)$。设 $c_j=r_j^2/2$，并用 $I_j(y)=|y_j|^2/2$ 表示裸物理作用量。在 $\mathcal C$ 的 Hilbert 邻域中有
$$
H_t(\mathcal F(y))=h_*+\sum_j\omega_j(I_j(y)-c_j)+R(y),
\qquad R|_{\mathcal C}=0,\quad DR|_{\mathcal C}=0 .
$$
这里 $DR$ 是对完整实 Hilbert 变量的微分。

## 1　反解实际角和求径向势

设切向修正 $u,v$ 与一阶角导数在宽 $h$ 的角带中满足原预算。取固定的 $s<h$ 和 $0<\rho<h-s$，把 $\|u\|_h$ 缩到至多 $\rho$，并保持 $\|Du\|_h<1/16$。对 $0\le t\le1$，令 $F_t(\theta)=\theta+tu(\theta)$。其逆写为 $\varphi+w_t(\varphi)$，由以下 Wiener 空间中的收缩给出
$$
w_t=-t u\circ(\mathrm{id}+w_t),\qquad \|w_t\|_s\le\rho.
$$
范数取原切向状态权。对每个角模，$e^{ik\cdot w_t}$ 的 Wiener 因子至多 $e^{\rho L(k)}$，因为 $\|k\cdot w_t\|_s\le L(k)\rho$。这给出自映射界。两个候选之间沿线段用 $Du$ 得到相同缩带下的收缩界。所有这些界对 $t$ 一致，故 $w_t$ 随 $t$ 在 Wiener 范数中连续。由此
$$
U_t=u\circ F_t^{-1},\qquad
\partial_t F_t(\theta)=U_t(F_t(\theta))
$$
定义了同一正带内的真实角速度。特别地 $F_1$ 正是实际角映射。

记 $J(\varphi)=I(F_1^{-1}(\varphi))$。在该带上 $J-I^0$ 取值于原加权作用量空间。各向同性给 $D_\varphi J$ 对称。具体地，令 $A_1=\mathbf1+Du$、$B_1=Dv$，原切向拉回恒等式是 $A_1^T B_1=B_1^T A_1$。反解角后，$D_\varphi J=\gamma_t B_1 A_1^{-1}$ 在对应原角处取值，所以对称。这里用的是有限坐标方向上的导数等式，矩阵乘积由加权绝对和定义。

取 $c_j=\langle J_j\rangle$。对每个 $k\ne0$，取 $k_{\ell(k)}\ne0$，并在 $k,-k$ 上选同一指标。定义
$$
\widehat f_k=\frac{\widehat J_{\ell(k),k}}{i k_{\ell(k)}},
\qquad \widehat f_0=0 .
$$
对称性给 $k_i\widehat J_{j,k}=k_j\widehat J_{i,k}$，所以 $\partial_j f=J_j-c_j$。整数分母的模至少为一，$f$ 有同一正带中的 Wiener 界，并保留共轭对称性。由作用量预算，$c_j\asymp a_j$，$|J_j-c_j|\le C\gamma_t a_j$。取 $r_j=\sqrt{2c_j}$。在扰动足够小时，下面的整条连接路径都满足 $I_j/c_j\in[3/4,5/4]$，其中
$$
I_j=c_j+\sigma(J_j(\varphi)-c_j),\qquad 0\le\sigma\le1 .
$$

## 2　逐角模向物理空间平滑延拓

取实光滑截断 $\chi$，值在 $[0,1]$，支撑紧含于 $(0,\infty)$，在 $[3/4,5/4]$ 的邻域等于一。给每个有限支撑角模 $k$ 定义
$$
E_k(y)=\prod_{j\in\operatorname{supp} k}
 \chi\big(|y_j|^2/r_j^2\big)
 \left(\frac{y_j}{|y_j|}\right)^{k_j}.
$$
在对应 $y_j=0$ 时，该因子按零延拓。负指数取单位复数的负整数幂。空乘积为一。每一项只截断其支撑中的坐标，因此是 Hilbert 空间上的光滑柱函数。

对任一固定阶 $m$，将单因子的平面变量以 $r_j$ 缩放。其在截断支撑上的单位相位导数至多付 $C_m(1+|k_j|)^m$，而回到物理变量付至多 $r_j^{-m}$。乘积求导只作用于至多 $m$ 个因子，未被微分的因子模至多为一。于是对 $k\ne0$，
$$
\sup_y\|D^m E_k(y)\|\le
C_m(1+L(k))^m\max_{j\in\operatorname{supp} k}r_j^{-m}.
$$
这里每个方向在单坐标上的模不超过其 Hilbert 范数，且 $\sum_{j\in\operatorname{supp}k}(1+|k_j|)\le2L(k)$。由于 $r_j^{-1}\le Cj^{A_t/2}$ 及 $\log(e+j)=o(b_j)$，对每个 $\eta>0$，右端可由 $C_{m,\eta} e^{\eta L(k)}$ 控制。常数对保留参数一致。

对任意 Banach 空间值角 Wiener 函数 $F$，定义
$$
\mathcal E F(y)=\sum_k \widehat F_k E_k(y).
$$
取 $\eta$ 小于输入的正带宽，级数及每阶 Fréchet 导数都在实 Hilbert 空间一致绝对收敛。故 $\mathcal E F$ 光滑，各阶导数由相应的 Wiener 范数统一控制。对原图的参数族，每个有限模只用有限个连续变化的半径，导数的统一尾界将这种连续性传给延拓。实系数的共轭对称性由 $E_{-k}=\overline{E_k}$ 保留，线性关系也保留。在全部相关比值处于平台的点，延拓值等于角函数值。此构造不需要保持乘积。尤其，无限多个平台条件的交未必包含 Hilbert 开集，下面只在指定路径上使用逐项的径向导数为零。

## 3　两个 Hamilton 流与能量的消失阶

第一段是以 $t$ 为同伦时间的 Hamilton 流，生成元为
$$
\mathcal H_t^{\rm ang}(y)
=\sum_j (I_j(y)-c_j)(\mathcal E U_t)_j(y).
$$
映射 $y\mapsto (I_j(y))_j$ 是从实 Hilbert 空间到 $\ell^1$ 的连续二次映射，$c\in\ell^1$。延拓速度是光滑有界的 $\ell^\infty$ 值函数。因此这个配对定义了光滑 Hamilton 量，导数在有界球内受统一控制。可在两个指定路径所在的统一有界球外加光滑的径向截断，使两段 Hamilton 流在所用时间内存在，并使逆流也有相同的光滑界。该截断在稍大的球上恒为一。

在裸环面上 $I_j=c_j$，求微分时含有 $I_j-c_j$ 的项全部消失，余下 $\sum_j(U_t)_j\,dI_j$。在原辛约定下，作用量保持 $c$，角满足 $\dot\varphi=U_t(\varphi)$。因此第一段流恰送 $x(\theta)$ 到作用量 $c$、实际角 $F_1(\theta)$ 的点。

第二段用时间无关的生成元 $-\mathcal E f$。沿第 1 节的连接路径，每个角模在其支撑中均位于截断平台内。因此逐项径向导数为零，角导数是原 $f$ 的角导数。由第 2 节的统一 $C^1$ 收敛，可以传给整个 Hamilton 量。运动方程是 $\dot\varphi=0$、$\dot I=\partial_\varphi f=J-c$，所以时间一所得点的作用量恰为 $J(\varphi)$。连接路径确实在 Hilbert 空间中可微，因为 $|J_j-c_j|/\sqrt{I_j}\le C\gamma_t\sqrt{a_j}$，其平方可和。

两段都是实 Hilbert 空间的光滑 Hamilton 流，故其时间一映射的复合 $\mathcal F$ 是辛变换，并满足 $\mathcal F(x(\theta))=z_*(\theta)$。这种等式保留底角标签，不只是对应两个环面像集。其逆及所需的有限阶微分在环面附近有统一界。这里所得是光滑的物理空间辛变换。

由 $\sup_j|\omega_j|<\infty$ 和 $\sum_j r_j^2<\infty$，裸轨道 $x(\theta+t\omega)$ 在 Hilbert 空间强可微。保持相位的共轭给出 $H_t\circ\mathcal F$ 在裸环面上的 Hamilton 向量场 $i\omega_j y_j$。而 $\sum_j\omega_j(I_j(y)-c_j)$ 是实 Hilbert 空间上的连续二次 Hamilton 量，向量场相同。相减后，由原辛形式的非退化性，差的完整微分在 $\mathcal C$ 上为零。沿任意有限坐标角路径，差为同一个常数。有限坐标变化在积环面稠密，且 $\sum_j r_j^2<\infty$ 给出到 Hilbert 空间的统一尾界，故该常数在整个 $\mathcal C$ 上相同。取为 $h_*$ 就得到 $R=DR=0$。图的每一坐标模长都由 $Cj^{-A_t/2}$ 控制，故所有保留图的实像具有统一平方尾界。原实工作集可取为紧集。对其取有限球覆盖及更小的共同邻域，给出所需阶数的原 Hamilton 量与算子导数界。下一章从这个物理 Hilbert 空间中的消失条件导出[径向估计](radial-jet.md)。
