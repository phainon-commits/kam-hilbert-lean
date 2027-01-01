# 纯位移耦合与非线性弹簧的全维环面

[平方谱定理](pure-theorem.md)中的线性耦合同时作用于一个振子的两条实坐标。本章改用只连接位移的弹簧，并把每个振子的扭转直接写成位移的四次势。系统可以有三次相互作用，原位置的扭转也不必预先是作用量的函数。

## 1　实际 Hamilton 量

令 $z_j=x_j+i y_j$，$D=\operatorname{diag}(j^2)$。在实 Hilbert 空间 $\ell^2\times\ell^2$ 上用 $\dot x=-H_y$、$\dot y=H_x$，取
$$
 \begin{aligned}
 H={}&\tfrac12\langle x,Dx\rangle+\tfrac12\langle y,Dy\rangle
       +2\varepsilon\sum_{j\ge1} j x_j x_{j+1}\\
    &+\tfrac13\sum_{j\ge1}x_j^4+\varepsilon P(x,y).
 \end{aligned}
 \tag{1}
$$
此处 $\langle\cdot,\cdot\rangle$ 为实内积，强域为 $D(D)\times D(D)$。非线性项 $P$ 是从三次起的实解析级数。对单项 $x^\alpha y^\beta$，记 $E=\operatorname{supp}(\alpha+\beta)$、$m=|\alpha+\beta|_1$。对某两个正数 $B,c$，要求
$$
 \sup_l\ \sum_{\alpha,\beta:\ l\in E}|P_{\alpha\beta}|B^m
                              e^{c\operatorname{diam}E}<\infty.
 \tag{2}
$$
该条件允许半径 $B$ 很小。它保证小 Hilbert 球内的实际解析性，见第 114 章第 2 节。可以在每个位置加入同一个解析的近邻势。例如，若 $f$ 在零点实解析并从三次起，便可取
$$
 P=\sum_{j\ge1} f(x_{j+1}-x_j).
$$
固定位置只涉及它两侧的两根弹簧。在 $2B$ 小于 $f$ 的收敛半径时，二项式展开立即给出 (2)。

若 $P$ 只依赖 $x$，可消去 $y$。令 $q_j=x_j/j$、$p_j=-j y_j$，则 $\dot q_j=p_j$。物理动能是 $\tfrac12\sum_j p_j^2$，位移方程逐坐标为
$$
 \begin{aligned}
 \ddot q_j+j^4 q_j+\tfrac43 j^4 q_j^3
 &+2\varepsilon j\big((j-1)^2 q_{j-1}+j(j+1)q_{j+1}\big)\\
 &+\varepsilon j\,\partial_{x_j} P(x)=0,\qquad x_i=i q_i .
 \end{aligned}
 \tag{3}
$$
$j=1$ 时略去左邻项。这里 $q_j,p_j$ 只是用于读出真实的位移与动量。下述强解和距离始终在 $(x,y)$ 的 Hilbert 尺度中表述。

## 2　随振幅变化的门槛

固定 $p>2$，令
$$
 \sigma_j=\log(ej)[\log(e\log(ej))]^p,\qquad
 a_j=\eta e^{-8(\sigma_j-1)},\qquad r_j=\sqrt{a_j}.
$$
$\eta$ 是第一个振子的参考作用量。初相 $\chi_j$ 可以任意固定。原位置的初态直接取作
$$
 x_j(0)+i y_j(0)
       =\sqrt{2a_j(1+s_j)}e^{i\chi_j},
 \qquad s_j\ \text{独立且均匀分布于}\ [0,1].
 \tag{4}
$$
所抽取的是 $(x_j^2+y_j^2)/2$。在式 (3) 的写法中，这个量是 $(j^2 q_j^2+p_j^2/j^2)/2$，无需预先求非线性振子的能量曲线。

**位移链定理。** 存在仅依赖 $p$ 和 (2) 所用数据的正常数 $\eta_0,c_0,C_0$。若
$$
 0<\eta\le\eta_0,\qquad 0<|\varepsilon|\le c_0\sqrt\eta ,
$$
则对每列固定初相，(4) 中存在产品概率至少为
$$
 1-C_0\sqrt{|\varepsilon|/\sqrt\eta}
 \tag{5}
$$
的紧集。其上每个初态均通过一张全维紧嵌入的不变环面。原物理复振幅在整张环面上满足 $c_1 r_j\le|z_j|\le C_1 r_j$。这个双边界针对相平面中的半径，单个实位移可以经过零。有限角导数的闭张成等于其辛正交补。

解在共同强域连续，在底层空间连续可微，全时存在且唯一。轨道对给定环面上的 Haar 推前概率等分布，底角速度为
$$
 \Omega_j=\mu_j+a_j(1+\xi_j),\qquad -1/4\le\xi_j\le5/4,
$$
$\mu_j$ 为式 (1) 二次部分的正振动频率。$c_1,C_1$ 可同时独立于 $\eta$ 与 $\varepsilon$。在 $P$ 无三次项时，可将扰动条件放宽为 $0<|\varepsilon|\le c_0$，补概率上界改为 $C_0\sqrt{|\varepsilon|}$。

## 3　为什么需要新的准备步骤

式 (1) 的二次耦合没有共同旋转对称性。[实二次型的辛对角化](spring-linear.md)先把平方频率组成的四次增长算子对角化，再在位移和动量两边作相反的缩放。[单振子的等面积变换](spring-oscillator.md)把原来的四次势精确变成作用量函数，保留非零扭转。[两步消去](spring-cubic.md)分别处理三次和四次局部项。这样得到的余项仍在固定小球上有解析的直径界。

最后的[归一化估计](spring-graph.md)把余项压到足以作截断 Newton 迭代的尺度。三次项在半径 $\sqrt\eta$ 上与四次项的大小之比恰为 $|\varepsilon|/\sqrt\eta$，这解释了 (5) 中的参数。证明在[原初态与真实运动](spring-flow.md)中结束。这个比值反映通用余项估计中的损失，不能由此断言所有特定弹簧都需要同样的限制。

