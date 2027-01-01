# 偏离零截面后的非线性稳定时间

[联合定理](autonomous-normal.md)的初值抽样在 $u=0$ 上进行。现在取任一保留环面，允许真正的非零法向初值以及切向作用量扰动。法向能量通过 Hamilton 方程改变实际驱动。不再指定外角随时间匀速转动。

## 1　稳定性定理

沿用[拉直坐标](physical-flatten.md) $z=\mathcal F(y)$。设
$$
 \begin{aligned}
 p_j(y)&=|y_j|^2/2-c_j,\quad P(y)=\|p(y)\|_1,\\
 E(u)&=\|(1+A)^{1/2}u\|^2,\qquad
 M(y,u)=P(y)+E(u).
 \end{aligned}
$$
取 $u_0\in D(A)$。存在与选中的保留参数无关的正数 $\eta_*,b,C$，使得若 $0<\eta=M(y_0,u_0)\le\eta_*$，原自治 Hamilton 方程的强解至少存在于 $|t|\le b/\eta$，并且
$$
 \begin{aligned}
 M(y(t),u(t))&\le C\eta,\\
 \operatorname{dist}_{\mathcal X}(z(t),\mathcal F(\mathcal C))
       +\|(1+A)^{1/2}u(t)\|&\le C\sqrt\eta,\\
 \|y(t)-e^{it\omega}y_0\|&\le C\eta |t|.
 \end{aligned}
 \tag{1}
$$
这里 $e^{it\omega}$ 是逐坐标旋转。若 $\eta=0$，解就是环面上的全时轨道。小性用的是半阶能量，初始图范数可以很大。特别地，若 $y_0$ 在裸环面上，法向半阶范数为 $\delta$，则保证的稳定时间为 $b/\delta^2$。

## 2　对任意一列旋转同时修正作用量

在拉直坐标中，总 Hamilton 量为
$$
 \mathscr H(y,u)=h_*+\langle\omega,p(y)\rangle+R(y)
                       +\tfrac12\langle u,H(y)u\rangle .
$$
对实有界列 $\zeta$，前一类括号表示与 $\ell^1$ 的配对，后一类为复内积。记
$$
 L_\zeta(y,u)=\langle\zeta,p(y)\rangle+
               \tfrac12\langle u,Q_\zeta(y)u\rangle,\qquad
 \mathcal L(y,u)=\sup_{\|\zeta\|_\infty\le1}|L_\zeta(y,u)|.
$$
$Q$ 来自[修正引理](normal-connection.md)。只用有界线性泛函的范数，不需预设每个泛函都来自可和序列。任意 $B\in\mathcal P_W$ 的二次型满足
$$
 |\langle u,Bu\rangle|\le C\|B\|_{\mathcal P_W}\|W^{1/2}u\|^2
 \le C'\|B\|_{\mathcal P_W} E(u),
$$
见[反馈流](autonomous-domain.md)的半阶估计。

由[径向估计](radial-jet.md)，$\|\nabla R\|\le CP$ 且 $|D_\zeta R|\le CP^2$。切向速度因此满足
$$
 \dot y=i\omega y+f,\qquad
 \|f\|\le C(P+E).
 \tag{2}
$$
这里法向反馈用 $DH(y)$ 的 $\mathcal P_W$ 界估计。作用量的旋转公式为
$$
 \frac{d}{dt}\langle\zeta,p(y)\rangle
    =-D_\zeta R(y)-\tfrac12\langle u,(D_\zeta H)(y)u\rangle .
$$
该等式由 $D\langle\zeta,p\rangle[y']=\operatorname{Re}\langle\zeta y,y'\rangle$ 和复结构的反对称性直接得到，未除以任何振子半径。

法向强方程及 (2) 给出
$$
 \begin{aligned}
 \frac{d}{dt}\langle u,Q_\zeta(y)u\rangle
 =\langle u,\big(D_\omega Q_\zeta
          +i[Q_\zeta,H]+DQ_\zeta[f]\big)u\rangle .
 \end{aligned}
$$
时间差商先分离 $Q_\zeta$ 的变化，再把固定算子分别移到未求差商的向量上。$u$ 在图范数中连续，$\dot u$ 在底层空间中连续，交换子只以形式出现，故此式合法。两式相加时，法向对角度的直接作用抵消，得到
$$
 \begin{aligned}
 \dot L_\zeta
   &=-D_\zeta R+\tfrac12\langle u,
        (\mathcal R_\zeta+DQ_\zeta[f])u\rangle,\\
 |\dot L_\zeta|&\le C\big(P^2+PE+(P+E)E\big)\le C M^2 .
 \end{aligned}
 \tag{3}
$$
最后一步用了修正引理的残差界及 $\|\zeta\|_\infty\le1$。对每个 $\zeta$ 积分后再取上确界，避免对范数或最优符号序列求导。

## 3　用总能量恢复半阶范数

法向质量 $\|u\|^2$ 和总能量 $\mathscr H$ 分别守恒。因 $w_j/(1+a_j)\to0$，取充分大但固定的 $\kappa>0$，有统一二次型比较
$$
 c(1+A)\le H(y)-Q_\omega(y)+\kappa I\le C(1+A).
$$
这里 $\|\omega\|_\infty$ 一致有界。取守恒的实数 $D=\mathscr H-h_*+\kappa\|u\|^2/2$，则
$$
 D-L_\omega-R=\tfrac12
        \langle u,(H-Q_\omega+\kappa I)u\rangle .
$$
由 $R=O(P^2)$，得到
$$
 E\le C(|D|+\mathcal L+P^2),\qquad
 P\le\mathcal L+C E.
$$
第二个不等式用所有有界符号列恢复 $\ell^1$ 范数。取 $P$ 充分小，吸收 $P^2$，再用相反方向的直接界，有
$$
 C^{-1} M\le |D|+\mathcal L\le C M .
$$
因此在此邻域内，由 (3) 存在 $a,d\ge1$ 使
$$
 M(t)\le a\eta+d\int_0^t M(s)^2\,ds\quad(t\ge0).
 \tag{4}
$$
对负时间沿反向路径有相同估计。

若 $M\le2a\eta$，则 $0\le t\le(8ad\eta)^{-1}$ 时 (4) 给出 $M(t)\le3a\eta/2$。由连续性，$M$ 不会在此时间内首次到达 $2a\eta$。另一方面，在每个坐标取同相的圆上点，得到
$$
 \operatorname{dist}(y,\mathcal C)^2
   =\sum_j (|y_j|-r_j)^2\le2P(y).
$$
故预先缩小 $\eta_*$ 就能令轨道留在共同邻域内部。由 (2) 及变换的导数界，$\dot z$ 一致有界。即使 $\|u_0\|_{D(A)}$ 很大，[反馈流的图范数估计](autonomous-domain.md)仍排除有限时间的图域爆破，并且在假定的有限终点给出图范数极限。重启局部强解，得到完整的声称区间。最后对 (2) 乘上 $e^{-it\omega}$ 后积分即得 (1)。

## 4　跟踪相位与靠近环面的区别

取切向 $P_{\rm pert}=0$，$V(z)=I_1(z)W$，$a_j=j^2$、$w_j=1+j$。这里 $P_{\rm pert}$ 专指切向 Hamilton 扰动。可取 $\mathcal F$ 为恒等。以 $y_0\in\mathcal C$、$u_0=\delta e_0$ 出发，法向只在第零模上转动，所有切向作用量也保持不变。第一切向角的速度却严格等于
$$
 \omega_1+\varepsilon\delta^2/2.
$$
当 $\varepsilon\ne0$ 固定，$\delta\to0$，在任意固定小正倍的 $\delta^{-2}$ 时间上，第一坐标与原匀速轨道的距离一般已有非零极限。因而 (1) 的最后一行不能在整个保证区间上换成一致趋零的同相跟踪误差。这个例子的环面距离始终受控，不能据此断言轨道稳定时间没有进一步延长的可能。


**形式化接口。** 在 `KAMFeedback.feedback_time_window` 中，任意连续非负函数只要在给定区间上满足 (4)、初值界和正的时间常数，就在该区间与上述时间窗的交上满足更细的上界 $a\eta+dt(2a\eta)^2\le3a\eta/2$。积分不等式的 Hamilton 推导和局部强解延拓由本章给出。