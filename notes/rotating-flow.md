# 相互作用表象中的反馈流

[双无界谱](unbounded-tangent.md)允许振子裸频率随指标增长。真实初态可以只在切向 Hilbert 空间和法向能量空间中。下面把切向裸群移入相互作用表象，在这个空间中建立局部流，再说明哪些初态给出物理变量的强解。

## 1　旋转方程与初值空间

令 $\mathcal X=\ell^2(\mathbb C)$ 的实化，$D_0=\operatorname{diag}(\lambda_j^0)$ 为实对角自伴算子，$U(t)=e^{itD_0}$。保留[无界法向反馈](autonomous-domain.md)中的法向空间 $\mathfrak h$、非负自伴对角算子 $A$、对角权 $W\ge1$ 及共同域 $D=D(A)$。特别是 $w_j/(1+a_j)\to0$，$\alpha$ 在远离零的正紧区间中。取
$$
 \mathfrak h_\sigma=D((1+A)^\sigma),\qquad
 \|u\|_\sigma=\|(1+A)^\sigma u\|,\qquad
 \tfrac12\le\sigma\le1,\qquad w_j\le C(1+a_j)^\sigma.
$$
于是 $\mathfrak h_\sigma\subset D(W)$。当 $\sigma<1$ 时，以上权比较已经推出相对阶趋零。

切向 Hamilton 量的裸二次项为 $\langle z,D_0z\rangle/2$，余项为 $P_0(z)$，可包含扭转项 $\sum_j I_j^2/2$ 与非线性扰动。法向系数为 $\alpha A+\varepsilon V(z)$。在工作集的一个旋转不变开邻域中，假设
$$
 P_t(x)=P_0(U(t)x),\qquad V_t(x)=V(U(t)x)
$$
按实 Hilbert 变量 $t,x$ 光滑。值域分别为 $\mathbb R$ 和双侧临界算子空间 $\mathcal P_W$，实点的 $V_t$ 对称。以下在工作管和考察时间区间内取所需导数的一致界。尤其需要 $P_t$ 和 $V_t$ 的切向导数、时间导数及其用于局部 Lipschitz 估计的混合导数。这是对旋转后的函数的假设，$U(t)x$ 本身可只有强连续性。

写 $z=U(t)x$。由 $U(t)$ 是实辛酉变换，旋转方程为
$$
 \begin{aligned}
 \dot x&=F(t,x,u):=i\nabla P_t(x)+i\varepsilon G_t(x,u),\\
 \dot u&=iH_x(t)u,\qquad H_x(t)=\alpha A+\varepsilon V_t(x(t)),\\
 (G_t(x,u),h)_{\mathbb R}
   &=\tfrac12\operatorname{Re}\langle u,D_xV_t(x)[h]u\rangle .
 \end{aligned}
 \tag{1}
$$
这里的切向梯度取实 Riesz 表示，采用原一形式的 Hamilton 符号。对 $u,v\in\mathfrak h_\sigma$，在共同工作管内有
$$
 \begin{aligned}
 \|G_t(x,u)\|&\le C\|u\|\|Wu\|,\\
 \|G_t(x,u)-G_t(x,v)\|
   &\le C(\|Wu\|+\|Wv\|)\|u-v\|,\\
 \|G_t(x,u)-G_t(y,u)\|
   &\le C\|x-y\|\,\|u\|\|Wu\|.
 \end{aligned}
 \tag{2}
$$
第二式将二次型作差，一项直接保留 $u-v$ 在未加权的一侧，另一项用 $D_xV_t(x)[h]$ 的对称性交换两侧。因而差估计只用 $u-v$ 的底层 Hilbert 范数。

**局部流。** 任取 $z_0\in\mathcal X$ 在物理工作管内、$u_0\in\mathfrak h_\sigma$。在某个共同短时间上存在唯一解 $x\in C^1(\mathcal X)$、$u\in C(\mathfrak h_\sigma)$，其中 $u$ 由沿 $x$ 的酉传播子给出，并满足 $u\in C^1(\mathfrak h_{\sigma-1})$。负阶空间取对应 Hilbert 尺度的完备化。初值在 $\mathcal X\times\mathfrak h_\sigma$ 中连续变化时，解在上述拓扑中连续依赖。物理状态 $z=U(t)x$ 是旋转积分方程的唯一解，法向质量 $\|u\|^2$ 守恒。只有要得到物理变量的底层强导数时，才使用第 5 节的图域条件。

## 2　冻结传播、插值及弱方程

先固定一条位于工作管内的 Lipschitz 路径 $x$，Lipschitz 常数记 $L_x$。每个 $H_x(t)$ 在 $D$ 上自伴，且图范数与 $D$ 的范数一致等价。理由是
$$
 \|Wu\|\le \delta\|Au\|+C_\delta\|u\|,\qquad u\in D,\ \delta>0.
$$
先选小 $\delta$，再由 $\alpha A\pm iM$ 的预解式取大 $M$，左右两侧的 Neumann 级数均给出 $H_x(t)\pm iM$ 满射。这也给出 $S_x(t)=H_x(t)+iI:D\to\mathfrak h$ 的一致逆界。由 $V_t$ 的物理导数，
$$
 \|S_x(t)-S_x(s)\|_{D\to\mathfrak h}
     \le C(1+L_x)|t-s|.
$$

按时间分割 $\pi$ 冻结 $H_x$，把每段的自伴酉群相乘，记 $P_\pi(t,s)$。每段保持该段对应的 $\|S_x u\|$，换段时用上面的图范数差估计。对正负时间方向都有
$$
 \|S_x(t)P_\pi(t,s)u\|\le
    e^{C(1+L_x)(|t-s|+2|\pi|)}\|S_x(s)u\| .
 \tag{3}
$$
把两分割细化到共同小段，对两套传播的复合求导并积分。对 $u\in D$，其底层差由冻结系数差的 $D\to\mathfrak h$ 范数乘以 (3) 的图域界控制，故随两个网格趋零在紧时间段一致 Cauchy。酉性和 $D$ 稠密给出任意 Hilbert 向量的强一致极限，记 $P_x(t,s)$；反向极限和组合律给出酉性。

对 $D$ 初值，(3) 先由弱下半连续性传给极限。利用组合律在任一点重新起算，当 $t\to t_0$，该估计给出
$$
 \limsup_{t\to t_0}\|S_x(t_0)P_x(t,s)u\|
       \le \|S_x(t_0)P_x(t_0,s)u\|.
$$
同时这些向量弱收敛到右侧对应向量，因为在 $D$ 中有界且在 $\mathfrak h$ 中强收敛。故得到 $D$ 中强连续性。冻结积分方程可先对固定测试向量传极限，再由 $D$ 连续性知 $H_x(t)P_x(t,s)u$ 在 $\mathfrak h$ 中连续，从而 $D$ 初值给出 $C^1(\mathfrak h)$ 强解。

在 $\mathfrak h$ 上传播为等距，在 $D$ 上有 (3) 的共同界，因此由 Hilbert 尺度插值，
$$
 \|P_x(t,s)\|_{\mathfrak h_\sigma\to\mathfrak h_\sigma}
       \le C_\sigma e^{C_\sigma(1+L_x)|t-s|}.
 \tag{4}
$$
以 $D$ 初值逼近，(4) 给出 $\mathfrak h_\sigma$ 中的连续传播及其逆。将强方程的积分式传到 $\mathfrak h_{\sigma-1}$ 即得 (1)；这是因为 $A:\mathfrak h_\sigma\to\mathfrak h_{\sigma-1}$ 连续，且 $V_t(x):\mathfrak h_\sigma\to\mathfrak h$ 连续。右端在 $\mathfrak h_{\sigma-1}$ 中连续，所以得到所述时间导数。

对底层连续的弱解，用任意终点在 $D$ 的反向传播作测试。先用固定 $D$ 测试所给的弱导数，再用测试轨道的 $C(D)\cap C^1(\mathfrak h)$ 正则性作乘积差分，两个主项相消。终值在 $\mathfrak h$ 稠密，故弱解唯一。这使“沿 $x$ 的传播子”也可以由原法向方程的弱意义识别。

## 3　反馈闭合与能量拓扑的连续依赖

两条路径 $x,y$ 的系数差中，公共无界项 $\alpha A$ 消去。先用 $D$ 初值作 Duhamel 比较，再用 $D$ 在 $\mathfrak h_\sigma$ 中稠密和 (4) 传递，得到
$$
 \|(P_x(t,s)-P_y(t,s))v\|
 \le C\int_s^t\|x(r)-y(r)\|\,
                  \|W P_y(r,s)v\|\,dr,\qquad t\ge s .
 \tag{5}
$$
反向时间改用向后积分的绝对长度。被积项在底层空间有意义，因为 $V_r(x)-V_r(y)$ 从 $D(W)$ 到 $\mathfrak h$ 的算子范数至多 $C\|x-y\|$。因此这里使用 $\mathfrak h_\sigma$ 的传播界，不需要法向初值具有完整图范数。

在从 $x_0$ 出发、位于同一个小闭球、Lipschitz 常数至多 $L_0$ 的路径空间中，令 $u_x(r)=P_x(r,0)u_0$，用
$$
 x\longmapsto x_0+\int_0^t F(r,x(r),u_x(r))\,dr
$$
求固定点。先限制 $(1+L_0)t_*\le1$，(4) 给出统一的 $\mathfrak h_\sigma$ 轨道界，只依赖 $\|u_0\|_\sigma$。再取 $L_0$ 大于由 (2) 给出的切向速度界，并缩短时间使积分映回闭球。(5) 给出 $u_x-u_y$ 在底层范数中的估计 $C t_*\|x-y\|_{C(\mathcal X)}$，代回 (2) 后得到积分映射的 Lipschitz 常数至多 $C t_*(1+t_*)$。取其小于一即有局部解。原方程的连续性给 $x\in C^1(\mathcal X)$，同一估计也沿时间给出唯一性。

对邻近初值可共同选择时间和轨道范数界。由 (2)、(5) 和 Gronwall，$x$ 与 $u$ 的底层一致差由 $\|x_0-y_0\|+\|u_0-v_0\|$ 控制。切向导数再由 (2) 连续依赖。这一步总是在一个已有共同 $\mathfrak h_\sigma$ 界的初值邻域中使用。

为了得到法向解在 $\mathfrak h_\sigma$ 中的真正连续依赖，先比较给定的 $C^1$ 路径 $x_n\to x$。置
$$
 S(t)=H_x(t)+iI,\qquad
 K(t)=S'(t)S(t)^{-1},\qquad w(t)=S(t)P_x(t,s)v,\qquad v\in D.
$$
则 $K(t)$ 在 $\mathfrak h$ 上算子范数连续，且
$$
 w(t)=P_x(t,s)w(s)+\int_s^t P_x(t,r)K(r)w(r)\,dr .
 \tag{6}
$$
对固定 $\phi\in D$，将实内积 $(w,\phi)_{\mathbb R}$ 写成 $(P_x(t,s)v,S(t)^*\phi)_{\mathbb R}$ 求导；自伴性把主项写为 $-(w,iH_x(t)\phi)_{\mathbb R}$。余项就是 $(K(t)w,\phi)_{\mathbb R}$。再取从终点反传的 $D$ 测试轨道积分，给出 (6)。这一步不要求 $v$ 在平方算子的域中。

在同一个工作管内，$C^1$ 路径收敛给 $S_n,S_n'$ 在 $D\to\mathfrak h$ 算子范数中一致收敛。通过逆的差恒等式，$S_n^{-1}\to S^{-1}$ 在 $\mathfrak h\to D$ 算子范数中一致成立，故 $K_n\to K$ 在底层算子范数中一致。由 (5) 和稠密性，$P_{x_n}(t,s)\to P_x(t,s)$ 对每个底层向量强一致；用有限网，也在任一紧的向量集上一致。比较 (6) 两边，先固定极限被积向量 $K(r)w(r)$，它组成一个紧集，再用 Gronwall，得到 $w_n\to w$ 在 $C(\mathfrak h)$ 中成立。乘回 $S_n^{-1}$，便是对 $D$ 初值的图域连续依赖。

对一般 $\mathfrak h_\sigma$ 初值，先用一个固定的 $D$ 向量逼近极限初值。共同的 (4) 控制近似误差；固定的 $D$ 向量由上一步获得图域收敛，故也在 $\mathfrak h_\sigma$ 中收敛。再让近似误差趋零。这一论证适用于实际反馈的切向路径，因为其 $C^1$ 连续依赖已经由底层差估计得到。最后由 $A:\mathfrak h_\sigma\to\mathfrak h_{\sigma-1}$ 和权界，法向时间导数在 $C(\mathfrak h_{\sigma-1})$ 中也连续依赖。

## 4　延拓与有限能量的平衡式

考虑有限的单侧最大存在时间。若 $x$ 仍在共同工作管内，距其边界有正余量，且 $\dot x$ 一致有界，便有切向 Hilbert 极限。将这条 Lipschitz 路径延至终点，由第 2 节在这条给定路径上构造传播至终点。由于法向传播唯一而且在 $\mathfrak h_\sigma$ 中连续，原法向轨道具有 $\mathfrak h_\sigma$ 极限，可从这对极限数据重启。若已经知道切向极限在工作管内，也可在终点附近用其内点邻域执行同一重启。该延拓不要求切向裸谱图范数或法向完整图范数有界。

对任意所述初值，旋转能量
$$
 \mathscr E_t(x,u)=P_t(x)+\tfrac12\langle u,
          (\alpha A+\varepsilon V_t(x))u\rangle
$$
按二次型有定义。沿解有
$$
 \mathscr E_t(x(t),u(t))-\mathscr E_s(x(s),u(s))
  =\int_s^t
    \left[\partial_rP_r(x(r))
      +\tfrac{\varepsilon}{2}\langle u(r),(\partial_rV_r)(x(r))u(r)\rangle
    \right]\,dr .
 \tag{7}
$$
先对 $D$ 法向初值证明。对二次型求差商时，先分出系数差，再把固定对称算子移到未求差商的向量一侧。$\dot u$ 在底层空间存在，故法向状态项为 $\operatorname{Re}\langle\dot u,H_xu\rangle=0$；切向状态项为梯度和其乘 $i$ 的实内积，也为零。再用第 3 节的 $\mathfrak h_\sigma$ 连续依赖逼近。因 $\sigma\ge1/2$，$A$ 的型及各个 $W$ 阶型都连续，故 (7) 在一般能量初值上成立。这样可以记录能量变化，而不用先赋予任意 Hilbert 切向初值一个可能无定义的裸二次能量。

## 5　恢复物理强解与切向图域

物理轨道 $z(t)=U(t)x(t)$ 对任意切向 Hilbert 初值连续，并等价地满足
$$
 z(t)=U(t-s)z(s)+i\int_s^t U(t-r)
       \big(\nabla P_0(z(r))+\varepsilon G_0(z(r),u(r))\big)\,dr.
 \tag{8}
$$
这里 $G_0(z,u)$ 表示对原物理波形 $V(z)$ 求导所得的实梯度。由酉共轭可从 (8) 恢复 (1)。此积分式是一般初值下所用的物理解。

若 $x\in D(D_0)$，由梯度的协变性，
$$
 U(h)F(t+h,x,u)=F(t,U(h)x,u).
$$
在这里先固定法向状态 $u$。将等式作差商，利用 $U(h)x$ 在 $\mathcal X$ 中可微及 $F$ 的显式时间导数，即得 $F(t,x,u)\in D(D_0)$，并且
$$
 iD_0 F(t,x,u)=D_xF(t,x,u)[iD_0x]-\partial_t F(t,x,u).
 \tag{9}
$$
这个推导不需要 $u$ 的底层时间导数。实际 $u(t)$ 已在 $D(W)$ 中连续，故可以先看成给定的外部连续参数。(9) 和 $D_x^2F,\partial_tD_xF$ 的局部界说明 $F(t,\cdot,u(t))$ 在 $D(D_0)$ 的图范数上局部 Lipschitz，且对固定图域向量关于时间连续。具体对两向量作差，右边的主差由 $D_xF$ 乘 $D_0$ 之差控制，剩余项用切向差乘一个已知图范数界。于是从图域初值可先在图空间求解切向方程，并由底层唯一性识别为同一条 $x$。

沿这一路径，(9) 给 $iD_0x$ 一个系数受控的非齐次线性方程。在统一工作管与法向 $\mathfrak h_\sigma$ 界内，例如有
$$
 1+\|D_0x(t)\|
       \le e^{C|t-s|}\big(1+\|D_0x(s)\|\big).
$$
这给出整个局部存在区间的切向图域传播。由于 $U(t)$ 在该图域上强连续，$z$ 也图范数连续，且可在 $\mathcal X$ 中强求导并满足原物理切向方程。从 (7) 加回裸二次能量，若 $z_0\in D(D_0)$，还得到总能量守恒，即使法向初值仅在 $\mathfrak h_\sigma$ 中。因为裸二次能量的导数恰为 (7) 被积项的相反数。切向图域并不是构建 (8) 或稳定性中的能量初值所需的额外条件。

对法向变量，$u_0\in D(A)$ 给出整个局部存在区间的底层强导数。反过来，若某时刻 $u$ 在 $\mathfrak h$ 中有强导数，固定 $D(A)$ 测试向量的弱方程说明该时刻的状态属于 $H_x(t)^*$ 的域，也就是 $D(A)$。再用反向传播保持图域，得 $u_0\in D(A)$。所以能量域解与底层强解的区别由各自的真实定义域决定。

[能量稳定](energy-stability.md)将用这里的传播和延拓，在法向能量初值及一般 Hilbert 切向初值上应用近环面估计。
