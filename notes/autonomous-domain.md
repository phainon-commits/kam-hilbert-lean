# 无界法向算子对扭转振子的反馈

允许法向能量反过来改变驱动它的振子。为此，先在实际 Hilbert 空间上构造带反馈的流，再计算该流在零法向截面上的导数。[下一章](autonomous-normal.md)才将角变量代入共振条件。

**局部流定理。** 在下列物理解析性与相对阶假设下，每个 $(z_0,u_0)\in\mathcal U\times D(A)$ 确定唯一的局部强解。解在这个空间连续依赖于初值，守恒能量与法向质量。在 $u_0=0$ 处，流以底层 Hilbert 空间为值时有 Fréchet 导数，以图空间为值时有逐方向导数。后一种拓扑下一般没有 Fréchet 导数。

## 1　物理空间上的方程

记 $\mathcal X$ 为切向复 Hilbert 空间的实化，$\mathcal U\subset\mathcal X$ 开，$H_{\rm tan}:\mathcal U\to\mathbb R$ 实解析。原一形式用 $-\frac12\operatorname{Im}\langle z,dz\rangle$，内积对第二变量线性，约定 $\iota_{X_H}d\lambda=dH$。记 $J_{\rm tan}z=iz$，$F=J_{\rm tan}\nabla H_{\rm tan}$。有界裸谱时 $F$ 是局部解析的 Hilbert 向量场。此处没有把一般无界裸谱的切向场当成有界。

设 $\mathfrak h=\ell^2$，$A=\operatorname{diag}(a_j)\ge0$，$W=\operatorname{diag}(w_j)\ge1$，$w_j/(1+a_j)\to0$。令 $D=D(A)$，$\|u\|_D=\|(1+A)u\|$。取固定 $\alpha$ 在 $(0,\infty)$ 的紧子区间内及实数 $\varepsilon$。物理假设为
$$
 z\longmapsto V(z)W^{-1},\qquad z\longmapsto W^{-1}V(z)
$$
在 $\mathcal U$ 上实解析，值于 $\mathcal B(\mathfrak h)$，两侧矩阵相容，且 $V(z)$ 在 $D(W)$ 对称。只有某条环面上的角解析 $V$ 时，沿环面的线性方程有定义，但缺少环面外真实反作用所需的物理 $z$ 导数。下文的构造要求上述物理假设。

记
$$
 T(z)=\alpha A+\varepsilon V(z),\qquad
 H(z,u)=H_{\rm tan}(z)+\tfrac12\langle u,T(z)u\rangle .
$$
用实 Riesz 表示定义 $G(z,u)\in\mathcal X$：
$$
 (G(z,u),h)_{\mathbb R}
   =\tfrac12\operatorname{Re}\langle u,DV(z)[h]u\rangle .
$$
Hamilton 方程为
$$
 \dot z=F(z)+\varepsilon J_{\rm tan}G(z,u),\qquad
 \dot u=iT(z)u. \tag{1}
$$
在每个 $z_0$ 附近可选一个闭球 $B$ 严格含于 $\mathcal U$，在其上 $F,DF$ 和 $V W^{-1}$ 的至二阶实导数都有一致界。理由是这些导数在 $z_0$ 连续。对 $w_j/(1+a_j)$ 分头尾，有
$$
 \|Wu\|\le \eta\|Au\|+C_\eta\|u\|,\qquad \eta>0,\ u\in D. \tag{2}
$$
因此 $V$ 以及其物理导数 $D\to\mathfrak h$ 有界。对称性也可对实参数微分，所以 $DV(z)[h]$ 对称。在 $B$ 上，有
$$
 \begin{aligned}
 \|G(z,u)\|&\le C\|u\|\|Wu\|,\\
 \|G(z,u)-G(z,v)\|&\le C(\|Wu\|+\|Wv\|)\|u-v\|,\\
 \|G(z,u)-G(y,u)\|&\le C\|z-y\|\|u\|\|Wu\|.
 \end{aligned}\tag{3}
$$
第二式将二次型差展开成两项，再把其中一项的对称算子移到 $v$ 一侧，避免对 $u-v$ 加权。这个弱范数 Lipschitz 估计是闭合反作用所需的条件。

## 2　给定切向 Lipschitz 路径的法向传播子

先取 $z:[-t_*,t_*]\to B$ Lipschitz。每个 $T(z)$ 在共同定义域 $D$ 自伴。具体地，由 (2) 在 $B$ 上统一给出
$$
 \|\varepsilon V(z)u\|\le a\|Au\|+b\|u\|,\qquad a<\tfrac12\inf\alpha .
$$
所以 $T(z)$ 是定义于 $D$ 的闭对称算子，图范数和 $A$ 的图范数统一等价。对两种符号都有
$$
 T(z)\pm iM=
 [I+\varepsilon V(z)(\alpha A\pm iM)^{-1}](\alpha A\pm iM).
$$
方括号内扰动的算子范数最多 $a/\alpha+b/M<1$，取同一充分大的 $M$ 即得满射。闭对称算子的两侧无亏指标，故自伴。记 $S(z)=T(z)+iI:D\to\mathfrak h$。它有一致有界的逆 $\mathfrak h\to D$，且
$$
 c\|u\|_D\le\|S(z)u\|\le C\|u\|_D,\qquad
 \|S(z)-S(y)\|_{D\to\mathfrak h}\le C\|z-y\|. \tag{4}
$$

在时间分割 $\pi$ 上逐段冻结为 $T(z(t_\ell))$，以各自的自伴酉群组成 $U_\pi(t,s)$，也定义反向传播。每段内酉群保持同段 $\|S(z(t_\ell))u\|$。每次切换图范数至多乘 $1+C\|z(t_{\ell+1})-z(t_\ell)\|$，由 (4)。若 $L_z$ 是 Lipschitz 常数，则端点比较加起来给
$$
 \|S(z(t))U_\pi(t,s)u\|
 \le e^{C L_z(|t-s|+2|\pi|)}\|S(z(s))u\| . \tag{5}
$$
对任意两组分割，按共同细分对传播子的复合在每段求导并积分，得
$$
 U_\pi(t,s)u-U_\rho(t,s)u
 =i\int_s^t U_\pi(t,r)[T_\pi(r)-T_\rho(r)]U_\rho(r,s)u\,dr . \tag{6}
$$
公式先取 $u\in D$，被冻结的各段因子保持 $D$，求导在 $\mathfrak h$ 中合法。用 (4)、(5) 估计，(6) 的范数至多 $C L_z(|\pi|+|\rho|)|t-s|\|u\|_D$，常数取统一的紧时间区间内。故得到 $U_z(t,s)$，对每个 $\mathfrak h$ 初值强收敛且关于 $t,s$ 一致。由酉性、反向传播和复合律得到极限是强连续酉传播子。

对 $u\in D$，(5) 及图空间弱紧性推出 $U_z(t,s)u\in D$，并得到
$$
 \|S(z(t))U_z(t,s)u\|\le e^{C L_z|t-s|}\|S(z(s))u\|. \tag{7}
$$
这里只用了 $D$ 中弱收敛的下半连续性。为得到真正图范数连续，固定 $t_0$，用复合律把 $u(t)=U_z(t,s)u$ 写成 $U_z(t,t_0)u(t_0)$。由 (7)、$z(t)\to z(t_0)$ 以及 (4)，
$$
 \limsup_{t\to t_0}\|S(z(t_0))u(t)\|
 \le\|S(z(t_0))u(t_0)\|.
$$
同时 $u(t)\to u(t_0)$ 在 $\mathfrak h$ 中成立，局部 $D$ 范数有界，由弱紧性可知 $S(z(t_0))u(t)$ 弱收敛到 $S(z(t_0))u(t_0)$。弱收敛和这个上界一起给出强收敛。故 $u\in C(D)$。

冻结方程的积分式可逐个测试向量取极限。冻结解在 $\mathfrak h$ 强收敛且在 $D$ 一致有界，所以在每个时刻 $D$ 弱收敛，$T_\pi(r)\to T(z(r))$ 又是在 $D\to\mathfrak h$ 的范数中成立。被积项弱收敛且一致有界，故积分式传到极限。由于 $r\mapsto T(z(r))u(r)$ 现已是 $\mathfrak h$ 连续函数，得到 $u\in C^1(\mathfrak h)$ 和原方程。强解唯一性来自任意两个解之差的 $\mathfrak h$ 范数守恒。

若 $z,y$ 都在该路径类并有共同的图范数传播上界，对两路强解之差用 (6) 的极限形式或直接作范数估计，得到
$$
 \|u_z(t)-u_y(t)\|
 \le\|u_z(s)-u_y(s)\|
 +C\int_s^t\|z(r)-y(r)\|\|u_y(r)\|_D\,dr\qquad(t\ge s).
 \tag{8}
$$
反向时间同样成立。若 $\alpha$ 也变化，被积项再加 $C|\alpha-\widetilde\alpha|\|u_y(r)\|_D$。

## 3　反馈方程的局部强适定性

给定 $z_0\in\mathcal U,u_0\in D$。在以 $z_0$ 为中心的 $B$ 中取所有从 $z_0$ 出发、Lipschitz 常数至多 $L_0$ 的路径，用一致范数。它是完备空间。对每条试探路径 $z$，令 $u_z(t)=U_z(t,0)u_0$，定义
$$
 \mathcal F(z)(t)=z_0+\int_0^t\big[F(z(r))+\varepsilon J_{\rm tan}G(z(r),u_z(r))\big]\,dr . \tag{9}
$$
先要求 $L_0t_*\le1$；由 (7) 有 $\|u_z(t)\|_D\le C_0\|u_0\|_D$，常数可在这一步选定，且 $\|u_z(t)\|=\|u_0\|$。再取 $L_0$ 大于据 (3) 得出的 (9) 被积项一致上界，并取 $t_*$ 小到映回 $B$。对两条试探路径，由 (8) 得 $\|u_z-u_y\|_{C(\mathfrak h)}\le C t_*\|z-y\|_{C(\mathcal X)}$。再用 (3)，(9) 的 Lipschitz 常数至多 $C t_*(1+t_*)$。进一步缩短时间得到压缩。两侧时间同理。

固定点满足
$$
 z\in C^1(\mathcal X),\qquad u\in C(D)\cap C^1(\mathfrak h)
$$
并逐时满足 (1)。任意其他强解在足够短的区间有局部图范数界，(3)、(8) 可直接给出唯一性，进而由重启沿轨道传递。对附近初值，$B,L_0,t_*$ 可统一选取。由同样两条估计和 Gronwall，得
$$
 \sup_{|t|\le t_*}\big(\|z(t)-y(t)\|+\|u(t)-v(t)\|\big)
 \le C\big(\|z_0-y_0\|+\|u_0-v_0\|\big), \tag{10}
$$
适用于统一 $D$ 界内的强初值。反馈方程及 (3) 还给切向导数同样连续。这一估计使用的拓扑是切向 Hilbert 与法向 $\mathfrak h$ 的乘积，并未把 (8) 当成图范数差估计。

**图范数的连续依赖。** 对实际 $C^1$ 路径，写 $S(t)=S(z(t))$、$w(t)=S(t)u(t)$、$K(t)=\dot S(t)S(t)^{-1}\in\mathcal B(\mathfrak h)$。则
$$
 w(t)=U_z(t,s)w(s)+\int_s^t U_z(t,r)K(r)w(r)\,dr. \tag{11}
$$
给出避免额外域假设的证明。对固定 $\phi\in D$，用实内积把 $(w,\phi)_{\mathbb R}$ 写成 $(u,S^*\phi)_{\mathbb R}$ 并求导。$S^*\phi=(T-i)\phi$ 在 $\mathfrak h$ 中可微，$u$ 也强可微。展开并用 $T$ 的自伴性可把主项写为 $-(w,iT\phi)_{\mathbb R}$，余项为 $(\dot S u,\phi)_{\mathbb R}$，不需要 $u\in D(T^2)$。将固定测试改为反向传播的测试 $\phi(r)=U_z(r,t)\phi_0$，前述传播子证明给 $\phi\in C(D)\cap C^1(\mathfrak h)$。乘积差商中一项固定 $\phi(r)$，另一项固定 $\mathfrak h$ 强连续的 $w(r)$ 的极限，故可由固定测试的弱导数与 $\phi'$ 得导数，主项相消。积分即 (11)，末端再由 $D$ 稠密得到向量等式。

现令初值在 $\mathcal X\times D$ 中趋近。由 (10)、(3)，切向路径在 $C^1$ 中趋近。于是 $S_n\to S$、$\dot S_n\to\dot S$ 在 $D\to\mathfrak h$ 算子范数中一致，且 $S_n^{-1}\to S^{-1}$ 在 $\mathfrak h\to D$ 的算子范数中一致，由逆的差恒等式。因此 $K_n\to K$ 在有界算子范数中一致。(8) 给 $U_{z_n}\to U_z$ 对每个 $D$ 向量在 $t,s$ 上强一致收敛，再用稠密性和酉性得到对每个 $\mathfrak h$ 向量成立。对任何紧向量集，用有限网升级为在该集上一致。由此可在 (11) 中比较初值和固定连续路径 $K(r)w(r)$ 的像，再用 Gronwall，得到 $w_n\to w$ 在 $C(\mathfrak h)$ 中成立。乘 $S_n^{-1}$ 得 $u_n\to u$ 在 $C(D)$ 中成立。最后 (1) 给 $\dot u_n\to\dot u$ 在 $C(\mathfrak h)$ 中成立。故这是共同图域上的局部连续强流。

## 4　零截面和法向线性化的正确拓扑

$u=0$ 是不变零截面，切向方程恰为 $\dot z=F(z)$。令 $z_*(t)$ 是其一个轨道。对共同短时间区间，从 $(z_*(0)+p,v)$ 出发的强解由 (7) 满足 $\|u(t)\|_D\le C\|v\|_D$。由 (3) 与守恒质量，
$$
 \|z-z_*\|_{C(\mathcal X)}\le C\big(\|p\|+\|v\|_D^2\big).
$$
切向反馈在 $v=0$ 一阶为零，且切向分量与通常的 $\dot p(t)=DF(z_*(t))p(t)$ 之差为 $O((\|p\|+\|v\|_D)^2)$，用 $F$ 二阶局部界和 Gronwall 即得。再由 (8)，
$$
 \|u-U_{z_*}(\,\cdot\,,0)v\|_{C(\mathfrak h)}
 \le C\|v\|_D\big(\|p\|+\|v\|_D^2\big).
$$
所以从 $\mathcal X\times D$ 到 $C(\mathcal X\times\mathfrak h)$ 在零截面有 Fréchet 线性化，两个块对角，法向块恰为
$$
 \dot v=i\big(\alpha A+\varepsilon V(z_*(t))\big)v. \tag{12}
$$
固定任意方向 $(p,v)$ 把初始扰动缩放为 $(hp,hv)$ 时，切向路径在 $C^1$ 趋近 $z_*$。用 (11) 对同一个初始向量 $v$ 作传播子比较，还得到法向差商 $u_h/h\to U_{z_*}v$ 在 $C(D)$ 中成立。这是强图域上的方向线性化。

一般不能断言整个流在 $\mathcal X\times D$ 到自身的范数中 Fréchet 可微。例取纯扭转 $H_{\rm tan}=\sum_j I_j^2/2$，$V(z)=|z_1|^2W$，固定 $z_*(0)$ 的第一模非零，且 $\varepsilon\ne0$、$w_j\to\infty$。反作用只改第一模相速，故 $|z_1|$ 恒定。对固定 $t\ne0$ 取切向初扰 $p_j=O(w_j^{-1})$ 令 $\varepsilon t(|z_{*,1}+p_j|^2-|z_{*,1}|^2)w_j=\pi$，法向初扰 $v_j=w_j^{-1}(1+a_j)^{-1}e_j$。真实法向输出相对 (12) 正好反相，图范数差为 $2/w_j$，与输入扰动同阶。这不妨碍逐个固定初始方向的强图域线性化。

因此，对 [固定频率振子](bruno.md) 得出的零截面不变环面，沿物理轨道 $z_*(t)$ 使用 (12) 是真正的法向方程。若 $V(z_*(\theta))$ 的两侧加权算子还满足 [临界阶定理](endpoint.md) 的角 Wiener 界与该章的外频条件，方可引用临界阶归约。归约所得图域酉传播子对 (12) 的强解和上面构建的传播子由唯一性相同。物理 $z$ 上的解析性解决反馈适定性，端点所需的角估计仍需在具体构造中核对。该归约只在线性化的零截面使用。

## 5　守恒、延拓和适用的全局结论

任意强解都有 $\|u(t)\|=\|u_0\|$。能量也守恒。对含 $T(z)$ 的二次型求差商时，先分出 $T(z(t+h))-T(z(t))$ 对连续 $D$ 向量的作用，再用固定 $T(z(t))$ 的对称性把余下差分写成
$$
 \operatorname{Re}\left\langle
 \frac{u(t+h)-u(t)}{h},\,
 T(z(t))(u(t+h)+u(t))\right\rangle .
$$
两因子都在 $\mathfrak h$ 强收敛，因此求导合法，无须 $\dot u\in D$。法向导数贡献 $\operatorname{Re}\langle\dot u,Tu\rangle=0$。余项和切向 Hamilton 导数合成 $(\nabla H_{\rm tan}+\varepsilon G,\dot z)_{\mathbb R}=0$。

若需要真正反馈的全局条件，两侧权界还能控半阶能量。对 $C=V(z)$ 或 $DV(z)[h]$，把有限支撑测试矩阵元代入 $W^{-\zeta}C W^{\zeta-1}$，在 $0\le\operatorname{Re}\zeta\le1$ 用三线引理。两条边上分别由 $CW^{-1}$、$W^{-1}C$ 和虚幂酉性控制，故 $W^{-1/2} C W^{-1/2}$ 以两侧权界为上界。于是
$$
 |\langle u,V(z)u\rangle|\le C\|W^{1/2}u\|^2,\qquad
 \|G(z,u)\|\le C\|W^{1/2}u\|^2. \tag{13}
$$
这是在 $D$ 上的估计，也可扩张为 $D(W^{1/2})$ 二次型。由 $w_j\le\eta a_j+C_\eta$ 得
$$
 \|W^{1/2}u\|^2\le\eta\|A^{1/2}u\|^2+C_\eta\|u\|^2.
$$
若 $H_{\rm tan}$ 在轨道活动区域有统一下界，且 $F$ 与前述加权算子及其导数在该区域有一致界，守恒的能量和质量经吸收给 $\|A^{1/2}u(t)\|$ 一致有界，继而由 (13) 给 $\|\dot z(t)\|$ 一致有界。由 (7) 图范数至多指数增长，有限时间不爆炸。若切向路径始终留在距物理域边界正距离、允许这些局部常数一致选择的区域，就可延拓全时。具体地，假设一侧最大时间有限，切向 Lipschitz 给出物理域内极限，可把给定的切向路径延伸至该时刻，再由第 2 节给出法向的 $D$ 强极限，从该点重启。仅有局部 Hilbert 解析性时，离开物理域或切向增长仍可能限制全局流。零截面上的已构造扭转环面轨道本身全局，其法向线性传播在每个紧时间区间均为强传播，满足临界阶归约假设时还可取得其统一图范数界。
