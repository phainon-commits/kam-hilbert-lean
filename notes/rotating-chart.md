# 无界切向裸谱下的物理展平

沿用[双无界谱](unbounded-tangent.md)的切向环面和[旋转解](rotating-flow.md)的物理流。记 $\mathcal X=\ell^2(\mathbb C)$ 的实化，取 $D_0=\operatorname{diag}(\lambda_j^0)$，$|\lambda_j^0|\le Cj^m$。仍有 $A_{\mathrm t}\ge8$、$A_{\mathrm t}>2m+1$，以及 $\beta=\omega-\lambda^0\in\ell^\infty$。写
$$
 U(t)=e^{itD_0},\qquad
 Q(z)=\tfrac12\operatorname{Re}\langle z,D_0z\rangle,\qquad
 P_0(z)=\tfrac12\sum_j I_j(z)^2+\varepsilon P(z).
$$
这里 $I_j(z)=|z_j|^2/2$，切向 Hamilton 量为 $H_{\rm tan}=Q+P_0$，辛约定为 $X_K=i\nabla K$。在紧工作集的旋转不变物理管内，假定 $P_0(U(t)z)$ 关于 $t,z$ 光滑，各固定阶导数有统一界。对 $V(U(t)z)$ 作同一假定，算子值范数取[反馈流](autonomous-domain.md)的两侧加权范数。法向算子为 $T(z)=\alpha A+\varepsilon V(z)$。沿用 $\mathfrak h_\sigma=D((1+A)^\sigma)$，其中 $1/2\le\sigma\le1$，且 $W\le C(1+A)^\sigma$。

## 1　固定角模的旋转延拓

采用[物理展平](physical-flatten.md)的正带角图与两段 Hamilton 流。由 [重排共振窗](rank-windows.md)的积分，$\log(1+J(t))/t\to0$，因为对非减的 $\log(1+J)$，从 $t$ 到 $2t$ 的积分至少为 $\log(1+J(t))/(2t)$。取 $t=b_j$ 得 $\log(e+j)=o(b_j)$。记裸环面为 $x_j(\theta)=r_j e^{i\theta_j}$，$c_j=r_j^2/2$，$r_j\asymp j^{-A_{\mathrm t}/2}$，并写 $\mathcal C=x(\mathbb T^{\mathbb N})$。

角模 $k$ 的物理延拓 $E_k$ 由各活动坐标的角字符和径向截断相乘。径向截断在每个坐标旋转下不变，所以有精确恒等式
$$
 E_k(U(t)y)=e^{it k\cdot\lambda^0}E_k(y) .
 \tag{1}
$$
对 $k\ne0$，$|k\cdot\lambda^0|\le C L(k)\max_{j\in\operatorname{supp}k}j^m$。延拓的 $p$ 阶物理导数至多支付 $C_p(1+L(k))^p\max_{j\in\operatorname{supp}k}r_j^{-p}$。固定 $p,q$ 后再乘以 $|k\cdot\lambda^0|^q$，所得上界对每个 $a>0$ 均至多为 $C_{p,q,a}e^{aL(k)}$。这里用了 $b_j\le L(k)$ 于活动指标上，以及 $\log(e+j)=o(b_j)$。因此对任一取值于 Banach 空间的正带 Wiener 函数 $F$，
$$
 (\mathcal E F)(U(t)y)=\sum_k \widehat F_k e^{it k\cdot\lambda^0}E_k(y)
$$
关于 $(t,y)$ 光滑，每个固定阶导数收敛绝对一致，界由原正带宽与 Wiener 范数控制。角模逐项乘以相位，故各阶时间导数仍由原角模的指数余量吸收。

用 $s\in[0,1]$ 作 Hamilton 同伦时间，先用生成元 $K_s=\sum_j(I_j-c_j)(\mathcal E U_s^{\rm ang})_j$ 调整实际角，再用 $K_s=-\mathcal E f$ 恢复实际作用量。这里 $U_s^{\rm ang}$ 是物理展平中的角速度。两段可取旋转不变的光滑球截断，保持指定连接路径上的生成元。由于 $I_j$ 也旋转不变，(1) 给出每段 $K_s(U(t)y)$ 的全部混合导数界，且对 $s$ 一致。原流记为 $\Psi_s$，则
$$
 \Psi_{s,t}=U(-t)\Psi_s U(t)
$$
是以 $K_s\circ U(t)$ 为生成元的光滑 Hamilton 流，生成向量场全局有界。带参常微分方程给出 $\Psi_{s,t}$ 及逆映射在所用管内关于 $(t,y)$ 的各固定阶统一导数界。两段复合为 $\mathcal F$，于是 $\mathcal F_t=U(-t)\mathcal F U(t)$ 及其逆具有同样性质，并且 $\mathcal F(x(\theta))=z_*(\theta)$。实际图像的紧工作集与物理管的补集有正距离，各 $\mathcal F_t(\mathcal C)$ 是实际图像的旋转，保持这一余量。由 $\mathcal F_t$ 的一致 Lipschitz 界，可取同一个裸环面邻域，使其在所有 $t$ 下的像都落在物理管内。

## 2　图域和无界二次能量差

记 $\mathcal D_0=D(D_0)$。对 $y\in\mathcal D_0$，将 $U(t)\Psi_s(y)=\Psi_{s,-t}(U(t)y)$ 在 $t=0$ 求导。由酉群生成元的定义，$\Psi_s(y)\in\mathcal D_0$，且
$$
 iD_0\Psi_s(y)=D\Psi_s(y)iD_0y
        -\left.\partial_t\Psi_{s,t}(y)\right|_{t=0} .
 \tag{2}
$$
右端是关于 $s$ 与图范数中的 $y$ 联合连续的 $\mathcal X$ 值函数。逆流给出相反包含。故两段映射和 $\mathcal F_t^{\pm1}$ 均保持图域并在图拓扑中连续。沿图轨道 $z(s)=\Psi_s(y)$，$Q(z(s))$ 可以求导。事实上，对 $h=z(s+\delta)-z(s)$ 展开 $Q(z+h)$，余项 $\tfrac12\operatorname{Re}\langle h,D_0 h\rangle=o(|\delta|)$，因为 $h=O(|\delta|)$ 且 $D_0h\to0$。定义
$$
 D_\lambda K_s(z)=\left.\partial_t K_s(U(t)z)\right|_{t=0} .
$$
这是整个物理管上的光滑函数，在图域上等于 $DK_s(z)[iD_0z]$。用 $\partial_s z=i\nabla K_s(z)$ 和乘 $i$ 的实反对称性，得到
$$
 Q(\Psi_1(y))-Q(y)=-\int_0^1 D_\lambda K_s(\Psi_s(y))\,ds .
 \tag{3}
$$
两段右端适当复合并相加，定义光滑的 $G$，使 $G=Q\circ\mathcal F-Q$ 于 $\mathcal D_0$。同样，$G(U(t)y)$ 具有统一光滑界。把 (3) 的右端在 $U(t)y$ 处写成 $\partial_t(K_s\circ U(t))$ 在 $\Psi_{s,t}(y)$ 处的值，即可逐阶求导。

$Q$ 还在 $\mathcal D_{1/2}=D(|D_0|^{1/2})$ 上由绝对收敛的级数 $\sum_j\lambda_j^0 I_j$ 定义。(3) 及复合后的差恒等式也成立于这个形式域。为见此点，对任意 $y\in\mathcal X$，
$$
 \int_{-1}^{1}\frac{\|U(t)y-y\|^2}{t^2}\,dt
$$
与 $\|y\|^2$ 相加后等价于 $\mathcal D_{1/2}$ 的平方范数。逐坐标令 $s=t|\lambda_j^0|$，当 $|\lambda_j^0|\ge1$ 时积分乘子介于两个正常数倍的 $|\lambda_j^0|$ 之间，小谱部分由 $\|y\|^2$ 控制。对 $F=\mathcal F^{\pm1}$，分解
$$
 U(t)F(y)-F(y)=F(U(t)y)-F(y)+(F_{-t}-F)(U(t)y) .
$$
第一项由 $C\|U(t)y-y\|$ 控制，第二项为 $O(|t|)$，故 $F$ 保持 $\mathcal D_{1/2}$。为从图域传递等式，设 $y_n\to y$ 于形式域。比较第一项对 $y_n,y$ 的差，用 $DF$ 的积分中值公式，上界为
$$
 C\|(U(t)-1)(y_n-y)\|
   +C\|y_n-y\|\,\|(U(t)-1)y\| .
$$
第二项的差由 $\partial_t DF_t$ 的界给出 $C|t|\|y_n-y\|$。代入积分即得 $F(y_n)\to F(y)$ 于形式域。有限支撑稠密性和二次型的连续性把 (3) 延拓到该域。

## 3　展平后的环面能量

令 $S(y)=G(y)+P_0(\mathcal F(y))$，则 $H_{\rm tan}\circ\mathcal F=Q+S$ 于图域及形式域，且 $S\circ U(t)$ 具有统一光滑界。对图方向求导时，可按 (3) 中的二次项余量估计使用 $Q\circ\mathcal F$ 的链式法则。再由图方向稠密，所得 Hamilton 向量等式为
$$
 iD_0y+X_S(y)=D\mathcal F(y)^{-1}
       \big(iD_0\mathcal F(y)+X_{P_0}(\mathcal F(y))\big)
       \quad(y\in\mathcal D_0) .
$$
由于 $A_{\mathrm t}>2m+1$，裸环面与实际图有统一平方图范数尾界，且 $x(\theta+t\omega)$ 在 $\mathcal X$ 强可微。其像是已知的零截面强轨道，故 $X_S(x(\theta))=i\beta x(\theta)$。相减后 $S-\sum_j\beta_j(I_j-c_j)$ 的完整 Hilbert 微分在 $\mathcal C$ 为零。沿有限坐标角路径，此差相同。有限坐标变化在 $\mathcal C$ 稠密，故在全环面上为同一常数 $s_*$。置
$$
 R(y)=S(y)-s_*-\sum_j\beta_j(I_j(y)-c_j) .
$$
$R=DR=0$ 于 $\mathcal C$，且 $R(U(t)y)$ 关于 $(t,y)$ 光滑，有各固定阶统一导数界。令 $h_*=s_*+\sum_j\lambda_j^0c_j$。该级数绝对收敛，并有
$$
 H_{\rm tan}(\mathcal F(y))
   =h_*+\sum_j\omega_j(I_j(y)-c_j)+R(y),\qquad y\in\mathcal D_{1/2} .
 \tag{4}
$$
其中中心化线性作用量和在形式域绝对收敛。$R$ 及其消失阶定义于物理 Hilbert 邻域。

## 4　旋转解的方程与径向余项

设 $z=\mathcal F(y)$，在真正旋转坐标里记 $w(t)=U(-t)y(t)$，于是 $U(-t)z(t)=\mathcal F_t(w(t))$。用 $G=Q\circ\mathcal F-Q$ 的图域微分和 (2)，在图域上得到
$$
 \partial_t\mathcal F_t(w)=-D\mathcal F_t(w)X_{G\circ U(t)}(w) .
 \tag{5}
$$
两边是物理 Hilbert 邻域上的连续函数，故由稠密性在整个邻域成立。这条恒等式扣除时间依赖坐标中的裸谱项。对 $u\in D(A)$ 的图解，代入旋转方程，并用 $\mathcal F_t$ 的辛性，得到
$$
 \dot w=i\beta w+U(-t)f(U(t)w,u),\qquad
 f(y,u)=i\nabla R(y)+\tfrac{i\varepsilon}2\nabla_y
            \langle u,V(\mathcal F(y))u\rangle .
 \tag{6}
$$
法向方程中的系数为 $T(\mathcal F(y))$。在旋转变量下，$V(\mathcal F(U(t)w))=V(U(t)\mathcal F_t(w))$ 具有所需的两侧加权混合导数界。由[径向估计](radial-jet.md)，$\|\nabla R(y)\|\le C P(y)$，其中 $P(y)=\sum_j |I_j(y)-c_j|$。两侧加权界控制半阶二次型，因此
$$
 \|f(y,u)\|\le C(P(y)+E(u)),\qquad E(u)=\|(1+A)^{1/2}u\|^2 .
 \tag{7}
$$
具体地，$V\circ\mathcal F$ 的每个一阶方向导数 $B$ 满足 $\|W^{-1/2}BW^{-1/2}\|\le C\|h\|$。这是两侧算子范数的半阶估计，见[反馈流](autonomous-domain.md)。再由 $W\le C(1+A)$ 得法向对 (7) 的贡献。二次型本身和这一估计连续延拓到 $\mathfrak h_{1/2}$，故适用于 $\mathfrak h_\sigma$。

对切向连续图解，(6) 等价于 $\dot y=i\omega y+f(y,u)$。一般旋转解有 $U(-t)z\in C^1(\mathcal X)$ 和 $u\in C(\mathfrak h_\sigma)$。由 (5) 与二次型的连续延拓，(6) 仍成立，也可用两边在图初值下的等式和[旋转流](rotating-flow.md)的连续依赖取极限。因此原展平坐标满足
$$
 y(t)=e^{it\omega}y(0)+\int_0^t e^{i(t-s)\omega}f(y(s),u(s))\,ds .
 \tag{8}
$$
这里旋转群在 $\mathcal X$ 上强连续，积分为 $\mathcal X$ 值 Bochner 积分。由 (7)，$\|y(t)-e^{it\omega}y(0)\|$ 由 $P+E$ 在连接 $0$ 和 $t$ 的时间区间上的积分控制。

## 5　强算子剪切

在零法向截面的裸轨道 $x(\theta_0+t\omega)$ 上，$D^2R$ 杀掉全部角方向。先沿单个角方向对 $DR=0$ 求导，再用有界性和对称性得到结论。把切向变分写成 $\delta y=e^{i(\theta_0+t\omega)}(p+iq)$。在线性化的 (8) 中以群性质消去自由旋转，得到
$$
 p(t)=p(0),\qquad
 q(t)=q(0)+\int_0^t S_{\rm lin}(\theta_0+s\omega)p(0)\,ds .
$$
积分按每个固定初向量在 $\ell^2$ 中取。有限方向上的计算与[切向变分](tangent-linear.md)相同，给出 $S_{\rm lin}=R_0 A_1^{-1}H_{II}A_1^{-T}R_0$，其中 $R_0=\operatorname{diag}(r_j)$，$A_1$ 是实际角映射的导数。裸能量对作用量是线性的，其 $II$ 块为零。原正带 Wiener 界与同调逆仍给出该章的常量剪切和传播界。这样强连续的自由旋转足以接合相同的切向变分公式。

下一章用旋转后的方程和能量差恒等式证明[能量稳定](energy-stability.md)。
