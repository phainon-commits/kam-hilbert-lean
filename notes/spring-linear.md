# 位移弹簧链的谱与线性辛坐标

沿用[位移弹簧链定理](spring-theorem.md)的实变量 $z=x+iy$。记 $L e_j=j e_j$、$D=L^2$、$A_4=L^4$，用 $\mathfrak h_s=D(L^s)$ 表示相应的加权空间，$s\ge0$。耦合矩阵只有 $B_{j,j+1}=B_{j+1,j}=2j$。原线性 Hamilton 量为

$$
 H_2(x,y)=\tfrac12\langle x,(D+\varepsilon B)x\rangle
            +\tfrac12\langle y,Dy\rangle .
 \tag{1}
$$

其中 $\varepsilon\langle x,Bx\rangle/2=2\varepsilon\sum_j j x_jx_{j+1}$。实辛形式取
$\omega_{\rm s}((x,y),(\widetilde x,\widetilde y))
=\langle y,\widetilde x\rangle-\langle x,\widetilde y\rangle$，因而 $\dot x=-H_y$、$\dot y=H_x$。

## 1　自伴算子与指数局域实谱基

先在有限支撑列上写

$$
 M=L(D+\varepsilon B)L=A_4+\varepsilon V_4,\qquad
 (V_4)_{j,j+1}=(V_4)_{j+1,j}=b_j=2j^2(j+1).
 \tag{2}
$$

$BL^{-1}$ 和 $V_4L^{-3}$ 都是有界带状矩阵。由有限截断可在 $\mathfrak h_2$ 上定义 $D+\varepsilon B$，在 $\mathfrak h_4$ 上定义 $M$，并得到对称性。以 $M$ 为例，$\|V_4(\pm iR-A_4)^{-1}\|\to0$，因为 $\sup_j j^3/|\pm iR-j^4|\to0$。Neumann 级数使两侧的 $\pm iR-M$ 都满射，故 $M$ 在固定域 $\mathfrak h_4$ 上自伴，且预解式紧。用 $BL^{-1}$ 与 $D$ 同样可证 $D+\varepsilon B$ 在固定域 $\mathfrak h_2$ 上自伴。式 (2) 是 $\mathfrak h_4$ 上的算子等式。

由带状矩阵界，$|\langle x,Bx\rangle|\le C\|Lx\|_2^2$。故对充分小的实 $|\varepsilon|$，$D+\varepsilon B$ 的正二次型与 $\|Lx\|_2^2$ 等价，$M$ 的正二次型与 $\|D u\|_2^2$ 等价。前者的型域为 $\mathfrak h_1$，后者为 $\mathfrak h_2$。在各自算子域上用上述等价范数作完备化，即给出这两个空间。算子域是正自伴算子的型核，可由谱截断看到。特别地，(1) 作为实二次型定义于 $\mathfrak h_1\times\mathfrak h_1$，其两个 Hilbert 梯度分量在 $\mathfrak h_2\times\mathfrak h_2$ 上分别是 $(D+\varepsilon B)x$ 和 $Dy$。

对每个 $j\ge1$ 取圆周 $\Gamma_j=\{\zeta:|\zeta-j^4|=j^3/2\}$。若 $i\ne j$，由四次差的分解有

$$
 |\zeta-i^4|\ge |i-j|\max(i,j)^3-j^3/2
               \ge \tfrac12|i-j|\max(i,j)^3.
$$

各圆互不相交，且在第一个圆周上也有 $|\zeta-1|=1/2$。在[整链谱基](chain-spectrum.md)使用的指数 Schur 范数 $\|\cdot\|_c$ 中，$R_0(\zeta)=(\zeta-A_4)^{-1}$ 满足 $\|R_0(\zeta)\|_c\le 2j^{-3}$，$\|V_4R_0(\zeta)\|_c\le C_c$。积分 Neumann 预解式与裸预解式之差，得圆内正交投影 $P_j$ 满足 $\|P_j-e_j\langle e_j,\cdot\rangle\|_c\le C_c|\varepsilon|$。由距离小于 $1$，该投影秩为一。由于 $M$ 实，$P_j$ 保持实列，取实向量 $P_j e_j/\|P_j e_j\|_2$ 为 $O$ 的第 $j$ 列。各列正交，且

$$
 |(O-1)_{ij}|+|(O^*-1)_{ij}|
 \le C|\varepsilon|e^{-c|i-j|}.
 \tag{3}
$$

此界使 $O-1$ 的算子范数小于 $1$，故 $O$ 满射，是实正交基变换，在复化空间中为酉。各圆从左到右有序，所以相应的本征值 $\nu_j$ 是按递增顺序编号的全部本征值。乘任意固定次的权比 $(i/j)^s$ 只需从 (3) 支付距离多项式，故 $O,O^*$ 保持各所用的 $\mathfrak h_s$。

## 2　频率的统一二阶漂移

设 $g_j=(j+1)^4-j^4$，令反自伴带状矩阵 $K$ 的上对角为 $\kappa_j=b_j/g_j$，下对角为 $-\kappa_j$。$\kappa_j$ 一致有界，故 $K$ 在 $\mathfrak h_0,\mathfrak h_1,\mathfrak h_2,\mathfrak h_4$ 上均有界。在共同图域中 $[K,A_4]=V_4$。再令 $C_4=[K,V_4]$，其非零对角为

$$
 \begin{aligned}
 (C_4)_{jj}
   &=2\left(\frac{b_j^2}{g_j}-\frac{b_{j-1}^2}{g_{j-1}}\right),\\
 (C_4)_{j,j+2}
   &=b_jb_{j+1}\left(\frac1{g_j}-\frac1{g_{j+1}}\right),
 \qquad (C_4)_{j+2,j}=(C_4)_{j,j+2}.
 \end{aligned}
 \tag{4}
$$

取 $b_0=0$、$g_0=1$，第一式也包括首行。将 $b(s)=2s^2(s+1)$ 与 $g(s)=(s+1)^4-s^4$ 延至实 $s\ge1$，则 $(b^2/g)'=O(s^2)$，而 $(1/g)'=O(s^{-4})$。代入 (4) 表明三个对角都是 $O(j^2)$。因此 $C_4:\mathfrak h_2\to\ell^2$ 有界，且 $L^{-1}C_4L^{-1}$ 有界，从而 $|\langle u,C_4u\rangle|\le C\|Lu\|_2^2$。

记 $\mathcal U_s=e^{sK}$。它在 $\ell^2$ 上酉，并在各所用加权空间上有界。由于保共同图域，可在从 $\mathfrak h_4$ 到 $\ell^2$ 的算子范数中对 $\mathcal U_s A_4\mathcal U_{-s}$ 作二次积分。把所得等式移回裸坐标得到

$$
 \mathcal U_{-\varepsilon}M\mathcal U_\varepsilon
   =A_4-\varepsilon^2\int_0^1(1-t)
       \mathcal U_{(t-1)\varepsilon}C_4\mathcal U_{(1-t)\varepsilon}\,dt .
 \tag{5}
$$

积分项的配对由 $C\|Lu\|_2^2$ 控制，因为 $\mathcal U_s$ 在 $\mathfrak h_1$ 上有界。于是 (5) 在共同型域 $\mathfrak h_2$ 上夹在 $A_4-C\varepsilon^2 D$ 与 $A_4+C\varepsilon^2 D$ 之间。减小扰动门槛后，两比较对角均按编号递增，最小最大值原理给出

$$
 |\nu_j-j^4|\le C|\varepsilon|^2j^2,\qquad
 \mu_j=\sqrt{\nu_j},\qquad |\mu_j-j^2|\le C|\varepsilon|^2.
 \tag{6}
$$

同一个积分也给出统一的二阶系数。$\mathcal U_s-1$ 在 $\ell^2$ 和 $\mathfrak h_2$ 的算子范数中均为 $O(|s|)$，所以 (5) 的右端是 $A_4-\varepsilon^2 C_4/2$ 加上从 $\mathfrak h_2$ 到 $\ell^2$ 为 $O(|\varepsilon|^3)$ 的余项。令 $\widehat u_j=\mathcal U_{-\varepsilon}Oe_j$。由 (3) 在 $\mathfrak h_2$ 的加权形式，$\|\widehat u_j-e_j\|_{\mathfrak h_2}\le C|\varepsilon|j^2$，且 $(\widehat u_j)_j=1+O(|\varepsilon|)$。在该共轭算子的本征方程中取第 $j$ 行，代入 $(C_4\widehat u_j)_j=(C_4)_{jj}+O(|\varepsilon|j^2)$，再除以 $(\widehat u_j)_j$，得到

$$
 \nu_j=j^4-\tfrac12\varepsilon^2(C_4)_{jj}+O(|\varepsilon|^3j^2),
 \qquad
 \mu_j=j^2-\frac{\varepsilon^2(C_4)_{jj}}{4j^2}+O(|\varepsilon|^3).
 \tag{7}
$$

所有常数对 $j$ 一致，两种实符号的 $\varepsilon$ 均适用。由 (6) 缩小扰动门槛即可在每个位置同时取 $\mu_j\ge1/2$、$|\mu_j-j^2|\le1/8$。

## 3　实辛变换、型域和强域

记 $\mu=\operatorname{diag}(\mu_j)$。在稠密子空间先定义两个线性变换

$$
 P_x=L O\mu^{-1/2},\qquad P_y=L^{-1}O\mu^{1/2},\qquad
 (x,y)=(P_xX,P_yY).
 \tag{8}
$$

它们的矩阵元分别为 $i O_{ij}/\sqrt{\mu_j}$ 与 $\sqrt{\mu_j}O_{ij}/i$。由 (6)，这些乘在 $O$ 上的因子至多为 $C(1+|i-j|)$，对角因子与 $1$ 的差为 $O(|\varepsilon|^2/j^2)$。所以两矩阵在 $\ell^2$ 上有界延拓，并且

$$
 |(P_x-1)_{ij}|+|(P_y-1)_{ij}|
 \le C|\varepsilon|e^{-c'|i-j|}.
 \tag{9}
$$

对有限支撑 $X,Y$，$\langle P_xX,P_yY\rangle=\langle X,Y\rangle$，因为 $\langle Lu,L^{-1}v\rangle=\langle u,v\rangle$，并且 $O$ 正交。由有界延拓，$P_x^*P_y=1$。两变换都因近恒等而可逆，所以 $P_x^{-1}=P_y^*$、$P_y^{-1}=P_x^*$，逆也满足 (9)。这给出底层实 Hilbert 空间的辛变换。两变换与其逆保持 $\mathfrak h_1$、$\mathfrak h_2$，在相应图范数中与恒等的差为 $O(|\varepsilon|)$，证明只需给 (9) 乘 $(i/j)$ 或 $(i/j)^2$。

在有限支撑 $X,Y$ 上，(2) 和 $O^*MO=\mu^2$ 给出

$$
 \begin{aligned}
 \langle P_xX,(D+\varepsilon B)P_xX\rangle&=\langle X,\mu X\rangle,\\
 \langle P_yY,D P_yY\rangle&=\langle Y,\mu Y\rangle.
 \end{aligned}
 \tag{10}
$$

例如第一式令 $u=O\mu^{-1/2}X$，则 $P_xX=Lu$，左端等于 $\langle u,Mu\rangle$。这里 $u$ 是有限个本征向量之和，属于 $\mathfrak h_4$。由型域上的有界性和密度，(10) 在整个 $\mathfrak h_1\times\mathfrak h_1$ 上作为二次型等式成立。极化后，两个关系在 $\mathfrak h_2$ 上成为 $P_x^*(D+\varepsilon B)P_x=\mu$、$P_y^*DP_y=\mu$，因而 (8) 在共同强域上把线性方程变成 $\dot X=-\mu Y$、$\dot Y=\mu X$。

若改用机械位移和动量 $(q_j,p_j)=(x_j/j,-j y_j)$，其标准辛形式拉回为所用的 $\omega_{\rm s}$。在能量型域，这两个机械变量分别属于 $\mathfrak h_2$ 与 $\ell^2$。在强域内分别属于 $\mathfrak h_3$ 与 $\mathfrak h_1$。定理中的极作用量仍按 $x,y$ 计算。

## 4　归一尺度与非线性项

令 $r_j=\sqrt\eta\, e^{-4(\sigma_j-1)}$，$\sigma_j=\log(ej)[\log(e\log(ej))]^p$。从 $\sigma'(s)\to0$ 得 $r_j/r_i\le C_\delta e^{\delta|i-j|}$，常数与 $\eta$ 无关。将 (9) 对正反变换乘此比值，仍有正的指数衰减，故它们作用在归一化 $\ell^\infty$ 多圆盘上，并在其中以 $O(|\varepsilon|)$ 近于恒等。该界也适用于使用同一权的归一化矩阵行列和。

设 $\mathcal P(X,Y)=(P_xX,P_yY)$。在[四次正规化](pure-quartic.md)的标量锚定范数中，$P$ 可含任意多个次数。设给定 $\mathcal A_{B,c}(P)<\infty$，取较小的固定输入半径 $b>0$，并将直径指数由 $c$ 缩至 $c'>0$。由 (9)，在为末次标记留出一个正指数后，$\mathcal P$ 的带输出范数仍可取至多 $B/2$。于是同章的标记槽估计逐次数给出

$$
 \mathcal A_{b,c'}(P_m\circ\mathcal P)
     \le C m\,2^{-m}\mathcal A_{B,c}(P_m),\qquad P=\sum_{m\ge3}P_m .
 \tag{11}
$$

每项 $\mathcal A_{B,c}(P_m)$ 至多为全级数的锚定范数，因此 (11) 可按次数求和。该缩半径对固定 $P$ 一次完成。另一方面，$\frac13\sum_j(P_xX)_j^4-\frac13\sum_j X_j^4$ 只涉及四次外项，逐槽乘积差每项都含一个 $P_x-1$，故在同一略缩的锚定范数下为 $O(|\varepsilon|)$。解析性及单项绝对收敛由该范数的 Hilbert 球估计保证。最终得到

$$
 \begin{aligned}
 H(\mathcal P(X,Y))
   &=\sum_j\left(\mu_j\frac{X_j^2+Y_j^2}{2}+\frac{X_j^4}{3}\right)+Q(X,Y),\\
 \mathcal A_{b,c'}(Q)&\le C|\varepsilon|.
 \end{aligned}
 \tag{12}
$$

$Q$ 从三次起。式 (12) 的二次型部分在原型域成立，其余各项都在固定小底层球解析。逐点的真实四次势由下一章的[Duffing 振子变换](spring-oscillator.md)处理。
