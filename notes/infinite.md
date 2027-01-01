# 可数多个作用量同时参与的非线性 KAM 定理

本章另取一类可直接写在复 $\ell^2$ 上的 Hamilton 系统。它和两通道模型共享辛形式约定、固定频率求解与自动约化的想法。这里每个模都有独立扭转，允许不同模态之间真正的非线性耦合。代价是对扰动在高模上的衰减作了很强的假设。本章是纸面分析证明。

## 1　系统、概率与结论

从 $j=1$ 编号。令 $z_j=\sqrt{2 I_j}\,e^{i\varphi_j}$，采用
$\lambda=-\sum_j I_j\,d\varphi_j$、$\iota_{X_H}d\lambda=dH$。研究
$$
 H(z)=\sum_{j\ge1}\big(j^2 I_j+\tfrac12 I_j^2\big)+\varepsilon P(z,\bar z),
 \qquad I_j=|z_j|^2/2.
\tag{1}
$$
故 $\dot\varphi=H_I,\ \dot I=-H_\varphi$，在复坐标中 $\dot z=i\nabla_\mathbb R H$。无界线性项的强定义域为 $\sum j^4|z_j|^2<\infty$。下述环面全在该域中。

取 $a_j=j^{-8}$，$b_j=j^{10}$。$P$ 在所用质量球邻域是实解析函数，取实值。以下显式级数条件足够。设 $h>0$，用有限支撑的非负整数列 $p,q$ 写
$$
\begin{gathered}
 P=\sum_{p,q} c_{pq} z^p\bar z^q,\qquad c_{pq}=\overline{c_{qp}},\\
 B=\sum_{p,q}|c_{pq}|\,8^{|p+q|_1}
 \exp\!\left(2h\sum_j b_j(p_j+q_j)\right)<\infty .
\end{gathered}
\tag{2}
$$
事实上 (2) 已在 $\|z\|_2<8$ 的每个较小球上给出局部一致的解析级数及任意固定阶导数。相空间只在使用该级数的邻域内讨论。取参数 $\xi\in[0,1]^{\mathbb N}$，令
$$
 I_j^0=a_j(1+\xi_j),\qquad \omega_j=j^2+I_j^0,\qquad
 d(\xi,\xi')=\sup_j j^{-2}|\xi_j-\xi'_j|.
$$
$d$ 诱导积拓扑。令 $\mathcal Z$ 为所有有限支撑整数列，$|k|_b=\sum b_j|k_j|$，
$$
 \mathfrak D(k)=\prod_{k_j\ne0}(1+j^{12}|k_j|^2),\qquad
 G_\gamma=\{\xi:\ |k\cdot\omega|\ge\gamma/\mathfrak D(k)
                    \quad(0\ne k\in\mathcal Z)\}.
$$
这是紧集。设
$$
 C_h=2^{24}\,10!\max(1,h^{-10}),\qquad
 \alpha_0=\min(1,h)/16,\qquad C_*=420/\alpha_0.
$$

**定理 4**　若 $0<\gamma\le1$ 且
$$
 C_h|\varepsilon|B/\gamma^2\le e^{-10 C_*},
\tag{3}
$$
则对 $G_\gamma$ 的每个参数有一个不变环面
$$
 \varphi=\theta+u(\theta;\xi),\qquad I=I^0+\gamma v(\theta;\xi),
 \qquad\theta\in\mathbb T^{\mathbb N}.
\tag{4}
$$
它是紧的拓扑嵌入，在所有物理角上成整图。全部轨道都是 (1) 的全时间强解，恰以 $\theta(t)=\theta(0)+t\omega$ 运动，且在所在环面中稠密。角修正和作用量修正在下述加权 Fourier 范数中解析，在参数上 Lipschitz。图的拉回二形式在任意有限个角方向上为零。这里不需要在整个无穷乘积上选择一个强辛 Banach 流形结构。

在物理初值上固定任意相位 $\varphi$，独立均匀选 $I_j\in[a_j,2a_j]$。未落入上述环面并集的概率至多 $C_{\rm phys}\gamma$，常数与选取的相位无关。也可再对任意独立的相位分布积分。取 $\gamma=e^{5C_*}\sqrt{C_h|\varepsilon|B}$，得到充分小扰动下的 $O(\sqrt{|\varepsilon|})$。$B|\varepsilon|=0$ 时直接用未扰动环面，稠密性只在无整数关系的环面上断言。这个概率支持在一个明确的作用量盒中。没有使用无穷维平移不变体积。

例如令
$$
 P=\left|\sum_{j\ge1} 2^{-j} e^{-3h j^{10}} z_j\right|^4
   +\sum_{j\ge1}e^{-8h(j+1)^{10}}\operatorname{Re}(z_j^2\bar z_{j+1}^2).
$$
第一项的加权系数由四个可和级数的乘积控制。第二项的指数余量恰为 $4h[(j+1)^{10}-j^{10}]\ge40h j^9$，因此加权后的级数也收敛。故 (2) 成立。后一项的相位差为 $2(\varphi_j-\varphi_{j+1})$，在无穷多对相邻模上产生作用量交换，前一项又含任意远模之间的耦合。

## 2　无穷矩阵和小除数的统一范数

对 $g=\sum_{k\in\mathcal Z}\widehat g(k)e^{ik\cdot\theta}$，标量、向量、矩阵和高阶张量分别在每个系数上用绝对值、$\sum_i b_i|g_i|$、$\sum_{ij}b_i b_j|g_{ij}|$ 以及所有指标权重之积的绝对和。再按 $e^{s|k|_b}$ 求和。矩阵允许单位化为 $c\,\mathbf1+M$，范数取 $|c|+\|M\|$。参数范数最后取 $\sup_\xi+\gamma\operatorname{Lip}_d$，记为 $\|\cdot\|_s$，参数只在 $G_\gamma$ 上取值。两分块向量取两块最大值，分块矩阵取最大行块范数和，高阶张量也对输入分块求和。所有乘积、矩阵作用和张量收缩都满足对应的乘积上界，因为 $b_i\ge1$。对单个矩阵块转置保范数。

平均指取零 Fourier 模。这等于乘积 Haar 概率下的积分。记 $L=\omega\cdot\partial_\theta$，$D$ 为全部角的导数。由 Fourier 系数逐项估计
$$
 \|Dg\|_{s-\alpha}\le \alpha^{-1}\|g\|_s,\qquad
 \|Lg\|_{s-\alpha}\le 4\alpha^{-1}\|g\|_s
 \quad(0<\alpha<s).
$$
这里 $D$ 作用在向量上时采用加权矩阵范数。因 $\omega_j\le3j^2$，$|\omega_j-\omega'_j|\le j^{-6}d(\xi,\xi')$，第二个估计同时控制参数差商。对每一角导数积分为零，两个导数交换与分部积分可以先对有限 Fourier 和施行，再在缩带后用绝对收敛传递。按这些范数解析意味着有绝对 Fourier 延拓至每个较小加权复带 $|\operatorname{Im}\theta_j|<s' b_j$。这不要求无穷多个独立的裸相位坐标 $z_j$ 在该复带上形成 $\ell^2$ 向量。

**反演。** 若 $\langle g\rangle=0$，取零均值逆，逐非零模除以 $ik\cdot\omega$。有
$$
 \|L^{-1}g\|_{s-\alpha}\le \gamma^{-1} L_\alpha\|g\|_s,
 \qquad L_\alpha=\exp(100/\alpha).
\tag{5}
$$
事实上记 $M=|k|_b\ge1$，支撑数为 $r$，则 $M\ge\sum_{j=1}^r j^{10}\ge r^{11}/11$。每个 $j^{12}|k_j|^2\le M^2$。由
$r\le2M^{1/11}$ 和 $\log(1+M^2)\le3M^{2/5}$ 得 $\log\mathfrak D(k)\le 8\sqrt M$。两个端点的分式差表明逆乘子的上界与加权差商之和至多为
$$
 (\mathfrak D(k)+M\mathfrak D(k)^2)/\gamma
 \le e^{20\sqrt M}/\gamma .
$$
最后 $20\sqrt M-\alpha M\le100/\alpha$。这一步只在好集的两点上比较。后面用多项式递减带损失来吸收指数代价。

## 3　扰动的实际解析估计

现在用 $y=(I-I^0)/\gamma$，并把能量除以 $\gamma$，去掉常数。对平移后的 Hamilton 量 $\mathscr H$，运动场为
$$
 X=(\mathscr H_y,-\mathscr H_\varphi)
   =(\omega+\gamma y,0)
     +(\varepsilon P_I,-(\varepsilon/\gamma)P_\varphi).
$$
后一对导数在 $I=I^0+\gamma y$ 取值。记 $K=(\theta+u,v)$，$U=(u,v)$。若 $\|U\|_s\le1/8$，$s\le h$，则扰动场 $Y=X-(\omega+\gamma y,0)$ 和对 $(\varphi,y)$ 至二阶的导数在 $K$ 处各满足
$$
 \|D_{\rm st}^jY(K)\|_s\le C_h|\varepsilon| B/\gamma,\qquad j=0,1,2 .
\tag{6}
$$
这里对外频的无界仿射项不取向量范数。

为证此式，固定单项 $p,q$，$N=|p+q|_1>0$，$M=\sum b_j(p_j+q_j)$。冻结参数，在 $u_j$ 上加任意模小于 $1/4$ 的复常数，在实际 $I_j$ 上加模小于 $a_j/4$ 的复常数。因为 $\gamma\|v_j\|\le 1/(8 b_j)\le a_j/8$，平方根的相对变量在 Wiener 代数中范数至多 $3/8$。二项式级数给出 $\|\sqrt{2I_j}\|\le 4 j^{-4}$，角因子除去 $e^{\pm i\theta_j}$ 后范数至多 $e^{3/8}<2$。因此单项不含系数时至多为 $8^N e^{sM}$。对角和实际作用量做总阶至 4 的 Cauchy 估计，每一导数分量至多为
$$
 24\cdot 4^4 M^4\,8^N e^{sM}.
$$
取参数差商时，在两个端点的裸中心与修正之间作线段插值，以上 Cauchy 余量仍然成立。第四阶的逐分量界已计入新增微分指标的坐标代价，因此只需对位移取未加权的坐标绝对和。乘 $\gamma/d$ 后，裸中心位移至多为 $\gamma\sum_j j^{-6}$，角与缩放作用量的修正位移合计至多为 $1/4$，因为状态权均至少为一。合并上确界和差商时乘 $4$ 足够。线段位于可求值的工作域，两端才要求属于参数好集。

场与其二阶张量至多有三个空间指标，均在原单项支撑中。所以分量计数至多 $(2N)^3$，权重积至多 $M^3$。从作用量变成 $y$ 的链式因子至多为一。合并并用 $M^{10}e^{-h M}\le10!h^{-10}$，再按 (2) 求和即得 (6)。常数项对场没有贡献。这里所有导数都由原 Hamilton 函数给出，特别是对角分量的 Hessian 对称性得以保留。

## 4　自动约化。不预先假设近似图拉格朗日

记实际误差
$$
 E=X(K)-LK=(\gamma v+Y_1(K)-Lu,\ Y_2(K)-Lv),\qquad e=\|E\|_s/\gamma .
$$
将 $L\theta$ 理解为 $\omega$，先消去公共的无界项。假设
$\|U\|_s+\|DU\|_s\le 1/16$。置
$$
 A=\mathbf1+Du,\quad B_1=Dv,\quad
 N=\begin{pmatrix}A&0\\B_1&A^{-T}\end{pmatrix},\quad
 \mathcal J=A^TB_1-B_1^TA,\quad
 T=A^{-1}\mathscr H_{yy}(K)A^{-T}.
$$
$\mathcal J$ 是未归一化的拉回二形式矩阵。$A^{-1}$ 由单位化矩阵代数的 Neumann 级数给出。由 (3)、(6)，
$$
 \|N\|_s,\|N^{-1}\|_s\le3,\qquad
 \|T/\gamma-\mathbf1\|_s<1/4,\qquad
 \|T/\gamma\|_s,\ \|(\langle T\rangle/\gamma)^{-1}\|\le2.
$$
第二个不等式用 $\|A^{-1}-\mathbf1\|\le1/15$ 以及
$\|\mathscr H_{yy}/\gamma-\mathbf1\|\le1/16$ 即得。

下面两条平均恒等式均对有缺陷的图成立。
$$
 \langle\mathcal J\rangle=0,\qquad
 \langle A^TE_2-B_1^TE_1\rangle=0 .
\tag{7}
$$
前者展开 $Du^TDv$，沿两个角分部积分、交换混合导数即可。后者的每个分量是
$$
 -\partial_{\theta_j}[\mathscr H(K)]-Lv_j
 -\sum_i(\partial_j u_i)Lv_i
 +\sum_i(\partial_j v_i)(\omega_i+Lu_i).
$$
第一项是周期标量导数，最后两项中的乘积取平均后分部积分相消。含 $\omega_i$ 的级数由 $|\omega_i|\le 3 b_i$ 及张量范数绝对控制。平移后 $\mathscr H(K)$ 的线性部分为 $\sum_i\omega_i v_i$，也绝对收敛。故没有交换不可和级数。

设 $\mathcal B=D_{\rm st}X(K)$。从对缺陷定义逐角求导所得的恒等式
$L(DK)=\mathcal B DK-DE$ 和 Hamilton 矩阵条件直接求得
$$
 L\mathcal J=-(DE_1)^TB_1-A^T DE_2+(DE_2)^TA+B_1^T DE_1 .
$$
由 (7)、(5) 及单次导数估计，若 $0<3\alpha<s,\ \alpha\le1$，则
$$
 \|\mathcal J\|_{s-2\alpha}\le3 L_\alpha e/\alpha .
\tag{8}
$$
这个误差恰是多内角相对单个内角新增的一项。

用 $N^{-1}=\begin{pmatrix}A^{-1}&0\\-A^TB_1 A^{-1}&A^T\end{pmatrix}$，逐块相乘有
$$
\begin{aligned}
 N^{-1}(\mathcal B N-LN)&=\begin{pmatrix}0&T\\0&0\end{pmatrix}+\mathcal R,\\
 \mathcal R_{\bullet 1}&=N^{-1} DE,\qquad \mathcal R_{12}=0,\\
 \mathcal R_{22}&=-\mathcal J T-(DE_1)^TA^{-T}.
\end{aligned}
\tag{9}
$$
第一列即切向方程。第二列下块中的导数用
$-A^T L(A^{-T})=(LA)^TA^{-T}$ 消去，再用
$LA=\mathscr H_{y\varphi}A+\mathscr H_{yy} B_1-DE_1$，即得所列两项。由 (8)，$\|\mathcal R\|_{s-2\alpha}\le12\gamma L_\alpha e/\alpha$。

## 5　两次反演和一条可求和的误差递推

令 $g_1=A^{-1}E_1$，$g_2=A^TE_2-B_1^TE_1$。注意
$$
 N^{-1}E=(g_1,\ g_2-\mathcal J g_1).
$$
在右侧第二分量只反演严格零平均的 $g_2$。设
$$
 w=L^{-1}g_2,\quad c_0=-\langle T\rangle^{-1}\langle g_1+T w\rangle,\quad
 \xi_2'=w+c_0,\quad \xi'_1=L^{-1}(g_1+T\xi'_2),\quad
 \Delta U=N\xi'.
$$
这里 $\xi'$ 只是修正列，与作用量参数 $\xi$ 无关。平均条件保证两次反演都可作。利用 $\|g_i\|\le2\gamma e$，每次反演缩带 $\alpha$，得到
$$
 \|w\|_{s-\alpha}\le2L_\alpha e,\quad
 \|c_0\|\le12L_\alpha e,\quad
 \|\xi'\|_{s-2\alpha}\le30L_\alpha^2 e,\qquad
 \|\Delta U\|_{s-2\alpha}\le90L_\alpha^2 e .
$$
因此修正及其角导数在 $s-3\alpha$ 上的范数之和至多 $180 L_\alpha^2 e/\alpha$。实系数的共轭对称性由逐模求逆、均值和矩阵运算保持。

把 $\Delta U$ 代入真实方程，由 (9) 得
$$
 E+\mathcal B\Delta U-L\Delta U=
 N\big(\mathcal R\xi'+(0,-\mathcal J g_1)\big).
$$
上界为 $1098\gamma L_\alpha^3e^2/\alpha$。当 $U+t\Delta U$ 对 $0\le t\le1$ 整段在 (6) 的范围内，Taylor 余项由 (3)、(6) 控制为 $4050\gamma L_\alpha^4 e^2$。于是
$$
 e_{\rm new}\le8192 L_\alpha^4e^2/\alpha .
\tag{10}
$$

令 $s_0=h$，$\alpha_n=\alpha_0/(n+1)^2$，$s_{n+1}=s_n-3\alpha_n$，则 $s_\infty>h/2$。修正的线性系数和 (10) 的二次系数均不超过 $\exp(C_*(n+1)^2)$。起始 $U_0=0$，由 (3) 得 $e_0\le e^{-10 C_*}$。逐步展开 (10) 得
$$
 e_n\le\exp\left[
 -C_*2^n\left(10-\sum_{j<n}\frac{(j+1)^2}{2^{j+1}}\right)\right]
 \le e^{-4C_*2^n}.
\tag{11}
$$
所用无穷级数为 $6$。因 $(n+1)^2\le3\cdot2^n$，每步修正连同角导数至多 $e^{-C_*2^n}$。其和小于 $1/16$。归纳时先用截至本轮的 (11) 控制包括本次修正在内的部分和，因此在使用 (10) 推向下一步前，整段的假设已成立。这样不需要在无限步后补设任何小性条件。

## 6　回到真实的 Hilbert 相空间

由 (11) 和多项式缩带，$U_n$ 连同 $DU_n$ 在 $h/2$ 带收敛，$L U_n$ 也在该带收敛。$\|U\|_{h/2}+\|DU\|_{h/2}<1/16$，估计包含参数 Lipschitz 项。极限满足 $X(K)=LK$，且由 (8) 和 (11) 有 $\mathcal J=0$。因此图上拉回的 $d\lambda$ 在任何两条有限角方向上都为零。它们的系数是 $\gamma\mathcal J$ 的相应条目，所需级数绝对收敛。

每个 Fourier 项只含有限个角，有限和按实角一致逼近。每个系数在 $d$ 下 Lipschitz，故 $u,v$ 在实角与好参数的积拓扑下联合连续。又
$$
 \tfrac{15}{16}a_j\le I_j^0+\gamma v_j\le \tfrac{33}{16}a_j.
$$
固定物理相位 $\varphi$，由 $\|Du\|<1/16$，以压缩映射解
$w=-u(\varphi+w;\xi)$ 即反解 $\theta$。这里先在有界实位移中迭代，最终模 $2\pi$。对只改变有限个角的两点沿最短弧积分，再利用积连续性传递到任意两点，可得所需的上确界距离收缩。迭代收敛对参数和角一致，逆也是积连续的。每个物理模非零，再由角反解可重建 $\theta$。正向映射到 $z$ 的连续性来自 $\sum_{j>N} a_j\to0$ 的统一尾界。故每一环面是紧拓扑嵌入。

沿 $\theta(t)=\theta_0+t\omega$，所有校正项均可在有界实时间区间逐项求导，导数由 $L$ 给出。每个坐标的极坐标运动方程来自 $X(K)=LK$。又
$$
 \sum_j j^4 |z_j|^2\le \tfrac{33}8\sum_j j^{-4}<\infty .
$$
尾估计对所有实时间及所有参数一致，故 $z(t)$ 在无界算子的图范数中连续。坐标方程右侧在 $\ell^2$ 中连续，其 Bochner 积分逐坐标给出 $z(t)-z(0)$，因而解在 $\ell^2$ 中强可微。非线性场在邻域内局部 Lipschitz，将共同线性酉群移到相互作用表象即得唯一性。每个有限维角投影的频率都无整数关系，非零字符的时间平均为零。有限角三角多项式在乘积环面连续函数中一致稠密，所以每条图上轨道均按 Haar 概率等分布，从而稠密。不会出现只在某个真子环面上传播的额外关系。

## 7　从参数到初态

[产品测度证明](product-measure.md)使用的 $c$ 可取 $1/16$。其全部假设已在以上各节得到。具体而言，固定任一 $\varphi$，真实归一化作用量为
$$
 t_i=(I_i-a_i)/a_i=\xi_i+g_i(\xi),\qquad
 g_i=\gamma v_i(\theta(\varphi,\xi);\xi)/a_i .
$$
有 $|g_i|\le c\gamma/i^2$，$\operatorname{Lip}_d g_i\le c/((1-c)i^2)$。因此可逐分量延拓并反解，有限切片的体积倍率之积有限。该证明给出
$$
 C_{\rm phys}=1+8\exp(4/9+48/11).
$$
若 $G_\gamma$ 为空，第一步共振计数就已使右边的概率上界至少为一。非空时应用整套证明。$\gamma\le(2C_{\rm phys})^{-1}$ 时每个物理角至少覆盖一半的产品初值。以上得到的是具有裸频率增长、非退化逐模扭转和强高模衰减的特定无穷维系统。通用的低正则性、多重谱或无衰减无界非线性扰动还需别的估计。

