# 无外部驱动的双向耦合与可数不变环面

双通道方程中，给定的外角曾经沿直线走。现在用一整列具有扭转的振子产生角运动，并让双通道数据反过来改变振子。从初值看，结论在非零 Gram 半径上给出一个物理补概率界。从动力学看，它保留原来的四次项与质量，完全去掉了外角及其共轭作用量。

## 1　原系统和物理采样

在三支复 Hilbert 向量 $(z,x_0,x_1)$ 上，$z$ 从 $j=1$ 编号，$x$ 的两支用同一个可数指标集。取每支的原始一形式为 $-\operatorname{Im}\langle u,du\rangle/2$，沿用 $\iota_{X_H}d\lambda=dH$。令 $I_j=|z_j|^2/2$，$M,D,R,I$ 为[非平衡壳](spin.md)的四个观测量。为避免和振子作用量混淆，本章将第四个观测量记为 $I_s$，写 $s=(D,R,I_s)$，$\beta=2+\sqrt2$。考虑自治 Hamilton 量
$$
 \begin{aligned}
 H={}&\sum_{j\ge1}\big(j^2 I_j+\tfrac12 I_j^2\big)
 +\tfrac12\sum_{\ell=0,1}\langle x_\ell,\Lambda x_\ell\rangle\\
 &+W(M)-\tfrac{\sqrt2}4 MD+\tfrac{\beta}8D^2
       +\varepsilon\big(P(z,\bar z)+M R f(z,\bar z)\big).
 \end{aligned}
\tag{1}
$$
$\Lambda$ 为任意实对角谱，$W$ 可取前述四次背景势。两支 $x$ 的共同强域为 $D(\Lambda)\times D(\Lambda)$。一般平方可和初值的 $x$ 方程在共同自由群的相互作用表象中成立，定义它只需有界的非线性场。

取 $A=8$，固定 $p_{\log}>2$。$P,f$ 可分别取[对数角权定理](logarithmic-kam.md)式 (1)、(2) 中的扰动和常数，也允许乘上或加上固定有限个低模相位的实三角多项式。在后种情形中只在这些模的振幅远离零的邻域定义。允许把若干个 $M R f$ 换成 $Q(M,D,R,I_s) f$ 的有限和，$Q$ 为任意实多项式。沿用对数角权章的实工作域假设，要求原函数在该域的 Hilbert 邻域实解析，并在实工作域及其有限坐标微分邻域等于所用表达式。模型 (1) 的一个直接选择是
$$
 f=\frac{\Re z_1}{|z_1|}\frac{\Re z_2}{|z_2|},\qquad
 P=\sum_{j\ge3}e^{-5h(\log(ej))^{p_{\log}}}
         \Re(z_1^2\bar z_j^2).
\tag{2}
$$
前者正是原来的两个余弦相乘。后者符合对数角权的净位移条件，并在无穷多对模之间交换作用量。若希望使用处处定义的多项式，可改取 $f=(\Re z_1)(\Re z_2)$。

取质量 $m$ 属于任意固定正紧区间，$M=m$，$r=|s|\in(0,m]$。在 $|D|<r$ 用 $R+iI_s=\sqrt{r^2-D^2}\,e^{i\varphi_0}$，并令 $z_j=\sqrt{2I_j}e^{i\varphi_j}$。固定任意全部实际相位 $\varphi$，将 $D\in[-r,r]$ 按长度取样，每个 $I_j$ 在 $[a_j,2a_j]$ 独立均匀取样，$a_j=j^{-8}$。对 $x$ 不要求给出其余数据的分布，结论对相同 Gram 数据的全部实现同时成立。


**定理。** 固定上述数据。存在 $C,c>0$，使 $0<\gamma\le1$、$|\varepsilon|\le c\gamma^2$ 时，对每个 $m,r,\varphi$ 都有以下结论。

在上述长度乘概率的测度下，删去至多 $C\gamma$ 的 $(D,(I_j)_{j\ge1})$ 初值，其余每个初态都在一个紧嵌入的不变环面上。该环面的约化部分是物理角 $\varphi$ 上的完整图，其运动与一列有理无关频率的平移共轭。每条约化轨道稠密且等分布。完整环面还包含 $x$ 的有效空间相位，允许额外频率与约化频率发生共振。环面在任取有限个参数角方向上各向同性。

振子轨道始终为强解。两支 $x$ 对 $D(\Lambda)\times D(\Lambda)$ 初值为强解，任意平方可和初值均为温和解。若先将高度按均匀概率取样，删去的概率至多 $\min(1,C\gamma/(2r))$。也可按任意通道 $SU(2)$ 不变概率选取 $x$，质量在上述紧区间内，$\mathbb E(1/r)<\infty$，再独立抽取实际振子作用量。振子相位可以预先固定，也可独立于作用量和通道数据抽取。此时漏掉的概率至多 $(C/2)\gamma\mathbb E(1/r)$。当 $\varepsilon\ne0$ 时，取 $\gamma$ 为充分大的固定倍数乘 $\sqrt{|\varepsilon|}$ 即得平方根阶。当 $\varepsilon=0$ 时，直接在未扰动图中排除极点与可数的有限整数关系零集，得到满测度图族。

## 2　决定符号的归约

记 $F=W-\sqrt2 MD/4+\beta D^2/8+\varepsilon MR f$。固定 $z$ 对 $F$ 取 Gram 偏导。与[非平衡壳](spin.md)式 (2) 相同，
$$
 G=2i(F_M\mathbf1+F_s\cdot S),\quad
 \dot x=i\Lambda x+Gx,\qquad \dot s=-4 F_s\times s .
$$
故 $M,r$ 严格守恒，即便此时 $z$ 本身受 $x$ 影响。置
$$
 I_0=-D/4,\quad
 R=\sqrt{r^2-16I_0^2}\cos\varphi_0,\qquad
 I_s=\sqrt{r^2-16I_0^2}\sin\varphi_0 .
$$
$\varphi_0$ 的速度为 $-4\partial_D F$，这里的导数在固定 $r,\varphi_0$ 下取。此时 $\partial_D R=-DR/(r^2-D^2)$、$\partial_D I_s=-DI_s/(r^2-D^2)$，而 $\dot D=4\partial_{\varphi_0}F$。故振子和球面同时满足 $\dot\varphi=H_{{\rm red},I}$、$\dot I=-H_{{\rm red},\varphi}$，其中
$$
 \begin{aligned}
 H_{\rm red}={}&\sqrt2 m I_0+2\beta I_0^2+
      \sum_{j\ge1}(j^2I_j+\tfrac12 I_j^2)\\
 &+\varepsilon\left(P+m\sqrt{r^2-16I_0^2}\cos\varphi_0\,f\right).
 \end{aligned}
\tag{3}
$$
这里直接保留了振子的原始 Hamilton 时间。只有球面作用量按 $-1/4$ 缩放。将整个能量照单个受迫球面的写法乘 $-4$，会把振子的速度也改掉。

在 (2) 上，耦合项给出 $\dot I_1$ 的贡献 $\varepsilon mR\sin\varphi_1\cos\varphi_2$，给出 $\dot D$ 的贡献 $-4\varepsilon m I_s\cos\varphi_1\cos\varphi_2$。两者一般同时非零。这是自治系统中实际的双向作用。


## 3　增加一个扭转方向的算术和解析界

取 $r\ge16\gamma$，否则删去全部高度就满足 $C\gamma$ 界。参数 $(t,\xi)$ 在
$$
 \mathcal X_r=[-r/4,r/4]\times[0,1]^{\mathbb N},\qquad
 d=\max\left(|t-t'|,\sup_{j\ge1}j^{-2}|\xi_j-\xi'_j|\right)
$$
上变化。令 $I^0_0=t$，$I_j^0=a_j(1+\xi_j)$，则
$$
 \omega_0=\sqrt2m+4\beta t,\qquad
 \omega_j=j^2+I_j^0,\qquad
 Q_*=\operatorname{diag}(4\beta,1,1,\ldots).
$$
在参数中删去 $|t|>r/4-2\gamma$ 的两条边带，并对非零有限整数列 $(l,k)$ 要求
$$
 |l\omega_0+k\cdot\omega_{\ge1}|
 \ge\frac{\gamma}{(1+l^2)\mathfrak D(k)},\qquad
 \mathfrak D(k)=\prod_{k_j\ne0}(1+j^{12}|k_j|^2).
\tag{4}
$$
若 $l=0$，按[产品概率估计](product-measure.md)第 1 节求和，乘以 $r/2$ 即可。若 $l\ne0$，固定全部 $\xi$ 直接切 $t$，一条坏窗的长度至多
$2\gamma/(4\beta |l|(1+l^2)\mathfrak D(k))$。这对 $(l,k)$ 可和，因为 $\sum_k\mathfrak D(k)^{-1}<\infty$。总删量 $O(\gamma)$，常数与 $r$ 无关。其余为紧集。

为在最后作概率积分，先同时构造整个图族。把满足上述全部约束的 $(m,r,t,\xi)$ 放在同一个紧集上，将每个系数的上确界与 Lipschitz 半范数都取在这个集合上。使用联合距离
$$
 d_*=\max\big(|m-m'|,|r-r'|,d((t,\xi),(t',\xi'))\big).
$$
高度切片的测度估计仍然只在固定 $(m,r)$ 时使用。对数角权和状态权在第零位各补一。将 Fourier 质量写为 $M'=|l|+\sum_{j\ge1}(\log(ej))^{p_{\log}} |k_j|$。分母权的对数较原来至多增加 $2\log(1+M')$。频率差商在该模上多出至多 $(\sqrt2+4\beta)|l|$。因此[对数角权证明](logarithmic-kam.md)第 2 节的反演代价 $L_a$ 和第 3 节的导数代价 $\mathcal D_a$ 仍可取为
$$
 \log\log(e^e+L_a)+\log\log(e^e+\mathcal D_a)
        \le C(1+a^{-1/(p_{\log}-1)}) .
\tag{5}
$$
所需的 $L$ 微分边界也保持，因为 $\omega_0$ 和其 Lipschitz 常数一致有界。

以 $I=I^0+\gamma y$，将 (3) 除以 $\gamma$，去掉常数。向量场为 $(\omega+\gamma Q_* y,0)+Y$。对 $K=(\theta+u,v)$、$\|(u,v)\|_s\le 1/8$，在对数角权定理的逐系数包络范数下有
$$
 \|D^j_{\rm st}Y(K)\|_s\le C|\varepsilon|/\gamma,\qquad j=0,1,2 .
\tag{6}
$$
这里 $0<s\le h$，常数与 $r$ 和 $\gamma$ 无关。振子部分连同 $P,f$ 已在该定理第 3 节证明。固定低模相位的三角多项式在正宽复带内有界，有限角平移后只是乘上几个指数级数，至三阶导数仍然有同型界。


新增的关键是靠近极点时 (6) 的常数。下界 $r\pm4t\ge8\gamma$ 允许我们在 $y_0=v_0$ 上再加模至多 $1/4$ 的复常数 $\zeta$。分别取
$$
 (r\pm4t)^{1/2}
 \left(1\pm\frac{4\gamma(v_0+\zeta)}{r\pm4t}\right)^{1/2}.
$$
括号中偏移的零阶包络至多 $3/16$。其 $\gamma$ 加权差商一致有界，因为 $4\gamma/(r\pm4t)$ 及其 $\gamma$ 加权差商分别至多 $1/2,5/16$。后一个界使用 $\gamma\cdot4\gamma(1+4)/(8\gamma)^2$。外面标量平方根的加权差商至多 $5\gamma/(2\sqrt{8\gamma})$。用二项级数和一次差分乘积法则便得每个根的一致包络界。相乘后正是 (3) 的根号。对 $y_0$ 的导数用半径 $1/4$ 做 Cauchy。对角因子只需同样的角偏移。所有扰动导数统一写成对 $(\varphi,y)$ 的导数后乘 $\varepsilon/\gamma$，高指标的 $y_j$ 导数附带 $\gamma\le1$。这样得到 (6)，也包含 Gram 多项式扩展。解析性只在使用的角和缩放作用量复邻域内要求。

## 4　图、物理覆盖与全时间提升

[可数自动约化](infinite.md)的平均恒等式与切向方程只用 Hamilton 结构和绝对收敛，故对 (3) 仍成立。扭转块现在是
$$
 T/\gamma=(\mathbf1+Du)^{-1}
       (Q_*+O(|\varepsilon|/\gamma^2))(\mathbf1+Du)^{-T}.
$$
$Q_*,Q_*^{-1}$ 都是恒等加单个对角元，属于单位化矩阵代数。将图和一阶角导数的允许半径缩小至固定 $c_0<1/32$，使 $T/\gamma$ 在该代数中距 $Q_*$ 至多 $1/(2\|Q_*^{-1}\|)$。这是可行的，因为上述误差常数一致。于是平均扭转的归一化逆有界。校正中原来的 $T$ 及其逆的常数只改变固定因子，无新的 $\gamma$ 损失。


具体地，用 $L_a,\mathcal D_a$ 分别控制一次缩带逆和一次角导数。自动约化余项由一次切向求导和一次对拉回二形式的反演控制。两次同调求解、一次校正求导与二次余项给出
$$
 \|\Delta U\|+\|D\Delta U\|\le C_a e,
 \qquad e_{\rm new}\le C_a e^2,\qquad
 C_a=C(1+L_a+\mathcal D_a)^{10},
$$
误差 $e=\|X(K)-LK\|/\gamma$，带宽可按每轮 $4a$ 计。第一个估计先保证整条校正线段留在允许球中，再使用第二个估计。选 $1<q<p_{\log}-1$，$a_n=a_*(n+1)^{-q}$，$a_*$ 足够小使 $4\sum a_n<h/2$。由 (5)，$\log C_{a_n}\le\exp(C(n+1)^{q/(p_{\log}-1)})$，因此 $\sum 2^{-n}\log C_{a_n}<\infty$。把二次递推展开，取 $-\log e_0$ 大于该级数加足够大的固定常数，可使 $e_n\le e^{-B2^n}$ 且 $\sum C_{a_n}e_n<c_0$。这就从 (6) 得到一个与 $m,r,\gamma$ 无关的小性阈值。极限满足不变图方程，拉回二形式为零，按 (4) 的无整数关系得到约化平移的稠密与等分布。

现固定实际相位，先反解 $\varphi=\theta+u$。由逐系数包络估计，有一列 $h_i\ge0,\ i\ge0$，$\sum h_i\le Cc_0$，使物理位移
$$
 g_0=I_0-t,\qquad g_j=(I_j-I_j^0)/a_j\quad(j\ge1)
$$
分别满足 $\|g_i\|_\infty\le\gamma h_i$、$\operatorname{Lip}_d(g_i)\le h_i$。这是因为 $w_j=a_j^{-1}$ 恰好抵消归一化，角反解的差商至多 $c_0/(\gamma(1-c_0))$，可分别乘上各行角导数的包络。


将 $c_0$ 取得使 $\sum h_i<1/4$。固定 $(m,r)$ 后，若好参数切片为空，第 3 节的共振剔除和极点边带界已给出整个高度盒的混合测度 $r/2\le C\gamma$。非空时，按[物理初值补概率](product-measure.md)逐坐标作裁剪的 Lipschitz 延拓，保留上述界。该证明对这里长为 $r/2$ 的第零区间仍成立。具体地，测度用 $dt\,d\mu(\xi)$，第零坐标边缘带长至多 $2\gamma h_0$，其余坐标边缘带总量至多 $r\gamma\sum_{i\ge1}h_i$。去掉这些带后反解位移是收缩。截断时始终保留第零坐标，尾误差至多 $C\gamma\sup_{j>N}j^{-2}h_j$。有限切片的体积倍率至多
$(1+h_0)\prod_{i=1}^N(1+i^{-2}h_i)\le e^{\sum h_i}$。坏参数集在盒中相对开，故用截断逆收敛与 Fatou 引理得到实际坏初值测度 $O(\gamma)$。乘四换回 $D$。这个转换未除以 $r$。按高度归一为概率时才出现 $1/r$。

固定 $\gamma$ 后，允许 $(m,r,t,\xi)$ 构成紧集，这里包括可能保留下来的 $r=16\gamma$ 端点。各步随全部参数连续，因为统一的系数包络允许先截断再取极限。真实初值的约化图族为紧集的连续像。在 $|D|<r$ 上取其逆像是可测事件，极点单独排除。独立地施加 Haar 通道旋转保持初值律及 $(M,r)$，并使给定 $(M,r)$ 后的自旋方向在球面上均匀。归一化面积在极点外等于 $dD/(2r)$ 与 $d\varphi_0/(2\pi)$ 的乘积。实际振子作用量独立于通道数据，故先在每组实际相位上应用此前的长度乘概率界，再对高度和相位积分，最后对 $(M,r)$ 积分。$\mathbb E(1/r)<\infty$ 保证 $r=0$ 的概率为零。

## 5　逐点还原完整不变环面

振子部分由 $I_j\asymp j^{-8}$ 和每个坐标的运动方程恢复，图域尾受 $\sum j^{-4}$ 一致控制。Hilbert 解析扰动梯度在实图上连续。按坐标积分后在 Hilbert 空间中识别原微分方程，就得到强解。以 $L$ 表示约化平移的方向导数，取[非平衡壳第 6 节](spin.md)的框架 $T_0$，令
$$
 T_0^*GT_0-T_0^*LT_0=\operatorname{diag}(i b_+,i b_-).
$$
这是对角矩阵，因为它与 $\operatorname{diag}((m+r)/2,(m-r)/2)$ 交换。$T_0$ 所需的两个平方根及其导数由第 3 节的估计在稍窄带上得到。$r>0$ 固定时允许常数依赖于 $r,\gamma$。$b_\pm$ 也是有正带宽的 Wiener 函数。用 (4) 解 $L\chi_\pm=b_\pm-\rho_\pm$，$\rho_\pm=\langle b_\pm\rangle$，取 $T=T_0\operatorname{diag}(e^{i\chi_+},e^{i\chi_-})$。


令 $(w_+,w_-)^t=T(\theta_*)^*x(0)$，其中 $\theta_*$ 为反解的初角。两行正交，平方范数分别为 $(m\pm r)/2$。沿已得的振子和球面解取
$$
 x(t)=T(\theta_*+t\omega)
 \begin{pmatrix}
 e^{it\rho_+}e^{it\Lambda}w_+\\
 e^{it\rho_-}e^{it\Lambda}w_-
 \end{pmatrix}.
\tag{7}
$$
Gram 数据恰为 (3) 的解。由 $LT=GT-T\operatorname{diag}(i\rho_+,i\rho_-)$ 验证 (7) 的原方程。若两行属于 $D(\Lambda)$，共同自由群与通道酉混合保持加权平方尾，完整空间相位的嵌入也在自由谱图范数中连续，(7) 在 Hilbert 空间中可强求导。一般平方可和行在自由群的相互作用表象中满足有界方程。局部唯一性在该表象中由局部 Lipschitz 积分方程给出。

将非零空间支撑的并记为 $J$。对每个 $j\in J$ 同时给两行乘相位 $e^{i\psi_j}$。若有共同非零坐标，再给第一行乘相对相位 $e^{i\zeta}$。这时 $\dot\psi_j=\lambda_j+\rho_-$，$\dot\zeta=\rho_+-\rho_-$。若两行支撑不交，只用 $\dot\psi_j=\lambda_j+\rho_{\pm}$，符号按该位点的行选。若 $r=m$，第二行恒为零。由振子相位与 Gram 角恢复 $\theta$，再从 $T^*x$ 读取相对相位和每个位点相位，所以映射单射。它是积拓扑到相空间的连续映射，连续性使用两行和振子的统一平方尾界。由紧性得嵌入。


最后直接计算拉回的一形式。空间及相对相位的系数是常数。两个 $\chi_\pm$ 贡献常数倍的全微分。$T_0$ 的第一、第二列分别贡献相反的角连接，合计为
$$
 -\tfrac12 r\,\frac{r-D}{2r}\,d\varphi_0
      =-(r/4+I_0)d\varphi_0 .
$$
除去闭项后，剩下 $-\sum_{j\ge0} I_j\,d\varphi_j$。在任一有限参数角切片上，缩带后的 Wiener 界控制一、二阶导数。振子修正 $v_j$ 及其一、二阶导数各为 $O(a_j)$，因为状态权为 $a_j^{-1}$。又 $I_j\asymp a_j$，所以 $\sqrt{I_j}$ 的两阶导数均为 $O(\sqrt{a_j})$。振子相位的一、二阶导数有统一界，故振子状态及其两阶导数的平方尾一致趋零。通道位点相位与相对相位的有限角微分受原两行平方尾控制，底角微分只另作用于有限矩阵 $T$。这些尾界允许对 Liouville 一形式求导并逐项求和。完整拉回二形式等于约化拉回二形式，因而为零。

