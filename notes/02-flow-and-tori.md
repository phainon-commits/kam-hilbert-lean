# 原方程的全时间流与不变环面

沿用 [矩阵换框](01-matrix-reduction.md) 中固定的 $m>0$、$\mathscr U$ 和 Hamilton 规范。

## 公共项的定义域和可验证假设

源文件 $\mathrm{Common39}$ 保证两通道共用复线性生成元 $L(\theta)$。它本身只给出代数条件。$\mathrm{Rep37}$ 表示坐标生成元在相应点具有 Hilbert 向量代表。原二次型是

$$
\mathcal L(\theta,x)=\tfrac12\operatorname{Re}\langle-iL(\theta)x,x\rangle_X .
$$

若 $B(\theta)=-iL(\theta)/2$ 自伴，则 $\mathcal L(\theta,x)=\sum_j\langle x_j,B(\theta)x_j\rangle$，且 $i\nabla_{\mathbb R,x}\mathcal L=2iB(\theta)x=L(\theta)x$。对共域初值，微分在图范数下成立，余项由 $\|v\|\|B(\theta)v\|$ 控制。基准自由算子 $\mathrm{free27}(a)x=-i(a_k x_k)_k$ 对应 $B_*=-\operatorname{diag}(a_k)/2$、$D(B_*)=\{w:\sum_k |a_k w_k|^2<\infty\}$。对角模态的公共相位速度是 $-a_k$。

仅满足 $\mathrm{Common39}$ 时，可取两通道的 $L=\mathbf1$，从而 $\mathcal L=0$。由于 $\dot x=Lx$ 会使质量指数增长，仍需核实 Hilbert 上的斜自伴生成元与公共二次型的关系。

一个充分的动态假设是

$$
B(\theta)=B_*+V(\theta),\qquad B_*^*=B_*,
\qquad V(\theta)^*=V(\theta),\qquad
V\in C^1(\mathbb T^d,\mathcal B(\mathfrak h)).
\tag{1}
$$

这里 $C^1$ 是算子范数意义的，域为固定的 $D(B_*)$。它同时给出强流所需的时间正则性和作用量所需的全部角导数。若只求状态温和流，$V$ 连续即足。也可直接假定给定的公共酉传播子解 $2iB(\theta_t)$ 的方程，且保持选定的强解域与强可微性。相应的作用量公式另需公共角导数沿轨道可积，若要得到经典作用量方程可要求连续。

在源码的 $\mathrm{Regular28}$ 条件下，$\mathrm{Regular28.rep37}$ 识别了 Hilbert 代表的定义域。$\mathrm{Control28.split}$ 给出自由对角项加有界余项，同一余项公式在源势连续时给出沿角流的算子范数连续性。例如未变换的源 $L=-i\operatorname{diag}(a_k)+T(\theta)$，其中 $T$ 有界斜自伴且算子范数 $C^1$，直接满足 (1)。

源中的实际共用变换还给出一条强流入口。令 $D_{\mathrm{free}}=-i\operatorname{diag}(a_k)$，$S_{\mathrm{tr}}(\theta)=\mathrm{Train26.top}(b\mapsto\mathrm{base25}(b))$ 表示在当前角取值的共同空间酉矩阵，$H,Z$ 分别是非零和零对角谱的两个 $\mathrm{Control28}$ 见证。对常向量使用零谱的 $\mathrm{Control28.forward\_coord}$，逐坐标积分后得到算子范数方向导数 $\partial_\Omega S_{\mathrm{tr}}=S_{\mathrm{tr}}Z.\mathrm{total}$。这里配对见证的总项和 $S_{\mathrm{tr}}$ 均算子范数连续，故可先取算子值 Bochner 积分，再用其坐标识别。由酉性，$Z.\mathrm{total}$ 斜自伴。源中的 $\mathrm{Control28.diagonal\_top}$ 和 $\mathrm{Control28.split}$ 在共同域上联立给出

$$
D_{\mathrm{free}}S_{\mathrm{tr}}
=S_{\mathrm{tr}}(D_{\mathrm{free}}+Z.\mathrm{total}-H.\mathrm{total}),
\qquad
L_{\mathrm{tr}}S_{\mathrm{tr}}
=S_{\mathrm{tr}}(D_{\mathrm{free}}+V_{\mathrm{src}}+Z.\mathrm{total}),
$$

其中 $V_{\mathrm{src}}$ 为共同源生成元的有界部分。若 $V_{\mathrm{src}}$ 斜自伴，该式验证变换后的 $L_{\mathrm{tr}}$ 在共同域上斜自伴，并给出传播子
$\mathcal P_{\mathrm{tr}}(t,s)=S_{\mathrm{tr}}(\theta_t)\mathcal P_{\mathrm{src}}(t,s)S_{\mathrm{tr}}(\theta_s)^*$。
有界源只要沿流连续便给出温和传播子，沿流算子范数 $C^1$ 则由下述差商证明给出强传播子，再由 $S_{\mathrm{tr}}$ 的方向导数和域恒等式传递。作用量所需的全部角导数仍需对公共二次型单独核实。

## 构造公共传播子

设 $\theta_t=\theta_0+t\Omega$，$S(t)=e^{2itB_*}$，$F(t)=2iV(\theta_t)$。公共温和解从任意时刻 $s$ 的状态 $u_s$ 满足

$$
u(t)=S(t-s)u_s+\int_s^t S(t-r)F(r)u(r)\,dr .
\tag{2}
$$

在 $S(s-t)$ 相互作用表象中，这是一条系数为 $S(s-t)F(t)S(t-s)$ 的有界线性 ODE。系数强连续，局部算子范数有界，并且斜自伴。逐段 Picard 迭代给出整个实轴的唯一解，范数守恒，反向方程给出逆。因此得到酉传播子 $\mathcal P_{\theta_0}(t,s)$。

在 (1) 下，若 $u_s\in D(B_*)$，则解在整个实轴上属于该域，且在 $\mathfrak h$ 中强可微。置 $w_\eta(t)=(u(t+\eta)-u(t))/\eta$，平移积分端点后得到

$$
w_\eta(t)=S(t-s)w_\eta(s)+
\int_s^t S(t-r)\Bigl[F(r+\eta)w_\eta(r)+
\tfrac{F(r+\eta)-F(r)}{\eta}u(r)\Bigr]\,dr .
$$

由 (2) 在 $s$ 附近的表达式，$w_\eta(s)\to 2iB_*u_s+F(s)u_s$。在每个紧时间区间内，系数和非齐次项分别一致趋向 $F(r)$ 及 $F'(r)u(r)$。积分估计给出差商一致趋向相应积分方程的连续解。对每个 $t$，把 (2) 从 $t$ 写到 $t+\eta$，即有 $(S(\eta)-\mathbf1)u(t)/\eta\to u'(t)-F(t)u(t)$。由酉群生成元的定义，$u(t)\in D(B_*)$、$u'=2iB(\theta_t)u$，且 $u$ 在图范数下连续。传播子逆向同样保持域。

## 显式强流、温和流与作用量

对任意 $\theta_0,A_0$ 和 $x_0\in\Sigma_m$，设 $z_0=\mathscr U(\theta_0)^{-1}x_0$，并令

$$
\begin{aligned}
z(t)&=\mathcal P_{\theta_0}(t,0)\,
       e^{2itW'(m)}e^{-it\delta S_D/2}z_0,\\
x(t)&=\mathscr U(\theta_t)z(t),\\
A(t)&=A_0+\int_0^t d_\theta\mathcal L(\theta_s,x(s))\,ds .
\end{aligned}
\tag{3}
$$

$\mathcal P$ 对两通道各作用一次，因而与所有通道矩阵交换。在 (1) 下，作用量积分的第 $\ell$ 分量为

$$
\int_0^t \sum_{j=0}^1
\langle x_j(s),(\partial_{\theta_\ell}V)(\theta_s)x_j(s)\rangle\,ds.
\tag{4}
$$

角依赖公共项可以改变作用量。若 $B(\theta)$ 为常数，则 $A(t)=A_0$。若 $B(\theta)=\cos\theta_1\,\mathbf1$，则 $\dot A_1=-m\sin\theta_1(t)$。壳上的扰动角导数在两种情形均为零。

如果 $x_0\in D(B_*)^2$，用 [矩阵换框](01-matrix-reduction.md) 的式 (6) 对 (3) 求导，得到

$$
\dot x=2iB(\theta_t)x+2iW'(m)x+\tfrac i2K_0(\theta_t)x,\qquad
\dot A=d_\theta\mathcal H_0=d_\theta\mathcal L .
$$

所有通道矩阵均保持公共算子的域。共同空间酉演化与通道酉演化都保持标量 Gram 矩阵，所以 (3) 在每个实时间点仍在所选壳上。目标通道本征相位的角速度是 $-\delta/2,\delta/2$，其差为 $\delta$。只依赖质量的公共相位速度为 $2W'(m)=m[(6+\sqrt2)/2+r]$。

若初值只在 $X$，定义原温和方程为相对于同一个公共传播子的 Duhamel 方程

$$
x(t)=\mathcal P_{\theta_0}(t,0)x_0+
\int_0^t\mathcal P_{\theta_0}(t,s)N(\theta_s,x(s))\,ds,\qquad
N=i\nabla_{\mathbb R,x}(W+H_0/4).
\tag{5}
$$

负时间使用有向积分。两通道共用的酉算子保持 $M,D,R,I$，且 $N$ 是由这些量给出的通道多项式，所以与每个共用酉算子交换。于是 $y(t)=\mathcal P_{\theta_0}(0,t)x(t)$ 将 (5) 变成 $y(t)=x_0+\int_0^t N(\theta_s,y(s))\,ds$。非线性在 $X$ 的有界球上局部 Lipschitz。去掉 (3) 的 $\mathcal P$ 后直接用矩阵恒等式验证这个积分方程，得到全时间存在和唯一性。这个唯一性适用于原温和方程在整个 $X$ 中的解。作用量再由 (4) 唯一恢复。若采用自由群 $S$ 定义温和方程，把 (2) 代入 (5) 并交换紧区间上的 Bochner 积分，就得到等价定义。

对原自由对角项，连续 Hilbert 轨道的坐标型方程还可逐坐标乘以 $e^{i(t-s)a_k}$ 积分。因为整条有界余项和非线性沿轨道连续，所得标量积分是同一个 Hilbert Duhamel 积分的坐标，故坐标型定义与温和定义一致。

量词顺序是先固定 v40 输入并选择一个 $m,\mathscr U$，然后任取壳初值和正负时间。对于无界自由项，域外的一般壳初值只有温和正则性。例如在纯对角公共项下，若一支向量在 $D(B_*)$ 外，除去 (3) 的可微可逆通道因子后，强可微性将迫使该支属于生成元定义域。

## 公共 Floquet 归约和作用量协向量

若公共算子另有周期酉归约 $\mathscr W(\theta)$，设 $\mathscr W$ 在算子范数下解析，$B_F$ 自伴，$\mathscr W(\theta)$ 将 $D(B_F)$ 双向送到当前公共域，并在该域满足

$$
\partial_\Omega\mathscr W
=2iB(\theta)\mathscr W-\mathscr W\,2iB_F .
\tag{6}
$$

在 (1) 下，这等价于传播子等式
$\mathcal P_{\theta_0}(t,0)=\mathscr W(\theta_t)e^{2itB_F}\mathscr W(\theta_0)^*$。
定义实协向量

$$
\eta_\ell(\theta,z)=
-\tfrac12\operatorname{Im}\sum_j
\langle z_j,\mathscr W(\theta)^*
       (\partial_{\theta_\ell}\mathscr W)(\theta)z_j\rangle .
\tag{7}
$$

状态共同换元 $x_j=\mathscr W(\theta)z_j$ 把 $\lambda_X$ 拉回成 $\lambda_X+\eta(d\theta)$，因此它的精确辛提升取 $A_{\mathrm{old}}=A_{\mathrm{new}}-\eta$。由 (6) 得

$$
\eta(\theta,z)(\Omega)
=-\Bigl[\mathcal L(\theta,\mathscr W(\theta)z)
              -\sum_j\langle z_j,B_F z_j\rangle\Bigr].
$$

所以提升精确消去原能量公共项的角依赖。对强解可直接从此能量恒等式传递 Hamilton 方程。理由是状态点的微分在公共域上有 Hilbert 代表，域上的切向量在 $X$ 中稠密，再用 $d\lambda$ 的非退化性识别速度。对 (1) 下的温和解，先以公共域中的向量分别逼近两支初值，再作 Gram–Schmidt 正交化和范数归一化得到同壳的强初值。式 (3)、(4) 和 (7) 在紧时间区间上的连续性传递作用量公式。矩阵换框保持壳上的作用量，且可与共同酉变换交换。公共算子为常数时取 $\mathscr W=\mathbf1$，$\eta=0$，$B_F=B$。

对公共标量归约 $\mathscr W=e^{ig(\theta)}\mathbf1$，式 (6) 给出 $B(\theta)=B_F+(\partial_\Omega g)\mathbf1/2$，而作用量是 $A_{\mathrm{old}}=A_{\mathrm{new}}+M\,d_\theta g/2$。沿壳求时间导数正好得到 $d_\theta\mathcal L=M\,d_\theta\partial_\Omega g/2$。

## 有限相位与可数相位的嵌入

取 $B_F$ 的正交标准本征向量 $e_j$，本征值为 $b_j$。选取互不相交的非空有限或可数指标集 $J_+,J_-$，以及严格正的振幅 $r_{\sigma,j}$，满足

$$
\sum_{j\in J_\sigma}r_{\sigma,j}^2=m/2\qquad(\sigma=+,-).
$$

在 $S_D$ 的正负本征通道放置

$$
w_\sigma(\varphi)=\sum_{j\in J_\sigma}r_{\sigma,j}e^{i\varphi_{\sigma,j}}e_j,
\qquad z=\tfrac1{\sqrt2}(w_++w_-,\,w_+-w_-).
$$

$w_+,w_-$ 相互正交且等范数，所以 $z\in\Sigma_m$。对任意固定 $\bar A$，有嵌入

$$
\begin{aligned}
\mathcal I\;:\;
\mathbb T^d\times\mathbb T^{J_+}\times\mathbb T^{J_-}
&\longrightarrow
\mathbb T^d\times(\mathbb R^d)^*\times\Sigma_m,\\
(\theta,\varphi)&\longmapsto
\bigl(\theta,\bar A-\eta(\theta,z),\
\mathscr U(\theta)\mathscr W(\theta)^{\oplus2}z\bigr).
\end{aligned}
\tag{8}
$$

模态级数的 Hilbert 范数尾项在所有相位上一致趋于零，故 (8) 对积拓扑连续。给定像中的点，读出 $\theta$ 并逆转两种酉变换，再投影到每个 $e_j$，由 $r_{\sigma,j}>0$ 恢复全部相位。域紧而相空间 Hausdorff，故 (8) 是紧拓扑嵌入。若两个指标集都有限，角导数先由第一坐标读出，模态导数再由正振幅和正交性读出，故 (8) 是解析嵌入的有限维子流形。也可在可数积中只让有限个相位变化以得到解析切片，此时固定相位是否保持，取决于对应相位速度是否为零。独立选取有限支撑得到的有限维环面是原流的不变子集。

在 (8) 上，动力学由 $(\theta,\varphi)\mapsto(\theta+t\Omega,\varphi+t\nu)$ 给出，其中

$$
\nu_{\sigma,j}=2b_j+2W'(m)-\sigma\delta/2 .
\tag{9}
$$

若 $\sum_{\sigma,j}b_j^2r_{\sigma,j}^2<\infty$，所有点都在公共强解域内，且在归约侧也有图范数连续性。任意可数指标集都可选这种严格正的振幅，例如先按一一枚举取与 $2^{-n}/(1+|b_j|)$ 成比例的数，再将两支分别归一化。仅要求 $\ell^2$ 振幅时，(8) 仍给出温和流下的不变紧环面。有限支撑总满足图范数要求。

旋转稠密当且仅当不存在 $(k,\ell)\ne(0,0)$ 满足 $k\cdot\Omega+\ell\cdot\nu=0$，其中 $\ell$ 为有限支撑整数序列。若有关系，逐相位特征标恒定。若没有，则所有有限坐标投影上，任一非恒定指数特征标在 $[0,T]$ 的时间平均趋零。通过三角多项式一致逼近，任一非零非负连续函数的时间平均等于正的 Haar 平均，因而任意非空开柱集都被访问。v40 的两组小除数假设允许 $\Omega_1=2\delta$。若 $B_F=0$，两支相位的差为 $\nu_{-,j_-}-\nu_{+,j_+}=\delta$，遂出现关系 $\Omega_1+2\nu_{+,j_+}-2\nu_{-,j_-}=0$，环面仍然不变。

公共谱条件确有作用。若 $B$ 是乘法模型 $Bv(s)=s\,v(s)$ 在 $L^2([0,1])$ 上给出的常自伴算子，则任一非零 $v$ 的相关函数 $\langle v,e^{2itB}v\rangle$ 趋零，因为它是 $|v(s)|^2$ 的 Fourier 积分。选择足够大的固定时间间隔，沿轨道抽出的向量两两相距有正下界，故轨道没有紧闭包。乘上与时间有关的公共标量相位仍有同样结论。将其用在 $\Sigma_m$ 的任一 $D$ 本征通道，得到该例的平衡壳中没有紧不变环面。该模型与 $\ell^2(\mathbb N)$ 酉同构。
