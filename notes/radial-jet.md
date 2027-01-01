# 裸环面上的径向余项估计

[拉直引理](physical-flatten.md)把问题转到实 Hilbert 空间 $\mathcal X=\ell^2(\mathbb C)$ 的裸环面

$$
\mathcal C=\prod_{j\ge1}S(r_j),\qquad r_j>0,\qquad \sum_j r_j^2<\infty .
$$

写 $I_j(y)=|y_j|^2/2$、$c_j=r_j^2/2$，并记

$$
P(y)=\sum_j|I_j(y)-c_j| .
$$

在 $\mathcal C$ 的一个统一 Hilbert 邻域上，若 $K$ 为实值 $C^6$ 函数，且 $K=DK=0$ 于 $\mathcal C$，则 $|K(y)|\le C P(y)^2$。若 $L$ 为 Banach 值 $C^2$ 函数且 $L=0$ 于 $\mathcal C$，则 $\|L(y)\|\le C P(y)$。

## 1　选取径向坐标

对给定 $y$，取同相点 $x\in\mathcal C$，即 $x_j=r_j y_j/|y_j|$ 当 $y_j\ne0$，零分量可任选相位。写 $e_j$ 为第 $j$ 个坐标中沿 $x_j$ 的实单位向量，$h=y-x=\sum_j h_j e_j$，其中 $h_j=|y_j|-r_j$。于是

$$
2P(y)=\sum_j |h_j|(|y_j|+r_j),\qquad
R_h:=\sum_j r_j|h_j|\le2P(y),\qquad
\|h\|^2\le2P(y).
$$

同相点实现到 $\mathcal C$ 的最短距离。$\mathcal C$ 在 Hilbert 范数下紧致，因为有限坐标球面紧致，而高指标平方尾统一趋零。可取 $\rho>0$，使到 $\mathcal C$ 距离小于 $4\rho$ 的邻域包含在函数定义域中，所需各阶导数在其上一致有界。以下称 $r_j\le\rho$ 的指标为小半径指标。沿至多三个小半径坐标的直径替换分量时，整条线段都在该邻域内。大半径指标的 $r_j^{-1}$ 统一有界，直接使用导数界。

记 $\partial_i=D[\,e_i\,]$。对第 $i$ 个实径向坐标，把在 $+r_i$ 的导数记为 $p_i$，把 $(f(r_i)-f(-r_i))/(2r_i)$ 记为 $\Delta_i f$。一维积分给出

$$
(p_i-\Delta_i) f
=\frac{r_i}{2}\int_{-1}^1(1+t)\,\partial_i^2f(r_it)\,dt .
$$

这里省略了其余保持固定的坐标。不同坐标的这些算子可以交换。

## 2　径向 Hessian 的两个半径因子

在 $x$ 处写 $H_{ij}=\partial_i\partial_jK(x)$。我们证明

$$
H_{ij}=r_i r_j b_{ij}(x).
$$

$b_{ij}$ 对除 $i,j$ 外的坐标有一个 $C^2$ 延拓，其函数值及前两阶 Hilbert 导数一致有界。这个延拓只用于在另一个小半径坐标的直径上比较。

若 $i\ne j$ 都是小半径指标，按两个坐标的端点展开。$K$ 与 $DK$ 在四个端点组合都为零，因此

$$
p_i p_jK=(p_i-\Delta_i)(p_j-\Delta_j)K.
$$

右侧的双积分给出 $r_i r_j$ 乘四阶导数的有界积分。把其他坐标略微移出环面，仍用这个积分定义 $b_{ij}$，并用 $D^5K,D^6K$ 界定它的前两阶导数。若只有 $j$ 是小半径指标，则用 $p_i p_jK=p_i(p_j-\Delta_j)K$ 取得 $r_j$，再除以有统一正下界的 $r_i$。两指标均为大半径时直接用 $H_{ij}/(r_i r_j)$。

对角项需同时利用函数和梯度的端点条件。对小半径 $i$，固定其他坐标，设 $g(t)=\partial_i^2K(r_it)$。由在 $\pm r_i$ 的函数值和一阶导数均为零得

$$
\int_{-1}^1g(t)\,dt=0,\qquad
\int_{-1}^1t g(t)\,dt=0.
$$

令 $p(t)=g(1)+(t-1)g'(1)$。积分核 $(1+3t)/2$ 对仿射函数再现其在 $1$ 的值，核 $3t/2$ 再现其斜率。将 $g=p+(g-p)$ 代入两个矩恒等式，同时用带积分余项的 Taylor 公式，得到

$$
g(1)=r_i^2 b_{ii}(x),\qquad
|g'(1)|\le C r_i^2 .
$$

这里 $b_{ii}$ 是四阶导数的有界积分。对其他坐标仍以此积分延拓，获得同样的 $C^2$ 界。由于 $g'(1)=r_i\partial_i^3K(x)$，还得到 $|\partial_i^3K(x)|\le Cr_i$。对大半径指标，两个结论均直接由导数界和 $r_i^{-1}$ 的界得到。

## 3　三阶项及重复指标

先对有限支撑的 $h$ 估计。若 $k\notin\{i,j\}$ 是小半径指标，令 $x^{k,-}$ 由 $x$ 翻转第 $k$ 个坐标而来。在这条直径上把三阶导数与 Hessian 的差商比较，得到

$$
\begin{aligned}
\partial_i\partial_j\partial_k K(x)
&=r_i r_j\frac{b_{ij}(x)-b_{ij}(x^{k,-})}{2r_k}\\
&\quad+r_k\int_{-1}^1 \frac{1+t}{2}\,
 D^4K(x_{\widehat k}+r_k t e_k)[e_i,e_j,e_k,e_k]\,dt .
\end{aligned}
$$

这里 $x_{\widehat k}$ 是将第 $k$ 个分量置零的向量。这个积分权与 $i,j$ 无关。对每个固定的 $i,j$，将第一项的差商写成

$$
D_k b_{ij}(x)+O(r_k).
$$

序列 $(D_k b_{ij}(x))_{k\notin\{i,j\}}$ 的 $\ell^2$ 范数由 Hilbert 一阶导数范数控制，误差序列由统一二阶导数界和 $(r_k)\in\ell^2$ 控制。因此这些差商本身有统一的 $\ell^2$ 界。这里的二阶导数界是使用 $C^6$ 的地方，它使不同坐标直径上的差商能与同一个点的梯度比较。

将第一项乘 $h_i h_j h_k$ 后先对 $k$ 收缩，所得绝对值总计至多 $C R_h^2\|h\|$。对积分项，固定 $k$，先以去掉第 $k$ 分量的 $h$ 收缩 $i,j$，再用四阶导数的算子范数。这给出总界 $C R_h\|h\|^2$。如果只在 $i=j$ 上收缩，使用 $\sum_i|h_i|^2\le\|h\|^2$ 得到相同上界。对大半径的 $k$ 无需求差商，直接对三阶导数作收缩，并用 $\sum_{r_k>\rho}|h_k|\le R_h/\rho$。

具体的重复指标计数如下。记 $A_3$ 为约束 $i,j\ne k$ 的三重收缩，$B_3$ 为其中 $i=j$ 的部分，$C_3=\sum_i h_i^3\partial_i^3K(x)$。三阶全收缩为 $A_3+2B_3+C_3$，因为三阶导数对称。上述论证已估计前两项。由第 2 节的对角三阶界，$|C_3|\le C R_h\|h\|^2$。从而

$$
|D^3K(x)[h,h,h]|
\le C\bigl(R_h^2\|h\|+R_h\|h\|^2\bigr) .
$$

按有限支撑逼近并用 Hilbert 张量连续性传到一般 $h$。

## 4　径向余项与角向导数

Hessian 的两个半径因子给 $|D^2K(x)[h,h]|\le C R_h^2$。现在在同相点展开至三阶。常数项和一阶项为零，第四阶余项至多 $C\|h\|^4$。在固定的小邻域内 $\|h\|\le1$，故

$$
|K(y)|\le C\bigl(R_h^2+R_h\|h\|^2+\|h\|^4\bigr)
\le C P(y)^2 .
$$

对 Banach 值 $L$，若 $i$ 是小半径指标，则 $\Delta_i L=0$，由第 1 节的积分公式有 $\|\partial_iL(x)\|\le Cr_i$。大半径指标直接满足同样的界。于是 $\|DL(x)[h]\|\le C R_h$，二阶 Taylor 余项至多 $C\|h\|^2$，给出 $\|L(y)\|\le CP(y)$。

现在设光滑标量余项 $R$ 满足 $R=DR=0$ 于 $\mathcal C$。对 Banach 值函数 $L=DR$ 应用上述结论，有 $\|\nabla R(y)\|\le CP(y)$。取有界实数列 $\eta$，$\|\eta\|_\infty\le1$，定义

$$
D_\eta R(y)=DR(y)[i\eta y] .
$$

环面上的曲线 $t\mapsto e^{it\eta}x$ 在 Hilbert 范数中可微，且始终属于 $\mathcal C$。沿曲线对 $DR=0$ 微分，得 $D^2R(x)[\,\cdot\,,i\eta x]=0$。链式法则因此给 $D_\eta R=D(D_\eta R)=0$ 于 $\mathcal C$。它到六阶的导数界可由 $R$ 到七阶的导数界统一控制，与 $\eta$ 无关。再次应用标量结论，得到

$$
\|\nabla R(y)\|\le C P(y),\qquad
|D_\eta R(y)|\le C P(y)^2\quad(\|\eta\|_\infty\le1).
$$

下一章用这些估计控制[法向修正](normal-connection.md)。
