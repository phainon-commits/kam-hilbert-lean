# 共同空间 Hamilton 提升、Gram 接口与边界

沿用 [共同空间归约](linear-reducibility.md) 的正号 $\dot y=i(\alpha D_2+\varepsilon P)y$。以下把它嵌入“双通道共用空间算子、状态非线性仅含 Gram 数据”的问题。公共空间参数 $\alpha$ 固定，独立于 Gram 图的内角。

## 正合辛提升

取第一参量共轭线性的内积，设 Liouville 一形式

$$
\lambda=A(d\theta)-\tfrac12\operatorname{Im}\sum_{j=0}^1\langle x_j,dx_j\rangle .
$$

在 $\iota_{X_{\mathcal H}}d\lambda=d\mathcal H$ 约定下，公共 Hamilton 部分是

$$
-A(\Omega)+\tfrac12\sum_{j=0}^1
\langle x_j,(\alpha D_2+\varepsilon P(\theta,\alpha))x_j\rangle .
\tag{1}
$$

公共二次能量前的正号对应空间速度 $+i(\alpha D_2+\varepsilon P)x_j$。加上任意实解析的 $F(\theta,M,D,R,I)$。普通的 Hamilton 微分在 $D(D_2)^2$ 上用图范数理解，状态导数的代表在 Hilbert 空间中。作用量导数中无界自由项与角无关，角依赖的公共导数由 $\frac{\varepsilon}{2}\sum_j\langle x_j,\partial_\theta P\,x_j\rangle$ 给出，可连续延至全 Hilbert 空间。

对保留参数，取已构造的 $U(\theta,\alpha)$，将共同状态换元固定为 $x_j=U(\theta,\alpha)z_j$。定义

$$
\eta_\ell(\theta,\alpha,z)
=-\tfrac12\operatorname{Im}\sum_{j=0}^1
\langle z_j,U^*(\partial_{\theta_\ell}U)z_j\rangle,\qquad
A_{\rm old}=A_{\rm new}-\eta .
\tag{2}
$$

状态一形式的拉回恰增加 $\eta(d\theta)$，所以 (2) 使完整的一形式精确相等。这个变换联合实解析于 $(\theta,A,z)$，对保留参数 Lipschitz。实解析性可把实 Hilbert 空间复化后将内积作为复双线性表达延拓，角上的星号由共轭反射延拓。共同域也由 $U,U^{-1}$ 保持。

由归约等式的正号，

$$
U^*\partial_\Omega U=i(U^*(\alpha D_2+\varepsilon P)U-\Lambda_\infty),
$$

故 $\eta(\Omega)$ 等于负的公共二次能量差。将 (2) 代入 (1)，得到精确变换的完整能量

$$
-A_{\rm new}(\Omega)+
\tfrac12\sum_j\langle z_j,\Lambda_\infty z_j\rangle
+F(\theta,M,D,R,I).
\tag{3}
$$

共同酉变换保持全部 Gram 量，所以 $F$ 及其参数条件原样保留。即使 $U(\theta,\alpha)$ 在空间上混合无穷多个模态，(2) 与 (3) 依然成立。

可以直接核对作用量速度而无需对无界能量取全空间微分。记 $C_\ell=U^*\partial_\ell U$、$B=U^*(\alpha D_2+\varepsilon P)U$，在共同图域上有

$$
\partial_\Omega C_\ell=iU^*(\varepsilon\partial_\ell P)U
+i[\Lambda_\infty,C_\ell].
\tag{4}
$$

例如由 $\partial_\Omega C_\ell=\partial_\ell C_\Omega+[C_\ell,C_\Omega]$ 与 $C_\Omega=i(B-\Lambda_\infty)$，再用 $\partial_\ell B=U^*(\varepsilon\partial_\ell P)U+[B,C_\ell]$ 得到 (4)。所有角导数在图代数中存在，因此交换子在域中合法。沿 (3) 的强解，通道非线性生成元是有界斜自伴通道矩阵，与逐通道的 $C_\ell$ 交换，故在对两行求和时抵消。用 (4) 对 (2) 求时间导数，得到

$$
\dot\eta_\ell=-\tfrac{\varepsilon}{2}
\sum_j\langle x_j,(\partial_\ell P)x_j\rangle .
$$

所以原作用量方程恰由 $\dot A_{\rm old}=\dot A_{\rm new}-\dot\eta$ 恢复。对温和解可先以强解逼近并在紧时间区间传递状态和这个有界作用量积分。

## 接入非平衡 Gram 图

若 $F$ 满足已述非平衡图的独立扭转、解析域及小除数假设，可在 (3) 上直接使用原图。记内角为 $\vartheta$、底角为 $(\theta,\vartheta)$，图上的通道酉框架为 $T(\theta,\vartheta)$，相位校正常数为 $\rho_\pm$，作用量原函数为 $\mathcal A(\theta,\vartheta)$。将正常模态相位行写为 $w_\pm$，选择它们正交并使平方范数分别为 $(m+r)/2,(m-r)/2$。则原轨道和原作用量由

$$
x=U(\theta,\alpha)^{\oplus2}T(\theta,\vartheta)
    \begin{pmatrix}w_+\\w_-\end{pmatrix},\qquad
A_{\rm old}=\bar A+\mathcal A(\theta,\vartheta)-\eta(\theta,\alpha,w)
\tag{5}
$$

给出。正常模态角速度是 $+\lambda^\infty_{\alpha,k}+\rho_\pm$，正号来自 (1)。若两行重叠，使用共同模态相位和独立的相对行相位，速度分别为 $\lambda^\infty_{\alpha,k}+\rho_-$ 和 $\rho_+-\rho_-$。若支撑不交，直接给每个非零模态一个相位即可。公共修正 $\eta$ 本来可写在 $T(\theta,\vartheta)w$ 上，但同一空间算子作用两行使该协向量在通道酉矩阵下不变。一般仍依赖 $w$ 的空间相位。

因为 $U$ 酉且 $T$ 为有限通道矩阵，$\ell^2$ 的模态尾和在全部相位上同时一致控制像的尾截断误差。再用 (2) 的有界二次型性质，(5) 对可数积相位、底角及选定行振幅联合连续。在固定支撑层上可逆读相位，得到拓扑嵌入。对任意有限组相位连同底角，嵌入实解析。如果
$\sum_k k^4(|w_{+,k}|^2+|w_{-,k}|^2)<\infty$，整个环面为强流。只具平方可和性时，同一构造给出温和环面。有限支撑的各向同性由正合辛提升保持。轨道是否在整个嵌入环面稠密，另由所有角速度之间的有限支撑整数关系决定。

若固定好 $\alpha$ 时的条件初值分布在质量球上保持通道 $SU(2)$ 不变，采用共同酉 $U$ 保持其 Gram 向量，非平衡图原来的球面补概率界适用。对 $\alpha$ 采用 $[1,2]$ 上的 Lebesgue 概率时，先对几乎每个保留的 $\alpha$ 用该条件估计，再积分并加入参数剔除量 $C_{\rm bad}\gamma$。例如，可将 $\alpha$ 与通道不变的初值独立抽样。

## 三个边界例

**共振区的线性宽度。** 取一维 $\Omega=9/2$，只耦合 $e_1,e_2$，令
$P(\theta)=e^{i\theta}|2\rangle\langle1|+e^{-i\theta}|1\rangle\langle2|$。
相互作用表象中耦合相位为 $(\Omega-3\alpha)t$。再旋转半个相位，得到常系数二阶矩阵，其对角差为失谐量 $\Omega-3\alpha$。从 $e_1$ 出发，到 $e_2$ 的最大振幅为

$$
\frac{|\varepsilon|}{\sqrt{\varepsilon^2+(\Omega-3\alpha)^2/4}}.
$$

故 $|\alpha-3/2|\le2|\varepsilon|/3$ 时振幅至少 $1/\sqrt2$。若 (17) 的 $U$ 一致距恒等小于 $1/(2\sqrt2)$，由于中间流严格对角，任意时刻离开初始坐标线的范数至多 $2\sup\|U-\mathbf1\|<1/\sqrt2$，矛盾。因此一致近恒等的对角归约在这个例子中需要舍弃线性宽度的参数或采取共振块形式。

**去掉空间谱分离。** 如果公共自由算子取零，可令 $P$ 为 $L^2([0,1])$ 上乘以 $s$ 的有界自伴算子，再酉等价到 $\ell^2$。当 $\varepsilon\ne0$ 时，$\varepsilon P$ 没有点谱。若周期酉 $U$ 把它变成常对角 $\lambda_j^\infty$，取任一列 Fourier 系数 $u_{j,k}$，得到
$(\varepsilon P-\lambda_j^\infty-k\cdot\Omega)u_{j,k}=0$。
每个系数必为零，与该列范数为 1 矛盾。它也说明一般有界的无限重谱模型不能直接用本证明替代。

在有二次谱时也不能直接假定扰动与裸对角阵的交换子有界。例如 $Se_j=e_{2j}$，取 $P=S+S^*$，则 $P$ 有界自伴，而 $[D_2,S]e_j=3j^2e_{2j}$。对 $P$ 的交换子在正整数模态上仍无界。证明只要求同调方程解 $X_n$ 的交换子有界。

**去掉外频小除数假设。** 可取有超指数有理近似的无理数 $\omega$，令 $\Omega=(1,\omega)$。例如递归选十进制位指数 $N_\ell$ 增长得足够快，$\omega=\sum_\ell10^{-N_\ell}$，让截断对应的 $k_\ell$ 满足 $0<|k_\ell\cdot\Omega|\le e^{-4h|k_\ell|_1}$。令 $f=\sum_\ell e^{-2h|k_\ell|_1}\cos(k_\ell\cdot\theta)$，则 $P=f\mathbf1$ 属于带宽 $h$ 的 Wiener 类。任何实解析周期酉对角归约的非零矩阵元 $u_{ij}$ 都满足
$\partial_\Omega u_{ij}=i(\alpha i^2-\lambda^\infty_j+\varepsilon f)u_{ij}$。
它在稠密角轨道上的模固定，因而模处处是正的常数。除去其整数绕数后，可写成固定常数乘 $e^{ig(\theta)}$，其中 $g$ 周期实解析。取零平均部分即需 $\partial_\Omega g=\varepsilon f$，但其 Fourier 系数在 $k_\ell$ 上无界。该例保留了二次空间谱，失效处是外频。

## 核验源码

[有限维校核脚本](../certificates/check_space_kam.py) 只使用 Python 标准库。它检查有限维同调矩阵的正负号、精确有界余项、已知周期酉换元的状态与作用量速度、共振窗口和异号分母差商。无限维域与收敛结论由上面的算子估计证明。
