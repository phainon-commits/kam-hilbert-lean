# 具有一般跨谱矩阵的半阶共同空间归约

这里保持整个酉换框在算子范数下具有角解析性。[临界阶定理](endpoint.md)将在更弱的整框正则性下，允许包括振荡对角在内的一阶一般矩阵。

## 状态方程、假设与结论

在 $\mathfrak h=\ell^2(\mathbb N_0;\mathbb C)$ 上令 $Ne_j=(1+j)e_j$，$D_2e_j=j^2e_j$。记 $\mathfrak h^s$ 为 $N$ 的 Hilbert 尺度，负阶用完备化。取 $0\le\sigma\le1/2,\ \alpha\in[1,2]$，研究

$$
\dot y=iH(\theta,\alpha)y,\qquad
H(\theta,\alpha)=\alpha D_2+\varepsilon V(\theta,\alpha),\qquad
\dot\theta=\Omega .
\tag{1}
$$

设 $\varepsilon$ 实。在有限支撑向量上给出 $V$ 的矩阵，实角 Hermitian。假定 $V N^{-\sigma}$ 与 $N^{-\sigma}V$ 都延拓成带宽 $h>0$ 的有界算子值 Fourier Wiener 函数，并作为 $\alpha$ 的函数 Lipschitz 到相应 Wiener 空间。阶数 $\sigma$ 按 $N$ 计量，所以半阶相对二阶裸谱是四分之一幂。前一延拓定义 $V:\mathfrak h^\sigma\to\mathfrak h$，后一延拓也识别 $V:\mathfrak h\to\mathfrak h^{-\sigma}$。这两个定义在有限支撑向量上吻合。令

$$
D_{\rm st}(\alpha)=\operatorname{diag}\widehat V(0,\alpha),\qquad
B(\theta,\alpha)=\operatorname{diag}V(\theta,\alpha)-D_{\rm st}(\alpha).
$$

另假定 $B$ 是有界算子值 Wiener、参数 Lipschitz。静态对角 $D_{\rm st}$ 可有阶 $\sigma$ 增长。非对角矩阵 $V^\circ=V-\operatorname{diag}V$ 不加 Toeplitz、空间邻近或逐元素衰减假设。

用记号 $\|\cdot\|_{s,S,\gamma}$ 表示在参数集 $S$ 上 Wiener 空间值的上确界加 $\gamma$ 倍 Lipschitz 半范数。令

$$
M=\|V N^{-\sigma}\|_{h,[1,2],1}
 +\|N^{-\sigma}V\|_{h,[1,2],1}+\|B\|_{h,[1,2],1}.
$$

假定 $|k\cdot\Omega|\ge\gamma_0(1+|k|_1)^{-\tau_0}$ 对 $k\ne0$ 成立，并取整数 $\tau>d,\ \tau\ge\tau_0$。可用的常数是

$$
\begin{gathered}
O_*=1+\|\Omega\|_\infty,\qquad q=2\tau+2,\qquad a=\min(1,h)/8,\\
C_S=256 O_*^2,\qquad Z=12 C_S q!a^{-q},\qquad W=2^{q+2},\\
C_{\rm bad}=24\cdot5^d\sum_{\ell\ge0}2^{(d-\tau)\ell}
 [1+\log(2O_*)+(\ell+1)\log2]^2 .
\end{gathered}
$$

取 $0<\gamma\le\min(1,\gamma_0,(2C_{\rm bad})^{-1})$。在

$$
\frac{|\varepsilon|M}{\gamma}\le\frac1{128ZW}
\tag{2}
$$

下，存在闭集 $S_\infty\subset[1,2]$，补长至多 $C_{\rm bad}\gamma$。在此集上有周期解析酉换框 $U(\theta,\alpha)$ 和对角自治算子

$$
\Lambda_\infty=\alpha D_2+\varepsilon D_{\rm st}
 +\operatorname{diag}\mu_\infty,\qquad
\|\mu_\infty\|_{S_\infty,\gamma}\le8|\varepsilon| M,
$$

使

$$
\partial_\Omega U=iH U-iU\Lambda_\infty\quad\text{于 }\mathfrak h^2 .
\tag{3}
$$

$U$ 及其逆保持 $\mathfrak h^2$，在正复带上同时作为 Hilbert 空间和图域上的算子解析，对好参数 Lipschitz。其 Hilbert Wiener 距离至多

$$
\|U-\mathbf1\|_{h/2,S_\infty,\gamma}
\le \exp(9Z|\varepsilon|M/\gamma)-1,
$$

逆映射同界。固定 $M>0$ 时取 $\gamma=K|\varepsilon|M$、$K\ge128ZW$，足够小的 $\varepsilon$ 给线性阶坏参数长度。$M|\varepsilon|=0$ 可取恒等换框和全参数区间。

## 1．带空间权的 Schur 逆

写 $n_i=1+i$，$\Delta=i^2-j^2$，$K_k=1+|k|_1$。暂令

$$
\lambda_i=\alpha i^2+\varepsilon (D_{\rm st})_{ii}+\mu_i,\qquad
d_{ij,k}=\lambda_i-\lambda_j-k\cdot\Omega .
$$

假设 $|\varepsilon|M\le1/24$、$\sup|\mu_i|,\operatorname{Lip}\mu\le1/16$。对 $i\ne j$，$n_i^\sigma+n_j^\sigma\le i+j+2\le3|\Delta|$，所以相邻谱分离至少 $3/4$，并有

$$
|\lambda_i-\lambda_j|\ge\tfrac34|\Delta|,\qquad
|\Delta|\le\tfrac43(|d_{ij,k}|+O_*K_k).
\tag{4}
$$

对两个参数还成立

$$
|d_{ij,k}(\alpha)-d_{ij,k}(\alpha')|
\ge\tfrac34|\Delta||\alpha-\alpha'|,\qquad
\operatorname{Lip}(d_{ij,k})\le\tfrac54|\Delta|.
\tag{5}
$$

设好参数上非对角元满足 $|d_{ij,k}|\ge\delta_{n,k}=\gamma2^{-n}K_k^{-\tau}$。对固定行 $i,k$，谱差在正负两个半轴上分别至少按 $1/2$ 分离。因此 $1/d$ 的行 $\ell^2$ 范数至多 $5/\delta_{n,k}$。关键的带权估计是

$$
\sup_i\left(\sum_{j\ne i}\frac{n_i^2}{|d_{ij,k}|^2}\right)^{1/2}
\le 40 O_*K_k/\delta_{n,k}.
\tag{6}
$$

若 $n_i<8 O_*K_k$，用刚才的行范数再乘 $n_i$。否则 $i\ge1$ 且 $|\Delta|\ge(n_i/2)|i-j|$，由 (4) 得 $|d|\ge(n_i/4)|i-j|$。故该行范数至多 $4(\sum_{j\ne i}|i-j|^{-2})^{1/2}\le8$。换成列权 $n_j$ 时，将 $i,j,k$ 换成 $j,i,-k$ 即可。

对于两个参数，(4)、(5) 给出

$$
\operatorname{Lip}_\alpha(1/d)
\ \text{的端点上界}\ \le
2\left(|d'|^{-1}+O_*K_k/(|d\,d'|)\right).
$$

将 (6) 与 $|d|\ge\delta_{n,k}$ 代入行范数，再乘参数权 $\gamma$，普通行上界与加权差商之和可用
$C_S4^n K_k^q/\gamma$ 控制。若乘子的行 $\ell^2$ 范数为 $C$，逐行 Cauchy–Schwarz 给出
$\|(m\circ P)x\|^2\le C^2\sum_{ij}|P_{ij}|^2|x_j|^2\le C^2\|P\|^2\|x\|^2$。
列版由取伴随得到。因此将 $N^{-\sigma}V^\circ$ 输入行乘子 $n_i/d$，得到 $N^{1-\sigma}X$。将 $V^\circ N^{-\sigma}$ 输入另一侧乘子，得到 $X N^{1-\sigma}$。这里 $X_{ij,k}=-\varepsilon V^\circ_{ij,k}/d_{ij,k}$，对角 $X_{ii,k}$ 恒零。

任意带宽损失 $s\le1$ 吸收 $K_k^q$ 的代价至多 $3q!s^{-q}$。乘子逐模作用可以直接在 Wiener 空间值的 Lipschitz 范数中估计，无需 Fourier 模的独立 Lipschitz 常数可和。取 $s=a$、$n=0$，利用 $\|N^{-\sigma}V^\circ\|,\|V^\circ N^{-\sigma}\|\le2M$，得到

$$
\max\{\|X\|,\|N^{1-\sigma}X\|,\|XN^{1-\sigma}\|\}
\le Z|\varepsilon| M/\gamma
\tag{7}
$$

于新带 $h-a$ 和首轮允许参数集。加权算子的矩阵恒等式先在有限支撑向量上确认，再由 $N^{1-\sigma}$ 的闭性延拓到相应域。

## 2．首轮精确消去无界部分

令 $\Lambda_{\rm st}=\alpha D_2+\varepsilon D_{\rm st}$。原 $H$ 在实角上以 $\mathfrak h^2$ 为自伴域。确实，它在该域稠密且对称。对实 $R\to\infty$，
$\|N^\sigma(\alpha D_2\pm iR)^{-1}\|\lesssim R^{\sigma/2-1}\to0$，
由把 $j$ 分成 $j\le\sqrt R$ 和 $j>\sqrt R$ 即得。因此可因式分解
$H\pm iR=[\mathbf1+\varepsilon V(\alpha D_2\pm iR)^{-1}](\alpha D_2\pm iR)$
并用 Neumann 级数得到两侧满射。这也证明在该域闭。

按 (7) 所解 $X$ 在实角斜自伴，并满足

$$
[\Lambda_{\rm st},X]+i\partial_\Omega X=-\varepsilon V^\circ.
\tag{8}
$$

先在每个基向量上解释，右侧连同角导数给出 $\mathfrak h$ 向量，故由对角域定义 $X e_j\in\mathfrak h^2$。有限支撑推广后用闭性将等式传到 $\mathfrak h^2$。更具体，设 $G_2=\mathbf1+D_2$，

$$
G_2XG_2^{-1}=X+[D_2,X]G_2^{-1},\qquad
[D_2,X]=\alpha^{-1}(-\varepsilon V^\circ-i\partial_\Omega X
                         -[\varepsilon D_{\rm st},X]).
\tag{9}
$$

右边在任意更窄固定带有有界解析、参数 Lipschitz 的图域代表。第一项乘 $G_2^{-1}$ 后有界。最后一项已有 Hilbert 算子范数代表，因为 $\sigma\le1-\sigma$。式 (9) 也证明 $e^{\pm X}$ 保持图域并具有相同的图域解析性。它们在 $\mathfrak h^\sigma$ 上同样有界且互逆，因为 $N^\sigma X$ 有界。

令旧状态为 $e^X$ 乘新状态。精确变换后得到

$$
H_*=\Lambda_{\rm st}+P_* ,\qquad
P_* =e^{-X}\varepsilon B e^X+
        \int_0^1 t\, e^{-tX}[\varepsilon V^\circ,X]e^{tX}\,dt .
\tag{10}
$$

为得此式，在图域上先把 $e^{-X}\Lambda_{\rm st}e^X-\Lambda_{\rm st}$ 和 $i e^{-X}\partial_\Omega e^X$ 分别写成 Ad 积分，由 (8) 合并为 $-\int_0^1 e^{-tX}\varepsilon V^\circ e^{tX}\,dt$。再将 $e^{-X}\varepsilon V^\circ e^X$ 与此积分相减并按 $t$ 分部积分，得到 (10)。这一步合法，因为 $e^{tX}$ 保持 $\mathfrak h^\sigma$，且

$$
V^\circ X=(V^\circ N^{-\sigma})(N^\sigma X),\qquad
XV^\circ=(XN^\sigma)(N^{-\sigma}V^\circ)
$$

分别是有界乘积。两式先在 $\mathfrak h^\sigma$ 一致，再取有界延拓。故 (10) 在整个新角带为有界 Wiener 算子函数。若 $x$ 是 (7) 的右边，直接估计给

$$
p_0:=\|P_*\|_{h-a}\le e^{2x}|\varepsilon|M(1+2x)\le4|\varepsilon|M .
\tag{11}
$$

半阶门槛用在 $N^\sigma X=N^{2\sigma-1}N^{1-\sigma}X$ 和反侧，两者都需要 $2\sigma-1\le0$。

## 3．接入有界迭代、静态谱与参数计数

从 $\Lambda_{\rm st}+P_*$ 开始有界迭代，谱写成 $\Lambda_n=\Lambda_{\rm st}+\operatorname{diag}\mu_n$。每轮用阈值 $\delta_{n,k}$ 排除所有非零同调矩阵元的小分母。$i=j,k\ne0$ 由外频条件满足。新静态平均并入 $\mu_n$。在第 $n$ 轮从 $h-a-\sum_{j<n}a2^{-j}$ 再损失 $a2^{-n}$。

同调解的非对角部分仍可使用 (6)，此时扰动输入是有界算子，得到 $NX_{n,\mathrm{off}}$ 与 $X_{n,\mathrm{off}}N$ 的有界代表。对角同调解只用 $k\cdot\Omega$，故有界但一般没有空间平滑性。记 $x_n$ 为整个 $X_n$ 的通常范数加其非对角两侧带权范数的最大值，记 $p_n$ 为有界残项的旧带范数。由同样的乘子界，

$$
x_n\le ZW^n p_n/\gamma .
$$

这里在第 $n$ 轮用了 $4^n$ 的乘子差商因子及失带 $a2^{-n}$ 的 $2^{qn}$ 因子。对角部分的常数已包含在 $Z$ 内。精确有界余项式给 $p_{n+1}\le16x_np_n$，故以 $e_n=p_n/\gamma$ 有 $e_{n+1}\le16ZW^n e_n^2$。由 (2)、(11)，$e_0\le1/(32ZW)$，于是

$$
e_n\le e_0(2W)^{-n},\qquad
\sum_n p_n\le2p_0,\qquad \sum_nx_n\le2Zp_0/\gamma .
$$

由此 $\sup|\mu_n|\le2p_0$、$\operatorname{Lip}\mu_n\le2p_0/\gamma\le1/16$。所以 (4)、(5) 的假设在每一步闭合，并给出 $\|\mu_\infty\|\le8|\varepsilon|M$。

首轮和以后轮数的参数计数均一样。若 $i\ne j$ 且坏分母可能出现，(4) 给 $|i^2-j^2|\le2O_*K_k$。由 (5)，一个坏子集的直径至多 $4\delta_{n,k}/|i^2-j^2|$，不要求参数集含区间。对 $i>j$ 写 $l=i-j$，则 $i^2-j^2=l(2j+l)\ge l(j+1)$，因此
$\sum_{0<|i^2-j^2|\le N_0}1/|i^2-j^2|\le2(1+\log N_0)^2$。
再按 $2^\ell\le K_k<2^{\ell+1}$ 计数，每层至多 $(5\cdot2^\ell)^d$ 项。首轮阈值的因子为 1，后续的 $2^{-n}$ 之和为 2，故总坏长就是所给 $C_{\rm bad}\gamma$ 上界。

## 4．图域极限

对有界迭代步骤，有

$$
[D_2,X_n]=\alpha^{-1}(-R_n-i\partial_\Omega X_n
          -[\varepsilon D_{\rm st}+\operatorname{diag}\mu_n,X_n]).
$$

这里 $[D_{\rm st},X_{n,\mathrm{diag}}]=0$，对非对角部分使用 $NX_{n,\mathrm{off}}$、$X_{n,\mathrm{off}}N$ 的已证界。这正是需要保留两侧空间平滑估计的位置。最终带宽至少 $h-3a\ge5h/8$。在固定的 $h/2$ 带上，$\partial_\Omega X_n$ 的范数由 Cauchy 估计以常数乘 $x_n$ 控制，故上述交换子在有界 Wiener–Lipschitz 范数中可和。

保持 $\mathfrak h^2$ 且与 $D_2$ 的交换子有界的图代数是完备的，证明由闭性和交换子 Leibniz 法则得到。因此 $W_\infty=\prod_{n\ge0}e^{X_n}$ 和其逆在该图代数上收敛。把首轮 $e^X$ 放在左端，得 $U=e^X W_\infty$，其图域性质由 (9) 得到。其在 $\mathfrak h$ 上的 Wiener 距离和逆距离由 $\exp(x+\sum_n x_n)-1$ 控制，推出所述界。在图域到 Hilbert 空间的有界算子范数中传递有限轮共轭式即得 (3)。所有角导数均可在 $h/2$ 的较小带内识别，极限谱不需要新的非共振条件。
