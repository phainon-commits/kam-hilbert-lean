# 一般有界算子扰动下的共同空间对角归约

## 命题与常数

令 $\mathfrak h=\ell^2(\mathbb N;\mathbb C)$，$\mathbb N=\{0,1,\ldots\}$，$D_2 e_j=j^2 e_j$，$D(D_2)=\{y:\sum_j j^4|y_j|^2<\infty\}$。取 $\alpha\in[1,2]$，考虑

$$
\dot y=i(\alpha D_2+\varepsilon P(\theta,\alpha))y,\qquad
\dot\theta=\Omega .
\tag{1}
$$

此符号与原双通道 Hamilton 规范 $\iota_{X_H}d\lambda=dH$ 下的正公共二次能量一致。扰动 $P$ 在实角自伴，取值于 $\mathcal B(\mathfrak h)$，具有带宽 $h>0$ 的 Fourier Wiener 范数，并作为 $\alpha$ 的函数 Lipschitz 到此 Wiener 空间。对 $G(\theta,\alpha)=\sum_k G_k(\alpha)e^{ik\cdot\theta}$，记

$$
\|G\|_{s,S,\gamma}
=\sup_{\alpha\in S}\sum_k e^{s|k|_1}\|G_k(\alpha)\|
+\gamma\sup_{\substack{\alpha,\alpha'\in S\\\alpha\ne\alpha'}}
\frac{\sum_k e^{s|k|_1}\|G_k(\alpha)-G_k(\alpha')\|}{|\alpha-\alpha'|}.
\tag{2}
$$

单点集上取第二项为零。这里用的是 Wiener 空间值的 Lipschitz 范数，各 Fourier 模态的独立 Lipschitz 上界可以不可和。由 Fourier 卷积与差分乘积法则，(2) 是次乘范数。

设

$$
|k\cdot\Omega|\ge\gamma_0(1+|k|_1)^{-\tau_0}
\quad(k\in\mathbb Z^d\setminus\{0\}),\qquad \gamma_0>0 .
\tag{3}
$$

取整数 $\tau>d,\ \tau\ge\tau_0$，并置

$$
\begin{gathered}
q=2\tau+1,\quad a_0=\min(1,h)/8,\quad C_\Omega=2+\|\Omega\|_\infty,\\
M_0=45 C_\Omega q!\,a_0^{-q},\quad
W=2^{q+2},\quad J=16M_0,\quad K_*=2JW,\\
C_{\rm bad}=16\cdot5^d\sum_{\ell\ge0}2^{(d-\tau)\ell}
\bigl[1+\log C_\Omega+(\ell+1)\log2\bigr]^2 .
\end{gathered}
\tag{4}
$$

取 $0<\gamma\le\min(1,\gamma_0,(2C_{\rm bad})^{-1})$，并设

$$
p_0=|\varepsilon|\|P\|_{h,[1,2],\gamma}\le\gamma/K_* .
\tag{5}
$$

则存在闭集 $S_\infty\subset[1,2]$，补长至多 $C_{\rm bad}\gamma$，在该集上有解析、实角酉的 $U(\theta,\alpha)$ 及实对角修正 $\mu_\infty(\alpha)$，使

$$
\Lambda_\infty=\alpha D_2+\operatorname{diag}\mu_\infty,\qquad
\partial_\Omega U=i(\alpha D_2+\varepsilon P)U-iU\Lambda_\infty
\quad\text{于 }D(D_2).
\tag{6}
$$

$U,U^{-1}$ 保持 $D(D_2)$，在正宽复带上作为图域算子也解析，并在 $S_\infty$ 上 Lipschitz。估计为

$$
\|\mu_\infty\|_{S_\infty,\gamma}\le2p_0,\qquad
\|U-\mathbf1\|_{h/2,S_\infty,\gamma}
\le e^{2M_0p_0/\gamma}-1 .
\tag{7}
$$

第二个估计也适用于 $U^{-1}-\mathbf1$。若 $B=\sup_\alpha\|P(\cdot,\alpha)\|_h+\operatorname{Lip}(P;\mathcal W_h)>0$，任取固定 $K\ge K_*B$，令 $\gamma=K|\varepsilon|$，则对所有充分小的非零 $\varepsilon$ 满足 (5)，补长至多 $C_{\rm bad}K|\varepsilon|$。增大固定的 $K$ 可提高近恒等程度，补长仍为线性阶。若 $\varepsilon P=0$，直接取全参数区间、$U=\mathbf1,\mu_\infty=0$。

同一定理也适用于 $i(-\alpha D_2+\varepsilon P)$。证明中将谱的主项 $\alpha j^2$ 替换为 $-\alpha j^2$，邻域间隔和参数横截性都取绝对值，常数全部保持。这一分支直接对应原 $\mathrm{free27}(a)=-i\,a_j$ 的 $a_j=\alpha j^2$。两种分支仍统一采用 $\dot y=+i\Lambda y$，所以正常模态速度总是本征值本身。

## Schur 乘子估计

考虑一个步骤的 $\Lambda=\alpha D_2+\operatorname{diag}\mu$，其中
$\sup|\mu_j|\le1/4$、$\operatorname{Lip}(\mu;\ell^\infty)\le1/4$。置

$$
d_{ij,k}=\alpha(i^2-j^2)+\mu_i-\mu_j-k\cdot\Omega,\qquad
\delta_{n,k}=\gamma 2^{-n}(1+|k|_1)^{-\tau}.
$$

对 $(k,i,j)=(0,i,i)$ 不要求条件，乘子直接取零。其余项假定 $|d_{ij,k}|\ge\delta_{n,k}$，令 $m_{ij,k}=1/d_{ij,k}$。当 $i=j,k\ne0$，(3) 已给出所需界。将 $k$ 换为 $-k$ 后，这与通常写成 $k\cdot\Omega+\lambda_i-\lambda_j$ 的排除族相同。

对固定 $\alpha,i,k$，$\lambda_j=\alpha j^2+\mu_j$ 单调，邻项至少相隔 $1/2$。分别在 $d_{ij,k}$ 的正负两侧从靠近零的一项起编号，绝对值至少为 $\delta_{n,k}+\ell/2$。所以

$$
\Bigl(\sum_j|m_{ij,k}|^2\Bigr)^{1/2}
\le(2\delta_{n,k}^{-2}+16)^{1/2}\le5/\delta_{n,k},
\tag{8}
$$

其中用到 $\sum_{\ell\ge1}\ell^{-2}\le2$ 和 $\delta_{n,k}\le1$。若矩阵乘子的行 $\ell^2$ 范数至多 $C_m$，逐行 Cauchy–Schwarz 给出

$$
\|(m\circ B)x\|^2\le C_m^2\sum_{i,j}|B_{ij}|^2|x_j|^2
\le C_m^2\|B\|^2\|x\|^2 .
$$

先用有限支撑 $x$，再由稠密性延拓。因此该逐项乘法对任意 $B\in\mathcal B(\mathfrak h)$ 都有界。

写 $\Delta=i^2-j^2$，撇号表示 $\alpha'$。两个允许参数之间有

$$
\frac{|m_{ij,k}(\alpha)-m_{ij,k}(\alpha')|}{|\alpha-\alpha'|}
\le\frac{|\Delta|+2\operatorname{Lip}\mu}{|d\,d'|}
\le\frac1{|d'|}
+\frac{C_\Omega(1+|k|_1)}{|d\,d'|}.
\tag{9}
$$

最后用 $|\Delta|\le|d|+|k\cdot\Omega|+2\sup|\mu|$ 和 $\alpha\ge1$。式 (9) 的行范数可用
$5/\delta_{n,k}+5 C_\Omega(1+|k|_1)/\delta_{n,k}^2$ 控制。与 $\gamma$ 加权结合，Schur 乘子的通常上界及加权差商之和由

$$
\frac{15 C_\Omega}{\gamma}\,4^n(1+|k|_1)^q
\tag{10}
$$

控制。这一差商只用到两个允许端点。

## 同调方程、定义域与精确余项

第 $n$ 步输入 $\Lambda_n+P_n$，定义 $D_n=\operatorname{diag}(P_{n,ii,0})$、$R_n=P_n-D_n$。在允许参数上令

$$
(X_n)_{ij,k}=-m_{ij,k}(P_n)_{ij,k}.
\tag{11}
$$

$(i,j,k)$ 与 $(j,i,-k)$ 的分母相反，因此 $X_n$ 在实角斜自伴，并解

$$
[\Lambda_n,X_n]+i\partial_\Omega X_n=-R_n.
\tag{12}
$$

先将 (12) 理解为矩阵恒等式。在略窄复带，$K_n=-R_n-i\partial_\Omega X_n$ 为有界算子。对每个 $e_j$，坐标恒等式
$\Lambda_n X_ne_j=K_ne_j+\lambda_{n,j}X_ne_j$
的右边属于 $\ell^2$。因为 $\Lambda_n$ 对角，这先证明 $X_ne_j$ 属于域。再推广到有限支撑，最后利用有限支撑向量在图范数下稠密、$\Lambda_n$ 闭和右边有界，将 (12) 传到全域。指数 $e^{tX_n}$ 和其逆保持域，因为 $X_n$ 在图范数有界。因此可在域上合法使用

$$
\begin{aligned}
e^{-X_n}\Lambda_n e^{X_n}-\Lambda_n
&=\int_0^1 e^{-tX_n}[\Lambda_n,X_n]e^{tX_n}\,dt,\\
e^{-X_n}\partial_\Omega e^{X_n}
&=\int_0^1 e^{-tX_n}(\partial_\Omega X_n)e^{tX_n}\,dt .
\end{aligned}
$$

令旧状态等于 $e^{X_n}$ 乘新状态。新生成元除去外侧的 $i$ 后为 $e^{-X_n}(\Lambda_n+P_n)e^{X_n}+i e^{-X_n}\partial_\Omega e^{X_n}$。由 (12)，它等于 $\Lambda_{n+1}+P_{n+1}$，其中 $\Lambda_{n+1}=\Lambda_n+D_n$，精确有界余项为

$$
P_{n+1}=e^{-X_n}P_n e^{X_n}-P_n
-\int_0^1(e^{-tX_n}R_n e^{tX_n}-R_n)\,dt .
\tag{13}
$$

只剩有界算子参与这个估计。设新带上 $x_n=\|X_n\|\le1/2$，旧带上 $p_n=\|P_n\|$。由
$e^{-tX}B e^{tX}-B=\int_0^t e^{-uX}[B,X]e^{uX}du$
和 $\|R_n\|\le2p_n$，得到

$$
\|P_{n+1}\|\le4e^{2x_n}x_n p_n\le16x_n p_n.
\tag{14}
$$

(13) 在新开带有全纯有界余项。先在任意更小闭带上完成域与微分论证，再随闭带增大，即可得到整个新开带上的共轭等式。实角上 (13) 为自伴算子。

## 一致迭代与参数损失

取 $S_0=[1,2]$、$\mu_0=0$、$P_0=\varepsilon P$，以及 $\rho_0=h$、$a_n=2^{-n}a_0$、$\rho_{n+1}=\rho_n-a_n$。以本轮 $\Lambda_n$ 定义

$$
S_{n+1}=\{\alpha\in S_n:\ |d_{ij,k}(\alpha)|\ge\delta_{n,k}
\text{ 对全部未排除的 }(i,j,k)\}.
$$

这均为闭集。先限制 $P_n,\mu_n$ 到 $S_{n+1}$，再使用 (11) 和 (13)。由 (10) 和
$\sup_{j\ge0}(1+j)^q e^{-a_n j}\le3q!a_n^{-q}$，

$$
x_n\le M_0W^n p_n/\gamma,\qquad
p_n=\|P_n\|_{\rho_n,S_n,\gamma}.
$$

置 $e_n=p_n/\gamma$。(14) 给出 $e_{n+1}\le JW^ne_n^2$。由 (5) 归纳得到

$$
e_n\le e_0(2W)^{-n},\qquad \sum_n p_n\le2p_0,\qquad
\sum_n x_n\le2M_0 e_0\le(16W)^{-1}.
\tag{15}
$$

当前 $e_n$ 的上界先保证 $x_n\le M_0e_0 2^{-n}\le1/2$，故可应用 (14)，再用 $2JW e_0\le1$ 得到下一轮上界。历史对角修正的加权范数至多 $\sum_{j<n}p_j$，故 $\sup|\mu_n|\le2p_0\le1/4$ 且 $\operatorname{Lip}\mu_n\le2p_0/\gamma\le1/4$。这正是 (8)、(9) 的前提。最终带宽 $\rho_\infty=h-2a_0\ge3h/4$。

若 $i\ne j$ 且某 $\alpha\in S_n$ 有 $|d_{ij,k}(\alpha)|<\delta_{n,k}$，则
$|i^2-j^2|\le C_\Omega(1+|k|_1)$。对同一坏子集的两个参数，

$$
|d_{ij,k}(\alpha)-d_{ij,k}(\alpha')|
\ge \tfrac12|i^2-j^2|\,|\alpha-\alpha'|.
$$

所以坏子集的直径和外测度至多 $4\delta_{n,k}/|i^2-j^2|$。不必将 $\mu_n$ 延拓到补隙。对 $i>j$ 写 $b=i-j$，则 $i^2-j^2=b(2j+b)\ge b(j+1)$，因而

$$
\sum_{\substack{i\ne j\\|i^2-j^2|\le N}}\frac1{|i^2-j^2|}
\le2(1+\log N)^2\qquad(N\ge1).
$$

将 $1+|k|_1$ 按 $2^\ell\le1+|k|_1<2^{\ell+1}$ 分层，每层至多 $(5\cdot2^\ell)^d$ 项。再对 $n$ 求和，$\sum_n2^{-n}=2$，得到 $|[1,2]\setminus\cap_nS_n|\le C_{\rm bad}\gamma$。在每一有限截点同样成立，故所有允许集与最终交集都非空。

## 图范数中的极限和全时间流

把所有序列限制到 $S_\infty=\bigcap_n S_n$。令 $s=h/2$。对任意 $n$，有 $\rho_{n+1}-s\ge h/4$，故 Fourier 权重给出
$\|\partial_\Omega X_n\|_s\le(4\|\Omega\|_\infty/h)x_n$。
由 (12)，

$$
[D_2,X_n]=\alpha^{-1}\bigl(-R_n-i\partial_\Omega X_n
       -[\operatorname{diag}\mu_n,X_n]\bigr)
\quad\text{于 }D(D_2).
$$

注意 $\|\alpha^{-1}\|_{S_\infty,\gamma}\le2$，以及 $\|\operatorname{diag}\mu_n\|_{S_\infty,\gamma}\le2p_0$。所以

$$
\|[D_2,X_n]\|_{s,S_\infty,\gamma}
\le 2\left[2p_n+
\left(\tfrac{4\|\Omega\|_\infty}{h}+4p_0\right)x_n\right].
\tag{16}
$$

这是可和界。令 $\mathcal A_{D_2}$ 为保持 $D(D_2)$ 且与 $D_2$ 的交换子有界的算子，以 $\|B\|+\|[D_2,B]\|$ 为范数。闭性给出完备性，因为若 $B_v\to B$、$[D_2,B_v]\to C$，则对每个 $u\in D(D_2)$，$D_2 B_vu=B_v D_2u+[D_2,B_v]u\to BD_2u+Cu$。Leibniz 法则给出次乘性。因此在取值于 $\mathcal A_{D_2}$ 的 Wiener–Lipschitz 代数中，

$$
U_N=e^{X_0}\cdots e^{X_{N-1}},\qquad
U_N^{-1}=e^{-X_{N-1}}\cdots e^{-X_0}
$$

由 (15)、(16) 分别收敛，极限互逆。每个实角的有限积酉，所以极限酉。$U,U^{-1}$ 在固定图域上全纯并对参数 Lipschitz。仅使用通常的状态算子范数时，$\|U_N-\mathbf1\|,\|U_N^{-1}-\mathbf1\|\le\exp(\sum_{n<N}x_n)-1$，给出 (7)。

有限恒等式为

$$
\partial_\Omega U_N=i(\alpha D_2+\varepsilon P)U_N
                    -iU_N(\Lambda_N+P_N).
$$

把右边写成 $i\alpha[D_2,U_N]+i\varepsilon P U_N-iU_N(\operatorname{diag}\mu_N+P_N)$，里面全是有界算子。$\mu_N$ 由 (15) 一致收敛，$P_N\to0$，交换子由图代数收敛，角导数由再缩固定复带的 Cauchy 估计收敛。因而可在有界算子范数中传到 (6)。此处用的是有限轮排除条件，极限谱不另需给定一套最终非共振条件。

于是对每个保留参数、任意实外角初值和任意 $y_0\in\mathfrak h$，全时间流为

$$
y(t)= U(\theta_0+t\Omega,\alpha)\,
       e^{it\Lambda_\infty(\alpha)}
       U(\theta_0,\alpha)^*y_0 .
\tag{17}
$$

若 $y_0\in D(D_2)$，直接求导得到 (1)，且状态在图范数下连续。一般初值用域内向量逼近，在紧时间区间传递以 $e^{it\alpha D_2}$ 为自由群的 Duhamel 公式。其余项 $\varepsilon P(\theta_t,\alpha)$ 有界连续，积分方程的局部唯一性由有界线性 Picard 迭代得出，因而 (17) 是唯一全时间温和解。若原状态轨道在某一时刻强可微，去掉可微的算子因子 $U(\theta_t,\alpha)$ 后，自治酉群轨道也强可微。生成元定义于是要求相应正常初值在 $D(D_2)$，等价于原初值属于此域。
