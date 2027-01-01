# 连通链的线性谱与局部小除数

沿用[连通全链定理](chain-theorem.md)的记号。令 $A_\tau e_j=(j^2+\tau_j)e_j$，$\tau\in[-1/4,1/4]^{\mathbb N}$。矩阵 $V$ 满足 $V_{ij}=\overline{V_{ji}}$，并且

$$
 |V_{ij}|\le C_V(1+\min(i,j))e^{-\kappa |i-j|}.
 \tag{1}
$$

矩阵 $V$ 固定。最后两节给 $\tau_j$ 取独立的均匀分布。所有谱估计对 $\tau$ 的整盒一致，并允许 $\varepsilon$ 取实数的两个符号。

## 1　局域本征基

记 $W e_j=(1+j)e_j$，$D_2=\{u:\sum_j j^4|u_j|^2<\infty\}$。对于 $0<c<\kappa$，采用指数 Schur 范数

$$
 \|M\|_c=\max\left\{
  \sup_i\sum_j e^{c|i-j|}|M_{ij}|,
  \ \sup_j\sum_i e^{c|i-j|}|M_{ij}|
 \right\}.
$$

三角不等式 $|i-j|\le |i-l|+|l-j|$ 给出此范数的乘法估计，去掉指数后由行列和控制 $\ell^2$ 算子范数。(1) 给出 $VW^{-1}$ 和 $W^{-1}V$ 的一致 Schur 界。从有限支撑列延拓，可在 $D(W)$ 上定义 $V$，并由有限截断在图范数中的收敛得知它在 $D_2$ 上对称。设 $A_{\varepsilon,\tau}=A_\tau+\varepsilon V$，其定义域为 $D_2$。当 $R\to\infty$ 时，

$$
 \|V(\pm iR-A_\tau)^{-1}\|
 \le C\sup_j\frac{1+j}{|\pm iR-(j^2+\tau_j)|}\longrightarrow 0 .
$$

该极限一致，因为指标尾部可用 $C/(1+j)$ 控制，有限头部逐项趋于零。于是 $\pm iR-A_{\varepsilon,\tau}$ 由 Neumann 级数可逆。对称算子两侧非实点满射的判据表明 $A_{\varepsilon,\tau}$ 自伴，其预解式紧，因为 $(\pm iR-A_\tau)^{-1}$ 是紧对角算子。

对每个 $j$ 取圆周 $\Gamma_j=\{\zeta:|\zeta-j^2|=j/2\}$。在圆周上，$|\zeta-(j^2+\tau_j)|\ge j/4$。若 $i\ne j$，则

$$
 |\zeta-(i^2+\tau_i)|
 \ge |i-j|(i+j)-j/2-1/4
 \ge \tfrac12 |i-j|(i+j).
$$

所以 $R_\tau^0(\zeta)=(\zeta-A_\tau)^{-1}$ 满足
$\|R_\tau^0(\zeta)\|_c\le C/j$，且 $\|V R_\tau^0(\zeta)\|_c\le C$。后一式可逐列用 $(1+i)/|\zeta-(i^2+\tau_i)|\le C$，再用 $VW^{-1}$ 的 Schur 界。取固定 $\varepsilon_0>0$ 足够小，对 $|\varepsilon|\le\varepsilon_0$，有

$$
 (\zeta-A_{\varepsilon,\tau})^{-1}
 =R_\tau^0(\zeta)\bigl(1-\varepsilon V R_\tau^0(\zeta)\bigr)^{-1},
 \qquad \zeta\in\Gamma_j.
$$

预解式与 $R_\tau^0(\zeta)$ 的差在 $\|\cdot\|_c$ 下至多 $C|\varepsilon|/j$。沿 $\Gamma_j$ 取谱投影 $P_j$，得

$$
 \|P_j-e_j\langle e_j,\cdot\rangle\|_c\le C|\varepsilon|.
 \tag{2}
$$

两个正交投影的算子距离小于 $1$ 时，各自在另一方的像上单射，所以 (2) 给出 $\operatorname{rank} P_j=1$。定义 $u_j=P_j e_j/\|P_j e_j\|_2$，此规范使其第 $j$ 坐标严格正。其余坐标由 (2) 得到指数界，第 $j$ 坐标与 $1$ 的差也至多 $C|\varepsilon|$。各圆内部互不相交，所以 $u_j$ 两两正交。以 $u_j$ 为列的 $S$ 满足

$$
 |(S-1)_{ij}|+|(S^*-1)_{ij}|
 \le C|\varepsilon|e^{-c|i-j|}.
 \tag{3}
$$

减小 $\varepsilon_0$ 后，$S-1$ 的 $\ell^2$ 算子范数小于 $1$，故 $S$ 满射，$S^{-1}=S^*$，这些本征向量构成一组完整的酉基。由本征方程的第 $j$ 行

$$
 \bigl(\mu_j-j^2-\tau_j\bigr)(u_j)_j=\varepsilon(Vu_j)_j
$$

及 (1)、(3) 得到

$$
 \bigl|\mu_j(\varepsilon,\tau)-j^2-\tau_j\bigr|
 \le C|\varepsilon|(1+j).
 \tag{4}
$$

因此对角算子 $\operatorname{diag}(\mu_j)$ 的强域为 $D_2$。将 (3) 乘以 $(1+i^2)/(1+j^2)$，仅损失 $C(1+|i-j|)^2$，所以 $S$ 与 $S^{-1}$ 都保持 $D_2$，在图范数下与恒等的差也是 $O(|\varepsilon|)$。由自伴算子的谱表示，$A_{\varepsilon,\tau}=S\operatorname{diag}(\mu_j)S^*$ 是 $D_2$ 上的等式。

再令 $\sigma_j=\log(ej)[\log(e\log(ej))]^p$，$r_j=e^{-4(\sigma_j-1)}$。由 $\sigma$ 的实变量导数趋于零，对每个 $\delta>0$ 有 $|\sigma_i-\sigma_j|\le C_\delta+\delta|i-j|$。因此按 $r$ 缩放共轭 (3) 后仍有

$$
 \left|r_i^{-1}(S-1)_{ij}r_j\right|
 +\left|r_i^{-1}(S^{-1}-1)_{ij}r_j\right|
 \le C|\varepsilon|e^{-c'|i-j|},\qquad c'>0.
 \tag{5}
$$

同样适用于 $r$ 的任一固定实幂。行列和说明这些共轭在归一化坐标的 $\ell^1,\ell^2,\ell^\infty$ 中有界且近于恒等。互逆等式仍成立，因为逐行复合时级数绝对收敛，矩阵乘积与未缩放的 $SS^{-1}=S^{-1}S=1$ 逐项相消。取 $r^{1/4}$ 即给出后面较大复多圆盘半径 $e^{-(\sigma_j-1)}$ 上的估计。

## 2　局部模计数与坏窗

记 $L_j=\log(ej)$、$\ell_j=\log(eL_j)$、$b_j=L_j\sigma_j$、$\rho_j=L_j\ell_j^{3/2}$，其中 $p>2$。用 $\mathcal K_n$ 表示非零有限支撑整数列 $k$ 中满足

$$
 \min\operatorname{supp} k=n,\qquad
 \operatorname{diam}\operatorname{supp} k\le b_n,\qquad
 |k|_1\le L_n
 \tag{6}
$$

的全体。条件 (A) 指给定 $N$ 后，所有 $n\ge N$ 及 $k\in\mathcal K_n$ 都满足 $|k\cdot\mu|\ge e^{-\rho_n}$。

先证每个坏窗的测度。给定非零 $k$，取 $i$ 满足 $|k_i|=\max_j|k_j|$。固定其他 $\tau_j$，圆周预解式随 $\tau_i$ 实解析，且在从 $\ell^2$ 到 $D_2$ 的算子范数中解析。由 $P_j e_j$ 的非零性，本征方程可沿切片在图域中微分。与 $u_j$ 配对，得到 Hellmann–Feynman 公式

$$
 \partial_{\tau_i}\mu_j=|(u_j)_i|^2.
$$

由 $S$ 的行平方和等于 $1$，结合 (3)，有

$$
 \begin{aligned}
 \bigl|\partial_{\tau_i}(k\cdot\mu)-k_i\bigr|
 &\le |k_i|\bigl(1-|S_{ii}|^2\bigr)
       +\sum_{j\ne i}|k_j||S_{ij}|^2\\
 &\le 2|k_i|\sum_{j\ne i}|S_{ij}|^2
 \le C|\varepsilon|^2|k_i|.
 \end{aligned}
 \tag{7}
$$

减小固定门槛 $\varepsilon_0$，切片上的导数与 $k_i$ 同号，模至少 $|k_i|/2$。所以 $|k\cdot\mu|<h$ 在该切片的长度至多 $4h/|k_i|$。抽样区间长度为 $1/2$，Fubini 给出

$$
 \mathbb P_\tau\{\,|k\cdot\mu(\varepsilon,\tau)|<h\,\}
 \le 8h/|k_i|\le 8h .
 \tag{8}
$$

这些事件联合可测。实际在每条固定圆周上，$R_\tau^0(\zeta)$ 与 $W R_\tau^0(\zeta)$ 的对角尾部在算子范数中一致趋零，故对应的算子值函数对 $\tau$ 的积拓扑连续。预解式公式及圆周积分给出 $P_j$ 的联合范数连续性。归一化 $P_j e_j$ 给出 $u_j$ 的连续性，而 (4) 前的本征方程中 $(Vu_j)_j$ 由 $V$ 的第 $j$ 行与 $u_j$ 配对，因该行属于 $\ell^2$，故 $\mu_j$ 也联合连续。每个坏窗是相对开集，固定 $N$ 的坏集是可数个坏窗之并。条件 (A) 的联合保留集相对闭。

对每个 $n$，模式 $k\in\mathcal K_n$ 可用至多 $\lfloor L_n\rfloor$ 个带符号单位坐标来表示，再补零至相同长度。可用坐标数为 $\lfloor b_n\rfloor+1$，因此

$$
 \#\mathcal K_n\le\bigl(2(\lfloor b_n\rfloor+1)+1\bigr)^{\lfloor L_n\rfloor}
 \le \exp(C_p L_n\ell_n).
 \tag{9}
$$

由于 $\rho_n/(L_n\ell_n)=\sqrt{\ell_n}\to\infty$，对足够大的 $n$，(8) 在阈值 $e^{-\rho_n}$ 的逐模概率乘上 (9) 至多 $8e^{-\rho_n/2}$。又 $\rho_n$ 单调，$\sum_n e^{-\rho_n/4}<\infty$，故调整有限头部的常数后，对每个 $N\ge1$ 一致有

$$
 \mathbb P_\tau\{(\varepsilon,\tau)\text{ 在阈值 }N\text{ 下违反条件 (A)}\}
 \le C e^{-c\rho_N}.
 \tag{10}
$$

## 3　冻结随机位移后的渐近全测度

以下整段在同一个 $\tau$ 下变动 $\varepsilon$。对任意 $N$ 记

$$
 B_N(t,\tau)=
 \operatorname{Leb}\{\varepsilon\in[-t,t]:
          (\varepsilon,\tau)\text{ 在阈值 }N\text{ 下违反条件 (A)}\},
 \qquad 0<t\le\varepsilon_0.
$$

我们证明，对几乎每个 $\tau$，存在一个固定 $N=N(\tau)$，使对每个 $M>0$ 都有 $B_N(t,\tau)=O_{\tau,M}(t^M)$。

先在 $\varepsilon=0$ 应用 (8)，将窗口改为 $2e^{-C_0 L_n\ell_n}$，其中 $C_0>C_p+1$。乘上 (9) 后对 $n$ 可和。由 Borel–Cantelli，对几乎每个 $\tau$ 存在有限阈值 $N(\tau)$，使对所有 $n\ge N(\tau)$ 及 $k\in\mathcal K_n$ 同时有

$$
 |k\cdot\mu(0,\tau)|\ge 2e^{-C_0 L_n\ell_n}.
 \tag{11}
$$

例如可取满足这些不等式且使 $C_0 L_n\ell_n\le\rho_n$ 对所有 $n\ge N$ 成立的最小整数 $N$，此选择可测。由 (4)、(6)，当 $|\varepsilon|\le t$ 时，

$$
 |k\cdot(\mu(\varepsilon,\tau)-\mu(0,\tau))|
 \le C t L_n(1+n+b_n),\qquad k\in\mathcal K_n.
 \tag{12}
$$

设 $\Lambda=\log(1/t)$，$F(t)=\lfloor\exp(c_0\Lambda/\log(e+\Lambda))\rfloor$。取常数 $c_0>0$ 足够小。对所有 $n\le F(t)$，当 $t$ 充分小时，
$L_n\le 1+c_0\Lambda/\log(e+\Lambda)$，$\ell_n\le 1+\log(e+\Lambda)$，且 $\log(C L_n(1+n+b_n))=o(\Lambda)$，其中小量对这些 $n$ 一致。最后一式可用 $\log(1+n+b_n)\le\log(1+n)+\log(1+b_n)$ 与 $\log(1+b_n)\le C_p\ell_n$。因此可取 $c_0$ 使

$$
 C_0 L_n\ell_n+\log(C L_n(1+n+b_n))
 \le \Lambda/2,\qquad n\le F(t).
$$

于是 (12) 小于 $e^{-C_0 L_n\ell_n}$。由 (11)，对 $N(\tau)\le n\le F(t)$ 的全部模式，区间 $[-t,t]$ 内条件 (A) 自动成立。

对剩余指标，将 (10) 在 $[-t,t]$ 上积分。坏集联合 Borel，故可交换积分，得到

$$
 \mathbb E_\tau B_{F(t)+1}(t,\tau)
 \le C t \exp(-c\rho_{F(t)+1}).
 \tag{13}
$$

由截断的定义，$\log(F(t)+1)>c_0\Lambda/\log(e+\Lambda)$。当 $t$ 充分小时，$\ell_{F(t)+1}\ge \tfrac12\log(e+\Lambda)$，故
$\rho_{F(t)+1}\ge c_1\Lambda\sqrt{\log(e+\Lambda)}$。因此 (13) 的右端对任何固定 $m$ 都是 $O(t^{m+2})$。取 $t_q=2^{-q}\le\varepsilon_0$。对每个正整数 $m$，Markov 不等式给出

$$
 \mathbb P_\tau\{B_{F(t_q)+1}(t_q,\tau)>t_q^m\}\le C_m t_q^2 .
$$

再用 Borel–Cantelli，并对整数 $m$ 取可数交。所得满测度集与 (11) 的满测度集相交后，在其中固定一个 $\tau$。其 $N(\tau)$ 与 $m$、$t$ 无关。由低指标已满足条件 (A)，当 $q$ 充分大时，
$B_{N(\tau)}(t_q,\tau)\le B_{F(t_q)+1}(t_q,\tau)\le t_q^m$。对于 $t_{q+1}<t\le t_q$，用同一个 $N(\tau)$ 下 $B_{N(\tau)}(t,\tau)$ 的单调性，得到 $B_{N(\tau)}(t,\tau)\le 2^m t^m$。这就给出了任意实 $M>0$ 的结论，特别是条件 (A) 的保留扰动强度在原点有密度 $1$。后续构造在此固定阈值下使用[整链角权和计数](chain-entropy.md)。
