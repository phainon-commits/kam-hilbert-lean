# 前段的控制与可移动截点

现在证明[稳定性定理](tail-theorem.md)。固定 $L>0$。设 $w_j=j^s$，$s=0,1/2,1$，下文用 $\|x\|_w=\|(w_j x_j)_j\|_2$。所需的基本性质还有
$$
 1\le w_j,\qquad
 w_i/w_j+r_i/r_j\le C_\tau e^{\tau |i-j|}
                 \quad(\tau>0),\qquad \sum_j w_j^2 r_j^2<\infty .
 \tag{1}
$$
下文用 $x$ 表示[第 128 章](tail-theorem.md)式 (2) 的最终复振子，$\mathcal X=\Phi^{-1}\mathcal T$，$d(x)$ 是 $\|\cdot\|_w$ 到 $\mathcal X$ 的距离。

## 1　同相角的比较点

用 $g$ 和 $u$ 表示[图坐标](tail-chart.md)的数据。以振子相角参数化，
$$
 X_i(\varphi)=r_i\sqrt{2g_i(\theta)}e^{i\varphi_i},
 \qquad\theta+u(\theta)=\varphi .
$$
对两个相角列令 $b_j$ 为相应位置的最短角距。以这些差为实提升的增量，由角逆和 $Dg$ 的局域性，
$$
 |g_i(\theta)-g_i(\theta')|
 \le C\sum_j e^{-c|i-j|}b_j .
 \tag{2}
$$
可将提升之间的线段代入反解，微分矩阵为 $B^{-1}$。由 (1) 及 $g_i$ 的正下界，
$$
 \|X(\varphi)-X(\varphi')\|_w
      \le C\|(w_j r_j b_j)_j\|_2 .
$$

给定任意 $x$，逐位置取 $\varphi_j=\arg x_j$，零点处任选相角。若 $\varphi'$ 来自任意比较点 $X(\varphi')$，由弧弦不等式与半径差不超过点距，
$$
 r_j b_j\le C |x_j-X_j(\varphi')| .
$$
零点同样满足此式。对比较点取下确界可得
$$
 d(x)\le\|x-X(\varphi)\|_w
 =\big\|\,|x|-|X(\varphi)|\,\big\|_w\le C d(x).
 \tag{3}
$$
因此只需控制同向的径差。求得的相角列无须随时间连续。

## 2　五个位置尺度

把原始邻域半径的一个固定倍数仍记为 $\delta$，设 $U=\log(1/\delta)$。取 $n_b=\max\{j:r_j\ge\delta^b\}$，并设
$$
 N_0=n_{1/16},\quad N_1=n_{1/8},\quad
 N_m=n_{1/4},\quad N_b=n_{1/3},\quad N_2=n_4 .
 \tag{4}
$$
这里大写 $N_b$ 专指第四个截点。因 $r_j=\sqrt\eta e^{-4(\sigma_j-1)}$，纯链取 $\eta=1$，对每个固定 $b>0$ 有
$$
 \log n_b\sim\frac{bU}{4(\log U)^p},\qquad
 \|(w_j r_j)_{j>n_b}\|_2\le\delta^{b-o(1)} .
 \tag{5}
$$
第一式中 $p>2$ 为原对数幂。由相邻 $\sigma$ 之差趋零，有 $4\sigma_{n_b}=bU+O(1)$，再代入 $\sigma$ 定义得到等价式。第二式可以对任意 $\tau>0$ 在和中提出 $\delta^{2b(1-\tau)}$，余下 $\sum j^{2s}r_j^{2\tau}$ 收敛。同一估计若含 $j=n_b$ 仍成立。故所有 $N$ 的固定次幂均为 $\delta^{-o(1)}$，相邻两截点之差比 $U$ 的任意固定次幂都大得多。

从 $d(x(0))\le\delta$ 出发，在 $0$ 至任一时刻 $|t|\le T_0\delta^{-L}$ 的区间上暂设
$$
 d(x(t'))\le D\delta .
 \tag{6}
$$
$T_0\ge1$ 为固定时间因子，$D$ 稍后选大。记 $o_D(\delta)$ 为先固定 $D$ 时与 $\delta$ 的比一致趋于零的量。以下各主项常数独立于 $D$。我们只使用小邻域中的局部解。有限位置的积分方程给出逐坐标连续可微性。

## 3　辅助相角与作用量

由 (3)、(6)，所有 $i\le N_b$ 都有 $|x_i|\asymp r_i$，因为 $\delta/r_i\le\delta^{2/3}$。取这些位置的真实连续相角提升 $\widetilde\varphi_i$。在 $i>N_b$ 取任意初相，令 $\dot{\widetilde\varphi}_i=\Omega_i$，并反解 $\widetilde\theta$。在前 $N_m$ 个位置用真实的 $q_i=|x_i|^2/(2a_i)$，以后的 $q_i$ 填为 $g_i(\widetilde\theta)$，记得到的列为 $\widetilde q$。置
$$
 p=A^{-1}B(\widetilde\theta)^T A
              (\widetilde q-g(\widetilde\theta)).
$$
式 (2) 给出实际相角和填补相角所得 $g$ 在 $i\le N_m$ 上的差至多 $C e^{-c(N_b-N_m)}$。再用 (3) 及半径平方差，得
$$
 \|p(t')\|_\infty\le C_D\delta^{3/4},\qquad
 \|(w_i r_i p_i(0))_i\|_2\le C\delta .
 \tag{7}
$$
第一式在 $N_m$ 前用 $\delta/r_i\le\delta^{3/4}$，第二式把初始径差直接放入 (3)，两式均用 (1) 处理带权转置。填补造成的指数误差连同全部权和仍小于任何固定幂的 $\delta$。

考察 $(\widetilde\varphi,\widetilde q)$ 在实际方程中的速度误差。设 $F=X_Q$ 为[第 128 章](tail-theorem.md)式 (2) 中的非线性场。其导数在工作域上逐项由 $C e^{-c|i-j|}$ 控制，$F(0)=0$。由 $|x_j|\le C r_j+C D\delta$ 与 (1)，
$$
 |F_i(x)|\le C(r_i+D\delta).
$$
从而在 $i\le N_b$ 有 $|\dot{\widetilde\varphi}_i-\Omega_i|\le C$，用到了 $\Omega_i-\mu_i=O(1)$。在所有位置，角逆微分给 $\dot{\widetilde\theta}-\Omega$ 有界，因为 $D u\,\Omega$ 有界。同理 $Dg\,\dot{\widetilde\theta}$ 有界。辅助振子列 $\widetilde x$ 全部满足 $|\widetilde x_i|\asymp r_i$，故真场在其上的角速度扣除 $\Omega$ 后、归一化作用量速度本身均一致有界。于是速度误差在 $i>N_m$ 有界。

在 $i\le N_m$，由于 $x_i=\widetilde x_i$，主旋转完全相消。剩下的两种误差都至多为
$$
 \frac{C}{r_i}\sum_{j>N_m} e^{-c|i-j|}
          |x_j-\widetilde x_j|
       \le C e^{-c'(N_m-i)}.
$$
用到了 $j>N_m$ 时 $r_j+D\delta\le C r_i$。由[图坐标一章](tail-chart.md)的误差变换及指数卷积，$(\widetilde\theta,p)$ 代入第 131 章式 (4) 的误差满足
$$
 |e_i^\theta|+|e_i^p|\le C e^{-c(N_m-i)_+},
 \qquad b_+=\max(b,0).
 \tag{8}
$$

## 4　前段的径差

取 $M$ 使 $3M/4>L+2$。在 $\|p\|_\infty$ 充分小时，按[有限阶消去](tail-hj.md)引入 $I$。由 (7)、(8) 及第 132 章式 (6)，在 $i\le N'=\lfloor(N_1+N_m)/2\rfloor$ 有
$$
 \begin{aligned}
 |p_i(t)-p_i(0)|
 &\le C_D\delta^{3/2}\\
 &\quad+C_{D,M} T_0\delta^{-L}
       \big(\delta^{3M/4}+e^{-c_M(N_m-N_1)}\big)
       =o_D(\delta).
 \end{aligned}
$$
第一项是两端 $p-I$ 的估计。在 $i\le N_1$ 用 $C_*(\widetilde\theta(t))$ 乘回 $p(t)$。对 $p(0)$ 用 (7) 的加权平方和界，对 $i\le N'$ 的差列用上式及 $\|wr\|_2<\infty$。从 $i>N'$ 传入的差列可用上确界与 $e^{-c(N'-N_1)}$ 估计。注意这里让当前矩阵同时乘初值和差列，避免了要求矩阵随时间变化缓慢。

再由平方根在统一正区间上的 Lipschitz 界和 (2) 的填角误差，得到
$$
 \left\|\big(|x_i(t)|-|X_i(\arg x(t))|\big)_{i\le N_1}\right\|_w
            \le C\delta+o_D(\delta).
 \tag{9}
$$
在远处的零点可以任取相角，这一自由度不会影响 (9)。后面的[尾段论证](tail-glue.md)会使用同一列相角。

