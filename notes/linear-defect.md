# 位移链物理度量中的迹类余项与边块

固定[位移弹簧链](spring-theorem.md)的一张好环面及其参数。实 Hilbert 空间取原物理 $x,y$ 的 $\ell^2$ 范数。用 $P_\theta(t)$ 表示原解算子沿该环面轨道的 Fréchet 微分。记 $\mathfrak S_1,\mathfrak S_2$ 分别为迹类和 Hilbert–Schmidt 类，范数记为 $\|\cdot\|_{\mathfrak S_1},\|\cdot\|_{\mathfrak S_2}$。本章把 $P_\theta(t)^*P_\theta(t)-1$ 化为实 Jacobi 矩阵的两份拷贝，并分离固定时刻结论中各项的时间代价。

## 1　真实变分与平移部分

沿用[线性辛坐标](spring-linear.md)中的 $L=\operatorname{diag}(j)$、$\mu=\operatorname{diag}(\mu_j)$、$\mathcal P=\operatorname{diag}(P_x,P_y)$。记 $\mathcal R_\vartheta$ 为第 $j$ 个实平面上转角 $\vartheta_j$ 的正交算子。原线性部分在底层空间上的群为 $\mathcal P\mathcal R_{\mu t}\mathcal P^{-1}$，其生成元的共同强域由第 121 章确定。设原非线性向量场为 $Y$。沿环面轨道 $z_\theta(s)$，真实变分满足积分方程

$$
 P_\theta(t)=G(t)+\int_0^t
    G(t-s)DY(z_\theta(s))P_\theta(s)\,ds,
 \qquad G(t)=\mathcal P\mathcal R_{\mu t}\mathcal P^{-1}.
 \tag{1}
$$

该式适用于任意底层初变分。在一个固定有限时间段上，对[原方程的积分解](spring-flow.md)作初值差分，用非线性场的局部二阶有界性和 Gronwall 控制二次余项，即得到 (1) 的 Fréchet 微分。线性群只需强连续，强域内的初变分可用底层稠密性传递。

在环面上 $DY(z_\theta(s))$ 一致为迹类。原逐点四次势的 Hessian 由 $\sum_j |x_j|^2$ 控制。对解析扰动的一个次数 $m\ge3$ 的单项，取两次导数后，仍至少留下一个输入槽。给该槽作位置标记 $\ell$，其振幅以 $C r_\ell$ 控制，其余未导槽取工作球的上确界。导数的选择至多付 $m(m-1)$，可由锚定范数中预留的半径求和。最后 $\sum_\ell r_\ell<\infty$，故所有 Hessian 矩阵元的绝对和有限。对两个状态的 Hessian 作逐槽乘积差，改用发生差分的剩余输入槽作标记，同一预算给出以 $\ell^1$ 状态差控制的迹范数差。沿环面轨道逐坐标连续，且有统一的 $C r_j$ 可和支配，故迹范数连续。这样，实际无界线性生成元只通过 $G(t)$ 出现，(1) 的积分项为迹类。

为精确计量这项迹类误差，使用[原线性框](linear-frame.md)。令 $\theta_t=\theta+\Omega t$，$\varphi(\theta)=\theta+u(\theta)$。记 $\mathcal O_0(q,p')=p'+iq$ 为固定的等距识别。由第 142 章有

$$
 \begin{aligned}
 P_\theta(t)&=F_{\theta_t}(1+t\mathcal N)F_\theta^{-1},
       \qquad \mathcal N=\begin{pmatrix}0&\overline K\\0&0\end{pmatrix},\\
 \mathcal P^{-1}F_\theta&=\mathcal R_{\varphi(\theta)}\mathcal O_0+T_\theta,
       \qquad \sup_\theta\|T_\theta\|_{\mathfrak S_1}<\infty .
 \end{aligned}
 \tag{2}
$$

框及其逆一致有界，$\overline K$ 正且为迹类。取
$Q_\theta(t)=F_{\theta_t}F_\theta^{-1}$、$V_\theta(t)=F_{\theta_t}\mathcal N F_\theta^{-1}$，则 $P_\theta(t)=Q_\theta(t)+tV_\theta(t)$。从 (2) 和逆矩阵的差分恒等式可得，$Q_\theta(t)$ 与 $\mathcal P\mathcal R_{\varphi(\theta_t)-\varphi(\theta)}\mathcal P^{-1}$ 的迹范数差一致有界。实际相角差与 $\Omega t$ 之差为 $u(\theta_t)-u(\theta)$，其 $\ell^1$ 范数一致有界。故

$$
 \begin{aligned}
 Q_\theta(t)&=Z_\Omega(t)+E_\theta(t),
       \qquad Z_\Omega(t)=\mathcal P\mathcal R_{\Omega t}\mathcal P^{-1},\\
 \sup_{\theta,t}\bigl(\|E_\theta(t)\|_{\mathfrak S_1}
                  +\|V_\theta(t)\|_{\mathfrak S_1}\bigr)&<\infty .
 \end{aligned}
 \tag{3}
$$

保持 $\Omega$ 的平移相位时，(3) 中除显式剪切 $tV_\theta(t)$ 外的迹范数代价对时间一致。对于每个固定 $t$，也可将 $P_\theta(t)$ 写成 $G(t)$ 加迹类，因为 $\Omega-\mu$ 属于 $\ell^1$。下文在度量矩阵中才作这个相位替换，以减小时间代价。

## 2　物理度量在谱坐标中的主项

本节的 $K_4$ 是第 121 章消去四次裸谱一阶耦合所用的反自伴矩阵，$\mathcal U_s=e^{sK_4}$。其上邻边系数为

$$
 \kappa_j=\frac{2j^2(j+1)}{(j+1)^4-j^4}.
$$

令 $O$ 为该章的实谱基。我们先补充一个带位置衰减的估计：

$$
 |(\mathcal U_{-\varepsilon}O-1)_{ij}|
 \le \frac{C|\varepsilon|^2}{j}e^{-c|i-j|}.
 \tag{4}
$$

确切地，由第 121 章式 (5)，$\mathcal U_{-\varepsilon}M\mathcal U_\varepsilon=L^4+\varepsilon^2 W_\varepsilon$，其中 $W_\varepsilon L^{-2}$ 在固定指数 Schur 范数中一致有界。因为二换位乘 $L^{-2}$ 后为有界带状矩阵，而 $\mathcal U_s$ 与 $L^2\mathcal U_s L^{-2}$ 都在相应指数 Schur 范数中有界，积分保持这个界。在 $|\zeta-j^4|=j^3/2$ 上，

$$
 \|L^2(\zeta-L^4)^{-1}\|_c\le C/j,\qquad
 \|(\zeta-L^4)^{-1}\|_c\le C/j^3 .
$$

前一式来自 $i^2/|\zeta-i^4|\le C/j$，后一式来自各裸谱间距。沿同一轮廓积分预解式的 Neumann 差，得投影与 $e_j\langle e_j,\cdot\rangle$ 的指数 Schur 距离至多 $C|\varepsilon|^2/j$。按正第 $j$ 坐标归一投影列即可得 (4)。这与原谱列的符号一致，因为 $\mathcal U_{-\varepsilon}O$ 在底层范数中与恒等接近。

由第 121 章式 (8) 的线性坐标定义和 $\mu_j=j^2+O(\varepsilon^2)$，$P_x-O$ 与 $P_y-O$ 的矩阵元均为 $O(j^{-1}e^{-c|i-j|})$。以 $P_x$ 为例，矩阵因子 $i/\sqrt{\mu_j}-1$ 由 $C(|i-j|/j+|\varepsilon|^2/j^2)$ 控制，再乘 $O_{ij}$。对 $P_y$，将分母 $i$ 换作 $j$ 只多付 $1+|i-j|$。因此若 $\mathcal O=\operatorname{diag}(O,O)$，则

$$
 \mathcal P-\mathcal O\in\mathfrak S_2,\qquad
 \mathcal P^{-1}-\mathcal O^*\in\mathfrak S_2 .
 \tag{5}
$$

两界与 $\theta,t$ 无关。记 $A=P_x^*P_x=1+K$。由 $P_x$ 与 $O$ 的列估计及对称性，$K L$、$L K$ 在固定指数 Schur 范数中有界，$K$ 为 Hilbert–Schmidt。

记位移耦合矩阵为 $B$，即 $B_{j,j+1}=2j$。下面需要将 $P_x$ 共轭 $B$ 的误差降到常阶。由 (4) 和 $P_x-O$ 的界，
$P_x-\mathcal U_\varepsilon$ 的矩阵元为 $O(j^{-1}e^{-c|i-j|})$，所以将含 $P_x-\mathcal U_\varepsilon$ 的项乘 $B$ 时仍在指数 Schur 类中。对于剩余项，
$\mathcal U_\varepsilon^*B\mathcal U_\varepsilon-B$ 是 $\mathcal U_s^*[B,K_4]\mathcal U_s$ 的积分。实际上 $\kappa_j$ 是 $1/j$ 的有理函数，在 $1/j=0$ 处解析，故 $\kappa_j=O(1)$、$\kappa_{j+1}-\kappa_j=O(j^{-2})$。换位只含主对角和隔二对角，条目分别由 $j\kappa_j-(j-1)\kappa_{j-1}$ 和 $j\kappa_{j+1}-(j+1)\kappa_j$ 控制，故一致有界。积分可先在 $D(L)$ 上计算，再延拓为有界指数 Schur 矩阵。于是

$$
 P_x^* B P_x=B+E_B,\qquad |(E_B)_{ij}|\le C e^{-c|i-j|}.
 \tag{6}
$$

第 121 章的强域等式给出 $P_x^*(D+\varepsilon B)P_x=\mu$ 和 $D=P_x\mu P_x^*$。所以 $A\mu A+\varepsilon P_x^* B P_x=\mu$，展开得

$$
 (\mu_i+\mu_j)K_{ij}
   =-\varepsilon(P_x^* B P_x)_{ij}-(K\mu K)_{ij}.
 \tag{7}
$$

这里 $K\mu K=(KL)(L^{-1}\mu L^{-1})(LK)$ 是有界指数 Schur 矩阵。由 (6)、(7)，除 $-\varepsilon B_{ij}/(\mu_i+\mu_j)$ 外的余项为 $O(j^{-2}e^{-c|i-j|})$，矩阵元绝对可和，故为迹类。对相邻条目，$-2\varepsilon j/(\mu_j+\mu_{j+1})=-\varepsilon/j+O(j^{-2})$。记 $W$ 为仅含相邻条目的实 Jacobi 矩阵，$W_{j,j+1}=W_{j+1,j}=-\varepsilon/j$。于是 $K=W$ 模迹类。又因 $P_y=P_x^{-*}$，有 $P_y^*P_y=A^{-1}$，且 $A^{-1}=1-K+K^2A^{-1}$；末项为迹类。因此

$$
 \mathcal P^*\mathcal P=1+\operatorname{diag}(W,-W)
       \quad\text{模迹类}.
 \tag{8}
$$

## 3　边块正交规范化

设 $\omega$ 是 $\Omega$ 或 $\mu$，令 $Z_\omega(t)=\mathcal P\mathcal R_{\omega t}\mathcal P^{-1}$，$\Gamma=\operatorname{diag}(W,-W)$。由 (8)，

$$
 Z_\omega(t)^*Z_\omega(t)-1
 =\mathcal O\bigl(\mathcal R_{\omega t}^*\Gamma\mathcal R_{\omega t}
                -\Gamma\bigr)\mathcal O^*
       \quad\text{模一致迹类余项}.
 \tag{9}
$$

确切地，先在两侧保留 $\mathcal P^{-*},\mathcal P^{-1}$，中间使用 (8)，只产生时间一致的迹类项。内部的旋转差一致为 Hilbert–Schmidt，再由 (5) 将两边改为 $\mathcal O,\mathcal O^*$，误差为两个 Hilbert–Schmidt 算子的乘积所控制，仍是时间一致的迹类项。

按位置将 $x_j,y_j$ 放在同一实平面，记 $\Sigma=\operatorname{diag}(1,-1)$，$R(\alpha)$ 为二维正交旋转。式 (9) 内部的第 $j$ 条上邻边块是

$$
 -\frac{\varepsilon}{j}
     \bigl(R(-(\omega_j+\omega_{j+1})t)-1\bigr)\Sigma .
 \tag{10}
$$

这里用了 $\Sigma R(\alpha)=R(-\alpha)\Sigma$。而
$(R(\alpha)-1)^*(R(\alpha)-1)=4\sin^2(\alpha/2)\,1$，故该边块是

$$
 \frac{b_j^\omega(t)}{j} U_j,\qquad
 b_j^\omega(t)=2|\varepsilon|
                 \left|\sin\frac{(\omega_j+\omega_{j+1})t}{2}\right|,
$$

其中 $U_j$ 为实正交矩阵，零边可任取一个 $U_j$。沿链取 $Q_1=1$、$Q_{j+1}=U_j^*Q_j$。逐位置正交共轭使每条上边块变为 $b_j^\omega(t)1/j$，其下边块为转置，亦相同。故得到实 Jacobi 矩阵的两份拷贝。这一步是精确的正交等价，没有随时间增长的误差。

令 $c_0=c_0(\varepsilon)$ 为[尾谱展开](tail-spectrum.md)的常数频移，定义二次相位 $q_j=2j^2+2j+1+2c_0$。从 $\Omega_j-\mu_j=O(a_j)$ 和 $\mu_j-j^2-c_0=O(j^{-1})$ 得

$$
 |\Omega_j+\Omega_{j+1}-q_j|\le C/j .
$$

因此若 $b_j(t)=2|\varepsilon||\sin(q_jt/2)|$，则

$$
 \sum_{j\ge1}\frac{|b_j^\Omega(t)-b_j(t)|}{j}
    \le C\sum_{j\ge1}\frac{\min(1,|t|/j)}{j}
    \le C\log(2+|t|).
 \tag{11}
$$

最后一界将和式在 $j\asymp 1+|t|$ 处分开。只把 $\Omega$ 换为 $\mu$，或再将 $\mu$ 的慢项换成 $q_j$，都可单独取同一界。Jacobi 相邻条目的绝对和控制其迹范数，因此 (11) 是慢相位替换的迹范数代价。记 $B_t$ 为相邻条目 $b_j(t)/j$ 的实 Jacobi 矩阵。

## 4　剪切的时间代价与有限秩分离

由 (3)，$Q_\theta(t)^*Q_\theta(t)-Z_\Omega(t)^*Z_\Omega(t)$ 的迹范数一致有界。此处用到 $Q_\theta(t)$ 与 $Z_\Omega(t)$ 各自的时间一致算子界。故对平移部分，(9) 中的度量误差、框误差和正交规约均为一致估计，只有 (11) 引入对数时间代价。

对剪切，取 $\overline K$ 的前 $N$ 个特征值及其本征方向，记所得有限秩部分为 $\overline K_N$，其余为 $\overline K_{>N}$。由第 142 章 $\overline K$ 与 $\operatorname{diag}(a_j)$ 的二次型比较，按递减序有 $\lambda_j(\overline K)\le C a_j$。以 $\overline K_N$ 和 $\overline K_{>N}$ 分解 (3) 中的 $V_\theta(t)$，对应分量记为 $V_N,V_{>N}$。有

$$
 \operatorname{rank}V_N\le N,\qquad
 \|V_{>N}\|\le C a_{N+1},\qquad
 \|V_{>N}\|_{\mathfrak S_1}\le C\sum_{j>N}a_j.
$$

先保留 $Y_N=Q_\theta(t)+tV_{>N}$。它的度量矩阵与 $Q_\theta(t)^*Q_\theta(t)$ 的迹范数差至多
$C|t|(1+|t|a_{N+1})\sum_{j>N}a_j$。再从 $Y_N$ 加回 $tV_N$，度量变化等于 $Y_N^*(tV_N)+(tV_N)^*P_\theta(t)$，故秩至多 $2N$。于是对每个 $N\ge0$，存在实正交算子 $\mathcal O_t$、自伴秩至多 $2N$ 的 $\mathcal F_{\theta,t,N}$ 和自伴迹类 $\mathcal E_{\theta,t,N}$，使

$$
 P_\theta(t)^*P_\theta(t)-1
   =\mathcal O_t(B_t\oplus B_t)\mathcal O_t^*
        +\mathcal F_{\theta,t,N}+\mathcal E_{\theta,t,N},
 \tag{12}
$$

并且

$$
 \|\mathcal E_{\theta,t,N}\|_{\mathfrak S_1}
 \le C\log(2+|t|)
       +C|t|(1+|t|a_{N+1})\sum_{j>N}a_j.
 \tag{13}
$$

所有常数对初相位一致。取 $N=0$ 就得到固定 $t$ 的迹类余项。[对数谱和](linear-log.md)只需要这一固定时刻结论，有限秩分离 (12)–(13) 则保留了时间与体积阶数同时增长时所需的剪切预算。
