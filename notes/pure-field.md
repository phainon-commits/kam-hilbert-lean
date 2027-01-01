# 从四次正规化到相对速度界

经过[一次四次变换](pure-quartic.md)，在新复坐标 $x$ 中能量为
$$
 \sum_j \mu_j J_j + N(J)+R(x),\qquad
 J_j=|x_j|^2/2,\qquad
 N(J)=\tfrac12\sum_j J_j^2+Z(J).
$$
$Z$ 是作用量的二次式，$R$ 的四次部分只在有限头部或长距离有贡献。本章证明从这个物理能量直接得到[带权迭代](pure-newton.md)所需的场界。记 $A=\operatorname{diag}(a_i)$，$w_i=1/a_i$。

## 1　作用量中心

记 $H_0=Z''$。有 $|(H_0)_{ij}|\le C|\varepsilon|e^{-c|i-j|}$。即使乘上任意固定幂的 $a_i/a_j$、$a_j/a_i$ 或 $(1+|i-j|)$，调整常数并减小 $c$ 后仍有指数界。这是由于 $|\log(a_i/a_j)|\le C_\eta+\eta|i-j|$ 对每个 $\eta>0$ 成立。故在小指数权的行列绝对和代数中，$A^{-1}H_0 A$ 有 $O(|\varepsilon|)$ 范数。取 $\xi\in[-1/4,5/4]^{\mathbb N}$。中心方程为
$$
 (1+H_0)J^0=A(1+\xi),\qquad
 A^{-1}J^0=(1+A^{-1}H_0 A)^{-1}(1+\xi).
$$
由 Neumann 级数，右侧矩阵与恒等的差也有同一小指数界。于是
$$
 2/3\le J_j^0/a_j\le7/3,\qquad
 |\Delta J_j^0|/a_j\le C j^2 d_2(\xi,\xi').
 \tag{1}
$$
末式将 $\sum_i e^{-c|i-j|}i^2\le Cj^2$ 用于中心差。中心在盒上积连续。

## 2　余项保留两份作用量尺度

写 $m_i=\alpha_i+\beta_i$，$m=\sum_i m_i$，$S=\{i:m_i>0\}$，$n=\min S$，$j_*=\max S$，$d=j_*-n$。取任意预给的固定大数 $B_0$，在四次变换时预留比它大的固定半径。对于充分小的固定 $s_0>0$，有
$$
 \begin{aligned}
 &\sum_{\alpha,\beta}|R_{\alpha\beta}| B_0^m j_*^8 w_{j_*}^2 B(S)^{12}
    \exp\!\left(4s_0\Big(d+\sum_i m_i\sigma_i\Big)\right)
                     \prod_i r_i^{m_i}\\
 &\hspace{45mm}\le C|\varepsilon|.
 \end{aligned}
 \tag{2}
$$
$B(S)$ 是第 116 章的外指标比。证明使用第 114 章按一个位置固定的绝对系数和。按 $n$ 分组，同组原系数乘 $(e^4 B_0)^m e^{c d}$ 的总和至多 $C|\varepsilon|$。取 $4s_0<c/4$。半径比的固定幂及 $(j_*/n)^8$，用一部分 $e^{c d}$ 吸收。换 $w_{j_*}^2$ 为 $w_n^2$ 也只再用一小部分，合起来还可保留 $e^{c d/2}$。这里先选四次变换的指数 $c$，再在第 1 节的比值估计中选足够小的 $\eta$。

提出 $e^{4m}$ 后，剩余因子不超过
$$
 C n^8\exp\big((16-(4-4s_0)m)\sigma_n-cd/2\big).
$$
当 $m\ge5$ 时，取 $s_0\le1/20$，指数中 $\sigma_n$ 的系数至多为 $-3$，从而对 $n$ 可和。当 $m=4$ 时，系数为 $16s_0$。在有限头部之外余项必须有 $d>n^{1/4}$，后者压过 $\sigma_n$ 及 $\log n$。故同样可和，证明 (2)。

## 3　场的归一化

设置
$$
 J=J^0+\gamma A y,\qquad \varphi=\theta+u,\qquad
 \Omega=\mu+A(1+\xi),\qquad 0<\gamma\le1 .
$$
平移后将能量除以 $\gamma$，记为 $\mathscr H$。辛形式相应取 $\sum_i a_i\,d\varphi_i\wedge dy_i$。写 $\mathscr R(\varphi,y)=R(x)$，其中
$$
 x_i=r_i\sqrt{2(J_i^0/a_i+\gamma y_i)}\,e^{i\varphi_i}
$$
并在复化时为另一个变量取负相角。于是场为
$$
 \begin{aligned}
 X(\varphi,y)&=(\Omega,0)+(\gamma(1+H_0)A y,0)+Y(\varphi,y),\\
 Y&=\gamma^{-1}
       (A^{-1}\partial_y\mathscr R,-A^{-1}\partial_\varphi\mathscr R).
 \end{aligned}
 \tag{3}
$$
速度范数还要在输出行再除一次 $a_i$。这说明为什么 (2) 中需要 $w_{j_*}^2$。这里把 $\partial_y$ 自带的额外 $\gamma$ 放宽为一。

取 $0<s\le s_0$，图为 $K=(\theta+u,v)$，$|u|_{0,0;s}+|v|_{0,0;s}$ 足够小，范数如[标记直径](pure-algebra.md)一章。以下估计也在两张这样小的图之间的线段上成立。对于 $b\le4$，
$$
 \sum_{\nu=0}^2 |D_{\rm st}^\nu Y(K)|_{1,b;s}
          \le C |\varepsilon|/\gamma.
 \tag{4}
$$
矩阵和张量均取全外指标绝对和，状态导数用 $(\varphi,y)$。

为说明 (4)，取出一个单项。其角指数为 $k=\alpha-\beta$。用 $S$ 的全部位置作标记，起始长度至多 $d+\sum_i m_i\sigma_i$。展开 $\exp(i k\cdot u)$，每个 $u_j$ 因子以 $j\in S$ 为接点，故新增长度不超过该因子自己的标记长度。绝对和增加至多 $\exp(m|u|_{0,0;s})$。每个平方根在 $|\gamma y_i|\le 1/3$ 上都有同一解析支和统一界。先在该半径作 Cauchy 展开，再代入范数小于 $1/12$ 的 $v$，每个因子都只增加固定倍数，且仍与 $S$ 相接。三个状态微分可以在略小半径上作，角微分则给 $k_j$。微分留下的外位置全在 $S$。选取微分因子与求和至多另付 $C(1+m)^3$。用 (1) 对每个根关于中心作一次额外差分，整项至多再付 $C^m(1+m)j_*^2$，图本身的差分已包含在第 116 章式 (2) 的系数范数中。

以上估计先对不带参数差分的原单项作，再按乘积差分把差商分配给一个因子。这样保持每个系数的上确界和差商在外部求和之前。两份行尺度、$B^b$ 及带宽的代价都由 (2) 吸收，其余次数幂和每次固定常数提前放入 $B_0$。这证明 (4)，包括二阶随状态方向的 Taylor 余项界。只需在实角处识别这些场为物理函数的导数，绝对收敛及有限位置微分已足够。

## 4　线性化与扭转误差的大小

写 $\mathcal B=D_{\rm st}X(K)$。它的主要部分只有右上块 $\gamma(1+H_0)A$。按第 116 章式 (2) 的带权行列和，此块的速度乘子范数为 $O(\gamma)$，因为除以行尺度后，非对角元只多 $a_j/a_i$，指数局域性足以吸收任意固定份数的 $B$ 和小带宽。其余块由 (4) 控制。特别有
$$
 \left|A^{-1}\mathcal B_{12}/\gamma-1\right|_{0,3;s}
          \le C\left(|\varepsilon|+|\varepsilon|/\gamma^2\right).
 \tag{5}
$$
$\mathcal B DK$ 在速度型绝对和理想中有 $O(\gamma)$ 界。这里右上主块只乘 $Dv$，其余部分已经属于该理想。二阶场导数对两个普通向量的作用也有速度型 $O(\gamma)$ 界。两处都要求 $|\varepsilon|/\gamma^2$ 有界。

最后未修正图 $K_0=(\theta,0)$ 的缺陷只有 $Y(K_0)$。其速度范数除以 $\gamma$ 后至多 $C|\varepsilon|/\gamma^2$，可作为[标记截断迭代](pure-newton.md)的初值。

