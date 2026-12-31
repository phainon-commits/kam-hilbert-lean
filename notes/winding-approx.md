# 正规质量的可数性和逼近

本章至[折点两侧的解](winding-fold.md)固定 $\Omega=(1,\sqrt2)$、$\delta=1/2$ 与任意实数 $x$。沿用[绕行换框](winding.md)中的 $C_x,B_x,A_\lambda$。令 $S_x$ 为所有正实数 $m$ 的集合，使某个周期解析的 $SU(2)$ 框架 $V$ 满足
$$
 LV=B_x(m)V-VA_\delta .
 \tag{1}
$$
解析表示在某个正宽度复角带上解析，酉性只要求在实角上。不预设各框架具有共同的带宽、带内范数上界或距单位矩阵的上界。

以 $\ell(Z)=-i\operatorname{tr}(S_D Z)$ 定义
$$
 g(V)=\langle\ell(V^{-1}A(C_x)V)\rangle
     =\langle(\operatorname{Ad}_{V^{-1}} C_x)_D\rangle .
$$
非零时称该质量正规，记正文中这部分质量为 $S_x^{\rm reg}$，记 $K_x=\overline{S_x^{\rm reg}}\subset[0,\infty)$。同一质量的两个框架由[框架刚性](branch-tori.md)只差常角右轴相位，故 $g(V)$ 与见证无关。对其他目标 $\lambda$，只要 $k\cdot\Omega\pm\lambda\ne0$ 对所有 $k$ 成立，同样有刚性。

**结论**　$S_x^{\rm reg}$ 至多可数。若 $f=\cos\theta_1\cos\theta_2$，则对每个固定实 $x$，这个集合有无穷多个元素，$0$ 是它的聚点。更强的结论是 $K_x$ 的局部补长度估计，见[局部密度定理](winding-density.md)。这里 $x$ 的取值范围没有小性限制，接近零质量时 $m C_x$ 可以任意小。对一般的角解析波形，本文在上述零质量结论中要求 $f(\theta+\pi e_1)=-f(\theta)$，其中 $e_1=(1,0)$。正质量正规点附近的结论不需要这项对称性。

## 1　为什么正规质量至多可数

两解 $(m_i,V_i)$ 在相同目标处满足
$$
 (m_2-m_1)\langle\ell(V_1^{-1} A(C_x)V_2)\rangle=0.
$$
这来自 $L(V_1^{-1}V_2)$ 的轴向平均。固定正规解 $V_1$，后一因子随 $V_2$ 在实角一致范数下连续，在 $V_1$ 处非零。因此有一个包含 $V_1$ 的开球，其中所有解都只能取质量 $m_1$。

连续矩阵函数的一致范数空间有可数基，因为实、虚部系数有理的三角多项式稠密。给每个正规质量选择一个框架，再选一个包含该框架且落在上面开球内的基开集。一个基开集不可能选给两种质量。这证明了可数性。开球在框架空间中，不要求 $m_1$ 在质量轴上孤立。

## 2　以整数绕行逼近给定的好频隙

设 $|k|=|k|_1$。由二次整数范数，对非零 $k$ 有 $|k\cdot\Omega|\ge1/(2|k|)$，对所有 $k$ 有 $|k\cdot\Omega\pm\delta|\ge1/(8(1+|k|))$。设 $\tau\ge1$，目标 $\lambda$ 满足
$$
 |k\cdot\Omega\pm\lambda|\ge\gamma(1+|k|)^{-\tau}.
 \tag{2}
$$
通常要求对所有 $k$ 成立。在下述半周对称构造中只需排除非零模。

写 $p_j+q_j\sqrt2=(1+\sqrt2)^j$。在 $j\ge1$ 时，$p_j^2-2q_j^2=(-1)^j$，因而 $p_j,q_j$ 互素，$|p_j-q_j\sqrt2|<1/q_j$，且 $q_{j+1}\le3q_j$。给定充分大的实数 $H$，取 $q_j\le H<q_{j+1}$。在模一的圆上，$a p_j/q_j$ 对 $0\le a<q_j$ 遍历等距网格。以 $a\sqrt2$ 替代时各点移动至多 $1/q_j$。用这个网格逼近 $(\lambda-\delta)/2$ 的小数部分，再补一个整数，得到
$$
 \lambda_H=\delta+2w_H\cdot\Omega,\quad
 |w_H|\le C_0 H,\quad |\lambda_H-\lambda|\le C_0/H.
 \tag{3}
$$
$C_0$ 对有界频隙可统一选取。若 $\lambda$ 已在这组标签中，可直接重标，无须再取近似序列。

当 $(1+|k|)^\tau\le\gamma H/(2C_0)$ 时，三角不等式保留 (2) 的一半下界。对所有其余 $k$，用 $k\pm2w_H$ 的半整数估计得
$$
 |k\cdot\Omega\pm\lambda_H|
 \ge\frac1{8(1+|k|+2 C_0H)}
 \ge\frac{(1+|k|)^{-\tau}}{8(1+4 C_0^2/\gamma)}.
$$
故新标签在所需模式上仍有一致正的小除数常数。仅有标签的稠密性不足以给出这个结论。

## 3　带标量调节的局部引理

以下给出本章和下章共用的局部估计。把角带取到足够窄，所有解析输入及其逆的 Fourier Wiener 范数有限。上标 $*$ 表示下列任一范数。

- 对固定标签取普通角 Wiener 范数。
- 对一族标签取一致上界加 $\gamma$ 倍 Lipschitz 半范数，$0<\gamma\le1$。小除数界 (2) 用同一 $\gamma$。另有复参数时对固定闭参数盘取上确界，内部全纯。

设初值在框架中写成
$$
 A_\lambda+A(P+\xi Q),\qquad
 \|P\|^*\le p,\quad \|Q\|^*\le B,\quad
 |\langle Q_D\rangle|\ge b>0 .
$$
最后一条在所有参数上一致。$\xi$ 可按参数选择。对固定的初末角带差、$\tau,B,b$，当 $p/\gamma$ 充分小时，有 $\|\xi\|^*\le C p$ 使系统经一个与恒等相差至多 $C p/\gamma$ 的框架归约到 $A_\lambda$。实数据给出实修正与酉框架，解析参数保留解析性。

为说明常数的依赖，令 $P_i,Q_i$ 为第 $i$ 轮余项和方向，$p_i=\|P_i\|^*$。选
$$
 \zeta_i=-\frac{\langle P_{i,D}\rangle}{\langle Q_{i,D}\rangle},
 \qquad X_i=P_i+\zeta_i Q_i.
$$
在 $\|Q_i-Q\|^*<\min(1,b/2)$ 的范围内，用两点分式差即得 $\|\zeta_i\|^*+\|X_i\|^*\le C p_i$。解 $LS_i-[A_\lambda,S_i]=A(X_i)$，置 $S_i=A(Y_i)$，轴向零模取零。损失 $s_i=s_0 2^{-i}$，$s_0$ 取到总和小于可用角带差。两点逆乘子之差的模至多为 $|\lambda-\lambda'|(1+|k|)^{2\tau}/\gamma^2$。故存在常数 $C_1$ 和 $D>1$ 使
$$
 \|Y_i\|^*\le C_1 D^i p_i/\gamma,\qquad
 p_{i+1}\le C_1 D^i p_i^2/\gamma,\qquad
 \|Q_{i+1}-Q_i\|^*\le C_1 D^i p_i/\gamma .
 \tag{4}
$$
第二、三式用了[单指数更新](single-exponential.md)的交换子积分，暂设 $\|Y_i\|^*\le1$。常数可同时放大。写 $b_i=C_1D^{i+1}p_i/\gamma$，则 $b_{i+1}\le b_i^2$。取 $b_0$ 足够小可令 $\sum b_i/D$ 小于 $\min(1,b/2)$，归纳即闭合。求和给出上述结论。复角和参数盘上的一致收敛保持解析性，再缩角带传递方向导数。框架由 $e^{S_i}$ 的有序乘积给出，收敛性与其逆同理。

在半周对称子空间，要求向量系数在 $\theta\mapsto\theta+\pi e_1$ 下轴向不变、横向变号。矩阵对应 $iS_D$ 的共轭。乘积、逆、指数、逐模截断和同调方程均保持这个约束。横向的 $k_1$ 必须为奇数，因此无横向零模。对称情形下的上述估计可包括 $\lambda=0$，且 (2) 只对非零 $k$ 要求。

## 4　从好频隙回到固定频隙

假设某正质量 $m$ 有到 $A_\lambda$ 的框架 $V$，满足 (2)，且 $g(V)\ne0$。如果只用了非零 $k$ 的条件，要求框架、系数都有刚才的半周对称性。把质量改为 $m+\xi$，在此框架中系统恰为
$$
 A_{\lambda_H}+A\big((\lambda_H-\lambda)e+\xi\operatorname{Ad}_{V^{-1}} C_x\big).
$$
由第 2 节的一致小除数界和第 3 节的引理，充分大 $H$ 给出实 $\xi_H=O(|\lambda_H-\lambda|)$ 和趋近于 $V$ 的新框架，目标是 $A_{\lambda_H}$。质量仍正，轴向响应仍非零。用 $R_{w_H}$ 右乘新框架即恢复频隙 $\delta$，且轴向响应不变。因而 $m+\xi_H\in S_x^{\rm reg}$，从而 $m\in K_x$。

还有一个区分框架的简单判据。对同一质量的任意两种标签 $\lambda_1,\lambda_2$ 和框架 $V_1,V_2$，$H=V_1^{-1}V_2$ 满足 $LH=A_{\lambda_1}H-H A_{\lambda_2}$。在 $S_D$ 本征基取 $++$ 分量的平均，得
$$
 (\lambda_1-\lambda_2)\langle H_{++}\rangle=0.
$$
若两框架都充分接近同一参考框架，平均非零，标签就相同。故在重标前趋于同一框架且标签两两不同的序列中，充分靠后的质量两两不同。重标后不再有这项靠近性。

## 5　任意固定扰动下趋于零的质量

设 $f$ 有半周反对称性。置 $\nu_n=v^n/2$，其中 $v=17-12\sqrt2$。因为 $v\equiv1\pmod{4\mathbb Z[\sqrt2]}$，每个 $\nu_n$ 都可写成 $\delta+2w_n\cdot\Omega$。对 $k\ne0$ 写 $l=|k|$。若 $\nu_n l\le1/4$，则无移位界给 $|k\cdot\Omega\pm\nu_n|\ge1/(4l)$。否则 $\bar\nu_n=1/(4\nu_n)<l$，用半整数范数得
$$
 |k\cdot\Omega\pm\nu_n|\ge1/(12l).
$$
这个[算术部分](../src/WindingPell.lean)允许 $n$ 任意大。零模上的同型估计会失败，半周对称性恰好排除了相应的方程。

用第 3 节的引理，取 $\lambda=\nu_n$、$P=\nu_n e$、$Q=C_x$。系统实际为 $A(\xi C_x)$，且 $\langle Q_D\rangle=-\sqrt2$。首个修正是 $\xi_0=\nu_n/\sqrt2$，其后所有修正的和是 $O_x(\nu_n^2)$。故充分大 $n$ 给出正质量
$$
 m_n=\nu_n/\sqrt2+O_x(\nu_n^2).
$$
框架趋近于单位矩阵，响应趋于 $-\sqrt2$。重标后 $m_n\in S_x^{\rm reg}$，充分大 $n$ 的质量互异。由于 $\nu_{n+1}/\nu_n=v$，相邻质量的比也趋于 $v$。这里先固定 $x$ 再令 $n$ 趋于无穷，初始指标不要求对无界的 $x$ 统一。

对 $f=\cos\theta_1\cos\theta_2$ 可把首个非平凡修正算出。令 $d=\sqrt2 m$，以 $F$ 为横向系数的平均为零的原函数。
$$
 F=\sqrt2 x\left(\frac{\sin(\theta_1+\theta_2)}{1+\sqrt2}
                  +\frac{\sin(\theta_1-\theta_2)}{1-\sqrt2}\right),
 \qquad LF=2\sqrt2 x f,\quad\langle F^2\rangle=6x^2 .
$$
取 $T=\exp A(d F e_R)$。它精确消去原来的横向项，剩余生成元为 $T^{-1}A(-de)T$。相应向量的轴分量为 $-d\cos(dF)$，横分量恒沿一个固定横轴，写成 $d^2 Z+O_x(d^4)$。这里 $Z=-F(e_R\times e)$，它是零均值的三角多项式。取同轴的零均值原函数 $LY=Z$，再换框 $\exp A(d^2Y)$。此时 $d^2 Z$ 消去，横分量为 $O_x(d^3)$。轴分量只改变 $O_x(d^5)$，因为横轴彼此平行，旋转轴向量的轴向投影从旋转角的平方才开始变化。两次变换都保持半周对称。

在 $\nu=\nu_n$ 处先取 $d_0=\nu+3x^2\nu^3$。变换后的系数减去 $-\nu e$，其范数为 $O_x(\nu^3)$，轴均值为
$$
 \nu-d_0+\tfrac12 d_0^3\langle F^2\rangle+O_x(d_0^5)=O_x(\nu^5).
$$
将两个换框固定在 $d_0$，以 $d-d_0$ 为调节量，方向的轴均值趋于 $-1$。首个修正为 $O_x(\nu^5)$，以后的总量由 (4) 界为 $O_x(\nu^6)$。这给出更精确的展开
$$
 \sqrt2 m_n=\nu_n+3x^2\nu_n^3+O_x(\nu_n^5).
$$
上面所有 Taylor 余项都在某个固定角 Wiener 带上估计。这个展开描述趋向零质量的另一列框架，与固定 $\delta$ 的近恒等原点支使用不同的局部坐标。