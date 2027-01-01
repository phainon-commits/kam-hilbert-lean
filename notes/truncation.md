# 无穷作用量的截断 Newton 法

[布鲁诺半径预算](bruno.md)给出了每轮反演全部角模时的精确判据。现在保持该章的振子 Hamilton 量、采样盒、扰动类与参数好集不变。记
$$
 M_k=|k|_b,\quad S_k=\sum_j j^A|k_j|,\quad
 \Phi(t)=\max_{0<M_k\le t}\log(2+S_k+\mathfrak D(k)+M_k\mathfrak D(k)^2).
$$
沿用空集取零的约定。令 $b_j\ge1$，$b_j\to\infty$，允许不单调。

**截断定理。** 该章的整图、正角带、参数 Lipschitz、强解、有限角切向各向同性、等分布和物理初值补概率结论，在以下条件下仍成立，
$$
 \int_1^\infty\Phi(t)t^{-2}\,dt<\infty .
 \tag{1}
$$
小性门槛可依赖此积分的尾部。仍取 $0<\gamma\le1$ 及充分小的 $|\varepsilon|\mathcal P/\gamma^2$，在指定的实际角下物理补概率为 $O(\gamma)$。从而当 $\mathcal P>0$ 时可取 $\gamma$ 为足够大的定倍 $\sqrt{|\varepsilon|\mathcal P}$。本章末尾给出实际扩大适用范围的例子。

## 1　先让上一步的图只有有限角模

本章范数均为第 25 章的逐项包络，含状态指标权与 $\gamma$ 倍参数差商。写
$$
 \begin{gathered}
 X=(\omega+\gamma y,0)+Y,\qquad
 K=(\theta+u,v),\quad U=(u,v),\\
 E=X(K)-LK,\quad e=\|E\|_s/\gamma,\qquad
 \mathcal B=D_{\rm st}X(K).
 \end{gathered}
$$
$L=\omega\cdot\partial_\theta$，在 $E$ 中已经消掉裸频率。假定 $\|U\|_s+\|DU\|_s\le1/16$。原场预算给 $\|\mathcal B\|_s+\|D^2_{\rm st}X(K)\|_s\le C\gamma$，其中扭转的恒等块采用单位化矩阵范数。二阶界同样用于修正线段。

置 $\Pi=\Pi_T$ 为 $M_k\le T$ 的投影，$Q=1-\Pi$。本步入口要求 $U=\Pi U$。初始 $U=0$，每步后续只需令 $T$ 非减。令 $M=\exp(\Phi(T))$，$\delta=e^{-aT}$，其中 $0<a<s$。在旧带上，$D\Pi,L\Pi,L^{-1}\Pi$ 的界依次为 $M,CM,M/\gamma$，逆只取零均值数据。并有 $\|QZ\|_{s-a}\le\delta\|Z\|_s$。

此处有一个有用的缺陷导数分解。由 $DE=\mathcal B DK-LDK$，$LDK$ 没有高于 $T$ 的模式，故
$$
 \|\Pi DE\|_s\le\gamma M e,\qquad
 \|QDE\|_{s-a}=\|Q(\mathcal B DK)\|_{s-a}\le C\gamma\delta .
 \tag{2}
$$
第二式逐有限角方向求导，再由加权绝对和识别张量。无需在高模上估计一个未截断的角微分乘子。

## 2　自动约化中的高模

沿用
$$
 \begin{gathered}
 A_1=1+Du,\quad B_1=Dv,\qquad
 N=\begin{pmatrix}A_1&0\\B_1&A_1^{-T}\end{pmatrix},\\
 \mathcal J=A_1^TB_1-B_1^TA_1,\qquad
 T_* = A_1^{-1}\mathscr H_{yy}(K)A_1^{-T}.
 \end{gathered}
$$
由[原自动约化公式](bruno.md)，$N,N^{-1}$ 一致有界，$\|T_*\|_s\le C\gamma$，$\|\langle T_*\rangle^{-1}\|\le C/\gamma$。且
$$
 L\mathcal J=-(DE_1)^TB_1-A_1^TDE_2+(DE_2)^TA_1+B_1^TDE_1,\qquad
 \langle\mathcal J\rangle=0 .
$$
在新带中用 (2) 估计完整右端，然后取低模反演。次序很重要，乘积可将高频卷回低频。高模部分由 $\|\mathcal J\|_s\le C$ 直接估计。故
$$
 \|\mathcal J\|_{s-a}\le C(M^2e+M\delta).
$$
由
$$
 \begin{aligned}
 N^{-1}(\mathcal B N-LN)
   &=\begin{pmatrix}0&T_*\\0&0\end{pmatrix}+\mathcal R,\\
 \mathcal R_{\bullet1}&=N^{-1}DE,\qquad \mathcal R_{12}=0,\\
 \mathcal R_{22}&=-\mathcal J T_*-(DE_1)^TA_1^{-T}
 \end{aligned}
$$
得 $\|\mathcal R\|_{s-a}\le C\gamma M^2(e+\delta)$。

## 3　两次截断求逆，最后再投影一次

取 $g_1=A_1^{-1}E_1$，$g_2=A_1^TE_2-B_1^TE_1$。原来的 Hamilton 平均恒等式给 $\langle g_2\rangle=0$，且 $N^{-1}E=(g_1,g_2-\mathcal Jg_1)$。在旧带上计算
$$
 \begin{aligned}
 w&=L^{-1}\Pi g_2,\qquad
 c=-\langle T_*\rangle^{-1}\langle g_1+T_* w\rangle,\\
 \xi_2&=w+c,\qquad g_+=g_1+T_*\xi_2,\qquad
 \xi_1=L^{-1}\Pi g_+,\\
 Z&=N\xi,\qquad \Delta U=\Pi Z .
 \end{aligned}
$$
$c$ 用完整乘积的均值定义，故 $\langle g_+\rangle=0$。由两次截断反演有
$$
 \|\xi\|_s+\|Z\|_s\le C M^2 e,\qquad
 \|\Delta U\|_s+\|D\Delta U\|_s\le C M^3 e .
$$
尽管 $\xi$ 只有有限模，$N\xi$ 仍然可能含有任意高模。这是最后需要再投影一次的原因。

未投影时，线性缺陷为
$$
 \mathcal E_*=E+\mathcal B Z-LZ
  =N\{\mathcal R\xi+(0,-\mathcal Jg_1)+(Qg_+,Qg_2)\}.
$$
高模右端的范数至多 $C\gamma M^2 e\delta$，因而新带上 $\|\mathcal E_*\|_{s-a}\le C\gamma M^4(e^2+\delta e)$。实际修正的线性缺陷由 $L\Pi=\Pi L$ 给出
$$
 E+\mathcal B\Delta U-L\Delta U
   =\Pi\mathcal E_*+QE+Q(\mathcal B Z)-\mathcal B QZ .
$$
右端后三项均有高模因子 $\delta$，同时保留来自 $E$ 或 $\mathcal B$ 的 $\gamma$。若在等式化简前单独估计 $LQZ$，就可能把所需的 $\gamma$ 丢掉。再用旧带上的修正大小控制 Taylor 线段，加上 $C\gamma\|\Delta U\|_s^2$ 的余项，得到
$$
 e_{\rm new}\le C M^4(e^2+e\,e^{-aT}).
 \tag{3}
$$
新 $U$ 的角模仍只到 $T$。

## 4　确定各轮截断

可给 $\Phi$ 加上 $\log(e+t)$ 使其无界。取
$$
 u_n=U_*(3/2)^n,\qquad
 D(v)=\inf\{t\ge1:\Phi(t)>v\},\qquad
 T_n=\tfrac12D(u_n/32),\quad a_n=u_n/T_n .
$$
取 $U_*$ 大，$T_n$ 非减且趋于无穷，$\Phi(T_n)\le u_n/32$。按[分层积分法](endpoint-kam.md)在 $[u_n/48,u_n/32]$ 上求和，
$$
 \sum_n a_n\le192\int_{U_*/48}^\infty\frac{dv}{D(v)}<h/2.
$$
若 $e_n\le e^{-u_n}$，式 (3) 至多为 $2C e^{-15u_n/8}\le e^{-u_{n+1}}$。本轮增量和角导数在旧带上的范数至多 $C e^{-29u_n/32}$。放大 $U_*$ 使这些上界的总和小于 $1/16$，每一步都能在估计新缺陷前确认 Taylor 线段在允许域内。用 $|\varepsilon|\mathcal P/\gamma^2\le e^{-U_*}$ 启动。

$U_n,DU_n$ 在统一正带上收敛。$LU_n$ 可由缺陷定义传递，也可在略窄带上利用 $\Phi(t)=o(t)$ 传递。第 2 节的估计同时给出 $\mathcal J\to0$。因此极限满足真实的整图不变方程和有限方向的各向同性。原来的角反解及[物理箱测度传递](product-measure.md)只使用上述角导数和参数包络界。图域强解及等分布沿用[原证明](bruno.md)。整套步骤未增加任何关于频率的排除条件。

## 5　一个严格扩大范围的例子

令 $t_n=\exp(2^n)$，$j_n=\lceil\exp(2^{-n}t_n)\rceil$，从足够大的 $n$ 起取互异指标。取
$$
 b_{j_n}=t_n,\qquad b_j=j^2\quad(j\notin\{j_n\}).
$$
$b_j\to\infty$ 且 $\sum_j \log(ej)/b_j<\infty$。对 $M_k\le t$，有
$$
 \begin{aligned}
 \log\mathfrak D(k)&\le C_A\sum_{b_j\le t}
               (\log(ej)+\log(1+t/b_j)),\\
 \log(1+S_k)&\le C_A(\log(e+t)+\sum_{b_j\le t}\log(ej)).
 \end{aligned}
$$
第一式逐因子使用 $|k_j|\le t/b_j$。第二式用 $\sum|k_j|\le t$ 和支撑中最大的 $j^A$。乘以 $t^{-2}$ 积分再交换非负和，因
$\int_b^\infty t^{-2}\log(1+t/b)\,dt=C/b$，得到 (1)。但单坐标模给 $\Phi(t_n)\ge c\log j_n\ge c' 2^{-n}t_n$，故在 $[t_{n-1},t_n]$ 上，$R(t)=\sup_{u\ge t}\Phi(u)/u\ge c'2^{-n}$。每段对 $\int R(t)\,dt/t$ 的贡献都有统一正下界。

取实解析二次扰动
$$
 P(z)=\operatorname{Re}z_1\sum_n c_n\operatorname{Re}z_{j_n},\qquad
 c_n=j_n^{-(6A+3)}e^{-4h t_n}.
$$
系数平方可和，所以这是整个 Hilbert 空间上的连续多项式。直接代入净角预算得到绝对收敛。若另一组角权 $\tilde b_j$ 能在任何正宽 $\tilde h$ 承载该扰动，在固定作用量 $a_j=j^{-A}$ 处，模 $e_1+e_{j_n}$ 的系数模为 $c_n\sqrt{a_1a_{j_n}}/2$，因而
$$
 \tilde h\,\tilde b_{j_n}\le4h t_n+O(\log j_n)+O(1).
$$
于是 $\tilde b_{j_n}\le C t_n$。用这些单坐标模在 $C t_n$ 处重复上面的下界，原尾斜率判据仍然失败。故对同一个扰动，截断定理确实给出一项原判据没有覆盖的结论。此例没有改变第 25 章关于规则对数权的阈值计算。
