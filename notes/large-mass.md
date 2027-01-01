# 大质量端的统一对角化

原系数的范数随质量增长。在大质量段用 $\|mx f\|$ 作小量，无法选出对整条尾部有效的扰动阈值。这里利用实角上两条瞬时本征值之间的距离至少为 $\sqrt2\,m$，先沿瞬时轴旋转，再消去低角模。每步仍处理完整的方程。

## 1　有界的横向扰动

给定 $X<\infty$，下文所有常数可对 $|x|\le X$ 一致选取。写 $e=e_D$，取
$$
 z=2\sqrt2\,x f,\quad \rho=\sqrt2\sqrt{1+z^2},\quad
 \alpha=\arctan z,\quad V=\exp(\alpha A(e_I)).
$$
在统一窄角带上 $|\operatorname{Im}z|\le1/2$，所以 $\operatorname{Re}(1+z^2)\ge3/4$。取实轴上的正平方根，并在 $|\operatorname{Im}z|<1$ 以 $0$ 为起点积分 $1/(1+z^2)$ 定义反正切。它们与 $1/\rho$ 都在较窄带一致有界。由所用 Pauli 矩阵次序，
$$
 \operatorname{Ad}_V A(e)=A(\cos\alpha\,e-\sin\alpha\,e_R).
$$
令 $B=A(m C_x)$。以 $V$ 换框后有
$$
 V^{-1}BV-V^{-1}LV=A(-m\rho e)-(L\alpha)A(e_I).
$$
最后一项纯横向，并且与 $m$ 无关。

令 $\bar\rho=\langle\rho\rangle\ge\sqrt2$，$a=\rho/\bar\rho$。取零均值解 $L\chi=a-1$，令
$$
 \varphi=\Theta(\theta)=\theta+\Omega\chi(\theta),\qquad
 D\Theta\,\Omega=a\Omega,\quad\det D\Theta=a .
$$
用 $|k\cdot\Omega|\ge1/(2|k|_1)$ 逐非零模求解并缩带，得到 $\chi$ 及前两阶导数的统一界。实环面上 $a$ 有统一正下界。映射 $\Theta$ 是局部微分同胚，紧性给覆盖映射，与恒等的同伦和正定向给覆盖度为一。因此实提升也有周期协变的全局逆。

逆在统一复带内存在。事实上 $J=D\Theta(r)$ 在实点 $r$ 的逆为 $I-\Omega\otimes\nabla\chi(r)/a(r)$，一致有界。取统一小半径，使球内有 $\|I-J^{-1}D\Theta\|\le1/2$。当 $w$ 足够靠近 $\Theta(r)$，映射 $y\mapsto y+J^{-1}(w-\Theta(y))$ 收缩该闭球到自身。其不动点全纯依赖 $w$。以实点为心的两个目标球若相交，其实截面也有开交集，所以局部逆由实逆唯一性粘合。取更窄带，利用 Fourier 移线从有界全纯函数得到 Wiener 界。

以 $ds/dt=a(\theta(t))$ 换时，在 $\varphi$ 中仍有 $d\varphi/ds=\Omega$，方程变为
$$
 \frac{dw}{ds}=(A(-m\bar\rho e)+P_x(\varphi))w,\qquad
 P_x\circ\Theta=-(L\alpha)A(e_I)/a .
$$
$P_x$ 在某一固定角带 $4h>0$ 上有统一 Wiener 范数界。

## 2　一个固定截断和两份余项

取 $J_M=[M,M+1]$、质量管 $W_1(J_M)$，$K=\lfloor\kappa M\rfloor$，其中 $\kappa>0$ 固定且 $\kappa\|\Omega\|_\infty\le\sqrt2/8$。每一步将完整系数分成
$$
 B_j+P_j+R_j,\qquad B_j=A(-d_j e),\quad
 d_0=m\bar\rho,\quad P_0=P_x,\quad R_0=0 .
$$
保留 $P_j$ 的轴向均值 $U_j$，写 $B_j^+=B_j+U_j$ 和 $Y_j=P_j-U_j$。以 $|k|_1\le K$ 为低模，在此截断内解
$$
 LS_j-[B_j^+,S_j]=Y_j^{\rm lo}.
$$
生成元的轴向均值置零。只要并入均值后 $|d_j^+-m\bar\rho|\le1$，则横向分母在整条复管上大于 $c_0 M$，因为 $\operatorname{Re}m\ge M-1$ 且 $|k\cdot\Omega|\le\kappa M\|\Omega\|_\infty$。轴向非零模的求逆只需付 $C/\sigma$，其中 $\sigma$ 是本步损失的角带。实角实参下 $S_j$ 反厄米。

以 $e^{S_j}$ 换框，记 $\mathcal C_v Z=e^{-vS_j}Ze^{vS_j}$。和[单步消去](strata-step.md)一样，用矩阵指数的导数积分公式，得到精确等式
$$
 \begin{aligned}
 B_{j+1}&=B_j^+,\\
 P_{j+1}&=\int_0^1 v\,\mathcal C_v [Y_j^{\rm lo},S_j]\,dv,\\
 R_{j+1}&=\mathcal C_1(R_j+Y_j^{\rm hi}).
 \end{aligned}
$$
第二行是 $\mathcal C_1Y_j^{\rm lo}-\int_0^1\mathcal C_vY_j^{\rm lo}\,dv$ 的分部积分。高模经共轭后可能返回低模，甚至产生均值。这些项全部留在第三行里，下一次只从 $P_{j+1}$ 提取均值。

## 3　始终在同一复质量管中估计

首轮 $P_0$ 纯横向，故 $U_0=0$，在整个 $4h$ 角带上有 $\|S_0\|+\|P_1\|\le C/M$。此后第 $j\ge1$ 步用 $\sigma_j=h\,2^{-j}$，动态宽带始终至少为 $3h$。记该步缩带前的 $P_j$ 范数为 $p_j$，缩带后的 $S_j$ 范数为 $s_j$。共轭代价至多 $e^{2s_j}$。当 $s_j\le1$，取统一大常数 $D_0$ 得
$$
 s_j\le D_0 2^j p_j,\qquad p_{j+1}\le D_0 2^j p_j^2,\qquad
 |d_{j+1}-d_j|\le C p_j.
$$
令 $b_j=D_0 2^{j+1}p_j$，则 $b_{j+1}\le b_j^2$，$b_1\le C/M$。取 $M$ 大使 $b_1\le1/2$。这也给出 $s_j\le1$，并有
$$
 \sum_{j\ge1}p_j+\sum_{j\ge0}s_j\le C/M.
$$
由于第一步不改变 $d_0$，均值漂移的归纳假设得以闭合。

在固定 $2h$ 窄带上高模还有至少 $h$ 的余量，故
$$
 \|R_{j+1}\|_{2h}\le e^{2s_j}(\|R_j\|_{2h}+C e^{-hK}p_j).
$$
总放大因子有界，且 $p_0$ 一致有界。取 $N$ 为满足 $2^{N-1}\ge M$ 的最小正整数。有限乘积 $G=e^{S_0}\cdots e^{S_{N-1}}$ 把方程化为
$$
 A(-d_N e)+E_N,\quad d_N=m\bar\rho+O(M^{-1}),\qquad
 \|E_N\|_{2h}\le C e^{-c_1 M},\qquad E_N=P_N+R_N.
$$
因估计在 $W_1(J_M)$ 上成立，缩为 $W_{1/2}(J_M)$ 后对任意固定阶质量导数都有同阶误差。

## 4　用一次整数绕行压低常量

在整段上使用同一个整数
$$
 n=\lfloor(d_N(M)-1)/2\rfloor,\quad
 R=\exp(-2n\varphi_1 A(e)),\quad d=d_N-2n.
$$
$R$ 是周期矩阵，$G R$ 给出系数 $A(-de)+F$，$F=R^{-1}E_N R$。由于 $|n|\le C_2 M$，$R,R^{-1}$ 在带 $h_*$ 上的 Wiener 范数各至多为 $C e^{|n|h_*}$。选 $0<h_*\le\min(2h,1)$，使 $2C_2 h_*\le c_1/2$，就有
$$
 \|F\|_{h_*}\le C e^{-c_1M/2},\qquad
 \sup_{W_{1/2}(J_M)} |d|\le C .
$$
第二式用 $1\le d(M)<3$ 和 $d(m)-d(M)=(m-M)\bar\rho+O(1/M)$。实段上 $d'=\bar\rho+O(M^{-1})\ge\sqrt2/2$，所以 $d\ge1$ 且 $(d^2)'\ge\sqrt2$。

应用[分层定理](strata-step.md)，取 $r_0=1$ 和 $T=c_1 M/4$。初始界、角宽和复管都已固定，故存在统一的 $M_0(X,f)$，使得每个 $M\ge M_0$ 都满足要求。

## 5　还原时标和质量响应

若 $U$ 是最终小余项系统到 $A_\lambda$ 的周期解析框架，置 $\mathcal W=GRU$。在**原来**的角和时间中，所求框架是
$$
 T_\lambda(\theta)=V(\theta)\,\mathcal W(\Theta(\theta))\,
                         \exp(\chi(\theta) A_\lambda).
$$
对 $T_0=V(\mathcal W\circ\Theta)$ 有 $BT_0-LT_0=T_0 a A_\lambda$。最后一个右因子扣掉 $(L\chi) A_\lambda$，留下 $A_\lambda$。所以频隙本身不变。若 $\mathcal W$ 的解析角带很小，只需缩小原角带，使 $\Theta$ 的像进入其内。该公式可逆，原框架乘上相反的相位再作逆变换，就得到新时间下的框架。

$V,\Theta,a,\chi$ 均与质量无关。记换时后的系数为 $\widetilde B=A(-m\bar\rho e)+P_x$。求质量导数有
$$
 V^{-1}(\partial_m B)V=a\,(\partial_m\widetilde B)\circ\Theta .
$$
右边因子 $\exp(\chi A_\lambda)$ 在轴分量中消去。积分换元时 $a=\det D\Theta$ 恰好给出所需的体积因子。因此 $g_B(T_\lambda)=g_{\widetilde B}(\mathcal W)$。再用[有限预处理的响应恒等式](local-mass.md)去掉 $GR$。这一步证明分层定理中的非零响应在物理质量上仍成立。
