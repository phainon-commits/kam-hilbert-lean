# 固定频隙折点在双横轴波形开球中的持久性

取 $\Omega=(1,\sqrt2)$、$L=\partial_\Omega$、$\delta=1/2$、$\alpha=11/14$。设 $e=e_D$，三轴按 $D,R,I$ 排序，矩阵依次为 $S_D=\sigma_x$、$S_R=\sigma_z$、$S_I=-\sigma_y$。写 $A(v)=iv\cdot S/2$、$A_0=A(-\delta e)$。记 $f=\cos\theta_1\cos\theta_2$ 和 $\rho=\log(11/10)$。对两个实 Wiener 函数取

$$
G_h=\sqrt2\big((f+h_R)e_R+h_Ie_I\big),\qquad
\|h\|_\rho=\|h_R\|_\rho+\|h_I\|_\rho,\qquad
\|h_j\|_\rho=\sum_k e^{\rho|k|_1}|\widehat h_j(k)|.
$$

允许两个函数的角平均任意取值，只要在同一个范数预算内。固定质量坐标 $\kappa(u)=\alpha u^2$，求 $a_h(u)$ 与 $V_h$ 使

$$
LV_h=(A_0+A(\alpha u^2e+a_h G_h))V_h-V_h A_0 .
\tag{1}
$$

令 $U=41/100$、$R=81/200$。以已归档的 160 阶完整残差投影为输入，下面的有理数检查认证范数球 $\|h\|_\rho<10^{-11}$。每个实波形都有奇解析振幅 $a_h$，且 $a_h'(0)>0$、$V_h(0)=\mathbf1$。框架在实角和实参数上为 $SU(2)$。把 $a_h$ 转为物理扰动及物理质量

$$
d(u)=1-2\alpha u^2,\qquad X_h(u)=a_h(u)/d(u),\qquad
m(u)=(1/2-\alpha u^2)/\sqrt2 .
\tag{2}
$$

在 $0<u\le R$ 内恰有一个简单折点 $s_h\in(.369,.370)$，其最大值 $x_h^*=X_h(s_h)\in(.303,.304)$。对 $x=3/10$，两个参数分别在 $(.348,.349)$、$(.388,.389)$。这两种质量都为正，相差大于 $3/200$。过原点的质量分支作为复 $x$ 的 Taylor 级数，其半径恰为 $x_h^*$。改用 $b=x^2$ 时半径为 $(x_h^*)^2$。

## 1　复用参考四元数

对参数和角变量使用联合 Wiener 代数

$$
\|B\|_{U,\rho}=\sum_{n\ge0,\ k\in\mathbb Z^2}|B_{n,k}|\,U^n e^{\rho|k|_1}.
$$

向量系数用复欧氏范数，角平均为压缩映射。标量乘法和叉积满足乘积界。取原证书中的有限奇多项式 $a_*$ 与四元数多项式 $F=w\mathbf1+i v\cdot S$。其参数奇偶性是 $w,v_D$ 偶、$v_R,v_I$ 奇，且 $F(0)=\mathbf1$。近似 $F$、$a_*$ 均独立于 $h$。行列式 $D=w^2+v\cdot v=D_0+D_\perp$ 固定不变。原证书的标量逆控制 $D^{-1}$，并在联合代数内取与 $u=0$ 相接的平方根。以 $F_*=FD^{-1/2}$ 换框，记参考剩余和参考参数方向为 $P_*^0,Q_*^0$。定义

$$
\Delta G=G_h-G_0,\qquad \Delta Q=\operatorname{Ad}_{F^{-1}}\Delta G,\qquad
A(\operatorname{Ad}_{F^{-1}}Y)=F^{-1}A(Y)F.
$$

新的参数方向及初始剩余精确为

$$
Q_*^h=Q_*^0+\Delta Q,\qquad P_*^h=P_*^0+a_*\Delta Q .
\tag{3}
$$

因为归一化函数及导数项均相同，式 (3) 仅由新增的一项 $A(a_*\Delta G)$ 共轭得到。若从未归一化的矩阵残差出发，等价地有 $\mathcal E_h-\mathcal E_0=-A(a_*\Delta G)F$，乘 $-F^{-1}$ 后增加同一无迹项。

以下把参考证书的标量输入写明。设 $W,d_*,r_*,t_*$ 分别界 $w,v_D,v_R,v_I$ 的范数，$v_*=d_*+r_*+t_*$。四个全残差分量的范数上界和记 $E_*$。来自有限输入的有理上界 $J_0,J$ 分别界 $\|D_0^{-1}\|_U$ 和 $\|D^{-1}\|_{U,\rho}$。记

$$
\begin{aligned}
H(u)&=\langle 2\sqrt2 f(v_Dv_R-wv_I)\rangle/u,\\
C_F&=1+2Jv_*(W+v_*),\qquad q_0=(99/70)(11/10)^2,\\
B_{\rm ref}&\ge q_0 C_F,\qquad
p_{\rm ref}\ge 2(W+v_*)J E_* .
\end{aligned}
$$

设 $K$ 界 $\|D_0/H\|_U$，$N_1=2q_0(d_*r_*+Wt_*)$，$E_\perp$ 界 $\|D_\perp\|_{U,\rho}$。$H$ 来自有符号角平均，归档数组存的是它的系数乘 $\sqrt2\,2^{368}$。$D_0$ 的数组只乘 $2^{368}$。在这两项的有限逆多项式上检验全部卷积误差，再用几何级数得到 $J_0,K$。对 $D_\perp$ 使用参考残差中的恒等式 $LD=2(we_0+v\cdot\boldsymbol e)$，其中 $e_0,\boldsymbol e$ 是参考残差的四个分量。$D$ 的角支撑满足 $|k_i|\le 2N$，故可取

$$
E_\perp=4N(1+99/70)
\big(W\|e_0\|+d_*\|e_D\|+r_*\|e_R\|+t_*\|e_I\|\big)
$$

作为向上取整前的表达式。由 $J_0 E_\perp<1$，取 $J\ge J_0/(1-J_0E_\perp)$。参考均值 $g_*^0=\langle(Q_*^0)_D\rangle$ 满足

$$
g_*^0=uH/D_0+\xi,\qquad
\|\xi\|_U\le J_0J E_\perp N_1,\qquad
\|(g_*^0/u)^{-1}\|_U\le U/g_{\rm ref},
$$

其中 $g_{\rm ref}>0$ 是 $U/K-J_0J E_\perp N_1$ 的下界。独立脚本从归档八个分量包络、$D_0$ 与有符号 $H$ 重新计算这些界。采用以下便于复核的宽界。

$$
g_{\rm ref}>28/100,\qquad B_{\rm ref}<162,\qquad
p_{\rm ref}<14\cdot10^{-10},\qquad \|a_*\|_U<1 .
\tag{4}
$$

用 $S(v)S(Y)=(v\cdot Y)\mathbf1+iS(v\times Y)$ 计算得

$$
\operatorname{Ad}_{F^{-1}}Y
 =Y+\frac2D\big(wv\times Y+v\times(v\times Y)\big).
$$

于是 $\|\Delta Q\|\le C_F\sqrt2\,\|h\|_\rho\le B_{\rm ref}\|h\|_\rho$。这一步与波形的角模支撑无关。式 (3) 给出 $\|P_*^h\|\le p_{\rm ref}+\|a_*\|_U B_{\rm ref}\|h\|_\rho$。

## 2　含角均值的统一 Newton 预算

令 $\mathcal J(v_D,v_R,v_I)=(v_D,-v_R,-v_I)$。对任意仅含横轴的 $G_h$，初始剩余与方向满足

$$
P_*^h(-u)=\mathcal J P_*^h(u),\qquad
Q_*^h(-u)=-\mathcal J Q_*^h(u),\qquad P_*^h(0)=0 .
$$

因此 $\Delta g=\langle(\Delta Q)_D\rangle$ 是奇函数，且 $\|\Delta g/u\|_U=\|\Delta g\|_U/U$。这里的奇偶性只涉及质量坐标 $u$，实角上的反演对称性不参与。横向角均值由 $k=0$ 的 $\pm\delta$ 逆处理。轴向角均值通过选振幅处理。

取 $\eta=10^{-11}$、$q=162\eta$。式 (4) 以及所述除法与几何级数给出统一初值

$$
\begin{gathered}
g=28/100-q,\quad B=162+q,\quad p=14\cdot10^{-10}+q,\\
\|(g_*^h/u)^{-1}\|_U\le U/g,\quad
\|Q_*^h\|\le B,\quad \|P_*^h\|\le p .
\end{gathered}
\tag{5}
$$

在第 $n$ 步设 $\|Q_n-Q_*^h\|\le z$，其中 $z=11/200<g$。同样的论证给 $\|(\langle(Q_n)_D\rangle/u)^{-1}\|_U\le U/(g-z)$。令

$$
\zeta_n=-\frac{\langle(P_n)_D\rangle/u}{\langle(Q_n)_D\rangle/u},\qquad
Y_n=P_n+\zeta_nQ_n,\qquad
Lg_n-\delta e\times g_n=Y_n,\qquad \langle(g_n)_D\rangle=0 .
$$

分子除以 $u$ 是解析的，因为 $\langle(P_n)_D\rangle$ 偶且在原点为零。$\zeta_n$ 为奇并保持整体奇偶性，$g_n(0)=0$。基础逆界是非零轴模的 $\sqrt2 |k|_1$ 和所有横模的 $2+4\sqrt2 |k|_1$。每步角损 $2^{-n}/32$ 给 $L_n=70\cdot2^n$，保留 $\rho-1/16>0$。

设 $A_*=(g-z)^{-1}$，$M=1+(B+z)A_*$。若 $\|P_n\|\le p_n$，则 $\|\zeta_n\|_U\le A_* p_n$、$\|Y_n\|\le M p_n$、$\|g_n\|\le M L_n p_n$。精确换框用 $\exp A(g_n)$。令 $S=A(g_n)$，合并 $LS-[A_0,S]=A(Y_n)$ 后分部积分，新的无参数剩余是

$$
A(P_{n+1})=\int_0^1 t\,e^{-tS}[A(Y_n),S]e^{tS}\,dt .
$$

参数方向共轭为 $A(Q_{n+1})=e^{-S}A(Q_n)e^S$。从 $p_0=p$ 起维持 $L_n p_n\le2^{-n}L_0p$，则总生成角不超过 $\Gamma=140Mp$。以下有理数不等式保证归纳闭合。

$$
\Gamma<1,\qquad \frac{B\Gamma}{1-\Gamma}\le z,\qquad
\lambda=\frac{35M^2p}{1-\Gamma}\le \frac14.
$$

由 (5) 可直接使用 $g-z>.224$、$B+z<163$、$M<730$、$p<3.1\cdot10^{-9}$。于是 $\Gamma<.00032$，方向变化小于 $.053<z$，$\lambda<.06$，尾小于 $1.5\cdot10^{-8}$。脚本以精确分数重算，并在后续形状检查中使用较宽的 $T_0$。

确实，二次剩余至多 $\frac12 e^{\|g_n\|}\|g_n\|\|Y_n\|$，故 $p_{n+1}\le \lambda 2^{-n}p_n$。共轭方向变化总量由 $B(e^\Gamma-1)$ 界定。预算的末项为

$$
\begin{gathered}
\|a_h-a_*\|_U\le T=\frac{A_*p}{1-\lambda}<T_0=\frac1{50\,000\,000},\\
\left\|(\langle(\operatorname{Ad}_{V_h^{-1}}G_h)_D\rangle/u)^{-1}\right\|_U
\le\frac{U}{g-z}.
\end{gathered}
\tag{6}
$$

指数积、逆积和振幅增量在最终代数收敛。缩窄角带后方向导数也收敛。有限步的剩余还包括振幅增量的尾乘 $Q_n$，二者同时趋零，因此确切得到 (1)。在实切片上，$F_*$ 酉且每个生成元反厄米无迹。

各构造可对 $h$ 的复化 Wiener 球实行。每步由有界线性运算、Banach 代数的乘法、开集上的求逆和指数构成，故全纯依赖 $h$。预算对复范数球一致。缩条后的极限及其参数、角导数按局部 Cauchy 估计传递，所以 $a_h,V_h$ 对 $h$ 与 $u$ 联合解析，实波形切片上连续且实解析。由于近似多项式的一次系数为 1，式 (6) 还给 $|a_h'(0)-1|\le T_0/U$。实切片的方向始终为正。其系数变化也可直接从同调方程读出。若 $v^{\rm lin}$ 是给定 $G_h$ 的一阶四元数横向解，即 $Lv^{\rm lin}-\delta e\times v^{\rm lin}=G_h/2$，则在标量平均为 1、轴向平均为零的局部比较规范中有

$$
\alpha=a_h'(0)^2\left\langle (G_h\times v^{\rm lin})_D\right\rangle .
$$

这里允许 $h_R,h_I$ 的一般相对 Fourier 相位。

## 3　带一次系数误差的角最小值和简单折点

记 $N=160$，把 $a_*/d$ 的 Taylor 级数截到次数 $N-1$。得到 $P(u)=u\sum_{j=0}^{79}c_j u^{2j}$，$c_0=1$，可逐项按 $c_j=[u^{2j+1}]a_*+2\alpha c_{j-1}$ 算出。截断尾和式 (6) 给

$$
\|X_h-P\|_U\le Q
=\frac{T_0+2\alpha |c_{79}|U^{N+1}}{1-2\alpha U^2}.
\tag{7}
$$

式 (7) 可以含有一次项误差。在 $\operatorname{Re}X_h'(re^{it})-X_h'(r)$ 与 $X_h''(r)$ 中，这一项精确消失。令

$$
H_R=-3c_1-\sum_{j\ge2}j^2(2j+1)\max(c_j,0)R^{2j-2}
-\frac{18Q}{U^3(1-(R/U)^2)^3}.
$$

有限检查给出 $H_R>1/2$。为核对尾常数，设 $q_R=(R/U)^2$。对 $j\ge1$ 有

$$
\frac{j^2(2j+1)}{18}\,q_R^{j-1}
\le \binom{j+2}{3}q_R^{j-1}
\le \sum_{l=0}^{j-1}\binom{l+2}{2}q_R^l
\le (1-q_R)^{-3}.
$$

所以绝对系数尾对角导数差的加权贡献得到所述 $18Q$ 界。利用 $1-\cos(2jt)\le j^2(1-\cos 2t)$，在 $0<r\le R$ 得

$$
\operatorname{Re}X_h'(re^{it})-X_h'(r)\ge H_R r^2(1-\cos 2t),
\qquad X_h''(r)\le-2H_R r .
\tag{8}
$$

对后式直接逐项微分，系数 $j(2j+1)$ 小于或等于预算中的 $j^2(2j+1)$。脚本以 (7) 和 $\sup_{|u|\le r}|X_h'(u)-P'(u)|\le Q/(U-r)$ 验证 $X_h'(.369)>0>X_h'(.370)$。由严格凹性，$s_h$ 是 $(0,R]$ 内唯一零点且 $X_h''(s_h)<0$。下界 $X_h(.370)$ 与在 $.369$ 处的切线上界给 $.303<x_h^*<.304$。

在 $u=.348,.349,.388,.389$ 处用 $|X_h-P|\le Q$ 检查 $X_h-3/10$ 的符号依次为负、正、正、负。两根所在的区间分属两边严格单调段，故每段只有一个根。质量差严格大于

$$
\frac{\alpha\big((.388)^2-(.349)^2\big)}{99/70}>\frac3{200}.
$$

式 (2) 保证整个参数盘上的分母非零，实轴区间上的质量均为正。由解析隐函数定理及统一隔离区间，折点、临界值及 $x=3/10$ 的两个所选质量在实 Banach 球上实解析。这里的唯一折点和实原像计数指所证的 $0<u\le R$，对外部参数区间不作全局计数。

## 4　原点质量分支的精确复 Taylor 半径

在 $|u|<s_h$ 由 (8) 有 $\operatorname{Re}X_h'(u)>0$。沿线段积分，$X_h$ 在该盘单射。沿径向用 (8) 积分还得到

$$
\operatorname{Re}\frac{X_h(re^{it})}{re^{it}}
\ge \frac{X_h(r)}r+\frac{H_Rr^2}{3}(1-\cos 2t).
$$

在 $r=s_h$ 的圆周上，$|X_h|\ge x_h^*$，等号只在 $u=\pm s_h$。对每个 $|x|<x_h^*$，Rouché 定理给出盘内唯一的原像 $u_h(x)$。因此 $\kappa_h(x)=\alpha u_h(x)^2$ 在该目标盘全纯。它是偶函数，并在圆周上除 $\pm x_h^*$ 外延拓，因为其余目标点离像边界有正距离且所有盘内原像是正则点。

在 $s_h$ 附近，$x_h^*-X_h(u)=(u-s_h)^2 J_h(u)$，且 $J_h(s_h)=-X_h''(s_h)/2>0$。取局部解析平方根并反解，写 $b=x^2$、$b_h^*=(x_h^*)^2$ 得

$$
\kappa_h(\sqrt b)
=\alpha s_h^2-C_h(1-b/b_h^*)^{1/2}+O(1-b/b_h^*),
\qquad C_h=2\alpha s_h\sqrt{x_h^*/(-X_h''(s_h))}>0.
$$

所以平方没有消去折点，Taylor 半径确为 $x_h^*$，在 $b$ 坐标下确为 $b_h^*$。物理质量是漂移的非零仿射变换，也具有同样半径。证明仅使用一个严格角余量和简单折点，有限多项式高阶系数的符号已经由正部和估计吸收。

## 5　物理方程与局部解支

在 v40 规范中，把四倍壳能量中的扰动换成

$$
4xM\big((f+h_R)R+h_I I\big).
$$

它仍为实 Hamilton 量，并在平衡壳上取零。除回能量中的四倍缩放后，状态速度的横向 Pauli 系数是 $4mx((f+h_R)e_R+h_Ie_I)$。在式 (2) 中这恰为 $a_h G_h$。轴向系数是 $-\sqrt2m$。公共空间传播、质量势的标量相位和外角作用量的原有规范继续适用。扰动对外角作用量的直接强制在平衡壳上为零，且 $SU(2)$ 框架的作用量修正因其无迹连接与标量通道 Gram 矩阵收缩而为零。若公共空间能量依赖角，则仍应计入其自身的角导数。

在各实 $0<u<R$，式 (6) 给振幅方向的轴平均有界离零。以相同质量、相同目标常系数比较两个附近的角解析框架 $V_1,V_2$。从 $L(V_1^{-1}V_2)$ 取轴向角均值，得到振幅差乘 $\langle-i\operatorname{tr}(S_D V_1^{-1} A(G_h)V_2)\rangle$ 等于零。后者在参考框架邻域内非零。因此振幅相同，框架仅差与 $S_D$ 交换的常角酉因子。折点附近的曲线包含邻域内全部同频解。固定物理 $x$ 的方向为 $e-2xG_h$，其平均响应是 $-d\,X_h'\langle(\operatorname{Ad}_{V_h^{-1}}G_h)_D\rangle/(2\alpha u)$，恰在折点处消失。在原点以振幅为坐标，质量方向轴平均为 1，给出相应局部唯一性。两类坐标说明为何两支在 $x=3/10$ 可以共存，同时不同框架的同频解在每个参考点附近仍受精确分类。

有限数值接口为[stable.py](../geometry/stable.py)。它仅读取 160 阶归档对象并重建标量界。高维 Fourier 残差包络与有符号均值的真实性沿用原 fold 验证。把新生成的 160 阶 fold 报告直接交给该脚本，可让两项检查使用同一份输入。
