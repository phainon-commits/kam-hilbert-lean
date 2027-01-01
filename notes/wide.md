# 双频质量选择的大圆盘后验定理

本章给出从二进制有理近似和完整残差到复参数解析解的后验定理。[直接代入](disc-checks.md)把原扰动圆盘扩到 $|x|\le0.283$。随后固定质量，交换所求参数，可在[反函数的临界点](critical.md)处确定收敛半径。

## 1　有限输入和加权代数

固定 $\Omega=(1,\sqrt2)$、$\delta=1/2$ 与 $f=\cos\theta_1\cos\theta_2$。记 $L=\partial_\Omega$、$e=e_D$、$A(v)=i v\cdot S/2$、$A_0=A(-\delta e)$，并设

$$
P=\sqrt2xf e_R,\qquad Q=e+q_R e_R,\qquad q_R=-2\sqrt2xf .
$$

目标是 $LV=(A_0+A(P+\kappa Q))V-VA_0$。在 $|x|\le X$ 和角带 $\rho$ 定义

$$
\|F\|_{X,\rho}=\sum_{n\ge0,\ k\in\mathbb Z^2} |F_{n,k}|X^n e^{\rho|k|_1}.
$$

实或复三向量用欧氏模，标量和向量乘积以及叉积服从乘积范数界。对有限精确有理计算，三向量模可用分量和向上界定。角平均为代数到参数标量空间的压缩投影，其范数简记 $\|\cdot\|_X$。

给定实结构和奇偶结构精确成立的多项式

$$
\begin{gathered}
U=w\mathbf1+i u\cdot S,\quad U(0)=\mathbf1,\quad k_*(0)=0,\\
\mathcal E=LU-(A_0+A(P+k_*Q))U+UA_0=e_0\mathbf1+i\mathbf e\cdot S .
\end{gathered}
$$

实结构指实角和实 $x$ 时四个分量和 $k_*$ 都为实。参数奇偶性指 $w,u_D,k_*$ 偶，$u_R,u_I$ 奇，等价于 $U(-x)=(iS_D)U(x)(iS_D)^{-1}$ 和 $k_*(-x)=k_*(x)$。近似多项式的 $\mathcal E$ 在 $1$ 到 $N$ 阶也允许非零，验收需覆盖各阶和全部角模。当 $U,k_*$ 的次数不超过 $N$ 时，最高必查到 $2N+1$。以 $\widehat E_j$ 上界各残差分量范数，令 $E_*=\widehat E_0+\widehat E_D+\widehat E_R+\widehat E_I$。

把行列式和轴向分子分解为

$$
\begin{aligned}
D&=\det U=w^2+u\cdot u=D_0+D_\perp,\qquad D_0=\langle D\rangle,\\
\mathcal N&=-2(u_R^2+u_I^2)+2q_R(u_Du_R-wu_I),\\
N_0&=\langle\mathcal N\rangle,\qquad H=D_0+N_0.
\end{aligned}
$$

$D_0,H$ 是偶参数多项式，常数项均为 $1$。证书可用 $b=x^2$ 存储。此时标量半径为 $X^2$。令 $E_\perp\ge\|D_\perp\|$，$N_1\ge\|\mathcal N\|$。不必显式生成全部 $D_\perp$。由 Pauli 乘法，齐次部分在 $LD$ 中相消，得到

$$
LD=2(w e_0+u\cdot\mathbf e).
$$

若 $D$ 的角支撑有 $|k_i|\le M$，则在非零模上 $|k\cdot\Omega|^{-1}\le M(1+\sqrt2)$。例如 $|k_i|\le n$ 的 $n$ 阶输入支持给出 $M=2N$。若 $W,d,r,t$ 分别界 $\|w\|,\|u_D\|,\|u_R\|,\|u_I\|$，可取

$$
E_\perp=2M(1+99/70)(W\widehat E_0+d\widehat E_D+r\widehat E_R+t\widehat E_I).
$$

若按参数阶存有各分量的范数包络，可对每个次数 $n$ 使用实际支撑界 $M_n$，然后对 $(we_0+u\cdot\mathbf e)_n$ 的分量范数卷积上界乘 $2M_n(1+99/70)$ 并求和。若实际有直接卷积得到的 $\|D_\perp\|$ 界，可逐阶取较小值。令 $q\ge\|q_R\|$，粗界 $N_1=2(r^2+t^2+q(dr+Wt))$ 总是可用。

## 2　只用一元近似逆控制两个分母

在标量代数中取有限多项式 $A_D,A_H$。递推到 $M_D$ 或 $M_H$ 阶的形式逆只是构造方式，证明只用全卷积给出的界

$$
\begin{aligned}
\eta_D&\ge\|1-D_0 A_D\|_X,\qquad \eta_H\ge\|1-H A_H\|_X,\\
J_0&=\|A_D\|_X/(1-\eta_D),\\
K&=\|D_0 A_H\|_X/(1-\eta_H).
\end{aligned}
$$

当两项 $\eta_D,\eta_H<1$，几何级数立即给 $\|D_0^{-1}\|_X\le J_0$ 和 $\|D_0/H\|_X\le K$。$D_0 A_H$ 必须先按次数有符号合并再取绝对值。另可提供直接近似有理函数的多项式 $B$，以

$$
K_B=\|B\|_X+\frac{\|A_H\|_X}{1-\eta_H}\|D_0-HB\|_X .
$$

有 $\|D_0/H\|_X\le K_B$，可以取两种上界的较小者。精确形式除法或 Padé 近似的取整误差通过全残差进入，证明不依赖候选多项式的构造方法。若 $D_0$ 或 $H$ 在闭盘内有零点，以上相应的逆证书无法通过。反过来，若多项式在该闭盘无零点，则其逆在某个稍大圆盘全纯，截断精确形式逆终会使 $\eta<1$，故该检查不会永久受原始 $\|D_0-1\|_X<1$ 一类充分条件约束。

若 $J_0 E_\perp<1$，令 $J=J_0/(1-J_0 E_\perp)$，有 $\|D^{-1}\|\le J$。可在同一代数内规范行列式，不必预设 $\|D-1\|<1$。写 $D_0'= \sum_{n\ge1}n d_n x^{n-1}$ 和 $D_0^{-1}=\sum_{m\ge0}a_mx^m$。形式原函数

$$
\ell_0=\int_0^x D_0'(s)D_0(s)^{-1}\,ds
$$

的卷积项带比例 $n/(n+m)\le1$，所以 $\|\ell_0\|_X\le\|D_0-1\|_X J_0$，而在开盘内 $\exp(\ell_0)=D_0$。令

$$
V_*=U\,\exp(-\ell_0/2)\,(1+D_0^{-1}D_\perp)^{-1/2},
$$

最后一因子为二项级数。该式在完整闭圆盘和角带的代数内有意义，且 $\det V_*=1$。对实参数与实角，$D$ 是实四元数的平方模而且处处非零，沿 $x=0$ 延拓的平方根取正，故 $V_*\in SU(2)$。

去迹后用 $V_*$ 换框，得到常数 $A_0$、初始剩余 $P_*$ 和参数方向 $Q_*$，满足

$$
A(P_*)=-\operatorname{tl}(U^{-1}\mathcal E),\qquad A(Q_*)=U^{-1}A(Q)U,\qquad
(Q_*)_D=1+\mathcal N/D.
$$

确切地，把 $U$ 换成 $V_*$ 只在初始换框后增加标量项 $(L\log D)\mathbf1/2$。Jacobi 公式给 $L\log D=\operatorname{tr}(U^{-1}\mathcal E)$。因此剩余是前式的去迹部分。

用 $u_*=d+r+t$，可取 $p=2(W+u_*)JE_*$ 界 $\|P_*\|$。另一可核对的界为
$2J\|w\mathbf e-e_0u+u\times\mathbf e\|$。用
$B_0=(1+q)(1+2Ju_*(W+u_*))$ 界 $\|Q_*\|$，或用有限有符号卷积给出更紧的 $B_0=J\|\mathcal Q\|$，其中

$$
\mathcal Q=DQ+2(wu\times Q+u\times(u\times Q)).
$$

若保留了分子多项式，可把 $A_D$ 乘入后再按次数和角模合并，先发生消去再取绝对值。对任意有限标量或向量分子 $F$，若 $\eta_D+\|A_D\|_X E_\perp<1$，有

$$
\|D^{-1}F\|\le\frac{\|A_D F\|}{1-\eta_D-\|A_D\|_X E_\perp}.
$$

这是直接求逆 $A_DD$ 的几何级数，适用于 $\mathcal Q$ 与 $P_*$ 的有符号分子。若额外保留了 $D_\perp$ 的系数，还可把分母中的 $\|A_D\|_X E_\perp$ 改成 $\|A_DD_\perp\|$。

然后 $g=\langle(Q_*)_D\rangle=H/D_0+\xi$，其中

$$
\xi=-\langle\mathcal N D_\perp/(D_0D)\rangle,\qquad
\|\xi\|_X\le \Xi=J_0 J E_\perp N_1 .
$$

若能计算 $C_{\mathcal N D}\ge\|\langle\mathcal N D_\perp\rangle\|_X$，还可使用
$\Xi=J_0^2(C_{\mathcal N D}+J N_1 E_\perp^2)$，这是由 $D^{-1}=D_0^{-1}-D_0^{-1}D_\perp D^{-1}$ 再代入一次得到的。$K\Xi<1$ 给出

$$
\|g^{-1}\|_X\le K_g:=\frac{K}{1-K\Xi}.
$$

也可直接预乘 $B$。写 $R_B=D_0-HB$，取 $r_B$ 上界 $\|D_0^{-1}R_B\|_X$，例如 $\|A_D R_B\|_X/(1-\eta_D)$。由 $Bg=1-D_0^{-1}R_B+B\xi$，若 $r_B+\|B\|_X\Xi<1$，得
$$
\|g^{-1}\|_X\le\frac{\|B\|_X}{1-r_B-\|B\|_X\Xi}.
$$
这样允许 $g$ 在某些复参数上远离 $1$。后续迭代需要的是 $K_g$ 的上界。

## 3　单指数收敛的可核对预算

取 $e^\rho=11/10$，每步损失 $s_n=2^{-n}/32$，极限带宽 $\rho-1/16>0$。横向和轴向逆分别满足

$$
|k\cdot\Omega\pm1/2|^{-1}\le2+4\sqrt2|k|_1,\qquad
|k\cdot\Omega|^{-1}\le\sqrt2|k|_1\quad(k\ne0).
$$

首式来自非零整数 $(2k_1\pm1)^2-8k_2^2$，第二式来自非零整数 $k_1^2-2k_2^2$。角带损失乘 $e^{-s_n|k|_1}$，由 $\sup_{\ell\ge0}\ell e^{-s_n\ell}=1/(e s_n)$ 可取 $L_n=70\cdot2^n$。若改用更窄的输入带以减小高频残差权重，取任一有理 $s_0>0$ 使 $2s_0<\rho$，并采用 $L_0\ge2+(4\cdot99/70)/((27/10)s_0)$ 与 $L_n=L_0 2^n$ 即可。

任选有理 $z>0$。检查

$$
\begin{aligned}
&K_g z<1,\qquad A=K_g/(1-K_gz),\qquad B=B_0+z,\qquad M_*=1+BA,\\
&\mathcal G=2M_*L_0p<1,\qquad
\frac{B_0\mathcal G}{1-\mathcal G}\le z,\qquad
\lambda=\frac{M_*^2 L_0p}{2(1-\mathcal G)}\le\frac14 .
\end{aligned}
$$

为证此预算，记迭代的 $P_n,Q_n$ 满足 $\|P_n\|\le p_n$、$\|Q_n-Q_*\|\le z$。后一条件使轴向平均逆范数至多 $A$。取

$$
\zeta_n=-\frac{\langle(P_n)_D\rangle}{\langle(Q_n)_D\rangle},\qquad
X_n=P_n+\zeta_nQ_n,\qquad
Lg_n-\delta e\times g_n=X_n,\quad \langle(g_n)_D\rangle=0.
$$

于是 $\|\zeta_n\|_X\le A p_n$，$\|X_n\|\le M_* p_n$，$G_n:=\|g_n\|\le M_*L_n p_n$。以 $\exp A(g_n)$ 换框，交换子积分给 $\|P_{n+1}\|\le e^{G_n}G_n \|X_n\|/2$，而 $Q_n$ 的共轭给 $\|Q_{n+1}-Q_*\|\le B_0(\exp(\sum_{j\le n}G_j)-1)$。第一个积分的权为 $\int_0^1 t\,dt=1/2$，来自合并 $LS$ 与 $[A_0,S]$ 后对共轭参数积分分部，其中 $S=A(g_n)$。

归纳取 $p_0=p$，$L_n p_n\le2^{-n}L_0p$。此时 $\sum_{j\le n}G_j\le\mathcal G$，后验预算保持 $Q$ 的管内条件，且 $p_{n+1}\le\lambda 2^{-n}p_n\le\lambda p_n$，给出下一步的归纳界。结果是

$$
\kappa=k_*+\sum_{n\ge0}\zeta_n,\qquad
\|\kappa-k_*\|_X\le T:=\frac{A p}{1-\lambda}.
$$

矩阵指数乘积及其逆在最终带的代数收敛。最终矩阵 $V=V_*\prod_{n\ge0}\exp A(g_n)$ 的方向导数在任何更窄正带收敛，故得到目标方程。更直接地，有限步的方程误差含 $P_n$ 与 $(\kappa-k_*-\sum_{j<n}\zeta_j)Q_n$，两者都趋零。实参数时各生成元实，指数酉，且
$\sup_\theta\|V-V_*\|_{\rm op}\le\sum_nG_n/2\le\mathcal G/2$。

## 4　低阶残差、唯一解析支与 Cauchy 界

实结构与 $x\mapsto-x$ 联合 $iS_D$ 共轭的对称性都被规范行列式、轴向零平均求逆和单指数更新保持。于是 $\kappa$ 与每个 $\zeta_n$ 为偶函数。由于 $U(0)=\mathbf1$、$k_*(0)=0$、$P(0)=0$，故 $\mathcal E(0)=0$，每步 $\zeta_n(0)=0$，$V(0)=\mathbf1$。$\mathcal E$ 的非零低阶系数会进入修正，整体误差只直接得到上节的 $T$。把它按 $|x|^{N+1}$ 或 $|x|^{N+2}$ 缩放要求低阶逐项精确消失。

精确解的 $\kappa_2$ 仍然可以精确获得。零点附近，右乘常角矩阵

$$
\frac{\langle w_V\rangle\mathbf1-i\langle(u_V)_D\rangle S_D}
{\langle w_V\rangle^2+\langle(u_V)_D\rangle^2}
$$

使 $V$ 的标量平均与轴向平均分别为 $1,0$。它与 $A_0$ 交换，因而不改变 $\kappa$。比较参数幂级数时，轴向平均决定该阶 $\kappa_n$，同阶其他规范分量由无移位或移位方程唯一决定。具体地，$\kappa_n$ 在该阶方程只贡献 $\kappa_n e/2$ 于向量方程，标量平均的相容性来自精确解的存在。由此正规化的形式解逐阶唯一，两个不同证书得到的解析 $\kappa$ 在交叠处相同。以 $g_1=\sqrt2 f$，一阶横向解满足

$$
\widehat u_{I,1}(k)=\frac{\delta\,\widehat g_1(k)}{2(\delta^2-(k\cdot\Omega)^2)},\qquad
\kappa_2=\langle g_1 u_{I,1}\rangle
=\frac1{16}\left[\frac1{1/4-(1+\sqrt2)^2}+\frac1{1/4-(1-\sqrt2)^2}\right]
=\frac{11}{14}.
$$

令 $b=x^2$，写 $\mathcal D(b)=\kappa(x)$、$F(b)=k_*(x)$。若 $e_2=11/14-F'(0)$，定义 $R(b)=\mathcal D(b)-F(b)-e_2 b$。在已验收半径 $X$ 上，$S=X^2$，有

$$
\|R\|_S\le T-|e_2|S,\qquad
|R(b)|\le(T-|e_2|S)(|b|/S)^2.
$$

第一式是把绝对系数范数中精确的 $b$ 系数移除，第二式用剩余项至少从 $b^2$ 开始。若取精确的 $F'(0)=11/14$，则 $e_2=0$。较大的圆盘 $|x|\le Y$ 经单独复算闭合后，令 $Z=Y^2>S$、$T_{\rm anc}=T_Y-|e_2| Z$。Cauchy 的加权系数估计给出

$$
\|R'\|_S\le\frac{T_{\rm anc}}{Z-S},\qquad
\|(R/b)'\|_S\le\frac{T_{\rm anc}}{Z(Z-S)}.
$$

例如 $\ell(S/Z)^{\ell-1}\le (1-S/Z)^{-1}$，故第一个界可以直接从级数得出，第二个界先除以 $b$。若验证 $\|\mathcal D'-11/14\|_S<11/14$，沿复圆盘内线段积分即有双 Lipschitz 单射。记 $E_S=\sum_{\ell\ge2}|F_\ell|S^\ell+(T-|e_2|S)$。在 $|z|<(11/14)S-E_S$ 上，映射 $b\mapsto[z-(\mathcal D(b)-(11/14)b)]/(11/14)$ 把闭盘送入其内部且是压缩映射，因而给出解析反函数。也可仅检查 $\|F\|_S+T<1/2$ 保证实质量正，以及

$$
\sum_{\ell\ge2}|F_\ell|S^{\ell-1}+(T-|e_2|S)/S<11/14
$$

保证 $x\ne0$ 时 $\kappa(x)>0$。对较大半径必须重算一元逆的有限乘积残差。已认证的逆范数是无穷级数范数，不可直接按多项式次数放大。

## 5　实参数下的长期分离，独立验收

取实 $x$，$B(x)=\langle w-q_Ru_I\rangle$，这是实偶多项式。记 $\theta(t)=\theta_0+t\Omega$，$v(t)=e^{t A_0}v_0$ 且 $\|v_0\|=1$，$y(t)$ 是同一扰动、不同 $\kappa'$ 的任一单位解。令

$$
z(t)=V(\theta(t))iS_D v(t),\qquad
W_t=(Q(\theta(t))\cdot S)V(\theta(t))S_D v(t).
$$

反厄米性给 $\frac{d}{dt}\langle z,y\rangle=(\kappa'-\kappa)\langle W_t,y\rangle/2$，故长度 $\tau$ 的时间平均 $|[\langle W_t,y\rangle]_\tau|\le4/(|\kappa'-\kappa|\tau)$。由幺正性和 $Q\cdot Q=1+q_R^2$，$[\|W_t\|^2]_\tau\to1+2x^2$。Pauli 乘法还给

$$
\operatorname{Re}\langle v,(Q\cdot S)V_*S_Dv\rangle=(w-q_Ru_I)/\sqrt D .
$$

此处矩阵的非标量部分是实四元数的斜自伴部分，因而实内积不依赖单位向量。实角平均等于沿轨道的时间平均，因为三角多项式逐模平均，连续函数再由一致逼近传递。可在不要求分子逐点为正的情况下用已验证的 $D$ 角振幅收紧该平均。令 $d_{\min}>0$ 是 $D_0$ 和 $D$ 在所考察实区间的公共点值下界。可取 $1/J_0-E_\perp$，或用实多项式下界 $D_0\ge d_0^{\rm re}$ 再减 $E_{\perp,0}\ge\|D_\perp\|_{X,0}$。令 $M_{\rm re}\ge\|w-q_Ru_I\|_{X,0}$，则

$$
\liminf_{\tau\to\infty}[\operatorname{Re}\langle v,W_t\rangle]_\tau
\ \ge\ C(x):=\frac{B(x)}{\sqrt{D_0(x)}}
-\frac{M_{\rm re}E_{\perp,0}}{2d_{\min}^{3/2}}
-\frac{\mathcal G}{2}\sqrt{1+2x^2}.
$$

第二项用实函数 $D^{-1/2}$ 的导数上界。第三项用 Cauchy–Schwarz，把 $\|Q\cdot S\|$ 的均方根 $\sqrt{1+2x^2}$ 作为误差因子。若需要更紧的界，可将分母展开到一次，对有符号均值 $\langle (w-q_Ru_I)D_\perp\rangle$ 作一元系数外包，二阶余量由 $\frac38 d_{\min}^{-5/2}M_{\rm re}E_{\perp,0}^2$ 界定。

只要某个固定 $x$ 有 $C(x)>0$，取 $\alpha=C(x)/(1+2x^2)$。用 $\langle v-\alpha W_t,y\rangle$ 的 Cauchy–Schwarz 及上面的消失平均，

$$
\liminf_{\tau\to\infty}[\|v-y\|^2]_\tau
\ \ge\ 2-2\sqrt{1-C(x)^2/(1+2x^2)}.
$$

若要把这一步变为有理判据，选择 $0<\beta<1$，使 $C(x)\ge\beta\sqrt{1+2x^2}$。可先把前两种误差的最坏组合折入有理 $\beta_+>\beta$，再在 $b\in[0,X^2]$ 逐段检验

$$
B(b)\ge0,\qquad B(b)^2-\beta_+^2 D_0(b)(1+2b)\ge0.
$$

这里 $B(b),D_0(b)$ 表示偶参数多项式改用 $b$。区间上用有理 Bernstein 系数或幂级数包络即可。由于 $\sqrt{1+2b}\ge1$，可取 $\beta_+-\beta\ge M_{\rm re}E_{\perp,0}/(2d_{\min}^{3/2})+\mathcal G/2$。对给定跟踪阈值 $0<\eta<\sqrt2$，只要 $\beta^2>\eta^2-\eta^4/4$，便排除另一质量的全时间误差至多 $\eta$。这项结论只在实参数、指定的自由频隙和以上已验证的阈值下成立。扩大复解析半径与取得特定实跟踪距离是两项独立检查。
