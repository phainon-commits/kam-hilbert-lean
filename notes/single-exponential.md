# 固定频隙的单指数法和物理质量族

本节的目标是同时保留原方程、固定目标频隙、控制可选质量。质量可随频隙变化。所有结论限于下述两通道结构。小性和测度是解析证明，独立于旧的三次旋转所用的标量预算。

## 1　归一化和结论

通道矩阵依次取
$$
S_D=\begin{pmatrix}0&1\\1&0\end{pmatrix},\qquad
S_R=\begin{pmatrix}1&0\\0&-1\end{pmatrix},\qquad
S_I=\begin{pmatrix}0&i\\-i&0\end{pmatrix}.
$$
记 $e=e_D$，$A(v)=i(v\cdot S)/2$，$L=\partial_\Omega$。它们作用于两个任意相同的复 Hilbert 空间副本。$[A(v),A(w)]=-A(v\times w)$。在平衡壳 $M=m,\ D=R=I=0$ 上，剥去共同传播子和标量相位后，原方程是
$$
\dot x=A(-\sqrt2 m e+4m\varepsilon f(\theta)e_R)x,\qquad \dot\theta=\Omega.
$$
内积对第二变量线性。这里 $M=\|x\|^2$，$D,R,I$ 是三个 $\langle x,S_jx\rangle$。平衡壳由任一通道酉变换保持。

设 $I_*=[a,b]\subset(0,\infty)$，$a<b$，$d\ge1$，$h>0$，实函数 $f$ 满足 $\|f\|_{2h}\le B$，其中
$$
\|p\|_\rho=\sum_{k\in\mathbb Z^d}e^{\rho |k|_1}|\widehat p(k)|_2 .
$$
对复向量取欧氏范数。令 $\sigma,\tau$ 为正整数，$\tau>d-1$。假设对 $k\ne0$ 有
$|k\cdot\Omega|\ge3\gamma_0 |k|_1^{-\sigma}$，$\gamma_0>0$。取 $0<\gamma\le1$，记
$$
F=\{\delta\in I_*:\ |k\cdot\Omega\pm\delta|\ge3\gamma(1+|k|_1)^{-\tau}
\quad\text{对全部 } k\in\mathbb Z^d\}.
$$
尤其需检查零模。令
$$
\begin{aligned}
s_*&=h/2,\quad R_*=2^{\max(\sigma,2\tau)},\\
C&=1+\frac{\sigma!}{3\gamma_0 s_*^\sigma}
+e^{s_*}\left(\frac{\tau!}{3s_*^\tau}+\frac{(2\tau)!}{9s_*^{2\tau}}\right),\\
E&=2\sqrt2(b+1)|\varepsilon| B,\qquad L_n=(C/\gamma)R_*^n .
\end{aligned}
$$

**定理 1**　若 $E\le a$ 且 $L_0E\le(16R_*)^{-1}$，则对 $\delta\in F$ 存在实数 $\kappa(\delta)$ 和角解析的 $V(\theta,\delta)\in SU(2)$，使
$$
m=\frac{\delta-\kappa(\delta)}{\sqrt2}>0,\qquad
L V=A(-\sqrt2 m e+4m\varepsilon f e_R)V-V A(-\delta e).
\tag{1}
$$
$V$ 在复带 $\rho=h$ 有绝对收敛的 Fourier 级数，实角上酉。$V$ 与 $\kappa$ 均为参数的 Lipschitz 函数。设 $\|\cdot\|^\gamma$ 表示上确界加 $\gamma$ 倍 Lipschitz 半范数，则
$$
\|\kappa\|^\gamma\le \frac32 L_0 E^2,\qquad
\operatorname{Lip}\kappa \le \frac32 C E^2/\gamma^2<1/2 .
\tag{2}
$$
在实角上 $\|V-\mathbf1\|_{\rm op}\le(32/45)L_0E$。这给出一个可指定的近恒等阈值，常数可通过增加 $\gamma/E$ 收紧。

若 $\Omega_j\ne0$，设
$$
C_{\rm res}=
\frac{12\cdot5^{d-1}\left(\lfloor2(b+3)/|\Omega_j|\rfloor+1\right)}
     {1-2^{d-1-\tau}} .
$$
只要 $C_{\rm res}\gamma<b-a$，$F$ 非空，$m:F\to m(F)$ 双 Lipschitz 且严格递增。物理质量的遗漏长度满足
$$
\left|[a,b]/\sqrt2\ \backslash\ m(F)\right|\le
\frac{(1+\operatorname{Lip}\kappa)C_{\rm res}\gamma+
2\|\kappa\|_\infty}{\sqrt2}.
\tag{3}
$$
对 $E>0$ 选 $\gamma=16R_* C E$，当 $\varepsilon$ 充分小时满足全部条件，得到 $O(|\varepsilon|)$。当 $E=0$ 可直接取 $\kappa=0,V=\mathbf1$，全部质量可用。固定正 $\gamma$ 时 (2) 为二阶界，随 $\varepsilon$ 缩小 $\gamma$ 时得到一致一阶界，两者口径不同。

## 2　每轮只付一次求逆代价

置 $A_0=A(-\delta e)$，
$$
P_0=2\sqrt2\,\delta\varepsilon f e_R,\qquad
Q_0=e-2\sqrt2\,\varepsilon f e_R .
$$
于是 $A_0+A(P_0+\kappa Q_0)$ 正好是 (1) 的原系数。变化质量时扰动振幅也跟着变。设某一步的形式是 $A_0+A(P+\xi Q)$，$\xi$ 是仍可选的标量。取
$$
\zeta=-\frac{\langle P_D\rangle}{\langle Q_D\rangle},\qquad
X=P+\zeta Q,\qquad
Lg-\delta e\times g=X,\qquad \langle g_D\rangle=0 .
\tag{4}
$$
尖括号在此指角平均。令 $S=A(g)$，$T=\exp S$，$\mathcal C_tY=e^{-tS}Ye^{tS}$。有 $LS-[A_0,S]=A(X)$。将 $\xi=\zeta+\xi'$ 代入，用新坐标 $x=T y$。对 $t$ 求导，所得两条恒等式是
$$
\mathcal C_1A_0-A_0=\int_0^1\mathcal C_t[A_0,S]\,dt,\qquad
T^{-1}LT=\int_0^1\mathcal C_t(LS)\,dt .
$$
第二式的 $LT$ 表示矩阵函数的方向导数。相减后常系数与导数的贡献正好等于 $-\int_0^1\mathcal C_t A(X)\,dt$。分部积分得精确更新
$$
A(P')=\int_0^1 t\,\mathcal C_t[A(X),S]\,dt,\qquad
A(Q')=\mathcal C_1 A(Q).
\tag{5}
$$
这样二阶项含一个 $X$ 和一个 $g$。单独估算常系数和导数会出现 $|\delta|\|g\|^2$，由此多付一次小除数。

在 Fourier 范数上再取 $\sup_{\delta\in F}+\gamma\operatorname{Lip}_F$，记 $\|\cdot\|_\rho^\gamma$。卷积和参数乘积法则保证标量乘法及叉积的范数均至多为因子范数之积。复叉积也有 $|v\times w|_2^2=|v|_2^2|w|_2^2-|\langle v,w\rangle|^2$。以 $\|g\|=G$ 表示变窄后带宽的范数。用交换子级数逐项估计 (5)，得到
$$
\|P'\|\le \tfrac12 e^G G\|X\|,\qquad
\|Q'\|\le e^G\|Q\|,\qquad
\|Q'-Q\|\le(e^G-1)\|Q\|.
\tag{6}
$$
相同公式适用于解析参数的加权绝对系数和，后面双频证书会使用这个版本。

## 3　含参数的求逆与归纳

第 $n$ 步从 $\rho_n=h+h2^{-n}$ 损失 $s_n=s_*2^{-n}$。沿 $e$ 取非零模除以 $ik\cdot\Omega$，轴向零模令零。横向以固定正交复基对角化实反对称矩阵，逆乘子是 $1/[i(k\cdot\Omega\pm\delta)]$。对不同的两点直接作分式差，横向 Lipschitz 系数至多为 $(1+|k|_1)^{2\tau}/(9\gamma^2)$，无需连接两点的区间非共振。以
$$
u^j e^{-s u}\le j!/s^j,\qquad
(1+u)^j e^{-s u}\le e^s j!/s^j
$$
估计各块，再用 $\gamma\le1$，得到 $\|g_n\|_{\rho_{n+1}}^\gamma\le L_n\|X_n\|_{\rho_n}^\gamma$。取共轭并反转 Fourier 指标后方程与零平均规范不变，唯一性保证实数据给出实生成元。

记 $p_n=\|P_n\|^\gamma_{\rho_n}$，$\eta_n=\|Q_n-e\|^\gamma_{\rho_n}$，$b_n=L_np_n$。初值 $p_0,\eta_0\le E$。投影 $\Pi P=\langle P_D\rangle e$ 及 $\mathbf1-\Pi$ 在这套范数中均为压缩。若 $\eta_n\le1/4$，则标量逆的几何级数及 (4) 给出
$$
\|\zeta_n\|^\gamma\le p_n/(1-\eta_n),\qquad
X_n=(\mathbf1-\Pi)P_n+\zeta_n(\mathbf1-\Pi)(Q_n-e).
$$
故 $\|X_n\|^\gamma_{\rho_n}\le4p_n/3$，$G_n\le4b_n/3$。只要 $b_n\le1/(16R_*)$，则 $G_n\le1/24$。由 $(8/9)e^{1/24}<1$ 和 (6) 可知
$$
p_{n+1}\le L_n p_n^2,\qquad b_{n+1}\le R_* b_n^2\le b_n/16,\qquad p_{n+1}\le p_n/32 .
$$
利用已经完成的步得到 $\sum_{j=0}^n G_j\le64 b_0/45\le2/45$，因而
$$
\eta_{n+1}\le(1+E)\exp\Big(\sum_{j=0}^nG_j\Big)-1<1/4
$$
（$E\le1/32$）。至此归纳闭合。首个轴向均值为零，$\zeta_0=0$，所以
$$
\|\kappa\|^\gamma=\left\|\sum_{n\ge1}\zeta_n\right\|^\gamma
 \le \frac43\frac{32}{31}p_1\le\frac32 L_0 E^2 .
$$
由小性条件和 $C\ge1$ 得 (2)，并且 $\|\kappa\|_\infty<a$，其中 $E=0$ 直接处理。

## 4　同一个真实系统的极限

只在起点选一次 $\kappa=\sum_n\zeta_n$。令 $V_N=T_0\cdots T_{N-1}$。经过 $N$ 次换框，真实剩余向量是
$$
P_N+\left(\sum_{j\ge N}\zeta_j\right)Q_N .
$$
这是 (5) 逐次代入所得的等式。两项都趋零。由于 $S_n$ 的矩阵 Wiener 范数至多为常数乘 $G_n$，乘积和逆乘积在带宽 $h$ 上收敛，带内逐角微分可由缩带得到。实角上的 $S_n$ 反厄米无迹，故 $T_n$ 酉且行列式为一。沿指数路径积分给出实角距离 $\|T_n-\mathbf1\|_{\rm op}\le |g_n|_2/2$。望远镜求和给出定理所述距离。有限步恒等式传极限给出 (1)。

特别地，对平衡壳的任意初态，有约化轨道
$$
x(t)=V(\theta_0+t\Omega)e^{tA_0}V(\theta_0)^{-1}x(0),\qquad t\in\mathbb R .
$$
全状态上的线性换框可作精确辛提升。采用 $\lambda=A_{\rm act}\,d\theta-\tfrac12\operatorname{Im}\langle x,dx\rangle$ 时取
$$
x=V y,\qquad A_{{\rm act},j}=B_j+\tfrac12\operatorname{Im}\langle y,V^*\partial_j V\,y\rangle .
$$
直接代入可得拉回一形式。平衡壳上的通道密度是 $(m/2)\mathbf1$，故作用量修正因无迹而消失。换框的辛性在全空间成立，(1) 给出的动力学化简限于所选壳。

## 5　共振条带与质量坐标

按 $2^l\le1+|k|_1<2^{l+1}$ 分层。条带相交于 $I_*$ 必有 $|k\cdot\Omega|\le b+3$。固定除 $k_j$ 外的分量，有至多 $\lfloor2(b+3)/|\Omega_j|\rfloor+1$ 种 $k_j$，其余分量的选择总数至多 $(5\cdot2^l)^{d-1}$。每个 $k$ 两个符号的总长度至多 $12\gamma 2^{-l\tau}$。求和即 $|I_*\setminus F|\le C_{\rm res}\gamma$。

令 $g=\sqrt2m$。由 (2)，$g$ 的割线斜率介于 $1-\operatorname{Lip}\kappa$ 与 $1+\operatorname{Lip}\kappa$。在 $F$ 的内部缺口上线性插值，在两端延拓常值 $\kappa$，得到整个 $I_*$ 上同样双 Lipschitz 的 $g$。遗漏包含于端点漂移区域和 $g(I_*\setminus F)$ 的并集，测度估计即 (3)。这一步控制的是物理质量的一维 Lebesgue 长度。

