# v40 原常数的独立预算核对

本文为 [矩阵换框](01-matrix-reduction.md) 的迭代输入作 Fourier Wiener 范数复核。矩阵换框本身可从原 $\mathrm{Wiener40.original}$ 所选的同一个链出发。下面也给出具有同样结论和常数的独立构造，取轴向原函数零平均。

沿用 $P_0,Q_0,\rho_n,E_n,g_n$。给定 $P_n,Q_n$，置

$$
\zeta_n=-\frac{\langle P_{n,D}\rangle}{\langle Q_{n,D}\rangle},
\qquad X_n=P_n+\zeta_nQ_n=(p,q,t),
$$

其中平均指 Fourier 零模。取 $a+ib$ 解 $(\partial_\Omega-i\delta)(a+ib)=q+it$，并取 $\partial_\Omega c=p$ 的零平均解。实部和虚部对应 $\partial_\Omega a=q-\delta b$，$\partial_\Omega b=t+\delta a$。损失带宽 $s=\rho_n-\rho_{n+1}$ 时，用

$$
(|k|_1+1)^6e^{-s|k|_1}\le720e^s/s^6,\qquad
|k|_1^6e^{-s|k|_1}\le720/s^6
$$

直接除 Fourier 分母，得到 $\|a\|_{\rho_{n+1}},\|b\|_{\rho_{n+1}},\|c\|_{\rho_{n+1}}\le L(s)\|X_n\|_{\rho_n}$。横向复输入用 $\|q+it\|\le2\|X_n\|$，轴向没有系数 2。

设 $C=(p-\delta)(\cos b-1)-q\sin b$。先拉回 $I$ 轴，$D,R,I$ 系数依次是 $p-\delta+C$、$(p-\delta)\sin b+q\cos b$、$t-\partial_\Omega b=-\delta a$。再绕 $R$ 轴并减去 $(\partial_\Omega a)S_R$。最后绕 $D$ 轴混合 $R,I$ 系数，再减 $(\partial_\Omega c)S_D$。直接整理得

$$
\begin{aligned}
p'&=(p-\delta)(\cos a-1)+C\cos a-\delta a\sin a,\\
r&=p\sin b-\delta(\sin b-b)+q(\cos b-1),\\
j&=\delta(\sin a-a)-p\sin a-C\sin a-\delta a(\cos a-1),\\
q'+it'&=e^{ic}(r+ij).
\end{aligned}
$$

用该行定义 $P_{n+1}$，而 $Q_{n+1}$ 只由 $U_n^{-1}Q_n U_n$ 更新，其中把实数行等同于 Pauli 矩阵线性组合。归纳目标为
$\|P_n\|_{\rho_n}\le E_n/16$，$\|Q_n-e_D\|_{\rho_n}\le1/2$。
于是 $\langle Q_{n,D}\rangle\ge1/2$ 且

$$
|\zeta_n|\le E_n/8,\qquad
\|X_n\|_{\rho_n}\le E_n/16+(E_n/8)(3/2)=E_n/4 .
$$

由 $L(s)\le2^{6n}L$，输入和生成角在 $\rho_{n+1}$ 上的共同界可取 $T_n=g_n/4\le1/2$。对于共同界 $T\le1/2$，幂级数给出
$\|\cos v-1\|,\|\sin v-v\|\le2T^2$，
$\|\sin v\|\le2T$，
$\|\cos v\|,\|e^{iv}\|\le2$。
于是 $\|C\|\le(3+2\delta)T^2$，式中的 $p',r,j$ 分别至多 $(7+8\delta)T^2,(3+2\delta)T^2,(5+5\delta)T^2$。乘上 $e^{ic}$ 后整行可用 $64(1+\delta)T_n^2$ 控制。利用小性条件，

$$
\|P_{n+1}\|_{\rho_{n+1}}
\le\frac{64(1+\delta)L^2E^2}{16\cdot16384^n}
\le E_{n+1}/16 .
$$

一次轴旋转作为行上的线性算子，与恒等的范数差至多 $3T_n$，三次总差至多 $(1+3T_n)^3-1\le30T_n$。乘上 $\|Q_n\|\le3/2$，可用 $128g_n$ 控制该轮增量。初始差 $\|Q_0-e_D\|_{\rho_0}\le E/(16\delta)\le1/8$，而 $\sum_{n\ge0}128g_n<1/4$ 由 $LE\le1/(8192\cdot64(1+\delta)L)$ 和 $L\ge1$ 得到。因此归纳闭合。

尾和 $\kappa_n=\sum_{j\ge n}\zeta_j$ 满足 $|\kappa_n|\le E_n/4$，且 $\|P_n+\kappa_nQ_n\|_{\rho_n}\le E_n$。初始 $\zeta_0=0$，故

$$
|\kappa_0|\le2\sum_{n\ge1}\|P_n\|_{\rho_n}
\le128(1+\delta)(LE)^2\sum_{j\ge0}16384^{-j}
\le256(1+\delta)(LE)^2 .
$$

取 $m=\mu(1-\kappa_0/\delta)\ge\mu/2$，则 $\sqrt2|m-\mu|=|\kappa_0|$，并且真实初始行与 $-\delta e_D+P_0+\kappa_0Q_0$ 精确相等。后每轮用 $\kappa_n=\zeta_n+\kappa_{n+1}$ 和矩阵更新，得到真实行 $-\delta e_D+P_n+\kappa_nQ_n$。这一步把所有生成角用在同一所选壳上。
