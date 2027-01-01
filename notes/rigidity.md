# 质量选择的刚性与遗漏量的下界

指定目标频隙时，能否用别的质量得到同样贴近原坐标的共轭？若允许目标频隙随质量变化，可用质量的补集有多大？第一个问题用轨道内积回答，第二个问题用共振换框回答。

## 1　不同质量之间的长期分离

沿用[单指数法](single-exponential.md)的矩阵和符号。设 $V$ 已将某个 $\kappa$ 对应的原系统归约到 $A_0=A(-\delta e)$。令 $v(t)=\exp(tA_0)v_0$，$\|v_0\|=1$。对同一 $\varepsilon$，考虑任意 $\kappa'\ne\kappa$ 的任意单位解
$$
 y'=A(-\delta e+P_0+\kappa'Q_0)y.
$$
将每个物理状态除以其固定的 $\sqrt m$ 即得到这样的单位解。共同空间传播子及只依赖质量的标量相位已分别剥离。定义
$$
 z(t)=V(\theta_0+t\Omega)iS_Dv(t),\quad
 w(t)=2A(Q_0(\theta_0+t\Omega))^*z(t),\quad
 \eta_*=\sup_{\theta\in\mathbb T^d}\|V-\mathbf1\|_{\rm op}
           +2\sqrt2|\varepsilon|\,\|f\|_\infty .
$$
由于 $iS_D$ 与 $A_0$ 交换，$z$ 是 $\kappa$ 系统的单位解。利用反厄米性可得
$$
 \frac{d}{dt}\langle z,y\rangle
       =\tfrac12(\kappa'-\kappa)\langle w,y\rangle,\qquad
 \|w-v\|\le\eta_* .
$$
后一个估计先用 $Q_0-e$ 的算子范数，再用 $(-iS_D)iS_D=\mathbf1$。积分得对每个 $T>0$
$$
\begin{gathered}
 \left|\frac1T\int_0^T\langle v(t),y(t)\rangle\,dt\right|
       \le \eta_*+\frac4{|\kappa'-\kappa|T},\\
 \frac1T\int_0^T\|v(t)-y(t)\|^2\,dt
       \ge 2-2\eta_*-\frac8{|\kappa'-\kappa|T}.
\end{gathered}
\tag{14}
$$
没有对待排除的共轭施加线性或可微性。只用了实际轨道可微。若另一个共轭把一条这样的自由轨道送到全时间距离至多 $\eta$ 的轨道，必有 $\eta^2\ge2-2\eta_*$。只要 $\eta^2<2-2\eta_*$，允许的质量就唯一。同一频隙的两套构造若都充分靠近恒等，所选的质量也必须相同。这个推论不声称换框唯一。

**双频推论**　由[定理 2](posterior.md) 的有理界，$|\varepsilon|\le1/10$ 时 $\eta_*<0.67$。取原参考质量 $1/(2\sqrt2)$，即 $\kappa'=0$。只要 $\varepsilon\ne0$ 就由 (8) 得 $\kappa'\ne\kappa$。因此所有单位轨道相对于任意指定频隙 $1/2$ 的单位自由轨道都满足
$$
 \liminf_{T\to\infty}\frac1T\int_0^T\|v(t)-y(t)\|^2\,dt>0.66.
$$
特别排除实角上状态误差一致不超过 $0.8$ 的同时间近恒等共轭。它也排除了只沿一条轨道作这样的全时间跟踪。小扰动时，保证能分辨的观测时长可达 $\varepsilon^{-2}$ 量级。短时间内很贴近与长期分离并不矛盾。改变目标频隙、改用远离恒等的坐标、改变时间的情形都不属此排除结论。

## 2　真实共振造成的缺口

现在质量 $m$ 在紧区间 $J=[m_-,m_+]\subset(0,\infty)$ 中变化。称 $m$ 在精度 $\eta$ 下可用，是指存在某个自由频隙，使归一化平衡壳上有一条实际轨道可全时间跟踪相应的单位平衡自由轨道，状态距离至多 $\eta$。自由运动是 $e^{-i\delta' t S_D/2}$，$\delta'$ 任意。全壳近恒等共轭当然给出这种跟踪。下界甚至允许自由轨道有任意轴向角度函数和标量相位，只须始终落在初值和它的 $S_D$ 像张成的复平面内。

设 $f$ 为实解析，$\Omega$ 满足定理 1 的无移位条件。若某个 $k$ 满足
$$
 g=k\cdot\Omega>0,\qquad m_0=g/\sqrt2\in\operatorname{int}J,\qquad
 A_k=|\widehat f(k)|>0 ,
$$
则对 $0\le\eta\le1/4$、充分小的非零 $\varepsilon$，不可用质量的长度至少为
$$
 2\min\left\{m_0-m_-,m_+-m_0,
 \frac{\sqrt2 m_- A_k |\varepsilon|}{2\eta+C_1|\varepsilon|}\right\} .
\tag{15}
$$
$C_1$ 仅依赖固定数据。对双频例可取 $k=(-1,1)$，$g=\sqrt2-1$，$A_k=1/4$，质量区间须确实跨过该共振。

**证明**　将单位实际解旋转为 $w(t)=e^{i(k\cdot\theta(t))S_D/2}y(t)$。沿实提升作此变换即可。令
$$
 s=2m\varepsilon,\quad \lambda=(g-\sqrt2m)/(2s),\quad
 F=f(\theta)[\cos(k\cdot\theta)S_R-\sin(k\cdot\theta)S_I],\quad
 G=F-\langle F\rangle .
$$
直接共轭 $S_R$ 得
$$
 w'=is(C+G)w,\qquad C=\lambda S_D+\langle F\rangle,\qquad
 C^2=(\lambda^2+A_k^2)\mathbf1 .
$$
平均矩阵为 $(\operatorname{Re}\widehat f(k))S_R+(\operatorname{Im}\widehat f(k))S_I$。零均值的 $G$ 有有界原函数 $LB=G$，由逐模除法和解析衰减即得。记 $\ell=\sqrt{\lambda^2+A_k^2}$，取
$T=\pi/(2|s|\ell)$。将 Duhamel 积分中的 $G$ 写作 $dB/dt$ 并分部积分，两端点贡献至多 $2\|B\|_\infty$，其余两项分别至多 $|s|T\ell\|B\|_\infty$ 和 $|s|T(\ell+\|G\|_\infty)\|B\|_\infty$。故
$$
 \|w(T)-e^{isCT}w(0)\|
 \le |s|\|B\|_\infty
 \left(2+\pi+\frac{\pi\|G\|_\infty}{2A_k}\right)
 \le C_1|\varepsilon|.
$$
可取 $C_1$ 为一加上括号乘 $2m_+\|B\|_\infty$。此界对 $\lambda$ 一致，$T$ 可以很长。

设有精度 $\eta$ 的跟踪，令 $v_*$ 是相同共振换框下的自由初值，$\mathcal P=\operatorname{span}_{\mathbb C}\{v_*,S_Dv_*\}$。平衡条件和 Pauli 乘法给出
$\langle F\rangle v_*\perp\mathcal P$ 且其范数为 $A_k$。换框后的自由轨道仍在 $\mathcal P$。又 $e^{isCT}=i\operatorname{sgn}(s)C/\ell$。用起点和终点两次跟踪界可得
$$
 \frac{A_k}{\sqrt{A_k^2+\lambda^2}}\le u,\qquad u=2\eta+C_1|\varepsilon|.
$$
取 $u<3/4$。当 $|\lambda|\le A_k/(2u)$ 时左端至少为 $2u/\sqrt{1+4u^2}>u$，矛盾。由 $\lambda$ 定义，这排除了 $|m-m_0|\le\sqrt2 m_- A_k|\varepsilon|/u$ 的区间。与 $J$ 相交即得 (15)。

## 3　量级比较的确切口径

令 $I_*=\sqrt2 J$。固定 $0<\eta\le1/4$ 时，定理 1 可取
$$
 \gamma=C E\max\{16R_*,\,32/(45\eta)\} .
$$
充分小扰动下满足条件，实际坐标距离至多为 $\eta$，遗漏长度 $O(|\varepsilon|/\eta)$。在有上述非零一阶共振的区间上，由 (15) 得同阶下界。更一般地，当 $\eta\to0$ 且 $|\varepsilon|/\eta\to0$ 时，遗漏量在正的固定倍数间与 $|\varepsilon|/\eta$ 同阶。例如要求 $\eta=\sqrt{|\varepsilon|}$，则遗漏长度为平方根量级。若定义可用集时不预设其可测性，以上上界按外测度、下界按内测度理解。反例针对指定的近恒等跟踪要求，未排除在共振区重选基底后出现的其他不变环面。

