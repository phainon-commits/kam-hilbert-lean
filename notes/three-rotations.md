# 固定外频的正测度物理质量族

三旋转证明沿用 v40 的一阶迭代。下述定理给出固定外频、共同扰动所对应的紧物理质量族，并在原物理参考区间内估计其补集。推导中的频隙参数只作为构造标签。

## 定理

设 $d\ge1$、$h>0$、$I=[a,b]\subset(0,\infty)$、$a<b$，固定实外频 $\Omega\in\mathbb R^d$。用 $\ell(k)=|k|_1$，取整数 $\sigma\ge6$ 并假设
$$
 |k\cdot\Omega|\ell(k)^\sigma\ge 3\gamma_0
 \qquad(0\ne k\in\mathbb Z^d),\qquad \gamma_0>0.
$$
令 $f:\mathbb T^d\to\mathbb R$ 具有 Fourier Wiener 范数 $\|f\|_{2h}\le B$，其中 $\|g\|_\rho=\sum_{k}|\widehat g(k)|e^{\rho\ell(k)}$。取整数 $\tau\ge6$ 且 $\tau>d-1$，例如 $\tau=\max(6,d)$。对 $0<\gamma\le1$，定义紧集
$$
 S_\gamma=\{\delta\in I:\ |k\cdot\Omega\pm\delta|(1+\ell(k))^\tau\ge3\gamma
       \ \text{对所有 }k\in\mathbb Z^d\text{ 和两号成立}\}.
$$
设 $\Omega_j\ne0$；令差长 $\Delta=b-a$，并定以下常数：
$$
 \begin{aligned}
 C_{\rm res}&=\frac{12\,5^{d-1}\bigl(\lfloor 2(b+3)/|\Omega_j|\rfloor+1\bigr)}
                         {1-2^{d-1-\tau}},\\
 s_*&=h/2,\quad H=b+2,\quad D_*=b+1,\quad J_*=2^{\max(\sigma,2\tau)},\quad N=2J_*^2,\\
 C&=1+\frac{\sigma!}{3\gamma_0s_*^\sigma}
       +2e^{s_*}\left(\frac{\tau!}{3s_*^\tau}
                            +\frac{(2\tau)!}{9s_*^{2\tau}}\right),\\
 \Lambda&=C/\gamma,\qquad E=16D_*(2\sqrt2\,|\varepsilon|B).
 \end{aligned}
$$
若
$$
 C_{\rm res}\gamma<\Delta,\qquad
 E\le2a,\qquad 64HN\Lambda^2 E\le1,
 \tag{1}
$$
则存在由确定性迭代得到的实函数 $\kappa$ 定义于 $S_\gamma$，满足
$$
 \|\kappa\|_\infty+\gamma\,\operatorname{Lip}(\kappa)
   \le 16H\Lambda^2 E^2 \le \frac{E}{4N},\qquad
 |\kappa| \le E/4 .
 \tag{2}
$$
物理质量 $m(\delta)=(\delta-\kappa(\delta))/\sqrt2$ 为正。在 $S_\gamma$ 上它严格递增，且
$$
 \frac{1-L_\kappa}{\sqrt2}|\delta-\delta'|
 \le |m(\delta)-m(\delta')|
 \le\frac{1+L_\kappa}{\sqrt2}|\delta-\delta'|,\qquad
 L_\kappa=\frac{16H\Lambda^2 E^2}{\gamma}\le\tfrac12 .
 \tag{3}
$$
记 $\mathcal M=m(S_\gamma)$ 及 $I_m=[a/\sqrt2,b/\sqrt2]$，则 $\mathcal M$ 紧，并有
$$
 |I_m\setminus\mathcal M|
 \le \frac{ (1+L_\kappa)C_{\rm res}\gamma
                       +32H\Lambda^2 E^2}{\sqrt2}.
 \tag{4}
$$

对每个 $m=m(\delta)$，取 $(x_0,x_1)$ 为两支复 Hilbert 向量，写
$$
 M=\|x_0\|^2+\|x_1\|^2,\quad
 D=2\operatorname{Re}\langle x_0,x_1\rangle,\quad
 R=\|x_0\|^2-\|x_1\|^2,\quad
 I_{\rm gr}=-2\operatorname{Im}\langle x_0,x_1\rangle .
$$
平衡壳为 $\Sigma_m=\{M=m,\ D=R=I_{\rm gr}=0\}$，在 Hilbert 空间维数至少二时非空。原有界约化能量是
$$
 H_{\varepsilon,0}=-\sqrt2 MD+\frac{2+\sqrt2}{2}D^2
                         +4\varepsilon f(\theta)MR .
$$
在该物理壳上，存在保持质量与平衡壳的无限变换，有限步均为精确辛拉回。设 $H_{\varepsilon,n}$ 为相应有界约化能量，则对所有壳上点
$$
 \|dH_{\varepsilon,n}+\delta\,dD\|
 \le E N^{-n}\left(\|dD\|+\|dR\|+\|dI_{\rm gr}\|\right).
 \tag{5}
$$
微分取外角及 Hilbert 状态的乘积空间。这里的能量从 $H_{\varepsilon,0}$ 直接拉回。正规形的 $\kappa$ 由选择 $m$ 实现。

若 $E>0$，设 $K=8C\sqrt{HN}$，取 $\gamma=K\sqrt E$。例如
$$
 E\le\min\left(2a,\ N\Delta/2,\ K^{-2},\
                      \frac{\Delta^2}{16C_{\rm res}^2K^2}\right)
 \tag{6}
$$
保证 (1)，并给出
$$
 |I_m\setminus\mathcal M|
 \le \frac{(3/2)C_{\rm res}K\sqrt E+E/(2N)}{\sqrt2}
 \le \frac{5\Delta}{8\sqrt2}.
 \tag{7}
$$
因此 $I_m\cap\mathcal M$ 的测度至少为 $3\Delta/(8\sqrt2)$，并在扰动趋零时以 $O(|\varepsilon|^{1/2})$ 的补测度充满 $I_m$。若 $E=0$，扰动恒为零，直接在 $I_m$ 全部质量取恒等变换。

取 $\sigma=\tau=6$ 时，原 v40 两个指数给出 $1\le d\le6$ 的测度结论。(1) 的小性条件严于该情形的 v40 逐点小性条件，因为 $E$ 一致控制初值、$\Lambda$ 包含差分损失，且此处 $N>8192$。$d=7$ 可保留 $\sigma=6$ 并提高移位指数。$d\ge8$ 时轴向指数 $6$ 的假设不可满足，需相应提高。具体地，将 $\{k\cdot\Omega:k\in\{0,\ldots,R\}^d\}$ 排序，相邻差在没有精确共振时有一个至多 $R\sum_j|\Omega_j|/((R+1)^d-1)$，对应差向量的长度至多 $dR$。这排除 $\sigma<d-1$。轴向假设在 $\sigma\ge d-1$ 时有实例。取 $\Omega=(1,\alpha,\ldots,\alpha^{d-1})$、$\alpha=2^{1/d}$，非零整系数多项式值的代数整数范数绝对值至少为 $1$，其余 $d-1$ 个共轭值各至多 $\alpha^{d-1}\ell(k)$。故可取 $3\gamma_0\le\alpha^{-(d-1)^2}$。取 $\sigma=\tau=\max(6,d)$ 因而给出适用于任意有限维的这一类假设。

## 1. 共振剔除与参数范数

每个排除窗由 $\delta=\mp k\cdot\Omega$ 居中，长度 $6\gamma(1+\ell(k))^{-\tau}$。若它触到 $I$，则 $|k\cdot\Omega|\le b+3$。在 $2^r\le 1+\ell(k)<2^{r+1}$ 层，其余 $d-1$ 个坐标的选择数至多 $(5\cdot2^r)^{d-1}$。固定这些坐标，$k_j$ 落于长度 $2(b+3)/|\Omega_j|$ 的区间，整数个数至多 $\lfloor2(b+3)/|\Omega_j|\rfloor+1$。两种符号的窗长按层求和得到
$$
 |I\setminus S_\gamma|\le C_{\rm res}\gamma .
 \tag{8}
$$
区间端点仅在确实违反非严格式时剔除，$k=0$ 也已计入。

以下参数函数只定义在 $S=S_\gamma$ 上。对标量函数族设
$$
 \|g\|_{\rho,\gamma}
 =\sup_{\delta\in S}\|g(\delta)\|_\rho+
  \gamma\!\!\sup_{\substack{\delta,\delta'\in S\\\delta\ne\delta'}}
       \frac{\|g(\delta)-g(\delta')\|_\rho}{|\delta-\delta'|}.
$$
单点集的第二项取零。向量范数逐分量取最大。由 Fourier 卷积与乘积差分公式，标量范数次乘；平均投影、逐参数取共轭与缩带都是压缩映射。常数函数同样服从该范数，且 $\|\delta\|_{\rho,\gamma}\le D_*$。该 Banach 代数的反演在距 $1$ 不超过 $1/2$ 时由 Neumann 级数给出，逆元范数至多 $2$。

## 2. 同调方程的差分损带

令 $\partial=\Omega\cdot\partial_\theta$。对 $X=(p,q,t)$ 且 $\langle p\rangle=0$，解实函数 $u,v,w$ 组成的方程
$$
 \partial u=q-\delta v,\qquad \partial v=t+\delta u,\qquad
 \partial w=p,\qquad \langle w\rangle=0 .
$$
唯一选取
$$
 \widehat{u+iv}(k)=\frac{\widehat{q+it}(k)}{i(k\cdot\Omega-\delta)},\qquad
 \widehat w(k)=\frac{\widehat p(k)}{ik\cdot\Omega}\ (k\ne0),\qquad
 \widehat w(0)=0 .
$$
实部和虚部的范数各至多复函数范数。若带宽缩去 $s\in(0,s_*]$，用
$$
 e^{-s\ell}(1+\ell)^r\le e^{s}r!s^{-r},\qquad
 e^{-s\ell}\ell^\sigma\le \sigma!s^{-\sigma}.
$$
横向乘子之差的关键估计为
$$
 \left|\frac1{k\cdot\Omega-\delta}
       -\frac1{k\cdot\Omega-\delta'}\right|
 \le \frac{(1+\ell(k))^{2\tau}}{9\gamma^2}|\delta-\delta'|.
$$
于是对 $z=q+it$，横向解在 $\rho-s$ 的参数范数界为
$$
 \frac{e^s}{\gamma}
 \left(\frac{\tau!}{3s^\tau}+\frac{(2\tau)!}{9s^{2\tau}}\right)
 \|z\|_{\rho,\gamma}.
$$
第一项同时覆盖 $z$ 的上确界及其参数差分，第二项来自乘子差分乘以参数权 $\gamma$。轴向乘子与 $\delta$ 无关，代价为 $\sigma!/(3\gamma_0s^\sigma)$。记
$\rho_n=h+h/2^n$，$s_n=\rho_n-\rho_{n+1}=s_*2^{-n}$，取 $\|z\|\le2\|X\|$，则本轮生成器在 $\rho_{n+1}$ 的向量参数范数至多
$$
 \Lambda J_*^n\|X\|_{\rho_n,\gamma}.
 \tag{9}
$$

## 3. 三旋转与二次估计

以下采用内积第一变量共轭线性，设
$S_D=\begin{pmatrix}0&1\\1&0\end{pmatrix}$，
$S_R=\begin{pmatrix}1&0\\0&-1\end{pmatrix}$，
$S_{I_{\rm gr}}=\begin{pmatrix}0&i\\-i&0\end{pmatrix}$。
于是 $J=\langle x,S_Jx\rangle$ 为相应的 Gram 观测量。给定实角函数 $\beta$，在一个固定的正质量 $m$ 上定义
$$
 y=e^{i\beta J/(2m)}\,e^{i\beta M S_J/(2m)}x,\qquad
 A_{\rm old}=A+\frac{MJ}{4m}d_\theta\beta .
 \tag{10}
$$
$M,J$ 都被保持，故逆映射用 $-\beta$。$A$ 为外角余切纤维坐标。在原始一形式 $\lambda=A\cdot d\theta-\tfrac12\operatorname{Im}\langle x,dx\rangle$ 下，(10) 的拉回满足
$$
 T_{J,\beta}^*\lambda-\lambda=-d\!\left(\frac{\beta MJ}{4m}\right).
$$
确实，状态一形式的变化为
$-\frac12[M\,d(\beta J/(2m))+J\,d(\beta M/(2m))]$，再加上外角作用量的一形式变化即可。故状态拉回需要在有界约化能量中减去 $(M/m)J\partial\beta$。两支共享的空间二次型以及质量项被 (10) 保持；若公共无界生成元在初态有 Hilbert 代表，$y$ 仍在初态两支的复线性张成空间中，公共项保持在定义域上具有相同的含义。

取一次步骤的复合
$T_{I_{\rm gr},v}\circ T_{R,u}\circ T_{D,w}$，按能量拉回的计算顺序先 $v$，再 $u$，再 $w$。Gram 向量由三次角为 $\beta M/m$ 的旋转改变。由于三个 Gram 分量在壳上为零，把旋转系数中的 $M/m$ 换成 $1$ 所产生的乘积在壳上值和联合一阶微分均为零。若输入能量已经以同样意义由 $(p-\delta,q,t)$ 描述，记
$$
 V=(p-\delta)(\cos v-1)-q\sin v .
$$
第一步的轴向系数为 $p-\delta+V$，其 $I_{\rm gr}$ 系数为 $t-\partial v=-\delta u$。第二步再减 $\partial u$ 的 $R$ 系数，第三步减 $\partial w=p$ 的 $D$ 系数。依矩阵直接展开得：
$$
 \begin{aligned}
 p'&=(p-\delta)(\cos u-1)+V\cos u-\delta u\sin u,\\
 r&=p\sin v-\delta(\sin v-v)+q(\cos v-1),\\
 i_*&=\delta(\sin u-u)-p\sin u-V\sin u-\delta u(\cos u-1),\\
 q'+it'&=e^{iw}(r+i i_*).
 \end{aligned}
 \tag{11}
$$
这里 $(p'-\delta,q',t')$ 为新的能量系数。若输入还含额外一阶系数 $cQ$，同一个变换对它只施加三次齐次旋转；作用量补偿与 $Q$ 无关。

设六个输入及生成系数在同一 $(\rho,\gamma)$ 范数中至多 $T\le1/2$。由绝对收敛的幂级数，对任一角函数 $\beta$：
$$
 \|\sin\beta\|\le2T,\quad
 \|\cos\beta-1\|,\ \|\sin\beta-\beta\|\le2T^2,\quad
 \|\cos\beta\|\le3/2,\quad \|e^{i\beta}\|\le2.
$$
因 $\|\delta\|\le D_*$，逐项代入得到
$\|V\|\le4HT^2$、$\|p'\|\le10HT^2$、
$\|r\|\le3HT^2$、$\|i_*\|\le7HT^2$。故取余量后
$$
 \|(p',q',t')\|_{\rho,\gamma}\le64HT^2 .
 \tag{12}
$$
进一步，旋转在赋范代数上的矩阵行和范数至多 $1+3T$，与单位阵之差至多 $3T$。三次旋转与单位阵之差至多
$(1+3T)^3-1\le30T$。若 $\|Q\|\le3/2$，预算可取
$$
 \|\mathcal R Q-Q\|_{\rho,\gamma}\le64T
 \tag{13}
$$
其中 $\mathcal R$ 为三次齐次旋转的合成。

## 4. 参数迭代与二次差分

初始 $\mu=\delta/\sqrt2$，取
$$
 P_0=(0,q_0,0),\qquad q_0=4\mu\varepsilon f=2\sqrt2\delta\varepsilon f,\qquad
 Q_0=(1,-q_0/\delta,0)=(1,-2\sqrt2\varepsilon f,0).
$$
此处 $Q_0$ 完全独立于 $\delta$，而 $P_0$ 使用 $\|\delta\|_{\rho_0,\gamma}\le D_*$。令 $e_D=(1,0,0)$，初始估计为
$\|P_0\|_{\rho_0,\gamma}\le E/16$，
$\|Q_0-e_D\|_{\rho_0,\gamma}\le E/16\le1/4$。

每一步先设
$$
 \zeta_n=-\frac{\langle P_{n,D}\rangle}{\langle Q_{n,D}\rangle},
 \qquad X_n=P_n+\zeta_n Q_n ,
$$
再对 $X_n$ 进行第 2 节求解，按 (11) 取 $P_{n+1}$，并令
$Q_{n+1}=\mathcal R_n Q_n$。这是每个 $\delta$ 用同一规则的确定性构造。置 $E_n=E/N^n$，证明
$$
 \|P_n\|_{\rho_n,\gamma}\le E_n/16,\qquad
 \|Q_n-e_D\|_{\rho_n,\gamma}\le1/2 .
 \tag{14}
$$
假定至本轮成立，则平均分母的逆元范数至多 $2$，故
$\|\zeta_n\|_\gamma\le E_n/8$ 及 $\|X_n\|_{\rho_n,\gamma}\le E_n/4$。
由 (9)，输入与生成系数在 $\rho_{n+1}$ 上可共同用
$$
 T_n=\frac{\Lambda E}{4}(2J_*)^{-n}\le\tfrac12
$$
控制。因而
$$
 64H T_n^2
 =4H\Lambda^2 E^2(2J_*)^{-2n}
 \le (E_{n+1}/16)2^{-n}\le E_{n+1}/16,
$$
第一步不等式用到 (1) 与 $N=2J_*^2$。
由 (13)，迄今偏离初始 $Q_0$ 的总变化至多
$64\sum_{j\le n}T_j\le32\Lambda E\le1/4$，也由 (1)。
每次比较都在递减带宽上，旧项缩带不用额外代价。这给出 (14)。

置 $\kappa=\sum_{n\ge0}\zeta_n$，由参数范数绝对收敛，$\|\kappa\|_\gamma\le E/4$。
因 $P_{0,D}=0$ 有 $\zeta_0=0$。对 $n\ge0$，由 (12) 和平均分母控制，
$\|\zeta_{n+1}\|_\gamma\le128HT_n^2$，从而
$$
 \|\kappa\|_\gamma\le16H\Lambda^2E^2.
$$
这同时给出 $|\kappa(\delta)-\kappa(\delta')|\le L_\kappa|\delta-\delta'|$。这里的二次界建立在同一个差分范数内，故无须从逐点偏移推出差分估计。(1) 还给出
$$
 L_\kappa\le \frac{E}{4N\gamma}
 \le \frac{\gamma}{256HN^2 C^2}\le\tfrac12.
$$
于是得到 (2)–(3)，且 $m(\delta)\ge a/(2\sqrt2)>0$。

## 5. 原能量与无限变换

原能量的一阶系数在 $\Sigma_m$ 上正是 $(-\sqrt2m,4m\varepsilon f,0)$。代入物理质量有精确系数等式
$$
 (-\sqrt2m,4m\varepsilon f,0)
      =(-\delta,0,0)+P_0+\kappa Q_0.
$$
一般地令 $\widehat P_n=P_n+(\sum_{j\ge n}\zeta_j)Q_n$。
输入拆成 $X_n+(\sum_{j\ge n+1}\zeta_j)Q_n$，按第 3 节，额外的尾项只被齐次旋转。因此对所有 $n$，实际拉回能量与 $(-\delta,0,0)+\widehat P_n$ 描述的线性 Gram 能量在壳上同值、同联合一阶微分。每一轮用的是同一个最终选出的 $m$，故对原 Hamilton 量无需施加参数项。由
$$
 \left\|\sum_{j\ge n}\zeta_j\right\|_\gamma\le E_n/4,\qquad
 \|\widehat P_n\|_{\rho_n,\gamma}\le E_n/16+(E_n/4)(3/2)<E_n
$$
即得 (5)。

为说明变换本身收敛，角函数在 $\rho_{n+1}\ge h$ 的范数至多 $T_n$。任一固定阶 $j$ 的实角导数可由
$\sup_{\ell\ge0}\ell^je^{-h\ell}<\infty$ 乘 $T_n$ 控制。在 $\|x\|\le R_*$ 上，(10) 和逆映射距恒等的联合 $C^2$ 范数由 $C(R_*,h,a,\Omega)T_n$ 控制。直接对 (10) 求导时，每个增量项都含至少一个 $\beta$ 或其导数，分母 $m$ 由 $a/(2\sqrt2)$ 控制。作用量分量为独立于原作用量的平移，且两支状态的合成范数保持，故这些界适用于所有后续组合。

具体而言，可用可和的 $\eta_n$ 控制每个合成轮与其逆的上述 $C^2$ 增量。前缀组合的一阶导数界为 $\prod_n(1+\eta_n)$。二阶导数界满足
$D_{n+1}\le (1+\eta_n)^2D_n + C_1\eta_n$，其中 $C_1$ 为统一一阶导数界，故一致有界。相邻前缀组合的 $C^1$ 差由这些统一界乘 $\eta_n$ 控制。逆组合按相反方向作同样估计，因此两边均有 $C^1$ 极限。合成等式及辛形式拉回等式可以传到极限。这里的正规化结论是平衡壳上的一阶微分极限 (5)。

## 6. 物理质量补测度

以 $\psi(\delta)=\sqrt2 m(\delta)=\delta-\kappa(\delta)$ 表示去掉固定比例的质量映射。将 $\kappa$ 在 $I\setminus S_\gamma$ 两端都属于 $S_\gamma$ 的每个开缺口上作仿射插值，在外侧缺口取最近端点值。所得 $\widetilde\kappa$ 保持上确界与 Lipschitz 界。对两个点若落在同一缺口，可直接用该缺口的斜率；否则分别经过中间段靠近两点的 $S_\gamma$ 端点，沿三段相加即得同一 Lipschitz 界。于是 $\widetilde\psi=\mathrm{id}-\widetilde\kappa$ 是 $I$ 到自身像区间的递增双 Lipschitz 同胚。
$$
 \begin{aligned}
 |I\setminus\psi(S_\gamma)|
 &\le |\widetilde\psi(I\setminus S_\gamma)|
                         +|I\setminus\widetilde\psi(I)|\\
 &\le (1+L_\kappa)|I\setminus S_\gamma|+2\|\kappa\|_\infty .
 \end{aligned}
$$
像集在区间之外的可能位移已经由端点误差处理。对真实物理质量缩放 $1/\sqrt2$，用 (2)、(8) 得 (4)。代入 (6) 给出 (7)。此处的插值仅用于测度估计，质量壳结论使用的是 $\mathcal M=m(S_\gamma)$。
