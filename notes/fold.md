# 固定质量坐标的双频解析延拓

取 $\Omega=(1,\sqrt2)$、$L=\partial_\Omega$、$e=e_D$、$G=\sqrt2\cos\theta_1\cos\theta_2\,e_R$，沿用 $A(v)=iv\cdot S/2$ 和 $A_0=A(-e/2)$。记 $\alpha=11/14$。用参数 $u$ 固定漂移 $\kappa(u)=\alpha u^2$，求奇函数 $a(u)$ 和换框 $V$，使

$$
LV=(A_0+A(\kappa e+aG))V-VA_0 .
$$

下式给出真实扰动和物理质量。

$$
x(u)=\frac{a(u)}{1-2\alpha u^2},
\qquad
m(u)=\frac{1/2-\alpha u^2}{\sqrt2}.
$$

本章给出可复算的后验判据。160 阶证书在 $U=41/100$ 满足以下全部条件。[折点证明](critical.md)将这一参数圆盘传回物理扰动。$\exp(\rho)=11/10$，参数代数半径记为 $U>0$。在 $2\alpha U^2<1$ 时，复扰动映射在整个参数闭盘有意义且实质量正。

## 1　有符号平均和轴响应的逆

设有近似四元数多项式 $F=w\mathbf1+i v\cdot S$ 与近似奇多项式 $a_*$。假定 $F(0)=\mathbf1$，$w,v_D$ 偶，$v_R,v_I,a_*$ 奇，且实角、实参数上这些分量为实。验证器独立检查整个残差

$$
\mathcal E=LF-(A_0+A(\alpha u^2 e+a_*G))F+FA_0
=e_0\mathbf1+i\mathbf e\cdot S .
$$

所有涉及次数都要覆盖，近似低阶不假设为零。若 $F$ 次数为 $N_F$、$a_*$ 次数为 $N_a$，检查至 $\max(N_F+2,N_F+N_a)$。取参数和 Fourier 的联合绝对系数范数

$$
\|B\|=\sum_{n,k}|B_{n,k}|U^n e^{\rho |k|_1}.
$$

角平均为压缩投影。定向取整的四分量和可给向量范数上界。用 $W,d,r,t$ 界 $\|w\|,\|v_D\|,\|v_R\|,\|v_I\|$，令 $v_*=d+r+t$，$E_*$ 为四个残差分量范数上界之和。

令 $D=\det F=w^2+v\cdot v=D_0+D_\perp$，其中 $D_0=\langle D\rangle$，并设

$$
\mathcal N=2\sqrt2 f(v_Dv_R-wv_I),\qquad
H=\frac{\langle\mathcal N\rangle}{u}.
$$

前式的 $f$ 为 $\cos\theta_1\cos\theta_2$。$D_0$ 为偶且常数项为 1，$\mathcal N$ 奇，$H$ 是偶多项式。提取 $H$ 应当丢弃精确为零的常数项并把剩余次数降一。角均值必须按次数先求有符号卷积。对 $D_0$ 的每个平方项使用 $\widehat v(k)\widehat v(-k)$，而非无符号外包后再构造多项式。对于 $H$，使用 $f$ 的四个移位 $p$，将 $\widehat v_D(k)\widehat v_R(-k-p)-\widehat w(k)\widehat v_I(-k-p)$ 按次数求和。独立矩阵验证可核对 $\det F$ 及

$$
\mathcal N=\frac12\operatorname{tr}\bigl(S_D\,\operatorname{adj}(F)(G\cdot S)F\bigr).
$$

若 Fourier 存储采用 $(w,i d,i r,t)$ 的实整数四列且 $d,r$ 反演奇，$D_0$ 的两虚列配对公式带正号，各阶交叉项仍按符号累计。$H$ 的系数对应每个四移位贡献 $\frac{\sqrt2}{2}(\langle d,\operatorname{shift}(r)\rangle-\langle w,\operatorname{shift}(t)\rangle)$，其中该配对按参数次数卷积，先转回真实尺度再除以 $u$。这两处符号可以直接用上式的矩阵迹独立校验。

取 $E_\perp\ge\|D_\perp\|$ 与 $N_1\ge\|\mathcal N\|$。由

$$
LD=2(w e_0+v\cdot\mathbf e)
$$

可用残差控制 $E_\perp$。若 $D$ 的角支撑满足 $|k_i|\le M$，则取 $E_\perp=2M(1+99/70)(W\|e_0\|+d\|e_D\|+r\|e_R\|+t\|e_I\|)$ 已足够。也可直接验证 $D_\perp$ 的更紧绝对系数和。

取两个近似逆多项式 $A_D,A_H$ 并计算全乘积余项。若

$$
\|1-D_0A_D\|_U\le\eta_D<1,\qquad
\|1-HA_H\|_U\le\eta_H<1,
$$

则

$$
J_0=\frac{\|A_D\|_U}{1-\eta_D},\qquad
K=\frac{\|D_0A_H\|_U}{1-\eta_H}
$$

分别上界 $\|D_0^{-1}\|_U$ 与 $\|D_0/H\|_U$。$H$ 的常数项一般不是 1，近似逆按其经验证的非零常数项起步。若 $J_0E_\perp<1$，有 $\|D^{-1}\|\le J=J_0/(1-J_0E_\perp)$。利用 $\int_0^u D_0'/D_0$ 与二项式级数 $(1+D_0^{-1}D_\perp)^{-1/2}$ 可在同一代数取 $D^{-1/2}$ 的归一化分支。原函数的卷积比值为 $n/(n+m)\le1$，故不额外损失参数带。$F_*=FD^{-1/2}$ 在实角和实参数上酉，且 $F_*(0)=\mathbf1$。

以 $F_*$ 换框得 $P_*,Q_*$，其中

$$
A(P_*)=-\operatorname{tl}(F^{-1}\mathcal E),\qquad
A(Q_*)=F^{-1}A(G)F,\qquad
(Q_*)_D=\mathcal N/D .
$$

可取 $p=2(W+v_*)JE_*$ 与 $B_0=\|G\|(1+2Jv_*(W+v_*))$，其中 $\|G\|\le(99/70)(11/10)^2$。也可用有符号共轭分子取更紧的界。

令 $g_*=\langle(Q_*)_D\rangle$。用 $D=D_0+D_\perp$ 展开一项得

$$
g_* = uH/D_0+\xi,\qquad
\|\xi\|_U\le \Xi:=J_0 J E_\perp N_1 .
$$

$\xi$ 是奇函数。而每个在原点为零的 Wiener 级数 $Z$ 均有精确恒等式

$$
\|Z/u\|_U=\|Z\|_U/U .
$$

这一步精确保留了除法的代价，无需缩小参数半径。当 $K\Xi<U$ 时，再用几何级数得

$$
\left\|(g_*/u)^{-1}\right\|_U\le
\frac{K}{1-K\Xi/U},\qquad
g_0:=U/K-\Xi>0 .
$$

因此 $g_0\le U/\|(g_*/u)^{-1}\|_U$。可用更紧的有符号 $\langle\mathcal N D_\perp\rangle$ 改善 $\Xi$，但一律先取得未除 $u$ 的 $\Xi$ 再乘 $1/U$。

## 2　奇偶空间上的后验迭代

令 $\mathcal J(v_D,v_R,v_I)=(v_D,-v_R,-v_I)$。换框后有 $P_*(-u)=\mathcal J P_*(u)$、$Q_*(-u)=-\mathcal J Q_*(u)$，同时 $P_*(0)=0$、$Q_*(0)=G$。这由 $F(-u)=(iS_D)F(u)(iS_D)^{-1}$、$a_*$ 奇和 $G$ 横向直接得到。

如果某步有 $\|Q_n-Q_*\|\le z$，其中 $0<z<g_0$，则 $g_n=\langle(Q_n)_D\rangle$ 为奇。利用上节的精确除法范数，得到

$$
\left\|(g_n/u)^{-1}\right\|_U\le U/(g_0-z).
$$

$\langle(P_n)_D\rangle$ 偶且在零点为零，因此取

$$
\zeta_n=-\frac{\langle(P_n)_D\rangle/u}{g_n/u},
\qquad
\|\zeta_n\|_U\le p_n/(g_0-z)
$$

是合法的解析除法，所得 $\zeta_n$ 奇且在原点为零。直接对 $\langle(P_n)_D\rangle/g_n$ 使用 $g_n$ 的逆不存在，因为 $g_n(0)=0$。置 $X_n=P_n+\zeta_nQ_n$ 后，$X_n$ 有 $P_n$ 的奇偶性且在原点为零。轴向零均值的同调逆保留这两个性质，生成指数在原点为恒等。共轭更新继续保留 $P,Q$ 的两套奇偶性以及零点值，故归纳闭合。

角损取 $2^{-n}/32$。双频无移位和 $\pm1/2$ 移位小除数界给 $L_n=70\cdot2^n$，最终角带 $\rho-1/16>0$。设

$$
A=(g_0-z)^{-1},\qquad B=B_0+z,\qquad
M_*=1+BA,\qquad \mathcal H=2M_*L_0p,\qquad
\lambda=\frac{M_*^2L_0p}{2(1-\mathcal H)} .
$$

足够的有限验收条件为

$$
\mathcal H<1,\qquad B_0\mathcal H/(1-\mathcal H)\le z,
\qquad \lambda\le1/4 .
$$

为证之，用 $L_np_n\le2^{-n}L_0p$ 归纳。生成元范数 $\|G_n\|\le M_*L_np_n$，所以总和不超过 $\mathcal H$。交换子积分给
$p_{n+1}\le\frac12e^{\|G_n\|}\|G_n\|\|X_n\|\le\lambda 2^{-n}p_n$，而 $Q_n$ 的共轭给变化总量至多 $B_0\mathcal H/(1-\mathcal H)$。两项分别保持递减和轴向响应管。矩阵乘积、逆和参数修正收敛，极限方程由更窄角带的方向导数收敛传递。精确结果为

$$
a=a_*+\sum_{n\ge0}\zeta_n,\qquad
\|a-a_*\|_U\le T=\frac{A p}{1-\lambda}.
$$

极限 $V$ 在实角、实参数是 $SU(2)$，$V(0)=\mathbf1$，且 $g(u)=\langle(\operatorname{Ad}_{V^{-1}}G)_D\rangle$ 仍满足

$$
\left\|(g/u)^{-1}\right\|_U\le\frac{U}{g_0-z}.
$$

此处 $\operatorname{Ad}_{V^{-1}}Y$ 指与 $A$ 交换图上的三向量共轭。$g/u$ 在整片复盘非零，$g$ 本身在原点有一个单零点。

## 3　零点的两种方向与唯一解析支

精确变换靠近原点时可以右乘与 $A_0$ 交换的常角矩阵，把其四元数的标量和轴向均值规范为 $1,0$。常角矩阵是 $\langle w_V\rangle\mathbf1+i\langle (v_V)_D\rangle S_D$ 的逆，在原点是恒等，故局部可逆。这个比较规范无需仍为酉，也不改变 $a$ 或 $\kappa$。

规范后，向量递推和其轴向角平均为

$$
Lv-\tfrac12 e\times v
=\tfrac12\bigl(w(\alpha u^2e+aG)-(\alpha u^2e+aG)\times v\bigr),
\qquad
\alpha u^2=a(u)\,\langle\sqrt2 f\,v_I\rangle .
$$

设 $a_1=a'(0)$。一阶横向解为 $a_1$ 倍于 $a_1=1$ 的解，后者的 $I$ 分量记为 $v_{I,1}^{\rm lin}$。用两个移位逆可得

$$
\widehat v_{I,1}^{\rm lin}(k)=
\frac{(1/2)\,\widehat{\sqrt2 f}(k)}
{2(1/4-(k\cdot\Omega)^2)},\qquad
\langle\sqrt2f\,v_{I,1}^{\rm lin}\rangle
=\frac1{16}\left[\frac1{1/4-(1+\sqrt2)^2}+\frac1{1/4-(1-\sqrt2)^2}\right]
=\alpha.
$$

故轴方程的二阶系数给 $a_1^2=1$。$+1$ 对应从正 $x$ 方向出发，$-1$ 仅把参数方向或横向号换转。一个足够的有限分支判据是 $a_*'(0)-T/U>0$。若近似导数精确为 1，则 $T/U<2$ 已排除负向分支。

固定 $a_1$ 后，任一待定的奇数阶 $j\ge3$，系数 $a_j$ 在第 $j$ 阶方程只乘裸横向向量 $G$，因此 $v_{I,j}$ 中的 $a_j$ 部分是 $a_j v_{I,1}^{\rm lin}$。第 $j+1$ 阶轴均方程的 $a_j$ 系数正是 $2\alpha a_1$，其两部分分别来自 $a_jv_{I,1}$ 与 $a_1v_{I,j}$。该系数非零，所以 $a_j$ 被低阶数据唯一确定。随后各规范分量由非移位或移位同调逆唯一确定。标量平均的相容性来自真实解的存在。这证明每个所选方向在零点只有一个质量参数解析支。同方向两个成功证书在参数盘的交集给出同一 $a$，包括用于 Cauchy 的较大盘。

这个结论也把正方向的构造与旧的 $x$ 盘相接。因为 $x'(0)=1$，$x$ 在零点有局部解析逆。将新结果用 $x$ 表示，便满足旧方程、归一化原点和固定频隙，其正规化 Taylor 递推同阶由轴均唯一选定 $\kappa$，故在共同的零点邻域是同一支。若 $x(u)$ 已折返，零点的解析唯一性并不意味着整个实曲线对同一个 $x$ 只有一个质量。

## 4　用有限不等式定位折点

记 $d(u)=1-2\alpha u^2$，并按下式定义偶函数 $\mathcal F$。

$$
\mathcal F(u)=d(u)a'(u)+4\alpha u a(u),\qquad
x'(u)=\mathcal F(u)/d(u)^2,\qquad
\mathcal F'(u)=d(u)a''(u)+4\alpha a(u).
$$

用精确系数 $a_1=1$ 锚定有限多项式 $\bar a_*=a_*+(1-a_*'(0))u$。若在半径 $U$ 验得 $T$，则

$$
\|a-\bar a_*\|_U\le T_{\rm anc}:=T-U|1-a_*'(0)|.
$$

这只移除一个已知的低阶系数。修正余项从 $u^3$ 开始，未通过逐项无误差核对时不能写成 $O(u^{N+1})$。在 $0\le u\le R<U$，导数阶 $j=0,1,2$ 的可用误差包络为

$$
\epsilon_j=\frac{j!\,T_{\rm anc}}{(U-R)^j}.
$$

$j=0$ 也可再乘 $(R/U)^3$。对实区间 $d\in(0,1]$，$\mathcal F$ 和 $\mathcal F'$ 相对于由 $\bar a_*$ 构造的多项式误差分别至多 $\epsilon_1+4\alpha R\epsilon_0$ 与 $\epsilon_2+4\alpha\epsilon_0$。这使符号可以用准确的有理 Bernstein 系数或区间 Horner 余量验证。

也可以直接在实区间上检查一个简单折点。

**第一步**　选取 $0\le\ell<s_-<s_+<r\le R$。在 $[\ell,s_-]$ 证明 $\mathcal F>0$，在 $[s_+,r]$ 证明 $\mathcal F<0$。

**第二步**　在 $[s_-,s_+]$ 证明 $\mathcal F'<0$。则该区间恰有一个零点 $s_f$，满足 $x''(s_f)<0$，且 $x$ 在其两边分别严格升、降。

**第三步**　取任意 $s_0\in[s_-,s_+]$。若有理端点 $x_{\rm lo}<x_{\rm hi}$ 分别严格大于 $x(\ell),x(r)$ 的上界、严格小于 $x(s_0)$ 的下界，则每个 $x\in[x_{\rm lo},x_{\rm hi}]$ 恰有一个本左区间解和一个本右区间解。全曲线上是否还有其他原像须另验。

若要统一正的质量差下界，可在左、右分别选有间距的闭参数区间 $[\ell_1,r_1]$、$[\ell_2,r_2]$，其中 $r_1<\ell_2$，并重新检查两个扰动像覆盖同一需求区间。则漂移差至少为 $\alpha(\ell_2^2-r_1^2)$，物理质量差至少为该下界除以 $\sqrt2$。

对于复逆，不能由实区间单调直接推出。若在某个闭复子盘 $|u-u_c|\le r_c$ 上找到常数 $\beta\ne0$ 与 $\epsilon<|\beta|$ 使 $\sup|x'(u)-\beta|\le\epsilon$，沿线段即得该盘内的单射和双 Lipschitz 界，且像内部有解析逆。以 $x(u_c)$ 为中心、半径 $(|\beta|-\epsilon)r_c$ 的开盘含在像内，可由压缩映射得到。该导数条件可用分子 $\mathcal F_*-\beta d^2$ 的平移系数、$|d|\ge1-2\alpha(|u_c|+r_c)^2$ 和 Cauchy 误差复核。在确有简单折点的盘上，此全盘逆条件不能成立。

## 5　折后两个同频质量支的直接分离

记 $\mathcal C=\operatorname{Ad}_{V^{-1}}$，$g_a=\langle(\mathcal C G)_D\rangle=g$，$g_e=\langle(\mathcal C e)_D\rangle$。对精确方程微分、共轭回常系数并取轴向零模，$L$ 项和与 $A_0$ 的交换子都消失，得到

$$
\kappa' g_e+a' g_a=0 .
$$

在原物理参数中，固定真实扰动 $x$ 的质量方向是 $Q_{\rm phys}=e-2xG$。定义 $g_\kappa^{\rm phys}=\langle(\mathcal C Q_{\rm phys})_D\rangle$。由 $a=d x$、$\kappa'=2\alpha u$ 得到

$$
g_\kappa^{\rm phys}
=-\frac{d(u)}{2\alpha}\,\frac{g_a(u)}{u}\,x'(u)
=-\frac{\mathcal F(u)}{2\alpha d(u)}\frac{g_a(u)}{u}.
$$

该式延拓到零点。$g_a(u)/u$ 实轴不变号且在正向分支起点等于 $-2\alpha$，所以 $g_\kappa^{\rm phys}$ 与 $\mathcal F$ 在实轴同号并同时触零。这解释了为何新方向的逆可以越过旧响应退化处并描出质量曲线，而真实扰动的投影仍会折返。若某分支区间已有 $|\mathcal F|\ge F_{\min}>0$，则有完全有限的下界

$$
|g_\kappa^{\rm phys}|\ge\frac{(g_0-z)F_{\min}}{2\alpha U}.
$$

现对同一个实 $x$ 取两个不同的质量 $\kappa_1,\kappa_2$，分别来自两个互不相交的已验收参数区间。固定第一支的 $V_1$，令 $v(t)=e^{tA_0}v_0$ 且 $\|v_0\|=1$，令 $y_1(t)=V_1(\theta(t))v(t)$，令 $y_2$ 为第二支方程的任意单位实际解。写

$$
Z_t=V_1(\theta(t))\,iS_D v(t),\qquad
W_t=(Q_{\rm phys}(\theta(t))\cdot S)\,V_1(\theta(t)) S_D v(t).
$$

反厄米性给 $\frac d{dt}\langle Z_t,y_2(t)\rangle=(\kappa_2-\kappa_1)\langle W_t,y_2(t)\rangle/2$。所以 $\langle W_t,y_2(t)\rangle$ 的长度 $\tau$ 平均模至多 $4/(|\kappa_2-\kappa_1|\tau)$。另一方面，Pauli 乘法给

$$
\operatorname{Re}\langle W_t,y_1(t)\rangle
=(\operatorname{Ad}_{V_1^{-1}}Q_{\rm phys})_D(\theta(t)),\qquad
\|W_t\|^2=1+8x^2 f(\theta(t))^2 .
$$

这两个式子的时间平均分别趋于 $g_{\kappa,1}^{\rm phys}$ 和 $1+2x^2$，因为双频角流的每个非零 Fourier 模时间平均趋零。用 $y_1-y_2$ 的时间 Cauchy–Schwarz，得到

$$
\liminf_{\tau\to\infty}\frac1{\tau}\int_0^\tau\|y_1(t)-y_2(t)\|^2\,dt
\ \ge\ \frac{|g_{\kappa,1}^{\rm phys}|^2}{1+2x^2}.
$$

这条分离针对剥去公共空间传播和标量质量相位后的归一化实际解，与目标频隙相同。对固定 $x$ 的两支，它不要求第二支再给出任何换框。从上节的 $F_{\min}$ 可以给均方分离的统一正下界。恰在折点处不使用这个正下界，因为两支合并且 $g_\kappa^{\rm phys}$ 为零。
