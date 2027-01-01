# 从平衡壳到非零 Gram 半径

## 1　原方程中的非线性扭转

取 $\mathcal H=\ell^2(\mathbb N;\mathbb C)$，内积对第二变量线性。两支向量排成列 $x=(x_0,x_1)^t$。外角 $\theta\in\mathbb T^d$ 的周期为 $2\pi$。采用第 40 版的
$$
 \lambda=A\,d\theta-\tfrac12\operatorname{Im}\langle x,dx\rangle,\qquad
 \iota_{X_H}d\lambda=dH .
$$
于是 $\dot\theta=\Omega,\ \dot A=\partial_\theta H,\ \dot x=i\nabla_{\mathbb R}H$，最后一式在定义域内理解。定义
$$
 S_1=\begin{pmatrix}0&1\\1&0\end{pmatrix},\
 S_2=\begin{pmatrix}1&0\\0&-1\end{pmatrix},\
 S_3=\begin{pmatrix}0&i\\-i&0\end{pmatrix},\quad
 s=(D,R,I)=(\langle x,S_a x\rangle)_{a=1}^3 .
$$
故 $D=2\Re\langle x_0,x_1\rangle,\ R=\|x_0\|^2-\|x_1\|^2,\ I=-2\Im\langle x_0,x_1\rangle$。把上一版的系数 $r$ 改记为 $c$。设
$$
 M=\|x\|^2,\quad \eta(m)=\sqrt2 m,\quad \beta=2+\sqrt2,\quad
 W(M)=\left(\frac{6+\sqrt2}{8}+\frac c4\right) M^2.
$$
先取共同空间生成元 $i\Lambda$，$\Lambda e_k=\lambda_k e_k$，谱为任意实列，允许无界。原件的自由生成元对应 $\lambda_k=-a_k$。研究
$$
\begin{gathered}
 H=-A\cdot\Omega+\tfrac12\sum_{j=0,1}\langle x_j,\Lambda x_j\rangle+F,\\
 F=W(M)-\tfrac{\sqrt2}{4}MD+\tfrac\beta8D^2+\varepsilon P(\theta,M,D,R,I).
\end{gathered}
 \tag{1}
$$
第 40 版给定的 $P=f(\theta)MR$ 是主例。下文也覆盖其他仅通过 Gram 矩阵依赖状态的解析 $P$，解析域条件见第 2 节。若 $x\notin D(\Lambda)^2$，结论针对温和流，不要求能量的无界项或整个 Hilbert 梯度在那里存在。

固定 $M=m>0$ 和 $r=|s|$。由于
$$
 \Gamma_{ab}=\langle x_b,x_a\rangle,\qquad
 \Gamma=(M\,1+D S_1+R S_2+I S_3)/2\ge0 ,
$$
有 $0\le r\le m$。平衡壳恰为 $r=0$。本节研究 $0<r\le m$。在 $|D|<r$ 上定义 $R+iI=\sqrt{r^2-D^2}\,e^{i\varphi}$。令 $F_s=\nabla_s F$。由 $[S_a,S_b]=2i\sum_c\epsilon_{abc}S_c$ 得
$$
 \dot x=i\Lambda x+Gx,\quad G=2i(F_M1+F_s\cdot S),\quad
 \dot\Gamma=[G,\Gamma],\qquad \dot s=-4F_s\times s . \tag{2}
$$
共同酉作用消去，$M,r$ 固定。在相互作用表象 $e^{-it\Lambda}x$ 中只剩下有界的通道方程，故强解、温和解都满足上述 Gram 方程。固定质量球上非线性场及其局部 Lipschitz 常数有界，解可向正负时间延拓。作用量由积分唯一确定。对强初值，混合两支和共同群都保持定义域。

直接用 $\dot D$ 与 $(R\dot I-I\dot R)/(r^2-D^2)$，得到
$$
 \dot\varphi=\partial_D\mathcal K,\quad \dot D=-\partial_\varphi\mathcal K,\quad
 \mathcal K=\eta(m)D-\tfrac\beta2 D^2+\varepsilon V(\theta,\varphi,D),\tag{3}
$$
其中 $V=-4P(\theta,m,D,\sqrt{r^2-D^2}\cos\varphi,\sqrt{r^2-D^2}\sin\varphi)$。负四倍来自原辛形式。特别地，原扰动给出 $\dot D=-4\varepsilon mf(\theta)I$，一般不为零。未扰动的扭转率 $\partial_D^2\mathcal K=-\beta$ 在全部开区间一致远离零。

## 2　定理与常数

固定 $m>0$，$d\ge1$。令 $|k|$ 为 $\ell^1$ 长度。设
$$
 |k\cdot\Omega|\ge\gamma_0 |k|^{-\sigma}\quad(0\ne k\in\mathbb Z^d),
 \qquad\gamma_0>0,\quad \tau\ge\sigma,\quad\tau>d ,
$$
其中 $\tau$ 取整数。原波形在 $|\Im\theta|_\infty<h$ 全纯有界实解析，$B=\sup|f|$。一般 $P$ 也假设在实点取实值，并满足以下条件。

**解析域条件。** $P$ 在真实质量球涉及的所有 Gram 数据附近实解析。规定 $0<\gamma\le\min(1,\gamma_0)$。对 $8\gamma\le r\le m$，$|D_0|\le r-8\gamma$，要求函数
$$
 (\theta,\alpha,u,v,z)\longmapsto V(\theta,\alpha+u,D_0-\gamma z/\beta+\gamma v)
 \tag{4}
$$
在 $|\Im(\theta,\alpha)|_\infty<h,\ |u|,|v|<4,\ |z|<2$ 全纯，模至多 $P_*$，同时 $F_M,F_s$ 及 $\partial_\theta P$ 在下述实环面的邻域解析。对原扰动可直接取 $P_*=8 m^2 e^{h+4} B$。事实上 $r\pm D$ 的实部均大于 $3\gamma$，可分别取主平方根。又 $|r^2-D^2|^{1/2}\le r+|D|\le2m$。因此对原例，常数不随距两极的距离发散。对一般 $P$，例如在 $|D|\le m,\ |R|,|I|\le 2me^{h+4}$ 和上述外角带上有界全纯，且对 $M=m$ 附近全纯，就有相应统一常数。

下面的常数只求明确与可复核。令 $n=d+1$，
$$
 \begin{gathered}
 b=2\tau+n+2,\quad K=6\cdot3^n(b-1)!,\quad a_0=\min(1,h)/16,\quad L_0=K a_0^{-b},\\
 C=1024\max(1,P_*),\quad J=65536 L_0^4/a_0,\quad W_*=2^{4b+1},\\
 B_*=\frac{1296L_0^2}{a_0}\frac{C|\varepsilon|}{\gamma^2}.
 \end{gathered}
$$

**定理 A。** 若
$$
 \frac{C|\varepsilon|}{\gamma^2}\le\frac{1}{2JW_*}, \tag{5}
$$
则以下断言对同一方程 (1) 同时成立。设 $8\gamma\le r\le m$，取
$$
 J_r=\eta(m)-\beta[-r+8\gamma,r-8\gamma],\qquad
 S_r=\{\nu\in J_r:\ |k\cdot\Omega+l\nu|\ge
 \gamma(|k|+|l|)^{-\tau},\ (k,l)\ne(0,0)\}.
$$
这里 $k\in\mathbb Z^d,\ l\in\mathbb Z$。每个 $\nu\in S_r$ 都有解析不变图
$$
 \varphi=\alpha+u(\theta,\alpha;\nu),\qquad
 D=D_0+\gamma v(\theta,\alpha;\nu),\qquad D_0=(\eta(m)-\nu)/\beta .\tag{6}
$$
图上的流是 $(\dot\theta,\dot\alpha)=(\Omega,\nu)$。$U=(u,v)$ 的带宽 $h/2$ 加权 Lipschitz 范数连同 $\partial_\alpha U$ 的相同范数之和至多 $B_*<1/16$。范数的定义见第 3 节。

对任意实 $(\theta,\varphi)$，这些图在真实 $D\in[-r,r]$ 中漏掉的长度至多
$$
\begin{gathered}
 C_{\rm gap}\gamma,\qquad
 C_{\rm gap}=17+(\beta^{-1}+1/15)C_{\rm res},\\
 C_{\rm res}=4\cdot5^d\sum_{j\ge0}(1+(j+1)\log2)\,2^{(d-\tau)j}.
\end{gathered}
\tag{7}
$$
当 $0<r<8\gamma$ 时，允许图族为空，区间长度本身就小于 $16\gamma$。当 $\varepsilon\ne0$ 足够小时取 $\gamma=\sqrt{2JW_* C|\varepsilon|}$，得到对全部 $r$ 一致的 $O(\sqrt{|\varepsilon|})$ 绝对补长度。零扰动可直接使用全部未扰动图，无须小除数。

每个图都能提升到原始的全时间 Hamilton 流。第 6 节给出可数空间相位和外角作用量的显式还原。第 7 节给出无穷维空间上指定概率的补集估计。第 8 节说明在本类旋转图中，平方根阶一般不能提高。

## 3　参数范数与两个反演

以下设 $S_r\ne\varnothing$，记 $z=(\theta,\alpha),\ L=\Omega\cdot\partial_\theta+\nu\partial_\alpha$。带宽 $s$ 的范数是
$$
 \|g\|_s=\sup_{\nu\in S_r,\,|\Im z|_\infty<s}|g(z;\nu)|+
 \gamma\sup_{\nu\ne\nu'\in S_r,\,|\Im z|_\infty<s}
 \frac{|g(z;\nu)-g(z;\nu')|}{|\nu-\nu'|}.
$$
单点集的第二项取零。向量取各分量范数的最大值，矩阵取各行分量范数之和的最大值。对多线性算子相应地对输入指标求和。标量代数满足乘积估计，平均 $\langle\cdot\rangle$ 是对全部实角按归一化 Lebesgue 测度积分，范数不增加。单个导数缩带 $a$ 损失至多 $a^{-1}$。

零平均 $g$ 的零平均解 $L^{-1}g$ 由非零 Fourier 模除以 $i(k\cdot\Omega+l\nu)$ 给出。若 $0<a\le\min(s,1)$ 且 $a<s$，则
$$
 \|L^{-1}g\|_{s-a}\le K a^{-b}\|g\|_s/\gamma. \tag{8}
$$
事实上，模长 $j=|k|+|l|$ 的乘子上界为 $j^\tau/\gamma$，乘子的差商上界为 $j^{2\tau+1}/\gamma^2$。加权范数代入后共至多 $2j^{2\tau+1}/\gamma$。Fourier 系数的上界与差商都有 $e^{-sj}$ 因子。每层至多 $(3j)^n$ 项，再用
$\sum_{j\ge1}j^{b-1}e^{-aj}\le e^a\int_0^\infty t^{b-1}e^{-at}\,dt\le3(b-1)!a^{-b}$
即可。该不等式逐段用 $[j,j+1]$ 比较。实函数的 Fourier 共轭对称性由这个反演保持，因而每轮实平均、除法和反演都给出实修正。

作尺度变换 $D=D_0+\gamma y$，把 (3) 去掉常数后除以 $\gamma$，得到
$$
 \mathscr H=\nu y-\tfrac12\beta\gamma y^2+
 (\varepsilon/\gamma)V(\theta,\varphi,D_0+\gamma y),\qquad
 X=(\mathscr H_y,-\mathscr H_\varphi).
$$
设 $K_U=(\alpha+u,v)$，用 $(\nu-\beta\gamma y,0)$ 表示 $X$ 的仿射部分。在 $\|U\|_s\le1,\ s\le h$ 时，余下部分及其对 $(\varphi,y)$ 的前两阶导数在 $K_U$ 上的范数均不超过 $C|\varepsilon|/\gamma$。

为核查该界，在 (4) 中对 $u,v,z$ 用半径 1 的 Cauchy 估计。至总阶 4，每项至多 $24P_*$。其中 $\gamma\partial_\nu$ 在冻结 $u,v$ 时正是 (4) 的 $\partial_z$。两参数间取 $D_0$ 和 $U$ 的线段插值，所有中间点仍有该解析余量。函数值加权差商合计至多 $24P_*(1+1+2)$，最后的 2 来自两个状态变量。二阶张量每行至多四项，已包含在 $C$ 内。这里没有假设好集本身含有任何线段。

## 4　自动约化与真实 Newton 迭代

记缺陷为 $E=X(\theta,K_U)-LK_U$，其中 $L\alpha=\nu$。写
$$
 p=1+u_\alpha,\quad q=v_\alpha,\quad
 N=\begin{pmatrix}p&0\\q&p^{-1}\end{pmatrix},\quad
 T=\mathscr H_{yy}(\theta,K_U)/p^2,\quad G_0=N^{-1}E .
$$
注意这里的 $p$ 是切向导数。若 $\|U\|_s+\|U_\alpha\|_s\le1/16$，则
$$
 \|N\|_s,\|N^{-1}\|_s\le3,\quad
 \|T/\gamma+\beta\|_s<1,\quad
 \|T/\gamma\|_s\le5,\quad \|\langle T/\gamma\rangle^{-1}\|\le1.
$$
确实 $\|p^{-1}\|\le16/15,\ \|p^{-2}-1\|\le31/225$，且 (5) 给出 $\|\mathscr H_{yy}/\gamma+\beta\|\le1/16$。最后取常数 $-\beta$ 周围的 Neumann 级数。

**第一处恒等式。** 即使 $E\ne0$ 也有 $\langle (G_0)_2\rangle=0$。事实上
$$
 pE_2-qE_1=-\partial_\alpha[\mathscr H(\theta,K_U)]
 -v_L-u_\alpha v_L+v_\alpha(\nu+u_L),\qquad u_L=Lu,\quad v_L=Lv .
$$
右端平均为零。乘积项用周期分部积分以及 $\partial_\alpha L=L\partial_\alpha$ 抵消。因而不需要另加一个原方程中没有的常数力。

**第二处恒等式。** 记 $B_X=D_{(\varphi,y)}X(\theta,K_U)$。直接相乘得到
$$
 N^{-1}(B_X N-LN)=
 \begin{pmatrix}0&T\\0&0\end{pmatrix}+\mathcal R,\qquad
 \mathcal R=
 \begin{pmatrix}
 E_{1,\alpha}/p&0\\pE_{2,\alpha}-qE_{1,\alpha}&-E_{1,\alpha}/p
 \end{pmatrix} . \tag{9}
$$
首列来自对缺陷逐项求 $\alpha$ 导数，右上角由 $N$ 的第二列给出。右下角由 $\operatorname{tr} B_X=0,\det N=1$ 得出。这一步将需要求逆的变系数系统变成两个标量方程，丢下的项明确含缺陷的导数。

置 $e=\|E\|_s/\gamma,\ L_a=K a^{-b}$，$0<3a<s,\ a\le1$。本轮取
$$
 \begin{aligned}
 w&=L^{-1}(G_0)_2,\qquad
 c_0=-\langle(G_0)_1+T w\rangle/\langle T\rangle,\\
 \xi_2&=w+c_0,\qquad
 \xi_1=L^{-1}((G_0)_1+T\xi_2),\qquad
 \Delta U=N\xi .
 \end{aligned} \tag{10}
$$
平均条件和 $c_0$ 分别保证两次反演存在。由 (8) 及 $\|G_0\|_s\le3\gamma e$，
$$
 \|w\|_{s-a}\le3L_a e,\quad
 \|c_0\|\le18L_a e,\quad
 \|\xi_2\|_{s-a}\le21L_a e,\quad
 \|\xi_1\|_{s-2a}\le108L_a^2e.
$$
故 $\|\Delta U\|_{s-2a}\le324 L_a^2e$。到 $s-3a$，它与 $\alpha$ 导数之和至多 $648 L_a^2 e/a$。

代入真实的 $X$，由 (9) 和 (10) 线性部分恰有
$E+B_X\Delta U-L\Delta U=N\mathcal R\,\xi$。
$\|\mathcal R\|_{s-a}\le3\gamma e/a$，故这部分至多 $972\gamma L_a^2e^2/a$。在 $U+t\Delta U$ 全部范数至多 1 时，Taylor 积分余项至多
$\gamma(324 L_a^2e)^2/2$，因为仿射项没有二阶导数且 (5) 下 $\|D^2X\|\le\gamma$。相加给出
$$
 \|E_{\rm new}\|_{s-3a}/\gamma\le65536 L_a^4 e^2/a . \tag{11}
$$

从 $U_0=0$ 开始，取 $a_j=2^{-j}a_0,\ s_0=h,\ s_{j+1}=s_j-3a_j$。记 $e_j=\|E_j\|_{s_j}/\gamma$。有 $e_0\le C|\varepsilon|/\gamma^2$。递推为
$$
 e_{j+1}\le J W_*^j e_j^2,\qquad e_j\le e_0(2W_*)^{-j}.
$$
第二式由 (5) 归纳。具体地，假设已知至第 $j$ 轮的缺陷界，则包括本轮在内的修正及 $\alpha$ 导数之和在各自较小带宽上以
$$
 \frac{648L_0^2}{a_0}\, e_0
 \sum_{i\ge0}\left(\frac{2^{2b+1}}{2W_*}\right)^i
 \le B_* < 1/16
$$
为上界。因此线段上的范数条件在应用 (11) 之前已经成立，归纳没有循环。$s_\infty=h-6a_0>h/2$，极限及各角导数在宽度 $h/2$ 上一致收敛。缺陷趋零给出 (6) 的精确运动方程。对实角有 $p>0$，又 $D$ 离边界至少 $(8-B_*)\gamma$，故为解析嵌入的整图。实解在紧图上永不离开坐标域。

## 5　从频率长度到原球面的长度

对 $l=0$，假设已保证全部不等式。$l\ne0$ 时单个窗口长至多 $2\gamma (|k|+|l|)^{-\tau}/|l|$。把 $|k|+|l|$ 分到 $[2^j,2^{j+1})$，$k$ 至多 $(5\cdot2^j)^d$ 种，两号的 $1/|l|$ 和至多 $2(1+(j+1)\log 2)$。故 $|J_r\setminus S_r|\le C_{\rm res}\gamma$。

固定 $(\theta,\varphi)$ 后，用实提升逆解 $\varphi=\alpha+u$。由 $|u_\alpha|\le B_*$，两频率的提升可按同一实 $\varphi$ 选择，且
$$
 |\alpha_\nu-\alpha_{\nu'}|\le
 \frac{B_*}{\gamma(1-B_*)}|\nu-\nu'|.
$$
代回 (6)，$D-D_0$ 的最大绝对值至多 $\gamma B_*$，其关于 $\nu$ 的 Lipschitz 常数至多 $B_*+B_*^2/(1-B_*)\le1/15$。因此 $D$ 严格递减，斜率绝对值在差商意义下介于 $1/\beta-1/15$ 和 $1/\beta+1/15$ 之间。

在 $S_r$ 的有界内部补隙中对位移 $D-D_0$ 线性插值，在两端沿用最近端值。延拓保持上述两界，可直接逐隙分段并用三角不等式验证。于是图族漏掉的长度至多 $16\gamma+2\gamma B_*+(\beta^{-1}+1/15)|J_r\setminus S_r|$。当 $S_r$ 为空，$2r=16\gamma+|J_r|/\beta$ 也给出 (7)。这一步在固定的物理角切片上估计，没有将参数集的测度照搬到状态空间。

对固定 $r$，球面面积元是 $r\,dD\,d\varphi$，因此在均匀球面下补比例至多 $\min(1,C_{\rm gap}\gamma/(2r))$。固定 $m,\gamma$ 后，允许的 $(r,\nu)$ 构成紧集。初始图及其所用的场在实角上随 $(r,\nu)$ 连续，并有统一的复带界。由实角积分得到逐个 Fourier 系数的连续性，再用统一的缩带尾界，得到初始数据在窄带上的连续性。每步的除法、平均和求导在所用的缩带后继承这项连续性，Newton 迭代的统一收敛将它传给极限图。并图因此是紧集的连续像，第 7 节的概率事件可测。

## 6　还原 Hilbert 状态和外角作用量

本节所有 $D,\varphi,s,F$ 沿 (6) 取值，$L$ 仍为 $\Omega\cdot\partial_\theta+\nu\partial_\alpha$。引入
$$
\begin{gathered}
 C_0=2^{-1/2}\begin{pmatrix}1&1\\1&-1\end{pmatrix},\qquad
 a=\sqrt{(r+D)/(2r)},\quad b_0=\sqrt{(r-D)/(2r)},\\
 T_0=C_0\begin{pmatrix}a&-b_0e^{-i\varphi}\\ b_0e^{i\varphi}&a\end{pmatrix}.
\end{gathered}
$$
这是全局周期的实解析酉框架。因 $C_0^* S_1 C_0=\operatorname{diag}(1,-1)$，$C_0^*S_2 C_0=S_1$，$C_0^*S_3 C_0=-S_3$，直接相乘有
$$
 \Gamma=T_0\Gamma_*T_0^*,\qquad \Gamma_*=\operatorname{diag}((m+r)/2,(m-r)/2).
$$
应用 (2) 及乘法法则，$[T_0^*G T_0-T_0^*L T_0,\Gamma_*]=0$。两个本征值不同，包括 $r=m$，因此该斜自伴 矩阵恰为 $\operatorname{diag}(i b_+,i b_-)$，$b_\pm$ 实解析。共轭转置在这里先按实角取值，再用共轭反射延拓。开区间内的紧图使各开方与相位都能延拓到某个正宽复带。

令 $\rho_\pm=\langle b_\pm\rangle$，解 $L\chi_\pm=b_\pm-\rho_\pm$，零平均。只需 (8) 的固定参数版本。记 $T=T_0\operatorname{diag}(e^{i\chi_+},e^{i\chi_-})$，则
$$
 LT=GT-T\operatorname{diag}(i\rho_+,i\rho_-).
$$
取任意一对正交向量 $z_+,z_-\in\mathcal H$，其范数平方依次为 $(m+r)/2,(m-r)/2$。令 $\vartheta_t=(\theta_0+t\Omega,\alpha_0+t\nu)$，有
$$
 x(t)=T(\vartheta_t)
 \begin{pmatrix}e^{i\rho_+ t} e^{it\Lambda}z_+\\
                 e^{i\rho_- t} e^{it\Lambda}z_-\end{pmatrix} . \tag{12}
$$
其 Gram 矩阵正好是指定的 $\Gamma$。因此 $G$ 使用的是此解实际产生的非线性系数。对强解可直接求导，对一般初值在相互作用表象求导。反过来，只要初始 Gram 数据落在图上，先解回 $\alpha_0$，再取 $z=T(\vartheta_0)^*x(0)$，便能得到同一条轨道。这里无须替换 $\Lambda$ 的定义域。

**作用量的零平均条件。** 设 $g_j=(\partial_{\theta_j}F)(\theta,m,s)$，偏导固定状态。由 (3)，$g_j=-\frac14(\partial_{\theta_j}\mathcal K)(\theta,\varphi,D)$。沿图有
$$
 (\partial_{\theta_j}\mathcal K)(\theta,\varphi,D)
 =\partial_{\theta_j}[\mathcal K(\theta,\varphi,D)]
 +(LD)\,\partial_{\theta_j}u-(\nu+Lu)\,\partial_{\theta_j}D .
$$
对全部角取平均，首项为零，另两项由周期分部积分抵消。因而 $L\mathcal A_j=g_j$ 有实解析零均值解。完整的外角作用量是
$$
 A(t)=A(0)+\mathcal A(\vartheta_t)-\mathcal A(\vartheta_0).
 \tag{13}
$$
只还原 (12) 而忽略此条件，会漏掉扩展 Hamilton 系统的一个方程。

**环面参数化。** 固定 $z_\pm$ 和常向量 $\bar A$，令 $J$ 是两行非零支撑的并。若两行有一个公共非零坐标，在每个 $k\in J$ 上同时乘 $e^{i\psi_k}$，再对第一行乘一个独立相位 $e^{i\xi}$，应用 $T(\theta,\alpha)$，并令 $A=\bar A+\mathcal A(\theta,\alpha)$。角速度为
$$
 \dot\theta=\Omega,\quad\dot\alpha=\nu,\quad
 \dot\xi=\rho_+-\rho_-,\quad\dot\psi_k=\lambda_k+\rho_- .
$$
若支撑不交，去掉 $\xi$，改用 $\dot\psi_k=\lambda_k+\rho_\pm$，正负按唯一非零行取。两种情形都保留 Gram 矩阵。反演时由外角和 Gram 矩阵求出 $\alpha$，再用 $T^*$。若有重叠，在某个固定的公共非零坐标取行比并除以原行比即读出 $e^{i\xi}$。所有其余相位由一个非零坐标读取。若 $r=m$，第二行恒为零，按不交支撑规则即可。

若 $J$ 有限，这给出实解析嵌入。上述逆运算局部光滑，因而微分单射。拉回的一形式中每个空间相位的系数是相应固定范数平方乘 $-1/2$，其余系数只依赖 $\theta,\alpha$，因为 $T^*dT$ 的贡献只用到 $\Gamma_*$。故拉回的二形式也只依赖这组底角。Hamilton 流保持二形式，底角有稠密平移轨道，故二形式系数为常数。它又是周期一形式的外微分，在每个坐标二环面上积分为零，所以恒为零。这证明有限支撑环面各向同性，不一概声称满维 Lagrange 性。

若 $J$ 可数无限，任意尾段的平方范数由对应 $\ell^2$ 尾和一致控制。由有限截断和紧性，所得映射是从积拓扑环面到 Hilbert 空间及外角、作用量组成的相空间的拓扑嵌入。它对每组有限相位连同底角实解析。完整环面上均为强解的条件是
$\sum_k\lambda_k^2(|z_{+,k}|^2+|z_{-,k}|^2)<\infty$。一般只有温和解。频率之间若存在非零有限整数关系，轨道会落在更小的闭集上。即便如此，整个嵌入环面仍不变。没有预设无穷维 Lebesgue 体积，也没有假定每条轨道在完整环面上稠密。

## 7　原 Hilbert 空间上明确的概率估计

固定 $m>0$。若质量球上的初态概率 $\mathbb P_m$ 在通道 $SU(2)$ 下不变，$\mathbb P_m(r=0)=0$，则对每个固定 $\theta,A$，未被以上环面覆盖的概率至多
$$
 \mathbb E_m\min\{1,C_{\rm gap}\gamma/(2r)\}.
 \tag{14}
$$
确实，用一个独立的 Haar 通道旋转作用于初态，不改变其分布。对固定初态，$s$ 在半径 $r$ 的球面上均匀旋转，结论来自 (7)。任何落在图上的初态都已经在第 6 节配出了环面，包括任意初始作用量。

**全支撑实例。** 令 $g_{j,k}$ 独立圆对称复高斯，$\mathbb E|g_{j,k}|^2=w_k>0$，$\sum_k w_k<\infty$，取 $x=\sqrt m\,g/\|g\|$。尾和期望趋零，有限坐标的高斯密度处处为正，故归一化后在整张质量球面上具有全支撑。该分布满足所需不变性，几乎必然每个空间位置都有非零向量。对任意固定位置 $p$，
$$
 \mathbb E_m\,r^{-1}\le\frac1m\left(1+\frac{2\sum_{k\ne p}w_k}{w_p}\right).
 \tag{15}
$$
为证此式，先不归一化。令 $t=|g_{0,p}|^2+|g_{1,p}|^2$，第 $p$ 列的三维向量为 $t n$，其中 $n$ 是独立于长度的均匀单位向量。其余列对总质量和自旋的贡献记为 $T_0,b$。于是 $r=m|t n+b|/(t+T_0)$。条件于 $t,T_0,b$，
$$
 \mathbb E_n |tn+b|^{-1}
 =\tfrac12\int_{-1}^1(t^2+|b|^2+2t|b|u)^{-1/2}du
 =\frac{1}{\max(t,|b|)}\le t^{-1}.
$$
这也涵盖 $b=0$ 及可积的端点奇性。$t$ 的密度为 $t e^{-t/w_p}/w_p^2$，故 $\mathbb E(1/t)=1/w_p$。独立性给出 (15)，并排除 $r=0$ 的正概率原子。原例取 (5) 的等号，即有补概率 $O(\sqrt{|\varepsilon|})$。若再取 $\sum(1+\lambda_k^2)w_k<\infty$，则随机初态几乎必然属于强定义域，例如可用 $w_k=2^{-k}/(1+\lambda_k^2)$。这里的概率是初值分布。它不要求该分布为 Hamilton 流的不变测度。

## 8　一个检验平方根阶的共振区

令 $P=MR$，即取常波 $f=1$，$\varepsilon>0$。固定 $m>0$，取 $D_*=\eta(m)/\beta=(\sqrt2-1)m<r\le m$。设 $E_*=\eta(m)^2/(2\beta)$。此时 (3) 自治，
$$
 \mathcal K=E_*-\tfrac\beta2(D-D_*)^2
        -4m\varepsilon\sqrt{r^2-D^2}\cos\varphi .
$$
在 $\varphi=0$ 上，$\mathcal K\le E_*$。取 $\rho=(r-D_*)/2$ 和 $a_*=\sqrt{r^2-(D_*+\rho)^2}>0$。当 $\sqrt{2ma_*\varepsilon/\beta}\le\rho$ 时，整个区域
$$
 \tfrac{2\pi}3<\varphi<\tfrac{4\pi}3,\qquad
 |D-D_*|<\sqrt{2ma_*\varepsilon/\beta}
$$
都满足 $\mathcal K>E_*$。其轨道不能经过 $\varphi=0$。任何 (6) 型整图在底角有稠密平移轨道，连续且投影覆盖全部 $\varphi$，故其上守恒的 $\mathcal K$ 必为常数且不超过 $E_*$。因此上述区域全部漏掉。以归一化球面积计，至少漏掉 $\sqrt{2ma_*/\beta}\,\sqrt{\varepsilon}/(3r)$。

这给出的是**对旋转整图的限制**。区域内还可能有围绕椭圆点的小幅摆动环面。这个例子没有否定它们，也没有给出所有类型不变环面并集的补测度下界。若 $r$ 在某个闭区间 $[r_0,r_1]\subset(D_*,m]$ 上，以上下界可统一。第 7 节的全支撑分布对任意有内点的此类区间赋予正概率，因为有限支撑近似、有限维高斯正密度和尾和趋零给出质量球上每个非空开集正概率。再对通道作 Haar 平均，便得到同类整图补概率的平方根下界。
