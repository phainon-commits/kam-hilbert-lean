# 标记直径下的截断 Newton 迭代

[原方程定理](pure-theorem.md)的四次消去已经把非衰减的扭转归入纯作用量项。[速度型场估计](pure-field.md)给出初始缺陷和状态导数。此处证明在[标记角长度](pure-count.md)下，截断 Newton 步保留每个坐标的速度小量，并产生固定频率整图。以 $A=\operatorname{diag}(a_i)$ 记作用量缩放。取 $J=J^0+\gamma Ay$，能量除以 $\gamma$ 后记为 $\mathscr H$，场和辛权为
$$
 X=(A^{-1}\mathscr H_y,-A^{-1}\mathscr H_\varphi),\qquad
 \sum_i a_i\,d\varphi_i\wedge dy_i .
$$
记参考频率为 $\Omega$，$L=\Omega\cdot\partial_\theta$。参数差商一律用 $d_2(\xi,\xi')=\sup_i i^{-2}|\Delta\xi_i|$，并乘 $\gamma$ 后计入包络。沿用[标记计数](pure-count.md)的 $D(k)$ 和 $|k\cdot\Omega|\ge\gamma a_{i(k)}/D(k)$，其中 $i(k)$ 为最小活动指标。

## 1　带指标的乘积、转置和高模

对 Fourier 模 $k$ 和全部外指标集合 $S$，取长度 $\lambda(k;S)$ 如[标记计数](pure-count.md)。将
$$
 B(S)=\max\big(\{a_i/a_j:i,j\in S\}\cup\{1\}\big)
$$
记为指标比值。指标相接时，两个长度相加控制结果长度，两个比值相乘控制结果比值。范数 $|F|_{\tau,b;s}$ 指第 $i$ 个输出除以 $a_i^\tau$，再按 $B(S)^b e^{s\lambda(k;S)}$ 取绝对包络。其中 $\tau=0$ 为普通量，$\tau=1$ 为速度量。矩阵若承担乘子角色，则先逐外指标对角模和参数包络取绝对和，再取加权行列绝对和的上确界。向量和小理想对全部外指标与模式取绝对和。单输出向量的 $B$ 等于一。对二乘二分块矩阵，取相应有限块范数，两个分量使用同一坐标权 $a$。

[标记代数](pure-algebra.md)在此给出三种乘积规则。普通乘普通保持普通型及相同的 $b$。速度矩阵左乘普通量给速度型，保持相同的 $b$。普通矩阵左乘速度量也给速度型，左矩阵另需一份比值权，因为 $A^{-1}MY=(A^{-1}MA)(A^{-1}Y)$。相接指标的绝对和证明同一规则在乘子和小理想之间成立。参数乘积差分只将一次差放在一个因子上。记 $M^\sharp=A^{-1}M^T A$，逐元解释这一公式。普通型作 $\sharp$ 后仍为普通型，输入多付一份比值权。速度型作 $\sharp$ 后仍为速度型，输入多付两份比值权，因为若 $M=A\widetilde M$，则 $A^{-1}M^\sharp=A^{-2}\widetilde M^T A^2$。

令 $\Pi=\Pi_T$ 保留 $\lambda(k;S)\le T$，$Q=1-\Pi$。投影与 $L$、$\sharp$ 及角微分交换。角微分新增的指标若有贡献，必在 $\operatorname{supp}k$ 中。故长度判断不变，而新增指标可能增大比值，低模时由 $M(T)$ 支付。矩阵的零角远项可能被 $\Pi$ 剔除，零角向量则全部保留。

取 $M=M(T)\ge1$ 同时支配低模的比值 $B^4$、角微分和同调乘子，并令 $\Phi(T)=\log M(T)$ 为非减的 Bruno 包络。低模 $L^{-1}$ 从速度型送到普通型，在相同 $b$ 下费用至多 $M/\gamma$。这来自每个输出 $i$ 的乘子 $a_i/(ik\cdot\Omega)$ 及其参数差商。低模角微分若要另付比值权，可以再乘 $M$。以 $a=\ell/T$ 缩带，记 $\delta=e^{-\ell}$，其中 $\ell\ge\Phi(T)$。[标记代数](pure-algebra.md)的高尾估计在一份缩带上给 $\delta$，在双缩带上允许再付至多四份比值权，费用至多 $M\delta$。

## 2　缺陷、加权辛框架和两个均值

写 $K=(\theta+u,v)$、$U=(u,v)$，并设 $U=\Pi U$。归纳保持 $|U|_{0,3;s}+|DU|_{0,3;s}$ 足够小。令
$$
 E=X(K)-LK,\qquad e=|E|_{1,0;s}/\gamma,
 \qquad \mathcal B=D_{\mathrm{st}}X(K) .
$$
按[速度型场估计](pure-field.md)，$\mathcal B$ 是速度型乘子，在所用比值权下为 $O(\gamma)$。非衰减的扭转只在右上块，乘 $DK$ 时只作用于 $Dv$。因此 $\mathcal B DK$ 是速度型小理想，旧带范数至多 $C\gamma$，并且状态 Taylor 余项由 $C\gamma|\Delta U|_{0,0;s}^2$ 控制。因 $LDK$ 已带同一标记截断，由 $DE=\mathcal B DK-LDK$ 得到
$$
 |\Pi DE|_{1,2;s}\le \gamma M^2 e,\qquad
 |QDE|_{1,2;s-2a}\le C\gamma M\delta .
 \tag{1}
$$
第一个 $M$ 来自角微分，另一个支付新增的比值权。第二式估的是 $Q(\mathcal B DK)$。这一点在无界频率下保住来自场导数的 $\gamma$。

取 $A_1=\mathbf1+Du$、$B_1=Dv$，并记
$$
 N=\begin{pmatrix}A_1&0\\B_1&A_1^{-\sharp}\end{pmatrix},\qquad
 \mathcal J=A_1^\sharp B_1-B_1^\sharp A_1,
 \qquad T_*=A_1^{-1}\mathcal B_{12}A_1^{-\sharp} .
$$
其中 $A_1^{-\sharp}=(A_1^{-1})^\sharp$。框架的逆为
$$
 N^{-1}=\begin{pmatrix}A_1^{-1}&0\\-A_1^\sharp B_1 A_1^{-1}&A_1^\sharp\end{pmatrix} .
$$
由普通型比值三的 Neumann 展开，$N,N^{-1}$ 及 $\mathcal J$ 在普通型比值二上有界。右上块 $T_*$ 为速度型，且在比值二上为 $O(\gamma)$。更具体地，$A^{-1}\mathcal B_{12}/\gamma$ 在普通 Schur 包络中近于恒等，由中心的扭转界及扰动小性得到。$A^{-1}A_1^{-1}A$ 和 $A_1^{-\sharp}$ 也近于恒等，故 $A^{-1}\langle T_*\rangle/\gamma$ 在普通 Schur 代数中可逆，逆的参数包络一致有界。于是 $\langle T_*\rangle^{-1}$ 从速度型向量送到普通向量，费用至多 $C/\gamma$。这个逆先除去速度权，再作普通 Schur 反演。

$\mathcal B$ 的加权 Hamilton 矩阵恒等式是 $\mathcal B_{22}=-\mathcal B_{11}^\sharp$、$\mathcal B_{12}=\mathcal B_{12}^\sharp$、$\mathcal B_{21}=\mathcal B_{21}^\sharp$。它们由 $\mathscr H$ 的二阶有限方向微分给出。将 $L(DK)=\mathcal B DK-DE$ 代入 $L\mathcal J$ 得
$$
 L\mathcal J=-(DE_1)^\sharp B_1-A_1^\sharp DE_2
             +(DE_2)^\sharp A_1+B_1^\sharp DE_1 .
 \tag{2}
$$
$A\mathcal J$ 的每一元是拉回辛形式的系数，其均值为零。确切地，常数列与 $Dv$ 的乘积是角导数，两个剩余乘积的均值由交换混合角导数及分部积分抵消。矩阵元等式先由有限求和取得，再由加权绝对和传递。

再设 $g_1=A_1^{-1}E_1$、$g_2=A_1^\sharp E_2-B_1^\sharp E_1$。它们都是速度型，旧带上至多为 $C\gamma e$。第二个均值为 $\langle g_2\rangle=0$。在乘回 $A$ 后，恒等式为
$$
 \begin{aligned}
 A g_2={}&-\partial_\theta\big(\mathscr H(K)\big)-A L v\\
 &-(Du)^T A L v+(Dv)^T A(\Omega+L u) .
 \end{aligned}
$$
能量角导数和线性导数的均值为零。两个乘积经分部积分抵消，因为 $\partial_{\theta_j}$ 与 $L$ 对易。这里裸能量的线性配对 $\sum_i a_i\Omega_i v_i$ 绝对收敛。其余乘积由标记理想界给出同样的极限。由于 $A$ 的每个对角元正，$A\langle g_2\rangle=0$ 就给所需均值。

## 3　标记反演与线性余项

由 (1) 和 (2)，先在 $s-2a$ 估完整右端，得 $|L\mathcal J|_{1,0;s-2a}\le C\gamma(M^2e+M\delta)$。速度型 $\sharp$ 的两份比值权来自 (1)。先估完整乘积使高模卷回低模时也有同一界。现在只对 $\Pi\mathcal J$ 作反演。它的所有零角矩阵元本来就为零，故即使标记投影舍去远处的零角矩阵元，反演仍不缺均值项。反演从速度型送回普通型，低模再付一份比值权。高模 $Q\mathcal J$ 由旧带普通型比值二的界直接缩带。因此
$$
 |\mathcal J|_{0,1;s-2a}\le C M^4(e+\delta) .
 \tag{3}
$$

在框架中直接相乘，得到
$$
 \begin{aligned}
 N^{-1}(\mathcal B N-LN)&=
       \begin{pmatrix}0&T_*\\0&0\end{pmatrix}+\mathcal R,\\
 \mathcal R_{\bullet1}&=N^{-1}DE,\qquad \mathcal R_{12}=0,\\
 \mathcal R_{22}&=-\mathcal J T_*-(DE_1)^\sharp A_1^{-\sharp} .
 \end{aligned}
$$
最后一式由 $L A_1=\mathcal B_{11}A_1+\mathcal B_{12}B_1-DE_1$ 和 $-A_1^\sharp L(A_1^{-\sharp})=(LA_1)^\sharp A_1^{-\sharp}$ 得到。全部线性误差均为速度型，且
$$
 |\mathcal R|_{1,0;s-2a}\le C\gamma M^4(e+\delta) .
$$
第一列用 $N^{-1}$ 的普通型比值一，乘积 $\mathcal J T_*$ 用 (3) 的同一份比值权。最后一项用 (1) 的速度型比值二作 $\sharp$。

在旧带上取
$$
 \begin{aligned}
 w&=L^{-1}\Pi g_2,\qquad
 c=-\langle T_*\rangle^{-1}\langle g_1+T_*w\rangle,\\
 \xi_2&=w+c,\qquad g_+=g_1+T_*\xi_2,\qquad
 \xi_1=L^{-1}\Pi g_+,\qquad Z=N\xi .
 \end{aligned}
$$
补偿 $c$ 用完整乘积的均值，故 $\langle g_+\rangle=0$。两个同调反演右端都是速度型向量，其零角标记全部保留。由两次低模反演和一次平均逆，$|g_+|_{1,0;s}\le C\gamma Me$，$|\xi|_{0,0;s}+|Z|_{0,0;s}\le CM^2e$。特别地，$Z$ 是普通型校正。取 $\Delta U=\Pi Z$，则 $|\Delta U|_{0,0;s}\le CM^2e$，而 $|D\Delta U|_{0,3;s}\le CM^4e$。后者付一次低模角乘子和一次低模比值权。

未投影的线性缺陷为
$$
 \mathcal E_*=E+\mathcal B Z-LZ
   =N\big(\mathcal R\xi+(0,-\mathcal Jg_1)+(Qg_+,Qg_2)\big) .
$$
用到 $N^{-1}E=(g_1,g_2-\mathcal Jg_1)$。无界的 $LZ$ 可先在任意正缩带上逐模理解，因为谱的正向乘子有子指数包络。$\mathcal R\xi$ 给 $C\gamma M^6(e^2+\delta e)$，$\mathcal Jg_1$ 由 (3) 给 $C\gamma M^4(e^2+\delta e)$，两个 $Q$ 尾从旧带给 $C\gamma M\delta e$。左乘 $N$ 只用其普通比值一的界。因此 $|\mathcal E_*|_{1,0;s-2a}\le C\gamma M^6(e^2+\delta e)$。最终校正时使用准确分解
$$
 E+\mathcal B\Delta U-L\Delta U
   =\Pi\mathcal E_*+QE+Q(\mathcal B Z)-\mathcal B QZ .
$$
它只用 $L\Pi=\Pi L$。在新带，$QE$ 至多为 $\gamma\delta e$，$Q(\mathcal BZ)$ 与 $\mathcal BQZ$ 各至多为 $C\gamma M^2\delta e$。修正线段在允许域内时，Taylor 余项由 $C\gamma|\Delta U|_{0,0;s}^2\le C\gamma M^4 e^2$ 控制。综上，可留出统一余量写成
$$
 e_{\rm new}\le C M^{30}(e^2+\delta e),\qquad
 U_{\rm new}=\Pi U_{\rm new} .
 \tag{5}
$$

## 4　收敛和实际角图

如[截断日程](truncation.md)，令 $u_n=U_*(3/2)^n$，以非减的 $T_n$ 满足 $\Phi(T_n)\le u_n/256$。可取 $T_n$ 为 $\Phi$ 超过 $u_n/256$ 的首个阈值的一半。由 Bruno 积分，$a_n=u_n/T_n$ 的总和随 $U_*$ 增大可任意小，因而能在统一正带内支付 $\sum_n2a_n$。若 $e_n\le e^{-u_n}$，(5) 的右端至多为 $2C e^{-(2-30/256)u_n}$，小于 $e^{-u_{n+1}}$。$|\Delta U_n|_{0,3}+|D\Delta U_n|_{0,3}$ 至多为 $C e^{-(1-4/256)u_n}$。先令这组上界可和且总和足够小，再按初始场预算取 $\gamma$ 为足够大的固定倍数乘 $\sqrt{|\varepsilon|}$，并缩小 $|\varepsilon|$ 使 $e_0\le e^{-U_*}$。每一轮在估计 Taylor 余项以前即可确认校正线段留在允许域内。

标记截断保持在非减的 $T_n$ 内。图及角导数在统一正带的逐系数参数包络中收敛，$E\to0$ 给真实不变方程，(3) 给有限角方向的加权各向同性。$L U$ 可由缺陷方程传到极限，也可用预留缩带上的正向频率乘子传递。有限角 Fourier 项对标签积连续，收敛一致，故好参考集上的图形成联合紧族。

对实际角 $\varphi$，由 $\varphi=\theta+u(\theta;\xi)$ 在有界实位移内收缩反解。实际归一化作用量为 $J^0_j/a_j-1+g_j(\varphi,\xi)$，其中 $g=\gamma v$ 在该反解处取值。逐状态角模绝对和及 $d_2$ 差商预算给出
$$
 \|g\|_1\le C\gamma,\qquad
 \|\Delta g\|_1\le c\,d_2(\xi,\xi')+C\gamma\operatorname{dist}_\infty(\varphi,\varphi') ,
$$
其中 $c$ 可任意小。若需参考扩盒上的辅助函数，可先裁剪延拓每个 Fourier 系数的实、虚部并保持共轭反射，再重做角逆。真好图及其参数连续性由原迭代给出。[原坐标恢复](pure-physical.md)将据此完成实际初态抽样与物理强轨道的识别。
