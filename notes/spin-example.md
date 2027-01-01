# 共同 Floquet 归约的非平衡图升举

采用 $H=-A(\Omega)+\frac12\sum_j\langle x_j,\Lambda(\theta)x_j\rangle+F(\theta,M,s)$ 规范。共同生成元是 $i\Lambda(\theta)$。设 $\Lambda(\theta)$ 是一个固定自伴算子加算子范数 $C^1$ 的有界自伴扰动。假定有周期、算子范数解析的酉族 $\mathscr W(\theta)$ 和具有正交本征基 $e_k$ 的固定自伴算子 $\Lambda_F$，满足

$$
\mathscr W(\theta)D(\Lambda_F)=D(\Lambda(\theta)),\qquad
\partial_\Omega\mathscr W=i\Lambda(\theta)\mathscr W-\mathscr W i\Lambda_F
\quad\text{于 }D(\Lambda_F).
\tag{1}
$$

这些是公共空间上的独立归约假设。$\mathrm{Common39}$ 给出两通道共用复线性结构。写 $\Lambda(\theta)=\Lambda_*+P(\theta)$。由 (1) 得

$$
\Lambda_*\mathscr W=\mathscr W\Lambda_F-P\mathscr W-i\partial_\Omega\mathscr W .
$$

右端作为 $D(\Lambda_F)\to\mathfrak h$ 的算子族对角为 $C^1$，这里定义域配图范数。将此式和 $\mathscr W$ 的 Hilbert 算子范数正则性合并，利用 $\Lambda_*$ 的闭图表示，得 $\mathscr W$ 在两个图域之间是 $C^1$ 的同构族。其逆也为 $C^1$。

定义实协向量

$$
\eta_\ell(\theta,y)=
-\tfrac12\operatorname{Im}\sum_{j=0}^1
\langle y_j,\mathscr W^*(\partial_{\theta_\ell}\mathscr W)y_j\rangle .
\tag{2}
$$

共同状态换元 $x_j=\mathscr W(\theta)y_j$ 使状态 Liouville 一形式增加 $\eta(d\theta)$。故用 $A_{\rm old}=A_{\rm new}-\eta(\theta,y)$ 得到正合辛提升。由 (1)，

$$
\eta(\theta,y)(\Omega)
=-\tfrac12\sum_j\langle y_j,(\mathscr W^*\Lambda(\theta)\mathscr W-\Lambda_F)y_j\rangle .
$$

这与公共能量的角依赖精确抵消。共同酉算子保持 $M,D,R,I$，所以 $F$、非平衡图和作用量原函数 $\mathcal A$ 沿用常系数模型。

对非平衡图取底角 $\vartheta=(\theta,\alpha)$、通道矩阵 $T(\vartheta)$、正常相位速度 $\rho_\pm$。设 $z(\psi,\xi)$ 为[非平衡壳定理](spin.md)第 6 节的正交行向量带相位，支撑不交则省略 $\xi$。定义

$$
\begin{gathered}
y=T(\vartheta)z(\psi,\xi),\qquad
x=\mathscr W(\theta)^{\oplus 2}y,\\
A=\bar A+\mathcal A(\vartheta)-\eta(\theta,y)
 =\bar A+\mathcal A(\vartheta)-\eta(\theta,z(\psi,\xi)).
\end{gathered}
\tag{3}
$$

最后的等式成立，因为 (2) 对通道酉矩阵不变。一般的 $\eta$ 会依赖空间相位，(3) 给出作用量和这些相位的联合图。若 $\Lambda_F e_k=\lambda_k^F e_k$，全部相位速度沿用第 6 节并以 $\lambda_k^F$ 替换 $\lambda_k$。通过选择 $\bar A$，可匹配任意指定的初始作用量。

若 $\sum_k|\lambda_k^F|^2(|z_{+,k}|^2+|z_{-,k}|^2)<\infty$，整个环面上的状态轨道均为强解。用 (1) 和图上的有界通道方程恢复状态，再从正合辛能量恒等式恢复作用量。若行向量只有平方可和性，先在 $D(\Lambda_F)$ 逼近，随后正交化并将两行分别归一化到平方范数 $(m\pm r)/2$，零行仍取零。共同酉演化和 (3) 的连续性给出任一紧时间区间上的温和状态极限与同一作用量方程。公共角导数是有界算子，故作用量积分也可直接在这个极限中传递。

可数相位的 Hilbert 尾和在全部角变量上同时一致，且 (2) 是联合连续的有界二次型。因此 (3) 对底角、可数积相位及选定的行振幅联合连续，在任取有限相位时与底角联合实解析。有限支撑时，(3) 是第 6 节嵌入经正合辛变换的像，因而仍各向同性。固定 $\gamma,m$ 后，紧允许参数集上的方根在实角有统一正余量。缩到同一窄带，框架和 $\rho_\pm$ 联合连续。再用统一小除数估计，$\chi_\pm,\mathcal A$ 也联合连续。若振幅趋零，相关相位压缩。参数注入应逐个固定非零支撑层表述。

## 一个非空的非零扰动三频实例

令

$$
\begin{gathered}
\Omega=(1,\sqrt2),\qquad \nu=\sqrt3,\qquad
m=\sqrt{3/2},\qquad r=m/2,\\
\gamma=1/32,\quad\gamma_0=1/2,\quad \sigma=1,\quad\tau=3.
\end{gathered}
$$

于是 $D_0=0$ 且 $r>8\gamma$。对外角非零整数 $k$，整数范数 $k_1^2-2k_2^2$ 非零，故
$|k_1+k_2\sqrt2|\ge(\sqrt2\,|k|_1)^{-1}\ge\gamma_0 |k|_1^{-1}$。

对任一非零整数三元组，置 $d=k_1+k_2\sqrt2+l\sqrt3$、$q=|k_1|+|k_2|+|l|$。若 $k_2l\ne0$，假定零关系后平方会使 $\sqrt6$ 有理。若某系数为零，由 $\sqrt2$ 或 $\sqrt3$ 的无理性即可。四个共轭都非零，其乘积为

$$
(k_1^2+2k_2^2-3l^2)^2-8k_1^2k_2^2\in\mathbb Z\setminus\{0\}.
$$

其余三个共轭各至多 $\sqrt3 q$，所以 $|d|\ge (3\sqrt3)^{-1}q^{-3}>\gamma q^{-3}$，从而 $\nu\in S_r$。

取 $f(\theta)=\cos\theta_1\cos\theta_2$ 和 $h=1$，有 $B\le\cosh^2(1)$ 且 $P_*=12e^5\cosh^2(1)$ 足够。用这组参数计算 A 的 $C,J,W_*$ 后，取 $\varepsilon=\gamma^2/(4CJW_*)>0$，即满足小性条件并保留非零扰动。

常系数共同谱可分别取 $\lambda_k^F=0$ 或 $\lambda_k^F=-k^2$。后一例的两行若选非空不交的可数支撑 $j_n$，各取与 $2^{-n}/(1+|\lambda^F_{j_n}|)$ 成比例的正振幅并按指定范数归一化，便得到强流的可数相位环面。若取平方可和但不满足图范数权重的振幅，同一构造给出温和环面。完整环面的所有频率仍可有关系，例如零谱例的同一行内各模态等速。

显式角依赖共同算子的例子可取有限秩自伴 $K$ 交换两个空间基向量，$g(\theta)=\kappa\sin\theta_1$，$\mathscr W=e^{igK}$，并令

$$
\Lambda(\theta)=\mathscr W\Lambda_F\mathscr W^*+(\partial_\Omega g)K .
$$

在上述有界与无界示例上均满足 (1)，并且与 $\Lambda_F$ 只差一个有界有限秩解析项。相应作用量修正 $-\eta=(d_\theta g)\sum_j\langle z_j,Kz_j\rangle/2$ 一般显式含空间相位差。
