# 慢相位对可测和连续归约的区分

[重排非共振窗](rank-windows.md)把角模的计数和它们的物理编号分开。下面的模型具有可积的角模计数和解析的法向耦合，但它的慢频率会把归约分成两个不同的层次。平方可和控制可测酉框架，绝对可和控制强连续酉框架。

## 1　零截面上的慢频率

取 $j_n=\lceil e^{n^2}\rceil$，令 $b_{j_n}=n$，其余 $b_j=j^2$。切向 Hamilton 量为
$$
 H_t(z)=\tfrac12\sum_{j\ge1}I_j^2,\qquad I_j=|z_j|^2/2 .
$$
它是物理 Hilbert 空间上的连续实四次多项式。取 $A_t\ge8$，在参考作用量箱上置
$$
 I_j=\omega_j=j^{-A_t}(1+\xi_j),\qquad \xi_j\in[0,1].
$$
这些作用量平方根给出积拓扑连续的 Hilbert 环面嵌入，裸频率为零且实际切向速度为 $\omega_j$。在独立均匀选 $\xi_j$ 的意义下，几乎每个 $\omega$ 有理无关。对每条非零有限整数关系，只须固定其余参数，再在一个活动参数上排除一个值。以下固定这样一条有理无关的 $\omega$。

取法向空间 $\ell^2(\mathbb N_0;\mathbb C)$ 及
$$
 A e_\ell=\ell^2e_\ell,\qquad W e_\ell=(\ell+1)e_\ell,\qquad
 V(z)=W\,\operatorname{Re}\sum_{n\ge1}c_n z_{j_n},\qquad
 c\in\ell^2(\mathbb N;\mathbb R).
$$
恢复自治耦合 $\tfrac12\langle u,(\alpha A+\varepsilon V(z))u\rangle$。由于它在 $u=0$ 上不贡献切向向量场，前述环面仍是零截面上的精确轨道。法向谱隙满足
$$
 i^2-j^2\ge\tfrac12(i-j)(i+1)\quad(i>j\ge0),\qquad
 \frac{\ell+1}{1+\ell^2}\longrightarrow0.
$$
两侧归一化算子 $VW^{-1},W^{-1}V$ 都是同一个有界实线性泛函乘恒等算子。法向净角预算中，第 $n$ 项的代价至多
$$
 C|c_n|\,j_n^{2-A_t/2}e^{2hn}.
$$
因 $j_n\ge e^{n^2}$ 且 $A_t\ge8$，对每个固定 $h>0$ 都可和。切向扰动为零，故切向净角预算没有余项。

记 $M(t)$ 为角代价 $L(k)=\sum_j b_j|k_j|$ 不超过 $t$ 的模式数，$J(t)=\max(\{j:b_j\le t\}\cup\{1\})$。将慢位置和其余位置的模式分开，两部分的计数都至多是权 $n$ 的整列计数 $M_1(t)$。对 $s>0$，
$$
 M_1(t)\le e^{st}\prod_{n\ge1}\frac{1+e^{-sn}}{1-e^{-sn}},
 \qquad
 \log\prod_{n\ge1}\frac{1+e^{-sn}}{1-e^{-sn}}
   =2\sum_{\substack{m\ge1\\m\ \text{奇}}}\frac{1}{m(e^{sm}-1)}
   \le \frac{C}{s}.
$$
取 $s=t^{-1/2}$，得 $\log M(t)\le C\sqrt t$，角模计数的 Bruno 积分收敛。另一方面，$J(t)\ge j_{\lfloor t\rfloor}$，故 $\log J(t)\gtrsim t^2$，物理编号的积分发散。

在裸物理环面 $z_j=\sqrt{2\omega_j}\,e^{i\theta_j}$ 上，第 $\ell$ 个法向坐标满足
$$
 \dot u_\ell=iH_\ell(\theta+t\omega)u_\ell,\qquad
 H_\ell(\theta)=\alpha\ell^2+\sum_{n\ge1}v_{\ell,n}\cos\theta_{j_n},\qquad
 v_{\ell,n}=\varepsilon(\ell+1)c_n\sqrt{2\omega_{j_n}}.
$$
对每个 $\ell$，系数 $v_{\ell,n}$ 绝对可和，实际传播由逐坐标积分这个实相位给出。记
$$
 d_{\ell,n}=\frac{v_{\ell,n}}{\omega_{j_n}}
       =\frac{\sqrt2\,\varepsilon(\ell+1)c_n}{\sqrt{\omega_{j_n}}}.
$$
固定 $\varepsilon\ne0$ 时，$d_\ell$ 的可和类别与 $\ell$、$\alpha$ 和 $\xi$ 无关，分别由 $c_n j_n^{A_t/2}$ 的平方可和及绝对可和决定。下面使用的标量自伴算子是
$$
 \mathcal L_\ell=-i\partial_\omega-H_\ell
     \quad\text{在 } L^2(\mathbb T^{\mathbb N}) \text{ 上}.
$$
$-i\partial_\omega$ 的定义域由 Fourier 乘子 $k\cdot\omega$ 确定，$H_\ell$ 是有界实乘法。周期换框采用
$\partial_\omega T=iHT-iT\Lambda$，因此换框列的标量本征值取 $-\Lambda$。

## 2　平方可和恰好给出可测归约

固定 $\ell$，暂略去它在 $v_n,d_n$ 中的指标。若 $d\in\ell^2$，有限相位和
$$
 \phi_N(\theta)=\sum_{n\le N}d_n\sin\theta_{j_n}
$$
按不同坐标的正交性在 $L^2$ 中收敛到实函数 $\phi$。因 $|e^{ia}-e^{ib}|\le|a-b|$，$T_N=e^{i\phi_N}$ 也在 $L^2$ 中收敛到 $T=e^{i\phi}$。又
$$
 \partial_\omega T_N=iT_N\sum_{n\le N}v_n\cos\theta_{j_n}
$$
的右边在 $L^2$ 中收敛，故由闭性，$T$ 属于方向导数的定义域，并满足归约方程，常量为 $\alpha\ell^2$。乘 $T$ 后的 Fourier 字符给出完整正交本征基，本征值为 $k\cdot\omega-\alpha\ell^2$。这也给出相应的可测传播共轭。具体地，对每个固定时间，可在有限相位的共轭式中取 $L^2$ 极限，实际传播的截断相位因 $v\in\ell^1$ 一致收敛。

反过来，设 $\mathcal L_\ell f=\mu f$ 且 $f\ne0$。对一般实连续 $b$，方程 $\partial_\omega f=i b f$ 可写为沿平移的传播等式
$$
 f(\theta+t\omega)=
   \exp\!\left(i\int_0^t b(\theta+r\omega)\,dr\right) f(\theta)
$$
在 $L^2$ 中成立。可对平移后的 $f$ 在 $L^2$ 求导，再乘相反的积分因子。由此 $|f|$ 在底流下不变，有理无关性及 Fourier 唯一性给 $|f|$ 几乎处处为常数。以下将它规范为一。这一论证也适用于后面的任一尾部平移。

取有限坐标集 $F_N=\{1,\ldots,N\}\cup\{j_1,\ldots,j_N\}$。它们逐步穷尽全部物理角。乘 $e^{-i\phi_N}$ 消去前 $N$ 项势。剩下的势完全不依赖于 $F_N$ 中的角。事实上 $j_n>N$ 当 $n>N$。在 $F_N$ 的坐标上作 Fourier 展开。对前段指标 $k\in\mathbb Z^{F_N}$，其非零系数 $g_{N,k}$ 是尾部函数，满足
$$
 \partial_{\omega_{\rm tail}} g_{N,k}
 =i\left(\mu+\alpha\ell^2-k\cdot\omega_{F_N}
             +\sum_{n>N}v_n\cos\theta_{j_n}\right)g_{N,k}.
$$
它的模是一个严格正的常数。如果出现两个不同的非零前段系数，二者之比是尾部平移的一个非零 $L^2$ 本征函数，本征频率是两个前段指标之差与 $\omega_{F_N}$ 的内积。尾部平移的本征频率全部是有限尾部字符的频率，取 Fourier 系数即可看出。于是会得到前段和尾部频率之间的非零有限整数关系，矛盾。

所以每个前段恰有一个指标 $k_N$，且这些指标在重叠坐标上相容。可将本征函数写成
$$
 f(\theta)=
 \prod_{j\in F_N} e^{i d(j)\sin\theta_j+i k_N(j)\theta_j}\,g_N(\theta_{F_N^c}),
 \qquad |g_N|=1 ,
$$
其中 $d(j_n)=d_n$，其余 $d(j)=0$。兼容性也可直接从相邻两级的分解和前段唯一性得到。写
$$
 a_k(d)=\frac1{2\pi}\int_0^{2\pi} e^{i d\sin x-i kx}\,dx,\qquad
 \gamma_N=\int g_N .
$$
对 $F_N$ 取条件期望，其 $L^2$ 范数是 $|\gamma_N|$。条件期望逼近 $f$，因为 $F_N$ 穷尽且有限 Fourier 多项式稠密，所以 $|\gamma_N|\to1$。对 $M>N$，两级分解给
$$
 \gamma_N=\gamma_M\prod_{j\in F_M\setminus F_N}a_{-k_M(j)}(d(j)).
$$
取一个足够大的 $N$ 使 $\gamma_N\ne0$，后面各个乘积的模都有统一正下界。变量代换 $x\mapsto\pi-x$ 给 $|a_k(d)|=|a_{-k}(d)|$。由 Parseval，$k\ne0$ 时 $|a_k(d)|\le2^{-1/2}$。所以只有有限个坐标的指标非零。

最后有
$$
 1-|a_0(d)|\asymp\min(1,d^2).
$$
在 $d$ 小时，这是在 $1-\cos(d\sin x)$ 上用二次界并积分。对 $d\ne0$，$|a_0(d)|<1$，因为积分的相位不恒定。当 $|d|\to\infty$，由 $\sin x$ 的可积密度 $\pi^{-1}(1-s^2)^{-1/2}$ 及 Riemann–Lebesgue 引理，$a_0(d)\to0$。这给其余区间的一致下界。由后段乘积为正，$\sum_n(1-|a_0(d_n)|)<\infty$，于是 $d\in\ell^2$。因此单个非零本征函数就迫使平方可和。若平方可和失败，$\mathcal L_\ell$ 没有点谱。

## 3　绝对可和恰好给出强连续归约

若 $d\in\ell^1$，相位和一致收敛，上面构造的 $T$ 就是连续圆值函数。反过来，设有一个连续非零标量框架，或有连续非零本征函数。按上节规范为 $|f|=1$。前段分解可改为处处成立。把 $f$ 乘前段因子的逆后对前段积分，得到 $g_N$ 的连续代表。与原分解几乎处处一致的两个连续函数，由 Haar 测度的满支撑而处处相同。

保持 $F_N$ 中的坐标不变，只更改其余坐标时，$f$ 的最大变化随 $N\to\infty$ 一致趋零。这来自积环面的紧性和 $F_N$ 穷尽所有有限坐标。取 $N$ 已越过全部非零前段指标。比较两组角，令它们只在 $F_M\setminus F_N$ 的慢角上不同，第一组这些角取任意值，第二组都取零。由第 $M$ 级分解得到
$$
 \sup\left|\exp\left(i\sum_{N<n\le M}d_n\sin\theta_{j_n}\right)-1\right|
        \ \longrightarrow\ 0\qquad(N\to\infty)
$$
且对 $M>N$ 一致。独立选取各个角，指数中的实数遍及
$[-\sum_{N<n\le M}|d_n|,\sum_{N<n\le M}|d_n|]$。
若区间达到 $\pi$，左边的上确界就是 $2$。否则当左边趋零时，区间的半长也趋零。故尾绝对和趋零，得到 $d\in\ell^1$。

对整个法向空间，若 $d\in\ell^1$，每个对角相位都连续。对固定 Hilbert 向量先取有限空间头，再用酉性估计尾，给出整个对角酉框架的强连续性。若只知 $d\in\ell^2$，每坐标仍给可测酉相位，用同样有限头和尾的估计得到强可测框架。这里的强连续性是逐向量的算子强拓扑。

## 4　混合空间坐标不会改变条件

令 $C(t,\theta)$ 为实际对角传播。假设存在一个周期酉场 $T(\theta)$，和某个常自伴算子 $\Lambda$，满足
$$
 C(t,\theta)T(\theta)=T(\theta+t\omega)e^{it\Lambda}
$$
对每个 $t$ 几乎处处成立。若 $\Lambda$ 是常对角，取任一非零矩阵元就得到上面的标量本征方程。即使允许常算子有未知谱型，也可得到同样必要性。

固定一个原空间坐标 $e_\ell$，令 $r_\ell(\theta)=T(\theta)^*e_\ell$。它是单位向量，沿底流的变化是 $e^{it\Lambda}$ 作用后再乘一个单位标量。于是
$$
 B_\ell=\int |r_\ell(\theta)\rangle\langle r_\ell(\theta)|\,d\theta
$$
是迹为一的正迹类算子，并与整个常群 $e^{it\Lambda}$ 交换。迹类性可由积分每个秩一投影的迹范数等于一得到。交换性来自 Haar 平移不变和标量相位在投影中消去。取 $B_\ell$ 的一个非零本征值，其有限维本征空间被常群保持。该空间中有常群的单位本征向量 $e$，并且
$\int|\langle r_\ell(\theta),e\rangle|^2\,d\theta>0$。
故 $T(\theta)e$ 的第 $\ell$ 个矩阵元是非零标量本征函数。若 $T$ 强连续，这个矩阵元也连续。由前两节的必要性，任意混合酉框架仍分别要求 $d\in\ell^2$ 或 $d\in\ell^1$。

当 $d\notin\ell^2$，每个 $\mathcal L_\ell$ 无点谱，因此它们的自伴直和也无点谱。当 $d\in\ell^2$，对角可测框架给出直和的完整本征基。两者之间还可发生只有可测框架的情形。例如取
$$
 c_n=j_n^{-A_t/2}/n.
$$
此时每个固定 $\ell$ 上 $|d_{\ell,n}|\asymp 1/n$，因而可测归约成立，任何周期强连续酉归约均失败。

[谱测度的整数和](digit-spectrum.md)继续从这组独立慢相位出发，计算谱测度及其细分。
