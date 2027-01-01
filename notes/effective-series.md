# Hamilton–Jacobi 递推的有限阶界

沿用[定量稳定定理](effective-time.md)的单列频率与[薄域坐标](jet-chart.md)。冻结参数 $h\in\ell^1$，记 $\nu(h)=\omega+\Delta(h)$，其中 $\Delta(0)=0$。在薄域上，原展平后的 Hamilton 量为 $\langle \nu(h),p\rangle+B(\theta,p,h)$，已略去与状态无关的常数。令 $w_j=j^8$，仍赋 $p$ 权一、$h$ 权二。下面只构造每个有限阶所需的 Taylor 系数。

## 1　张量空间和单步乘子

以 $P$ 表示新的作用量变量，范数仍取无权 $\ell^1$。权次数 $d$ 的多项式写为

$$
B_d(\theta,P,h)=\sum_{r+2s=d} B_{r,s}(\theta)[P^r,h^s] .
$$

每个系数分别在 $r$ 个 $\ell^1$ 作用量方向和 $s$ 个 $\ell^1$ 参数方向上取多线性算子范数。带宽 $\tau$ 的范数记作 $\|\cdot\|_\tau$，即把各组系数的 Fourier 张量范数乘 $e^{\tau L(k)}$ 再求和。对向量多项式使用同一定义，输出空间在下文取 $\ell^1_w$。代入其他张量后可分别对作用量槽与参数槽对称化，取对称平均保持原范数上界。

取[光滑性估计](effective-smooth.md)给出的固定带宽 $s_0>0$。薄域 Taylor 系数 $B=\sum_{d\ge2}B_d$ 在这条带上的界为

$$
\|B_d\|_{s_0}\le
\begin{cases}
\exp(Cd^{a'}), &\text{对数权情形},\\
\exp(Cd\log(e+d)), &\text{幂权及指数权情形}.
\end{cases}
$$

这里的和表示 Taylor 系数族。对 $\Delta$ 使用解析 Taylor 系数 $\Delta_s$，使 $\Delta(h)=\sum_{s\ge1}\Delta_s[h^s]$。它们在输出范数 $\sup_j |v_j|/w_j$ 中满足 $\|\Delta_s\|\le C^{s+1}$。因此 $\langle\Delta_s[h^s],u\rangle$ 是与 $\ell^1_w$ 的连续配对。

记 $\mathcal I_\omega$ 为逐模除以 $i\,k\cdot\omega$ 并置零模为零的算子。对任意 $R\ge2$，以 $\ell_R=s_0/(C_0 R)$ 为损带，取 $C_0\ge4$。[除数估计](effective-time.md)给出 $\mathcal I_\omega$ 与 $\partial_\theta\mathcal I_\omega$ 的范数都至多 $\exp(A_R)$，后一个算子的输出取 $\ell^1_w$。事实上对 $k\ne0$，角梯度的分子正是 $\sum_j w_j|k_j|$，这两个算子均由同一逐模乘子估计覆盖。估计照样适用于各个作用量与参数张量槽。以下可放大常数，使 $A_R\ge1+\log(e+R)$，并使 $d\le R$ 时 $A_d\le C A_R$。对数权情形还满足 $R^{a'}\le C R A_R$。

## 2　形式解和作用量反解

取 $\langle F\rangle=0$，写 $\sigma=\partial_\theta F$。规定新旧作用量满足 $p=P+\sigma(\theta,P,h)$，取 Hamilton–Jacobi 方程

$$
\partial_\omega F
=-\operatorname{osc}\big(B(\theta,P+\sigma,h)+\langle\Delta(h),\sigma\rangle\big),
$$

其中 $\operatorname{osc}$ 去掉角均值。以 $[\,\cdot\,]_d$ 表示抽取权次数 $d$。由二次起步，精确递推为

$$
\begin{aligned}
K_d
   &=\big[B(\theta,P+\sigma_{<d},h)
          +\langle\Delta(h),\sigma_{<d}\rangle\big]_d,\\
F_d&=-\mathcal I_\omega K_d,\qquad
\sigma_d=\partial_\theta F_d,\qquad
N_d=\langle K_d\rangle .
\end{aligned}
$$

实际上，在 $B_e$ 的作用量槽中代入 $\sigma_j$，会把总次数从 $e$ 提升 $j-1$；又 $e\ge2$。$\Delta_s$ 配对则提升 $2s$ 次。故含有 $\sigma_j$ 的任何项次数都大于 $j$，上式只使用已经求出的系数。由于 $\langle\nu(h),\sigma\rangle=\partial_\omega F+\langle\Delta(h),\sigma\rangle$，所得 Taylor 恒等式为

$$
H(\theta,P+\sigma,h)
=\langle\nu(h),P\rangle+\sum_{d\ge2}N_d(P,h).
$$

次数截断后该式按所取次数理解。裸二次型的配对在薄域有定义，和 $\sigma_d$ 的配对还可用其 $\ell^1_w$ 范数。$\sigma_d$ 是角梯度，其角微分在有限方向上对称；这一点用于[作用量输运](effective-transport.md)。

反解写成 $P=p+\rho(\theta,p,h)$。给定 $\sigma_d$，逐阶取

$$
\rho_d=-\big[\sigma(\theta,p+\rho_{<d},h)\big]_d,\qquad d\ge2 .
$$

同样，含有某个 $\rho_j$ 的非线性替换次数大于 $j$。把这组系数代回即得 $P+\sigma(\theta,P,h)=p$。恒等映射加二次以上项的形式复合，首个相异次数保持相异，故这也是反方向的形式逆。两套递推都可在任意有限次数处停止。

## 3　正向递推的有序树

完全展开次数 $R$ 的递推，将每一次系数替换画成有序树。系数 $B_d$ 是一类节点，它的 $P$ 槽接原作用量或下一层 $\sigma$，各 $h$ 槽接原参数。$\Delta_s$ 是另一类节点，接 $s$ 个原参数和一个 $\sigma$ 子树。每个内部节点承载一次求逆及角梯度，根节点求 $F_R$ 时只用求逆，求 $N_R$ 时只取平均。负号可在上界中去掉。

对承载 $B_d$ 的节点收取 $d-1$，对承载 $\Delta_s$ 的节点收取 $2s$。若 $B_d$ 的真子树输出次数分别为 $d_i$，则此节点输出次数减一为

$$
(d-1)+\sum_i(d_i-1).
$$

若 $\Delta_s$ 的真子树输出次数为 $d_1$，则节点输出次数减一为 $2s+(d_1-1)$。归纳得整树的收费恰好为 $R-1$。每个内部节点收费至少一，因此内部节点至多 $R-1$，所有 $B_d$ 节点的 $d$ 之和至多 $2R-2$，所有 $\Delta_s$ 节点的 $s$ 之和至多 $(R-1)/2$。原作用量和原参数的叶子权重分别为一、二，叶子总权重为 $R$，因而叶子至多 $R$ 个。

多线性展开把不同槽位视为有序，已计入同类槽位替换的重数。可先枚举总节点数不超过 $2R$ 的平面树，再给节点记类型及不超过 $R$ 的槽数，得到至多 $\exp(CR\log(e+R))$ 棵。比如有序树可由遍历的括号序列编码，各节点的类型、作用量槽数及参数槽数用固定个数的整数记录。每项内部的对称化只作平均，因此这个计数无需另乘 Taylor 阶乘。

在树的每个节点，Fourier 卷积的范数至多为系数与各子树范数的乘积，因为 $L$ 次可加。由 $\ell^1_w\hookrightarrow\ell^1$ 可把子树送入一个无权作用量槽。$\Delta_s$ 节点使用其与 $\ell^1_w$ 的配对。先将输入限制在这些子树共同可用的角带，再为该节点的一次同调算子付出 $\ell_R$ 的带宽。沿任一路径至多经过 $R-1$ 个内部节点，所以整树的输出带至少有 $s_0-(R-1)\ell_R\ge3s_0/4$。不同支路只需取共同带，乘子范数的成本则对全部节点相乘，至多为 $\exp(R A_R)$。

最后累加节点的原始系数成本。对数权情形有

$$
\sum_{B_d\ {\text{节点}}} d^{a'}\le (2R)^{a'}.
$$

幂权及指数权情形有 $\sum_{B_d\ {\text{节点}}}d\log(e+d)\le2R\log(e+2R)$。$\Delta_s$ 的成本至多为 $\exp(CR)$。连同树数和同调成本，固定取 $s_1=s_0/2$，得到

$$
\|F_R\|_{s_1}+\|\sigma_R\|_{s_1}+\|N_R\|_{s_1}
\le\exp(CR A_R).
$$

同理对每个次数 $d$ 单独以 $R=d$ 使用这个证明，可在同一条 $s_1$ 带上取得 $\exp(Cd A_d)$。这是后面求和所用的逐次数界。

## 4　反解的树与低阶项

反解树在每个内部节点代入已求得的 $\sigma_d$，花费 $d-1$。没有新的角微分或同调反演。相同的次数恒等式给内部节点至多 $R-1$，且 $\sum d\le2R-2$。由于所有 $\sigma_d$ 都在 $s_1$ 带上估计，卷积可一直在这条带上做。树数仍至多为 $\exp(CR\log(e+R))$，节点张量范数的乘积满足

$$
\prod_{\text{节点}}\exp(Cd A_d)
\le \exp(C R A_R).
$$

故 $\|\rho_R\|_{s_1}\le\exp(C R A_R)$，输出采用 $\ell^1_w$，输入采用无权作用量范数。整个构造对原保留参数统一，所需的频率界只涉及 $\omega$。因此对任意实角，

$$
\|\rho_d(\theta,p,h)\|_{1,w}
\le\exp(Cd A_d)\big(\|p\|_1+\sqrt{\|h\|_1}\big)^d .
$$

次数二可以保留更细的结构。此时 $F_2=-\mathcal I_\omega B_2$，$\rho_2=-\sigma_2$，只有作用量二次项和质量一次项，因而

$$
\|\rho_2(\theta,p,h)\|_{1,w}\le C\big(\|p\|_1^2+\|h\|_1\big).
$$

后者的常数是固定的低阶界。下章[作用量输运](effective-transport.md)将这些有限截断的系数逐角模延拓，在物理 Hilbert 管内识别漂移的消失阶。
