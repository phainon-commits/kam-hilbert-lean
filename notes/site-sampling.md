# 原位置扭转下的物理初值抽样

沿用[原坐标扭转定理](site-theorem.md)与[块扭转的整图](site-kam.md)。记 $a_j=j^{-8}$，$X=[0,1]^{\mathbb N}$，$X^+=[-1/4,5/4]^{\mathbb N}$。参数距离取 $d_a(\xi,\xi')=\sup_j a_j|\xi_j-\xi'_j|$，它在一致有界的产品盒上诱导积拓扑。整图使用的净角系数预算为 $128^N J^{56}$ 及相应的角指数权。这里证明，对固定 $q$ 和任意原物理相位，原位置作用量的产品均匀抽样以至少 $1-C\gamma$ 的概率被原整图覆盖。常数对所用紧参数集和全部原相位一致。

## 1　整图位移的切片延拓

记 $L_\flat(k)=\sum_{j:k_j\ne0}(b_j+|k_j|)$，$M(t)=\#\{k:L_\flat(k)\le t\}$。对非零有限支撑模式 $k$ 令 $j(k)=\min\{j:k_j\ne0\}$，取

$$
\mathfrak D_*(k)=j(k)^8(1+L_\flat(k))^2 M(L_\flat(k)+1).
$$

固定 $q$，令 $G_q\subset X^+$ 为所有满足 $|k\cdot\Omega(q,\xi)|\ge\gamma/\mathfrak D_*(k)$ 的参考参数，其中 $\Omega_j(q,\xi)=\mu_j(q)+a_j(1+\xi_j)$。它是紧集。将参考内盒 $X$ 的每条活动坐标切片与[重排共振窗](rank-windows.md)的壳求和结合，得到参考坏概率 $O(\gamma)$，所以充分小的 $\gamma$ 下各 $G_q$ 都非空。

在块变换后的瞬时坐标 $v$ 中，整图的角和作用量写成 $\varphi=\theta+u(\theta;q,\xi)$、$J=J^0(q,\xi)+\gamma v^{\rm act}(\theta;q,\xi)$。记 $g(\varphi;q,\xi)=\gamma v^{\rm act}(\theta(\varphi;q,\xi);q,\xi)/a$，其中除法按坐标取，$\theta(\varphi;q,\xi)$ 由实际角反解得到。于是图上的归一化作用量是

$$
J_j/a_j-1=J_j^0(q,\xi)/a_j-1+g_j(\varphi;q,\xi).
$$

沿用[切片延拓](full-sampling.md)的做法，先固定 $q$，把 $u$ 和 $v^{\rm act}$ 的每个 Fourier 状态系数按 $d_a$ 做裁剪的 McShane 延拓。实部与虚部分别延拓、相反模式按共轭配对。逐系数的振幅和差商包络仍可和，故延拓在实角与参考参数上积连续，且保留角导数小性。这里用到了整图的逐系数预算。随后在有界的实角位移中收缩反解 $\theta=\varphi-u(\theta;q,\xi)$，得到整个 $X^+$ 上的 $g$。由角反解的割线估计及原逐状态预算，可取

$$
\|g(\varphi;q,\xi)\|_1\le C\gamma,\qquad
\|g(\varphi;q,\xi)-g(\varphi';q,\xi')\|_1
\le c\,d_a(\xi,\xi')+C\gamma\operatorname{dist}_\infty(\varphi,\varphi').
$$

$c$ 随原图小性任意缩小，$\operatorname{dist}_\infty$ 为逐角圆距离的上确界。这个构造保留真好集上的原值。切片延拓仅在固定 $q$ 时使用。

## 2　原位置样本经过非线性块变换

固定原物理相位 $\chi$，取原样本 $z_j(p)=\sqrt{2a_j}\,e^{i\chi_j}\sqrt{1+p_j}$，$p\in X$。设 $\Phi_q$ 为[二元块变换](site-pair.md)的直和，令 $v_0(p)=\Phi_q^{-1}(z(p))$。对一块 $B$ 写 $D_B=\operatorname{diag}(\sqrt{a_j})_{j\in B}$、$f_j=e^{i\chi_j}\sqrt{1+p_j}$。相应的归一化函数为

$$
F_{q,B}^{\rm phys}(f_B)=(\sqrt2 D_B)^{-1}
                  \Phi_{q,B}^{-1}(\sqrt2 D_B f_B)=f_B+H_{q,B}(f_B).
$$

块变换的逆在零点为零，且与恒等的 $C^1$ 差为 $O(|\varepsilon|)$。同块两参考振幅之比有统一上界，块维数至多二，所以共轭后的 $H_{q,B}$ 在样本所用固定有界集有统一的 $O(|\varepsilon|)$ 导数界，既可用块上确界范数，也可用块 $\ell^1$ 范数。结合 $H_{q,B}(0)=0$ 得 $\|H_{q,B}(f_B)\|_\infty\le C|\varepsilon|$。此处的估计沿所用固定球中的线段即可得到。

写 $F_{q,B}^{\rm phys}(f_B)$ 的坐标为 $f_j+H_j$，定义 $t_j(p)=J_j(v_0(p))/a_j-1$ 和 $\varphi_j(p)=\arg(f_j+H_j)$。充分小的扰动下各模长至少 $1/2$，所以全部相位有定义。展开模长平方得

$$
t_j(p)=p_j+r_j(p),\qquad
r_j=2\operatorname{Re}(\overline f_j H_j)+|H_j|^2,\qquad
\|r\|_\infty\le C|\varepsilon|.
$$

现在只改变 $p_i$。原来的 $f$ 仅在 $i$ 处改变，且 $|\Delta f_i|\le|\Delta p_i|/2$，所以 $H$ 只在包含 $i$ 的块变化，$\|\Delta H\|_1\le C|\varepsilon||\Delta p_i|$。逐项取平方差，并在模长至少为 $1/2$ 的区域取单位相位差，得到

$$
\|\Delta r\|_1\le C|\varepsilon|\,|\Delta p_i|,\qquad
\operatorname{dist}_\infty(\varphi(p),\varphi(p'))\le C|\Delta p_i|.
$$

对固定 $q$，$t,\varphi$ 都逐坐标依赖于有限个原样本坐标，故为积连续。范数估计只用单个样本方向变化时的差列。

## 3　中心扭转的反解

为避免与物理变换混淆，记中心扭转的归一化映射为

$$
T_q(x)_j=a_j^{-1}\partial_{J_j}N_B\bigl(q,(a_i(1+x_i))_{i\in B}\bigr)-1
\qquad(j\in B).
$$

写 $T_q=\mathrm{id}+R_q$。由 $N_B(J_B)=\frac12\sum_{i\in B}J_i^2+O(|\varepsilon|)|J_B|^2$ 的统一解析界，$D_J^2N_B-\mathbf1$ 在工作作用量盒中为 $O(|\varepsilon|)$，且误差梯度在原点为零。因此对例如 $[-1/2,3/2]^{\mathbb N}$ 这个稍大的归一化盒，$\|R_q(x)\|_\infty\le C|\varepsilon|$。同块作用量权比一致，故块内归一化后的误差导数矩阵仍为 $O(|\varepsilon|)$。对 $d_a$ 也可直接把输入输出乘回 $a_j$，再用未归一化的块导数矩阵。由此有

$$
d_a(R_q(x),R_q(x'))\le C|\varepsilon|d_a(x,x'),\qquad
\|R_q(x)-R_q(x')\|_1\le C|\varepsilon|\|x-x'\|_1
$$

最后一式在 $x-x'\in\ell^1$ 时使用。中心反解满足 $T_q(J^0(q,\xi)/a-1)=\xi$，且中心作用量处于上述盒内；$T_q$ 在这张盒上也是逐块单射。

给定 $p$，在 $X^+$ 解

$$
\xi(p)=T_q\big(t(p)-g(\varphi(p);q,\xi(p))\big).
$$

对充分小的 $|\varepsilon|,\gamma$，右端的输入 $t-g$ 在固定稍大盒内，输出与 $p$ 的逐坐标差至多 $C|\varepsilon|+C\gamma<1/4$，故送回 $X^+$。又 $d_a\le\|\cdot\|_1$，其收缩常数至多 $(1+C|\varepsilon|)c<1$。$X^+$ 在 $d_a$ 下完备，故不动点唯一，且 Picard 迭代的统一收敛给出 $p\mapsto\xi(p)$ 的积连续性。若 $\xi(p)\in G_q$，由 $T_q$ 的块内单射性，$t-g$ 就是该中心的归一化作用量，故 $v_0(p)$ 属于真好图。反过来，若原样本在某张真好图上，其标签满足这个不动点方程，因而只能是 $\xi(p)$。

## 4　切片割线与联合事件

比较两个只在 $p_i$ 不同的样本。由固定点方程、$T_q$ 的 $d_a$ Lipschitz 界及上两节的差量估计，有

$$
d_a(\xi(p),\xi(p'))\le C|\Delta p_i|.
$$

具体地，右端取差后受 $(1+C|\varepsilon|)\big((a_i+C|\varepsilon|+C\gamma)|\Delta p_i|+c\,d_a(\xi(p),\xi(p'))\big)$ 控制，将含 $c$ 的项移到左侧即可。令 $x=t-g$，则 $\|\Delta x\|_1\le C|\Delta p_i|$。利用 $\xi-p=r-g+R_q(x)$ 的差列，进一步得到

$$
\|\Delta(\xi-p)\|_1
\le C(|\varepsilon|+\gamma+c)|\Delta p_i|
\le\tfrac12|\Delta p_i|.
$$

先取小的整图常数 $c$，再缩小扰动门槛即可。这里的 $r$ 与 $R_q$ 只需要切片差列可和。

对任意 $k\ne0$，令 $K_k=\max_j |k_j|a_j$，取达到最大值的活动指标 $i$。固定所有其他物理样本坐标，记 $\Lambda_k(p)=k\cdot\Omega(q,\xi(p))$。上式给出

$$
|\Delta\Lambda_k-k_i a_i\Delta p_i|\le\tfrac12 K_k|\Delta p_i|.
$$

因此该切片上的割线斜率有固定符号，且模至少为 $K_k/2$。坏窗 $|\Lambda_k|<\gamma/\mathfrak D_*(k)$ 的直径、从而长度至多 $4\gamma/(K_k\mathfrak D_*(k))$。由 $K_k j(k)^8\ge1$，在 $n\le L_\flat(k)<n+1$ 的壳内，Fubini 后的坏概率之和至多 $4\gamma/(1+n)^2$。对壳求和即得原样本的补概率 $O(\gamma)$。以 $\gamma$ 为足够大的固定倍数乘 $\sqrt{|\varepsilon|}$，得到平方根补概率。

联合参考好集由连续的有限模不等式切出，紧于 $\mathcal Q\times X^+$。在真好图上各坐标振幅为 $\asymp\sqrt{a_j}$，且有统一平方尾界，所以逐坐标连续性传到 Hilbert 范数。复合连续的 $\Phi_q$，得到真实物理好集

$$
\{(q,\Phi_q(Y_{q,\xi}(\theta))):(q,\xi)\text{ 为好参考参数},\quad
                     \theta\in\mathbb T^{\mathbb N}\}.
$$

它是紧集。原样本映射 $(q,p,\chi)\mapsto(q,z(p))$ 连续，故将紧集拉回得到联合 Borel 事件。在给定 $q$ 后按原产品律抽样时，可对上面的条件补概率积分。即使切片延拓各自选取，联合事件仍由实际保留图确定。标签唯一性也适用于整个真图族：在同一个 $(q,z)$ 上用 $v=\Phi_q^{-1}(z)$ 读出同一 $t,\varphi$，两个候选好标签的 $t-g$ 都在中心盒中，$d_a$ 收缩比较给出标签相同，再由角反解确定底角。

块变换在归一化振幅上近恒等，因此每张真图的原位置振幅仍逐坐标为 $\asymp j^{-4}$。概率界对任意固定原物理相位成立，故也可对独立于作用量的任意相位律积分。[稳定性](site-stability.md)从这些真实物理图出发。
