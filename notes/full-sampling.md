# 双列非零环面的原坐标抽样

[满维定理](full-theorem.md)在两列原物理坐标中抽样。两列参考作用量为 $a_j^{\rm t}=j^{-8}$ 和 $a_l^{\rm n}=l^{-8}$。切向裸频率为 $j^2$，法向裸频率为 $\mu_l(q)\asymp l^2$。角权可取[振子定理](bruno.md)中的临界对数权，指数 $p>1$。本章证明，在任意预定的两列原物理相角下，两列独立的归一化作用量产品均匀抽样以至少 $1-C(\gamma_{\rm t}+\gamma_{\rm n})$ 的概率落在可接合的好图上。最后可对任意独立于两列作用量的相角律积分。

## 1　扩大参考盒和联合好图

两列均写 $a_l=l^{-8}$，实际抽样盒为 $X=[0,1]^{\mathbb N}$，参考盒取 $X^+=[-1/4,5/4]^{\mathbb N}$。采用参考距离
$$
 d(\eta,\eta')=\sup_l l^{-2}|\eta_l-\eta_l'| .
$$
它在这个一致有界的闭盒上诱导积拓扑。因此 $X^+$ 紧且完备。半径安全性来自 $1+\eta_l\in[3/4,9/4]$。在缩放状态球 $\|y\|_{\ell^1_{a^{-1}}}\le1/8$ 中有 $|\gamma y_l|\le a_l/8$，再加入模小于 $a_l/4$ 的复作用量偏移，归一化作用量的实部至少为 $3/8$、模至多为 $21/8$。故同一个右半平面的平方根支适用于全部坐标。相对根的偏移模不超过 $(1/8+1/4)/(3/4)=1/2$。

满维定理的物理工作域包含上述实点及有限坐标微分所用的邻域。净角预算采用 $128^N$，其中 $N$ 是单项的总次数。在复角偏移模小于 $1/4$ 的计算中，每个根乘角相位的模至多 $4\sqrt{a_l}$。根的参数导数除以根的模至多为 $C$，而 $|\eta_l-\eta_l'|\le l^2 d(\eta,\eta')$。逐因子微分后，单项的一个参考参数差商只另付 $CNJ^2$，其中 $J$ 为最大活动物理指标。按[净角包络](bruno.md)再作至多三次状态 Cauchy 微分，每一阶的作用量和状态权支出仍由 $J^{6\cdot8}$ 控制。活动分量数和差商中的次数因子只给 $N$ 的固定幂，可与 $4^N$ 一并收入 $128^N$。由此扩盒后的场、状态导数和参数差商保持同一类有限预算。仅含作用量的低模多项式及线性高模项，在扩盒上仍用有界归一化作用量和原加权绝对和控制。频率扭转斜率保持 $a_l$。

对任一列省略上标，写 $\Omega_l(q,\eta)=\lambda_l(q)+a_l(1+\eta_l)$。切向列的 $\lambda_l=l^2$，法向列的 $\lambda_l(q)=\mu_l(q)$。记
$$
 \begin{aligned}
 L(k)&=\sum_l b_l|k_l|,\qquad M(t)=\#\{k:L(k)\le t\},\\
 j(k)&=\min\{l:k_l\ne0\},\\
 \mathfrak D_*(k)&=j(k)^8(1+L(k))^2M(L(k)+1)\qquad(k\ne0).
 \end{aligned}
$$
模式为有限支撑的整数列。取好参考集
$$
 G_q=\{\eta\in X^+: |k\cdot\Omega(q,\eta)|\ge\gamma/\mathfrak D_*(k)
                      \text{ 对每个 }k\ne0\} .
 \tag{1}
$$
它是闭柱条件的交。对固定 $q$，在参考内盒的原直线上，$k\cdot\Omega$ 沿最大 $|k_l|a_l$ 的坐标的斜率就是该量的带符号值。由[重排共振窗](rank-windows.md)的壳求和，内盒的参考坏概率至多 $C\gamma$。这里 $\max_l |k_l|a_l\,j(k)^8\ge1$。取小扰动门槛使 $C\gamma<1$，则每个 $G_q$ 非空。

块参数取满维定理中的紧盒 $\mathcal Q$。具体地，令 $C_g=\sum_{j\in B_g}a_j^{\rm t}$，并取 $q_g\in[C_g/2,5C_g/2]$。因 $\sum_g C_g<\infty$，该盒在 $\ell^1$ 中紧，且为凸集。联合好参考集 $\{(q,\eta):q\in\mathcal Q,\eta\in G_q\}$ 由连续的有限模式条件定义，因而紧。其连续性和后续 Newton 参数界均可用 $\|q-q'\|_1+d(\eta,\eta')$ 来核对。若 $J(t)$ 为权不超过 $t$ 的最大物理指标，则 $D_q\mu_l=O(|\varepsilon|(1+l))$ 给出
$$
 |k\cdot(\Omega(q,\eta)-\Omega(q',\eta'))|
 \le C L(k)(1+J(L(k)))\big(\|q-q'\|_1+d(\eta,\eta')\big) .
$$
对同调乘子的联合差商，这只比固定 $q$ 时多付 $1+J(L(k))$。其对数已由[重排共振窗](rank-windows.md)的积分控制。扰动的 $q$ 差商由满维定理的净角导数预算控制。因此[截断迭代](truncation.md)可在这个联合紧集上使用同一正带宽与逐系数参数包络。可先取 $\gamma$ 为足够大的固定倍数乘 $\sqrt{|\varepsilon|}$，使所得图及一阶角导数的包络任意小。

## 2　实际相角上的作用量图与延拓

在好参考集上，写整图为 $\phi=\theta+\mathsf u(\theta;q,\eta)$、$I_l=a_l(1+\eta_l)+\gamma \mathsf v_l(\theta;q,\eta)$。记 $\mathsf b_l=\mathsf v_l/a_l$。原包络对 Fourier 系数与状态指标取加权绝对和，并控制参数差商乘 $\gamma$ 后的同一绝对和。在实角上可取
$$
 \begin{aligned}
 \|\mathsf u\|_\infty+\|\mathsf b\|_1&\le\kappa,\\
 \|\Delta\mathsf u\|_\infty+\|\Delta\mathsf b\|_1
 &\le\kappa\,\operatorname{dist}_\infty(\theta,\theta')
    +\gamma^{-1}\kappa\big(\|q-q'\|_1+d(\eta,\eta')\big) .
 \end{aligned}
 \tag{2}
$$
其中 $\operatorname{dist}_\infty$ 是逐角圆距离的上确界，$\kappa$ 可任意小。角差可先用单个有限支撑 Fourier 模的估计，再作绝对和。由于实角与参数在有限模上连续，统一包络也给出积拓扑下的联合连续性。

为构造整盒反解，固定 $q$，对 $\mathsf u$ 与 $\mathsf v$ 的每个 Fourier 系数作延拓。在一对相反模式中，选一个的实部和虚部分别用 McShane 公式延到 $X^+$，再裁剪到原分量振幅区间。显式地，若实系数 $h$ 的 Lipschitz 常数为 $L_h$、绝对值至多 $r_h$，就把
$$
 \inf_{\eta'\in G_q}\big(h(\eta')+L_h d(\eta,\eta')\big)
$$
裁剪到 $[-r_h,r_h]$。这样保留原值、振幅和差商。用共轭补另一个模式，零模保实。相同的逐系数包络至多增大一个绝对常数倍，角导数所乘的模式因子也保持。由绝对一致收敛，延拓仍在 $\mathbb T^{\mathbb N}\times X^+$ 上积连续。缩小原图小性后，(2) 在每个固定 $q$ 的扩盒上照常成立。这个步骤把延拓预算放在已有的 Fourier 系数包络中。

固定实际相角 $\phi$ 后，方程 $\theta=\phi-\mathsf u(\theta;q,\eta)$ 可在有界的实角位移中收缩求逆。Picard 迭代一致收敛，给出实际角与参考参数的联合积连续反解。把两个反解代入 (2) 得
$$
 (1-\kappa)\operatorname{dist}_\infty(\theta,\theta')
 \le\operatorname{dist}_\infty(\phi,\phi')
    +\gamma^{-1}\kappa\big(\|q-q'\|_1+d(\eta,\eta')\big) .
$$
这里含 $\|q-q'\|_1$ 的版本用于真好图，扩盒上用 $q=q'$ 的版本。令
$$
 g(\phi;q,\eta)=\gamma\mathsf b(\theta(\phi;q,\eta);q,\eta) .
$$
则实际归一化作用量是 $\eta+g$，且有 $\|g\|_1\le C\gamma$。同一次链式估计给出
$$
 \|g(\phi;q,\eta)-g(\phi';q',\eta')\|_1
 \le c\big(\|q-q'\|_1+d(\eta,\eta')\big)
        +C\gamma\operatorname{dist}_\infty(\phi,\phi') .
 \tag{3}
$$
$c$ 可随 $\kappa$ 任意缩小。适用范围与反解不等式相同。由 Fourier 状态包络，$g$ 的坐标振幅有统一可和控制，故坐标的积连续性连同尾界给出到 $\ell^1$ 的 Borel 可测性。固定 $q$ 的延拓只用于该切片上的反解计算。

## 3　原法向坐标的逐列估计

固定 $q$ 和原法向相角 $\chi$。记 $D_a=\operatorname{diag}(\sqrt{a_l})$，以及
$$
 f_l(p)=e^{i\chi_l}\sqrt{1+p_l},\qquad u(p)=\sqrt2 D_a f(p),\qquad p\in X .
$$
对瞬时谱框架 $S(q)^*$，满维定理取以下按振幅归一的行列绝对和界。写 $R=D_a^{-1}(S(q)^*-1)D_a$，要求
$$
 \sup_l\sum_j |R_{lj}|\le\rho,\qquad
 \sup_j\sum_l |R_{lj}|\le\rho,\qquad \rho\le C|\varepsilon| .
 \tag{4}
$$
该条件可以逐个谱块核对。例如将相邻坐标分成不交二元组，或把每个奇数 $l$ 与 $2l$ 配对、其余坐标保留为单点块。若实对称块的耦合系数为 $w_l c(q)$，其中 $w_l\asymp1+l$、$c$ 有界，则在小扰动下对角谱差仍分别至少为常数倍的 $l$ 或 $l^2$。二元实对称块的对角化角满足 $|\tan(2\vartheta)|\le C|\varepsilon|w_l/|l^2-j^2|$。取近恒等分支，旋转角分别为 $O(|\varepsilon|)$ 或 $O(|\varepsilon|/l)$。同块两个振幅的比至多为固定常数，每行每列至多两个非零改正项，故满足 (4)。这些直接和允许无穷多个非零耦合块。

令 $h=Rf$。逐行绝对和及 $S(q)^*$ 的 Hilbert 连续性给出
$$
 S(q)^*u(p)=\sqrt2 D_a(f+h),\qquad \|h\|_\infty\le\sqrt2\rho .
$$
等式可从有限截断逐坐标取极限。取小扰动使 $|f_l+h_l|\ge1/2$。于是瞬时物理相位 $\phi_l(p)=\arg(f_l+h_l)$ 和归一化作用量 $t_l(p)$ 均有定义，且
$$
 t_l(p)=|f_l+h_l|^2-1=p_l+r_l(p),\qquad
 r_l=2\operatorname{Re}(\overline f_l h_l)+|h_l|^2 .
$$
由行界有 $\|r\|_\infty\le C\rho$。现在只变动原抽样坐标 $p_i$，令 $\Delta p_i=p_i'-p_i$。则 $\Delta f$ 只支撑在 $i$ 上，$\|\Delta f\|_1\le|\Delta p_i|/2$。第 $i$ 列的绝对和界给 $\|\Delta h\|_1\le\rho|\Delta p_i|/2$。展开 $r$ 后的两点差，用 $\|f\|_\infty\le\sqrt2$ 和 $\|h\|_\infty\le\sqrt2\rho$，得到
$$
 \|\Delta r\|_1\le C\rho |\Delta p_i|,qquad
 \operatorname{dist}_\infty(\phi(p),\phi(p'))\le C|\Delta p_i| .
 \tag{5}
$$
相位估计用模至少为 $1/2$ 时的单位相位差界，再用圆距离至多为弦长的 $\pi/2$ 倍。固定 $q$ 时，$r,\phi$ 对 $(p,\chi)$ 积连续。随 $q$ 变化时，原样本在 Hilbert 范数中连续，$S(q)^*$ 在该空间的连续性和逐坐标非消失也给出联合积连续性。切向列可取 $r=0$、$\phi=\chi$，故同一估计适用。

## 4　盒内反解与原抽样直线上的坏窗

仍固定 $q,\chi$，用第 2 节的切片延拓求解
$$
 \eta(p)=p+r(p)-g(\phi(p);q,\eta(p)) .
 \tag{6}
$$
当 $C\rho+C\gamma<1/4$ 时右端把 $X^+$ 送入自身。因 $d\le\|\cdot\|_\infty\le\|\cdot\|_1$，(3) 使它在 $d$ 上以常数 $c<1$ 收缩。其唯一不动点随 $p$ 积连续，因为 Picard 迭代积连续且一致收敛。若 $\eta(p)\in G_q$，则 (6) 使用的就是原图，故瞬时物理点落在该好图上。反过来，落在某张好图上就为 (6) 给出一个好参考不动点，因而其参数是 $\eta(p)$。

设 $p,p'$ 只在第 $i$ 坐标不同。用 (3) 和 (5) 比较 (6) 的两端，得到
$$
 (1-c)d(\eta(p),\eta(p'))
 \le(i^{-2}+C\rho+C\gamma)|\Delta p_i| .
$$
再对 $\eta-p$ 作差，得到
$$
 \|\Delta(\eta-p)\|_1
 \le C(\rho+c+\gamma)|\Delta p_i|\le\tfrac12|\Delta p_i| .
 \tag{7}
$$
最后一步由先缩小 $c$、再缩小扰动取得。(7) 控制的是单个抽样坐标改变时的差列。

对任意 $k\ne0$，选使 $K_k=\max_l |k_l|a_l$ 取得最大值的指标 $i$。固定原抽样的所有其他坐标，沿这一条 $p_i$ 直线令 $\Lambda_k(p)=k\cdot\Omega(q,\eta(p))$。由 (7)，
$$
 |\Delta\Lambda_k-k_i a_i\Delta p_i|\le\tfrac12 K_k|\Delta p_i| .
$$
所以 $\Lambda_k$ 有固定的割线符号，且割线斜率的模至少为 $K_k/2$。该模式违反 (1) 的原抽样窗口径至多 $4\gamma/(K_k\mathfrak D_*(k))$。此长度界对固定的其他坐标、$q$ 和原相角一致。 Fubini 后再对可数的模式取并集。由 $K_k j(k)^8\ge1$，在 $n\le L(k)<n+1$ 的壳上，坏概率之和至多 $4\gamma/(1+n)^2$，因为候选模式至多为 $M(n+1)$。全列补概率遂为 $O(\gamma)$。这个估计逐条实际抽样直线进行。

## 5　联合物理好集

对真正的联合参考好集，$Y_{q,\eta}(\psi)$ 对 $(q,\eta,\psi)$ 连续。其归一化作用量有统一界，故从积连续性和统一平方尾界得到 Hilbert 连续性。加上 $S(q)$ 的连续性，紧集
$$
 \{(q,S(q)Y_{q,\eta}(\psi)):
       q\in\mathcal Q,\ \eta\in G_q,\ \psi\in\mathbb T^{\mathbb N}\}
$$
给出原法向物理好集，故可取其与采样集的 Borel 交。切向好集同理。实际切向采样 $z$ 的块作用量 $q_g(z)=\sum_{j\in B_g}|z_j|^2/2$ 连续取值于 $\ell^1$，且落在 $\mathcal Q$。连续性由有限头及 $\sum_{j>N}a_j^{\rm t}\to0$ 的一致尾界给出。因此同时要求切向样本好、以及 $(q(z),u)$ 落在法向紧好集，定义了联合 Borel 事件。这里联合事件由真实好图确定，各固定 $q$ 的辅助延拓只为证明各条条件概率界。

固定实际切向样本后，用其 $q(z)$ 在原法向作用量盒抽样，补概率至多 $C\gamma_{\rm n}$。切向补概率至多 $C\gamma_{\rm t}$，两者由联合事件上的 Fubini 和并集界相加。取两个 $\gamma$ 为足够大的固定倍数乘 $\sqrt{|\varepsilon|}$，得到平方根补概率。零扰动时两列的非共振例外是可数个零长度切片，直接得到满概率。任意已抽到的双列好样本可按[整图接合](full-embedding.md)的相位恢复放到原自治联合环面。
