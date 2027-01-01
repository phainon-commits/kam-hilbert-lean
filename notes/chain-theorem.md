# 临界耦合整链上的全维 KAM 定理

现在让线性耦合沿全部相邻边传递。每条边的耦合元都可以随编号线性增长，四次项也可以跨越每一对邻居。问题是在这个系统的**原物理位置**上给定所有初相，再看哪些作用量初值位于全维环面上。

[二元块方法](site-pair.md)依靠单个相对角，不能直接用于整条链。这里用谱的局部非共振条件换取逐位置增长的正规化阶数。相应的高位振幅比前章更小。下述结论与第 97 章各有适用范围。

## 1　方程与抽样

在 $\ell^2(\mathbb N;\mathbb C)$ 上从 $1$ 编号。令 $A_\tau$ 的对角元为 $j^2+\tau_j$，$|\tau_j|\le 1/4$，$V$ 为 Hermitian 矩阵。取 $C,\kappa>0$，假定
$$
 |V_{ij}|\le C(1+\min(i,j))e^{-\kappa|i-j|}.
 \tag{1}
$$
取 $I_j=|z_j|^2/2$，$T(z)=\tfrac12\sum_j I_j^2$。研究
$$
 H(z)=\tfrac12\langle z,(A_\tau+\varepsilon V)z\rangle
        +T(z)+\varepsilon P(z,\bar z),\qquad
 \dot z=i\nabla H(z).
 \tag{2}
$$
梯度用实内积，强域是 $D(A_\tau)$。$P$ 为实值多项式，允许可数多项，次数在 $4$ 到固定的 $m_*$ 之间。对一个单项 $z^\alpha\bar z^\beta$，用 $S=\operatorname{supp}(\alpha+\beta)$ 记全部出现的位置，$d=\max S-\min S$。要求其系数满足
$$
 |P_{\alpha\beta}|\le C e^{-\kappa d}.
 \tag{3}
$$
例如可以在每个 $j$ 处都取 $\operatorname{Re}(z_j^3z_{j+1})$，不必保持整体相位或局部质量。取定次数、最小位置与直径 $d$，位置和符号的选择数至多为 $C_{m_*}(1+d)^{m_*}$。对每组固定偏移，将两个因子用 Cauchy--Schwarz 求和，其余用上确界，最后对 $d$ 求和。这同时证明 (3) 给出连续多线性形式，从而 $P$ 与 $\nabla P$ 在底层 Hilbert 空间实解析。

固定 $p>2$，设
$$
 \begin{aligned}
 L_j&=\log(ej),&\quad \ell_j&=\log(eL_j),&
 \sigma_j&=L_j\ell_j^p,\\
 b_j&=L_j\sigma_j,& \rho_j&=L_j\ell_j^{3/2},&
 a_j&=\exp[-8(\sigma_j-1)] .
 \end{aligned}
 \tag{4}
$$
以下记 $r_j=\sqrt{a_j}$，$w_j=1/a_j$。对任意预先固定的实角列 $\chi$，取
$$
 z_j(0)=\sqrt2\,r_j\,e^{i\chi_j}\sqrt{1+s_j},
 \qquad s_j\ \text{独立且均匀分布于}\ [0,1].
 \tag{5}
$$
高位振幅比每个固定的逆幂都小，但比 $\exp[-(\log j)^{1+\eta}]$ 大，后一句对任意固定 $\eta>0$ 在充分大处成立。

## 2　只对低次数的局部组合限制线性谱

用 $\mu_j$ 记 $A_\tau+\varepsilon V$ 中靠近 $j^2+\tau_j$ 的本征值。给定整数 $N$。对有限支撑非零整列 $k$，写 $n=\min\operatorname{supp}k$。假定
$$
 \begin{gathered}
 n\ge N,\qquad \operatorname{diam}\operatorname{supp}k\le b_n,\qquad
 |k|_1\le L_n\\
 \Longrightarrow\qquad |k\cdot\mu|\ge e^{-\rho_n}.
 \end{gathered}
 \tag{A}
$$
条件只用在一次预处理。它对低位置、远距离组合与任意高阶组合都不作统一要求。整图的最终速度还须另行排除全部共振。

**连通链定理。** 给定 (1)、(3) 的常数、$m_*,p,N$。存在 $\varepsilon_0,C_0>0$，对每个满足 (A) 且 $0<|\varepsilon|<\varepsilon_0$ 的系统，在 (5) 中有紧好集，产品概率至少
$$
 1-C_0\sqrt{|\varepsilon|}.
$$
常数与相角列无关。每个好初态在一张紧嵌入的全维不变环面上。全部原物理位置在整张环面上都有 $c r_j\le |z_j|\le C' r_j$。有限角导数的闭张成是底层实 Hilbert 空间的 Lagrange 子空间。解全时存在且唯一，在强域连续，在底层空间连续可微。环面上的运动共轭于积圆上的平移，速度为
$$
 \Omega_j=\mu_j+a_j(1+\xi_j),\qquad -1/4\le\xi_j\le5/4 .
$$
它没有非零有限支撑整数关系。每条轨道对这张环面的 Haar 推前测度等分布。

**固定耦合的推论。** 先固定 $V$ 与 $P$。将 $\tau_j$ 在 $[-1/4,1/4]$ 上独立均匀抽取一次。几乎每个所得的固定 $\tau$ 都有一个 $N(\tau)$。在 $|\varepsilon|\le t$ 中，除去长度对每个 $M>0$ 都是 $O_{\tau,M}(t^M)$ 的集合，在充分小的非零扰动下上述定理成立。这层测度结论只涉及[线性谱](chain-spectrum.md)。给定这样的系统之后，作用量的概率仍由 (5) 计算。文末还给出[对全部小扰动成立的解析族](chain-example.md)。

## 3　证明中三个尺度各做什么

局部共振条件中 $\rho_j=o(\sigma_j)$。一次有限正规化的每个因子至多损失 $\exp(C\rho_j)$，实际振幅可以支付这项损失。允许消去的次数随 $L_j$ 增长，剩余高次项因此能支付 $\exp(c b_j)$ 的角权。对于相隔很远的单项，原来的指数距离衰减提供同样的余量。

若对每个出现的位置都收取 $b_j$，高次单项的预算仍会不足。[局部角长度](chain-entropy.md)允许若干位置合用一次最大的 $b_j$，另计这一组的直径和每处的 $\sigma_j$。因此既可以复合幂级数，又能对全体整数关系使用 Bruno 截断。

接下来依次证明[中点辛变换](chain-midpoint.md)、[复合与余项界](chain-synthesis.md)、[无穷矩阵扭转下的整图](chain-kam.md)和[物理坐标结论](chain-physical.md)。特别要注意，预处理只在随位置缩小的多圆盘中构造。证明强解和物理抽样时都要保留这一限制。

