# 两列振子同时非零的全维自治 KAM 定理

[能量稳定](energy-stability.md)允许一般法向耦合，给出偏离零截面后的时间窗。现在考虑另一类有对称性的自治 Hamilton 量。两列振子都可以有无穷多个实际非零分量，都带非线性扭转。将利用守恒量选取法向本征基，精确恢复两列振子之间的相位反馈。这里“全维”指两列各有一个角对应每个坐标，全部角同时出现在不变环面上。

## 1　物理 Hamilton 量

本章起两列空间均从 $1$ 编号。写 $\mathfrak h=\ell^2(\mathbb N;\mathbb C)$，$A=\operatorname{diag}(l^2)$，$W=\operatorname{diag}(1+l)$。切向变量为 $z$，第二列物理变量为 $u$。将切向编号分成不交的非空组 $B_g$，组数可有限或可数，单组可无限。记 $g(j)$ 为 $j$ 所在的组，定义
$$
 I_j(z)=|z_j|^2/2,\qquad q_g(z)=\sum_{j\in B_g}I_j(z),\qquad
 (\mathcal R_\chi z)_j=e^{i\chi_{g(j)}}z_j .
$$
$q$ 取值于实 $\ell^1$。第一列具有组旋转对称性，
$$
 H_t(z)=\sum_{j\ge1}\big(j^2 I_j(z)+I_j(z)^2/2\big)+\varepsilon P_t(z),
 \qquad P_t(\mathcal R_\chi z)=P_t(z) .
$$
允许只有一个组，此时只要求共同相位对称。

对第二列取 $T(q)=A+\varepsilon V(q)$，其中 $V$ 为 Hermitian 双侧临界阶矩阵函数。记 $S(q)$ 为[静态消去](full-symplectic.md)给出的近恒等酉本征基，
$$
 S(q)^*T(q)S(q)=\operatorname{diag}(\mu_l(q)),\qquad
 J_l(v)=|v_l|^2/2 .
$$
将两列通过以下方式接合，
$$
 \begin{aligned}
 H_n(q,v)&=\sum_{l\ge1}\big(\mu_l(q)J_l(v)+J_l(v)^2/2\big)
                         +\varepsilon P_n(q,v),\\
 \mathscr H(z,u)&=H_t(z)+\alpha H_n(q(z),S(q(z))^*u),
                   \qquad 1\le\alpha\le2 .
 \end{aligned}
 \tag{1}
$$
这里 $\alpha$ 乘整个第二列能量。$H_n$ 的二次部分回到物理变量后为 $\langle u,T(q)u\rangle/2$。四次扭转中的 $J_l$ 是物理向量在第 $l$ 条本征线上的投影模方的一半。**扭转施加在瞬时本征作用量上。** 这一结构允许 $P_n$ 再含不同本征线之间的非线性角耦合。$V,P_n,S$ 不依赖 $\alpha$。

## 2　可核对的条件

设 $a_j=j^{-8}$、$b_j=\log^2(e j)[\log\log(e^e j)]^p$，$p>1$，两列使用同样的权。记 $C_g=\sum_{j\in B_g}a_j$。在实 $\ell^1$ 中，盒
$$
 \mathcal Q=\{q:C_g/2\le q_g\le5 C_g/2\}
$$
是紧的，因为其尾绝对和一致趋零。$V$ 在该盒的一个开邻域解析，取值于 $\mathcal P_W$。在小 $\varepsilon$ 下可以对全盒统一作静态消去，且 $\mu_l=l^2+O(|\varepsilon|(1+l))$。

对 $P_t,P_n$ 要求[固定频率振子](bruno.md)的第一类物理和净角条件。参考参数箱扩大到 $[-1/4,5/4]^{\mathbb N}$，实际抽样箱不变。$P_n$ 关于 $(q,v)$ 联合实解析，允许随 $\varepsilon$ 变化，全部预算和所需物理邻域一致。设 $N=|\mu+\nu|_1$，$J$ 为最大活动指标，空支撑取 $1$。对某个 $h>0$ 要求
$$
 \sum_{\mu,\nu} C_{\mu\nu}\,128^N J^{50}
     e^{2hL(\mu-\nu)}
     \prod_j a_j^{(\mu_j+\nu_j)/2}<\infty,\qquad
 L(k)=\sum b_j|k_j|.
 \tag{2}
$$
这里 $C_{\mu\nu}$ 控制对应系数绝对值，第二列还同时控制该系数对 $q$ 的 Fréchet 导数在 $\ell^\infty$ 中的范数。要求在实工作域内这些级数确实等于相应函数及其参数导数。

扩大参数盒后 $I_j^0/a_j\in[3/4,9/4]$，图和求导所用复作用量偏移总量仍可取至多 $3a_j/8$，相对半径至多 $1/2$。因此平方根二项级数的绝对和及其一次差商统一受控。具体地，忽略参数差时每个根因子至多 $2\sqrt{2\cdot9/4}\sqrt{a_j}$，角因子至多 $e^{3/8}$，合计小于 $8\sqrt{a_j}$。一次参数差商只需再给一个因子乘 $C J^2$，用乘积差公式对位置求和。三次场微分所需 Cauchy 界仍按第 25 章取，$6\cdot8+2=50$。所有次数的固定多项式损失均由 (2) 的指数余量吸收。下文两套迭代取 $\gamma_t,\gamma_n$ 各为充分大的固定倍数乘 $\sqrt{|\varepsilon|}$。此处有两组非线性扭转，第二个尺度也按平方根取。

最后规定一条原物理抽样用的本征向量条件。令 $D_a=\operatorname{diag}(\sqrt{a_j})$，按矩阵元定义 $R=D_a^{-1}(S(q)^*-\mathbf1)D_a$。要求对 $q\in\mathcal Q$ 一致有
$$
 \sup_l\sum_j |R_{lj}|+\sup_j\sum_l|R_{lj}|\le C|\varepsilon| .
 \tag{3}
$$
这不要求对两个指标同时绝对可和。临界双侧界本身没有给出 (3)，故须核对。若直接按瞬时本征坐标抽样，构造联合环面和估算本征盒上的概率都不需要 (3)。

## 3　主结论

**双列全维定理。** 固定两列任意实际相角，在原物理坐标分别独立均匀抽取
$$
 I_j(z_0)\in[a_j,2a_j],\qquad |(u_0)_l|^2/2\in[a_l,2a_l].
$$
在上述条件和 $0<|\varepsilon|<\varepsilon_0$ 下，有一个与 $\alpha$ 无关的紧好集，其产品概率至少为 $1-C\sqrt{|\varepsilon|}$。在此集合上有以下结论。

**全时间运动。** 通过每个初态有一张两列角的紧嵌入环面。对每个 $\alpha\in[1,2]$ 它都不变。原物理解唯一、全时间存在，在两列的 $D(A)$ 中连续，在两列的 $\mathfrak h$ 中连续可微。每个物理坐标在全部时间均非零，振幅在固定正倍数的 $\sqrt{a_j}$ 之间。有限角切向量的闭线性张成是实 Hilbert 辛空间中的 Lagrange 子空间。

**联合角速度。** 同一参数化将流化为平移，速度写为
$$
 (\omega+\alpha\nu^\uparrow,\alpha\Omega),\qquad
 \omega_j=j^2+a_j(1+\xi_j),\quad
 \Omega_l=\mu_l(q)+a_l(1+\eta_l).
$$
$\nu^\uparrow_j$ 为第 $g(j)$ 组相速修正的平均系数。从每个好初态出发，至多可数个 $\alpha$ 可能有非零有限整数关系，其余 $\alpha$ 均给出整张环面的 Haar 等分布。再独立均匀抽 $\alpha$，有联合概率至少 $1-C\sqrt{|\varepsilon|}$ 的紧子集满足定量的联合 Bruno 条件。两列相角也可以任意联合抽样，只须独立于作用量及所抽的 $\alpha$。

**预先指定速度。** 若各组有[同组补偿](full-fixed.md)规定的备用指标，且切向预算 (2) 中 $J^{50}$ 可加强为 $J^{56}$，则对每个预先固定的 $\alpha\in[1,2]$，仍有概率至少 $1-C\sqrt{|\varepsilon|}$ 的紧子集满足联合 Bruno 条件并等分布。常数对 $\alpha$ 一致，子集可以变化。例如单一无限组、按奇偶分组及按二进赋值分组均允许。

证明依次给出[精确辛变换](full-symplectic.md)、[两张整图的接合](full-embedding.md)、[原物理坐标切片](full-sampling.md)、[闭切空间与合频](full-frequencies.md)及[固定速度结论](full-fixed.md)。无扰动时可直接取两张裸整图，各坐标非零。对每个固定 $\alpha$，任意非零整数关系沿某个活动作用量坐标有非零斜率，排除可数个零概率事件即可。

