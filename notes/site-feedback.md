# 原位置扭转与两列之间的相位反馈

这里把[原坐标扭转定理](site-theorem.md)接入两列振子。主要变化是瞬时本征坐标的酉矩阵已替换成非线性辛变换。若仍直接沿用线性框架的相位公式，会遗漏一个原函数的参数导数。

## 1　双列物理模型

用 $x$ 表示第一列、$u$ 表示第二列，均从 $1$ 编号。第一列取第 80 章的 $H_t$ 与分组守恒量 $q=q(x)$。第二列用第 97 章的原物理 Hamilton 量，记为
$$
 \widehat H(q,u)=\tfrac12\langle u,(A+\varepsilon V(q))u\rangle+
       \tfrac12\sum_j I_j(u)^2+\varepsilon P(q,u).
$$
两列合成
$$
 \mathscr H(x,u)=H_t(x)+\alpha\widehat H(q(x),u),\qquad1\le\alpha\le2 .
 \tag{1}
$$
采用质量盒 $\mathcal Q$ 及其邻域内的一致条件。第一列可以使用第 80 章的对数角权，也可按[定量时间](effective-time.md)的分类选择更快的角权。若要同时得到同一行的定量稳定时间，要求第一列满足第 92 章该行条件，第二列满足第 97 章相应条件。两列的角长度不必相同。

**结论。** 对 (1)，第 80 章的原物理大概率覆盖、两列全维嵌入、双强域与等分布结论都成立。固定 $\alpha$ 时，仍按第 85 章增加同组补偿及切向的 $J^{56}$ 预算。任意幂次和定量稳定性在两列各自满足相应加强预算时成立。两列的四次扭转都在物理位置上。

## 2　依赖质量的非线性辛变换

令 $\Phi(q,v)=\Phi_q(v)$，其中 $\Phi_q$ 为第二列的精确块变换。写 $\lambda_n=-\operatorname{Im}\langle v,dv\rangle/2$，在参数与状态的乘积上置
$$
 \beta=\Phi^*\lambda_n-\lambda_n,\qquad
 \beta[\zeta,h]=\langle\zeta,\beta_q\rangle+\beta_v[h] .
$$
$\beta_q$ 表示一形式的参数分量，而 $\beta_v$ 为状态分量。每个固定 $q$ 下有 $d_v\beta_v=0$，因为 $\Phi_q$ 辛。取原点为心的工作球，令
$$
 L(q,v)=\int_0^1\beta_v(q,tv)[v]\,dt,\qquad
 \Gamma(q,v)=\partial_q L(q,v)-\beta_q(q,v).
$$
闭性使 $D_v L[h]$ 的被积项等于 $\frac{d}{dt}(t\beta_v(q,tv)[h])$，故 $D_v L=\beta_v$，从而
$$
 \beta=dL-\langle dq,\Gamma\rangle .
$$
原点归一及块变换的解析界使 $L$ 和 $\Gamma$ 分别是标量与 $\ell^\infty$ 值实解析函数，$|L|+\|\Gamma\|_\infty\le C|\varepsilon|\|v\|^2$。这是因为 $\Phi_q-\mathrm{id}$ 连同其导数为 $O(|\varepsilon|)$，而 $\Phi_q(0)=0$，每个一形式中的状态因子都给一个 $\|v\|$。若 $\Phi_q$ 为酉线性，$\beta_v=0$，则 $L=0$，所得相位恰为第 81 章的公式。

写 $\mathcal R_\Gamma y=(e^{i\Gamma_{g(j)}}y_j)_j$。取
$$
 \Psi(y,v)=\big(\mathcal R_{\Gamma(q,v)}y,\Phi_q(v)\big),\qquad q=q(y).
$$
第一列对一形式的改变量为 $-\langle q,d\Gamma\rangle$。两列相加，在物理 Hilbert 邻域中得到
$$
 \Psi^*\lambda=\lambda+d\big(L-\langle q,\Gamma\rangle\big).
 \tag{2}
$$
反解时从 $x$ 读出 $q$，然后 $v=\Phi_q^{-1}(u)$，$y=\mathcal R_{-\Gamma(q,v)}x$。逆也是解析的，并与正向映射一样保持图域。故 (2) 给真实的辛变换。

## 3　两个物理环面的接合

记 $H_n(q,v)=\widehat H(q,\Phi_q(v))$。由第一列的组旋转不变性，(1) 经 $\Psi$ 拉回后恰为 $H_t(y)+\alpha H_n(q(y),v)$。在双强域上，
$$
 \dot q=0,\qquad
 \dot v=\alpha X_{H_n(q,\cdot)}(v),\qquad
 \dot y=X_{H_t}(y)+i\alpha F(q,v)^\uparrow y ,
 \quad F=\partial_q H_n .
$$
对 $q$ 求导时保持 $v$ 固定。把 $F$ 限制到第二列的保留图 $Y(\psi)$，在 $J=J(Y(\psi))$ 处有
$$
 F=\sum_j J_j\partial_q\mu_j+
    \sum_b\partial_q N_b(q,J_b)+
       \varepsilon\partial_q\widetilde P(q,Y(\psi)).
$$
第一项用 $\sum(1+j)a_j<\infty$，第二项用[块能量的解析展开](site-stability.md)，第三项用[支撑预算](site-weight.md)的导数版。三项都在正角带上有 $\ell^\infty$ 值 Wiener 界，且参数连续。取 $\nu=\langle F\rangle$ 和 $\partial_\Omega f=F-\nu$ 的零均值解。于是与[两列接合](full-embedding.md)完全相同的直接微分给出
$$
 \begin{aligned}
 \mathcal K(\theta,\psi)&=\Psi(\mathcal R_{f(\psi)}Z(\theta),Y(\psi)),\\
 (\widetilde\omega,\widetilde\Omega)&=(\omega+\alpha\nu^\uparrow,\alpha\Omega).
 \end{aligned}
$$
各单列的强解分别传给两列，微分用 (2) 和图域稠密性识别。第一列的组等变性使拉回后的环面作为集合恰为两张单列环面的积。因而[闭切空间论证](full-frequencies.md)仍成立。

第一列从实际 $x$ 抽样得到好图与 $q=q(x)$。固定它们后，第二列直接使用[原始抽样定理](site-sampling.md)，其内部坐标由 $\Phi_q^{-1}(u)$ 给出，再扣回两项块相位即可恢复第一列角。好图族与真实物理事件紧，故两次条件概率的损失相加给 $O(\sqrt{|\varepsilon|})$。该选择依旧与 $\alpha$ 无关。

速度切片只需要两列各自的小除数下界和倒数权的可和性。若预先固定速度，同组补偿只改变第一列同一组中的两个作用量，保持 $q$ 和第二列物理样本不动，因而 $\Phi_q$、$\Omega$、$\nu$ 全都固定。第 85 章的矩形估计仍适用，合频长度改为第一列的长度加第二列的 $L_\flat$。
 组合计数至多为两个单列计数的乘积，最大指标用两列最大值，故组合权的对数仍满足积分条件。

## 4　不要求裸能量有限的稳定性

原物理第二列仍有静态主部 $T(q_0)=A+\varepsilon V(q_0)$。写
$$
 G(q,u)=\partial_q\left[
        \tfrac{\varepsilon}{2}\langle u,V(q)u\rangle+\varepsilon P(q,u)
                     \right] .
$$
这里固定 $u$ 对参数求导。当 $u\in D(W^{1/2})$，这是连续的 $\ell^\infty$ 值函数。第一列在相互作用表象下由组对称性给出 $q=q_0$。因此可用[静态流](jet-flow.md)的分数域论证解实际第二列，再用 $\alpha\int G$ 的组相位恢复实际第一列。$T(q_0)$ 的线性对角化仍由 $S_b$ 的直和给出，分数域与裸谱一致。$\Phi_q$ 自身也保持这些分数域，因为它逐块保持质量，且同块权比有界。各固定参数导数在这些域上的连续性由同一块估计给出。

具体核对两种相位。对 (2) 之前的一形式等式取外微分，令 $v'=\alpha X_{H_n}$。对任意实 $\zeta\in\ell^1$，在强域上
$$
 \begin{aligned}
 -\langle\zeta,D_v\Gamma[v']\rangle
 &=d\lambda_n\big(D_v\Phi[v'],D_q\Phi[\zeta]\big)\\
 &=\alpha\langle\zeta,F(q,v)-G(q,\Phi_q(v))\rangle.
 \end{aligned}
$$
最后一步用 $D_v\Phi[v']=\alpha X_{\widehat H}$ 和参数链式法则。因此 $\Gamma'=\alpha(G-F)$。右端连续延至 $D(W^{1/2})$，积分式由强解逼近保持。两种坐标遂在整个允许类上给出同一条唯一解。

若初态距参考环面至多 $\delta$，实际质量变化至多 $C\delta$。第一列扣掉物理组相位后使用原中心的稳定估计，第二列直接用[容许参数偏差的稳定性](site-stability.md)。恢复相位不会改变到第一列图的距离。固定中心 $q_*$ 时，第二列在物理空间中的目标是 $\Phi_{q_*}(\mathcal Y)$，第一列每个允许块相位都在第一列图中。于是两张物理图的乘积恰为原联合环面，距离估计可直接相加。

一个实例是把第 86 章的切向系统与[相邻及远距块模型](site-example.md)合并，令后者每块的非对角元从 $1+l$ 改成 $(1+l)(1+q_{g_l})$，其中每个组号可按任意固定次序分配。这样真实的临界二次型随第一列变化，第二列又通过 $G$ 改变第一列相速。对每个固定的相对速度，特别是 $\alpha=1$，两列都能保持全维结论。若同时选用 IIa 或 IIb 的角权，第一列的角系数按对应的第 92 章权选取，第二列按第 97 章权选取即可。

