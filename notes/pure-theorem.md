# 平方谱与固定临界耦合的全维定理

考虑左端固定的半无限链。$z_0=0$ 仅用作边界记号。最简单的具体方程是
$$
 \begin{aligned}
 -i\dot z_j={}&(j^2+|z_j|^2/2)z_j+
       \varepsilon\big((j-1)z_{j-1}+jz_{j+1}\big)\\
    &+\varepsilon\big(3\bar z_j^2\bar z_{j+1}+\bar z_{j-1}^3\big),
        \qquad j\ge1.
 \end{aligned}
 \tag{1}
$$
谱精确取平方数。每条相邻边的二次和四次系数一开始就固定。**对每个充分小的非零实 $\varepsilon$**，可以只在原始振幅中抽样，得到全维环面。这里不再选取随机的对角位移，也不排除一组扰动强度。

## 1　较一般的表述

令 $A_0=\operatorname{diag}(j^2)$，$V_{j,j+1}=V_{j+1,j}=j$，其余元为零。取
$$
 H=\tfrac12\langle z,(A_0+\varepsilon V)z\rangle
      +\tfrac12\sum_j I_j^2+\varepsilon P(z,\bar z),
       \qquad I_j=|z_j|^2/2 .
 \tag{2}
$$
$P$ 可取第 105 章式 (3) 那一整类局域实多项式。其固定次数下界为四，上界有限，各单项系数至多为 $C\exp(-\kappa d)$，$d$ 是全部出现位置的直径。无需守恒总质量。式 (1) 取 $P=\operatorname{Re}\sum_j z_j^3z_{j+1}$。

固定 $p>2$，仍取
$$
 \begin{gathered}
 L_j=\log(ej),\qquad \ell_j=\log(eL_j),\qquad \sigma_j=L_j\ell_j^p,\\
 a_j=e^{-8(\sigma_j-1)},\qquad r_j=\sqrt{a_j}.
 \end{gathered}
$$

**平方谱定理。** 存在 $C_0,\varepsilon_0>0$。对每个 $0<|\varepsilon|<\varepsilon_0$ 和每列预先固定的原位置相角 $\chi$，取
$$
 z_j(0)=\sqrt{2a_j(1+s_j)}e^{i\chi_j},
 \qquad s_j\ \text{独立且均匀分布于}\ [0,1].
$$
在 $s$ 的积空间内，至少有概率 $1-C_0\sqrt{|\varepsilon|}$ 的紧集具有以下性质。

每个这样的初态在一张紧嵌入的全维不变环面上，所有原物理位置在整张环面上的振幅均为 $\asymp r_j$。由有限角导数闭张成的实 Hilbert 子空间等于自身的辛正交补。运动为唯一全时强解，连续于 $D(A_0)$，连续可微于 $\ell^2$。在底角上它化为平移，速度为
$$
 \Omega_j=\mu_j+a_j(1+\xi_j),\qquad -1/4\le\xi_j\le5/4 ,
$$
$\mu_j$ 是 $A_0+\varepsilon V$ 的第 $j$ 个本征值。每一条这样的轨道都按底角的 Haar 推前概率等分布。

同一论证允许用别的自伴线性部分代替 $A_0+\varepsilon V$。充分条件是强域相同，存在按 (3) 所述的酉对角化，
$$
 |(S-1)_{ij}|\le C|\varepsilon|e^{-c|i-j|},\qquad
 |\mu_j-j^2|\le 1/8 .
 \tag{3}
$$
对原式 (2)，下一章会从固定三对角矩阵直接推出这两条界。

## 2　四次以后仍有共振

对四次项，两个位置之和与平方和一旦都相同，两对位置便相同。由此可以在所有高位置消去短距离的非零角四次项。但到六次已经有
$$
 0+4+5=1+2+6,\qquad 0^2+4^2+5^2=1^2+2^2+6^2 .
$$
两边都平移 $n$ 后仍成立。不能把这个四次论证重复到所有次数。

更具体地，在 (3) 允许的 $\mu_j=j^2$ 情形，令 $k^{(n)}$ 在左侧平移后的位置取 $1$，在右侧平移后的位置取 $-1$。对任何上述参考标签都有
$$
 |k^{(n)}\cdot\Omega|\le 14a_n .
$$
相应[角长度](pure-count.md)是 $\lambda_n\sim6\sigma_n$，故裸逆在这些模式上至少为 $\exp(c\lambda_n)$。由于 $\lambda_{n+1}/\lambda_n\to1$，即使不存在精确共振，裸逆的对数也不能满足该长度下的 Bruno 积分。

## 3　用位置的实际速度控制反演

这里把每个位置的作用量校正按 $a_i$ 归一化。四次正规化之后，旋转以外的方程在第 $i$ 行还带有一个小因子 $a_i$。反演不再只估 $1/(k\cdot\Omega)$，而估
$$
 \frac{a_i}{k\cdot\Omega}.
$$
当频率组合集中在很高的位置，而输出 $i$ 很低时，分子也可能不够小。[标记直径](pure-algebra.md)把输出和输入位置一起计入截断。对于横跨远距离的项，原有的空间衰减控制半径比的损失。

证明从[四次变换](pure-quartic.md)出发。接着对[归一化场](pure-field.md)作[带权辛迭代](pure-newton.md)，最后在[实际位置](pure-physical.md)反解。这个论证与第 105 章的另一条路线有区别。那里对更一般的临界矩阵给出几乎处处的结论，这里用固定链特有的有界二次谱偏移换取所有充分小扰动下的结论。

