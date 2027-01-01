# 三次勾股共振的统一分离

[位移链定理](spring-theorem.md)对一般三次相互作用给出 $|\varepsilon|\le c_0\sqrt\eta$ 的范围。对真正的近邻弹簧可以去掉这层依赖。关键是计算线性频率的二阶修正。它在所有勾股三元组上都有确定的符号和统一的下界。

## 1　振幅一致的定理

用原物理变量 $z_j=x_j+i y_j$ 写出 $P$ 的三次齐次部分 $P_3$。称一个三次单项为勾股项，若其净角 $k$ 满足 $k\cdot(j^2)_j=0$。除交换位置和取共轭外，它形如
$$
 z_a z_b\bar z_c,\qquad a^2+b^2=c^2.
$$
假定 $P_3$ 的这些系数全部为零。除此之外仍只要求第 120 章式 (2) 的解析直径界。这里的条件直接对**原物理势**提出。

**振幅一致定理。** 在上述假设下，存在 $\eta_0,\varepsilon_0,C>0$。任取
$$
 0<\eta\le\eta_0,\qquad 0<|\varepsilon|\le\varepsilon_0,
$$
第 120 章的环面、强解及等分布结论成立，原作用量抽样的覆盖概率至少为
$$
 1-C\sqrt{|\varepsilon|}.
 \tag{1}
$$
常数同时独立于 $\eta,\varepsilon$ 及预先固定的所有相角。允许 $\eta$ 比耦合强度的任意正幂都小。

例如
$$
 P=\sum_j f_j(x_{j+1}-x_j)
$$
可以含有每根弹簧的三次势。这里 $f_j$ 从三次起，在同一复盘上解析且一致有界。由于每个单项至多涉及两个位置，勾股系数自动为零。事实上，正整数勾股三元组的斜边大于另两边，两直角边也不相同，否则 $\sqrt2$ 将是有理数。因此 (1) 同样适用于每个三次单项至多用两个位置的任意 $P_3$，不限于相邻位置。

## 2　漂移系数的初等有理界

由[位移弹簧链的谱](spring-linear.md)式 (7)，定义
$$
 \begin{aligned}
 f(s)&=\frac{4s^4(s+1)^2}{(s+1)^4-s^4},\qquad
 d_j=\frac{f(j)-f(j-1)}{2j^2},\\
 \mu_j&=j^2-\varepsilon^2 d_j+R_j,\qquad
                  \sup_j|R_j|\le C|\varepsilon|^3.
 \end{aligned}
 \tag{2}
$$
这里 $f(j)=b_j^2/g_j$，$b_j,g_j$ 用第 121 章的记号。对 $s\ge0$ 作多项式除法得
$$
 \begin{aligned}
 f(s)&=s^3+\tfrac12s^2-\tfrac34s+c(s),\\
 c(s)&=\frac{6s^3+10s^2+3s}{4(4s^3+6s^2+4s+1)} .
 \end{aligned}
$$
逐项比较分子分母，$0\le c(s)\le1/2$。所以
$$
 3j^2-2j-\tfrac34\le f(j)-f(j-1)
                 \le 3j^2-2j+\tfrac14 .
$$
对 $j\ge3$，左端至少为 $2j^2$，右端小于 $3j^2$。即
$$
 1\le d_j\le3/2\qquad(j\ge3).
 \tag{3}
$$

设 $1\le a\le b<c$ 且 $a^2+b^2=c^2$。由 $a^2=(c-b)(c+b)\ge2b+1\ge2a+1$，可知 $a\ge3$。于是
$$
 d_a+d_b-d_c\ge\tfrac12 .
$$
选扰动门槛使 $\sup_j|R_j|\le\varepsilon^2/12$。对第一个勾股三元组以及任意高的勾股三元组，统一有
$$
 \mu_a+\mu_b-\mu_c\le-\varepsilon^2/4 .
 \tag{4}
$$
其余所有三次组合的裸频差都是非零整数，与实际频差相差至多 $3\sup_j|\mu_j-j^2|$。故实际频差的模至少为 $1/2$。这两条估计都不限制组合直径。

## 3　危险项的系数也有两次小量

记 $\mathcal S_\varepsilon$ 为第 121 章的实线性辛变换，$\mathcal U$ 为[单点等面积变换](spring-oscillator.md)。它们将原坐标写成新坐标的函数。$\mathcal U$ 在原点的导数是恒等，且从三阶起修正。第 123 章开始处余项的三次部分因此恰为
$$
 Q_3=\varepsilon P_3\circ\mathcal S_\varepsilon.
$$
这是因为已对角化的线性项及原四次势在 $\mathcal U$ 下没有三次项。记 $\mathcal P$ 为勾股单项的系数投影。按假设 $\mathcal P P_3=0$。利用第 121 章线性变换的指数矩阵界，乘积差分中的每一项至少含有一次 $\mathcal S_\varepsilon-1$。在稍小的固定锚定系数范数中得到
$$
 \begin{aligned}
 \|\mathcal P Q_3\|&=
 |\varepsilon|\big\|\mathcal P(P_3\circ\mathcal S_\varepsilon-P_3)\big\|
                       \le C|\varepsilon|^2,\\
 \|(1-\mathcal P)Q_3\|&\le C|\varepsilon|.
 \end{aligned}
 \tag{5}
$$
直接删去部分系数不会增大绝对和。式 (4) 与 (5) 说明，消去全部三次项所需的生成元有一致界，但未必随扰动趋于零。下一章将[按振幅选取消去范围](spring-uniform.md)，以免误用这个一致界。

