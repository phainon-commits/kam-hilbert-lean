# 角模计数的精确熵判据

设 $b_j\ge1$，且每个有限权重次水平集只含有限个指标。记 $b_j^*$ 为非减重排，定义
$$
L(k)=\sum_j b_j|k_j|,\qquad
M(t)=\#\{k\in\mathbb Z^{(\mathbb N)}:L(k)\le t\},
$$
其中 $\mathbb Z^{(\mathbb N)}$ 是有限支撑整数列。$M(t)$ 有限，且重排权重不改变其值。以下三个条件等价。
$$
\begin{aligned}
&\int_1^\infty\log(1+M(t))\,\frac{dt}{t^2}<\infty,\\
&\sum_{j\ge2}\frac{\log j}{j b_j^*}<\infty,\\
&\sum_{n\ge1}\frac{4^n}{b^*_{j_n}}<\infty,
\qquad j_n=\lceil\exp(2^n)\rceil .
\end{aligned}
$$
这个准则给出[有界余项截断迭代](endpoint-kam.md)中角模计数项的精确积分判据。随后还将说明，在频率按重排秩至多多项式增长时，它是实际裸同调逆满足同一积分条件的必要条件。

## 1　权重级数与双指数采样

在块 $j_n\le j<j_{n+1}$ 上，$b_j^*$ 介于 $b^*_{j_n}$ 与 $b^*_{j_{n+1}}$ 之间。对 $(\log x)/x$ 比较和与积分，且用 $\log j_n=2^n+O(1)$，得到
$$
\sum_{j_n\le j<j_{n+1}}\frac{\log j}{j}\asymp 4^n .
$$
右侧来自原函数 $(\log x)^2/2$，比较常数与 $n$ 无关。故块内加权和在 $c4^n/b^*_{j_{n+1}}$ 和 $C4^n/b^*_{j_n}$ 之间。对下界作一步移位，仅改变固定因子 $4$。这就证明了两个级数条件等价。

## 2　熵积分的上界

按秩使用 $b_i^*$。对 $t\ge1$，前 $\lfloor\sqrt t\rfloor$ 个坐标中，每个整数位的绝对值至多 $t$。这部分的计数至多 $(2\lfloor t\rfloor+1)^{\lfloor\sqrt t\rfloor}$。后面的秩使用
$$
H(t)=\sup_{i>\sqrt t}\frac{\log(\mathrm e i)}{b_i^*}.
$$
每个尾部模式若满足 $L(k)\le t$，就有
$$
\sum_{i>\sqrt t}\log(\mathrm e i)|k_i|\le tH(t).
$$
对所有尾部有限支撑模式使用权 $\prod_i(\mathrm e i)^{-2|k_i|}$。其总和有一个与 $t$ 无关的上界，因为
$$
\sum_{k\in\mathbb Z^{(\mathbb N)}}\prod_i(\mathrm e i)^{-2|k_i|}
=\prod_{i\ge1}\frac{1+(\mathrm e i)^{-2}}{1-(\mathrm e i)^{-2}}<\infty.
$$
先在有限坐标盒上分解，再对非负和取极限，即得等式。乘积收敛由对数各项为 $O(i^{-2})$ 得到。每个满足尾部预算的模式具有至少 $\exp(-2tH(t))$ 的权。因此，合并前部与尾部的计数，有
$$
\log(1+M(t))\le C\bigl(1+\sqrt t\log(\mathrm e+t)+tH(t)\bigr).
$$
头两项乘 $t^{-2}$ 可积。为积掉最后一项，令 $s=\log t$，记 $h_m=2^m/b^*_{j_m}$。当 $2^{n+1}\le s<2^{n+2}$ 时，$i>\sqrt t$ 蕴含 $i\ge j_n$。将这些 $i$ 按 $j_m\le i<j_{m+1}$ 分块，有
$$
H(e^s)\le C\sup_{m\ge n}h_m.
$$
于是所需尾积分受 $\sum_{n\ge1}2^n\sup_{m\ge n}h_m$ 控制。交换非负和得到
$$
\sum_{n\ge1}2^n\sup_{m\ge n}h_m
\le\sum_{m\ge1}h_m\sum_{n=1}^m2^n
\le 2\sum_{m\ge1}2^mh_m .
$$
右端正是双指数采样级数的固定倍数。有限的初始 $s$ 区间也有界，因为有限头项有界，剩余秩上的上确界同样受可和级数控制。

## 3　熵积分的下界

令 $A_n=\exp(2^{n-2})$、$B_n=\exp(2^{n-1})$。满足 $b_{j_n}^*>A_n$ 的那些 $n$，对采样级数的贡献至多 $\sum_n4^n/A_n<\infty$。只需考察 $b_{j_n}^*\le A_n$ 的指标。对 $A_n\le t\le B_n$，置 $r=\lfloor t/b_{j_n}^*\rfloor$。此时
$$
\frac{t}{2b_{j_n}^*}\le r\le t\le B_n,\qquad
\log(j_n/r)\ge2^{n-1}.
$$
在前 $j_n$ 个坐标中任选 $r$ 个，将它们的系数取为 $1$，其余取零，便得到质量至多 $rb_{j_n}^*\le t$ 的不同模式。因此
$$
M(t)\ge\binom{j_n}{r}\ge(j_n/r)^r .
$$
最后的组合估计只需在乘积公式中逐因子使用 $(j_n-l)/(r-l)\ge j_n/r$。于是
$$
\int_{A_n}^{B_n}\log(1+M(t))\,\frac{dt}{t^2}
\ge\frac{2^{n-2}}{b_{j_n}^*}\log(B_n/A_n)
=\frac{4^{n-2}}{b_{j_n}^*}.
$$
这些积分区间的内部互不相交。熵积分有限，就迫使其余采样项可和，完成充要性。

## 4　多项式频率增长下裸同调逆的必要条件

令 $\Omega_i^*$ 是与 $b_i^*$ 同时重排的频率，假设对某个有限 $\nu\ge0$ 有 $|\Omega_i^*|\le C i^\nu$。记 $J^*(t)=\#\{i:b_i^*\le t\}$。实际裸逆的对数记为
$$
g(t)=\sup_{0<L(k)\le t}\log^+\frac1{|k\cdot\Omega|}.
$$
空上确界取零。若出现精确共振，则其倒数视为无穷，对应的 $g$ 在尾部为无穷。以下估计可直接在没有精确共振的情形证明。

先控活动秩。取固定整数 $q>\nu+1$。写 $J=J^*(t)$，当 $J\ge2q$ 时，取前 $J$ 个秩中所有 $q$ 元子集的频率和。这些数都在 $[-qC J^\nu,qC J^\nu]$ 内，数目至少 $c_q J^q$。两个不同子集若有同一频率和，就给质量至多 $2qt$ 的非零精确共振。否则将频率和排序，相邻的最小差至多 $C_q J^{\nu-q}$。同一差由两个指标向量相减得到，质量仍至多 $2qt$。故 $g(2qt)\ge(q-\nu)\log J-C_q'$。对 $J<2q$ 只需付固定常数。两种情况合并为
$$
\log(1+J^*(t))\le C_q''(1+g(2qt)).
$$

再控全部模式。$L(k)\le t$ 蕴含支撑在前 $J^*(t)$ 个秩，并且 $\sum_i|k_i|\le t$。因而这些模式的频率值都在
$$
[-Ct(1+J^*(t))^\nu,\ Ct(1+J^*(t))^\nu]
$$
中。两个不同模式的差质量至多 $2t$，在无精确共振时频率间隔至少 $e^{-g(2t)}$。在这个实区间装入全部 $M(t)$ 个频率值，得到
$$
M(t)\le 1+2Ct(1+J^*(t))^\nu e^{g(2t)}.
$$
取对数并代入活动秩估计，得
$$
\log(1+M(t))\le C\bigl(\log(\mathrm e+t)+g(2qt)\bigr).
$$
固定倍数伸缩保持 $t^{-2}\,dt$ 积分的有限性。于是，在重排频率满足多项式增长的前提下，
$$
\int_1^\infty g(t)\,\frac{dt}{t^2}<\infty
\quad\Longrightarrow\quad
\sum_{j\ge2}\frac{\log j}{j b_j^*}<\infty .
$$

权重已经单调时，原指标上的多项式谱增长就是这里的重排秩条件。对非单调权重，须检验重排后的频率，因为原指标上的增长界未必在重排后保留。特别地，若非减权在大指标上同阶于 $[\log(\mathrm e j)]^2[\log\log(\mathrm e^{\mathrm e}j)]^p$，则 $b_{j_n}^*\asymp4^n n^p$。熵积分有限当且仅当 $p>1$。当 $p\le1$ 时，任何满足上述秩增长的频率都无法让实际裸逆满足这个积分条件，包括无精确共振的频率。

这个必要性给出裸同调逆的截断积分预算下的反演障碍。关于原非线性方程是否存在不变环面，还需要相应方程的独立论证。[重排非共振窗](rank-windows.md)将用重排秩处理参数排除。


任一有限角模集合只需使用其支撑的有限并。把所有频率限制在 $[-B,B]$，若非零差模的绝对频率倒数均不超过 $R$，则标签数减一至多为 $2BR$。对应的有限计数引理为 `KAMEntropy.mode_card_of_inverse_bound`。该命题同时显式要求非零差模不共振。