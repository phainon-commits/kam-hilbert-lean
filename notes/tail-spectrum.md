# 两种连通链的尾谱渐近与有限阶除数

本章处理[裸平方谱链](pure-quartic.md)和[位移弹簧链](spring-linear.md)。固定充分小的实 $\varepsilon\ne0$。先在统一复参数盘中求线性频率在高位置的渐近式，再据此估计有限支撑、次数有界的近块模式。

## 1　统一轮廓与路径展开

用 $\alpha=2,4$ 分别表示两种链，令 $A_\alpha e_i=i^\alpha e_i$。在两种情况下，线性谱问题都是 $A_\alpha+\varepsilon V_\alpha$，其中 $V_\alpha$ 为实对称三对角矩阵，只有相邻条目

$$
 (V_2)_{i,i+1}=i,\qquad (V_4)_{i,i+1}=2i^2(i+1).
 \tag{1}
$$

记圆内本征值为 $\nu_j$，真实频率为 $\mu_j=\nu_j^{2/\alpha}$。因此裸平方谱链取 $\mu_j=\nu_j$，弹簧链取正平方根。

把以 $j^\alpha$ 为中心、半径 $j^{\alpha-1}/2$ 的圆写成无量纲圆 $|w|=1/2$，令

$$
 T_j(\varepsilon)=j^{1-\alpha}(A_\alpha+\varepsilon V_\alpha-j^\alpha),
 \qquad R_j(w,\varepsilon)=(w-T_j(\varepsilon))^{-1}.
$$

若 $i\ne j$，裸对角满足
$|i^\alpha-j^\alpha|\ge |i-j|\max(i,j)^{\alpha-1}$。所以在圆周上，第 $i$ 个裸预解式分母的模至少为
$\tfrac12|i-j|(\max(i,j)/j)^{\alpha-1}$，第 $j$ 个分母的模恰为 $1/2$。由 (1)，$j^{1-\alpha}V_\alpha R_j(w,0)$ 是一致有界的带状矩阵，在任一固定指数 Schur 范数中也有此界。于是对 $|\varepsilon|\le\varepsilon_0$ 的统一复盘，取 $\varepsilon_0$ 足够小，有算子范数收敛的 Neumann 级数

$$
 R_j(w,\varepsilon)=R_j(w,0)
       \sum_{\ell\ge0}\bigl(\varepsilon j^{1-\alpha}V_\alpha R_j(w,0)\bigr)^\ell .
 \tag{2}
$$

此逆作用到 $D(A_\alpha)$，所以轮廓在复参数下仍是共同预解集的一部分。积分所得 Riesz 投影与裸的一维投影的距离为 $O(|\varepsilon|)$，故秩为一。以该投影作用在 $e_j$ 上并归一，在实参数下各圆给出一组正交本征向量。指数 Schur 界给出本征矩阵与恒等的算子距离为 $O(|\varepsilon|)$，故这些向量完备。圆互不相交并按 $j$ 递增排列，这就是[整链谱](chain-spectrum.md)和[弹簧链谱](spring-linear.md)所用的编号，首圆也包括在内。

设 $\Lambda_j=(\nu_j-j^\alpha)/j^{\alpha-1}$，令

$$
 m_{j,a}=\frac{1}{2\pi i}\int_{|w|=1/2} w^a R_j(w,\varepsilon)_{jj}\,dw,
 \qquad a=0,1 .
 \tag{3}
$$

投影的第 $jj$ 元 $m_{j,0}$ 与 $1$ 的差为 $O(|\varepsilon|)$，因此 $m_{j,0}$ 在统一盘内非零。单本征值的轮廓矩等式给出 $\Lambda_j=m_{j,1}/m_{j,0}$。

写 $z=1/j$，将路径上位置写成 $j+u$。裸分母为 $w-D_u(z)$，边权为 $B_u(z)$，其中 $u$ 为相邻边的低端偏移，并且

$$
 \begin{aligned}
 D_u(z)&=\frac{(1+uz)^\alpha-1}{z},\qquad D_u(0)=\alpha u,\\
 B_u(z)&=1+uz &&(\alpha=2),\\
 B_u(z)&=2(1+uz)^2(1+(u+1)z) &&(\alpha=4).
 \end{aligned}
 \tag{4}
$$

式 (2) 的第 $\ell$ 项在 $jj$ 元上是所有从 $0$ 出发并返回 $0$ 的 $\ell$ 步路径之和，每步为 $+1$ 或 $-1$。一条路径的因子是 $\ell$ 个边权及 $\ell+1$ 个裸分母的倒数。对 $\ell<j$，所有路径都未触及半链左端之外，故可先对整数偏移上的全部路径取此有限和，再在 $z=1/j$ 求值。记加入 (3) 轮廓积分后的系数函数为 $a_{\ell,a}(z)$，尚未乘上 $\varepsilon^\ell$。

存在固定 $\delta>0$，使所有 $a_{\ell,a}$ 在 $|z|\le\delta/(\ell+1)$ 上解析，且绝对值至多 $C^{\ell+1}$。确切地，在路径可达的 $|u|\le\ell$ 上，
$|D_u(z)-\alpha u|\le C_\alpha |u|^2|z|$。取 $\delta$ 小，使右端至多 $\alpha|u|/2$。对于 $u\ne0$，这给出分母模的统一下界。对于 $u=0$，分母是 $w$。两种边权也一致有界，路径总数至多 $2^\ell$，即得所需估计。

## 2　任意阶展开与复参数一致性

对固定阶数 $K$，把长度分成 $\ell+1\le\delta j/2$ 与其余两段。对前一段，可在 $z=1/j$ 用 $a_{\ell,a}$ 的 $K$ 阶 Taylor 多项式。由上一节的圆盘估计，逐项的 Taylor 余项至多

$$
 2 C^{\ell+1}\left(\frac{\ell+1}{\delta j}\right)^{K+1}.
 \tag{5}
$$

乘 $\varepsilon^\ell$ 并求和得到 $O_K(j^{-K-1})$，统一于一个较小的闭复盘。每个固定 Taylor 系数的长度 $\ell$ 贡献至多 $C^{\ell+1}((\ell+1)/\delta)^K$，故其 $\varepsilon$ 级数在同一盘解析。补回这些系数在长路径段的尾部只产生指数小量。实际积分 (3) 中的长路径相应由 (2) 的算子几何尾界估计，也为指数小量。因而即使这些长路径会碰到左边界，也已包含在统一余项中。由 (3)，两个矩都有任意有限阶的 $j^{-1}$ 展开，其系数是 $\varepsilon$ 的解析函数。零阶分母系数仍与 $1$ 相差 $O(|\varepsilon|)$，所以商 $\Lambda_j$ 也有这样的展开。

商的零阶项为零。取 $z=0$ 后，各有限路径的因子就是整数格 $\mathbb Z$ 上对角 $\alpha N$ 与常系数相邻耦合 $\varepsilon b_*(S+S^*)$ 的因子，这里 $N e_u=u e_u$，$Se_u=e_{u+1}$，$b_*=1$ 或 $2$。设 $K_*=(b_*/\alpha)(S^*-S)$，则

$$
 [K_*,\alpha N]=b_*(S+S^*),\qquad [K_*,S+S^*]=0 .
$$

移位保持 $D(N)$，故在该共同定义域中
$e^{\varepsilon K_*}\alpha N e^{-\varepsilon K_*}
=\alpha N+\varepsilon b_*(S+S^*)$，亦适用于复 $\varepsilon$。圆 $|w|=1/2$ 只围住本征值 $0$，第一轮廓矩为零。其 Neumann 路径和正是 (3) 的零阶系数，所以 $\Lambda_j=O(j^{-1})$，统一于复盘。

用 $\mu_j=j^2(1+j^{-1}\Lambda_j)^{2/\alpha}$，平方根取在 $1$ 附近的解析支。对每个 $K$ 得到

$$
 \mu_j=j^2+c_0(\varepsilon)+\sum_{s=1}^K c_s(\varepsilon)j^{-s}
           +O_K(j^{-K-1}).
 \tag{6}
$$

所有系数解析，余项在固定小复盘上一致。共轭于 $e_i\mapsto(-1)^i e_i$ 将 $\varepsilon$ 换成 $-\varepsilon$，且保每个围道的标号。故 $\mu_j$ 及 (6) 的各系数均为偶函数。

## 3　首个非恒定项

令 $b_j=(V_\alpha)_{j,j+1}$，$g_j=(j+1)^\alpha-j^\alpha$。对 $j\ge2$，二阶本征值系数为

$$
 [\varepsilon^2]\nu_j=\frac{b_{j-1}^2}{g_{j-1}}-\frac{b_j^2}{g_j}.
 \tag{7}
$$

确切地，用 $m_{j,0}$ 归一投影列，使第 $j$ 坐标为 $1$。一阶本征向量系数在 $i\ne j$ 处等于 $(V_\alpha)_{ij}/(j^\alpha-i^\alpha)$，由一阶本征方程得到。第 $j$ 行的一阶本征值系数为零，再取该行的二阶系数即得 (7)。$j=1$ 只保留右邻项，本节的渐近无需该边界公式。由 (6) 在复盘上一致，Cauchy 积分允许对有限展开和余项取 $\varepsilon^2$ 系数，余项仍是同阶的 $j^{-1}$ 界。

对裸平方谱链，$\mu_j=\nu_j$，且

$$
 \frac{j^2}{2j+1}-\frac{(j-1)^2}{2j-1}
       =\frac12-\frac{1}{2(4j^2-1)}.
$$

代入 (7) 后，$\varepsilon^2$ 系数为 $-1/2+1/[2(4j^2-1)]$。所以 $c_2(\varepsilon)=\varepsilon^2/8+O(|\varepsilon|^4)$。对弹簧链，以 $b_j=2j^2(j+1)$、$g_j=(j+1)^4-j^4$ 作多项式除法，得

$$
 \frac{b_j^2}{g_j}=j^3+\tfrac12j^2-\tfrac34j+O(1).
$$

其相邻差为 $3j^2-2j+O(1)$。将 (7) 除以 $2j^2$ 得到 $\mu_j$ 的二阶系数 $-3/2+1/j+O(j^{-2})$，故 $c_1(\varepsilon)=\varepsilon^2+O(|\varepsilon|^4)$。这里用到了两族系数的偶性。

因此取统一的充分小扰动门槛后，对每个固定实 $\varepsilon\ne0$，存在首个 $h\ge1$ 使 $c_h(\varepsilon)\ne0$。裸平方谱链有 $h\in\{1,2\}$，弹簧链有 $h=1$。

## 4　近块的有界次数模式

给定整数 $M\ge1$，置 $\kappa=1/[4(M+2)]$。考虑非零整数列 $k$，满足 $|k|_1\le M$，支撑包含于 $[n,n+d]$，$d\le n^\kappa$。可以取 $n$ 为包含该净角模式的单项所有位置的最小值。记

$$
 A_r(k)=\sum_{u=0}^d k_{n+u}u^r,\qquad
 k\cdot(j^2)_j=n^2 A_0(k)+2n A_1(k)+A_2(k).
$$

若 $A_0(k)\ne0$，首项模至少为 $n^2$，其余裸项至多 $2Mnd+Md^2$，频移项为 $O(M)$。所以在足够大的 $n$ 上有 $|k\cdot\mu|\ge n^2/2$。

若 $A_0(k)=0$ 而 $A_1(k)$ 或 $A_2(k)$ 非零，裸频率和是非零整数。实际上 $A_1(k)\ne0$ 时 $2n>Md^2$ 保证无抵消，$A_1(k)=0$ 时只剩 $A_2(k)$。按照 (6)，频移中的常数项因 $A_0(k)=0$ 消去，余下为 $O_{\varepsilon,M}(n^{-h})$。于是 $|k\cdot\mu|\ge1/2$。

最后设 $A_0(k)=A_1(k)=A_2(k)=0$。若有 $\ell$ 个非零系数，则偏移两两不同，前 $\ell$ 个矩的 Vandermonde 矩阵可逆。故存在首个非零矩 $A_m(k)$，其中 $3\le m\le \ell-1\le M-1$，并且 $|A_m(k)|\ge1$。将 (6) 取到 $h+m$ 阶，对每个 $s\ge h$ 把 $(n+u)^{-s}$ 在 $u=0$ 展到 $m$ 阶。所有低阶矩消去，得到

$$
 \begin{aligned}
 k\cdot\mu
   &=(-1)^m\binom{h+m-1}{m}c_h A_m(k)n^{-h-m}
      +\mathcal R,\\
 |\mathcal R|
   &\le C_{\varepsilon,M}\bigl(|A_m(k)|+1+d^{m+1}\bigr)n^{-h-m-1}.
 \end{aligned}
 \tag{8}
$$

第一个误差项来自 $s>h$ 的第 $m$ 个矩，另两项分别来自 (6) 的余项和各个 $(n+u)^{-s}$ 的 Taylor 余项。由于 $(m+1)\kappa<1$，$d^{m+1}/n\to0$ 一致于所取块。故在此第三种情形有 $|k\cdot\mu|\ge c_{\varepsilon,M}n^{-h-m}$。上述三个门槛可以统一取为依赖 $\varepsilon,M$ 的一个 $N$。特别地，全部非零近块净角的逆除数至多 $C_{\varepsilon,M} n^{h+M-1}$，而总净角非零者的逆除数随 $n^{-2}$ 衰减。这些就是[尾部有限正规化](tail-normal.md)使用的固定阶除数。
