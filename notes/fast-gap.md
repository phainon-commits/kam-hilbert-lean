# 随阶数增长的尾谱除数

本章量化[两种连通链的尾谱展开](tail-spectrum.md)。以下使用该章的线性频率 $\mu_j$。谱展开的常数可在同一小复参数盘中选取。小除数估计则固定一个充分小的实 $\varepsilon\ne0$，并允许常数依赖它。

## 1　路径尾与阶乘界

沿用尾谱章的两个轮廓矩 $m_{j,a}$（$a=0,1$）和路径系数 $a_{\ell,a}(z)$，其中 $z=1/j$。有固定 $\rho>0$，使长度为 $\ell$ 的路径系数在 $|z|\le\rho/(\ell+1)$ 上解析，绝对值至多 $C_0^{\ell+1}$。缩小并固定复参数盘后，实际 Neumann 项的算子范数界以及 $C_0^{\ell+1}|\varepsilon|^\ell$ 都至多 $C q^\ell$，其中 $0<q<1$。这些常数与所取的展开阶数无关。

对每个整数 $r\ge0$，由指数级数中的第 $r$ 项可得 $x^r\le r!e^x$（$x\ge0$）。将 $q^\ell$ 分成若干固定的指数因子，得到

$$
 \begin{aligned}
 \sum_{\ell\ge0}q^\ell(\ell+1)^r&\le C A^r r!,\\
 \sum_{\ell+1>\rho j/2}q^\ell(\ell+1)^r
     &\le C A^r r!\,e^{-c j}.
 \end{aligned}
 \tag{1}
$$

例如在第二式中，先留出一部分指数以得到 $e^{-cj}$，再用 $x^r\le r!e^x$ 支付幂因子，最后用余下的几何级数求和。

在 $\ell+1\le\rho j/2$ 的短路径段，Cauchy 估计给出 $z^r$ 系数界 $C_0^{\ell+1}((\ell+1)/\rho)^r$。在 $z=1/j$ 截至 $K$ 阶的余项至多 $2C_0^{\ell+1}((\ell+1)/(\rho j))^{K+1}$。乘 $|\varepsilon|^\ell$ 后用 (1) 求和，可得 $C A^{K+1}(K+1)!\,j^{-K-1}$。

其余实际 Neumann 项的和至多 $C e^{-cj}$，无论路径是否达到左端边界。为了把每个 Taylor 系数从短路径补成所有长度之和，还要计入长路径中的系数尾。第 $r$ 阶系数尾乘 $j^{-r}$ 后，由 (1) 至多为 $C A^r r! j^{-r}e^{-cj}$。用下式支付剩余的 $j$ 次幂：

$$
 e^{-cj}\le \frac{(K+1-r)!}{(cj)^{K+1-r}},
 \qquad r!(K+1-r)!\le (K+1)!,\qquad 0\le r\le K .
$$

实际 Neumann 尾同样可按 $r=0$ 的估计处理。将有限的 $K+1$ 项之和吸收进指数常数，两个轮廓矩都满足

$$
 \begin{aligned}
 |\widehat m_{a,r}(\varepsilon)|&\le C A^r r!,\\
 \left|m_{j,a}-\sum_{r=0}^K \widehat m_{a,r}(\varepsilon)j^{-r}\right|
    &\le C A^{K+1}(K+1)!\,j^{-K-1}.
 \end{aligned}
 \tag{2}
$$

这里的 $\widehat m_{a,r}$ 为尾谱章的解析系数。(2) 在固定闭复盘上对 $j\ge1$ 和 $K\ge0$ 一致。

## 2　商、平方根与实际频率

令 $\Lambda_j=m_{j,1}/m_{j,0}$，$\alpha=2,4$ 分别对应平方谱链和弹簧链。尾谱章的双侧移位计算给出 $\widehat m_{1,0}=0$，且 $\widehat m_{0,0}$ 与 $1$ 之差为 $O(|\varepsilon|)$。同样 $m_{j,0}$ 与 $1$ 之差为 $O(|\varepsilon|)$，常数对 $j$ 一致。

给定 $K\ge1$，用 $P(z),Q(z)$ 分别表示 $a=0,1$ 的截断多项式，取到 $K+1$ 次。选取固定小的 $b>0$，在 $|z|\le b/(K+2)$ 上由 (2) 得到

$$
 |P(z)-\widehat m_{0,0}|+|Q(z)|\le C|z| .
$$

确切地，对 $1\le r\le K+1$ 可用 $r!\le r(K+1)^{r-1}$，把系数绝对值和变为收敛的加权几何级数。缩小 $b$ 后 $P$ 的模有统一正下界。故 $H(z)=Q(z)/P(z)$ 在该圆盘内解析且 $H(z)=O(z)$。定义

$$
 F(z)=\frac{(1+zH(z))^{2/\alpha}-1}{z^2}.
$$

取靠近 $1$ 的解析支，$F$ 在 $z=0$ 处解析延拓，并在同一圆盘上一致有界。因 $H$ 的系数与 $\Lambda_j$ 的渐近系数吻合到 $K+1$ 次，$F$ 的前 $K+1$ 个系数正是实际频率展开中的 $c_0,\ldots,c_K$。

对 $j\ge 2(K+2)/b$，令 $z=1/j$。由 (2) 的商差估计，

$$
 |\Lambda_j-H(z)|\le C A^{K+2}(K+2)!\,z^{K+2}.
$$

从 $H$ 换成 $\Lambda_j$ 后，分子的解析函数之差至多乘 $Cz$，再除以 $z^2$，所以误差为 $C A^{K+2}(K+2)!\,z^{K+1}$。另一方面，Cauchy 估计给出 $F$ 的 $K$ 阶 Taylor 余项至多 $C((K+2)/b)^{K+1}z^{K+1}$。这证明存在固定常数 $C$，使

$$
 \begin{aligned}
 |c_r(\varepsilon)|&\le \exp\!\big(C(r+1)\log(r+2)\big),\\
 \left|\mu_j-j^2-\sum_{r=0}^K c_r(\varepsilon)j^{-r}\right|
   &\le j^{-K-1}\exp\!\big(C(K+1)\log(K+2)\big).
 \end{aligned}
 \tag{3}
$$

系数界对所有 $r\ge0$ 成立，余项界只需 $j\ge C(K+2)$。常数仍在同一缩小的复参数盘上一致。特别地，选 $K=1$ 给出 $|\mu_j-j^2-c_0|\le C/j$。

## 3　近块小除数的统一门槛

固定一个可用的实 $\varepsilon\ne0$。令 $h$ 为尾谱章给出的首个非恒定系数的位置。平方谱链有 $1\le h\le2$，弹簧链有 $h=1$，且 $|c_h(\varepsilon)|>0$ 与块位置和阶数无关。

给定 $M\ge1$，置 $\kappa=1/[4(M+2)]$。取 $0<|k|_1\le M$，其支撑包含于 $[n,n+d]$，其中 $d\le n^\kappa$。写 $A_r=\sum_u k_{n+u}u^r$。若 $A_0\ne0$，裸平方和中的 $n^2A_0$ 的模至少为 $n^2$，两个次项至多 $2Mnd+Md^2$，频移部分至多 $CM$。故在 $n$ 足够大时 $|k\cdot\mu|\ge n^2/2$。若 $A_0=0$ 且裸平方和非零，后者的模至少为 $1$，而常数频移消去，剩余频移由 (3) 控制为 $CM/n$，于是 $|k\cdot\mu|\ge1/2$。这两个情形都可在 $n\ge\exp(C_\varepsilon(M+1)\log(M+2))$ 保证。

余下情形同时有 $A_0=0$ 和 $2nA_1+A_2=0$。因为 $|A_2|\le Md^2<2n$，所以 $A_1=A_2=0$。首个非零整数矩 $A_m$ 的阶数满足 $3\le m\le M-1$。对 $h\le s\le h+m$，令 $b_{s,r}=(-1)^r\binom{s+r-1}{r}$。在 $u/n\ge0$ 上用 Taylor 定理，对 $(1+u/n)^{-s}$ 截至 $m$ 阶。其余项常数至多 $\binom{s+m}{m+1}\le 2^{s+m}$，因为余项中还乘以某个 $(1+x)^{-s-m-1}$，其中 $x\ge0$。对净角求和、消去较低矩后有

$$
 \left|\sum_u k_{n+u}(n+u)^{-s}
       -b_{s,m} A_m n^{-s-m}\right|
 \le 2^{s+m} M d^{m+1}n^{-s-m-1}.
 \tag{4}
$$

在 (3) 取 $K=h+m\le M+1$。再用 (4)，频率和的主项为 $c_h b_{h,m}A_m n^{-h-m}$。各 $s>h$ 的第 $m$ 阶矩项多一个 $n^{-1}$。将这些项、(4) 的余项和 (3) 的余项合并，得到

$$
 \begin{aligned}
 |k\cdot\mu-c_h b_{h,m}A_m n^{-h-m}|
  &\le E_M (|A_m|+1+d^{m+1})n^{-h-m-1},\\
 E_M&=\exp\!\big(C_\varepsilon(M+1)\log(M+2)\big).
 \end{aligned}
 \tag{5}
$$

这里的 $E_M$ 已吸收至多 $M+2$ 个阶次的求和、(4) 的指数常数及 (3) 的系数界。由于 $|A_m|\ge1$、$|b_{h,m}|\ge1$，并且 $(m+1)\kappa<1/4$，(5) 除以主项的模至多为 $C_\varepsilon E_M n^{-3/4}$。调整 $C_\varepsilon$ 后，对所有

$$
 n\ge \exp\!\big(C_\varepsilon(M+1)\log(M+2)\big)
 \tag{6}
$$

上述相对误差至多 $1/2$。所以在第三种情形 $|k\cdot\mu|\ge (|c_h|/2)n^{-h-m}$。综合三种情形，对 (6) 的每个 $n$，同一个与 $M$ 无关的正数 $c_\varepsilon=\tfrac12\min(1,|c_h|)$ 满足

$$
 |k\cdot\mu|\ge c_\varepsilon n^{-(M+1)} .
 \tag{7}
$$

总净角非零时采用较强的 $n^2/2$ 界，裸平方和为非零整数且总净角为零时采用 $1/2$ 界。

## 4　稳定尺度上的代价

令 $U=\log(1/\delta)$，取 $M=\lfloor c_0\log U(\log\log U)^{p-1}\rfloor$，$p>2$。定义 $n_a=\max\{j:r_j\ge\delta^a\}$，$r_j$ 是振幅尺度，满足
$\log(r_j^{-1})=4\log(ej)[\log(e\log(ej))]^p+O(1)$。在所用的 $N_0=n_{1/16}$、$N_2=n_{bM}$（固定 $b>0$）上，

$$
 \log N_0\asymp\frac{U}{(\log U)^p},\qquad
 \log N_2\asymp\frac{bM U}{(\log U)^p}.
 \tag{8}
$$

这些估计由反解 $L(\log(eL))^p\asymp aU$ 得出。这里 $a=1/16$ 或 $bM$，均有 $\log(aU)\asymp\log U$。由 (8)，$\log N_0/((M+1)\log(M+2))\to\infty$，故 (6) 对所有 $n\ge N_0$ 成立。又 $\kappa\log N_0\gtrsim U/((M+2)(\log U)^p)$，后者与 $\log(UM)$ 的比趋于无穷，所以 $N_0^\kappa/(UM)\to\infty$。

在 $N_0\le n\le N_2$ 的短程块上，可以用 $D_\varepsilon=C_\varepsilon N_2^{M+1}$ 统一控制逆除数。对总净角非零的模式，$n^2/2$ 的下界还可直接用于 $n>N_2$。最后

$$
 \begin{aligned}
 \log D_\varepsilon
     &\le C_\varepsilon+O\!\left(\frac{M^2 U}{(\log U)^p}\right),\\
 \frac{M^2}{(\log U)^p}
     &=O\big((\log U)^{2-p}(\log\log U)^{2p-2}\big)\longrightarrow 0 .
 \end{aligned}
$$

因此逆除数预算为 $\exp(o(U))$，[定量尾部正规化](fast-normal.md)可同时使用该预算与统一的长距离门槛 $N_0^\kappa$。
