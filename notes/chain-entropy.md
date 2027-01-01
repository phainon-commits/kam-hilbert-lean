# 连通链的局部角长度与布鲁诺积分

沿用[连通链定理](chain-theorem.md)和[线性谱与局部切片](chain-spectrum.md)的指标。为辨明积分阈值，本章的计数对固定 $p\ge0$ 证明，构造整图时取 $p>2$。记

$$
\begin{gathered}
L_j=\log(ej),\qquad \ell_j=\log(eL_j),\qquad \sigma_j=L_j\ell_j^p,\\
b_j=L_j\sigma_j,\qquad w_j=\exp(8(\sigma_j-1)),\qquad a_j=w_j^{-1}.
\end{gathered}
$$

对有限支撑整数列 $k$，将支撑分成非空的有限组，允许组在位置上交错。定义

$$
\begin{aligned}
L_c(k)
&=|k|_1+\sum_{j\in\operatorname{supp}k}\sigma_j
  +\min_{\mathcal P}\sum_{G\in\mathcal P}
     \big(b_{\max G}+\operatorname{diam}G\big),\\
M(t)&=\#\{k:L_c(k)\le t\}.
\end{aligned}
$$

空支撑的分组项为零。缩小一组中的支撑只会降低其最大指标与直径。由此，限制 $k$ 到任意支撑子集时长度不增。要估 $L_c(k+k')$，先合并两组最优分组，再删去抵消的位置；仍在两个分组中重复的位置只留一次。各组支出不增，而 $|k+k'|_1\le|k|_1+|k'|_1$。所以 $L_c$ 对称、次可加，且控制 $|k|_1$。若 $k_j\ne0$ 又 $L_c(k)\le t$，含 $j$ 的组至少支付 $b_j$。故次水平集有限。

和[原位置角带](site-weight.md)一样，这里宽 $s$ 是 Fourier 权 $e^{sL_c(k)}$。次可加性给出卷积估计。由于 $|k|_1\le L_c(k)$，角位移 $u$ 的代入满足 $\|e^{ik\cdot(\theta+u)}\|_s\le \exp(sL_c(k)+|k|_1\|u\|_{s,\infty})$。这个宽度提供一致的虚角带，并另外控制高编号或大直径的活动支撑。

## 1　计数的双边界

令 $H_p(t)=t/[\log t\,(\log\log t)^{p-1}]$，只在 $t$ 足够大时使用。我们证明

$$
c H_p(t)\le\log M(t)\le C H_p(t).
\tag{1}
$$

先取上界。只保留 $j\le\sqrt t$ 的头部每个坐标均至多有 $2\lfloor t\rfloor+1$ 种值，所以头部计数的对数至多 $C\sqrt t\log t$。尾部 $j>\sqrt t$ 的限制仍有长度至多 $t$。令

$$
B_t=\log t\,(\log\log t)^p,\qquad
S_t=\left\lceil C_0t/B_t\right\rceil .
$$

取固定 $C_0$ 足够大。因为尾部每个活动位置都支付 $\sigma_j\ge cB_t$，其活动位置数 $s$ 至多 $S_t$。对尾部取一个最优分组，各组内按指标递增排序，组间按最小指标排序。若一组的最小指标为 $m_G$、最大指标为 $J_G$，则其锚点满足

$$
\sum_G\log(e m_G)
\le\sum_G L_{J_G}
=\sum_G\frac{b_{J_G}}{\sigma_{J_G}}
\le C t/B_t .
\tag{2}
$$

因此所有锚点可以用总长 $O(S_t)$ 的二进制字串记下。例如每个正整数先写其二进制位数的一元编码和分隔位，再写其二进制数值。每段可顺次读出，单段长度至多为常数乘 $\log(e m_G)$。所有锚点串的候选数至多 $\exp(C S_t)$。

再记录各组的边界和各个系数的符号，至多另付 $2^{2s}$ 种选择。组内相邻位置的正间隙之和恰为该组直径，所以全部间隙的总和至多 $\lfloor t\rfloor$。各整数系数的绝对值总和也至多 $\lfloor t\rfloor$。已知活动位置数与分组边界后，这两类列表可分别按总和不超过 $\lfloor t\rfloor$ 的至多 $S_t$ 个非负整数计数。各自的候选数至多 $\binom{\lfloor t\rfloor+S_t}{S_t}$。这些数据可以恢复整个尾部模式。对 $s\le S_t$ 求和，再乘上头部计数，得

$$
\begin{aligned}
\log M(t)
&\le C\sqrt t\log t+C S_t
       +2 S_t\log\!\left(\frac{e(\lfloor t\rfloor+S_t)}{S_t}\right)\\
&\le C H_p(t).
\end{aligned}
$$

最后一步用 $S_t\asymp t/B_t$，以及 $\log(eB_t)\asymp\log\log t$。式 (2) 同时利用每组的锚点成本与尾部的最低位置成本。

下界只用一组。在 $[\lceil t\rceil,\lceil t\rceil+\lfloor t/4\rfloor]$ 中任取 $s=\lfloor c_0 t/B_t\rfloor$ 个位置，各处置一。令这一整个支撑为一组。对 $t$ 足够大，组直径至多 $t/4$，最大位置费为 $O((\log t)^2(\log\log t)^p)=o(t)$。又各位置的 $\sigma_j\le C B_t$，所以 $c_0$ 足够小时总长度至多 $t$。若区间含 $N$ 个整数，则 $\binom Ns\ge(N/s)^s$，而 $N/s\asymp B_t$。因此 $\log M(t)\ge s\log(N/s)\ge c H_p(t)$，证得 (1)。

同一弱合成估计也给出谱章所用的局部模式数。固定最小位置 $n$，若 $\operatorname{diam}\operatorname{supp}k\le b_n$ 且 $|k|_1\le L_n$，可先在至多 $1+\lfloor b_n\rfloor$ 个位置上填写绝对值，再选符号。模式数至多

$$
2^{\lfloor L_n\rfloor}
\binom{1+\lfloor b_n\rfloor+\lfloor L_n\rfloor}{\lfloor L_n\rfloor}
\le \exp(C L_n \ell_n),
$$

因为 $b_n/L_n=\sigma_n$ 且 $\log(e+\sigma_n)\le C \ell_n$。

## 2　参考窗与实际裸逆

令 $J(t)=\max(\{1\}\cup\{j:b_j\le t\})$、$W(t)=w_{J(t)}$。由于 $b_j=L_j^2 \ell_j^p$，在 $t\ge1$ 时有

$$
\log J(t)\le C\sqrt t,\qquad
\log W(t)\le C\sqrt t\,[\log(e+t)]^{p/2}.
\tag{3}
$$

第二式来自 $\sigma_j=\sqrt{b_j}\,\ell_j^{p/2}$。两项均为 $o(H_p(t))$。

对 $k\ne0$，以 $i(k)=\min\operatorname{supp}k$ 定义

$$
\mathfrak D_c(k)
=w_{i(k)}(1+L_c(k))^2 M(L_c(k)+1).
$$

令参考频率 $\omega_j(\xi)=\mu_j+a_j(1+\xi_j)$。在产品均匀参数盒内，对固定模式只变动 $\xi_{i(k)}$，则 $k\cdot\omega(\xi)$ 的斜率模为 $|k_{i(k)}|/w_{i(k)}$。坏窗 $|k\cdot\omega(\xi)|<\gamma/\mathfrak D_c(k)$ 的切片长度至多

$$
\frac{2\gamma}{|k_{i(k)}|(1+L_c(k))^2 M(L_c(k)+1)} .
$$

参考内盒取 $[0,1]^{\mathbb N}$ 时，这也是条件概率上界。等长扩大盒只改变固定常数。对 $n\le L_c(k)<n+1$，模式数至多 $M(n+1)$，而分母中的 $M(L_c(k)+1)$ 至少为 $M(n+1)$。每壳总坏概率故至多 $2\gamma/(1+n)^2$，全列坏概率为 $O(\gamma)$。同一壳求和给出

$$
\sum_{k\ne0}\frac{w_{i(k)}}{\mathfrak D_c(k)}\le
\sum_{n\ge1}(1+n)^{-2}.
$$

保留所有反向闭不等式得到紧参考集。若原物理切片的参考参数反解已把差列的 $\ell^1$ 误差控制在半个切片增量以内，则可沿[原抽样割线](site-sampling.md)选最大 $|k_j|a_j$ 的轴，保住至少一半斜率。这个最大值至少为 $1/w_{i(k)}$，因而同一壳预算仍给 $O(\gamma)$。

对固定的真实频率列记

$$
g_\omega(t)=\max_{0<L_c(k)\le t}\log^+\frac1{|k\cdot\omega|},
$$

分母为零时取无穷。若 $\omega$ 至多多项式增长，即 $|\omega_j|\le C j^m$，则 $L_c(k)\le t$ 的所有频率值均在长度至多 $2Ct J(t)^m$ 的实区间内。任两个不同模式之差的长度至多 $2t$。若有重合便有精确共振；否则排列这些值并取相邻最小间距，得到

$$
g_\omega(2t)\ge\log(M(t)-1)-\log(2Ct J(t)^m)\ge cH_p(t).
\tag{4}
$$

对保留的频率，非共振下界给出 $g_\omega(t)\le C H_p(t)$。这是因为
$\log\mathfrak D_c(k)\le\log W(t)+2\log(1+t)+\log M(t+1)$，其中第一项及第二项可由 (3) 吸收。由 $H_p(2t)\asymp H_p(t)$，每条保留频率的真实裸逆对数都与 $H_p(t)$ 同阶。

于是角熵积分及保留频率的裸逆积分均在且仅在 $p>2$ 时有限。确实，尾部共同化为

$$
\int^\infty\frac{dt}{t\log t\,(\log\log t)^{p-1}}.
$$

代换 $s=\log\log t$ 即得阈值。对 $p\le2$，(4) 还说明任何多项式增长频率的真实裸逆均遇到这个积分障碍。该结论只涉及角逆与相应的布鲁诺积分。

## 3　迭代乘子与单次缩带

状态角微分的乘子 $\sum_j w_j|k_j|$ 在 $L_c(k)\le t$ 上至多 $tW(t)$。频率参数取 $d_{\sqrt a}(\xi,\xi')=\sup_j\sqrt{a_j}|\xi_j-\xi'_j|$ 时，

$$
|k\cdot(\omega(\xi)-\omega(\xi'))|
\le \sum_j |k_j|\sqrt{a_j}\,d_{\sqrt a}(\xi,\xi')
\le L_c(k)d_{\sqrt a}(\xi,\xi').
$$

因此反演差商最多再付 $L_c(k)\mathfrak D_c(k)^2$ 及原 $\gamma$ 因子。按[截断日程](truncation.md)计入这些成本和正向频率乘子，其对数包络在 $L_c\le t$ 时仍为 $O(H_p(t))$，因为 (3) 控制状态权和最大物理编号。

现在给角带损耗 $\delta>0$。对保留的频率，任一上述固定次乘子，乘上 $e^{-\delta L_c(k)}$ 后的范数对数至多

$$
\exp\!\left(\frac{C}{\delta[\log(1/\delta)]^{p-1}}\right)
\qquad(\delta\downarrow0).
\tag{5}
$$

证明与[按阶数缩带](effective-time.md)的对数权估计相同。取 $t_*=\exp(C_1/(\delta[\log(1/\delta)]^{p-1}))$。在阈值处有 $\log\log t_*\asymp\log(1/\delta)$，且 $H_p(t)/t$ 在充分大的 $t$ 上递减。故 $C_1$ 足够大时，$t\ge t_*$ 便有 $C H_p(t)/t\le\delta$，由缩带抵消整个包络；$t\le t_*$ 时用其单调上界 $C t_*$。因此在 $\delta=s_0/(C_0R)$ 时，乘子界可写成 $\exp(A_R)$，其中 $A_R=\exp(CR/[\log(e+R)]^{p-1})$。

对零均值裸逆，令 $D_\omega(\delta)=\sup_{k\ne0}e^{-\delta L_c(k)}/|k\cdot\omega|$。它是相差 $\delta$ 的两个角 Wiener 空间之间的算子范数。由 (4)，取 $t=\exp(c_1/(\delta[\log(1/\delta)]^{p-1}))$ 且 $c_1$ 足够小，则 $g_\omega(t)\ge 2\delta t$。选达到 $g_\omega(t)$ 的一个模式，得 $\log D_\omega(\delta)\ge g_\omega(t)-\delta t$。因此保留频率满足

$$
\log\log D_\omega(\delta)\asymp
\frac{1}{\delta[\log(1/\delta)]^{p-1}}.
$$

这里的双边界只针对单次同调反演。若要将它用于非线性定量稳定，仍须核对相应的全阶物理与 Taylor 预算。[下一章](chain-midpoint.md)改用局部切片的谱下界处理高位置的短程单项。
