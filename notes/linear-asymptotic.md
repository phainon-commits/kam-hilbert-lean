# 体积放大的主项与维数分布

在[扩张谱](linear-shear.md)的记号下，写 $n=n_t$，$\ell_n=\log(e\log(en))$。常剪切的实 $k$ 维体积满足
$$
 V_k(S_t)=\sum_{j\le k}\operatorname{arsinh}(|t|\lambda_j/2).
 \tag{1}
$$
这是第 143 章式 (2) 的对数和。任意固定时间的全和也收敛，因为 $\overline K$ 为迹类。

## 1　一个对所有截点一致的求和式

当 $j\le n$ 时，$|t|a_j\ge1$。由 $\lambda_j\asymp a_j$，(1) 中第 $j$ 项与 $\log(|t|a_j)$ 的差有统一常数界。又因 $1\le |t|a_n<a_n/a_{n+1}=1+o(1)$，
$$
 \log(|t|a_j)=8(\sigma_n-\sigma_j)+o(1) .
$$
在 $j>n$ 上，$x\sigma'(x)\ge\ell_n^p$ 给出
$$
 |t|a_j\le C (n/j)^{8\ell_n^p}.
$$
于是 (1) 中整个尾和至多为 $C n/(8\ell_n^p-1)$，可用从 $n$ 开始的积分估计。综上，对包括 $k=\infty$ 在内的所有截点，
$$
 V_k(S_t)=8\sum_{j\le\min(k,n)}(\sigma_n-\sigma_j)+O(n).
 \tag{2}
$$

## 2　维数分布的极限

对每个 $u\in(0,1]$，有
$$
 \frac{\sigma_n-\sigma_{\lceil nu\rceil}}{\ell_n^p}
              \longrightarrow -\log u .
$$
在 $[\lceil nu\rceil,n]$ 上将 $x\sigma'(x)$ 除以 $\ell_n^p$，比值一致趋于一，再按 $dx/x$ 积分即可。对于所有 $0<u\le1$，同一商有上界 $C(-\log u)$，因为 $x\sigma'(x)\le C\ell_n^p$。右侧可积。对 $k/n\to x$，用分段常数函数的积分表示 (2) 中的和，得到
$$
 \lim\frac{V_k(S_t)}{8n\ell_n^p}
  =\int_0^{\min(x,1)}-\log u\,du .
 \tag{3}
$$
$x=0$ 和 $x=\infty$ 也包括在内。式 (3) 的右端即[第 141 章](linear-theorem.md)式 (2) 所写的函数。

## 3　两端框的费用

若 $A=O+E$，$O$ 为正交同构，$E$ 紧，则 $A$ 在去掉 $E$ 前 $j-1$ 个右奇异方向的子空间上至多放大 $1+s_j(E)$ 倍。由极值原理，
$$
 V_k(A)\le\sum_{j\le k}\log(1+s_j(E))
            \le\sum_{j\le k}s_j(E).
$$
迹类差使右侧有与 $k$ 无关的界。一般的原物理框还能给 $O(\log(k+1))$ 界。事实上，位移变换的差 $\mathcal L-(O\oplus O)$逐项至多 $C e^{-c|i-j|}/j$。保留前 $m$ 个位置的列得到秩至多 $2m$ 的近似，余下的算子范数由行列和控制为 $O(1/m)$。于是其奇异值满足 $s_j\le C/j$。对框与逆框，这种界仍成立。乘有界算子只需乘其范数，加迹类项可将两个秩 $m$ 的近似相加，迹类项自身的第 $m+1$ 奇异值至多为迹范数除以 $m+1$。

外积范数次乘。对原传播与常剪切互相插入两端框和逆，即有
$$
 |V_k(P_\theta(t))-V_k(S_t)|
 \le
 \begin{cases}
 C & \text{适配度量},\\
 C\log(k+1) & \text{原物理度量}.
 \end{cases}
 \tag{4}
$$
$C$ 对时间和环面点一致。适配情形对所有 $k$ 取上确界即得 $V_\infty$ 的结论。原情形当 $k=O(n)$ 时，(4) 的误差也远小于 $8n\ell_n^p$，证明了第 141 章式 (2)。更一般地，若 $k/n\to\infty$ 但 $\log k=o(8n\ell_n^p)$，这个比值仍趋于一。再增大 $k$ 时，要算出原物理框中的累积偏差。

