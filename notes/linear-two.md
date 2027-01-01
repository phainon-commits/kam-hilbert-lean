# 时间与体积阶数的共同极限

对真实位移链，在原物理范数中记
$$
 V_k(t)=V_k(P_\theta(t)),\qquad
 S_k(t)=\sum_{j\le k}\operatorname{arsinh}(|t|\lambda_j/2).
$$
前者略去初始点，后者用第 142 章平均剪切的本征值。取 $B_t$ 如[第 147 章](linear-time.md)，$B^\Omega_t$ 用实际频率和替代二次相位，即邻边改成
$$
 \frac{2|\varepsilon|}{j}
       \left|\sin\left((\Omega_j+\Omega_{j+1})t/2\right)\right|.
$$
对 $|t|$ 较小时将 $n_t$ 至少取为一，空集也如此约定。

## 1　两个主项

**联合估计。** 对所有 $k\ge1$ 和 $t\in\mathbb R$，有
$$
 \begin{aligned}
 V_k(t)={}&S_k(t)+\tfrac12
           \operatorname{tr}|(B^\Omega_t)_{[1,k]}|\\
          &+O\big(\log(2+\min(k,n_t))\big).
 \end{aligned}
 \tag{1}
$$
若改用与环面标签无关的二次相位，则
$$
 \begin{aligned}
 V_k(t)={}&S_k(t)+\tfrac12
             \operatorname{tr}|(B_t)_{[1,k]}|\\
          &+O\big(\log(2+\min(k,|t|))\big).
 \end{aligned}
 \tag{2}
$$
常数对所取图和起始底角一致。第一个主项反映非线性扭转。第二个主项来自位移耦合改变的度量，使用相邻频率之和。

令 $Q=F_{\theta+t\Omega}F_\theta^{-1}$，先取掉中间剪切。由[第 145 章](linear-defect.md)式 (3)、(9)、(10)，$Q^*Q-1$ 正交等价于两份 $B^\Omega_t$ 加一个迹范数一致有界的误差。因 $B^\Omega_t$ 的 Hilbert–Schmidt 范数一致有界，[第 146 章](linear-log.md)式 (4) 给
$$
 V_k(Q)=\tfrac12\operatorname{tr}|(B^\Omega_t)_{[1,k]}|+O(1),
 \qquad 0\le V_k(Q)\le C\log(k+1).
 \tag{3}
$$
后一界可将每条边作为秩二矩阵直接求迹范数。

## 2　去掉足够小的剪切尾

取 $r=\lceil n_t^2\rceil$。沿 $\overline K$ 的本征基，将常剪切拆成可交换的前 $r$ 项及其余部分，记为 $S^{\le r},S^{>r}$。第 144 章对尾级数的估计给出
$$
 |t|\sum_{j>r}\lambda_j\le C .
$$
事实上对 $n=n_t$ 充分大，可对 $(n/j)^{8\ell_n^p}$ 从 $n^2$ 开始积分，所得至多为 $C n^{2-8\ell_n^p}$。有限范围内调大常数即可。

记 $P^{\le r}=F_{\theta+t\Omega}S^{\le r}F_\theta^{-1}$。则 $P_\theta(t)$ 是 $P^{\le r}$ 右乘 $F_\theta S^{>r}F_\theta^{-1}$。此右因子及其逆与恒等之差均有一致的迹范数界，因为剪切尾的逆只变号。由第 144 章第 3 节，
$$
 V_k(P_\theta(t))=V_k(P^{\le r})+O(1)
$$
对所有 $k$ 成立。以 $l=\min(k,r)$ 记前段，则
$$
 V_l(P^{\le r})=S_l(t)+O(\log(l+1)),\qquad
 S_k(t)=S_l(t)+O(1).
 \tag{4}
$$

## 3　有限秩交错

若 $k\le r$，(3)、(4) 已给 (1)，因为 $\log(k+1)\le 2\log(2+\min(k,n_t))$。若 $k>r$，注意 $P^{\le r}-Q$ 秩至多为 $r$。记 $d_j(P)$ 为第 $j$ 个大于一的奇异值的对数，不足补零。对任意 $q>1$，把扩张子空间与上述差的核相交，损失维数至多 $r$。互换两者得到
$$
 d_{j+r}(Q)\le d_j(P^{\le r})\le d_{j-r}(Q)
                      \qquad(j>r).
$$
从 $r+1$ 加至 $k$，中间和的上下界分别为 $V_{k-r}(Q)$ 和 $V_{k+r}(Q)-V_{2r}(Q)$。故该和等于 $V_k(Q)+O(\log(2+r))$。加上 (4) 中的前段并使用 (3)，即得 (1)。

最后，$B^\Omega_t$ 与 $B_t$ 每条边之差至多 $C\min(1,|t|/j)/j$。前 $k$ 阶截断的迹范数差至多为这些模的两倍之和，按 $j\le |t|$ 和 $j>|t|$ 分开即为 $O(\log(2+\min(k,|t|)))$。因 $n_t\le C(1+|t|)$，(2) 成立。

## 4　一个完整的聚点区间

取 $t_m=\pi m$，$m\to+\infty$。记 $H_t$ 为第 141 章的体积尺度，选任意 $u>0$，以及满足 $\log k_m/H_{t_m}\to u$ 的整数列。此时 $k_m/n_{t_m}\to\infty$，第 144 章式 (3) 给 $S_{k_m}(t_m)/H_{t_m}\to1$。同时 $\log(2+|t_m|)=o(H_{t_m})$。在常边权情形，第 146 章式 (2) 的 Abel 估计及正弦本征向量给
$$
 \operatorname{tr}|(B_{t_m})_{[1,k]}|
  =\frac{8|\varepsilon|}{\pi}|\sin(\pi m h)|\log k+O(1).
$$
误差对 $m$ 一致。确切地，$|\cos x|$ 的 Lipschitz 界使无权 $j$ 阶迹与 $4bj/\pi$ 的差为 $O(b)$，$b\le2|\varepsilon|$。代入 Abel 和，误差可由 $\sum j^{-2}$ 控制。因此
$$
 \frac{V_{k_m}(t_m)}{H_{t_m}}
 =1+\frac{4|\varepsilon|u}{\pi}|\sin(\pi m h)|+o(1).
$$
当 $h=1/2+c_0(\varepsilon)$ 无理时，$m h$ 模一等分布。于是上式左侧的聚点集恰为
$$
 \left[1,\ 1+\frac{4|\varepsilon|u}{\pi}\right].
$$
若 $h$ 有理，则精确聚点集由一个周期内的这些值构成。与之对照，在适配度量中同一列时间和维数始终给出极限一。这里改变的是一批越来越高维的体积比较，两个范数对单个向量仍是固定常数下的等价范数。

