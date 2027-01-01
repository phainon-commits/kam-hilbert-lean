# 真变分、放大方向与有限维体积

上一节控制离开环面后的非线性轨道。这里固定一个环面点，先对初态取微分，再研究时间与维数。两种操作的先后次序不同。即使轨道与环面的距离保持小，相位差也会随时间增长。

## 1　对象和度量

仍取[第 113 章](pure-theorem.md)固定链或[第 120、126 章](spring-theorem.md)位移链，固定一张保留环面。令 $P_\theta(t)$ 为原物理空间中时间 $t$ 的解映射在初始底角 $\theta$ 所对应点的实 Fréchet 导数。对每个固定有限 $t$，该映射在此点的某个邻域内有定义。空间是原始实 Hilbert 空间，每个位置有两维。

除原范数外，考虑线性对角化所给的等价范数
$$
 \|z\|_{\mathcal L}=\|\mathcal L^{-1}z\|_2.
$$
其中 $\mathcal L$ 是第 114 章的酉矩阵 $S$，或第 121 章的实辛变换 $\mathcal P=\operatorname{diag}(P_x,P_y)$。前一种情形两种范数相同。后者在新范数下使线性自由传播等距。两种度量都在初时和末时采用同一范数。

对有界可逆算子 $P$，定义
$$
 V_k(P)=\log\|\wedge^k P\|,\qquad
 V_\infty(P)=\sup_{k\ge1} V_k(P).
$$
$V_k$ 衡量一个实 $k$ 维单位平行体像的最大体积的对数。取 $q>1$，用 $N_q(P)$ 记模算子 $|P|=(P^*P)^{1/2}$ 在 $(q,\infty)$ 中的特征值个数，计重数。以下模算子都与恒等相差紧算子。这使 $N_q$ 有限，也使 $V_k$ 可由最大的 $k$ 个扩张因子计算，不足的用 $1$ 补全。

## 2　随时间增长的扩张谱

为 $|t|$ 充分大定义
$$
 n_t=\max\{j:|t|a_j\ge1\},\qquad
 H_t=8n_t[\log(e\log(e n_t))]^p.
$$
记 $P=P_\theta(t)$。以下结论对图上的点一致。

**变分定理。** 两种度量下 $\|P\|\asymp1+|t|$，每个非零变分的双向 Lyapunov 指数均为零。对每个固定 $q>1$，当 $|t|\to\infty$，
$$
 N_q(P)\sim n_t,\qquad
 \log n_t\sim\frac{\log |t|}{8(\log\log |t|)^p}.
 \tag{1}
$$
若 $k/n_t\to x\in[0,\infty)$，则
$$
 \frac{V_k(P)}{H_t}\longrightarrow
       y(1-\log y),\qquad y=\min(x,1),
 \tag{2}
$$
右侧在零处连续取值为零。适配度量下还总有 $V_\infty(P)<\infty$，且 $V_\infty(P)/H_t\to1$。这些结论来自[常剪切](linear-frame.md)、[谱计数](linear-shear.md)和[体积渐近](linear-asymptotic.md)。

## 3　先固定时间会看见什么

两条链的原始度量在这一点上表现不同。纯链的线性换基酉，所以上述 $V_\infty$ 结论在原度量成立。对于位移链，记第 129 章的谱漂移常数为 $c_0=c_0(\varepsilon)$，即 $\mu_j=j^2+c_0+O(1/j)$。

**位移链的体积定理。** 固定一个实时间 $t$。在原物理度量中，
$$
 V_\infty(P)<\infty
 \quad\Longleftrightarrow\quad
 4t\in2\pi\mathbb Z,\qquad(1+2c_0)t\in2\pi\mathbb Z .
 \tag{3}
$$
右侧两个条件须同时成立。除至多可数个允许的 $\varepsilon$ 外，只有 $t=0$ 满足它们。在任一不满足条件的固定时刻，存在 $\tau(t)>0$，使
$$
 V_k(P)=\tfrac12\tau(t)\log k+o(\log k).
$$
这与单个向量的放大倍数有界相容。体积对许多很小的方向畸变同时敏感。

[原度量的偏差](linear-defect.md)在模去迹类项后给出一个具体的两份 Jacobi 矩阵，系数由一列相邻频率之和决定。[对数谱和](linear-log.md)与[例外时刻](linear-time.md)给出 (3) 及 $\tau(t)$ 的公式。最后在[两个尺度同时增长](linear-two.md)中给出对所有 $k,t$ 统一的分解。这也将解释为什么 (2) 对两种度量相同，而 (3) 对度量敏感。

