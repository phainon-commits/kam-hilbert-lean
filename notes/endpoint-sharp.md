# 临界阶结论的三个边界

## 1　为什么排除长度一般至少为线性阶

在[临界阶定理](endpoint.md)中，$B-I$ 是小量，$G$ 对角，$Z-I$ 可按给定精度控制。这个结论要求一个固定的正规坐标线始终靠近第一条物理坐标线。给定 $0\le\eta<1/\sqrt2$，把这一要求写为
$$
 \exists l,\qquad \sup_\theta\|(1-P_0)T(\theta)e_l\|\le\eta ,
 \tag{1}
$$
其中 $P_0$ 是投影到 $\mathbb C e_0$。允许任意对角相位和固定置换，$l$ 可以依赖参数。

取 $a_j=j^2$，$w_j=j+1$，$\Omega=3/2$。只在 $0,1$ 两个坐标间取 $V_{10}=e^{i\theta}$，$V_{01}=e^{-i\theta}$。这是满足定理全部假设的同一个 $V$。用 $\operatorname{diag}(1,e^{i\theta})$ 换框，这个块变成
$$
 M=\begin{pmatrix}0&\varepsilon\\ \varepsilon&d\end{pmatrix},
 \qquad d=\alpha-3/2,\qquad
 (M-dI/2)^2=\kappa^2 I,\quad
 \kappa^2=\varepsilon^2+d^2/4.
$$
从 $e_0$ 出发，沿真实轨道有
$$
 \sup_t\|(1-P_0)U_\alpha(t,0)e_0\|
 =|\varepsilon|/\kappa .
$$

若 (1) 成立，置 $q=T(\theta_t)e_l$、$v=U_\alpha(t,0)e_0$。由酉性和这一坐标线的传播，$|\langle v,q\rangle|$ 与 $|\langle e_0,q\rangle|$ 均至少为 $\sqrt{1-\eta^2}$。沿 $q$ 和正交补分解，得
$$
 |\langle e_0,v\rangle|\ge1-2\eta^2,\qquad
 \|(1-P_0)v\|\le2\eta\sqrt{1-\eta^2}<1.
$$
选 $b>0$ 使 $(1+b^2/4)^{-1/2}>2\eta\sqrt{1-\eta^2}$，则 $|\alpha-3/2|<b|\varepsilon|$ 上均不可能有 (1)。对小扰动，这强迫至少排除 $2b|\varepsilon|$ 的长度。若取消 (1)，直接把 $M$ 作常矩阵对角化，就能在每个参数上得到酉归约。锐性针对指定的换框近度。

## 2　为什么全换框一般只有强连续性

取一个外角，$\Omega=1$，扰动 $V=W\cos\theta$。它满足双侧临界阶界。以 $0$ 为起始时间，走到 $\pi$ 时实际传播的第 $j$ 项为
$$
 \exp(i\pi\alpha a_j-2i\varepsilon w_j\sin\theta_0).
$$
固定任意非零 $\varepsilon$。当 $\theta_0$ 从零变为 $\arcsin(\pi/(2|\varepsilon| w_j))$ 时，该项反号，虽然初角之差趋零，算子范数之差却是 $2$。若有任何角上算子范数连续的酉换框归约到常生成元，则固定时间的传播是两个范数连续因子和一个固定酉算子的积，矛盾。这里的障碍与所选相位规范无关。

## 3　重复本征值可以使任意常对角归约失败

下面的例子说明，简单谱隙条件不能直接换成“不同能级之间满足 (1)，每个能级至多二重”。把每个能级取成一个二维块，置
$$
 A_j=j^2 I_2,\qquad W_j=(1+j)I_2,\qquad
 \Omega=(1,\sqrt2),\qquad e_j=2^{-j}\quad(j\ge1).
$$
不同块之间满足原来的增长间距和计数预算。我们给出一个固定的块对角 $V$，使在趋向零的扰动序列 $\varepsilon=e_j$ 上，对所有 $\alpha\in[1,2]$ 都没有到常值实对角的周期酉归约。

固定一个角带 $h>0$。给每个 $j$ 取正好标签 $\lambda_j$ 足够小，使 $m_j^0=\lambda_j/\sqrt2<e_j^2/2$。零波形在该质量有恒等正规框架，初始共有角带可任取。固定通道扰动为 $x=1$，用[奇异连续谱构造](singular-cantor.md)，选
$$
 0<m_j<e_j^2,\qquad \|f_j\|_h\le1,\qquad
 B_j=A_{\rm ch}\big(m_j(-\sqrt2\,e_D+4f_j e_R)\big),
$$
使 $-i(L-B_j)$ 没有非零本征向量。这里 $A_{\rm ch}(v)=iv\cdot S/2$。令
$$
 V=\bigoplus_{j\ge1}(-i B_j/e_j).
$$
该算子实角自伴，甚至在无权算子 Wiener 范数下，逐块范数之和也至多为 $C\sum e_j<\infty$。各块及外频都已固定，$V$ 与 $\varepsilon,\alpha$ 无关。

当 $\varepsilon=e_j$，第 $j$ 块的方程正是 $B_j+i\alpha j^2 I_2$。加标量常量只平移本征方程的实频率。若全系统有到常值实对角的周期酉归约，则将换框的任一列投影到该块，就得到一个 $L^2$ 向量，它沿基流传播为该块的解乘以一个标量特征相位。故它满足该块的分布本征方程，必须为零。理由是把沿流等式与光滑测试函数积分，将基角平移移到测试函数上，再对时间在零点求导。即使框架只可测且共轭等式对每个时间几乎处处成立，这个论证仍成立。

可数列的投影几乎处处同时为零，与换框为满射酉算子矛盾。因此这个例子真正破坏了到常对角的归约。若只要求保留随角变化的二维块，原方程已经有该结构。两个结论的目标不同。
