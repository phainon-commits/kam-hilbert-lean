# 统一的物理频隙和角正则性补充

这些估计适用于任意已经取得 $\sup_{\theta}\|V-\mathbf1\|\le\eta$ 的周期解析矩阵换框，独立于质量点来自窗口内还是窗口外。记 $d=\sqrt2m$、$Q=-\sqrt2 e_D+4\varepsilon f e_R$，原系数为 $A(mQ)$，目标系数为 $B_\delta=A(-\delta e_D)$。

## 同一质量上的频隙位移

在 $S_D$ 的本征基取正轴单位向量 $v_+$。记 $V_{++}=\langle v_+,Vv_+\rangle$。换框方程 $LV=A(mQ)V-VB_\delta$ 的正轴对角元取平均，得到

$$
(\delta-d)\langle V_{++}\rangle
=-4m\varepsilon\,\langle f(S_RV)_{++}\rangle .
$$

由于 $S_R$ 在此基中无对角，$|(S_RV)_{++}|\le\eta$。又由实角酉性，$\operatorname{Re}V_{++}\ge1-\eta^2/2$。故所有构造出的物理目标频隙共同满足

$$
|\delta-\sqrt2m|\le
\frac{4m_+|\varepsilon|\|f\|_\infty\,\eta}{1-\eta^2/2}.
\tag{1}
$$

此处没有使用截断、窗口大小或命中的共振模。与仅用 $\|V-\mathbf1\|$ 或有限步残余比较相比，可直接得到 $O(|\varepsilon|\eta)$ 的目标位移。

## 窗口内外的同一频隙函数

若两个质量 $m_1,m_2$ 分别有近恒等换框 $V_1,V_2$ 和频隙 $\delta_1,\delta_2$，令 $H=V_1^*V_2$，$K=V_1^*A(Q)V_2$。则

$$
LH=B_{\delta_1}H-H B_{\delta_2}+(m_2-m_1)K .
$$

记 $P_-$ 为负轴投影，$z=\langle P_-V_1v_+,P_-V_2v_+\rangle$，$r=(V_1^*S_RV_2)_{++}$。由 $S_D=\mathbf1-2P_-$，

$$
2iK_{++}=\sqrt2 H_{++}-2\sqrt2 z-4\varepsilon fr.
$$

这里 $|z|\le\eta^2$，$|r|\le2\eta$，而
$\operatorname{Re}H_{++}\ge1-2\eta^2$。对 $LH$ 的正轴对角元平均并代入整理，得到

$$
\left|\delta_2-\delta_1-\sqrt2(m_2-m_1)\right|
\le \frac{2\sqrt2\eta^2+8|\varepsilon|\|f\|_\infty\eta}{1-2\eta^2}
\,|m_2-m_1|.
\tag{2}
$$

这同时证明同一质量的近恒等频隙唯一，即使矩阵换框不同。对 $\eta\le1/4$ 与充分小的 $|\varepsilon|$，右侧系数小于 $\sqrt2$，所以 $\delta(m)$ 在所有已取得解析酉归约的质量上是严格递增的双 Lipschitz 函数。式 (2) 也能跨越不同共振窗和窗外集使用，无需选择同一迭代规范。此结论关于存在整个壳近恒等归约的质量，不把只存在一条跟踪轨道的任意质量自动纳入。

## 对目标频率追加条件

双 Lipschitz 频隙函数允许在构造出的质量族上再剔除目标频率坏集。若要求 $(\Omega,\delta(m))$ 无任何非零整数关系，需删去的频隙值可数，质量逆像也可数。若要求

$$
|k\cdot\Omega+l\,\delta(m)|
\ge\gamma_{\rm out} (1+|k|_1+|l|)^{-\tau_{\rm out}}
\quad ((k,l)\ne0),
$$

可取 $\tau_{\rm out}>\max(d,\sigma_0)$，其中 $\sigma_0$ 为外频已给指数。$l=0$ 由外频条件处理。$l\ne0$ 的单个坏窗长度至多相应的 $2\gamma_{\rm out}/|l|$ 倍。对 $|k|_1+|l|$ 分层，$k$ 数为 $O(2^{dj})$，$l$ 的倒数和为 $O(j+1)$，所以紧频率区间的总坏长为 $O(\gamma_{\rm out})$。由 (2) 拉回到质量仍是同阶。令 $\gamma_{\rm out}=o(|\varepsilon|/\eta)$ 不改变全局精确首项。有限轮使用的逐轮阈值递减，不直接推出极限频率具有预先指定的统一 Diophantine 常数。

在开始处从 $f$ 的正 Wiener 带中预留共同带宽 $\rho>0$。窗内的共振旋转只造成有限 Fourier 平移，取零平均原函数可统一从 $\rho$ 缩到 $\rho/2$。窗外也在 $\rho/2$ 内开始迭代。两处都可用几何递减的缩带，使累计损失至多 $\rho/4$，代价记入各有限截断的小性门槛。对每一级固定截断与闭片按该门槛取足够小的 $p$，再增加截断，就能在同一条正带上获得解析换框。旋回 $R_k^{-1}\mathcal T R_k$ 会放大复带上的非轴向 Fourier 模，固定阶角导数也会引入 $|k|_1$ 的幂，因此沿此选择只得到统一的实角近恒等距离。目标频隙可按 (2) 在各块上拼接。对每个固定 $p$，矩阵的全局 Lipschitz 选择使用目标频隙的非共振条件及共同复带上的有限 Wiener 界，见[全区间定理](global-gap.md)的正平均规范。
