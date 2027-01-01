# 临界阶扰动的精确消去

本章证明[临界谱隙阶定理](endpoint.md)的第一步。目标是得到静态的无界对角以及有界的小余项。角上的无界对角相位不能直接作用在任意非局部矩阵的复带上。我们在引入该相位之前，先对真正留下的扰动证明逐角模的有限空间支撑。

## 1　低角模所在的非对角部分

令 $P=\varepsilon V$，以
$$
 \|Y\|_{\mathcal P}=\|YW^{-1}\|_{h,[1,2],1}
                         +\|W^{-1}Y\|_{h,[1,2],1}
$$
表示临界阶范数。两组有界算子的相容性是逐项闭条件，所以该空间完备。对每个模式 $k$，令 $\omega=k\cdot\Omega$，$b=C_\Omega L(k)$，$J_k=2b/c$。取 $Q_k$ 投影到 $w_j<J_k$ 的有限坐标块。记 $\mathcal D$ 为取对角算子。定义
$$
 \Pi_k Y=Y-Q_kYQ_k-\mathcal D((1-Q_k)Y(1-Q_k)).
$$
它保留 $i\ne j$ 且 $\max(w_i,w_j)\ge J_k$ 的元。各项在有界算子上范数不超过 $1$，且与左右乘对角权相容，故 $\|\Pi\|_{\mathcal P\to\mathcal P}\le3$。交替 $i,j$ 和反转 $k$ 不改变掩码，保持实角 Hermitian 条件。

对满足 $\Pi X=X$ 的 Hermitian 矩阵函数，在保留区域置
$$
 d_{ij}=\omega-\alpha(a_i-a_j),\qquad
 \widehat S_{k,ij}=\widehat X_{k,ij}/d_{ij},
$$
其余置零。$S$ 实角反厄米。由谱隙假设和 $\alpha\ge1$，
$$
 |d_{ij}|\ge |a_i-a_j|/2
      \ge (c/2)|i-j|\max(w_i,w_j),\qquad
 D_\Omega S-[i\alpha A,S]=iX .
 \tag{1}
$$

## 2　行平方和为什么够用

若数值矩阵 $F$ 满足 $\sum_j|F_{ij}|^2\le C_F^2$，则它是算子范数上的有界 Schur 乘子。在任意有限行列截断上，
$$
 \begin{aligned}
 \sum_i\left|\sum_j F_{ij}Y_{ij}v_j\right|^2
 &\le C_F^2\sum_j |v_j|^2\sum_i |Y_{ij}|^2\\
 &\le C_F^2 \|Y\|^2 \|v\|^2 .
 \end{aligned}
$$
先取有限支撑 $v$，再让行集合增加并用稠密性，即得无限维结论。若 $|F_{ij}|\le C/(1+|i-j|)$，则 $C_F\le3C$ 足够。这个证明不会把矩阵算子范数替换成所有元的绝对和。

在保留区域，以 $Z_{ij}$ 表示满足 $|Z_{ij}|\le\max(w_i,w_j)+|\omega|$ 的固定系数。由 (1) 及 $|\omega|\le c\max(w_i,w_j)/2$，
$$
 \begin{aligned}
 |Z_{ij}/d_{ij}(\alpha)|&\le\frac{4/c+2}{1+|i-j|},\\
 |Z_{ij}(d_{ij}(\alpha)^{-1}-d_{ij}(\beta)^{-1})|
 &\le\frac{8/c+4}{1+|i-j|}|\alpha-\beta|.
 \end{aligned}
 \tag{2}
$$
第二行直接用 $|a_i-a_j|/|d_{ij}(\beta)|\le2$。两式在掩码外取零。分别使用 $w_i,w_j$ 作分子，作用到 $XW^{-1},W^{-1}X$，给出 $S$ 在 $\mathfrak h,\mathfrak h_W,\mathfrak h_{-W}$ 上的 Wiener 及参数 Lipschitz 界。分子取 $\omega$，得到 $\|D_\Omega S\|_{\mathcal P}\le C\|X\|_{\mathcal P}$。每次先对固定参数对估差，再求 Fourier 和。

交换子要单独处理。$(a_i-a_j)/d_{ij}$ 一般并不逐行平方可和。由 (1) 直接有
$$
 [A,S]_k=\alpha^{-1}(\omega\widehat S_k-\widehat X_k).
$$
因此 $\|[A,S]\|_{\mathcal P}\le C\|X\|_{\mathcal P}$。在有限支撑向量上先用坐标等式，右侧属于 $\mathfrak h$，从而 $S$ 作用后的向量确实在 $D(A)$ 内。再由闭性得到
$$
 (1+A)S(1+A)^{-1}=S+[A,S](1+A)^{-1}.
$$
由于 $W(1+A)^{-1}$ 有界，这还给出图域上的同阶估计。式 (2) 与有限截断的相接见 `KAMEndpoint.critical_inverse` 及 `critical_inverse_diff`。无限维延拓和图域论证在本文完成。

## 3　一次固定点消去整个保留区

记 $\mathcal C_v^X Y=e^{-vS(X)}Y e^{vS(X)}$。采用旧状态等于 $e^{S(X)}$ 乘新状态的约定。对 $e^{-vS}A e^{vS}$ 在图域上求 $v$ 导数，再用 $e^{-S}D_\Omega e^S=\int_0^1\mathcal C_v^X(D_\Omega S)\,dv$，得到完整新算子为 $\alpha A+P'$，其中
$$
 P'=\mathcal C_1^X P-\int_0^1\mathcal C_v^X X\,dv .
$$
同调恒等式恰好抵消无界常量产生的项。指数求导可先缩任意小正角带，再逐系数识别。右端范数在原带中就能计算。

求 $\Pi P'=0$ 等价于在 $\Pi X=X$ 上解
$$
 X=F(X)=\Pi\left[
  P+(\mathcal C_1^X-1)P-\int_0^1(\mathcal C_v^X-1)X\,dv
 \right].
$$
临界阶矩阵的左右乘使用前述三层空间的界。例如
$(SY)W^{-1}=S(YW^{-1})$，$W^{-1}SY=(W^{-1}SW)(W^{-1}Y)$。另一侧同理。由指数级数或两点差分积分，在单位小球内有
$$
 \begin{aligned}
 \|F(X)-\Pi P\|_{\mathcal P}
 &\le C(\|P\|_{\mathcal P}+\|X\|_{\mathcal P})\|X\|_{\mathcal P},\\
 \|F(X)-F(Y)\|_{\mathcal P}
 &\le C(\|P\|_{\mathcal P}+\|X\|_{\mathcal P}+\|Y\|_{\mathcal P})
                  \|X-Y\|_{\mathcal P}.
 \end{aligned}
$$
取半径 $6\|P\|_{\mathcal P}$ 的实角 Hermitian 闭球并令 $|\varepsilon|$ 充分小。收缩映射给出解，第一换框 $B=e^{S(X)}$ 及其逆与恒等之差是 $O(|\varepsilon|)$。$P'$ 仍为 $O(|\varepsilon|)$ 的临界阶矩阵。

分解 $P'=\Sigma+R$，其中 $\Sigma$ 是完整对角。由 $\Pi P'=0$ 得
$$
 R_k=Q_k R_k Q_k,\qquad \|R_k\|\le J_k\|R_k W^{-1}\|.
 \tag{3}
$$
这是实际余项的恒等式。即便固定点中的矩阵乘法反复混入大指标，最后仍能保证每一输入 Fourier 模的两侧都在有限块内。

## 4　对角相位只在有限块内取复带界

以零均值解 $D_\Omega\Phi=\Sigma-\langle\Sigma\rangle$，置 $G=e^{i\Phi}$。由 $g(t)=o(t)$，乘子 $\exp(g(L(k))-(h-h_1)L(k))$ 在任意 $h_1<h$ 有界，故
$$
 \|\Phi W^{-1}\|_{h_1,[1,2],1}\le C|\varepsilon| .
$$
在实角对角相位酉，换框后得到
$$
 \Lambda^0=\alpha A+\langle\Sigma\rangle,\qquad P_0=G^{-1}R G.
$$
先对每个输入 $R_k$ 用 (3)，令 $G_k=\exp(iQ_k\Phi Q_k)$。实角上 $G^{-1}R_kG=G_k^{-1}R_kG_k$。而 $G_k^{\pm1}$ 的 Wiener 范数至多为 $e^{C|\varepsilon|J_k}$，差商再付 $C|\varepsilon|J_k$。取 $E=e^{\kappa W}$，则
$$
 |E G_k^{-1} R_k G_k E|_{h_1}
 \le J_k e^{(2\kappa+C|\varepsilon|)J_k}\,\|R_kW^{-1}\|.
$$
差商中，一项把右边的 $R_k$ 换成差商，另外两项各多付 $C|\varepsilon|J_k$。乘回 $e^{ik\cdot\theta}$，固定 $0<h_2<h_1$。先取 $\kappa>0$ 小，再限制 $|\varepsilon|$，使 $(2\kappa+C|\varepsilon|)J_k\le(h_1-h_2)L(k)/2$。余下带宽吸收 $J_k,J_k^2$，对模式求和得
$$
 \|E P_0 E\|_{h_2,[1,2],1}\le C|\varepsilon| .
 \tag{4}
$$
含无界权的等式指 $P_0=E^{-1}Y E^{-1}$ 且右边控制 $Y$。卷积后不再声称 $P_0$ 的第 $k$ 个系数满足原来的支撑条件。下章只需 (4) 的无权版本。
