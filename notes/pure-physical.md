# 从归一化整图到平方谱原方程

本章完成[平方谱定理](pure-theorem.md)。记 $z=\Phi(x)$ 为第 114 章的物理变换，$A=\operatorname{diag}(a_j)$，$H_0=Z''$。新整图使用的是归一化截面
$$
 \varphi=\theta+u(\theta,\xi),\qquad
 J=J^0(\xi)+\gamma A v(\theta,\xi).
$$
与[先前的整链抽样](chain-physical.md)相比，作用量修正含有 $A$，标签距离则改为 $d_2$。先逐一说明这些变化如何影响原样本。

## 1　原作用量切片

固定全部初相。令 $x(0)=\Phi^{-1}(z(0))$，$t_j=|x_j(0)|^2/(2a_j)-1$，$\varphi_j=\arg x_j(0)$。第 114 章中两方向的归一化导数差均为 $O(|\varepsilon|)e^{-c|i-j|}$。故由第 111 章式 (1) 的逐位置计算，对第 $i$ 条原切片有
$$
 \begin{aligned}
 \|t-s\|_\infty&\le C|\varepsilon|,\qquad
 \|\Delta(t-s)\|_1\le C|\varepsilon||\Delta s_i|,\\
 \operatorname{dist}_\infty(\varphi,\varphi')&\le C|\Delta s_i|.
 \end{aligned}
$$
$\varphi$、$t$ 积连续，所有相角都有定义。

按第 111 章的逐系数裁剪延拓，用 $d_2$ 替代 $d_r$。$d_2$ 在扩大盒上仍给积拓扑，所需绝对可和的逐系数差商由[带权迭代](pure-newton.md)给出。反解角以后令 $g=\gamma v$，有
$$
 \|g\|_1\le C\gamma,\qquad
 \|\Delta g\|_1\le c d_2(\xi,\xi')
             +C\gamma\operatorname{dist}_\infty(\varphi,\varphi').
$$
$c$ 能在取初始小量时一并任意缩小。

中心频率与作用量线性相关。令
$$
 y=t-g(\varphi,\xi),\qquad
 \xi=y+A^{-1}H_0 A(1+y).
 \tag{1}
$$
$A^{-1}H_0 A$ 的矩阵元至多为 $C|\varepsilon|e^{-c'|i-j|}$。于是它作用于 $\ell^\infty$、$\ell^1$ 和 $d_2$ 的差列时，范数均为 $O(|\varepsilon|)$。第三个界只需额外乘 $(j/i)^2$。故 (1) 在扩大盒上保持取值范围并按 $d_2$ 收缩。逐次求解得到唯一、积连续的延拓标签 $\xi(s)$。

沿上述一维切片，先以 $d_2$ 估 (1) 得 $d_2(\xi,\xi')\le C|\Delta s_i|$。于是
$$
 \|\Delta g\|_1\le C(c+\gamma)|\Delta s_i|,\qquad
 \|\Delta y\|_1\le C|\Delta s_i|.
$$
再从 (1) 减去 $s$ 并取差列，可得
$$
 \|\Delta(\xi-s)\|_1\le
      C(c+\gamma+|\varepsilon|)|\Delta s_i|\le\tfrac12|\Delta s_i|.
 \tag{2}
$$

对模式 $k\ne0$，取最大化 $|k_i|a_i$ 的位置 $i$。$k\cdot\Omega$ 的所有割线与 $k_i$ 同号，斜率模至少为 $|k_i|a_i/2$。[相对共振窗](pure-count.md)的半宽为 $\gamma a_{i(k)}/D(k)$，$i(k)$ 为最小活动位置。因 $|k_i|a_i\ge a_{i(k)}$，原样本切片中坏窗的长度至多 $4\gamma/D(k)$。由壳求和及 Fubini，补概率至多 $C\gamma$。

取 $\gamma=C_1\sqrt{|\varepsilon|}$，先按迭代门槛固定 $C_1$，再令 $|\varepsilon|$ 充分小。保留样本集是闭集。真标签处延拓与原图相同，(1) 正好给出 $a(1+t)=J^0+\gamma A v$，所以样本在真图上，且在构造的图族中标签唯一。

## 2　环面上的解

固定真标签。由中心范围和归一化图的界，每个 $|x_j|\asymp r_j$。原坐标变换在归一化盘上的位移为 $O(|\varepsilon|)$，所以同样的双边界对 $|z_j|$ 成立。逐位置连续性及统一的尾平方和
$$
 \sum_{j>n}(1+j^4)|z_j|^2\le C\sum_{j>n}(1+j^4)a_j
$$
给出图域连续性。角反解与 $\Phi^{-1}$ 给出单射，故为紧嵌入。

由整图方程，$Lu,Lv$ 在实角上有界，故角速为 $\Omega_j+O(1)$，作用量速为 $O(a_j)$。从
$x_j=\sqrt{2J_j}\exp(i\varphi_j)$
得到 $|\dot x_j|\le C(1+j^2)r_j$。坐标导数尾平方和一致趋于零，轨道在 $\ell^2$ 连续可微。$\Phi$ 在该工作球中实解析且辛，并保持强域。对有限方向微分精确能量等式，再用底层空间中稠密性传递，即如第 111 章第 3 节得到实际方程。静态自伴线性部分和局部 Lipschitz 非线性保证唯一性。轨道由整图给出全部实时间。频率无整数关系，由有限角特征标的一致逼近得等分布。

## 3　有限角方向的闭张成

在某点设 $B=\operatorname{diag}(\sqrt{2J_i})$。转去各位置相角，并写 $q=B h$，其中 $h$ 是任意有限支撑实角向量。径向及切向分量是
$$
 \big(\gamma B^{-1} A(Dv) B^{-1}q,\quad
            (1+B(Du)B^{-1})q\big).
$$
两个校正矩阵的第 $(i,j)$ 元所多付的因子至多为 $C r_i/r_j$，已由整图角导数的外指标比值预算控制。因此它们在底层实 $\ell^2$ 上的算子范数都很小，切向分量的算子可逆。

有限 $q$ 稠密，闭张成是整个切向 $\ell^2$ 上的有界算子图。整图的带权各向同性乘回 $\gamma$ 就给原辛形式下的各向同性，故该算子自伴，其图等于自身的辛正交补。$D\Phi$ 把这个结论带回物理空间，从而完成证明。

四次消去的分母只用到了第 113 章式 (3)，后续反演只使用实际好标签上的相对界。对第 113 章式 (1) 的固定三对角原链，这些条件对每个充分小的非零 $\varepsilon$ 分别成立。作用量好集可以随 $\varepsilon$ 与初相而变，未要求同一组样本对所有扰动强度同时有效。

