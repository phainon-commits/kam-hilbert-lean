# 连通链中原坐标的抽样与动力学

本章完成[连通链定理](chain-theorem.md)。把上章的最终坐标统一记为 $x$，原坐标为 $z=\Phi(x)$。$v$ 以下只表示整图的作用量修正。固定全部谱数据和原物理相角列 $\chi$。

## 1　原初态的两次反解

取 $X=[0,1]^{\mathbb N}$，$X^+=[-1/4,5/4]^{\mathbb N}$。$s\in X$ 为原抽样参数。按[合成估计](chain-synthesis.md)式 (3)，$\Phi^{-1}$ 在 $u=4$ 的所需固定倍数盘上存在。对 $x_0=\Phi^{-1}(z(0))$，记
$$
 f_j=e^{i\chi_j}\sqrt{1+s_j},\quad
 x_{0,j}/(\sqrt2\,r_j)=f_j+h_j,\quad
 t_j=|f_j+h_j|^2-1,\quad \varphi_j=\arg(f_j+h_j).
$$
有 $\|h\|_\infty\le C|\varepsilon|$，且沿第 $i$ 条原切片有
$$
 |\Delta h_j|\le C|\varepsilon|e^{-c|i-j|}|\Delta s_i|.
$$
这是将式 (3) 用在两归一化点间的线段上。$|f_j+h_j|\ge1/2$。因而
$$
 \begin{aligned}
 \|t-s\|_\infty&\le C|\varepsilon|,\\
 \|\Delta(t-s)\|_1&\le C|\varepsilon||\Delta s_i|,\qquad
 \operatorname{dist}_\infty(\varphi,\varphi')\le C|\Delta s_i|.
 \end{aligned}
 \tag{1}
$$
第二行对 $2\operatorname{Re}(\bar f_j h_j)+|h_j|^2$ 逐项作差并对指数列求和。相角用圆距离。

将[整图](chain-kam.md)的 $u,v$ 按每个状态坐标与 Fourier 模式作裁剪的 McShane 延拓，保持实性和相反模式配对。先延拓再解 $\varphi=\theta+u(\theta,\xi)$，所得 $g=\gamma v/a$ 仍满足上章末尾的两个估计。延拓使用 $d_r(\xi,\xi')=\sup_j r_j|\xi_j-\xi'_j|$，它在扩大盒上诱导积拓扑。实际角逆由有界角位移的压缩迭代得到。每个有限步积连续，统一收敛后仍积连续。这里依赖对每个状态系数分别可和的统一包络。

逐坐标乘除记作 $a y$ 或 $y/a$。令
$$
 F(y)=a^{-1}\nabla N\big(a(1+y)\big)-1
     =y+E(y),\qquad E(y)=a^{-1}\nabla Z\big(a(1+y)\big).
$$
在 $-1/3\le y_j\le4/3$ 上，$E$ 的上确界范数及它在上确界、$d_r$、可和差三个距离中的 Lipschitz 常数均为 $O(|\varepsilon|)$。其导数绝对包络为 $(a_j/a_i)H^\#_{ij}$。在第二种距离中只需乘回 $r_i/r_j$，所得比为 $r_j/r_i$。行列界均来自上章式 (1)，零阶界由 $\nabla Z(0)=0$ 积分得出。

求解
$$
 y=t-g(\varphi,\xi),\qquad \xi=F(y).
 \tag{2}
$$
由 (1)、$\|g\|_1\le C\gamma$ 及 $E$ 的零阶界，右端把 $X^+$ 映入自身。$g$ 对标签的差商可任意小，故 (2) 在完备的 $d_r$ 距离中收缩。于是每个样本有唯一的延拓标签。$t,\varphi$ 是积连续的，因为第 109 章式 (3) 的归一化导数包络在每行有可和尾部。$F$ 也由行包络积连续。逐次逼近给 $\xi(s)$ 的积连续性。

## 2　切片回到原产品概率

只改变 $s_i$。收缩估计和 (1) 给 $d_r(\xi,\xi')\le C|\Delta s_i|$。因此
$$
 \|\Delta g\|_1\le (Cc+C'\gamma)|\Delta s_i|,
$$
其中 $c$ 可在整图迭代前取得任意小。再由 (1)、(2)，先得 $\|\Delta y\|_1\le C|\Delta s_i|$，后得
$$
 \|\Delta(\xi-s)\|_1\le\tfrac12|\Delta s_i| .
 \tag{3}
$$
这里仅要求改变量可和。原坐标变换误差和扭转修正各自未必是可和列。

对任一非零模式 $k$，取最大化 $|k_i|a_i$ 的位置 $i$。由 (3)，$k\cdot\Omega(\xi(s))$ 沿这条切片的全部割线都有固定符号，斜率模至少为 $|k_i|a_i/2$。故坏窗 $|k\cdot\Omega|<\gamma/\mathfrak D_c(k)$ 的切片长度至多
$$
 \frac{4\gamma}{\mathfrak D_c(k)|k_i|a_i}
       \le\frac{4\gamma w_{\min\operatorname{supp}k}}{\mathfrak D_c(k)} .
$$
由[局部角长度](chain-entropy.md)一章的壳求和及 Fubini，所有被排除初值的产品概率至多 $C\gamma$。取 $\gamma$ 为充分大的固定倍数乘 $\sqrt{|\varepsilon|}$。

好初态是紧好参考集的连续原像，故为紧集。此时延拓值就是实际图值。由中心方程，$F(y)=\xi$ 等价于 $a(1+y)=J^0(\xi)$，故 (2) 使原初态精确落在所给图上。若另有真好标签，它也须解 (2)，故两者相同。这里的唯一性限于构造出的好图族。

## 3　强解的直接识别

固定一个真好标签。图由 $J=J^0+\gamma v$、$\varphi=\theta+u$ 给出。记
$$
 x_j(\theta)=\sqrt{2J_j(\theta)}\,e^{i\varphi_j(\theta)},\qquad
 z(\theta)=\Phi(x(\theta)).
$$
由 $|x_j|\asymp r_j$ 及第 109 章式 (3)，$|z_j|\asymp r_j$。各坐标积连续，图域平方尾受 $C\sum_{j>m}(1+j^4)a_j$ 一致控制。角逆和 $\Phi^{-1}$ 的存在给出紧嵌入。全体角和好标签的联合像也在图域中紧。

沿 $\theta(t)=\theta_0+t\Omega$，对每个坐标求导。$\Omega\cdot\partial_\theta u$ 与 $\Omega\cdot\partial_\theta v$ 在预留角带上具有加权状态界。故 $|\dot x_j|\le C(1+j^2)r_j$。用第 109 章中 $R_j(3)$ 的范数衡量，坐标尾及导数尾一致趋于零。这给出 $x(t)$ 在稍大半径空间中的连续可微性。链式法则于是给出
$$
 \dot z(t)=D\Phi(x(t))\dot x(t)
$$
并且导数在底层 Hilbert 空间连续。

记 $H_\sharp=H\circ\Phi$。在有限支撑方向 $h$ 上，由整图方程和精确能量等式，
$$
 \omega_{\rm s}(\dot x,h)
  =dH_\sharp(x)[h]
  =dH(z)[D\Phi(x)h].
$$
第一式可以在每个非零振子上直接从作用量与角变量的 Hamilton 方程转换。第二式可在 $R(3)$ 空间用链式法则，该空间连续嵌入强域。由 $z\in D(A_\tau)$，最右端是关于 $D\Phi(x)h$ 的底层连续线性泛函。由导数的辛性及其有界逆，$D\Phi(x)h$ 的这些取值稠密，故 $\dot z=i\nabla H(z)$。静态自伴主部生成的酉群及局部 Lipschitz 非线性在温和积分方程中给出唯一性。所构造轨道全时有定义。最终频率没有整数关系，有限特征标平均及一致逼近给出对推前 Haar 测度的等分布。

## 4　闭切空间的极大各向同性

在图的一点令 $B=\operatorname{diag}(\sqrt{2J_j})$，逐位置转去当前相角。对有限角向量 $h$，置 $q=B h$。径向和切向实分量依次为
$$
 \big(\gamma B^{-1}(Dv) B^{-1}q,\ \ (1+B(Du)B^{-1})q\big).
$$
两处 $B^{-1}$ 都只用于坐标表达。由于 $B_{jj}\asymp r_j$ 且 $\sum_{i,j}w_iw_j(|Du_{ij}|+|Dv_{ij}|)$ 足够小，这两个复合矩阵分别延拓为有界算子和有界可逆算子。有限支撑 $q$ 遍历所有有限支撑实列，故闭张成恰为一个从切向 $\ell^2$ 到径向 $\ell^2$ 的有界算子 $K$ 的图。

前章的各向同性传到闭包。对两向量 $(Kq,q)$、$(Kq',q')$ 写辛配对，就得到 $K=K^*$。任意与图辛正交的 $(a,b)$ 必满足 $a=K^* b$，所以已在图中。最后用 $D\Phi$ 的辛同构将结论传到原坐标。这样得到闭切空间结论，不必在坐标半径趋于零的地方假设存在统一的极坐标邻域。

