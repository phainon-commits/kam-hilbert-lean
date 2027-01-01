# 裸平方谱连通链的一次四次正规化

沿用[无随机频移的连通链定理](pure-theorem.md)的记号。记 $Ae_j=j^2e_j$，$D_2=D(A)$，令 $V_{j,j+1}=V_{j+1,j}=j$，其余矩阵元为零。原位置作用量是 $I_j=|z_j|^2/2$，四次扭转为 $T=\frac12\sum_j I_j^2$。扰动 $P$ 的次数有固定上界，从四次起，各单项系数按支撑直径指数衰减。

## 1　均匀谱漂移与四次除数

置 $\kappa_j=j/(2j+1)$、$\kappa_0=0$，令 $K_{j,j+1}=\kappa_j$、$K_{j+1,j}=-\kappa_j$。$K$ 在 $\ell^2$ 上有界反自伴，在 $D_2$ 的图范数中也有界。在有限支撑列上直接计算得 $[K,A]=V$，并且 $[K,V]$ 只含主对角及其两侧第二条对角线。其非零位置的公式是

$$
 \begin{aligned}
 [K,V]_{jj}&=2\bigl(j\kappa_j-(j-1)\kappa_{j-1}\bigr),\\
 [K,V]_{j,j+2}&=(j+1)\kappa_j-j\kappa_{j+1}
       =\frac{2j(j+1)}{(2j+1)(2j+3)} .
 \end{aligned}
 \tag{1}
$$

主对角有界，因为 $s^2/(2s+1)$ 在 $s\ge0$ 上的导数有界。反向的第二对角由自伴性给出相同的界。第一换位在 $D_2\to\ell^2$ 中连续，第二换位延拓为 $\ell^2$ 上的有界算子。对 $e^{sK}Ae^{-sK}$ 在共同图域中求导两次并作积分，得到

$$
 e^{\varepsilon K}Ae^{-\varepsilon K}
   = A+\varepsilon V
      +\varepsilon^2\int_0^1(1-t)e^{t\varepsilon K}[K,V]e^{-t\varepsilon K}\,dt.
 \tag{2}
$$

积分项的算子范数一致有界，两种实符号的 $\varepsilon$ 都适用。由最小最大值原理，按递增顺序编号的本征值满足 $|\mu_j-j^2|\le C|\varepsilon|^2$。这些本征值就是[整链谱基](chain-spectrum.md)中各个分离圆周内的本征值。取该章的酉矩阵 $S$，则 $S^{\pm1}-1$ 的矩阵元为 $O(|\varepsilon|e^{-c|i-j|})$。下文只用此矩阵界和 $\sup_j|\mu_j-j^2|\le1/8$，所以具有这两项性质的其他线性系统也可采用同一正规化。

对四次单项 $v^\alpha\bar v^\beta$，记 $m_i=\alpha_i+\beta_i$、$k=\alpha-\beta$。支撑 $E$ 是 $m_i>0$ 的全体位置，$n=\min E$，$d=\operatorname{diam} E$。取固定整数 $N$ 足够大，只保留

$$
 n\ge N,\qquad d\le n^{1/4}.
 \tag{3}
$$

将四个槽的位置写成 $n+s_\iota$，其中 $0\le s_\iota\le d$，符号 $\eta_\iota=1$ 对应 $v$，$-1$ 对应 $\bar v$。有

$$
 k\cdot(j^2)_j=n^2\sum_\iota\eta_\iota
             +2n\sum_\iota\eta_\iota s_\iota
             +\sum_\iota\eta_\iota s_\iota^2 .
$$

若第一和非零，则绝对值至少 $n^2-8nd-4d^2>0$。若第一和为零而第二和非零，绝对值至少 $2n-4d^2>0$。若三个和均为零，正负各有两个槽，它们的偏移量之和、平方和相同，故乘积也相同，两个无序对相等。这给出 $k=0$。于是对 (3) 内的非零净角，

$$
 |k\cdot(j^2)_j|\ge1,\qquad |k\cdot\mu|\ge1-\tfrac18|k|_1\ge\tfrac12 .
 \tag{4}
$$

限制 (3) 的支撑取所有槽的位置，包含被共轭配对抵消的槽。$N$ 是确定的，与 $\varepsilon$ 无关。

## 2　带位置标记的绝对系数

把 $v,\bar v$ 复化为独立变量。用 $\nu=(\alpha,\beta)$ 记单项，$m$ 为总次数，$E_\nu,d_\nu$ 为位置支撑和直径。对无常数项的向量级数 $U$，给输出位置 $i$ 并入支撑，记 $d_{i,\nu}=\operatorname{diam}(\{i\}\cup E_\nu)$。下列向量输出的上确界包括两类复坐标：

$$
 \begin{aligned}
 \mathcal A_{B,c}(G)
 &=\sup_l\sum_{\nu:\,l\in E_\nu}|G_\nu|B^m e^{c d_\nu},\\
 \mathcal V_{B,c}(U)
 &=\sup_i\sum_\nu |U_{i,\nu}|B^m e^{c d_{i,\nu}} .
 \end{aligned}
 \tag{5}
$$

有限次数且系数按直径指数衰减的标量式有有限的 $\mathcal A_{B,c}$，其中 $B$ 可任意固定，$c$ 小于系数衰减指数。确切地，给定锚点 $l$、次数 $m$ 和直径 $d$，各槽都在 $[l-d,l+d]$，至多有 $[2(2d+1)]^m$ 种。固定次数下对此计数乘指数后可和。

每个被代换的槽位置都属于原区间和该插入项的带输出区间，故并集连通。最后的带输出直径至多为原带输出直径加各插入项的带输出直径。因此

$$
 \mathcal V_{B,c}(D\circ U)\le\mathcal V_{B',c}(D)
 \quad\text{若 }\mathcal V_{B,c}(U)\le B'.
 \tag{6}
$$

逐槽展开乘积差也适用此直径估计，每一项至多额外出现外次数的因子。绝对系数的逐项控制也保证相应的系数求和绝对收敛。

标量复合要在最终支撑中指定位置 $l$。每个贡献项至少有一个插入因子含 $l$，对所有这样的槽求和便是上界。若这个输入槽原在 $i$，该插入因子的加权绝对和至多为

$$
 \mathcal V_{B,c+\eta}(U)e^{-\eta|l-i|},\qquad \eta>0.
 \tag{7}
$$

其余因子直接使用 $\mathcal V_{B,c+\eta}(U)$。固定所选槽的原位置 $i$，外系数按 (5) 以 $i$ 为锚求和。若外次数最多为 $m_*$，只需多付 $m_*$ 及 $\sum_i e^{-\eta|l-i|}$。具体地，

$$
 \mathcal A_{B,c}(G\circ U)\le C_\eta m_*\,\mathcal A_{B',c}(G)
 \quad\text{若 }\deg G\le m_*,\quad \mathcal V_{B,c+\eta}(U)\le B'.
 \tag{8}
$$

对两个代换之差，先取逐槽乘积差。每项有一个因子用差向量，其余因子用原界。若带锚的恰是差槽，就对差槽用 (7)，否则从另一槽取得 (7)。因此 (8) 还有相应的 Lipschitz 估计，乘 $\mathcal V_{B,c+\eta}$ 下的代换差，并多付固定的次数因子。由此可从锚定绝对和控制末次标量复合，所用外次数始终有固定上界。

这些范数也给出底层 Hilbert 球上的解析性。对固定 $m\ge2$ 的标量齐次式，给各单项任取一个固定的槽顺序，得到一个 $m$ 线性表达式。先用上确界范数控制第 $3$ 至第 $m$ 槽，再对前两个槽作 Cauchy 不等式。第一个 Cauchy 平方和按第一槽的位置归组，第二个按第二槽归组，各自都由 $\mathcal A_{B,c}(G_m)B^{-m}$ 控制其系数和。这给出连续 $m$ 线性式，其范数至多为 $\mathcal A_{B,c}(G_m)B^{-m}$。在任意严格小于 $B$ 的 Hilbert 球上，对次数求和且可逐阶微分。该论证同样控制全单项的绝对值和。对向量式，先固定第一输入槽的位置 $j$，每个输出 $i$ 的系数和可多取一个 $e^{-c|i-j|}$。对第一槽使用这张 Schur 矩阵，对其余槽用上确界范数，得到齐次向量式的同类 Hilbert 范数界。乘 $(1+i^2)/(1+j^2)$ 仅带来固定的距离多项式。故在小于 $B$ 的底层球内，向量级数也在 $D_2$ 中解析。收敛估计只用一个图范数因子与其余底层范数因子，所以工作域可容纳底层球内任意有限图范数的点。

## 3　中点代换与图域

写 $z=Sv$。在谱坐标内有

$$
 H(Sv)=H_2(v)+T(v)+Q(v),\qquad
 H_2=\sum_j\mu_j I_j,\qquad Q=T\circ S-T+\varepsilon P\circ S .
$$

由 $S-1$ 的指数矩阵界和 (8)，对任意固定 $B$，$Q$ 的 $\mathcal A_{B,c}$ 范数为 $O_B(|\varepsilon|)$，并且次数仍有固定上界。选择 $c$ 时预留 (7) 所需的指数。用 $\Pi_0$ 取 $Q_4$ 中符合 (3) 且 $k=0$ 的项，用 $\Pi_*$ 取符合 (3) 且 $k\ne0$ 的项。令 $Z=\Pi_0 Q_4$、$G=\Pi_* Q_4$，并取实四次 $F$ 满足 $dH_2[X_F]=-G$。按 $X_{H_2}(v)_j=i\mu_j v_j$ 的约定，$F$ 的系数是 $G$ 的相应系数除以 $ik\cdot\mu$。由 (4)，$F$ 保留了 $O_B(|\varepsilon|)$ 的锚定界，且共轭配对保持实性。$Z$ 仅是作用量的二次式，其 Hessian 的 $(i,j)$ 元为 $O(|\varepsilon|e^{-c|i-j|})$。由 $\sigma(s)=\log(es)[\log(e\log(es))]^p$ 的导数趋零，有

$$
 |\sigma_i-\sigma_j|\le C_\delta+\delta|i-j|
 \quad\text{对每个 }\delta>0\text{成立}.
 \tag{9}
$$

因此 $Z''$ 的行列和容许任意固定次作用量权比，并仍为 $O(|\varepsilon|)$。

令 $D=X_F/2$，$U_\pm(y)=y\pm D(y)$。$D$ 是三次式，求导删去的槽就是输出位置，所以各项的带输出直径至多为原单项直径。于是 $\mathcal V_{B,c}(D)\le C_B|\varepsilon|$。对任意预定的 $B$，以 $\mathcal V_{B,c}(W)\le2B$ 为工作域，解

$$
 W_\pm(x)=x\mp D(W_\pm(x)).
 \tag{10}
$$

绝对系数的空间完备，恒等映射的范数为 $B$。由 (6) 及三次乘积的差分估计，右端在此闭球内映入，且 Lipschitz 常数至多 $C_B|\varepsilon|<1/2$。缩小与 $B$ 对应的扰动门槛，得到逆级数和估计

$$
 \mathcal V_{B,c}(W_\pm-\mathrm{id})\le C_B|\varepsilon|.
 \tag{11}
$$

不同工作半径的逆级数在交叠处一致，因为从三次起递推的系数唯一。这些级数在严格较小的 Hilbert 球上解析，并由同一方程的点态压缩给出实际逆。工作半径可预先取得足够大，使两逆及其复合涵盖所用的固定大球。定义

$$
 y=W_-(x),\qquad v=U_+(y),\qquad
 \Phi=S U_+ W_-,\qquad \Phi^{-1}=U_- W_+ S^{-1}.
 \tag{12}
$$

$W_\pm-\mathrm{id}$ 和 $v-x$ 都从三次起，其 $\mathcal V_{B,c}$ 范数为 $O_B(|\varepsilon|)$。由 (6)，$\Phi-\mathrm{id}$ 和 $\Phi^{-1}-\mathrm{id}$ 也有此界，可在稍大的输入半径估计 $S^{\pm1}$。因此从稍大半径逐项取导，在所需固定大球上对 $\Psi=\Phi,\Phi^{-1}$ 都有

$$
 |\partial_j(\Psi-\mathrm{id})_i|\le C_B|\varepsilon|e^{-c'|i-j|}.
 \tag{13}
$$

坐标导数可按两份独立复变量取。第 2 节的 Schur 估计给出图域中的解析性及近恒等界，保强域的双向性来自 (12)。

设 $r_i=e^{-4(\sigma_i-1)}$。任意预定倍数的 $r$ 盘都包含于某个固定的大底层球。由 (9)，$r_j/r_i\le C_\eta e^{\eta|i-j|}$。将 (13) 共轭到归一化坐标，并由 $\Psi(0)=0$ 沿线段积分，得到

$$
 \begin{aligned}
 r_i^{-1}|(\Psi(x)-x)_i|&\le C_B|\varepsilon|,\\
 r_i^{-1}|\partial_j(\Psi-\mathrm{id})_i|r_j
       &\le C_B|\varepsilon|e^{-c''|i-j|}.
 \end{aligned}
 \tag{14}
$$

在标记第一输入槽的齐次向量估计中也可用这个权比，其他槽只需 $r_j\le1$，故解析性同样成立于带范数 $\sup_i |x_i|/r_i$ 的多圆盘。相同论证允许用 $r$ 的任一固定正幂。线性 $S^{\pm1}$ 的估计已包含在 (13)、(14) 中。

在实点记 $\omega_{\rm s}$ 为原辛形式。$D'(y)$ 是 $F$ 的实对称 Hessian 乘固定复结构和常数，故
$\omega_{\rm s}(D'h,k)+\omega_{\rm s}(h,D'k)=0$。可先在有限支撑方向上取 Hessian，再由同 (13) 的矩阵界传到 $\ell^2$。于是

$$
 \omega_{\rm s}((1+D')h,(1+D')k)
 =\omega_{\rm s}((1-D')h,(1-D')k).
$$

$U_+W_-$ 由此保辛，$S$ 酉，所以 $\Phi$ 是底层 Hilbert 球上的实解析辛变换。

## 4　余项的全次数锚定和

在图域中，二次能量的两端差有精确形式

$$
 H_2(y+D(y))-H_2(y-D(y))
   =dH_2(y)[X_F(y)]=-G(y).
$$

同一等式在二次型域也成立，因为上述域估计对线性权 $1+j$ 同样有效，等式可由有限支撑逼近得到。标量非线性部分在底层 Hilbert 球上绝对收敛。因此 (12) 给出

$$
 H(\Phi(x))=H_2(x)+T(x)+Z(J)+R(x),\qquad J_i=|x_i|^2/2,
 \tag{15}
$$

其中

$$
 \begin{aligned}
 R(x)={}&(Q_4-G-Z)(x)+Q_{\ge5}(x)\\
       &+T(v)-T(x)+Q(v)-Q(x)-\bigl(G(y)-G(x)\bigr).
 \end{aligned}
 \tag{16}
$$

第二行从六次起，因为 $v-x$ 与 $y-x$ 从三次起，而外函数最低四次。每个差分包含一次 $O_B(|\varepsilon|)$ 的代换差。留出 (7) 的指数，应用 (8) 的乘积差估计，对任意预给 $B\ge1$，缩小相应的扰动门槛即得

$$
 \mathcal A_{B,c}(R)\le C_B|\varepsilon| .
 \tag{17}
$$

这里 $c>0$ 可取为原衰减指数的固定一部分。特别是每个 $m$ 次系数至多为 $C_B|\varepsilon|B^{-m}e^{-cd}$，包括有限头部任意高次的项。四次余项只可能有 $n<N$ 或 $d>n^{1/4}$。式 (17) 控制最后一次实际复合后的锚定和，保留了可用于[归一化速度场](pure-field.md)的直径指数。
