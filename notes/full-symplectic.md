# 瞬时谱坐标与精确辛变换

[满维定理](full-theorem.md)中，两列作用量都可以为正。法向本征方向依赖切向的分组质量，直接把原法向变量改为瞬时谱坐标会改变原一形式。下面用同一分组上的附加相位完成辛变换，并在共同强域上识别真实 Hamilton 轨道。

## 1　分组质量和静态对角化

两列状态 $z=(z_j)_{j\ge1}$、$u=(u_\ell)_{\ell\ge1}$ 均在复 $\ell^2$ 中。内积对第二变量线性，Hamilton 符号为 $\iota_{X_H}d\lambda=dH$，原一形式为
$$
 \lambda=-\tfrac12\operatorname{Im}\langle z,dz\rangle
         -\tfrac12\operatorname{Im}\langle u,du\rangle .
$$
设 $(B_g)_g$ 是一组非空分块，块数有限或可数，每块允许无穷。用 $g(j)$ 记坐标 $j$ 所属的块，定义
$$
 I_j(z)=|z_j|^2/2,\qquad q_g(z)=\sum_{j\in B_g}I_j(z).
$$
这是从实 Hilbert 空间到实 $\ell^1$ 的连续二次映射。确切地，$z\mapsto (|z_j|^2)_j$ 的极化由 Cauchy–Schwarz 估计到 $\ell^1$，而分块求和是范数至多一的线性映射。切向 Hamilton 量为
$$
 H_t(z)=\sum_{j\ge1}\left(j^2 I_j(z)+\tfrac12 I_j(z)^2\right)
                         +\varepsilon P_t(z).
$$
假设 $P_t$ 对每个块的整块相位旋转不变。对无穷多个块同时旋转的情形，该恒等式先对有限块成立，再由旋转的 Hilbert 强连续性和 $P_t$ 的连续性得到。

法向取
$$
 Ae_\ell=\ell^2e_\ell,\qquad W e_\ell=(1+\ell)e_\ell,\qquad
 T(q)=A+\varepsilon V(q).
$$
记 $\mathfrak h=\ell^2$，$\mathfrak h_W=D(W)$，$\mathfrak h_{-W}$ 为按 $\|W^{-1}\cdot\|$ 完备化的空间，$\mathcal D_n=D(A)$ 取范数 $\|(1+A)\cdot\|$。$\mathcal P_W$ 是两个侧权相容的矩阵空间，范数取 $\|VW^{-1}\|+\|W^{-1}V\|$。假设 $V$ 在包含所用质量紧集的实 $\ell^1$ 开邻域解析取值于 $\mathcal P_W$，在实点对称。采样质量集的紧性直接来自 $\ell^1$ 尾部。动作箱和有统一衰减的整图都给 $\sum_{j>N}I_j\le C\sum_{j>N}j^{-8}$，分块映射保持这一逼近。后面的解析估计可在质量紧集的较小固定邻域内统一取值。

下面得到解析酉框架 $S(q)$，使
$$
 S(q)^*T(q)S(q)=D(q)=\operatorname{diag}(\mu_\ell(q)),
 \qquad
 \sup_\ell\frac{|\mu_\ell(q)-\ell^2|}{1+\ell}\le C|\varepsilon|.
 \tag{1}
$$
这是[临界消去](endpoint-block.md)在常角模上的情形。为写清定义域，令 $\Pi$ 取非对角部分，对非对角矩阵 $Y$ 置
$$
 K_{ij}(Y)=-\frac{Y_{ij}}{i^2-j^2}\quad(i\ne j),\qquad K_{ii}=0 .
$$
当 $Y$ 自伴时 $K$ 反厄米。由于
$|i^2-j^2|\ge c|i-j|\max(1+i,1+j)$，
把分子中的一侧权归给 $Y$，剩余的逐元乘子由 $C/|i-j|$ 控制。在有限截断中先对每行作 Cauchy–Schwarz，再用各列的平方和至多为相应算子的范数平方，得到统一 Schur 乘子界。由此 $K$ 在 $\mathfrak h,\mathfrak h_W,\mathfrak h_{-W}$ 上有界，界均由 $\|Y\|_{\mathcal P_W}$ 控制。矩阵元等式给 $[A,K]=-Y$。在有限支撑向量上，$K A u-Yu$ 属于 $\mathfrak h$，所以 $K u$ 确实属于 $\mathcal D_n$。再由闭性传到全图域，有
$$
 (1+A)K(1+A)^{-1}=K-Y(1+A)^{-1}.
$$
因此 $K$ 也在 $\mathcal D_n$ 上有同阶界。

置 $P=\varepsilon V(q)$，$\mathcal C_s X=e^{-sK}Xe^{sK}$。在 $\mathcal D_n$ 上求导并积分，得
$$
 e^{-K}(A+P)e^K=A+\mathcal C_1P-\int_0^1\mathcal C_sY\,ds .
$$
为使余项对角，在非对角矩阵空间上解
$$
 Y=\Pi\left(P+(\mathcal C_1-1)P-\int_0^1(\mathcal C_s-1)Y\,ds\right).
 \tag{2}
$$
权空间的三层界给出这些乘积在 $\mathcal P_W$ 中的连续性。右端在 $\|Y\|_{\mathcal P_W}\le C\|P\|_{\mathcal P_W}$ 的小球中是压缩，Lipschitz 常数为 $O(\|P\|_{\mathcal P_W})$。可先在复化的 Banach 空间中作同一压缩。其一致收敛的解析迭代给出 $P\mapsto Y$ 的解析依赖；实点由自伴性和固定点唯一性得到反厄米 $K$。取 $S=e^K$ 即得 (1)。

在上述三层空间和 $\mathcal D_n$ 上，$S^{\pm1}-I$ 都是 $O(|\varepsilon|)$，并且每个固定阶的 $q$ 导数都有同阶一致界。在双侧 $\mathcal P_W$ 中，$D-A$ 及 $[A,S^{\pm1}]$ 也有同样的解析估计。后者例如由
$$
 [A,e^K]=\int_0^1 e^{(1-s)K}[A,K]e^{sK}\,ds
$$
给出，再在固定质量邻域内对解析映射求导。这些估计使用权算子范数。用于实际初值测度的额外行列绝对和界，须按[满维定理](full-theorem.md)的相应假设另行核对。

由 $\mu_\ell-\ell^2=O(|\varepsilon|(1+\ell))$，$D(q)$ 在 $\mathfrak h$ 上的自伴域恰为 $\mathcal D_n$。酉共轭和图域保持也给出 $T(q)$ 的相同自伴域。原间距大于扰动后的相邻差误差，故在小扰动下各本征值仍单重，按 $\ell$ 标记。于是瞬时作用量
$$
 J_\ell(v)=|v_\ell|^2/2,\qquad v=S(q)^*u
$$
在原坐标中是 $T(q)$ 的相应秩一谱投影的二次型的一半。

## 2　全空间上的精确辛等式

对实 $h\in\ell^1$，定义实数列 $\Gamma(q,v)\in\ell^\infty$ 使
$$
 \langle h,\Gamma(q,v)\rangle
   =\tfrac12\operatorname{Im}
      \langle v,S(q)^* DS(q)[h]\,v\rangle .
 \tag{3}
$$
右边作为 $h$ 的有界实线性泛函的范数至多为
$\tfrac12\|DS(q)\|_{\ell^1\to\mathcal B(\mathfrak h)}\|v\|^2$。
这直接给出 $\Gamma$ 的 $\ell^\infty$ 值定义。由于 $S(q)^*=S(q)^{-1}$ 在实点成立，(3) 是解析算子映射和连续实二次配对的复合。因此 $\Gamma$ 关于 $q,v$ 实解析，且 $\|\Gamma(q,v)\|_\infty\le C|\varepsilon|\|v\|^2$。

令 $q=q(y)$，定义
$$
 \Psi(y,v)=(z,u),\qquad
 z_j=e^{i\Gamma_{g(j)}(q,v)}\,y_j,\qquad u=S(q)v .
 \tag{4}
$$
分块相位从 $\ell^\infty$ 到切向 Hilbert 的对角乘法算子是实解析的，在切向强域上同样成立。$\Psi$ 因而定义于质量邻域的完整 Hilbert 原像，且保持所有 $q_g$。逆映射显式给出：先从 $z$ 读出 $q=q(z)$，再取 $v=S(q)^*u$，最后令 $y_j=e^{-i\Gamma_{g(j)}(q,v)}z_j$。同样的公式及 (1) 的图域估计表明，$\Psi$ 及其逆在两列 Hilbert 空间上解析，并保持两列强域。在图范数拓扑中，这两个映射也解析。

对 (4) 求微分。切向一形式的增量为
$$
 -\tfrac12\sum_j|y_j|^2\,d\Gamma_{g(j)}
       =-\langle q,d\Gamma\rangle .
$$
法向微分为 $du=S(q)\,dv+DS(q)[dq]\,v$。第一项给原法向一形式，第二项由 (3) 给 $-\langle dq,\Gamma\rangle$。两个配对都由 $\ell^1,\ell^\infty$ 的对偶连续定义。故在完整 Hilbert 邻域上有
$$
 \boxed{\ \Psi^*\lambda=\lambda-d\langle q,\Gamma\rangle\ } .
 \tag{5}
$$
取外微分即得 $\Psi^*d\lambda=d\lambda$。整个构造由静态矩阵固定点、显式相位及其逆组成。

## 3　拉回的 Hamilton 方程

瞬时谱变量中的法向 Hamilton 量为
$$
 H_n(q,v)=\sum_{\ell\ge1}\left(\mu_\ell(q)J_\ell(v)
                      +\tfrac12 J_\ell(v)^2\right)+\varepsilon P_n(q,v).
$$
这里 $P_n$ 是所用物理模型在瞬时变量中的解析余项，保留[满维定理](full-theorem.md)的净角及参数预算。原物理能量为
$$
 H(z,u)=H_t(z)+\alpha H_n\bigl(q(z),S(q(z))^*u\bigr).
$$
由分块旋转不变性和 (4)，
$$
 H\circ\Psi(y,v)=H_t(y)+\alpha H_n(q(y),v).
 \tag{6}
$$
为写方程，记 $\mathcal D_t=D(\operatorname{diag}(j^2))$。在 $\mathcal D_t\times\mathcal D_n$ 上，各无界二次型的微分是底层 Hilbert 连续泛函。例如法向二次型对 $v$ 的梯度为 $D(q)v$，对 $q$ 的微分为 $\sum_\ell J_\ell(v)\,D_q\mu_\ell(q)$。后者在 $\ell^\infty$ 中绝对收敛，因为
$$
 \|D_q\mu_\ell(q)\|_{\ell^\infty}\le C|\varepsilon|(1+\ell),
 \qquad
 \sum_\ell(1+\ell)J_\ell(v)=\tfrac12\|W^{1/2}v\|^2.
$$
因此令 $F(q,v)=\partial_q H_n(q,v)\in\ell^\infty$，拉回方程为
$$
 \begin{aligned}
 \dot y_j&=(X_{H_t}(y))_j+i\alpha F_{g(j)}(q,v)y_j,\\
 \dot v&=i\alpha\left(D(q)v
            +\nabla_v\left[\tfrac12\sum_\ell J_\ell(v)^2
                                +\varepsilon P_n(q,v)\right]\right).
 \end{aligned}
 \tag{7}
$$
这里 $F$ 是实的，$\alpha$ 只缩放整个法向 Hamilton 量。公式 (5) 和链式法则把 (7) 送回原 Hamilton 方程。严格地，先对强域内变化计算能量微分，再利用它在底层空间的连续延拓和强域的稠密性得到 Hamilton 恒等式。$\Psi$ 的导数和逆在底层 Hilbert 空间有界，使这个恒等式能用于物理轨道的底层强导数。

对第 $g$ 块，$H_t$ 在方向 $i\mathbf 1_{B_g}y$ 上的导数为零。由 Hamilton 方程，该项给 $\dot q_g=-D H_t(y)[i\mathbf 1_{B_g}y]=0$。式 (7) 中新增的同块实相速也不改变该块作用量。因此所有 $q_g$ 同时守恒，在 (7) 的第二式中 $q$ 成为常参数。

## 4　双强域上的轨道和唯一性

固定 $q=q(y_0)$ 后，(7) 的第二式是带静态自伴主部 $\alpha D(q)$ 及局部解析 Hilbert 向量场的半线性方程。单独的切向方程 $\dot w=X_{H_t}(w)$ 同样具有静态主部 $\operatorname{diag}(j^2)$。两式在各自自由酉群的积分方程中作局部压缩，得到唯一轨道。对强域初值，这些轨道在图空间连续并在底层 Hilbert 空间可微。下面给出这一正则性的直接理由。

对任一式写成 $\dot b=iLb+N(b)$，取强域初值。自主性使时间差商 $b_h(t)=(b(t+h)-b(t))/h$ 满足相同自由群的线性积分方程，其有界系数是 $DN$ 在两状态连线上的平均。初时差商趋于 $iLb(0)+N(b(0))$。在任一较短紧时间区间，系数一致趋于 $DN(b(t))$，故用积分方程和 Gronwall 得到差商一致收敛，$b$ 在底层空间为 $C^1$。再从时移后的积分式中减去非线性短积分，可见
$$
 \lim_{h\to0}\frac{(e^{ih L}-I)b(t)}h=b'(t)-N(b(t)).
$$
由自由群的生成元定义，$b(t)\in D(L)$，且 $Lb(t)$ 连续。这给出图范数传播，也给出强解在普通积分方程中的唯一性。

取法向固定 $q$ 的解 $v(t)$，定义
$$
 \beta(t)=\alpha\int_{t_0}^t F(q,v(s))\,ds\quad\text{在 }\ell^\infty\text{ 中},
 \qquad y_j(t)=e^{i\beta_{g(j)}(t)}w_j(t),
 \qquad w(t_0)=y(t_0).
 \tag{8}
$$
被积项由图范数连续性和前述加权绝对收敛在 $\ell^\infty$ 中连续。$H_t$ 的分块不变性给其向量场的旋转等变性，故 (8) 正好产生 (7) 的第一式，且保持切向图域。反之任一强解先由 $q$ 守恒确定同一个法向方程，再扣除 (8) 中唯一的相位，便回到唯一的切向方程。最后用 $\Psi$ 或其逆得到原物理强轨道的存在、识别与唯一性。具体地，$q$ 恒定给 $\dot u=S(q)\dot v$，所以物理法向的裸线性项恰为 $i\alpha T(q)u$。切向上，$\Gamma(q,v(t))$ 在 $\ell^\infty$ 中可微，因而
$$
 \dot z_j=e^{i\Gamma_{g(j)}}\big(\dot y_j+i\dot\Gamma_{g(j)}y_j\big).
$$
这些导数都在底层 Hilbert 空间成立，域保持由 (4) 的图范数连续性给出。此论证从两条单独的半线性方程及显式相位构造真实耦合轨道。

完整 Hilbert 空间上的解析辛变换与强轨道的取域条件是两个陈述。在本定理的实际采样盒中，两列都有 $j^{-8}$ 量级的作用量，故样本属于各自的强域。切向整图和瞬时法向整图也有同量级的逐坐标控制：乘裸谱再取平方和，可由 $\sum_{j\ge1}j^{-4}<\infty$ 控制。分块旋转保持这个切向图域，而 $S$ 保持法向图域。因此[整图接合](full-embedding.md)得到的这些物理轨道是两列同时处于强域的轨道。
