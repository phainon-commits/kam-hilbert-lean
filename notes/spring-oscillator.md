# Duffing 单振子的精确作用量

沿用[位移弹簧链](spring-theorem.md)与[线性谱坐标](spring-linear.md)的记号。在线性辛变换之后，每个位置的未扰动非线性能量为

$$
h_\mu(X,Y)=\frac{\mu}{2}(X^2+Y^2)+\frac{X^4}{3},
\qquad \mu\ge\frac12.
$$

本章在统一的小球上给出实解析等面积变换 $(X,Y)=\mathfrak D_\mu(U,V)$，使

$$
h_\mu\circ\mathfrak D_\mu=\mu J+\tfrac12J^2+E_\mu(J),
\qquad J=\tfrac12(U^2+V^2).
\tag{1}
$$

$E_\mu$ 从作用量三次起。该变换及其逆在原点的一阶导数都是恒等。

## 1　把能级和面积依次变圆

先取 $\mu=1$。引入辅助变量 $q=\chi(X)$、$p=Y$，其中

$$
\chi(X)=X\sqrt{1+\tfrac23X^2},\qquad
I=\tfrac12(q^2+p^2).
$$

在原点的复邻域取平方根的常数项为一的分支。$\chi'(0)=1$，故有解析逆 $X=\psi(q)$。此时 $h_1=I$，原面积变为 $w(q)\,dq\wedge dp$，其中

$$
\psi(q)=q-\tfrac13q^3+O(q^5),\qquad
w(q)=\psi'(q)=1-q^2+O(q^4).
$$

令 $\mathcal R_t(q,p)=(q\cos t-p\sin t,q\sin t+p\cos t)$，记其生成方向为 $L=-p\partial_q+q\partial_p$。在复变量 $q+ip,q-ip$ 上，$\mathcal R_t$ 分别乘 $e^{it},e^{-it}$，故保相应的复多圆盘。对 $w$ 作旋转均值 $\overline w$。逐项平均只保留两个复变量次数相同的项，因此 $\overline w$ 是 $I$ 的解析函数。由 $q^2$ 的旋转均值为 $I$，有

$$
\overline w(I)=1-I+O(I^2).
\tag{2}
$$

在同一小复盘取

$$
g(q,p)=-\frac1{2\pi}\int_0^{2\pi}(t-\pi)\,
                     w\bigl((\mathcal R_t(q,p))_1\bigr)\,dt .
$$

沿 $L$ 微分并分部积分得 $Lg=\overline w-w$。常数项在积分中消失，故 $g=O(\|(q,p)\|^2)$。令 $w_s=\overline w+s(w-\overline w)$，$0\le s\le1$，并取切向向量场 $Y_s=gL/w_s$。缩小初始复盘后，$w_s$ 一致离零，$Y_s$ 解析且为三阶小量。其单位时间流 $\Theta=\Theta_1$ 及逆在共同的小复盘上解析。具体地，在半径 $2r$ 内速度至多为 $Cr^3$，所以充分小的 $r$ 保证由半径 $r$ 出发的正反时间路径都留在大盘内；解析常微分方程的局部压缩给出流及其对初值的解析依赖。流保持实点及 $I$。

因为 $L$ 无散度，$\operatorname{div}(w_sY_s)=Lg=\overline w-w$。因此 $\frac{d}{ds}\Theta_s^*(w_s\,dq\wedge dp)=0$，从而

$$
\Theta^*(w\,dq\wedge dp)=\overline w(I)\,dq\wedge dp.
\tag{3}
$$

这个步骤在原点的完整复邻域进行。它也给出 $\Theta^{\pm1}-\mathrm{id}=O(\|(q,p)\|^3)$。

## 2　径向调整与四次扭转

令

$$
A(I)=\int_0^I\overline w(t)\,dt=I-\tfrac12I^2+O(I^3).
$$

由 $A'(0)=1$，其解析逆 $B$ 满足 $B(J)=J+\frac12J^2+O(J^3)$。取径向映射 $\mathcal S(U,V)=\sqrt{B(J)/J}\,(U,V)$，根式在 $J=0$ 的值为一。它将 $I$ 变为 $B(J)$，其雅可比行列式为 $B'(J)$。确切地，对形如 $s(J)(U,V)$ 的映射，行列式是 $s^2+2Jss'=(Js^2)'$。于是

$$
\mathcal S^*(\overline w(I)\,dq\wedge dp)
=\overline w(B(J))B'(J)\,dU\wedge dV
=dU\wedge dV.
$$

令 $M(X,Y)=(\chi(X),Y)$，取 $\mathfrak D_1=M^{-1}\circ\Theta\circ\mathcal S$。由 (3) 及径向调整，$\mathfrak D_1$ 保面积；又 $\Theta$ 保持 $I$，所以 $h_1\circ\mathfrak D_1=B(J)$。三个映射及其逆在固定的较小复盘上解析，并与恒等相差三阶小量。

一般的 $\mu$ 由实缩放直接得到：

$$
\begin{aligned}
\mathfrak D_\mu(u)&=\sqrt\mu\,\mathfrak D_1(u/\sqrt\mu),\\
h_\mu(\sqrt\mu\,u)&=\mu^2 h_1(u),\\
E_\mu(J)&=\mu^2 E_1(J/\mu),
\qquad E_1(s)=B(s)-s-\tfrac12s^2 .
\end{aligned}
\tag{4}
$$

变换及其逆的导数由 $\mathfrak D_1^{\pm1}$ 的导数缩放而得，仍保面积。式 (4) 证明 (1)，并给出统一的复盘与估计

$$
\|\mathfrak D_\mu^{\pm1}(u)-u\|\le C\|u\|^3/\mu,\qquad
\|D\mathfrak D_\mu^{\pm1}(u)-\mathbf1\|\le C\|u\|^2/\mu.
\tag{5}
$$

若 $E_\mu(J)=\sum_{m\ge3}e_{\mu,m}J^m$，则 Cauchy 界及 (4) 给 $|e_{\mu,m}|\le C^m\mu^{2-m}$。特别地，在统一小作用量盘中有 $|E_\mu''(J)|\le C|J|/\mu$。四次系数的一半来自 (2) 的面积修正，式 (1) 是实际解析恒等式。

## 3　逐点直和与强域

在每个位置取 $\mathfrak D_{\mu_j}$，记其直和为 $\mathfrak D$。单点级数及其逆有统一的 Cauchy 界，且各自固定原点。对一个 $m$ 次向量项，指定一个输入槽作平方和，其余 $m-1$ 个槽取逐点上确界，即得底层 Hilbert 多线性界。更具体地，对权 $d_j=1$、$1+j$ 或 $1+j^2$，相应的齐次多线性项满足

$$
\big\|(d_j\,M_{m,j}(u^1_j,\ldots,u^m_j))_j\big\|_2
\le C^m\big\|(d_j u^1_j)_j\big\|_2
                  \prod_{\ell=2}^m\|u^\ell\|_\infty .
$$

因此在统一的小底层球中，直和及逆为 Hilbert 解析映射，同时保持二次型域和强域 $D(D)\times D(D)$。有权范数的估计允许第一个槽的图范数任意有限，其余槽仅使用底层小性。底层微分逐点保面积，有限坐标辛配对的等式可由 Hilbert 绝对收敛传给完整配对。故 $\mathfrak D$ 是实际 Hilbert 辛变换。

对 $\mu_j\asymp j^2$，二次能量的等式可以逐坐标相加于形式域。由 (5)，二次型经变换后的差在每个位置由 $C\|u_j\|^4$ 控制，所以这些差的和也在底层球上绝对收敛。将 (1) 相加得到

$$
\sum_j h_{\mu_j}\circ\mathfrak D_{\mu_j}
=\sum_j\mu_jJ_j+\tfrac12\sum_jJ_j^2+\sum_j E_{\mu_j}(J_j)
$$

于该二次型域，其中非线性两项在底层球上解析。

## 4　锚定余项与小振幅尺度

用[锚定绝对系数范数](pure-quartic.md) $\mathcal A_{B,c}$。在独立复坐标中，每个 $\mathfrak D_{\mu_j}$ 的输出级数只含原位置 $j$，无常数项，线性项为恒等。故用它代入一个单项的任意槽后，逐项展开时原位置支撑保持不变。设 $b(B)$ 为两种输出坐标在半径 $B$ 上的最大绝对系数和，上确界对所有位置取。由统一 Cauchy 界和三阶消失，可取 $b(B)\le B+CB^3$。若 $b(B)$ 小于外层级数的可用半径，则

$$
\mathcal A_{B,c}(Q\circ\mathfrak D)
\le \mathcal A_{b(B),c}(Q).
\tag{6}
$$

同一个最终锚点在原单项中出现，直径费不变，其他因子按绝对系数求和，所以 (6) 适用于任意次数的解析外级数。逆变换有同样的界。若需要估计代入差，可在每个外单项逐槽取乘积差，每一项有一个三阶差因子。额外的次数因子由严格的输入半径余量吸收。

于是[线性谱变换](spring-linear.md)后的 $O(|\varepsilon|)$ 锚定余项，经过本章变换仍为 $O(|\varepsilon|)$，最低三次保持。精确的 $E_{\mu_j}$ 单独留在作用量能量中。接下来只需对[短程三次和四次余项](spring-cubic.md)作正规化。

在 $r_j=\sqrt{a_j}=\sqrt\eta\,e^{-4(\sigma_j-1)}$ 的尺度上固定一个半径倍数。由 (5)，共轭到 $u_j/r_j$ 后，变换和逆的逐坐标偏移与一阶导数差都为 $O(r_j^2/\mu_j)\le C\eta$。它们仍是逐点映射。具体地，固定相位 $\chi_j$，写 $f_j=e^{i\chi_j}\sqrt{1+p_j}$、$p_j\in[0,1]$。按 $\sqrt2 r_j$ 归一化后，逆变换把 $f_j$ 送到 $f_j+e_j(f_j)$，其中 $e_j$ 的值和一阶导数为 $O(\eta)$。记新归一化作用量为 $t_j=|f_j+e_j(f_j)|^2-1$，则

$$
|t_j-p_j|\le C\eta,\qquad
|\Delta(t_j-p_j)|\le C\eta|\Delta p_j|.
$$

这是对 $2\operatorname{Re}(\overline f_j e_j)+|e_j|^2$ 取值与取差所得。各模长有统一正下界，所以单位相位的同一取差估计给出 $C|\Delta p_j|$ 的圆距离上界。改变一个抽样坐标时其余坐标保持原值，因此这些界也可按单坐标切片用于物理抽样。
