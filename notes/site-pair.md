# 原位置二元扭转的收敛平均

[原坐标扭转定理](site-theorem.md)保留原物理坐标的四次项。瞬时线性对角化以后，这一项通常产生相对角依赖。本章用二元块内的共同相位对称性消去它，并给出真实解析变换及统一的图域界。对称性只用于线性块和本地扭转；全耦合余项 $P$ 随坐标变换复合，交由[原坐标预算](site-weight.md)处理。

## 1　线性块的解析谱坐标

记 $\mathfrak h=\ell^2(\mathbb N;\mathbb C)$，$Ae_i=i^2 e_i$，$We_i=(1+i)e_i$。取一个二元块 $\{l,j\}$，$l<j\le B l$，记裸间距 $G=j^2-l^2$。在使用的实质量紧集附近，$V(q)$ 有共同的复解析邻域和双侧 $W$ 阶界。若质量是无限维的，以下复邻域取在相应实参数空间的复化中。对实质量，$V$ 自伴。块内有
$$
 \|\varepsilon V_{\{l,j\}}(q)\|\le C|\varepsilon|(1+j),
 \qquad G=(j-l)(j+l)\ge c(1+j).
$$
取 $|\varepsilon|$ 足够小。在两个裸特征值周围各取半径 $G/3$ 的圆，预解式的 Neumann 级数给出两个解析秩一谱投影 $P_l(q),P_j(q)$，与裸投影之差至多 $C|\varepsilon|(1+j)/G$。每圆内的特征值分别记 $\mu_l,\mu_j$。预解式也表明它们距各自裸特征值至多 $C|\varepsilon|(1+j)$。因为 $j\le B l$，可写成
$$
 |\mu_i(q)-i^2|\le C_B|\varepsilon|(1+i),\qquad
 |(\mu_j(q)-\mu_l(q))-G|\le C|\varepsilon|G,\qquad i=l,j . \tag{1}
$$
在实质量上，$g=\mu_j-\mu_l$ 为正且 $g\asymp G$。

用 $P_l(q)e_l$、$P_j(q)e_j$ 作两列，并分别除以对应对角元的平方根，平方根取接近一的解析分支。对实质量，这正是酉框架 $S_b(q)$ 的两列，因为投影正交。对复质量，恒等式用 $S_b^{-1}TS_b=\operatorname{diag}(\mu_l,\mu_j)$ 表示。预解式界及固定参数邻域中的 Cauchy 估计给出
$$
 \|S_b^{\pm1}-1\|\le C|\varepsilon|(1+j)/G
$$
及其各固定阶参数导数的同阶界。复化的相空间采用独立变量 $(z_1,z_2,\zeta_1,\zeta_2)$，实点满足 $\zeta_i=\overline z_i$。线性酉变换在这些变量中写成 $(z,\zeta)\mapsto(S_b z,(S_b^{-1})^{\mathsf T}\zeta)$，所以在复参数上也保持辛形式与块质量 $J_1+J_2$，其中 $J_i=z_i\zeta_i/2$。

对角化以后，块 Hamilton 量写为
$$
 H_b=Z_0(J)+F_0(z,\zeta),\qquad
 Z_0=\mu_lJ_1+\mu_jJ_2+\tfrac12(J_1^2+J_2^2).
$$
$F_0$ 是原位置扭转经 $S_b$ 变换后与 $(J_1^2+J_2^2)/2$ 的差，为四次齐次多项式。它在共同相位旋转下不变。在任意预定的固定复多圆盘上，其一致范数 $\eta_0$ 至多 $C_R|\varepsilon|(1+j)/G$，因而至多 $C_R|\varepsilon|$。高块条件 $l\ge L_0$ 将用于使间距压过这个固定复圆盘上的非线性相速。单点块已经是 $\mu_iJ_i+J_i^2/2$，不用平均。

## 2　共同相位与有界角原函数

记 $\mathbb D_a$ 为四个独立复坐标的半径 $a$ 多圆盘。对第一对变量作旋转
$$
 R_t(z_1,z_2,\zeta_1,\zeta_2)
    =(e^{it}z_1,z_2,e^{-it}\zeta_1,\zeta_2).
$$
它保持整个复多圆盘。定义 $\mathcal A F$ 为 $F\circ R_t$ 在 $0\le t\le2\pi$ 的平均。因为所有块函数还对两对变量的共同旋转不变，平均后同时对两个独立旋转不变。由幂级数系数可知 $\mathcal A F$ 是 $J_1,J_2$ 的解析函数；其在 $|J_i|<a^2/2$ 的上确界至多 $\|F\|_{\mathbb D_a}$。事实上盘内任一个 $J_i$ 都可用两个模小于 $a$ 的独立复坐标实现。

对零均值部分，设
$$
 \mathcal I F=\frac1{2\pi}\int_0^{2\pi}(t-\pi)F\circ R_t\,dt .
$$
在相对旋转方向求导并分部积分，得到 $\partial_R\mathcal I F=F-\mathcal A F$，其中 $\partial_R$ 是 $R_t$ 的生成方向。$\mathcal I F$ 自身均值为零，且在原复盘上的范数至多 $C\|F\|_{\mathbb D_a}$。实结构和共同相位不变性均由积分保留。

若 $Z(J)$ 是已得到的可积部分，则对共同相位不变的函数 $K$ 有
$$
 DK[X_Z]=(\partial_{J_1}Z-\partial_{J_2}Z)\,\partial_R K .
$$
理由是两个独立旋转导数之和在 $K$ 上为零。记 $\Delta_Z=\partial_{J_1}Z-\partial_{J_2}Z$。只要 $|\Delta_Z|\ge cG$，取
$$
 K=\Delta_Z^{-1}\mathcal I F
$$
即有 $DZ[X_K]=-(F-\mathcal A F)$，并且 $\|K\|\le C\|F\|/G$。这个原函数在复圆盘上直接估计，未引入额外的相对角带或小除数条件。

## 3　平均迭代收敛到精确可积块

固定所需实工作半径，取较大的初始复半径 $a_0=2R$，$R>10$。取 $\delta_n=R2^{-n-5}$、$a_{n+1}=a_n-4\delta_n$，最终半径仍大于 $R$。设第 $n$ 步为 $Z_n(J)+F_n$，以 $\eta_n$ 记 $F_n$ 在 $\mathbb D_{a_n}$ 和共同复质量邻域的上确界。把 $Z_n$ 写成裸对角二次部分、原作用量二次扭转以及先前各平均项之和。

在 $\mathbb D_{a_n-\delta_n}$ 中，先前的 $\mathcal A F_r$ 的作用量导数由 $C_R\eta_r/\delta_r$ 控制，$r<n$。这是在 $|J_i|<a_r^2/2$ 上的 Cauchy 估计，其到当前域的宽度至少是固定倍数的 $\delta_r$。因此只要 $\sum_{r<n}\eta_r/\delta_r$ 小，且先取 $L_0$ 使 $G$ 大于固定复圆盘上原扭转相速的常数倍，由 (1) 得 $|\Delta_{Z_n}|\ge cG$。在该缩盘用上一节的公式求 $K_n$，再丢一份 $\delta_n$ 作 Cauchy 微分。其向量场大小至多 $C\eta_n/(G\delta_n)$，一阶导数至多 $C\eta_n/(G\delta_n^2)$。当后者足够小时，$\mathbb D_{a_{n+1}}$ 的单位时间流 $\phi_n^t$ 留在计算所用的盘内。流对复质量解析，对实点保持辛形式、实结构和块总质量。

更新取 $Z_{n+1}=Z_n+\mathcal A F_n$。新的余项有精确表示
$$
 \begin{aligned}
 F_{n+1}
   &=F_n\circ\phi_n^1-F_n\\
   &\quad-\int_0^1\bigl[
       (F_n-\mathcal A F_n)\circ\phi_n^t
                  -(F_n-\mathcal A F_n)\bigr]\,dt .
 \end{aligned} \tag{2}
$$
这由沿流积分 $DZ_n[X_{K_n}]=-(F_n-\mathcal A F_n)$ 得出。式 (2) 只剩原余项的梯度及小向量场，线性频率的绝对大小不进入误差。于是
$$
 \eta_{n+1}\le C_R4^n\,\eta_n^2/G . \tag{3}
$$
取 $b_n=C_R4^{n+1}\eta_n/G$，增大同一固定 $C_R$ 可令 $b_{n+1}\le b_n^2$。由初始小性取 $b_0$ 足够小，则 $\sum_n\eta_n/\delta_n^2\le C_R\eta_0$，也有 $\sum_n\eta_n/\delta_n\le C_R\eta_0$。这样，迭代前所需的相速、流位移及半径假设都在归纳中成立。选择顺序是先固定复半径与质量邻域，随后选 $L_0$，最后缩小扰动门槛。所有估计对这些高块一致。

每个 $F_n$ 从四阶起，所得 $K_n$ 也从四阶起，故每个流与恒等的差从三阶起，新的 $Z_n$ 只有作用量二次以上的非线性能量。更精确地，若 $F_n$ 从 $m$ 阶起，(2) 的差分从 $2m-2$ 阶起。于是第一次平均已经确定最终能量的四次部分。

有限乘积 $\phi_0^1\circ\cdots\circ\phi_n^1$ 在共同较小盘上解析收敛为 $B_b$。由一阶流估计，乘积的 Lipschitz 界由 $\sum_n\eta_n/(G\delta_n^2)$ 控制；位移和至多 $C_R\eta_0/G$，故极限一致。缩一个固定余量后由 Cauchy 得导数收敛，辛等式和块质量恒等式传到极限。在再小的固定复盘上，由 $\|D(B_b-\mathrm{id})\|<1/2$ 及位移界作逆映射压缩，得到解析逆，实点仍保持块质量。由此
$$
 B_b^{\pm1}-\mathrm{id}=O_R(|\varepsilon|/G),\qquad
 B_b^{\pm1}-\mathrm{id}\text{ 的 Taylor 展开从三阶起}.
$$
这些界在各固定阶参数微分后仍成立，用共同复质量邻域的 Cauchy 估计即可。

最后 $\Phi_b=S_b B_b$，且在统一的较小复盘上有精确恒等式
$$
 H_b^{\rm site}\circ\Phi_b
    =\mu_l J_1+\mu_j J_2+N_b(q,J),\qquad
 N_b(q,J)=\tfrac12(J_1^2+J_2^2)+O_R(|\varepsilon|)\,|J|^2 .
 \tag{4}
$$
$N_b$ 关于质量与作用量联合解析，固定阶导数统一有界。误差二次消失来自各平均项的四次起始，定量界来自 $\sum_n\eta_n\le C_R\eta_0$ 及在固定作用量盘上作 Cauchy 估计。因此在较小作用量盘内 $D_J^2N_b$ 一致接近单位阵。还可直接读出精确四次部分。实质量上，设 $a=|(S_b)_{11}|^2$、$b=|(S_b)_{12}|^2$，$a+b=1$。原位置两个作用量在线性谱坐标中为 $aJ_1+bJ_2+C$、$bJ_1+aJ_2-C$，其中 $\langle C\rangle=0$、$\langle C^2\rangle=2abJ_1J_2$。故 $N_b$ 的作用量二次项为
$$
 \tfrac12(J_1^2+J_2^2)+ab(4J_1J_2-J_1^2-J_2^2).
$$
这里 $ab=O(\varepsilon^2)$。以后各步的平均只增加作用量三次及更高次项。

## 4　块组合、图域和余项的范围

把单点上的恒等变换与各 $\Phi_b$ 直和，记为 $\Phi_q$。所有块解析映射和逆都在统一小复盘存在，在原点取零，并有相同的导数界。因而它们在实 Hilbert 球及其复化上组合为解析映射。具体地，块零次界用 $\|\Phi_b(v_b)\|\le C\|v_b\|$ 后求平方和；多线性导数中将一个输入按块取平方和，其余用逐块上确界。仅对 $q$ 微分时，导数在 $v_b=0$ 也为零，仍可将一个 $v_b$ 因子用于平方和。固定复参数和坐标宽度给一致的 Cauchy 界，并将这些局部级数传到 Hilbert 范数。逆同理。在 $D(A)$ 中，只需给上述平方和的一个因子加上块上的 $1+l^2$。因为 $l<j\le Bl$，这与该块两端的实际图权一致可比，故 $\Phi_q^{\pm1}$、各固定阶参数导数和相空间导数也在共同图域有解析界。特别是它们与恒等之差在固定球上为 $O(|\varepsilon|)$。对真实初值，两端的块质量逐块保持。

在参考振幅 $r_i=\sqrt{2a_i}\asymp i^{-4}$ 下，以 $R_b=\operatorname{diag}(r_l,r_j)$ 缩放一个块。由于 $r_l/r_j\le C_B$，$\Phi_b$ 和逆在统一的缩放坐标复盘上满足
$$
 R_b^{-1}\Phi_b^{\pm1}(R_b v)-v=O_B(|\varepsilon|)
$$
且其一阶导数有同样的界。对独立的另一对复变量作相同缩放。此式由原图零点、导数近恒等和块半径比得到，可用于逐块的物理振幅、相角和参数切片估计。

固定 $q$ 时，每个块保持原辛形式，两个 Hilbert 切向量的辛配对是各块配对的绝对可和之和，故 $\Phi_q$ 是实 Hilbert 空间上的解析辛变换。参数参与另外一列的动力学时，需要[质量参数的辛抬升](site-feedback.md)。

式 (4) 在 $D(A)$ 上可以逐块求和。线性项有共同图域，且 $\sum_b|N_b(q,J_b)|\le C\sum_b|J_b|^2$，后者在底层 Hilbert 球有限；一次及高阶微分可由上述统一块估计传递。原裸二次项的变换等式先在图域上成立，不需要在任意底层 Hilbert 点给裸二次型赋有限值。对图域中的轨道，辛等式和底层 Hilbert 空间中的链式法则识别原方程与拉回方程。拉回方程的主部是静态对角算子 $\operatorname{diag}(\mu_i)$，其余项为局部解析 Hilbert 向量场，故可用[静态流](jet-flow.md)的积分方程和图域传播；$\Phi_q^{\pm1}$ 保持图域，两个方向的强轨道与唯一性由此相同。

全耦合项只替换为 $\widetilde P(q,v)=P(q,\Phi_q(v))$。这一复合在实 Hilbert 邻域解析；它的具体角 Wiener 预算由下一章的[支撑权估计](site-weight.md)给出。整个二元块平均只用于线性块与原位置扭转，允许 $P$ 破坏所有块的共同相位对称性。
