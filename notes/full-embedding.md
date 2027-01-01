# 两列振子的联合环面

沿用[满维定理](full-theorem.md)的振子与分组，以及[本征基的辛提升](full-symplectic.md)的符号。两列都从 $1$ 编号，取裸谱 $\lambda_j^0=j^2$、$a_l=l^2$，参考作用量 $a_j^t=j^{-8}$、$a_l^n=l^{-8}$。角权取 $b_j=[\log(ej)]^2[\log\log(e^e j)]^p$，$p>1$。对分组 $(B_g)_g$ 写 $g(j)$ 为 $j$ 所属块，$C_g=\sum_{j\in B_g}a_j^t$，$q_g(y)=\sum_{j\in B_g}|y_j|^2/2$。记 $R_\beta y=(e^{i\beta_{g(j)}}y_j)_j$，$\beta^\uparrow_j=\beta_{g(j)}$。

## 1　扩大盒上的两套振子

两次构造都在参考盒 $X^+=[-1/4,5/4]^{\mathbb N}$ 上进行。因而第 25 章第一类净角预算及其与实 Hilbert 函数的同一性，须覆盖这个盒及其工作邻域。这里使用加强到 $128^N$ 的次数因子。法向预算还须同时控制 $\partial_q P_n$，其系数以 $\ell^\infty=(\ell^1)^*$ 范数估计，对小 $\varepsilon$ 和

$$
\mathcal Q=\{q\in\ell^1:C_g/2\le q_g\le 5C_g/2\ \forall g\}
$$

一致。解析函数定义在所用实工作集的开邻域。在 $\mathcal Q$ 上沿线段积分可用同一 $q$ 导数界。这个盒在 $\ell^1$ 中紧，因为 $\sum_g C_g=\sum_j a_j^t<\infty$，所以尾和一致小。

扩大盒的中心作用量在 $[3a_i/4,9a_i/4]$ 内。以 $a_i$ 记各自的参考作用量，在校正范数至多 $1/8$、$0<\gamma\le1$ 时，作用量校正至多 $a_i/8$。再加 $a_i/4$ 的复 Cauchy 偏移，除以中心作用量后的平方根扰动范数至多 $1/2$。平方根的二项式级数、角位移的指数级数及逐因子差分仍给[第 25 章](bruno.md)所需的场预算。例如单个振幅因子的无差分界可取 $8\sqrt{a_i}$，差分只多固定常数及 $1+\gamma i^2$，作用量 Cauchy 半径仍为 $a_i/4$。逐单项的次数多项式余量由 $128^N$ 吸收。此论证也适用于 $\ell^\infty$ 值系数。实图上的作用量均在 $[5a_i/8,19a_i/8]$ 内，切向各块的 $q_g$ 因而落在 $\mathcal Q$ 中。

取各自的正小除数常数 $\gamma_t,\gamma_n$，使两套振子的 $|\varepsilon|\mathcal P/\gamma^2$ 小性条件都成立。记 $\mathcal Z$ 为有限支撑整数列，沿用[重排非共振窗](rank-windows.md)或第 25 章的整数权，分别记为 $\mathfrak D_t,\mathfrak D_n$。切向好集由 $|k\cdot\omega|\ge\gamma_t/\mathfrak D_t(k)$ 给出，$\omega_j=\lambda_j^0+a_j^t(1+\xi_j)$。对每个切向好参数 $\xi$，所得环面写作 $Z_\xi(\theta)$，底角速度为 $\omega$。

切向扰动在每块的同相旋转下不变。角函数的相应不变子代数由满足 $\sum_{j\in B_g}k_j=0$ 对所有 $g$ 成立的模式 $k$ 构成。作用量平移、角校正的复合、角微分、均值、截断与同调反演都保持这个子代数；块矩阵逆由有统一收敛界的 Neumann 级数给出，也保持它。从零校正开始做[截断迭代](truncation.md)，每轮周期性校正均在其中。取极限得

$$
Z_\xi(\theta+\beta^\uparrow)=R_\beta Z_\xi(\theta)
\qquad\text{对所有块相位 }\beta.
$$

对单个块，群旋转的 Hamilton 量是 $q_g$，故切向方程保持 $q_g$。又因 $\omega$ 无有限支撑整数关系，底角流在积环面上稠密。连续函数 $q_g(Z_\xi(\theta))$ 因此与 $\theta$ 无关。记其向量为 $q(\xi)$。映射 $q:\ell^2\to\ell^1$ 连续，故 $\xi\mapsto q(\xi)$ 连续，即使某块内有无穷个坐标。

## 2　正常参数的联合紧图

固定 $q\in\mathcal Q$。在本征基坐标 $v$ 中，正常振子 Hamilton 量是

$$
H_n(q,v)=\sum_l\left(\mu_l(q)J_l(v)+\tfrac12J_l(v)^2\right)+\varepsilon P_n(q,v),
\qquad J_l(v)=|v_l|^2/2.
$$

令 $\Omega_l(q,\eta)=\mu_l(q)+a_l^n(1+\eta_l)$。按本征基估计，有 $\mu_l(q)=l^2+O(|\varepsilon|(1+l))$，且 $\|\partial_q\mu_l(q)\|_\infty\le C|\varepsilon|(1+l)$。定义联合好集

$$
\mathcal G_n=\{(q,\eta)\in\mathcal Q\times X^+:
 |m\cdot\Omega(q,\eta)|\ge\gamma_n/\mathfrak D_n(m)\ 
 \text{对所有 }0\ne m\in\mathcal Z\}.
$$

每项只用有限个频率坐标，故 $\mathcal G_n$ 紧。以 $q$ 为冻结参数实施正常振子的迭代，得到 $Y_{q,\eta}(\psi)$。作用量参数的差商只在同一个 $q$ 的截面内估计，截断、缩带、初始阈值与余差界都可共用。

连续选取可直接用从零校正开始的同一 Newton 公式。每轮的场系数由净角级数给出，其有限和对 $(q,\eta)$ 连续，统一的绝对包络控制尾项。截断同调只除以有限多个连续且一致离零的分母。更明确地，在任一固定截断上，差量 $m\cdot(\Omega(q,\eta)-\Omega(q',\eta'))$ 由 $C_T(\|q-q'\|_1+d(\eta,\eta'))$ 控制，其中 $d(\eta,\eta')=\sup_l l^{-2}|\eta_l-\eta'_l|$。这只用于有限轮连续性。角与状态的乘积和收缩由包络控制，平均扭转块的逆可用统一的 Neumann 级数传递连续性。于是逐轮的 Fourier 系数与每个坐标连续。校正增量在同一正带上可和，其极限仍逐坐标连续。这个构造不需要对最终图估计 $q$ 差商。

在实角上，正常图及其裸谱作用由 $\sum_l (1+l^4)a_l^n<\infty$ 控制，各自的 Hilbert 尾一致趋零。逐坐标连续性因此传到 $D(A)$ 的图范数。切向图同理由 $\sum_j(1+j^4)a_j^t<\infty$ 在 $D(\operatorname{diag}(j^2))$ 中连续。两张图在每个固定参数处都是紧嵌入，因为振幅处处正，且物理角为底角加一个可反解的小角校正。这也给出后文所需的紧图族，无须逐参数另选解。

## 3　正常环面产生的块角速度

辛提升拉回后的 Hamilton 量为 $H_t(y)+\alpha H_n(q(y),v)$。每个 $q_g$ 仍守恒，因为它只生成切向块相位旋转，而两个 Hamilton 项均对此不变。故在固定 $q$ 的轨道上，

$$
\dot v=\alpha X_{H_n(q,\cdot)}(v),\qquad
\dot y=X_{H_t}(y)+i\alpha\bigl(\partial_q H_n(q,v)\bigr)^\uparrow y .
$$

式中的 $q$ 偏导在固定本征基坐标 $v$ 时取。将它拉到第二张环面，定义

$$
F_{q,\eta}(\psi)=\partial_q H_n(q,Y_{q,\eta}(\psi))
 =\sum_l J_l(Y_{q,\eta}(\psi))\,\partial_q\mu_l(q)
   +\varepsilon(\partial_q P_n)(q,Y_{q,\eta}(\psi)).
$$

在两张图公共的较窄正角带上，$F$ 是 $\ell^\infty$ 值 Wiener 函数。第一项中 $J_l$ 就是图上的作用量，Wiener 范数至多 $C a_l^n$，而 $\sum_l(1+l)a_l^n<\infty$。第二项按净角展开。先合并每个单项的裸角指数，再乘上图的根式与角校正因子，因而指数代价为单项的净角权，并由 $\partial_q P_n$ 的共同系数包络求和。这里使用作用角表达式，实角上的函数与原偏导一致。对有限个单项只涉及有限个图坐标，各坐标在缩带后由逐模连续和统一 Fourier 尾得到 Wiener 范数连续。结合 $\partial_q\mu_l,\partial_q P_n$ 各系数的范数连续性，再用上述绝对尾界，可知 $F$ 的各 Fourier 系数关于 $(q,\eta)$ 范数连续。

写 $\nu_{q,\eta}=\langle F_{q,\eta}\rangle$。取零平均解

$$
\partial_\Omega f=F_{q,\eta}-\nu_{q,\eta},\qquad
\widehat f(m)=\frac{\widehat F_{q,\eta}(m)}{i\,m\cdot\Omega}\quad(m\ne0).
$$

[布鲁诺乘子界](bruno.md)给出统一的较窄正带 Wiener 界，$f$ 为实的 $\ell^\infty$ 值函数。有限模连续及统一带尾给出 $(q,\eta,\psi)\mapsto f(\psi)$ 的实域范数连续性。沿真实正常轨道可在 $\ell^\infty$ 内使用

$$
f(\psi+t\alpha\Omega)-f(\psi)
 =\alpha\int_0^t (F_{q,\eta}(\psi+s\alpha\Omega)-\nu_{q,\eta})\,ds .
$$

这是对有限 Fourier 和积分后取一致极限得到的，因而对无界 $\Omega$ 同样成立。

## 4　联合嵌入与强轨道

固定切向好参数 $\xi$，取 $q=q(\xi)$ 与 $(q,\eta)\in\mathcal G_n$。在原物理变量中的嵌入及底角速度为

$$
\mathcal K_{\xi,\eta}(\theta,\psi)=
\Psi\bigl(R_{f(\psi)}Z_\xi(\theta),\,Y_{q,\eta}(\psi)\bigr),
\qquad
(\widetilde\omega,\widetilde\Omega)=(\omega+\alpha\nu_{q,\eta}^{\uparrow},\,\alpha\Omega).
$$

沿此底角流，令 $\theta(t)=\theta+t\widetilde\omega$、$\psi(t)=\psi+t\widetilde\Omega$。块等变性把切向因子写成 $R_{f(\psi(t))+\alpha t\nu}Z_\xi(\theta+t\omega)$。其块相位导数为 $\alpha F(\psi(t))$，因此满足上一节的切向方程。正常因子沿 $\psi(t)$ 正好是速度乘 $\alpha$ 的振子轨道。这也确定了嵌入中的 $+f$ 符号。

两张图各自沿其底角流都连续于强域图范数，在 Hilbert 空间中为 $C^1$。[单列强轨道论证](bruno.md)先按坐标传递方向导数，再以图范数尾界保证原方程右端的 Hilbert 连续性，用 Bochner 积分识别整个向量的导数。此处时变量中的块旋转在算子范数中为 $C^1$，因为其相位在 $\ell^\infty$ 中为 $C^1$。它与切向裸谱对易，所以保强域并传递图范数连续性。辛提升中的 $S(q)$ 在法向图范数上有界，切向因子 $R_{\Gamma(q,v)}$ 也与裸谱对易，故物理轨道在双图范数中连续。提升在 Hilbert 空间中光滑，故 Hilbert 导数可按链式法则传给物理坐标。Hamilton 方程的变换先在双强域方向上用拉回恒等式，再借这些方向在 Hilbert 空间中的稠密性识别向量。于是得到全时双强域轨道。

在每个固定参数处，$\mathcal K_{\xi,\eta}$ 连续且单射。应用 $\Psi^{-1}$ 后，正常因子唯一确定 $\psi$，再逆掉相位 $R_{f(\psi)}$，由切向图唯一确定 $\theta$。积环面紧，故它是紧嵌入。参数集合 $\{(\xi,\eta):\xi\text{ 切向好},\ (q(\xi),\eta)\in\mathcal G_n\}$ 紧，联合像也紧。两列的每个本征作用量均保持正值；正常物理坐标的相应作用量按 $S(q)$ 的谱投影读取。

联合图在有限角方向上各向同性。先在辛提升之前计算。切向图和正常图各自的拉回二形式为零。对 $\psi$ 的有限角导数，切向部分额外产生 $i\beta^\uparrow y$，其中 $\beta\in\ell^\infty$，因为 $f$ 在正带上。该方向与任一切向图方向的辛配对是 $d\langle\beta,q\rangle$ 在该方向的值，因此为零。两个块旋转方向也互相辛正交，因为旋转保持 $q$。所有配对由 $\ell^\infty$ 与 $\ell^1$ 的对偶及 Hilbert 辛型收敛。最后由 $\Psi$ 的辛性传递到物理坐标。

## 5　恢复保留初态与合频等分布

设给定实际初态 $(z_0,u_0)$。先按切向物理图确定一组 $\xi,\theta_*$，使 $Z_\xi(\theta_*)=z_0$，并取 $q=q(z_0)=q(\xi)$。再置 $v_0=S(q)^*u_0$。若该点由正常物理图保留，取相应的 $\eta,\psi$ 使 $Y_{q,\eta}(\psi)=v_0$。在联合嵌入中应使用

$$
\theta=\theta_*-\Gamma(q,v_0)^\uparrow-f(\psi)^\uparrow
\quad\text{于积环面上}.
$$

块等变性给出 $R_{f(\psi)}Z_\xi(\theta)=R_{-\Gamma(q,v_0)}z_0$。辛提升再施加 $R_{\Gamma(q,v_0)}$，并将 $v_0$ 送到 $u_0$，所以恢复的是给定的实际初态。两次选图和这些初相位均与 $\alpha$ 无关。保留初态的产品概率由[物理切片](full-sampling.md)估计。

固定一张联合图。任意有限支撑整数关系 $(k,m)\ne(0,0)$ 对应

$$
k\cdot\omega+\alpha\bigl(k\cdot\nu^\uparrow+m\cdot\Omega\bigr)=0.
$$

若 $k\ne0$，常数项非零，至多排除一个 $\alpha$。若 $k=0$，则 $m\cdot\Omega\ne0$，在 $[1,2]$ 内无解。故对每张图至多排除可数个 $\alpha$。联合共振集由可数个连续等式给出，若在保留参数上给定 Borel 概率，则 Fubini 还给出对几乎每个 $\alpha$、几乎每个保留标签的合频无共振结论。

在无共振的联合图上，任一非恒定有限支撑特征标的时间平均趋于零。有限角连续函数在积环面上的连续函数中一致稠密，因此每条底角轨道相对于乘积 Haar 测度等分布。经连续嵌入推前，得到给定保留初态所对应的物理轨道在其联合环面上的等分布。
