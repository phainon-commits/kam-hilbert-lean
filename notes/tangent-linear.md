# 切向变分的常量剪切

在[联合定理](autonomous-normal.md)的零法向截面上，取一个保留的切向环面。沿用[物理展平](physical-flatten.md)中的 $\mathcal F$、裸环面 $x(\theta)$ 和半径 $r_j=\sqrt{2c_j}$。写 $R_0=\operatorname{diag}(r_j)$，$\rho_j(\theta)=\sqrt{2I_j(\theta)}$，$\varphi=\theta+u(\theta)$，$A_1=\mathbf1+Du$。原物理变量的切向 Hamilton 量记为 $H_t$，其实际角和作用量坐标中的二阶块记为 $H_{II}$，在真实环面上取值。

取以裸相位旋转的实 Hilbert 坐标

$$
\delta y=e^{i\theta}(p+iq),\qquad p,q\in\ell^2(\mathbb R).
$$

则沿环面轨道的切向变分是

$$
\dot p=0,\qquad \dot q=S(\theta)p,\qquad
S=R_0(A_1^{-1}H_{II}A_1^{-T})R_0 .
$$

它在每个保留参数上可用有界的周期角剪切化成常量。随时间的传播范数上下界则可以统一选取，无需使用这次同调逆。

## 1　在裸旋转坐标中识别线性方程

在物理展平后的 Hilbert 空间中，

$$
H_t\circ\mathcal F
=h_*+\sum_j\omega_j(I_j(y)-c_j)+\mathcal R(y),
\qquad \mathcal R|_{\mathcal C}=0,\quad D\mathcal R|_{\mathcal C}=0 .
$$

在裸环面上沿单个角微分 $D\mathcal R=0$，可知 $D^2\mathcal R(x(\theta))$ 杀掉同相旋转后的每个纯角向基向量。由于 $r_j>0$，这些向量经逐一归一化后在角向 $\ell^2$ 中稠密。Hessian 有界且实对称，于是它杀掉整个角向空间，并把径向空间送入径向空间。裸频率有界，所以 $e^{i\theta(t)}$ 在底流方向可用有界对角生成元求导。它扣除线性 Hamilton 量 $\sum_j\omega_j I_j$ 的变分，只留下 $J D^2\mathcal R$，其中 $J$ 为乘 $i$。因此旋转后 $\dot p=0$，而 $\dot q$ 由一个有界实对称矩阵作用于 $p$。

要识别该矩阵，先微分 $\mathcal F$ 的两段物理流。在裸径向、角向变分等于 $(p,q)$ 时，第一段前的作用量和角变分在有限支撑上分别为 $R_0p$ 和 $R_0^{-1}q$。角流的生成元在 $I=c$ 上具有零 $II$ 块及零 $\varphi\varphi$ 块，因为它含因子 $I_j-c_j$，而延拓的角速度在截断平台上的径向一阶导数为零。故第一段的线性方程是角速度的微分和它的逆转置作用于作用量变分。时间一给出

$$
\delta\varphi=A_1R_0^{-1}q,\qquad \delta I=A_1^{-T}R_0p .
$$

第二段的势在指定连接路径上只有角导数，其角方向微分保持不变，作用量变分增加 $D_\varphi J_{\rm act}\,\delta\varphi$，其中 $J_{\rm act}(\varphi)=I((\mathrm{id}+u)^{-1}(\varphi))$。由链式法则，$D_\varphi J_{\rm act}\,A_1=\gamma_t Dv$。因此在实际物理坐标中有

$$
D\mathcal F(x(\theta))e^{i\theta}(p+iq)
=e^{i\varphi}\left[
\operatorname{diag}(\rho^{-1})(A_1^{-T}R_0p+\gamma_t Dv\,R_0^{-1}q)
+i\operatorname{diag}(\rho)A_1R_0^{-1}q
\right].
$$

这里的角和作用量计算可先对有限坐标方向进行。每个 Fourier 柱项只用有限个径向截止，沿两条指定路径的相关坐标都处在平台，故径向导数的消失可逐项求出。[物理展平](physical-flatten.md)给出的 Hilbert 导数级数一致收敛，将这些等式传给完整流。在线性方程中，$A_1$、$A_1^{-1}$、转置以及 $Dv$ 的非恒等部分由加权绝对和控制。$\rho_j,r_j\asymp (a_j^t)^{1/2}$，所以上式的三个物理矩阵块均在 $\ell^2$ 有界。具体地，角块的余项比值至多 $C\sqrt{w_j/w_i}$，径向的两个余项比值至多 $C\sqrt{w_i/w_j}$ 和 $C\gamma_t\sqrt{w_iw_j}$，其中 $w_j=(a_j^t)^{-1}$。这些都由对应的双指标权吸收。故公式经有限支撑稠密性延伸到任意实 $(p,q)$。框架及其逆的 Hilbert 算子界可用三角公式统一控制。

固定一个时刻，令变分的 $q=0$。此时物理角变分为零，作用量变分为 $A_1^{-T}R_0p$。实际角的 Hamilton 方程给 $\delta\dot\varphi=H_{II}A_1^{-T}R_0p$。对有限支撑 $p$，此实际作用量变分属于加权作用量空间。可用有限支撑径向变分逼近，按加权张量传递这个等式。另一方面，$R_0\delta\varphi=(R_0A_1R_0^{-1})q$，两个矩阵 $R_0A_1R_0^{-1}$、$R_0A_1^{-1}R_0^{-1}$ 都是有界的。故可先在 $\ell^2$ 中微分乘积，此时 $q=0$ 使矩阵的时间导数项消失，再解出

$$
\dot q=R_0A_1^{-1}H_{II}A_1^{-T}R_0p.
$$

因角向块已知为零，这就识别了整个剪切。整个计算使用的是真实 Hilbert 变换 $D\mathcal F$ 和有限方向 Jacobian 的有界延拓。归一化角增量 $q$ 本身未被用作物理相空间的 Fréchet 角图坐标。即使是裸环面，取增量 $q=\pi r_j e_j$ 也表明该归一化角图在 $\ell^2$ 中一般没有 Fréchet 导数。

## 2　正规形和一致二次型

在[切向自动约化](bruno.md)中，缩放能量的 $yy$ 块为 $\gamma_t H_{II}$。已有的扭转估计在缩小后的固定正带给出

$$
\|A_1^{-1}H_{II}A_1^{-T}-\mathbf1\|\le1/4
$$

并给正带 Wiener 及状态权界。这里把加权绝对和界也看作较弱的实 Hilbert 算子界。因此

$$
\tfrac34\|R_0 p\|^2\le\langle p,S(\theta)p\rangle
\le\tfrac54\|R_0 p\|^2 .
$$

同样的界对均值 $\overline S$ 成立。$\overline S$ 是有界实对称的常矩阵。它在每个非零 $p$ 上有严格正二次型，但由于 $r_j\to0$，下界使用的是 $\|R_0p\|^2$。

用裸同调逆定义零均值的 $B$。对 $k\ne0$，令

$$
\widehat B_k=\frac{\widehat S_k}{ik\cdot\omega},\qquad
\widehat B_0=0 .
$$

好参数满足 $|k\cdot\omega|\ge\gamma_t/\mathfrak D(k)$。若 $S$ 在带宽 $h$ 上有 Wiener 界，则对任意固定 $0<\sigma<h$，

$$
\|B\|_{h-\sigma}\le
\gamma_t^{-1}
\sup_{k\ne0}\mathfrak D(k)e^{-\sigma L(k)}\,
\|S-\overline S\|_h .
$$

上确界有限，因为截断积分给 $\Phi(t)=o(t)$，而 $\log\mathfrak D(k)\le\Phi(L(k))$。$B$ 在实角为实对称，满足 $\partial_\omega B=S-\overline S$。若使用统一逐系数包络，固定 $\gamma_t>0$ 时这个界可同时用于所有保留参数。进一步，因 $|k\cdot(\omega(\xi)-\omega(\eta))|\le L(k)d_t(\xi,\eta)$，乘上 $\gamma_t$ 的差商只需将上确界中的 $\mathfrak D$ 换成 $\mathfrak D+L\mathfrak D^2$，再配合 $S$ 的同一参数范数。这里 $R_0$ 的参数差商也有界。平均作用量的差商在第 $j$ 项为 $O(a_j^t(1+j^2))$，而 $(a_j^t)^{-1/2}$ 乘此量仍一致有界。

变换 $q_*=q-B(\theta)p$ 是周期实辛剪切。它给出 $\dot p=0$、$\dot q_*=\overline S p$。这个常量正规形是逐参数结论。对固定扰动规模，前述上界在好集上一致。当 $\gamma_t$ 随扰动趋零时，上界可达 $C/\gamma_t$。现有扭转估计允许 $A_1-\mathbf1$ 和 $S-\overline S$ 只保持固定小量，故小扰动极限中的一致传播界由下一节的直接积分给出。零扰动的未变形环面上 $S$ 本身为常量，可取 $B=0$。

## 3　传播增长及与法向的接合

原来的剪切坐标直接给

$$
p(t)=p(0),\qquad
q(t)=q(0)+\int_0^tS(\theta_0+s\omega)p(0)\,ds .
$$

统一上界来自 $S$ 的点值范数，与同调逆的大小无关。若 $p=p(0)\ne0$，则对正负时间均有

$$
\|q(t)\|\ge
\frac{3|t|\,\|R_0p\|^2}{4\|p\|}-\|q(0)\|.
$$

故每个含非零径向分量的切向初变分都沿全时间发生线性增长，但其增长系数依赖方向。选取固定第一径向坐标可以给传播算子范数的统一线性下界。纯角向初变分同时给常数下界。结合物理框架及其逆的统一范数，切向传播的算子范数介于 $c(1+|t|)$ 和 $C(1+|t|)$ 之间。对单个初变分，恰在 $p(0)=0$ 时全时间有界。

在[联合定理](autonomous-normal.md)的零法向截面，Hamilton 耦合的混合二阶项为零，因此完整变分传播是上述切向块和法向酉归约块的直和。法向底层 Hilbert 传播为酉，在共同图域 $D(A)$ 上也有全时间一致界。由此完整底层 Hilbert 传播仍满足相同的线性增长阶。有界方向正是纯角向切向变分与任意法向 Hilbert 变分的直和。若初始法向变分属于 $D(A)$，则相应法向轨道具备联合定理中的图域正则性。图域断言针对每条固定切向轨道上的法向传播。切向方向的微分是在物理 Hilbert 空间中进行的。
