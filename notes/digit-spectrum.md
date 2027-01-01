# 慢角法向算子的谱测度

[慢角归约](slow-phases.md)取 $j_n=\lceil e^{n^2}\rceil$，在这些坐标上令 $b_{j_n}=n$，其余角权为 $b_j=j^2$。切向 Hamilton 量为 $H_{\mathrm t}=\sum_j I_j^2/2$。在法向零截面上，频率为 $\omega_j=I_j=j^{-A_{\mathrm t}}(1+\xi_j)$，其中 $A_{\mathrm t}\ge8$。下文只用到 $1+\xi_j$ 有一致的正下界和有限上界。简记 $\nu_n=\omega_{j_n}$。固定实数 $\alpha$、非零实数 $\varepsilon$ 和实列 $c\in\ell^2$。对每个法向指标 $l\ge0$，置
$$
 v_n=\varepsilon(l+1)c_n\sqrt{2\nu_n},\qquad d_n=v_n/\nu_n .
$$

## 1　独立整数和的谱分布

用乘积 Haar 概率测度定义 $\mathcal H=L^2(\mathbb T^{\mathbb N})$。有限支撑整数模式 $k$ 的字符 $e_k(\theta)=e^{ik\cdot\theta}$ 构成标准正交基。令 $D=-i\partial_\omega$ 为在该基上以 $k\cdot\omega$ 作乘子的自伴算子，定义域由 $\sum_k |k\cdot\omega|^2|\widehat f(k)|^2<\infty$ 给出。第 $l$ 块算子为
$$
 \mathcal L_l=D-\alpha l^2-V_l,\qquad
 V_l(\theta)=\sum_{n\ge1}v_n\cos\theta_{j_n} .
$$
因 $\sum_n\nu_n<\infty$，Cauchy–Schwarz 不等式给出 $\sum_n |v_n|<\infty$。故 $V_l$ 一致收敛，$\mathcal L_l$ 是 $D$ 在同一域上的有界自伴扰动。具体地，$D-\alpha l^2$ 在 $\pm iy$ 的预解式范数至多 $1/y$。取 $y>\|V_l\|_\infty$，Neumann 级数给出 $\mathcal L_l\mp iy$ 均满射，故该对称算子自伴。

对实数 $d$，记
$$
 a_k(d)=\frac1{2\pi}\int_0^{2\pi}
           e^{i(d\sin\theta-k\theta)}\,d\theta,qquad
 p_d(k)=|a_k(d)|^2\quad(k\in\mathbb Z).
$$
Parseval 恒等式和 $|e^{id\sin\theta}|=1$ 给出 $\sum_k p_d(k)=1$。对 $e^{id\sin\theta}$ 求导再用同一恒等式，得到
$$
 \sum_{k\in\mathbb Z} k^2p_d(k)
 =\frac1{2\pi}\int_0^{2\pi}d^2\cos^2\theta\,d\theta
 =\frac{d^2}{2} .
 \tag{1}
$$
在整数列的乘积概率空间上取独立变量 $K_n$，使 $\mathbb P(K_n=k)=p_{d_n}(k)$。则 $\mathcal L_l$ 在常量 $1$ 上的谱测度是随机变量
$$
 -\alpha l^2+\sum_{n\ge1}\nu_nK_n
 \tag{2}
$$
的分布。此级数几乎处处绝对收敛，并在 $L^2$ 中收敛。事实上，(1) 给出 $\|\nu_nK_n\|_2=|v_n|/\sqrt2$。这些范数可和，故绝对值之和有有限期望，且级数在 $L^2$ 中满足 Cauchy 判据。

为证谱测度公式，将势截到前 $N$ 项，记截断算子为 $\mathcal L_{l,N}$。以
$$
 G_N(\theta)=\exp\!\left(i\sum_{n=1}^{N}d_n\sin\theta_{j_n}\right)
$$
作酉乘法，得到 $\mathcal L_{l,N}=G_N(D-\alpha l^2)G_N^{-1}$。该恒等式成立于 $D$ 的定义域。平移群 $f(\theta)\mapsto f(\theta+t\omega)$ 在字符基上为 $e^{itD}$。有限角光滑函数 $G_N^{\pm1}$ 沿此群的差商一致收敛，乘积差商因此表明两种乘法都保持 $D$ 的定义域。由于 $-i\partial_\omega G_N^{-1}=-V_{l,N} G_N^{-1}$，共轭恰好产生截断势 $-V_{l,N}$。

$G_N^{-1}1$ 的 Fourier 系数是有限个一维系数的乘积。将每个角平移 $\pi$ 后，负相位 $e^{-id\sin\theta}$ 变成正相位 $e^{id\sin\theta}$，各系数模长相同。故截断谱测度由 (2) 的前 $N$ 项给出。对任意实数 $t$，在共同定义域上积分两酉群的乘积导数，再由稠密性延拓，得到
$$
 \big\|e^{it\mathcal L_{l,N}}-e^{it\mathcal L_l}\big\|
 \le |t|\sum_{n>N}|v_n| .
$$
截断谱测度的特征函数因而收敛到真实谱测度的特征函数。随机级数的收敛给出同一极限，遂得 (2)。在字符 $e_k$ 上，谱测度是 (2) 平移 $k\cdot\omega$ 后的分布，因为 $G_N^{-1}e_k$ 的 Fourier 系数是 $G_N^{-1}1$ 的系数移位。各法向块取自伴直和时，谱投影逐块作用，任意向量的谱测度是各分量谱测度之和。

## 2　指数衰减系数产生光滑密度

现在取 $c_n=2^{-n}$。记
$$
 J_0(x)=\frac1{2\pi}\int_0^{2\pi}e^{ix\sin\theta}\,d\theta .
$$
将 $e^{id\sin(\theta+x)}$ 乘以 $e^{-id\sin\theta}$ 后取角平均。前者的 Fourier 系数是 $a_k(d)e^{ikx}$，乘积相位的正弦差为 $2\sin(x/2)\cos(\theta+x/2)$，故
$$
 \sum_{k\in\mathbb Z}p_d(k)e^{ikx}
 =J_0\big(2d\sin(x/2)\big) .
$$
因此常量向量的谱测度 $\mu_l$ 的特征函数为
$$
 \widehat\mu_l(t)=e^{-it\alpha l^2}
        \prod_{n\ge1}J_0\big(2d_n\sin(t\nu_n/2)\big) .
 \tag{3}
$$
乘积由有限部分积取极限，其收敛性来自 (2)。

以下振荡估计也用于下一节。若实相位 $\phi$ 在一个区间上满足 $\phi'$ 单调且 $|\phi'|\ge\sigma>0$，分部积分给出 $|\int e^{i\phi}|\le4/\sigma$。边界项由 $2/\sigma$ 控制，积分项是 $1/\phi'$ 的总变差。若 $|\phi''|\ge\lambda>0$ 且 $\phi''$ 不换号，则 $|\phi'|\le\sqrt\lambda$ 的区间长度至多 $2/\sqrt\lambda$，在其补集上应用前一估计，得到 $|\int e^{i\phi}|\le10/\sqrt\lambda$。在 $J_0(x)$ 的积分中，对 $|\sin\theta|\ge1/2$ 应用二阶估计，对余下区间按 $\cos\theta$ 的单调性分段应用一阶估计。连同 $|J_0(x)|\le1$，得
$$
 |J_0(x)|\le C(1+|x|)^{-1/2} .
 \tag{4}
$$

取满足下式的全部正整数 $n$，
$$
 \frac{6\log|t|}{5A_{\mathrm t}}\le n^2
 \le\frac{8\log|t|}{5A_{\mathrm t}} .
 \tag{5}
$$
区间两端开平方后相差正常数倍的 $\sqrt{\log|t|}$，故当 $|t|$ 充分大时，这样的 $n$ 至少有 $c\sqrt{\log|t|}$ 个。由 $\nu_n\asymp e^{-A_{\mathrm t}n^2}$，在 (5) 内有 $\nu_n\gtrsim |t|^{-8/5}$ 和 $|t|\nu_n\lesssim |t|^{-1/5}$。因此 $|\sin(t\nu_n/2)|\gtrsim |t|\nu_n$，并有
$$
 \big|2d_n\sin(t\nu_n/2)\big|
 \gtrsim |t|\,|v_n|
 \gtrsim |\varepsilon|(l+1)\,2^{-n}|t|^{1/5} .
$$
这里 $n=O(\sqrt{\log|t|})$，故 $2^{-n}\ge |t|^{-1/10}$ 对充分大的 $|t|$ 成立。固定 $\varepsilon\ne0$ 和 $l$ 后，(4) 将 (5) 内的每个因子界为 $C_l|t|^{-1/20}$。其余因子的模至多一，故对充分大的 $|t|$ 有
$$
 |\widehat\mu_l(t)|\le \exp\!\big(-c_0(\log|t|)^{3/2}\big)
 \tag{6}
$$
其中 $c_0>0$，大时间门槛可依赖 $l$ 和 $\varepsilon$。

(6) 使得 $|t|^r\widehat\mu_l(t)$ 对每个整数 $r\ge0$ 都可积。于是 Fourier 反演积分给出有界光滑函数
$$
 \rho_l(x)=\frac1{2\pi}\int_{\mathbb R}e^{-itx}\widehat\mu_l(t)\,dt .
$$
为识别密度，可先将 $\mu_l$ 与方差趋零的高斯核卷积。其密度由同一积分乘以高斯 Fourier 因子给出，经支配收敛一致趋于 $\rho_l$。卷积测度弱收敛到 $\mu_l$，故 $\rho_l\,dx=\mu_l$。各阶导数由积分内求导得到。每个字符的谱测度相应有平移后的光滑密度。

$\rho_l$ 是连续概率密度，因而在某个非空开区间上严格为正。字符频移群 $\{k\cdot\omega\}$ 稠密于 $\mathbb R$，因为其中有任意小的正数 $\nu_n$ 及其全部整数倍。上述开区间的字符频移覆盖实线。一个 Borel 集若对每个字符的谱测度都为零，则在每个平移区间上的 Lebesgue 测度都为零，且平移区间只有可数多个。反之，Lebesgue 零集的谱投影使每个字符都变成零，故该投影为零。这样每块的最大谱型等价于 Lebesgue 测度，法向直和也有同一最大谱型。

## 3　单个整数变量的集中和原子界

下一章估计乘积测度的维数时，需要同时限制数位的大小和已取到的原子质量。存在绝对常数 $C$，使任意 $|d|\ge1$、$m\ge2$ 和分布为 $p_d$ 的整数变量 $K$ 满足
$$
 \mathbb P\big(|K|\le m^2|d|,\ p_d(K)\le C m^4/|d|\big)
 \ge1-Cm^{-4} .
 \tag{7}
$$
由 (1) 直接得到 $\mathbb P(|K|>m^2|d|)\le1/(2m^4)$。为控制另一条件，将 Fourier 积分分成 $|\sin\theta|\le m^{-4}$ 及其补集，分别记相应系数为 $r_k$ 和 $b_k$。第一部分的归一化角测度至多 $Cm^{-4}$，故 Parseval 给出
$$
 \sum_k|r_k|^2\le Cm^{-4} .
$$
在补集的每个区间上，相位 $d\sin\theta-k\theta$ 的二阶导数保持符号且绝对值至少 $|d|m^{-4}$。由上一节的二阶估计，对所有整数 $k$ 有 $|b_k|\le C_1m^2/\sqrt{|d|}$。置 $A=C_1m^2/\sqrt{|d|}$。在 $|a_k(d)|>2A$ 的指标上，$a_k(d)=b_k+r_k$ 蕴含 $|a_k(d)|\le2|r_k|$。因此
$$
 \sum_{k:\,|a_k(d)|>2A}p_d(k)
 \le4\sum_k |r_k|^2\le Cm^{-4} .
$$
与大小尾界相加即得 (7)。[奇异连续维数](digit-dimension.md)用这两个条件控制典型数位的幅度和质量。
