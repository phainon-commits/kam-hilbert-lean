# 一阶共振的局部遗漏首项

沿用[共振缺口](rigidity.md)第 2 节。固定一组 $(k,g,m_0)$，记 $a_k=|\widehat f(k)|>0$。设

$$
s=2m\varepsilon,\qquad
\lambda=\frac{m_0-m}{2\sqrt2\,m\varepsilon},\qquad
C=\lambda S_D+\bar F,\qquad
\ell=(a_k^2+\lambda^2)^{1/2}.
$$

旋转坐标中原方程是 $w'=is(C+G)w$，$G$ 的角平均为零。在本节中 $\eta\in(0,1/4]$ 固定。定义

$$
q_\eta=1-2\eta^2+\eta^4/2,\qquad
\lambda_\eta=a_k\,\frac{q_\eta}{\sqrt{1-q_\eta^2}} .
\tag{1}
$$

若 $m_0$ 位于允许质量区间内部，固定任意 $L>\lambda_\eta$，考察缩小的共振窗 $|\lambda|\le L$。对原文以全时间近恒等平衡轨道跟踪定义的不可用集，这个窗内的遗漏长度有精确首项

$$
4\sqrt2\,m_0\,\lambda_\eta\,|\varepsilon|+o(|\varepsilon|).
\tag{2}
$$

若暂不声明可测，内外测度均有同一首项。下界允许参考轨道有任意轴向相位和公共相位。上界作出实际的恒定自由频隙，甚至给出整个平衡壳的同阈值跟踪。该结论局限于固定共振的缩小质量窗，不能由它直接把全区间所有共振的首项相加。

## 平均系统的精确跟踪代价

先考虑 $w_{\rm av}(t)=e^{isCt}w_0$。在 $S_D$ 本征基中，把归一化平衡初值写成 $(a_0,b_0)/\sqrt2$，其中 $a_0,b_0$ 为公共空间的一对标准正交向量。把时刻 $t$ 的两行写成 $(p(t),q(t))/\sqrt2$，其中仍是标准正交向量。给定参考初值 $(a,b)/\sqrt2$，允许两支有独立相位，则在固定时刻的最大实重叠是

$$
\frac{|\langle a,p(t)\rangle|+|\langle b,q(t)\rangle|}{2}
\le\left[\frac{|\langle a,p(t)\rangle|^2+|\langle b,q(t)\rangle|^2}{2}\right]^{1/2}.
\tag{3}
$$

在长为 $\pi/(|s|\ell)$ 的投影周期上取平均。令 $P_\pm=(\mathbf1\pm C/\ell)/2$。对正 $S_D$ 方向的投影，振荡交叉项平均为零，留下两块，权重分别为 $(1+\lambda/\ell)/2$、$(1-\lambda/\ell)/2$。在公共空间 $\operatorname{span}\{a_0,b_0\}$ 上的行投影只是这个矩阵的转置表示，权重相同。负方向交换两权重。因此 $p(t)$、$q(t)$ 的平均秩一投影的算子范数都为 $(1+|\lambda|/\ell)/2$。这一上界对参考向量含公共张成空间之外的成分也有效。若在全周期都以距离不超过 $d$ 跟踪，则 (3) 的左侧处处至少 $1-d^2/2$。平方取平均给出

$$
d\ge d_{\rm av}(\lambda)
=\sqrt{2-2\sqrt{(1+|\lambda|/\ell)/2}} .
\tag{4}
$$

这个下界可由常频参考轨道精确达到。选 $\sigma=\operatorname{sgn}\lambda$，零处任选号，令 $N=\sigma C/\ell$、$\rho=|\lambda|/\ell$，取

$$
W_\lambda=\frac{\mathbf1+N S_D}{\sqrt{2(1+\rho)}} .
$$

Pauli 乘法给 $W_\lambda S_DW_\lambda^*=N$、$W_\lambda\in SU(2)$ 和 $\|W_\lambda-\mathbf1\|=d_{\rm av}(\lambda)$。取正常初值 $v_0=W_\lambda^*w_0$，用 $e^{is\sigma\ell t S_D}v_0$ 作参考，则两者恰差一个 $W_\lambda$。旋转回原系后，它是频隙 $g-2s\sigma\ell$ 的自由轨道。由 (4) 反解 $d_{\rm av}(\lambda)\le\eta$ 正是 $|\lambda|\ge\lambda_\eta$。这个优化同时用整段时间和两个自由相位，避免以两个时刻的三角不等式丢掉固定 $\eta$ 的常数。

## 原系统下界

设 $LB=G$，用原证明的 Duhamel 分部积分，只将时间上限改为 $T=\pi/(|s|\ell)$。对全部 $0\le t\le T$ 有

$$
\|w(t)-e^{isCt}w(0)\|
\le 2m_+|\varepsilon|\|B\|_\infty
\left(2+2\pi+\pi\|G\|_\infty/a_k\right).
\tag{5}
$$

这是对初相和 $\lambda$ 一致的有限时间界。原轨道若可作全时精度 $\eta$ 跟踪，则在这个周期内平均系统可用精度 $\eta+O(|\varepsilon|)$ 跟踪，所以
$d_{\rm av}(\lambda)\le\eta+O(|\varepsilon|)$。
给定 $0<c<\lambda_\eta$，当 $\varepsilon$ 足够小，整个 $|\lambda|\le\lambda_\eta-c$ 都不可用。由

$$
m(\lambda)=\frac{m_0}{1+2\sqrt2\,\varepsilon\lambda}
\tag{6}
$$

可得 (2) 的内测度下界，再让 $c\downarrow0$。

## 原系统匹配上界

哪怕已有 (5)，也不能把有限时间的 $O(|\varepsilon|)$ 直接外推到全时。以下作另一轮真正的共振区归约。固定 $c>0$，在任一闭片 $\lambda_\eta+c\le|\lambda|\le L$ 上，$\sigma$ 固定。

先用 $w=e^{isB}w_1$，令 $S=isB,\ Y=isG,\ D=isC$。因 $LS=Y$，精确的变换余项是

$$
\int_0^1 e^{-uS}[D,S]e^{uS}\,du+
\int_0^1 u\,e^{-uS}[Y,S]e^{uS}\,du .
\tag{7}
$$

在固定较小正复带上，$s,D,Y,S$ 及它们的实参数 $\lambda$ 微分至多 $O(|\varepsilon|)$。因此 (7) 及其 $\lambda$ 微分都是 $O(|\varepsilon|^2)$。再用固定角的 $W_\lambda$ 共轭。这一矩阵与其 $\lambda$ 微分在两个闭片分别一致有界。写 $b=2s\sigma\ell$，系统现在是 $A(be+R(\theta,b))$。由 (6)，在每个闭片

$$
|db/d\lambda|\asymp|\varepsilon|,\qquad
|dm/db|=O(1),\qquad
\|R\|_\rho=O(|\varepsilon|^2),\quad
\operatorname{Lip}_bR=O(|\varepsilon|).
\tag{8}
$$

这里 $|\lambda|$ 远离零，导数 $2s\sigma\ell'$ 提供 $|\varepsilon|$ 主项，$2s'\sigma\ell=O(|\varepsilon|^2)$。因此可在 $b$ 参数上施行允许频隙变化的单指数迭代。

具体令 $\gamma=|\varepsilon|^{3/2}$，选整数 $\tau>d$。第 $n$ 步令 $b_n$ 为正常频率，除去轴均值 $d_n=\langle R_{n,D}\rangle$ 后求解

$$
Lg_n+b_n e\times g_n=R_n-d_ne .
$$

从当前参数集删去任一 $|k\cdot\Omega\pm b_n|<3\gamma 2^{-n}(1+|k|_1)^{-\tau}$ 的点，轴向非零模按原固定非共振处理，轴向零模已由平均移走。以 $b_{n+1}=b_n+d_n$ 更新频率。精确新残余由式 (5) 的二阶项加 $(\mathcal C_1-\mathbf1)A(d_ne)$ 给出，所以在 $\|g_n\|\le1/2$ 时其向量范数至多 $3\|g_n\|\|R_n\|$，缩带后同样成立。取每步带宽损失 $s_0 2^{-n}$，其总损失小于初带宽。假定 $\operatorname{Lip}(b_n-b)\le1/2$，除法和差商公式给出

$$
\|g_n\|^\gamma\le L_0D^n\|R_n\|^\gamma,\qquad
L_0=O(\gamma^{-1}),\qquad D=2^{\max(\sigma_0,2\tau)+2}.
$$

其中 $\sigma_0$ 是外频原指数。这里的 $2^{2n}$ 包含在 $D^n$，来自横向差商的两个分母步进阈值。由 (8)，初始加权范数是 $O(|\varepsilon|^2)$，所以 $L_0\|R_0\|^\gamma=O(|\varepsilon|^{1/2})$。令 $B_n=L_0D^n\|R_n\|^\gamma$，则 $B_{n+1}\le3DB_n^2$。当 $|\varepsilon|$ 足够小，这给出几何衰减和

$$
\sum_n\|g_n\|^\gamma=O(|\varepsilon|^{1/2}),\qquad
\sum_n\operatorname{Lip}d_n=O(|\varepsilon|^2/\gamma)
=O(|\varepsilon|^{1/2}).
$$

后式先用到已结束步骤，保证下一个 $b_n$ 的割线斜率至少 $1/2$。因此没有参数 Lipschitz 前提的循环。每次共振坏子集的直径至多 $12\gamma2^{-n}(1+|k|_1)^{-\tau}$，对两个符号、全部 $k,n$ 求和给出 $O(\gamma)$ 的坏 $b$ 长度，借 (8) 即是 $o(|\varepsilon|)$ 的坏质量长度。保留参数上乘积解析收敛，并把系统化为 $A(b_\infty e)$。

回到物理坐标前的共同状态是
$w=e^{isB}W_\lambda V e^{tA(b_\infty e)}v_0$。
实角上有 $\|e^{isB}W_\lambda V-\mathbf1\|\le d_{\rm av}(\lambda)+O(|\varepsilon|^{1/2})$。在所选闭片上 $d_{\rm av}(\lambda)<\eta$ 留有固定余量，因此在保留质量上能够全时间跟踪同一自由轨道。旋转回原态后，合法的自由频隙变为 $g-b_\infty>0$。原角上的换框是共振旋转对新矩阵的共轭。外角绕一周若出现负号，左右两个负号相消，故它是真正周期的解析矩阵。可用集包含除 $o(|\varepsilon|)$ 外的整个外侧闭片。与 (6) 和下界合并，再令 $c\downarrow0$，得到 (2)。

## 精度同时提高时

同一局部首项也可在 $\eta\to0$、$p=|\varepsilon|/\eta\to0$ 的口径下给出。固定 $L>a_k/2$，改取物理共振窗 $|\eta\lambda|\le L$。则该窗内不可用质量长度为

$$
2\sqrt2\,m_0 a_k\,\frac{|\varepsilon|}{\eta}
+o\!\left(\frac{|\varepsilon|}{\eta}\right).
\tag{9}
$$

理由如下。对固定 $c>0$，在 $(a_k/2+c)\le|\eta\lambda|\le L$ 的两闭片上，有 $s=O(|\varepsilon|)$、$s'=O(\varepsilon^2)$、$C=O(1/\eta)$、$C'=O(1)$，导数取于 $\lambda$。式 (7) 因此是 $O(\varepsilon^2/\eta)$，而其 $\lambda$ 导数是 $O(\varepsilon^2)$。$W_\lambda'=O(|\lambda|^{-2})=O(\eta^2)$，共轭后仍保持相同预算。又 $|db/d\lambda|\asymp|\varepsilon|$ 且 $|dm/db|=O(1)$，所以扰动对 $b$ 的 Lipschitz 常数为 $O(|\varepsilon|)$。

本轮取 $\gamma=p^{3/2}$，初始加权范数 $O(\varepsilon^2/\eta+\gamma|\varepsilon|)=O(|\varepsilon|p)$。因此单指数修正总和是 $O(|\varepsilon|p/\gamma)=O(\eta\sqrt p)=o(\eta)$，参数剔除长 $O(\gamma)=o(p)$，首个平均换框距恒等 $O(|\varepsilon|)=o(\eta)$。另一方面 $d_{\rm av}(\lambda)=a_k/(2|\lambda|)+O(|\lambda|^{-3})$。它在外片上与 $\eta$ 留出固定比例的余量，故外片除了 $o(p)$ 都可用。内片 $|\eta\lambda|\le a_k/2-c$ 由同一渐近式、$d_{\rm av}$ 的单调性和 (5) 的 $o(\eta)$ 误差得不可用。使用 (6) 将两个内、外阈值换成质量长，再令 $c\downarrow0$，得到 (9)。
