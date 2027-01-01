# 共振时怎样继续约化

[局部密度估计](winding-density.md)在固定目标附近得到指数小的补长度。这个估计仍允许有极短的缺口。下面直接处理落入共振区间的质量，证明一组区间内根本没有这样的开缺口。为了不让“可约”一词掩盖不同结论，先说明最后会得到什么。

## 1　要证明的结论

固定 $\Omega=(1,\sqrt2)$ 和实解析波形 $f$。写
$$
 C_x(\theta)=-\sqrt2\,e_D+4x f(\theta)e_R,\qquad
 \dot y=A(mC_x(\theta))y,\qquad \dot\theta=\Omega .
$$
$A$、$S$ 取[单指数法](single-exponential.md)的归一化。$x$ 是实际扰动，$m$ 是物理质量。称 $\delta$ 为好目标，如果存在 $\gamma>0,\ \tau\ge1$ 使得
$$
 |k\cdot\Omega\pm\delta|\ge \gamma(1+|k|_1)^{-\tau}
 \qquad(k\in\mathbb Z^2).
$$
这包括 $1/2$，也包括每个非整数有理数。记 $S_x(\delta)$ 为有周期解析 $SU(2)$ 换框归约到 $A_\delta=A(-\delta e_D)$ 的正质量。仍以 $g(V)\ne0$ 定义正规部分。这里不设近恒等约束。

**稠密性定理。** 对每个固定 $f$，存在 $x_0>0$，当 $|x|<x_0$ 时，对每个好目标，$S_x(\delta)$ 在整个正质量轴上可数，正规部分在整条轴上稠密。给定任何实数 $x$，结论仍在靠近零的一段正质量上以及所有充分大的质量上成立。任意好目标下的有限阶反项零点也有这样的开邻域。后者涵盖已认证曲线的两个简单解和折点。各区间内，除去一个 Hausdorff 维数为零的质量集，系统可解析归约到某个好频隙，且对该频隙的物理质量响应非零。

这是关于特殊两通道系统的解析定理。它比上两章形式化的外测度估计覆盖更多频隙与扰动范围，同时对换框施加了不同的要求。下述分层证明不调用 Lean 结论。关于折点的定位还要使用前面的精确计算证书。

## 2　一个带参数的局部定理

这里先允许比 $m C_x$ 更一般的解析系数。参数 $m$ 在长度有上界的紧区间 $J$ 内。记 $W_\rho(J)$ 为到 $J$ 的复距离小于 $\rho$ 的点集。角变量使用周期 $2\pi$，取指数权 $e^{h|k|_1}$ 的绝对 Fourier 和范数，再在复参数管上取上确界。向量用欧氏范数，矩阵可取算子范数。参数函数均全纯，实轴上保留实结构。设
$$
 B=A(b(m)+P(m,\theta)),\qquad
 D=b\cdot b,\qquad
 J_r(D;m)=\max_{1\le q\le r}|D^{(q)}(m)|/q!.
$$
点积作复双线性延拓。$J_r$ 不包括零阶项。给定 $B_0\ge1$、初始角带 $0<h\le1$ 和正整数 $r_0$。

**分层约化定理。** 存在足够小的正数 $\beta$，随后存在足够大的 $T_0$，只依赖上述固定界。取 $T\ge T_0$。令 $\rho_0=e^{-\beta T}$。若在 $W_{\rho_0}(J)$ 上和初始角带中满足
$$
 \|b\|\le B_0,\qquad \|P\|\le e^{-T},\qquad
 \inf_{m\in J}J_{r_0}(D;m)\ge e^{-\beta T},
 \tag{1}
$$
则在 $J$ 内除 Hausdorff 零维集以外，存在实角上酉的周期解析归约 $V$，归约频隙 $\lambda$ 可取为好目标。其质量响应
$$
 g_B(V)=
 \left\langle -i\,\operatorname{tr}
       \big(S_D V^{-1}(\partial_m B)V\big)\right\rangle
$$
非零。括号为角平均。还可同时避开任意预先指定的零维标签集。更精确的维数结论和证明见[例外集](strata-size.md)。

允许初始复参数管与横截下界一起小到 $e^{-\beta T}$，是把结论用于任意有限阶零点的关键。下文 $C$ 表示可以改变的正上界，在选择 $\beta$ 之前用到的这些界与 $\beta,T$ 无关。用 $C_T$ 表示还可依赖选定尺度的界。

## 3　每段只允许一个非零共振

从 $j=0$ 开始取
$$
 \begin{aligned}
 T_j&=T(3/2)^j, & a_j&=\beta T(9/8)^j,\\
 \epsilon_j&=e^{-T_j}, & \sigma_j&=e^{-a_j},\\
 u_j&=2^{-j-3}, & \rho_{j+1}&=\rho_j e^{-10a_j}.
 \end{aligned}
$$
在当前区间，已得系数 $A(b_j+P_j)$，其中 $\|b_j\|\le B_0+1$，$\|P_j\|_{h_j}\le\epsilon_j$。记
$$
 N_j=\left\lceil\frac{4T_j}{u_j h_j}\right\rceil .
$$
无共振时下一角带为 $h_{j+1}=(1-u_j)h_j$，有共振时为 $h_{j+1}=u_jh_j/128$。因此沿任何一条路径
$$
 \log(2+N_j)\le L_j=C_h(1+\log T+(j+1)^2),\qquad
 \log(2/\rho_{j+1})\le C a_j .
 \tag{2}
$$
选定 $\beta$ 后增大 $T_0$，可使 $a_j$ 对所有 $j$ 都超过 $100L_j$。

在实轴上写 $d_j=|b_j|$。若
$$
 |d_j-\ell|<\sigma_j,\qquad
 \ell=k\cdot\Omega>0,\qquad 0<|k|_1\le N_j ,
 \tag{3}
$$
便称此步发生共振。不同候选 $\ell$ 的间隔和它们到零的距离均至少为 $1/(4N_j)$，由二次整数范数立即可见。故每点至多有一个这样的 $k$。用 (3) 的边界切开当前实区间，端点列入例外集。每步切分的有限性将在下一章由横截估计给出。

在任一子段的 $\rho_{j+1}$ 管上，$b_j$ 与邻近实点值之差至多 $C e^{-10a_j}$，由上一管上的 Cauchy 估计得到。无共振时直接对 $L-\operatorname{ad}_{A(b_j)}$ 求逆，$L=\partial_\Omega$。在实点，非零低模上的矩阵为正规矩阵，三个除数的模为
$$
 |l\cdot\Omega|,\qquad |l\cdot\Omega+d_j|,\qquad
 |l\cdot\Omega-d_j|.
$$
它们都不小于 $\sigma_j$。复管上由 Neumann 级数得逆范数至多 $2/\sigma_j$，不必在 $b_j=0$ 附近选取本征基。此时保留整个零模。

有共振时 $d_j\ge1/(8N_j)$，在新复管上取 $\sqrt{D_j}$ 的正实部分支，仍记为 $d_j$。令 $n=b_j/d_j$。它的复范数一致有界，因为 $b_j$ 的复变动远小于 $1/N_j$。通过 $A$ 识别三维向量和李代数，令 $\Pi_s$ 为 $\operatorname{ad}_{A(n)}$ 对应特征值 $is$ 的投影，$s=0,\pm1$。投影是这个算子的二次插值多项式，故解析且一致有界。此时只保留
$$
 P_*=\sum_{s=0,\pm1} e^{is k\cdot\theta}\Pi_s\widehat P_j(sk).
$$
特别地，横向零模要解掉。其余低模各分量的复除数 $i(l\cdot\Omega-sd_j)$ 有模下界 $c/N_j$。这由实轴间距及 $d_j$ 的复变动给出。实结构由相反的两个指标配对保持。

## 4　被保留的项也参加误差

分低高模 $P_j=P_{\rm lo}+P_{\rm hi}$，在无共振段令 $P_*=\widehat P_j(0)$。令生成元 $S$ 在保留分量和高模上取零，在其余部分解
$$
 LS-[A(b_j),S]=A(P_{\rm lo}-P_*).
$$
由上面的估计，$\|S\|_{h_j}\le C\epsilon_j/\sigma_j$。记 $\mathcal C_v Z=e^{-vS}Ze^{vS}$。经 $e^S$ 换框后的精确系数是
$$
 A(b_j)+\mathcal C_1 A(P_j)
          -\int_0^1\mathcal C_v A(P_{\rm lo}-P_*)\,dv .
$$
这是对 $e^{-vS}A(b_j)e^{vS}$ 积分再扣除 $e^{-S}Le^S$ 得到的。减去 $A(b_j+P_*+P_{\rm hi})$，余项为
$$
 (\mathcal C_1-1)A(P_j)
 -\int_0^1(\mathcal C_v-1)A(P_{\rm lo}-P_*)\,dv .
$$
第一项含 $P_*$。由 Banach 代数乘法，这整个差在原角带上至多为 $C\epsilon_j^2/\sigma_j$。

## 5　共振后把频隙降回原点附近

无共振时直接取 $b_{j+1}=b_j+\widehat P_j(0)$。有共振时再作换框
$$
 R=\exp((k\cdot\theta)A(n)).
$$
每个角绕一周，$R$ 可能改变符号。它的共轭作用是周期的。在 $\Pi_s$ 上，该作用把模 $l$ 移到 $l-sk$。又 $R^{-1}LR=\ell A(n)$，故新常量为
$$
 b_{j+1}=(d_j-\ell)n+\sum_{s=0,\pm1}\Pi_s\widehat P_j(sk).
$$
这也说明为何要保留上述三个分量。新常量的界 $\|b_{j+1}\|\le B_0+1$ 沿整条路径成立。无共振时只累加 $O(\epsilon_j)$，而共振时新管上的 $|d_j-\ell|$ 至多为 $\sigma_j+C N_j e^{-10a_j}$，把常量重新压小。

无共振时，高模在新带上至多为 $\epsilon_j e^{-4T_j}$。有共振时，移频代价至多 $C e^{N_j h_{j+1}}$，且 $N_jh_{j+1}\le T_j/24$。所以新带的总余项至多为
$$
 C e^{T_j/24}\epsilon_j^2/\sigma_j
       +C\epsilon_j e^{-N_j(h_j-2h_{j+1})}
 \le\epsilon_{j+1}.
$$
上式专用于共振段。无共振时二次误差无需移频，得到同样的末界。缩小 $\beta$ 并取 $T$ 足够大即可。由此在子段新复管上
$$
 D_{j+1}=
 \begin{cases}
 D_j+O(\epsilon_j), &\text{无共振},\\
 (\sqrt{D_j}-\ell)^2+O(\epsilon_j),&\text{有共振}.
 \end{cases}
 \tag{4}
$$
以下的参数估计全部从这个恒等式及其复管宽度出发。
