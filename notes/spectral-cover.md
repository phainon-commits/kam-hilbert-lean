# 一个统一承载全部谱测度的零维集合

[全壳判据](shell-analytic.md)只从好目标出发。还需要了解没有好标签的质量究竟允许什么样的谱。本章证明，在[覆盖区间](global-mass.md)的**每个**质量上，相对算子 $\mathcal D_m=-i(L-B)$ 的全部谱测度集中在同一个可数个紧集的并上，每个紧集的上盒维数均为零。这个载集可随质量改变。

## 1　每一层都给出周期近似

固定质量，不对参数求导。在分层步骤遇到等号时仍使用无共振分支。有限换框 $U_j$ 满足
$$
 LU_j=BU_j-U_j A(b_j)-U_j A(P_j),\qquad
 \|P_j\|_\infty\le e^{-T_j}.
$$
所有矩阵均在实角上估计。对每个 $j$ 用常值酉矩阵对角化常量，再按[有限共振时的周期校正](strata-size.md)右乘一个半角矩阵。所得周期酉矩阵 $V_j$ 和有界实数 $\lambda_j$ 满足
$$
 \|LV_j-BV_j+V_j A_{\lambda_j}\|_\infty\le C e^{-T_j},
 \qquad \|\nabla V_j\|_\infty\le C\exp(C(j+1)^2).
 \tag{1}
$$
$b_j=0$ 时任选常轴也可。导数界来自酉因子逐个求导。每个半角旋转只贡献 $C N_l$，每个小因子贡献至多 $C e^{-T_l+a_l}/h_l$。前者的部分和由截断指标的对数界控制，后者可和。周期校正因子的频标有统一界。

原角中的任何固定有限预处理只改变常数。在大质量预处理中，使用[还原公式](large-mass.md)时把末相位取为 $\exp(\chi A_{\lambda_j})$。频隙有界，链式法则把残差乘以有界的 $a$，所以 (1) 在原时间中仍成立。此处没有把变时误认为两个谱算子的酉等价。

## 2　谱投影和尾部费用

取
$$
 H_j=\exp((j+1)^4),\qquad r_j=e^{-T_j/2},
$$
以 $k\cdot\Omega\pm\lambda_j/2$，$|k|_1\le H_j$ 为中心，作半径 $r_j$ 的闭区间，记其并为 $E_j$。区间数 $n_j\le C(1+H_j)^2$。令 $Q_j$ 是 $\mathcal D_m$ 在 $\mathbb R\setminus E_j$ 上的谱投影。

在常轴的标准本征基中，对 $z=V_j e^{ik\cdot\theta}e_\pm$，式 (1) 给出
$$
 \|(\mathcal D_m-k\cdot\Omega\mp\lambda_j/2)z\|_2\le C e^{-T_j}.
$$
两列按相应符号编号。谱定理给 $\|Q_j z\|_2\le C e^{-T_j}/r_j=C e^{-T_j/2}$。对所有这些正交归一向量的线性组合，用一次 Cauchy–Schwarz 只多付 $\sqrt{n_j}$。

固定三角多项式 $u$。先对 $V_j^*u$ 截断，用一次角导数控制它的 Fourier 尾，再乘回 $V_j$，得到
$$
 \|Q_j u\|_2\le C\sqrt{n_j}\, e^{-T_j/2}\|u\|_2+
            C_u H_j^{-1}\exp(C(j+1)^2).
$$
右侧平方对 $j$ 可和。故 $u$ 的谱测度给 $\limsup_j(\mathbb R\setminus E_j)$ 赋值零，即它集中于
$$
 E=\bigcup_{N=0}^\infty \bigcap_{j\ge N}E_j .
$$
先对可数个 Fourier 基向量应用这一论证，再用谱投影有界性，得到 $\mathbf 1_{\mathbb R\setminus E}(\mathcal D_m)=0$。

每个 $F_N=\bigcap_{j\ge N} E_j$ 紧。对 $r_{j+1}\le r<r_j$，用 $E_{j+1}$ 覆盖 $F_N$，所需半径 $r$ 的球数至多 $n_{j+1}$，且
$$
 \frac{\log n_{j+1}}{\log(1/r)}\le C(j+2)^4/T_j\longrightarrow0 .
$$
故非空 $F_N$ 的上盒维数为零，特别地 $E$ 的 Hausdorff 维数为零。作为闭谱，$\sigma(\mathcal D_m)=\mathbb R$ 依旧成立。乘以任意特征标 $e^{ik\cdot\theta}$ 会将算子平移 $k\cdot\Omega$，非空闭谱对这一稠密子群平移不变。

## 3　两种谱型

若有一个非零本征向量 $v$，设其本征值为 $\nu$。此处对 $2\nu$ 不作算术要求。由 $Lv=Bv+i\nu v$ 和 $B^*=-B$，分布意义下 $L|v|^2=0$。具体地用 Fourier 多项式在 $v,Lv$ 的联合 $L^2$ 范数下逼近，对平方范数求导后按 $L^1$ 收敛传递。外频无整数关系，故 $|v|^2$ 除零模外的所有系数为零。把它归一为几乎处处等于 $1$。

如[全壳判据](shell-analytic.md)，用 $v,\mathcal Jv$ 组成可测酉矩阵。两列分别是本征值 $\nu,-\nu$ 的向量。乘以所有 Fourier 特征标后得到完整的正交归一本征基，因为逐点酉矩阵的乘法是 $L^2$ 上的酉算子。此时谱为纯点型。该论证不要求可测矩阵有角解析性。

若没有本征向量，所有谱测度无原子，而前两节给出了零维载集，故为纯奇异连续型。没有混合谱型。这是相对两通道算子的结论，完整的非线性 Hamilton 系统另有其自身的状态空间。

关于紧群上离散余循环的连续谱与可测约化，参见 [Karaliolios 的工作](https://arxiv.org/abs/1512.00057)。这里直接处理连续时间的两分量自伴算子。下两章将在只允许一个实波形变化的模型内，构造第二种谱型。
