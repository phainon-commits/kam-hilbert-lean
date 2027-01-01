# 正质量轴上的结论与任意标签集合的维数

以下简称“覆盖区间”为下述任一种开区间，对其任意更小开子区间也使用同一结论。

一是对固定实解析波形 $f$ 和充分小的 $|x|$，取 $(0,\infty)$。

二是对任意固定实数 $x$，取 $(0,r)$ 或 $(M,\infty)$，其中 $r>0$ 足够小，$M$ 足够大。

三是围绕任一好目标的有限阶反项零点，取[局部预处理](local-mass.md)给出的开区间。对波形和扰动作该章允许的小变化，此区间保持有效。

## 1　拼接及量词

对固定 $X=1$，先由[大质量估计](large-mass.md)定出统一的 $M_0$。再用[固定紧段估计](local-mass.md)覆盖 $[0,M_0+1]$，得到 $x_0>0$，可令 $x_0\le1$。这样一次选定 $|x|<x_0$ 就覆盖整条正轴。对任意 $x$，用 $X=1+|x|$ 处理尾部，零端则用有限阶预处理。尾部可用可数多个重叠的单位段覆盖。所有零维例外集只需取可数并。

因此，在每个覆盖区间 $I$ 内有如下三个结论。

**典型归约。** 除一个 Hausdorff 零维集外，每个质量都有周期解析通道框架，频隙是好目标，且质量响应非零。可以再避开任何预先给定的零维频隙集，例外集允许依赖这份清单。

**指定目标。** 对每个好目标 $\delta$，集合 $I\cap S_x(\delta)$ 可数，且正规部分在 $I$ 稠密。这直接用[目标逼近及反项隔离](dense-targets.md)。给定同一个 $x$ 和 $I$，目标可以任意选择。不能将此结论误读成同一个质量能实现任意目标。

**全壳同胚。** 对任意好目标，即使允许裸平衡壳上的非线性周期同胚，精确质量集合仍然可数稠密。对目标 $1/2$ 它逐点等于上述解析集合。该加强需要分析同胚轨道，详见[全壳定理](shell-analytic.md)。

## 2　任一非空开子段都完整呈现标签的维数

令 $U\subset I$ 是任意非空开区间，$Z\subset\mathbb R$ 任意，不要求可测。记
$$
 \begin{aligned}
 E_{\rm reg}(Z)&=\{m\in U:\ \text{有到某个 }\lambda\in Z
                   \text{ 的正规周期解析框架}\},\\
 E_{\rm an}(Z)&=\{m\in U:\ \exists\lambda\in Z,\ m\in S_x(\lambda)\},\\
 E_{\rm top}(Z)&=\{m\in U:\ \exists\lambda\in Z,\ P_\lambda(m)\}.
 \end{aligned}
$$
均在固定的 $x,f$ 下定义，且三者依次包含。对任意 $s>0$，有
$$
 \mathcal H^s(Z)=0
 \quad\Longleftrightarrow\quad\mathcal H^s(E_{\rm reg}(Z))=0
 \quad\Longleftrightarrow\quad\mathcal H^s(E_{\rm an}(Z))=0
 \quad\Longleftrightarrow\quad\mathcal H^s(E_{\rm top}(Z))=0 .
$$
从而这四个集合的 Hausdorff 维数相同，约定空集的维数为零。取 $s=1$ 还得到 Lebesgue 零测集的双向传递。这里没有声称正测度数值相等。

先证正向。利用典型归约，另排除 $\mathbb Q+\sqrt2\,\mathbb Q$。在剩余质量上，有一个与外频整数独立的解析标签 $\lambda(m)$。由[全壳标签分类](label-classes.md)，任何同胚标签也必须为 $\pm\lambda(m)+2k\cdot\Omega$。把 $Z$ 扩大成其全部这种等距像的并，仍为 $\mathcal H^s$ 零集。利用[相容割线](strata-size.md)，在可数多个子集上分别有
$$
 |m-m'|\le C\,|D_\infty(m)-D_\infty(m')|,\qquad
 D_\infty(m)=(\lambda(m)-p\cdot\Omega)^2 .
$$
每片上的标签有界，$p$ 固定，平方是 Lipschitz 函数。故 $E_{\rm top}(Z)$ 在各片上均为 $\mathcal H^s$ 零集。除去的零维质量集不影响结论。

## 3　用两个真实框架得到反向估计

对两个解析归约 $(m,\lambda,V)$ 和 $(m',\lambda',V')$，令 $Y=V^{-1}V'$。由真实方程得到
$$
 LY=A_\lambda Y-YA_{\lambda'}+(m'-m)V^{-1}A(C_x)V'.
$$
对 $-i\operatorname{tr}(S_D\,\cdot\,)$ 作平均，有
$$
 (\lambda'-\lambda)\left\langle\tfrac12\operatorname{tr}Y\right\rangle
 =-(m'-m)\left\langle-i\operatorname{tr}
           (S_D V^{-1}A(C_x)V')\right\rangle .
 \tag{1}
$$
若 $\|V-V'\|_\infty<1/2$，左边平均因子模大于 $1/2$，右边平均因子模不超过 $\sup|C_x|$。于是
$$
 |\lambda'-\lambda|\le2\sup |C_x|\ |m'-m|.
$$
对每个属于 $Z$ 的好标签，在 $U$ 内选一个正规质量和框架。连续矩阵函数空间有可数基，用一致直径小于 $1/2$ 的可数族分片。每一片上，标签是所选质量的单值 Lipschitz 函数。若 $\mathcal H^s(E_{\rm reg}(Z))=0$，则所选全部好标签也构成 $\mathcal H^s$ 零集。其余标签本来就在零维坏集中。反向得证。

还有更具体的描述。右边平均因子在 $V'=V$ 时就是 $g(V)$。在任一正规框架附近，可以把它的模一致限制在一个正数以上。再取可数子覆盖，全部正规配对 $(m,\lambda)$ 因而可以写成可数多个双 Lipschitz 图的并，每张图的定义域允许有缺口。这个结构解释了单个频隙的质量可以稠密，正维频隙集的维数又能在任意小开区间内重现。

