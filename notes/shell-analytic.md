# 从整个壳的同胚到解析框架

本章把[质量轴结论](global-mass.md)中的框架要求降到只假定 $P_\delta(m)$。讨论的对象是 `FixedGap41` 所用的裸约化方程。这里还会给出 $L^2$ 特征函数的判据。若另外加上公共空间算子，最后一节会说明哪些结论能原样使用。

## 1　非线性换框中有一条线性解

在 Hadamard 基底记原两通道基本解为 $C(t,\theta)\in SU(2)$。裸壳上的空间传播就是 $C(t,\theta)\otimes I$。壳中两个空间向量的 Gram 矩阵为 $(m/2)I$。设同胚 $U$ 把频隙 $\delta$ 的自由流送到原方程。因纤维部分关于基角周期，记为 $U_\theta$。

任选壳上一对 $(v_+,v_-)$，令
$$
 W(\theta,z)=U_\theta(zv_+,\bar z v_-),\qquad |z|=1 .
$$
由全壳共轭和解的唯一性，
$$
 W(\theta+t\Omega,e^{-i\delta t/2}z)=C(t,\theta)W(\theta,z).
$$
对相位圆取第 $n$ 个 Fourier 系数 $w_n(\theta)$，即乘上 $\bar z^n$ 关于概率 Haar 测度积分。得到
$$
 w_n(\theta+t\Omega)=C(t,\theta)w_n(\theta)e^{in\delta t/2}.
 \tag{1}
$$
在任一固定基角至少有一个 $w_n$ 非零，否则取任一空间坐标后由 Fourier 唯一性会使整个圆族为零，违背 $m>0$。选这个 $n$，取两通道同一个空间坐标使所得列向量 $v\in\mathbb C^2$ 在该点不为零。式 (1) 保持其范数，外频流稠密，所以该范数是正常数。把列向量归一化。令
$$
 \mathcal J(v_1,v_2)=(-\bar v_2,\bar v_1),\qquad V=(v,\mathcal J v).
$$
$\mathcal J$ 与 $SU(2)$ 交换。于是 $V$ 连续、周期、行列式为一，且
$$
 V(\theta+t\Omega)=C(t,\theta)V(\theta)e^{-t A_{n\delta}} .
 \tag{2}
$$
它沿轨道可微。将 $V$ 作用到每个空间坐标，得到整个乘积空间上的周期同胚，保持壳及其逆像。(2) 使全部壳轨道满足原方程，Hamilton 微分和解的唯一性仍是原方程的同一性质。所以有 $P_{n\delta}(m)$。这里没有要求 $U_\theta$ 与公共相位交换。

## 2　抽到的目标为什么仍好

设 $\delta$ 是好目标。由[全壳间的频率关系](label-classes.md)，
$$
 \delta=2k\cdot\Omega+jn\delta
 \qquad (j\in\mathbb Z,\ k\in\mathbb Z^2).
$$
若 $\delta$ 在群 $\mathbb R/(2\mathbb Z+2\sqrt2\mathbb Z)$ 中为无限阶，则 $jn=1$，所以 $n=\pm1$。

若其阶为有限数 $q$，写 $q\delta=2w\cdot\Omega$，有 $jn\equiv1\pmod q$。若 $n\delta$ 属于 $\mathbb Z+\sqrt2\mathbb Z$，由上式 $\delta$ 也属于该群，矛盾。因此
$$
 q(l\cdot\Omega\pm n\delta)=(ql\pm2n w)\cdot\Omega\ne0.
$$
外频的下界立即给出 $n\delta$ 的移位下界，常数允许依赖 $n,q,w$。特别地，$\delta=1/2$ 的阶是 $4$，此时 $n\equiv\pm1\pmod4$，可以将 (2) 的目标换回 $\delta$。对一般有限阶，模 $q$ 可逆的整数可能有更多种，不能仅由这个同余式推出符号唯一性。

## 3　一个还适用于平方可积解的解析性判据

**判据。** 在分层定理的初始小扰动条件内，固定一个实参数，设 $\lambda$ 是好目标。若存在非零 $L^2(\mathbb T^2,\mathbb C^2)$ 解，以分布意义满足
$$
 Lv=Bv+i(\lambda/2)v ,
 \tag{3}
$$
则它有周期解析代表。同时该质量有到 $A_\lambda$ 的周期解析框架。

把 $v$ 的 $L^2$ 范数规范为 $1$，在双周期环面上用概率 Haar 测度。逐点运行[分层步骤](strata-step.md)。若恰好遇到分割等号，取无共振分支，分母仍有闭下界。逐点估计不需要参数管，也不丢弃切分端点。

记到第 $j$ 步结束的有限乘积为 $U_{j+1}$，$v_{j+1}=U_{j+1}^{-1}v$。它有单位 $L^2$ 范数。由于乘积在实角上酉，并有 $\sum_i\|e^{S_i}-I\|_\infty<\infty$，固定足够大的 $J$ 后，可将所有 $i\ge J$ 的小因子改为恒等，保留每一个半角旋转。误差由逐项替换及酉性控制，小于 $1/8$。再用一个固定三角多项式在 $L^2$ 中逼近 $U_J^{-1}v$，误差小于 $1/8$。后来每个半角旋转及其逆只含 $\pm k_i/2$ 两个频标，因为
$$
 R_i=\cos(k_i\cdot\theta/2)I+2\sin(k_i\cdot\theta/2)A(n_i).
$$
因此某个固定 $C_*$ 使得所有 $j\ge J$ 都满足
$$
 H_j=C_*+\tfrac12\sum_{i\le j}N_i,\qquad
 \log(2+H_j)=O(1+j^2),\qquad
 \|\Pi_{\le H_j}v_{j+1}\|_2\ge3/4 ,
 \tag{4}
$$
其中 $\Pi_{\le H}$ 是到 $q\in\tfrac12\mathbb Z^2,\ |q|_1\le H$ 的正交投影。

若第 $j$ 步共振，实点新常量满足 $|b_{j+1}|\le C\sigma_j$。由分布方程和有限次解析乘法，
$$
 (L-i\lambda/2)v_{j+1}=A(b_{j+1}+P_{j+1})v_{j+1}.
$$
右边的 $L^2$ 范数至多为 $C(\sigma_j+\epsilon_{j+1})$。在 (4) 的模式上，左边的乘子绝对值至少为 $\gamma(1+2H_j)^{-\tau}/2$，因为 $2q$ 是整数向量。故
$$
 \|\Pi_{\le H_j}v_{j+1}\|_2
 \le (2C/\gamma)(1+2H_j)^\tau(\sigma_j+\epsilon_{j+1}).
$$
右端趋零，违反 (4)。共振只能发生有限次。此论证不使用 $v$ 的 Fourier 系数预先具有某种衰减率。

有限次共振后，存在正角带上的双周期解析极限框架 $U_\infty$，把 $B$ 化到 $A(b_\infty)$。于是 $U_\infty^{-1}v$ 经常值酉对角化后，每个分量都满足 $Lu=i\mu u$。外频无整数关系，所以每个分量至多有一个 Fourier 系数非零。由此 $v$ 有解析代表。原来的 $2\pi$ 周期关系几乎处处成立，故对该代表处处成立。实角上其范数由 (3) 沿流不变，连续性再给出常范数。用第 1 节的 $\mathcal J$ 补成两列，就得到解析归约。

有限预处理只涉及光滑乘法。换时步骤中，若原解满足 (3)，就在新基角下使用
$$
 \widetilde v(\Theta(\theta))=V(\theta)^{-1}v(\theta)e^{i\lambda\chi(\theta)/2},
$$
其中 $V$ 为[瞬时轴旋转](large-mass.md)。这正是该章还原公式的第一列逆式。该等式对 $L^2$ 分布解也有效。具体地，以 Fourier 截断逼近 $v,Lv$，两者均在 $L^2$ 中收敛。对截断函数用链式法则，换元的密度及其倒数有界，故可传到极限。因此判据覆盖全部指定区间。

## 4　精确集合的三个等价描述

在 $L^2(\mathbb T^2,\mathbb C^2)$ 上定义
$$
 \mathcal D_m=-i(L-B),\qquad
 \mathcal D(\mathcal D_m)=\{v\in L^2:Lv\in L^2\}.
$$
$-iL$ 在 Fourier 基上是实对角算子，$iB$ 是有界自伴乘法，故 $\mathcal D_m$ 在该域自伴。对每个好目标，判据及反向的第一列方程给
$$
 m\in S_x(\lambda)\quad\Longleftrightarrow\quad
 \lambda/2\ \text{是}\ \mathcal D_m\ \text{的本征值}.
$$
若有这样的本征值，解析框架将全算子酉等价到 $-i(L-A_\lambda)$，保持上述域。故有完备正交本征基，本征值集合为
$$
 \{k\cdot\Omega\pm\lambda/2:k\in\mathbb Z^2\}.
$$
原问题要求的是本征值。这个可数集的闭包已经是整条实轴，单看闭谱无法分辨精确目标。

第 1、2 节再给出
$$
 S_x(\delta)\ \subseteq\ \{m:P_\delta(m)\}
 \ \subseteq\ \bigcup_{\substack{n\in\mathbb Z\\ n\delta\ \text{为好目标}}}
             S_x(n\delta)
$$
在每个覆盖区间内成立。第一项的正规部分稠密，最后一项可数。$\delta=1/2$ 时，抽到的 $n\delta$ 与 $\delta$ 属于同一个解析绕行类，因此
$$
 P_{1/2}(m)\quad\Longleftrightarrow\quad
 m\in S_x(1/2)\quad\Longleftrightarrow\quad
 1/4\ \text{是}\ \mathcal D_m\ \text{的本征值}.
$$
这三个判据分别使用全壳同胚、二阶解析矩阵和一个平方可积向量。它们识别同一个质量集合。这个结论只要求存在某个解析框架，给定的非线性同胚本身可以更粗糙。

若另加公共空间传播，解析通道框架仍给出全壳共轭，因为与空间酉作用交换。任意非线性同胚未必逐个保持空间模。此时 (1) 含有空间传播，取单个空间坐标不再直接给出 (2)，上述必要性仅用于裸壳。
