# 例外时刻与原度量的体积发散

固定真实位移链，$0<|\varepsilon|$ 足够小。在本章先固定实时间 $t$，再令有限维体积的阶数 $k$ 趋于无穷。记
$$
 h=\tfrac12+c_0(\varepsilon),\qquad
 b_j(t)=2|\varepsilon|\,|\sin(t(j^2+j+h))|.
$$
令 $B_t$ 的相邻条目为 $b_j(t)/j$，$B_{0,t}$ 的相邻条目为 $b_j(t)$。两者均为实对称 Jacobi 矩阵，主对角为零，只有一条上邻边和对应的下邻边。下标 $0,t$ 表示去掉了边权的除数 $j$。

## 1　连续窗口的平均

若 $t/\pi$ 有理，$b_j(t)$ 周期，任意固定长度连续窗口的连续函数都有 Cesàro 平均。若 $t/\pi$ 无理，令
$$
 u_j=t(j^2+j+h),\qquad v_j=2tj
             \quad\bmod \pi .
$$
一段连续相位都可由这两项写出，
$$
 u_{j+l}=u_j+l v_j+t(l^2+l)\pmod{\pi}.
$$
我们证明 $(u_j,v_j)$ 在边长 $\pi$ 的二维环面上等分布。对非零整数对 $(a,b)$，看 $z_j=e^{2i(a u_j+b v_j)}$。若 $a=0$，它是公比不等于一的几何列。若 $a\ne0$，每个固定 $d>0$ 的 $z_{j+d}\bar z_j$ 也是公比不等于一的几何列，公比为 $e^{4i a t d}$。

为从后者得到 $z_j$ 平均为零，固定 $H$，将前 $N$ 项的平均替换为 $H$ 次平移平均的平均，误差至多 $2H/N$。按 $j$ 使用 Cauchy 不等式，
$$
 \left|\frac1N\sum_{j=1}^N\frac1H\sum_{l=1}^H z_{j+l}\right|^2
 \le\frac{1}{NH^2}\sum_{j=1}^N
                      \left|\sum_{l=1}^H z_{j+l}\right|^2 .
$$
展开后，右侧非对角平均全趋零，只余 $1/H$。再令 $H\to\infty$。由三角多项式的一致逼近，二维环面所有连续函数的平均都等于 Haar 积分。这也证明了所需的窗口结论。

## 2　迹系数与零集

由[第 146 章](linear-log.md)，对每个 $t$ 都有
$$
 \begin{aligned}
 \tau(t)&=\lim_{n\to\infty}\frac1n
           \operatorname{tr}\left|(B_{0,t})_{[1,n]}\right|,\\
 V_k(P_\theta(t))&=\tfrac12\tau(t)\log k+o(\log k).
 \end{aligned}
 \tag{1}
$$
第二式使用[第 145 章](linear-defect.md)式 (12) 在 $N=0$ 时的真变分分解。余项可对初始环面点统一。系数 $\tau(t)$ 来自整个窗口矩阵的绝对值，一般不能替换为某一条边的平均值。

在无理情形，$b_j(t)^2$ 的平均为 $2\varepsilon^2>0$，故 $\tau(t)>0$。在有理情形，只有当所有 $b_j(t)=0$ 时平均平方才为零。考察相邻相位差
$$
 u_{j+1}-u_j=2(j+1)t\pmod{\pi}.
$$
所有相位均为零要求 $2t\in\pi\mathbb Z$，因为相邻两个正整数互素。反过来这保证了 $tj(j+1)\in\pi\mathbb Z$。于是全零条件等价于
$$
 4t\in2\pi\mathbb Z,\qquad (1+2c_0)t\in2\pi\mathbb Z .
$$
条件成立时 $B_t=0$，原度量的变分模方与恒等只差迹类，故 $V_\infty$ 有限。不成立时由 (1) 直接发散，证明了第 141 章式 (3)。

若有非零例外时刻，则 $1+2c_0$ 必为有理数。由[谱的二阶系数](tail-spectrum.md)，$c_0$ 是实解析函数，且
$$
 c_0(\varepsilon)=-\tfrac32\varepsilon^2+O(\varepsilon^4).
$$
它在允许的统一小区间内不恒定，每个有理值的原像至多可数。反过来，若 $1+2c_0$ 有理，可取其分母乘 $2\pi$ 为非零例外时刻。这完全刻画了非零例外时刻的出现条件。

## 3　常边权的检验

若 $t=\pi m$，$m\in\mathbb Z$，则 $b_j(t)=b=2|\varepsilon|\,|\sin(\pi m h)|$。此时 $n$ 阶无权矩阵的本征值为 $2b\cos(l\pi/(n+1))$，$1\le l\le n$，代入正弦向量即可检验。黎曼和给出
$$
 \tau(\pi m)=4b/\pi
       =\frac{8|\varepsilon|}{\pi}|\sin(\pi m h)|.
$$
这给出一个可以直接读数的子族。以下将同时让 $m$ 与 $k$ 增大，不能直接交换式 (1) 中的极限。

