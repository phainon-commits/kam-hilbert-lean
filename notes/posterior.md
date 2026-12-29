# 双频例的有限证书怎样推出收敛

本节只使用[单指数法](single-exponential.md)的恒等式 (4)–(6)，不要求其中的先验小性预算。固定
$$
\Omega=(1,\sqrt2),\quad\delta=1/2,\quad
f=\cos\theta_1\cos\theta_2,\quad x=\varepsilon,\quad e=e_D.
$$
以 $x$ 为复参数，$L=\partial_\Omega$。原问题是求
$$
LV=A(-\delta e+P+\kappa Q)V-VA(-\delta e),\qquad
P=\sqrt2 x f e_R,\qquad Q=e-2\sqrt2 x f e_R.
\tag{7}
$$
对实 $x$，取 $m=(1/2-\kappa)/\sqrt2$，即恢复原方程。质量偏移为 $-\kappa/\sqrt2$，它的二阶系数与 $\kappa$ 的二阶系数差一个因子。

**定理 2**　在 $|x|\le1/10$ 有绝对收敛的解析系数解。实参数时 $V\in SU(2)$，$m>0$。$\kappa$ 是偶函数，且
$$
\kappa(x)=\frac{11}{14}x^2+O(x^4),\qquad
\left|\frac{\kappa(x)}{x^2}-\frac{11}{14}\right|<0.0072
\quad(0<|x|\le1/10).
\tag{8}
$$
实角、实参数下 $\|V-\mathbf1\|_{\rm op}<0.385$。因而所有非零实参数的选定质量都严格小于参考值 $1/(2\sqrt2)$。这里的解析性指圆盘内部全纯，边界由绝对收敛定义。此计算辅助结论由下述解析证明和有理数证书共同支持。

## 1　有限的输入

在半径 $X$ 和带宽 $\rho$ 上用范数
$$
\|p\|_{X,\rho}=\sum_{n\ge0,\ k\in\mathbb Z^2}
 |p_{n,k}| X^n e^{\rho |k|_1}.
$$
向量值时可用欧氏范数，分量和给出其上界。取 $X=1/10$，$e^\rho=11/10$。这里 $X$ 仅表示圆盘半径。给定多项式
$$
U=w\mathbf1+i u\cdot S,\quad w(0)=1,\quad u(0)=0,\quad
k_*(x)=\sum_{n=1}^{N}k_n x^n,\qquad G=P+k_*Q .
$$
$N$ 为偶数。计算**整个**多项式
$$
\mathcal E=LU-A(-\delta e+G)U+UA(-\delta e)
      =e_0\mathbf1+i\mathbf e\cdot S.
\tag{9}
$$
每个保留系数在 $\mathbb Q(\sqrt2,i)$ 中。构造用实四元数递推
$$
 Lw=-G\cdot u/2,\qquad Lu-\delta e\times u=(wG-G\times u)/2.
$$
把 $w-1,u_D$ 各阶的角平均设为零，轴向零模由 $k_n$ 调平。横向逆分母为 $\delta^2-(k\cdot\Omega)^2$。$w,u_I$ 关于角反演为偶，$u_D,u_R$ 为奇，故标量方程右端角平均为零。在一阶横向方程中，令 $g=\sqrt2 f$，则
$$
\widehat u_{I,1}(k)=\frac{\delta\,\widehat g(k)}
   {2(\delta^2-(k\cdot\Omega)^2)} .
$$
二阶轴向平均给出 $k_2=\langle g u_{I,1}\rangle$。四个模的 $|\widehat g|^2=1/8$，故
$$
k_2=\frac1{16}\left[
\frac1{1/4-(1+\sqrt2)^2}+\frac1{1/4-(1-\sqrt2)^2}\right]=\frac{11}{14}.
$$

构造的正确性可以独立复核。`certificates/verify.py` 未调用生成器，以四个复矩阵元重新组装并卷积 (9)。它检验 $0$ 至 $N$ 阶逐项为零，$N+1$ 至 $2N+1$ 阶与保存的完整尾项逐项一致，还检查了实 Fourier 对称性、$w,u_D,k_*$ 的偶性以及 $u_R,u_I$ 的奇性。$2N+1$ 来自 $x k_* U$，只验到 $N+1$ 会漏项。每个分量的系数只落在实轴或虚轴，绝对值可精确求出。用有理区间确认各个加权和的向上舍入。最后网格为 $10^{-28}$，另有每个条目至多 $10^{-46}$ 量级的定向取整。数值小数仅供阅读，后续判断使用上取整的有理数。

## 2　从多项式到幺模近似解

令 $c,d,r,t$ 分别上界 $\|w-1\|,\|u_D\|,\|u_R\|,\|u_I\|$，记 $W=1+c$，$u_*=d+r+t$，$E_*$ 为四个残差分量范数上界之和。令
$$
\begin{aligned}
q&=2(99/70)X(11/10)^2,\\
\Delta&=2c+c^2+d^2+r^2+t^2,\qquad J=(1-\Delta)^{-1}.
\end{aligned}
$$
因为 $99/70>\sqrt2$，$\|Q-e\|\le q$。$D_U=\det U=w^2+u\cdot u$ 中点积为双线性。若 $\Delta<1$，则 $\|D_U-1\|\le\Delta$，取常数项为 $1$ 的分支 $V_*=U D_U^{-1/2}$。对实角和实参数这给出酉矩阵。

使用 $V_*$ 换框后，常数部分仍记作 $A_0=A(-\delta e)$，另有
$$
 A(P_*)=-\operatorname{tl}(U^{-1}\mathcal E),\qquad
 A(Q_*)=U^{-1}A(Q)U .
$$
$\operatorname{tl}$ 是去迹。事实上导数修正只增加一个标量矩阵，$\det V_*=1$ 迫使新系数无迹。用 $U^{-1}=(w\mathbf1-i u\cdot S)/D_U$ 得
$$
 \|P_*\|\le p=2(W+u_*)J E_* .
$$
这里的系数 $2$ 来自 $A(v)=i v\cdot S/2$。对任意输入 $v$，有
$$
 U^{-1}A(v)U=A\!\left(v+\frac{2}{D_U}
       [w u\times v+u\times(u\times v)]\right).
$$
代入 $v=Q$，利用 $Q_I=0$ 和 $Q_D=1$ 得
$$
\begin{aligned}
 \|Q_*\|&\le B_0=(1+q)(1+2u_*(W+u_*)J),\\
 \|\langle Q_{*,D}\rangle-1\|&\le1-g_0,\qquad
 g_0=1-2J\,[r^2+t^2+q(Wt+dr)] .
\end{aligned}
\tag{10}
$$
第二个不等式在参数幂级数的绝对系数范数中成立。因此只要后续变化小于 $g_0$，平均的倒数在同一代数中可控。

## 3　全部剩余小除数及收敛预算

对 $k\ne0$，取二次数域共轭，得到 $|k_1+k_2\sqrt2|^{-1}\le\sqrt2 |k|_1$。对移位除数，$(2k_1\pm1)^2-8k_2^2$ 是非零奇整数，故
$$
 |k_1+k_2\sqrt2\pm1/2|^{-1}\le 2+4\sqrt2 |k|_1 .
$$
这包含零模。令 $s_n=2^{-n}/32$。由 $\sup_{\ell\ge0}\ell e^{-s_n\ell}=1/(e s_n)$ 得每步求逆常数 $L_n=70\cdot 2^n$。只用了 $e>27/10$ 及上述有理上界。最后仍保留带宽 $\log(11/10)-1/16>0$。频率 $2\delta=1$ 的精确关系没有出现在这些求逆式中。

从 $(P_*,Q_*)$ 开始用单指数法。令
$$
z=g_0/10,\quad a=g_0-z,\quad B=B_0+z,\quad
M_*=1+B/a,\quad H=2M_* L_0 p,\quad
\lambda_*=\frac{M_*^2 L_0 p}{2(1-H)} .
$$
验证以下纯有理不等式
$$
g_0>0,\qquad 0\le H<1,\qquad
B_0 H/(1-H)\le z,\qquad \lambda_*\le1/4 .
\tag{11}
$$
若已有的 $\|Q_n-Q_*\|\le z$，由 (10) 和标量逆级数得 $\|\zeta_n\|\le p_n/a$，$\|X_n\|\le M_* p_n$，$G_n\le M_* L_n p_n$。假定此前 $L_j p_j\le 2^{-j}L_0p$ 直至当前步，则 $\sum_{j=0}^n G_j\le H$。由单指数法 (6) 和 $e^H\le(1-H)^{-1}$，
$$
 \|Q_{n+1}-Q_*\|\le B_0H/(1-H),\qquad
 p_{n+1}\le \lambda_*2^{-n}p_n\le p_n/4 .
$$
因 $L_{n+1}=2L_n$，归纳成立。故
$$
\kappa=k_*+\sum_{n\ge0}\zeta_n,\qquad
\|\kappa-k_*\|_X\le T=\frac{p}{a(1-\lambda_*)}.
\tag{12}
$$
从 $V_*$ 乘上依次得到的矩阵指数，收敛到 (7) 的精确解。每一有限步在起点用了同一个真实参数 $\kappa$，剩下的标量尾项乘有界 $Q_n$ 趋零。实角上的后续换框总距离不超过 $H/2$。

残差从 $N+1$ 阶开始，正规化与每一步线性求逆不降低参数阶数，故所有标量修正都从至少 $N+1$ 阶开始。更精确地，令 $J_D=iS_D$，其共轭固定 $D$，反转 $R,I$。$x\mapsto-x$ 与 $J_D$ 共轭的联合对称性对初始多项式成立，行列式规范、轴向零平均求逆与每步指数都保持此对称。每个 $\zeta_n$ 为偶函数。因此对任意 $|x|\le X$ 有
$$
 |\kappa(x)-k_*(x)|\le T(|x|/X)^{N+2}.
\tag{13}
$$
此处不依赖形式级数的唯一性。

## 4　可逐项核对的界

$N=10$、$X=1/10$ 的证书中 $U-\mathbf1$ 有 1,000 条记录，残差有 2,933 条，最高非零次数为 21。向安全方向放宽后的数值如下。

| 量 | 有理界 |
| --- | ---: |
| $\Delta$ | $<0.16345$ |
| $p$ | $<1.475\cdot10^{-7}$ |
| $B_0$ | $<4.076$ |
| $g_0$ | $>0.4188$ |
| $H$ | $<1/4000$ |
| $\lambda_*$ | $<0.000735$ |
| $T$ | $<3.916\cdot10^{-7}$ |

由 $w\ge1-c>0$，对实角有
$$
\|V_*-\mathbf1\|_{\rm op}
=\sqrt{2-2w/\sqrt{w^2+|u|_2^2}}
\le\frac{|u|_2}{w}\le\frac{\sqrt{d^2+r^2+t^2}}{1-c}<0.384.
$$
加上 $H/2$ 得实角结论。令 $K$ 为 $\|k_*\|_X$ 的证书上界。有 $K+T-(11/14)X^2<0.0072X^2$，按非零余项至少四阶缩放即得 (8)。这还给出 $m>0$。证书脚本从多项式开始重新检验所有预算，故可复算，无需相信表内显示精度。

