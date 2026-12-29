# 漂移级数每一阶的符号

令 $X$ 是[固定质量坐标](fold.md)给出的扰动函数，$s$ 是正的简单折点，$x_*=X(s)$。在原点选择 $X'(0)=1$ 的方向。记 $\alpha=11/14$、$r=s^2$、$p=x_*/s$。本章证明

$$
\mathcal D(b)=\kappa(\sqrt b)=\sum_{n\ge1}K_n b^n,\qquad K_n>0\quad(n\ge1).
$$

这比大阶渐近给出更多信息。对 $0\le b<x_*^2$，$\mathcal D$ 的每一阶正阶导数都严格为正。物理质量 $(1/2-\mathcal D(b))/\sqrt2$ 的每一阶正阶导数都严格为负。所有陈述指通过原点的分支。

## 1　以折点为半径的系数公式

令 $P(u^2)=X(u)/u$，在 $u=0$ 取极限。角向下界给出 $|P(rz)|\ge p>0$ 对 $|z|=1$ 成立，并且 $P$ 在闭盘内无零点。局部反函数 $v(b)$ 满足 $b=vP(v)^2$，$\mathcal D(b)=\alpha v(b)$。在小圆周的留数积分中换元 $b=tP(t)^2$，再对 $b^{-n}$ 分部积分，得到

$$
K_n=\frac{\alpha}{n}[t^{n-1}]P(t)^{-2n}
=\frac{\alpha s^2}{n x_*^{2n}}J_n,\qquad
J_n=[z^{n-1}]\left(\frac{p}{P(rz)}\right)^{2n}.
$$

第二个式子用 $rp^2=x_*^2$。后面的估计只要求 $J_n$ 为正。为消去相位的一次项，令

$$
\Psi(\theta)=\frac{X(se^{i\theta/2})}{x_*}
=e^{i\theta/2}\frac{P(r e^{i\theta})}{p}.
$$

利用实系数的共轭对称性和 $X'(s)=0$ 得到

$$
J_n=\frac1\pi\int_0^\pi\operatorname{Re}
\left(e^{i\theta}\Psi(\theta)^{-2n}\right)\,d\theta,\qquad
\Psi(0)=1,\quad\Psi'(0)=0,\quad
\Psi''(0)=\frac{-s^2 X''(s)}{4x_*}.
$$

## 2　从完整残差得到角向导数界

沿用[折点证明](critical.md)的有限多项式 $P_0(t)=\sum_{j=0}^{79}c_jt^j$，以及 $\|X(u)-uP_0(u^2)\|_Y\le Q_Y$。一切输入来自 160 阶曲线。用 $s_-\le s\le s_+$、$x_-\le x_*\le x_+$ 表示对应的有理外包。程序 [positive.py](../geometry/positive.py) 逐项核对

$$
\begin{gathered}
c_0=1,\quad c_j<0\ (1\le j\le79),\quad p>0.82028,\quad
\Psi''(0)>1.7,\\
\sup_{\theta\in\mathbb R}|\Psi''(\theta)|<3,\qquad
\sup_{\theta\in\mathbb R}|\Psi'''(\theta)|<36 .
\end{gathered}
$$

具体计算 $k=2,3$ 的上界为

$$
\frac{1}{x_-}
\left[\sum_j |c_j|(j+1/2)^k s_+^{2j+1}
+\min_{Y>s_+}\frac{k!\,Q_Y}{2^k(1-s_+/Y)^k}\right].
$$

这是逐项角微分。对整数 $\ell\ge1$ 与 $0\le q<1$，有
$\ell^k q^\ell\le k!/(1-q)^k$。确实，$\ell^k\le k!\binom{\ell+k-1}{k}$，再对 $\binom{i+k-1}{k-1}q^i$ 从 $i=0$ 求和到 $\ell-1$ 即得。两个计算上界小于 $2.407$ 和 $9.311$，下文用上面的宽界。

再令 $E=\min_{Y>s_+}Q_Y/s_-$，则 $|P(rz)-P_0(rz)|\le E$ 对 $|z|\le1$ 成立。取 $d=E/(x_-/s_+)$。核验得到

$$
\frac{16384 d}{1-16384d}<10^{-10},\qquad 16384d<1.
$$

## 3　有限部分只用 58 组正卷积

在单位圆周上，$|P_0(rz)/P(rz)-1|\le d$ 且 $|p/P(rz)|\le1$。二项式估计给出对 $1\le n<8192$，

$$
\left|\left(\frac{p}{P_0(rz)}\right)^{2n}
-\left(\frac{p}{P(rz)}\right)^{2n}\right|
\le(1-d)^{-2n}-1
\le\frac{2nd}{1-2nd}<10^{-10}.
$$

有限分母在闭盘非零，因为 $P_0(r)>0$ 且所有非常数系数为负。故该误差也界定对应系数之差。

写 $P_0(rz)=1-\sum_{j=1}^{79}q_jz^j$，其中 $q_j=-c_jr^j>0$。对每个正整数 $m$ 记 $h_k=[z^k]P_0(rz)^{-2m}$，则 $h_0=1$。对幂级数求导后乘回分母得到正递推

$$
k h_k=\sum_{1\le j\le\min(k,79)}
\bigl(k+(2m-1)j\bigr)q_j h_{k-j}.
$$

程序把 $q_j$ 换为 $-c_js_-^{2j}$ 后再向下取到 $10^{-22}$ 的网格，每次除以 $k$ 后也向下取整。由于所有因子非负，得到严格可用的下界。以 $p_0=0.82028$，逐一验证

$$
p_0^{2m}\min(h_{m-1},h_m)>10^{-3}
\quad\text{当}\quad
m=a\,21^j<8192,\quad 1\le a\le20,\quad j=0,1,2.
$$

这样的 $m$ 共 $58$ 个。将 $n$ 写成二十一进制，把每个非零数位连同位权作为一项 $m$。至多三项。将相应的 $P_0^{-2m}$ 相乘，在第一个因子取 $m-1$ 次，其他因子取 $m$ 次。所有未取到的卷积项都非负，因此目标系数乘 $p^{2n}$ 后大于 $10^{-9}$。扣除前述 $10^{-10}$ 后仍严格为正。这一计算不要求精确漂移的未求系数预先有指定符号。

## 4　所有 $n\ge8192$ 的统一积分界

先看 $0\le\theta\le1/10$。在零点使用二阶 Taylor 公式并代入第 2 节的界，得到

$$
\operatorname{Re}\Psi(\theta)\ge1+\tfrac14\theta^2,\quad
|\operatorname{Im}\Psi(\theta)|\le 6\theta^3,\quad
|\Psi(\theta)|\le1+\tfrac32\theta^2.
$$

最后一个估计使用二阶导数积分和 $\Psi'(0)=0$。置 $t=\sqrt n\,\theta$。在 $0\le t\le 2$ 时，被积函数的相位绝对值可以取到至多

$$
|\theta-2n\arg\Psi(\theta)|\le\frac{t+12t^3}{\sqrt n}
<\frac{11}{10}.
$$

因此这段的实部非负。在 $0\le t\le1/2$ 时，相位小于 $1/30$，余弦至少为 $99/100$。模长下界由
$(1+3\theta^2/2)^{-2n}\ge1-3n\theta^2\ge1/4$ 给出。故 $0\le t\le2$ 的积分至少为 $(99/800)/\sqrt n$，这里和下文先不乘 $1/\pi$。

在 $2/\sqrt n\le\theta\le1/10$ 由 $\log(1+a)\ge a/(1+a)$ 得
$|\Psi|^{-2n}\le\exp(-0.49n\theta^2)$。这段积分的绝对值至多

$$
\frac1{\sqrt n}\int_2^\infty e^{-0.49t^2}\,dt
\le\frac{e^{-1.96}}{1.96\sqrt n}<\frac{0.08}{\sqrt n}.
$$

第一步把被积函数乘上 $t/2\ge1$。最后一步用 $e^{1.96}$ 的前八个正项核对。

在 $1/10\le\theta\le\pi$，有

$$
\operatorname{Re}P(r e^{i\theta})-p
\ge q_1(1-\cos\theta)+q_2(1-\cos 2\theta)-2E .
$$

若 $\cos\theta\ge0$，第二个余弦差至少为第一个的两倍，且第一个至少为 $0.0049$。若 $\cos\theta<0$，第一个至少为 $1$。核验使用 $q_j\ge-c_js_-^{2j}$，得到 $q_1>0.05$、$q_1+2q_2>0.17$。两种情况下右端均大于 $p/1250$。因此这整段的积分模小于

$$
\pi(1+1/1250)^{-2n}<0.01/\sqrt n .
$$

最后的不等式先在 $8192$ 处取 $\pi<4$、$\sqrt{8192}<91$ 核对。随后 $\sqrt n(1+1/1250)^{-2n}$ 逐项递减，可由相邻项比值平方验证。

三段相加，得到 $J_n>0.03/(\pi\sqrt n)$。结合有限部分，正性对每个正整数成立。证明仅用真实曲线的残差界、显式常数和初等积分。递推中的 $c_j$ 是近似扰动曲线的系数，最终的 $K_n$ 属于精确漂移。

## 5　边界和单侧误差

从实轴下方趋向临界值，$\mathcal D(b)\to\alpha s^2$。正系数和单调收敛给

$$
\sum_{n\ge1}K_n x_*^{2n}=\alpha s^2,\qquad
0\le\mathcal D(b)-\sum_{n=1}^N K_n b^n
\le \left(\frac{b}{x_*^2}\right)^{N+1}
\left(\alpha s^2-\sum_{n=1}^N K_n x_*^{2n}\right).
$$

右式适用于整个实区间 $0\le b\le x_*^2$，改用绝对值也给闭复盘的一致截断界。各阶系数非负使整个圆周的绝对收敛直接从实端点传递。另一方面，简单折点使一阶导数在右端点发散。所以级数在端点收敛与能在端点解析延拓是两件不同的事。

