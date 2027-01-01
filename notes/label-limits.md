# 一个可数质量集和它的聚点

## 1　把整个质量壳送回原方程

仍用 $I,J,\mathcal T$ 表示前章的标签区间、质量区间和小变换选出的全体质量。记 $P_\delta(m)$ 表示 `FixedGap41`，固定外频、波形和扰动不写。这个条件不指定任何辅助标签或迭代链。它要求 $m>0$，并有乘积空间上的同胚 $U$ 保持第一坐标，第二坐标对基角周期，且 $U$ 双向保持该质量壳。对壳中每个初值 $z$，
$$
 y(t)=U\big(\Phi_\delta^t(U^{-1}z)\big)
$$
须为原约化 Hamilton 方程经过 $z$ 的全时唯一解，且原能量的状态微分等于指定配对。这里 $\Phi_\delta$ 是带基角平移的自由流。关于运动方程的要求只施加在壳上。`FixedGap41` 允许连续的非线性换框，要求与第九部分的解析矩阵框架有别。

对任一整数向量 $k$，在 Hadamard 坐标中作用相反的两个特征标，得到同胚
$$
 W_k(\theta,x)=\big(\theta,\ H^{-1}
       \operatorname{diag}(e^{-ik\cdot\theta},e^{ik\cdot\theta})Hx\big).
$$
它在壳上满足 $W_k\Phi_\delta^t=\Phi_{\delta+2k\cdot\Omega}^t W_k$。与原有同胚复合就得到 $P_\delta(m)$。所以前面构造的无穷多个质量不只共享嵌入环面上的转动，整个壳都与指定流共轭。相应形式化定理是 `Wiener40.infinite_fixed_gap`。

## 2　一个固定频隙只占可数多个已选壳

对任意给定 $\delta$，若同一质量上有 $P_\delta(m)$ 和 $P_\tau(m)$，令 $U,V$ 为相应换框。由真实解的唯一性，$V^{-1}U$ 把 $\Phi_\delta$ 送到 $\Phi_\tau$。换框及其逆都能降到角环面，因为同一基角的两种提升在纤维上的映射相等，逆映射也相等。

固定基角零。令
$$
 z_\delta(t)=\big(e^{it\Omega},(e^{-i\delta t/2},e^{i\delta t/2})\big)
 \in\mathbb T^d\times\mathbb T^2 .
$$
这是对所有质量共用的一条紧空间轨道。在质量 $m$ 的自由壳选初值，先用两个相位转动其 Hadamard 通道，再作用 $V^{-1}U$ 并取第一通道。用转动之前经换框所得的第一通道作参考，施以上章的归一内积。于是存在连续复函数 $F$ 满足 $F(z_\delta(t))=e^{-i\tau t/2}$。

不同 $\tau$ 对应的两个观测量在某个时刻取相反的单位复数，故一致距离至少为 $2$。紧环面上的连续复函数空间有可数基，彼此不交的开单位球至多可数。这样得到的候选 $\tau$ 与 $m$ 无关。在 $\mathcal T$ 内每个 $\tau$ 至多决定一个 $m$，所以
$$
 \{m\in\mathcal T:P_\delta(m)\}\quad\text{至多可数。}
$$
这个证明不需要每个换框在同一条复带上解析，甚至没有假定换框线性。它也没有给 $\mathcal T$ 之外的质量计数。

## 3　怎样逼近每个保留标签

固定 $0<\gamma\le1$，取 $\tau\in I\cap S_\gamma$。任意小的 $r>0$，都能找到
$$
 y\in I\cap S_{\gamma/4096},\qquad
 0<|y-\tau|<r,\qquad y=1/2+2k\cdot\Omega .
$$
下面的算术构造包括两个端点，已在 `KAMWinding.winding_approx` 中形式化。

取 $q=(17-12\sqrt2)^n<\min(1/40,r/10)$，$\alpha=(\tau-1/2)/(4q)$。将 $\alpha$ 和 $\alpha/\sqrt2$ 各自向下取整。第二个整数记为 $b$，第一个整数在 $\tau\le3/4$ 时加 $4$，在 $\tau>3/4$ 时减 $1$，记为 $a$。设
$$
 y=1/2+2q(a+\sqrt2 b),\qquad
 y'=1/2+2q^{-1}(a-\sqrt2 b).
$$
两式代数共轭，$q$ 是 $\mathbb Z[\sqrt2]$ 的单位，故 $y$ 具有要求的整数绕行形式。取整误差保证 $y$ 在指定方向上移动，$0<|y-\tau|\le10q$ 且 $q|y'|\le14$。向区间中间选方向使 $y\in I$。

写 $L=1+|j|_1$。若 $10q L^6\le\gamma$，用原下界和三角不等式，得到 $|j\cdot\Omega\pm y|L^6\ge2\gamma$。否则半整数范数给
$$
 \frac14\le |j\cdot\Omega\pm y|\,
     |j_1-j_2\sqrt2\pm y'|,\qquad
 \gamma |j_1-j_2\sqrt2\pm y'|\le142 L^6.
$$
这也强于所需的 $3\gamma/4096$。两种情形的下界都与逼近精度无关。

## 4　同一扰动的质量聚点

定义
$$
 \mathcal W=\{m\in\mathcal T:P_{1/2}(m)\},\qquad
 \mathcal W'=\{m:\ \forall r>0,\ \exists n\in\mathcal W,\ 0<|n-m|<r\}.
$$
对任意可数集合 $D\subset\mathbb R$，写
$$
 \mathcal G_D
 =\{m\in\mathcal T\cap\mathcal W':\ \forall\delta\in D,\ \neg P_\delta(m)\}.
$$
**聚点定理。** 取[质量轴估计](label-measure.md)中的常数 $C,\eta$。对 $0<|\varepsilon|\le\eta$，
$$
 |J\setminus \mathcal G_D|^*\le C\sqrt{|\varepsilon|}.
$$
实际上，在上章的 $\gamma/4096$ 预算下，为 $\tau$ 及所有近似 $y$ 选质量。割线界给 $0<|m(y)-m(\tau)|\le2|y-\tau|$。前者能重标到 $1/2$，所以 $m(\tau)\in\mathcal W'$。第 2 节说明排除清单 $D$ 中的频隙至多再删去可数多个质量，外测度上界不变。

例如可取 $D=\mathbb Q+\sqrt2\,\mathbb Q$。保留的质量有自己的小变换频隙，且它与外频没有非零整数关系。同时每个这样的质量都是一列不同质量的极限，那一列都能实现 $1/2$。这里不对集合 $\mathcal G_D$ 作关于所有 $D$ 的交。每张清单各有自己的例外集，常数对清单统一。

形式化入口为 `tracked_fixed_countable`、`woundSet_countable`、`Wiener40.limit_measure`、`Wiener40.typical_mass` 与 `double40_typical_mass`。
