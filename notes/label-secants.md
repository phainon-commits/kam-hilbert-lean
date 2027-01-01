# 改变频隙时，质量怎样移动

给定同一波形、同一外频、同一扰动。改变正规形的频隙，质量从 $m_1$ 移到 $m_2$。单点估计即使能把两个质量各自夹到任意小的区间，也无法在两个频隙极为接近时判断它们的先后。我们从两条真实轨道直接比较。

## 1　一条不经过参数微分的割线估计

取任意有限外频维数 $d$。设 $\tau_i$ 为未绕行的正规频隙，每个壳都满足 `Return41`，各自的带宽、算术常数、初始代价甚至正规化链可以不同。记
$$
 q_i=T_i e_i,\qquad T_i=\operatorname{toll}_{40}(\gamma_i,\gamma_{0,i},h_i/2).
$$
假设 $q_i\le 1/4096$，并且沿公共基轨道
$$
 p(t)=4\varepsilon f(t\Omega),\qquad |p(t)|\le1 .
$$
上述性质合为 `TrackedMass41`。令 $\Delta m=m_2-m_1$、$\Delta\tau=\tau_2-\tau_1$，则
$$
 \boxed{\quad |\Delta\tau-\sqrt2\,\Delta m|
      \le \tfrac14 |\Delta m| .\quad}
$$
故每个这样的标签至多有一个质量，每个这样的质量也至多有一个标签，顺序严格保持。两点相异时
$$
 \frac{1}{\sqrt2+1/4}\le
 \frac{\Delta m}{\Delta\tau}
 \le\frac{1}{\sqrt2-1/4}.
$$
因此两方向均为 Lipschitz。这个结论允许标签域有空隙，不要求沿连接两点的线段可约。这里的唯一性限于小变换的标签。整数绕行后，大变换可以把不同标签送到同一个指定频隙。

## 2　从希尔伯特空间降到两个复数

以下暂时省略下标 $i$。在正规坐标中选壳上一点 $x$，初相为零。记 Hadamard 变换为 $H$，在第一个通道取固定参考向量 $v=(Hx)_0$。平衡壳给出
$$
 \|v\|^2=m/2,\qquad \langle v,(Hx)_1\rangle=0.
$$
令 $Y(t)$ 为将正规轨道经极限变换送回原方程的状态。逆变换的位移级数按每轮三次旋转求和，得到
$$
 \|Y(t)-Y_{\rm free}(t)\|\le 24q\sqrt m \le \sqrt m/64
 \qquad(t\in\mathbb R).
$$
这里用的是逆变换作用在 $Y(t)$ 上恰好给出 $Y_{\rm free}(t)$。因而没有额外的初值偏差。

用对右边线性的内积定义
$$
 \binom{a(t)}{b(t)}
   =e^{i\tau t/2}\frac2m
     \binom{\langle v,(HY(t))_0\rangle}{\langle v,(HY(t))_1\rangle}.
$$
自由解的投影恒为 $(1,0)$。由 Cauchy–Schwarz 和 $\|H\|\le\sqrt2$ 得
$$
 |a(t)-1|\le 1/16,\qquad |b(t)|\le 1/16 .
$$
对实际解的投影求导。交换矩阵经 $H$ 后变成对角矩阵，原先的对角矩阵变成交换矩阵，于是
$$
 \binom{a}{b}'=\frac i2
 \begin{pmatrix}
 \tau-\sqrt2m & m p(t)\\
 m p(t)&\tau+\sqrt2m
 \end{pmatrix}\binom{a}{b}.
$$
两个坐标使用同一个参考向量。若改成各自投影回自己的初始向量，上面的交叉项将不再闭合。

## 3　重叠量的虚部不能单向漂走

恢复两条轨道的下标。令
$$
 S=\bar a_1 a_2+\bar b_1 b_2,\qquad
 E=2\sqrt2\,\Re(\bar b_1b_2)+p\,\Re(\bar a_1 b_2+\bar b_1a_2).
$$
两条方程共享同一个 $p$，直接相减给出
$$
 2(\Im S)'=(\Delta\tau-\sqrt2\,\Delta m)\Re S+\Delta m\,E.
$$
由上面的分量估计，$|S-1|\le1/4$，故 $\Re S\ge3/4$ 且 $|\Im S|\le 1/4$。又有 $|E|\le1/6$。若 $\Delta\tau-\sqrt2\,\Delta m>|\Delta m|/4$，则右侧有严格正的常数下界。对任意长时间区间用中值定理就与虚部有界矛盾。交换两条轨道即得另一侧。

`LabelProjection`、`LabelOrbits`、`LabelSecant` 和 `LabelSelection` 依次处理投影、真实方程、重叠量和质量次序。全过程没有对参数求导。
