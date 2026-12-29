# 固定频隙质量曲线的局部唯一性与 Hilbert 环面

固定 $\Omega=(1,\sqrt2)$、$L=\partial_\Omega$、$\delta=1/2$、$f=\cos\theta_1\cos\theta_2$。三轴按 $D,R,I$ 排序，记 $e=e_D$、$G=\sqrt2 f e_R$、$A(v)=iv\cdot S/2$。矩阵为 $S_D=\sigma_x$、$S_R=\sigma_z$、$S_I=-\sigma_y$，所以 $[A(v),A(w)]=-A(v\times w)$。令 $A_0=A(-\delta e)$、$\alpha=11/14$。

使用[固定质量参数的后验结论](fold.md)。它给出 $|u|<U$ 上的解析奇函数 $a$ 与角解析换框 $V$，实角、实参数时 $V\in SU(2)$，并且

$$
 LV=(A_0+A(\kappa e+aG))V-VA_0,\qquad
 \kappa(u)=\alpha u^2,\qquad a'(0)=1,\qquad V(0)=\mathbf1.
$$

这里 $U=41/100$，满足 $2\alpha U^2<1$。物理扰动与质量为

$$
 d(u)=1-2\alpha u^2,\qquad x=X(u)=a(u)/d(u),\qquad
 m(u)=(1/2-\alpha u^2)/\sqrt2 .
$$

证书还给出 $g_a(u)=\langle (\operatorname{Ad}_{V(u)^{-1}}G)_D\rangle$ 除以 $u$ 后的逆，满足 $\|(g_a/u)^{-1}\|_U\le U/(g_0-z)$。这里的伴随作用由 $A(\operatorname{Ad}_{V^{-1}}Y)=V^{-1}A(Y)V$ 定义，尖括号为角平均。

## 1　两个精确框架的有限差分

取目标 $A_0$ 相同的两个精确解 $V_j,\kappa_j,a_j$。令 $H=V_1^{-1}V_2$ 和 $\ell(Z)=-i\operatorname{tr}(S_D Z)$。则

$$
\begin{aligned}
 LH&=[A_0,H]+
 V_1^{-1}A\big((\kappa_2-\kappa_1)e+(a_2-a_1)G\big)V_2,\\
 0&=(\kappa_2-\kappa_1)b_e+(a_2-a_1)b_a,\qquad
 b_Y=\big\langle \ell(V_1^{-1}A(Y)V_2)\big\rangle .
\end{aligned}
$$

第二式由 $\ell([A_0,H])=0$ 和 $\langle LH\rangle=0$ 得到。若 $V_1=V_2=V$，则 $b_Y=\langle(\operatorname{Ad}_{V^{-1}}Y)_D\rangle$，因为 $\ell(A(v))=v_D$。这给出有限扰动意义的唯一性判据。对实角上的酉 $V_1$，还有显式误差

$$
\left|b_Y-\left\langle(\operatorname{Ad}_{V_1^{-1}}Y)_D\right\rangle\right|
 \le \sup_\theta |Y(\theta)|\,\sup_\theta\|V_1^{-1}V_2-\mathbf1\|_{\rm op}
$$

对实向量 $Y$ 成立。它用 $|\ell(Z)|\le2\|Z\|_{\rm op}$ 和 $\|A(Y)\|_{\rm op}=|Y|/2$。复参数下，围绕各固定可逆参考框架使用矩阵范数连续性即可。

若 $\kappa_2=\kappa_1$ 且 $a_2=a_1$，则 $LH=[A_0,H]$。$\operatorname{ad}_{A_0}$ 的本征值为 $0,0,i\delta,-i\delta$。每个非零 Fourier 模的 $k\cdot\Omega$ 避开 $0,\pm\delta$，零模横向分量也为零，故 $H$ 为与 $S_D$ 交换的常角矩阵。实角的 $SU(2)$ 框架之间只差 $e^{itS_D}$。选定其相位即可得到唯一框架。例如相对参考框架的标量与轴向平均分别要求为正实数和零。它在 $H$ 靠近恒等时确实消去该常相位。

现取 $0<|u_0|<U$。附近 $\kappa\mapsto u$ 是单值解析坐标。给定任何附近的解 $(\kappa_2,a_2,V_2)$，先在已证曲线上取同一 $\kappa_1=\kappa_2$ 的 $u$，然后比较两框架。参考值满足

$$
 |g_a(u)|\ge |u|(g_0-z)/U>0.
$$

当框架在实角一致范数上足够近，或在复参数情形下取对应的可逆框架邻域，$b_a\ne0$。有限差分迫使 $a_2=a_1$，继而框架仅差常角轴相位。这是任意同频角解析解在该邻域内的分类，竞争解无需具有参数奇偶性或由某个 Newton 迭代得到。结论在简单折点仍成立，因为此处用的是质量坐标的逆与 $g_a$。

在 $u=0$ 附近可使用 $a$ 作局部参数。由 $a'(0)=1$ 得到解析 $u(a)$，而 $g_e(0)=1$，其中 $g_e=\langle(\operatorname{Ad}_{V^{-1}}e)_D\rangle$。对两解取相同 $a$，以 $b_e\ne0$ 得到同样的唯一性。若采用物理 $x$ 作局部坐标，沿同一个 $x$ 的参数差方向是 $Q_{\rm phys}=e-2xG$。微分参考方程并取轴向均值得

$$
 \kappa' g_e+a' g_a=0,\qquad
 g_{\rm phys}:=\langle(\operatorname{Ad}_{V^{-1}}Q_{\rm phys})_D\rangle
 =-\frac{d}{2\alpha}\frac{g_a}{u}X' .
$$

在 $X'\ne0$ 处得到固定物理 $x$ 的局部唯一性。在简单折点附近，上述分类与实曲线的一维折点局部模型合用，给出局部恰有两支、合并一支、或无解，对应 $x$ 在最大值之下、等于、或在其上。所取框架邻域是这一断言的前提。若允许任意远的框架，$x=0$ 已提供边界例子。对任意 $k\in\mathbb Z^2$ 取 $V=e^{i(k\cdot\theta)S_D}$、$\kappa=2k\cdot\Omega$，即可对应同一 $A_0$，且可选非零 $\kappa\to0$ 令质量为正。这些绕行框架离恒等有固定距离。

## 2　与 v40 原定理的精确接合

原源文件 Double40 中的波形是 $[\cos(\theta_1+\theta_2)+\cos(\theta_1-\theta_2)]/2=f$。Original40 的质量选择及 Mass40 的扰动方向给出 $\mu=1/(2\sqrt2)$、$m=\mu(1-\kappa/\delta)$。由源系数 $4m x f$ 和未扰动轴系数 $-\sqrt2m$，原相对通道算子正好为

$$
 A_0+A\big(\kappa e+x(1-2\kappa)G\big).
$$

固定足够窄而正的角带。v40 三轴乘积在该带的有界闭包上一致收敛，轴角和是 $O(|x|)$。因为各轴第 $n$ 项幅度被初始四倍能量的 Wiener 代价乘可和序列所界，而代价与 $|x|$ 成正比。每个有限步的真实物理壳系数满足矩阵变换

$$
 K_{\rm new}=T^{-1}KT+2iT^{-1}LT,\qquad
 K=-\sqrt2m\,S_D+4mx f\,S_R
$$

作为起点。原真实尾预算使最终系数趋向 $-\delta S_D$，在稍窄带用 Cauchy 估计传递导数。故任一有这些 v40 预算的极限矩阵 $V_{40}$ 解同一个共轭方程，且 $V_{40}-\mathbf1=O(|x|)$、$\kappa_{40}=O(x^2)$。另一方面，$X'(0)=1$ 给本稿分支的同一 $x$ 上的解析解，从而也有 $V-\mathbf1=O(|x|)$。以第一节的有限差分比较两解，在 $x=0$ 时参考响应 $g_{\rm phys}=1$，因此对全部充分小的实 $x$ 有

$$
 \kappa_{40}(x)=\alpha\,X^{-1}(x)^2,\qquad
 m_{40}(x)=\frac1{2\sqrt2}-\frac{11}{14\sqrt2}x^2+O(x^4).
$$

两个精确框架仅差常角右轴相位。以近恒等框架的轴均值选定该相位后相同，整个论证无需先假定 v40 的见证对 $x$ 连续或可微。这也严格传递一阶导数。若解析框架写成 $\mathbf1+xA(g_1)+O(x^2)$，则

$$
 Lg_1-\delta e\times g_1=G,\qquad
 \widehat{(g_1)_R}(k)=\frac{i(k\cdot\Omega)\widehat G_R(k)}{\delta^2-(k\cdot\Omega)^2},\qquad
 \widehat{(g_1)_I}(k)=\frac{\delta\widehat G_R(k)}{\delta^2-(k\cdot\Omega)^2},\qquad
 (g_1)_D=0.
$$

在 v40 第一组三轴旋转中，初始轴项及首反项为零。其横向同调逆给出同一 $g_1$。指数乘积的一阶项是各轴生成元的和。直接复算二次均值，用 $\widehat G_R=\sqrt2/4$ 对四个角模得到

$$
 \alpha=\frac1{16}
 \left(\frac1{1/4-(1+\sqrt2)^2}+\frac1{1/4-(1-\sqrt2)^2}\right)=\frac{11}{14}.
$$

在原质量坐标上，一阶质量导数为零，二阶变化有系数 $-11/(14\sqrt2)$。

## 3　两种选定质量上的原 Hamilton 流与环面

令内积对第二变量线性。在 v40 的平衡壳 $M=m,\ D=R=I=0$ 上，四倍壳能量代表为 $-\sqrt2 MD+(2+\sqrt2)D^2/2+4x f MR$。原 Hamilton 量中要除以四。独立的质量势为

$$
 W(M)=\left(\frac{6+\sqrt2}{8}+\frac r4\right)M^2,\qquad
 c(m)=2W'(m)=m\left(\frac{6+\sqrt2}{2}+r\right).
$$

它对状态贡献 $ic(m)$。通道相对常系数 $A_0$ 在 $S_D$ 的 $\sigma=\pm1$ 本征方向贡献 $-i\sigma\delta/2$。因此同频是指约化后的相对频隙，两种质量的绝对相位还需各自加入 $c(m)$。

设公共生成元在原变量中为 $i\Lambda(\theta)$，其中 $\Lambda(\theta)$ 自伴。若有周期、算子范数解析且酉的公共 Floquet 框架 $W_{\!F}(\theta)$，在固定共同域上满足 $LW_{\!F}=i\Lambda(\theta)W_{\!F}-W_{\!F}i\Lambda_F$，并将常生成元域双向送到原域，则对一切实时间应用两个可交换的框架。原状态由

$$
 x_{\rm H}(t)=W_{\!F}(\theta_t)^{\oplus2}V(\theta_t)
 e^{it(\Lambda_F^{\oplus2}+c(m)\mathbf1-\delta S_D/2)}z_0
$$

给出。对于强初值在共同域上逐项求导。对任意壳上的 Hilbert 初值，取同壳强初值逼近，两酉因子使状态在紧时间区间一致收敛，给出温和流。静态公共项可取 $W_{\!F}=\mathbf1$。当公共能量为 $\sum_j\langle x_{{\rm H},j},\Lambda(\theta)x_{{\rm H},j}\rangle/2$，外角作用量的精确提升为

$$
 A_{{\rm ext},l}=\bar A_l+
 \frac12\operatorname{Im}\sum_{j=0}^1
 \langle z_j,W_{\!F}^*\partial_l W_{\!F} z_j\rangle .
$$

这是代入 $\lambda=A_{\rm ext}\,d\theta-\operatorname{Im}\langle x_{\rm H},dx_{\rm H}\rangle/2$ 的结果。$V^*\partial_lV$ 的通道贡献因为壳 Gram 矩阵为 $(m/2)\mathbf1$ 且该矩阵无迹而消失。公共项的作用量公式在一般情形可依赖模态相位。要把公式识别为原经典作用量方程，另假设公共能量具有所需的角导数与共同域正则性。一个充分条件是 $\Lambda(\theta)$ 与固定自伴算子只差算子范数 $C^1$ 的有界自伴扰动，并有上述共同域 Floquet 恒等式。此时强解的公式由拉回能量恒等式推出，作用量积分再由有界连续的 $\partial_l\Lambda$ 传到温和解。若只假设公共传播子存在而无 Floquet 条件，写出通道精确解仍然可行，Hilbert 紧环面需要另给公共空间谱或周期传播结构。

若 $\Lambda_F e_j=\lambda_j e_j$，取互不相交的非空有限或可数支撑 $J_\pm$。在两个 $S_D$ 本征通道放入 $z_\sigma=\sum_{j\in J_\sigma}r_{\sigma j}e^{i\phi_{\sigma j}}e_j$，其中 $r_{\sigma j}>0$、各行平方和 $m/2$。公共酉框架和通道框架保持平衡壳。把此状态及上式作用量同 $\theta$ 一起映回，得到紧不变环面。由状态逆转两框架并投影到各 $e_j$ 可读出独立相位，Hilbert 尾和在全部相位上一致趋零，所以可数情形仍为积拓扑嵌入。有限支撑给出实解析浸入，微分单射由外角和正振幅读出，故为解析嵌入。通过精确辛提升，有限支撑上的一形式拉回为 $\bar A\,d\theta-\frac12\sum_{\sigma,j}r_{\sigma j}^2d\phi_{\sigma j}$，所以各向同性。强域充要的模态条件为 $\sum_{\sigma,j}\lambda_j^2r_{\sigma j}^2<\infty$。

相位速度为 $\nu_{\sigma j}=\lambda_j+c(m)-\sigma\delta/2$。稠密性等价于 $(\Omega,\nu)$ 没有有限支撑的整数关系。必要性由恒定特征标推出，充分性对每个有限相位投影逐 Fourier 模作时间平均，再访问全部开柱集。例如 $\lambda_j=0$ 且两支各取一个模态时，$\Omega_1+2\nu_+-2\nu_-=0$。也可让同一个无界静态公共算子在两种选定质量上同时产生稠密的可数相位环面。固定每个模态所属的通道，依次从 $[j^2,j^2+1]$ 选 $\lambda_j$。对最大模态为 $j$ 的关系，每个质量、每组整数至多排除一个候选值，故只需避开可数集。取 $r_{\sigma j}$ 与 $2^{-j}/(1+|\lambda_j|)$ 成比例再分别归一化，即同时满足强域条件。两环面由各自的物理质量区分。
