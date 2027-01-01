# 无穷维 KAM 的两个初值问题

**能在原方程里找出哪些初态，让它们一直留在一张不变环面上？**

把运动写成角变量的匀速平移，可以得到很多永远存在的轨道。还需要把这些轨道放回原始坐标，才能知道它们经过哪些初态。这份八页选读以两个模型说明这一步。

在第一个模型中，双频外场作用于两列等范、正交的复振幅。扰动强度取 $0.30$，指定相对频隙为 $1/2$。一条解析曲线给出两个质量，约为 $0.286151$ 和 $0.269746$。每种质量都对应一整组初态。把允许的周期换元范围扩大，精确命中同一频隙的质量在两点附近可数而稠密。

在第二个模型中，整条平方谱振子链的动力学已经固定。任意给定各位置的初相，再按第 4 页指定的尺度独立均匀地抽取作用量。对每个充分小的非零耦合 $\varepsilon$，初态落在所构造的全维不变环面上的概率至少为 $1-C\sqrt{|\varepsilon|}$。沿一条坐标线估计坏区间的长度，是从频率参数回到真实抽样的关键。

## 按问题阅读

| 短稿 | 读完可以解释什么 | 对应的原文 |
|---|---|---|
| 1–3 页 | 一张图上有两个交点，为什么还能有无穷多个解 | [折点与区间](../notes/critical.md) · [绕行与调节质量](../notes/winding-fold.md) |
| 4–6 页 | 为什么要同时看小除数的分子和分母 | [平方谱定理](../notes/pure-theorem.md) · [共振区间](../notes/pure-count.md) · [原坐标切片](../notes/pure-physical.md) |
| 7 页 | 两条轨道逐渐错开时，怎样理解长时稳定 | [时间下界](../notes/fast-theorem.md) · [解流的变分](../notes/linear-theorem.md) |
| 8 页 | 区间证书和 Lean 各自核对了什么 | [折点数值](../geometry/reference/geometry-160.json) · [双质量命题的假设](../src/FoldQuantitative.lean) · [轨道极限的假设](../src/ClosedOrbit.lean) |

此稿是[第 41 版合订稿](https://github.com/phainon-commits/kam-hilbert-lean/actions/runs/53091364975)的导读，保留两段可独立复核的推导。无穷链的完整论证见原章。第 64 轮的受迫转子另属有限角模型。

[排版源稿](brief.tex)中的图 1 来自原有曲线数据。[短稿检查](https://github.com/phainon-commits/kam-hilbert-lean/actions?query=branch%3Areading-v41)生成带图的独立 TeX、PDF 和逐页预览。页码采用原书校验记录中的[章节起始页](long-inspection.json)。

