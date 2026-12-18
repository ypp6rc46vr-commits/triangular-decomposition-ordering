# Fill budgets and the size of triangular and lexicographic representations

Jiming Zhang · English v06, Chinese v05

## Reading Lemma 3

**Fix the reading order first.** For a prefix of σ = (w₁,…,wₙ) with M distinct positive next values, every Gröbner basis of the point ideal **for the corresponding pure lexicographic order wₙ > ⋯ > w₁** contains a polynomial with at least M + 1 terms. This is the convention of Section 1 and applies to the last sentence of Lemma 3 (English p. 5, Chinese p. 4). The proof uses a leading monomial that is a pure power of the current variable. All other variables in that polynomial belong to the fixed prefix, so specialization preserves the leading coefficient.

Changing the order can change the bound. In the unshifted system U with L = 4, reading one terminal coordinate first gives 16 positive values. If instead both paths are read from their free ends towards their terminals, with the join last, the input equations form a Gröbner basis with at most ten terms per equation. Their leading monomials are squares of distinct variables. Thus the 17-term lower bound from the first order cannot be transferred to the second.

Theorem 1 minimizes each cost separately. The same order achieves the exact degree peak and the stated upper bounds on term counts. Theorem 10 classifies individual zero-fill orders for U. Costs refer to expanded polynomials in the specified coordinates. They give no solver runtime guarantee.

In Section 1, [Cifuentes and Parrilo, Example 1.1](https://arxiv.org/pdf/1411.1745v2#page=2) uses integer subset weights and an integer target. We remove the target equation and choose increments 0 or 2⁻ʲ to obtain a rational partial-sum model for our comparison.

## 引理 3 的适用范围

**先固定读序。** 若 σ = (w₁,…,wₙ) 的某个实际前缀有 M 个互异的正后继值，则点理想在**该读序对应的纯字典序 wₙ > ⋯ > w₁ 下**的每一组 Gröbner 基中，都有一个至少含 M + 1 项的多项式。引理 3 末句沿用第 1 节的约定，见英文第 5 页、中文第 4 页。证明中所取多项式的首单项式是当前变元的纯幂，其余变元都在已固定的前缀内，因此代入前缀后首项系数保持不变。

改变读序后须重新确定纤维。以 L = 4 的未平移系统 U 为例，先读一条路径的末端坐标，有 16 个正值。若改为从两条路径的自由端依次读向末端，最后读连接点，则各输入方程的首单项式是不同变元的平方，输入方程本身构成 Gröbner 基，每式至多十项。因此前一读序给出的 17 项下界不能移用于后一读序。

定理 1 分别优化各项代价。同一个序达到精确最小次数峰值以及文中各项数上界。定理 10 只对 U 的零填边序逐序分类。计费对象为指定坐标下的展开多项式，结论不保证求解器的运行时间。

第 1 节引用的 [Cifuentes 与 Parrilo 例 1.1](https://arxiv.org/pdf/1411.1745v2#page=2) 采用整数权重和整数目标值。本文在比较时去掉目标方程，另取 0 或 2⁻ʲ 为增量，得到有理部分和模型。
