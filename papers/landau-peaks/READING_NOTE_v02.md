# Peak degrees of rational triangular chains and Landau’s function
**有理系数三角链的次数峰值与朗道函数**

Jiming Zhang · Reading notes for the English and Chinese editions, v02 · 中英文第二版阅读补注

## Feasible degrees and multiplicities · 可行次数与重数

**Lemma 2, p. 3.** A common multiple of the fiber sizes $h_u$ means a **positive** common multiple $D$. At prefix $u$, give each of the $h_u$ distinct roots multiplicity $D/h_u$. The multiplicity is uniform within a fiber and may vary between fibers. This construction gives a sufficient condition for feasibility. Equation (4) is the exact criterion.

**引理 2，第 3 页。** 各纤维大小 $h_u$ 的公倍数指**正公倍数** $D$。在前缀 $u$ 处，给每个不同的根赋予重数 $D/h_u$。同一纤维内重数相等，不同纤维可以不同。这是充分条件，完整判据见式 (4)。

**Proposition 6, p. 6.** In the first example, reading $X$ first leaves one transitive orbit of size $i$ at each $X=i$, for $2\le i\le m$. The second degree must be divisible by every $i$. Its possible values are exactly the positive multiples of $L_m$. At the minimum $L_m$, each root over $i$ has multiplicity $L_m/i$. For instance, when $m=4$ the three multiplicities are $6,4,3$. In the second example, when $Y$ is read first, the values $0,\ldots,m-1$ and $-1$ are values of $Y$. The children are values of $X$.

**命题 6，第 6 页。** 第一例先读 $X$。在每个 $X=i$ 处，后继构成大小为 $i$ 的单个轨道，其中 $2\le i\le m$。第二步的次数须被每个 $i$ 整除，可行值恰为 $L_m$ 的全部正倍数。取最小值 $L_m$ 时，前缀 $i$ 下每个根的重数为 $L_m/i$。例如 $m=4$ 时，三个纤维内的重数依次为 $6,4,3$。第二例先读 $Y$ 时，$0,\ldots,m-1$ 和 $-1$ 都是 $Y$ 的取值，后继是 $X$ 的取值。

## The one-coordinate guarantee · 移动一个坐标的保证

**Theorem 1 and Lemma 4.** The bound in (1) uses $s\ge2$ and $r=\lfloor s/2\rfloor$. When $s=1$, Galois invariance makes the unique point rational, so a linear chain in any order has peak one. No value of $r$ is needed. For $s\ge2$, moving any highest-scoring coordinate to the front while preserving the relative order of the others guarantees the upper bound in (1). Equality in (2) concerns the worst case after optimizing the order for each input.

At each later step, choose $x\in O$ in each full orbit $O$. Let $e_O$ count the distinct values in the orbit of $x_j$ under the stabilizer of $x_A$. The list in the abstract retains only entries $e_O>1$. A full orbit may witness divisibility at several prefixes and still contributes at most one entry per step. The score (3) uses the full sizes $|O|$.

**定理 1 与引理 4。** 式 (1) 对 $s\ge2$ 定义 $r=\lfloor s/2\rfloor$。当 $s=1$ 时，伽罗瓦不变性保证唯一的点是有理点，每种读序下均可用一次方程链达到峰值一，无须引入 $r$。当 $s\ge2$ 时，把任一得分最高的坐标移到首位，其余坐标保持相对顺序，即可保证峰值不超过式 (1) 的上界。式 (2) 的等式针对逐个输入优化读序后再取的最坏值。

摘要中的列表在每个后续步骤分别计算。对每个完整轨道 $O$ 取一点 $x\in O$，以固定前缀 $x_A$ 的稳定子作用于 $x_j$，其轨道中不同后继值的个数为 $e_O$。只保留 $e_O>1$ 的项。即使同一个完整轨道为多个前缀提供整除见证，在该步也至多计一次。式 (3) 的评分用的是完整轨道的大小 $|O|$。

**Numerical bounds.** Lemma 3 controls the cost of filling gaps polynomially in $s$. After division by $b_u$, the bound $(a-1)M$ is on the total value of the residue representative. Before division the corresponding threshold is $b_u(a-1)M\le s^2$. In the binomial argument $0\le k\le h-1$, and the powers $p^a$ have integer exponents $a\ge1$.

**数值界。** 引理 3 对补齐次数空缺所需的代价给出了关于 $s$ 的多项式控制。除以 $b_u$ 后，$(a-1)M$ 限制的是余类代表元的总值。还原后相应的阈值为 $b_u(a-1)M\le s^2$。二项式系数的下标满足 $0\le k\le h-1$，素数幂 $p^a$ 的指数为整数 $a\ge1$。

## Reading orders and labels · 读序与标签

**Proposition 7, pp. 7–8.** After a nonempty prefix has identified the orbit $O$, the next coordinate gives $c_O$ children exactly when it separates $O$ and no earlier coordinate did. Once the point is known, each later coordinate has one child. In the polynomial example the label $t=a_j$ distinguishes the orbits directly. The distance bound from $10a_j$ applies to $x_1,\ldots,x_{n-1}$ only. Distinct centers are at least ten apart, so the radius-two disks are disjoint.

**命题 7，第 7–8 页。** 非空前缀已确定轨道 $O$ 后，下一坐标给出 $c_O$ 个后继，当且仅当它分离 $O$ 且此前未读到分离该轨道的坐标。一旦点已确定，以后每步只有一个后继。在多项式例子中，标签 $t=a_j$ 本身就能区分轨道。距 $10a_j$ 至多二的界只用于 $x_1,\ldots,x_{n-1}$。不同中心至少相距十，因而半径为二的圆盘互不相交。

**Scope.** Given the child orbit sizes for every prefix and choice of next coordinate, one can enumerate the orders and apply (4). The question in the last section concerns a structural rule for efficient optimal ordering when orbit projections partly overlap. Proposition 7 assumes disjointness in every coordinate. Its time bound concerns the order alone.

**范围。** 给定每个前缀及每种下一坐标选择所对应的后继轨道大小，可以枚举全部读序并使用式 (4)。末节提出的问题是，当轨道投影部分重叠时，能否利用结构高效求得最优读序。命题 7 要求在每个坐标上不同轨道的值集互不相交。其时间界只适用于求取读序。

## Sources and verification · 出处与核验

* In the score calculation one may work in a common finite Galois extension containing the original field and all roots of $P$. Restriction onto the original Galois group is surjective, so the full point orbits do not change. The Chinese edition spells out this step.
* 计算得分时可取同时包含原扩张和 $P$ 全部根的有限伽罗瓦扩张。限制到原伽罗瓦群的映射满射，所以完整点轨道不变。中译本明写了这一步。

* In [3], M. Chowdhury in the author version is M. F. I. Chowdhury in the journal record. [Reference 6, Proposition 1](https://github.com/ypp6rc46vr-commits/triangular-decomposition-ordering/blob/879f7843b4b08ec26417793929c6997f9480aed1/papers/reachability/en/main.tex) treats the width formula over a field containing the coordinates. [Reference 7, Lemma 5.1](https://github.com/ypp6rc46vr-commits/triangular-decomposition-ordering/blob/22aec2bff751a7fb78a4184186c84ad121e6e083/papers/affine-cubes/en/main.tex) gives the multiplicity criterion used here over the rationals.
* 文献 [3] 作者稿中的 M. Chowdhury 在期刊题录中署名 M. F. I. Chowdhury。文献 [6] 命题 1 的宽度公式以系数域包含点坐标为前提。本文在有理数域上采用的重数判据见文献 [7] 引理 5.1。

* The local Lean check of the half bound assumes the partition bound, the score comparison, positive orbit sizes, the per-orbit inequalities and a divisibility witness for each prefix. Deriving these data from the Galois action and constructing the rational chain remain paper proofs.
* 半数界的局部 Lean 核验以分拆上界、评分比较、轨道大小为正、逐轨道不等式及每个前缀的整除见证为前提。从伽罗瓦作用导出这些数据以及构造有理系数三角链的论证仍为纸面证明。
