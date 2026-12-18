# Choosing a triangular order with at most three variables per equation

Jiming Zhang · English v04, Chinese v03

**Theorem 6 and the concluding paragraph (line 397).** For at most two variables per equation, the prescribed-order test given here takes **at most** \(K^{O(K)}\operatorname{poly}(H)\) time. This is an upper bound for this algorithm. No matching lower bound is claimed. On failure it returns the first offending step and \(K+1\) solutions with a common earlier prefix and distinct next values. Here \(K\) is the numerical budget and \(H\) is the input bit length. The paper leaves open whether this test can be done in \(\operatorname{poly}(H,K)\) time. Constructing a circuit for an order already promised to pass is a separate task.

**Orders and representations.** At each branch take the common complex zeros of its equations, then take the union over branches. Repeated roots are allowed, so equality of point sets alone does not imply equality of ideals. In the lower-bound extension with filters, use the retained points. Read from low to high and delete in reverse. In Theorem 4 each fill edge joins two vertices of the same original cycle. The successor bound holds for each fixed realized prefix. Restarting maximum cardinality search at a minimizing cycle vertex can change the rest of the order. It attains the optimum on the same inclusion-minimal completion and may leave an already optimal cost unchanged.

**Proof conventions.** In Lemma 11 fix a complete solution on the other side, including its local signs, as well as the independent component and the added signs. In Theorem 12 assign points and branch orders in advance. Each distinct actual answer at a decision-tree node has its own outgoing edge. In the appendix, for \(h(x)=Ax+b\), the output difference is \(A(x-y)\). For \(x\ne y\) this difference is uniform, while conditional on \(A\) the independent translation makes \(h(x)\) uniform. This gives pairwise independence.

## 中文说明

**定理 6 与结语第 397 行。** 每式至多含两个变元时，本文给出的指定序检验算法**至多需** \(K^{O(K)}\operatorname{poly}(H)\) 时间。这是本算法的上界，文中没有给出相应下界。若检验失败，算法返回首个超出预算的步骤和 \(K+1\) 个实际解，它们此前取值相同，在当前坐标上两两不同。\(K\) 为预算数值，\(H\) 为输入位长。本文未解决一般指定序检验能否在 \(\operatorname{poly}(H,K)\) 时间内完成。已承诺给定序通过检验时的电路构造另计。

**读序与表示。** 每支取支内各式的共同复零点集，再对各支取并。允许重根，只要求点集相等，不能据此推出理想相等。下界推广到允许过滤的情形时，按保留点计算。读序从低位到高位，图消元反向删除。定理 4 的每条填边的两端都在原图的同一个环上。后继数的界针对每个固定的可实现前缀。选择取值数最少的环点重新启动最大基数搜索时，后续次序可以改变。在同一按包含关系极小的弦补图上可达到最优值，原序若已最优，代价保持不变。

**证明中的约定。** 引理 11 固定另一侧的一个完整解，包括该侧局部符号，同时固定独立分量和新增符号。定理 12 预先分配各点并指定各支读序。单棵决策树的每个节点对每个不同的实际回答各设一条出边。附录中若 \(h(x)=Ax+b\)，则两输出之差为 \(A(x-y)\)。当 \(x\ne y\) 时，该差均匀分布。给定 \(A\) 后，独立平移仍使 \(h(x)\) 均匀分布，由此得到两两独立性。
