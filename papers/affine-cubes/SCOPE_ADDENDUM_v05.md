# Triangular equations for affine cubes

Jiming Zhang · Scope clarifications for English version 5

## Main degree and the eight points in Sections 1 and 5

At step $j$, the polynomial $P_j$ is monic **in the current variable** $x_{\pi(j)}$, with $d_j=\deg_{x_{\pi(j)}}P_j$. Earlier variables enter its coefficients. The peak charges these main degrees. The total degree can be larger.

In the example following Lemma 5.1, “after $U$” means that the set of coordinates read so far is **exactly** $\{U\}$. The next coordinate under consideration is $X$. At $U=0$ there are three possible values of $X$. At $U=2$ its two possible values $\pm2\sqrt 2$ are conjugate over the prefix field $\mathbb Q$. They must have equal multiplicities, so a monic cubic over that field cannot have exactly this pair as its root set.

The order $U,Y,X$ illustrates why the whole prefix matters. At $U=0$, the four possible values of $Y$ are $\pm3\sqrt 2$ and $\pm7\sqrt 2$. Thus the second step already exceeds budget three. At the last step $X$ is determined by the prefix. When $U=\pm2$, one has $X=2(Y-3U)/5$. When $U=0$, one has $X=0$ for $|Y|=3\sqrt 2$ and $X=4Y/7$ for $|Y|=7\sqrt 2$. The width of this last step is one. Thus knowing that $U$ precedes $X$ alone does not determine whether the step reading $X$ passes the local test.

## Counting and promise conventions

- In Section 8.1, the count of incidences with pivot rows and path edges concerns the enlarged matrix $H$. An original position in $F$ has its own supplementary row in place of a pivot row. Each replacement has a supplementary row as well. One edge uses three rows, two of which involve a given endpoint. These incidences preserve the constant bounds on support sizes.
- In Lemma 8.2 the lower bound applies to the first group coordinate in the entire order. If exactly one graph is three-colorable, choosing that side first among the groups can give peak exactly $2^L$. Only the strict bound $W(\pi)<2^L$ rules out that choice on the basis of this threshold.
- In the deterministic pruning step of Appendix A, discard invalid permutations before decoding, even off the promise. If at least $m$ valid permutations remain, keep the first $m-1$. Otherwise keep all of them. On promised instances of sufficiently large size the length bound already makes truncation unnecessary.
