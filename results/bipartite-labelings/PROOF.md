# Proof

All graphs are finite and simple. $G$ is bipartite with sides $A$ and $B$, and has $q \ge 1$ edges.

- A **ρ-labeling** gives the vertices distinct labels from $0, 1, \dots, 2q$ so that the edge labels $|f(u)-f(v)|$ are $a_1, \dots, a_q$ with $a_i = i$ or $a_i = 2q+1-i$.
- An **odd-graceful labeling** uses distinct labels from $0, \dots, 2q-1$, and the edge labels are exactly $1, 3, \dots, 2q-1$.
- A **graceful labeling** uses distinct labels from $0, \dots, q$, and the edge labels are exactly $1, 2, \dots, q$.

**Graceful and odd-graceful labelings are ρ-labelings.** For graceful labelings take $a_i = i$. For odd-graceful ones take $a_i = i$ when $i$ is odd and $a_i = 2q+1-i$ when $i$ is even; the second number is odd and less than $2q$. So a graph without a ρ-labeling has none of the three.

## The counting bound

**Lemma.** Fix the sides $A$ and $B$, with $|A|+|B| = p$. At most $(2q+1)^{p} \cdot 2^{|A||B|-q}$ sets of $q$ edges between $A$ and $B$ give a graph with a ρ-labeling.

*Proof.* Fix a labeling $f$; there are at most $(2q+1)^p$ of them. Put a pair $(a,b)$ in class $i$ if $|f(a)-f(b)|$ is $i$ or $2q+1-i$, for $1 \le i \le q$. The classes are disjoint. If $f$ is a ρ-labeling of an edge set, that set contains exactly one pair from each class. So the number of edge sets that work for $f$ is at most $r_1 r_2 \cdots r_q$, where $r_i$ is the size of class $i$. Since $2r \le 2^r$ for every integer $r \ge 0$,

$$2^q \, r_1 r_2 \cdots r_q \le 2^{r_1 + \cdots + r_q} \le 2^{|A||B|}. \qquad \blacksquare$$

## A connected example with 98 vertices

Let $|A| = |B| = 49$. Pick one vertex on each side and include all $97$ edges at these two vertices, so the graph is connected. Of the other $48^2 = 2304$ pairs choose any $1152$. This gives $\binom{2304}{1152}$ edge sets with $q = 1249$ edges each. By the lemma at most $2499^{98} \cdot 2^{2401-1249} = 2499^{98} \cdot 2^{1152}$ of them have a ρ-labeling. But

$$\binom{2304}{1152} > \frac{4^{1152}}{1152} > 2^{2293} > 2^{1107} \cdot 2^{1152} > 2499^{98} \cdot 2^{1152}.$$

So some connected bipartite graph with $49+49$ vertices has no ρ-labeling. This is the statement checked in Lean. The argument shows that such a graph exists, and in fact that almost all of the graphs above are examples, but it does not single one out. $\blacksquare$

## Almost all bipartite graphs

**Theorem.** Among the bipartite graphs with $p$ vertices, counted up to isomorphism, the share that has a ρ-labeling tends to $0$ as $p \to \infty$. The same holds for graceful and odd-graceful labelings.

*Proof.* Write $M = p^2/4$.

*All graphs.* With fixed sides of sizes $\lfloor p/2 \rfloor$ and $\lceil p/2 \rceil$ there are at least $2^{M-1}$ edge sets. At most $p!$ of them are isomorphic to any given graph, so there are at least $2^{M-1}/p!$ graphs.

*Graphs with a ρ-labeling.* Every bipartite graph with $p$ vertices arises from sides of sizes $a$ and $p-a$ for some $0 \le a \le p$, with $a(p-a) \le M$ possible edges. Fix $a$.

- Edge sets with $q \ge M/4$ edges: by the lemma at most $(2M+1)^p \cdot 2^{M-q}$ of them, for each $q$, have a ρ-labeling. Summed over $q$ this is at most $(2M+1)^p \cdot 2^{3M/4+1}$.
- Edge sets with fewer than $M/4$ edges: there are at most $2^{H(1/4) M}$, where $H(1/4) < 0.812$ is the binary entropy.

So the share is at most

$$(p+1) \cdot p! \cdot 2 \cdot \left( (2M+1)^p \, 2^{1-M/4} + 2^{-0.188 M} \right).$$

The factors $p!$ and $(2M+1)^p$ are only $2^{O(p \log p)}$, while $M$ grows like $p^2$. The bound tends to $0$. $\blacksquare$

Isolated vertices play no role: the lemma never uses that the labels are distinct.

## A small graph that is not odd-graceful

Let $n \ge 3$ and let $S_n$ be $K_{n,n}$ minus a perfect matching, with vertices $a_1, \dots, a_n, b_1, \dots, b_n$ and $a_i b_j$ an edge when $i \ne j$. It is connected and has $q = n(n-1)$ edges. All edge labels of an odd-graceful labeling are odd, so one side gets the even labels. Replacing $f$ by $2q-1-f$ swaps the two parities, so we may assume that label $0$ is on side $a$. Permuting the indices $1, \dots, n$ does not change the graph. The number of odd-graceful labelings with $0$ on side $a$, up to these permutations, is:

| $n$ | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
| :-- | :-: | :-: | :-: | :-: | :-: | :-: | :-: |
| labelings | 20 | 154 | 282 | 342 | 40 | 72 | **0** |

So $S_9$, with 18 vertices and 72 edges, is not odd-graceful. This part is an exhaustive computer search, not a Lean proof. Two programs that share no code found the same seven numbers:

- [`crown.cpp`](scripts/crown.cpp) places the edge labels $2q-1, 2q-3, \dots$ one after another.
- [`crown_independent.c`](scripts/crown_independent.c) decides which vertex sits on labels $0$ and $2q-1$, then $1$ and $2q-2$, and so on inwards.
