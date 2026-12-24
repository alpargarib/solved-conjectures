# Excedances of graph-supported permutations

## The question

Number the vertices of a graph. Look at all ways to move every vertex to itself or to a neighbour so that no two land on the same place, and count the moves that go up (*excedances*). Does the count depend on the numbering?

Yaqubi and Mirzavaziri ([arXiv:2612.39302](https://arxiv.org/abs/2612.39302), 23 December 2026) collected these counts in a polynomial $E_{G,<}(x,y,t)$ and proved that it never depends on the numbering exactly when every block of the graph is complete. For a fixed real value $t_0$ they proved the same, except when $t_0$ is a zero of one of the Eulerian polynomials $A_1,A_2,\dots$

In Section 8 they ask whether these exceptions are needed: does the same answer hold at the zeros other than $-1$? Their example is $t_0=-2+\sqrt3$, a zero of $A_3$.

This is an open question from a new paper, not a famous conjecture.

## The result

**Theorem.** Yes, and for all complex numbers: for every $t_0\in\mathbb C\setminus\lbrace0,1,-1\rbrace$, the polynomial $E_{G,<}(x,1,t_0)$ is the same for all orders if and only if every block of $G$ is complete.

With the paper's result for $t_0=-1$ (blocks complete or odd cycles), this settles every value of $t_0$. The same holds with $y$ free instead of $x$, which gives a statement about Hermitian adjacency matrices, see [PROOF.md](PROOF.md).

**Idea.** The paper averages over all orders, and this is where the Eulerian polynomials come from. Instead, order the vertices by their distance from one chosen vertex. Then all shortest cycles contribute the same amount, and two such orders already force $t_0^2=1$.

The first two steps of the proof are taken from the paper. New here is the choice of the order.

## What is checked, and how

| Part | Method | Status |
| :--- | :--- | :-: |
| Order-independent at $t_0\in\mathbb C\setminus\lbrace0,1,-1\rbrace$ ⟹ every block complete ($x$ free) | Lean 4: [`Main.lean`](../../SolvedConjectures/GraphExcedances/Main.lean) | ✅ |
| The converse | Proposition 3.2 of the paper, not in Lean | |
| Version with $y$ free, matrix corollary | Written proof: [PROOF.md](PROOF.md), not in Lean | ✅ |
| All 994 connected graphs with 3 to 7 vertices, exact arithmetic, all complex $t_0$ at once | [`scripts/check_small_graphs.py`](scripts/check_small_graphs.py) | ✅ |

The proof has not been refereed. I found no earlier answer to the question as of 24 December 2026.

[`Statement.lean`](../../SolvedConjectures/GraphExcedances/Statement.lean) holds the definitions and the exact claim. "Every block is complete" is stated there as: any two distinct vertices on a common cycle are adjacent.

```sh
for n in 3 4 5 6 7; do python3 results/graph-excedances/scripts/check_small_graphs.py $n; done   # needs nauty's geng
```
