# Rooted symmetric trees with four levels are 0-rotatable

## The problem

A **graceful labeling** of a tree with $q$ edges gives its vertices the labels $0,1,\dots,q$ so that the edge differences are exactly $1,2,\dots,q$. The **Graceful Tree Conjecture** (1967) says that every tree has one. It is open.

A tree is **0-rotatable** if *every* vertex can get label $0$ in some graceful labeling. This is stronger, and useful: a leaf can be attached to a vertex labeled $0$, and the tree stays graceful. Not all trees have this property. Van Bussel described a class of exceptions and conjectured that there are no others. That would imply the Graceful Tree Conjecture.

In a **rooted symmetric tree** $T(k_1,\dots,k_d)$ every vertex at distance $i-1$ from the root has $k_i$ children. These trees have been known to be graceful since 1976. Rofa ([arXiv:2312.16235](https://arxiv.org/abs/2312.16235)) proved that they are 0-rotatable for three levels (root, children, grandchildren), and for two families with four levels: spiders and banana trees. He conjectured it for all of them.

## The result

**Theorem 1.** Every rooted symmetric tree with four levels, $T(k_1,k_2,k_3)$, is 0-rotatable.

With five levels the conjecture fails. The smallest exception is $T(1,1,1,2)$, a path with four vertices and two leaves at its end.

**Theorem 2** (a case of van Bussel's theorem, here with a Lean proof). The broom $T(1,1,1,m)$ is 0-rotatable exactly when $m+3$ is divisible by $3$ or by $4$. Otherwise exactly one vertex cannot get $0$.

So this is progress for one family of trees. It does **not** prove the Graceful Tree Conjecture, or van Bussel's.

## What is checked, and how

| Part | Method | Status |
| :--- | :--- | :-: |
| Theorem 1, all $k_1,k_2,k_3\ge1$ | Lean 4: `fourLevel` in [`Main.lean`](../../SolvedConjectures/SymmetricTrees/Main.lean) | ✅ |
| Theorem 2, all $m\ge1$, every vertex | Lean 4: `broomVertex` and `broom` in [`Main.lean`](../../SolvedConjectures/SymmetricTrees/Main.lean) | ✅ |
| The explicit labelings, all $k_i\le12$ and some larger | Python: [`scripts/construct.py`](scripts/construct.py) | ✅ |
| Theorem 1 up to 17 vertices and Theorem 2 up to $m=13$, by exhaustive search that does not use the construction | Python: [`scripts/check_independent.py`](scripts/check_independent.py) | ✅ |
| No other exceptions among rooted symmetric trees with at most 20 vertices | Computer search: [`scripts/small_trees.py`](scripts/small_trees.py) | ✅ |

[`Statement.lean`](../../SolvedConjectures/SymmetricTrees/Statement.lean) holds the definitions and the exact claims, about Mathlib's `SimpleGraph`. `tree_isTree` checks that the graphs defined there are trees.

```sh
python3 results/symmetric-trees/scripts/construct.py 12
python3 results/symmetric-trees/scripts/check_independent.py 17 13
python3 results/symmetric-trees/scripts/small_trees.py 20      # needs a C++ compiler
```

The proof has not been refereed.

## The proof in brief

Label the root and two of its branches so that every edge joins a small label to a large one. This leaves a gap in the middle, and the other branches fill it. The filling is a known product construction (Stanton and Zarnke 1973; Koh, Rogers and Tan). New here are the explicit labelings of the two outer branches, one with $0$ at a grandchild of the root and one with $0$ at a leaf. The full proof is in [PROOF.md](PROOF.md).

## Earlier work

* Bermond and Sotteau (1976): rooted symmetric trees are graceful.
* F. Van Bussel, *0-centred and 0-ubiquitously graceful trees*, Discrete Math. 277 (2004) 193–218, and his [thesis](https://www.collectionscanada.ca/obj/s4/f2/dsk1/tape3/PQDD_0011/MQ53395.pdf) (Theorems 4.4 and 4.12): exactly which trees of diameter four are 0-rotatable. Brooms are among them, so Theorem 2 is not a new fact.
* The six-vertex broom was also noted as a counterexample to Rofa's general question in [lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents).
* Symmetric spiders of every leg length: [result 1](../symmetric-spiders/), and independently S. Levinstein ([Zenodo 24536097](https://doi.org/10.5281/zenodo.24536097)).

I found no earlier proof of Theorem 1 as of 24 December 2026.

## Still open

Rooted symmetric trees with five or more levels. The expected answer is that the brooms above are the only exceptions.
