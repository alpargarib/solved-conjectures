# Three conjectures on labelings of bipartite graphs are false

A labeling gives every vertex a different number, and every edge gets the difference of its two ends. For a graph with $q$ edges:

- **graceful:** vertex labels from $0$ to $q$, edge labels exactly $1, 2, \dots, q$;
- **odd-graceful:** vertex labels from $0$ to $2q-1$, edge labels exactly $1, 3, \dots, 2q-1$;
- **ρ-labeling** (Rosa, 1967): vertex labels from $0$ to $2q$, and for each $i \le q$ one edge label equal to $i$ or $2q+1-i$. It exists exactly when $K_{2q+1}$ splits cyclically into copies of the graph.

## The conjectures

| Conjecture | Source | Answer |
| :--- | :--- | :--- |
| Every bipartite graph is odd-graceful. | Barrientos, 2009, quoted by [Neela and Selvaraj](https://combinatorialpress.com/jcmcc-articles/volume-097/conjecture-on-odd-graceful-graphs/) and in [Gallian's survey](https://www.combinatorics.org/ojs/index.php/eljc/article/view/DS6) | **False** |
| Every bipartite graph has a ρ-labeling (also in stronger forms, called ρ⁺ and ρ⁺⁺). | El-Zanati and Vanden Eynden, quoted in Gallian's survey and in [Australas. J. Combin. 56 (2013)](https://ajc.maths.uq.edu.au/pdf/56/ajc_v56_p201.pdf) | **False** |
| Almost all bipartite graphs are graceful. | Gangopadhyay and Rao Hebbare, 1980, quoted as Conjecture B in [arXiv:2006.03809](https://arxiv.org/abs/2006.03809) and as Conjecture 3.22 in [arXiv:2006.03801](https://arxiv.org/abs/2006.03801) | **False**: almost all are *not* graceful |

## Results

1. Some connected bipartite graph with $49+49$ vertices and $1249$ edges has no ρ-labeling, no odd-graceful labeling and no graceful labeling. *(Lean)*
2. Among bipartite graphs with $p$ vertices, the share with any of these three labelings tends to $0$ as $p$ grows. *(written proof)*
3. A small explicit example for the first conjecture: $K_{9,9}$ minus a perfect matching, with 18 vertices and 72 edges, is not odd-graceful. *(exhaustive computer search, two independent programs)*

The [proof](PROOF.md) of 1 and 2 is a short counting argument. There are far more dense bipartite graphs than labelings can handle.

## What is and is not claimed

- **The method is not new.** Erdős (unpublished) showed that almost all graphs are not graceful, and Graham and Sloane (1980) proved the same for harmonious graphs, by counting in this way. What we did not find anywhere is the same count for bipartite graphs and for ρ-labelings, where the opposite had been conjectured.
- The Graceful Tree Conjecture and the conjectures on ρ-labelings of trees and of 2-regular graphs are **not** affected. The argument needs many edges.
- Result 1 shows that a graph exists, without naming one. We know no explicit bipartite graph without a ρ-labeling.
- We do not know whether 18 vertices is the minimum. We only searched one family with 8 to 17 vertices: complete bipartite graphs, at least 4 vertices on each side, with disjoint complete bipartite blocks removed. All of those are odd-graceful.
- We quote the conjectures from the later papers and surveys linked above. We have not seen the original 1980 paper or Barrientos's own text.
- The proof has not been refereed. Searches of arXiv, Zenodo, GitHub and the web on 25 December 2026 found no earlier disproof. If you know one, please open an issue.

## Checks

- **Lean 4:** [`Main.lean`](../../SolvedConjectures/BipartiteLabelings/Main.lean) proves result 1 and the failure of the first two conjectures, with no `sorry` and only Lean's three standard axioms.
- **Computer:** the programs below. The full search for $n = 9$ takes about a minute with `crown.cpp` and about ten minutes with `crown_independent.c`.

```sh
cd results/bipartite-labelings/scripts
python3 check_count.py
c++ -std=c++17 -O3 -o crown crown.cpp && ./crown 9
cc -O3 -o crown_independent crown_independent.c && ./crown_independent 8
c++ -std=c++17 -O3 -o blocks blocks.cpp && python3 block_graphs.py 14 4 | ./blocks 400000   # the family with 14 vertices
```

## Earlier work

- A. Rosa, *On certain valuations of the vertices of a graph* (1967), introduced these labelings.
- R. L. Graham and N. J. A. Sloane, *On additive bases and harmonious graphs*, SIAM J. Algebraic Discrete Methods 1 (1980), 382–404.
- S. El-Zanati and C. Vanden Eynden, *On Rosa-type labelings and cyclic graph decompositions*, Math. Slovaca 59 (2009), 1–18.
- J. A. Gallian, *A dynamic survey of graph labeling*, Electron. J. Combin., DS6.
