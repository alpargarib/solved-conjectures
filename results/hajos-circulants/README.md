# Hajós' cycle decomposition conjecture for circulant graphs

**Conjecture (Hajós, 1960s).** If every vertex of a simple graph on $n$ vertices has even degree, its edges can be split into at most $\lfloor (n-1)/2 \rfloor$ cycles.

The conjecture is open. This page proves it for one family of graphs.

**Theorem.** The conjecture holds for every circulant graph. In more detail: let $0 < s_1 < \dots < s_k < n/2$, and join $x$ to $x \pm s_i$ in $\mathbb{Z}_n$ for every $i$. The edges of this graph split into at most $\lfloor (n-s_1)/2 \rfloor$ cycles.

The bound is best possible for circulant graphs: for odd $n$, the complete graph $K_n$ needs $(n-1)/2$ cycles.

The [proof](PROOF.md) is half a page. It relies on one published theorem: Bermond, Favaron and Maheo (1989) proved that every connected 4-regular Cayley graph of a finite abelian group splits into two Hamilton cycles.

## What is and is not claimed

- This is a special case. Hajós' conjecture for all graphs stays open.
- If the circulant graph is connected, the bound would also follow from Alspach's conjecture (such graphs split into Hamilton cycles), but that is open too. The proof here does not need it.
- The argument does not cover all abelian groups. In $(\mathbb{Z}/3)^2$ with three generators, singles and pairs give 5 cycles, and the bound is 4. (That graph is $K_{3,3,3}$, which does satisfy the conjecture.)
- The proof has not been refereed. Searches of arXiv, OpenAlex, Crossref, Zenodo, GitHub and the web on 25 December 2026 found no earlier proof for circulant graphs. If you know one, please open an issue.

## Checks

- **Lean 4:** [`Main.lean`](../../SolvedConjectures/HajosCirculants/Main.lean) proves the $\lfloor (n-1)/2 \rfloor$ bound for every circulant graph with even degrees, with no `sorry`. The Bermond–Favaron–Maheo theorem is **not** proved in Lean. It appears as an explicit hypothesis, stated for cyclic groups only (`BermondFavaronMaheoCyclic`).
- **Computer:** [`check.py`](scripts/check.py) builds the cycles and checks every edge. It passed for all 24,547 generator sets with $n \le 27$ and for 752 random sets with $n \le 90$. It also found the two Hamilton cycles for all 6,943 generator pairs with $m \le 60$.

```sh
python3 results/hajos-circulants/scripts/check.py 27 60 90   # about 30 seconds
```

## Earlier work

- Hajós' conjecture is recorded in L. Lovász, *On covering of graphs* (1968). Dean showed that the bounds $\lfloor n/2 \rfloor$ and $\lfloor (n-1)/2 \rfloor$ are equivalent.
- Known cases include maximum degree at most 4 (Granville and Moisiadis), planar graphs (Seyffarth), projective planar graphs (Fan and Xu), [pathwidth at most 6](https://arxiv.org/abs/1705.07066) (Fuchs, Gellert and Heinrich) and [at most 12 vertices](https://arxiv.org/abs/1705.08724) (Heinrich, Natale and Streicher).
- [Kim](https://arxiv.org/abs/2610.07840) (preprint, 2026) proves a bound of $O(n)$ cycles for all graphs with even degrees.
- J.-C. Bermond, O. Favaron and M. Maheo, *Hamiltonian decomposition of Cayley graphs of degree 4*, J. Combin. Theory Ser. B 46 (1989), 142–153.
