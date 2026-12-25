# Solved conjectures

Proofs of open conjectures and questions, each with a written proof and an executable check. Results with a complete Lean 4 proof come first.

**Alpar Garib** · built with a **Claude × GPT Astra** combination

## Proved in Lean ✅

The main theorem is fully checked by Lean, with no `sorry` and no axioms beyond Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`).

| # | Problem | Result |
| :-: | :--- | :--- |
| 1 | [Rofa's 0-rotatability conjecture for symmetric spiders](results/symmetric-spiders/) | Proved for every leg length $L \ge 5$. With the known cases $L \le 4$, every symmetric spider is 0-rotatable. |
| 2 | [Khrulev's question on rational-angled hyperbolic polygons](results/hyperbolic-polygons/) | Answered for every odd $n \ge 5$: exactly two transcendental sides is possible. With Khrulev's bound, the maximum number of algebraic sides is exactly $n-2$ for every $n \ge 4$. |
| 5 | [Excedances of graph-supported permutations](results/graph-excedances/) | Answers a question of Yaqubi and Mirzavaziri: for every complex $t_0 \notin \lbrace 0, 1, -1 \rbrace$, the polynomial $E_{G,<}(x,1,t_0)$ is the same for all vertex orders only if every block of $G$ is complete. The converse is in their paper. |
| 6 | [Rofa's 0-rotatability conjecture for rooted symmetric trees](results/symmetric-trees/) | Proved for all trees with four levels. With five levels it is false: the brooms $T(1,1,1,m)$ are 0-rotatable exactly when $m+3$ is divisible by $3$ or $4$ (a case of a 2004 theorem of van Bussel). Partial progress related to the Graceful Tree Conjecture, which stays open. |
| 8 | [Three conjectures on labelings of bipartite graphs](results/bipartite-labelings/) | Disproved. Not every bipartite graph is odd-graceful (Barrientos), and not every one has a ρ-labeling (El-Zanati and Vanden Eynden); both are refuted in Lean by a connected graph on 98 vertices. A written proof shows that almost all bipartite graphs are not graceful, the opposite of a 1980 conjecture of Gangopadhyay and Rao Hebbare. By computer: $K_{9,9}$ minus a perfect matching is not odd-graceful. The counting method goes back to Erdős and to Graham and Sloane. The Graceful Tree Conjecture is not affected. |

## Written proof and computer checks

| # | Problem | Result |
| :-: | :--- | :--- |
| 3 | [Kazazi's backbite conjecture for Dirac graphs](results/backbite-dirac/) | Proved asymptotically: $\delta(G) \ge (1/2+\varepsilon)n$ makes the backbite graph of Hamiltonian paths connected for large $n$. Also proved at exactly $n/2$ for graphs containing a spanning $K_{\lfloor n/2\rfloor,\lceil n/2\rceil}$, and checked by computer for all graphs up to 11 vertices. [Efe Çam](https://github.com/the-arma-of-owl/kazazi-backbite-asymptotic) published a proof of the asymptotic statement about a day earlier. The full conjecture has since been proved by [Estereg](https://github.com/Estereg/math-results/tree/main/kazazi-backbite-conjecture) (computer-assisted) and [Kazazi](https://arxiv.org/abs/2612.06842). |
| 7 | [Hajós' cycle decomposition conjecture](results/hajos-circulants/) | Proved for all circulant graphs: if the degrees are even, the edges split into at most $\lfloor (n-1)/2 \rfloor$ cycles. The proof uses a 1989 theorem of Bermond, Favaron and Maheo. Lean checks everything except that theorem, which it takes as a hypothesis. The conjecture for all graphs stays open. |

## Partial results

The full problem is still open here.

| # | Problem | Result |
| :-: | :--- | :--- |
| 4 | [Erdős Problem 635, $t=2$](results/erdos-635/) | The conjectured exact formula is proved for every $N \le 160{,}000{,}000$. For every $N$ it is proved for sets that avoid even numbers with an unusually large power of two (this allows almost all even numbers), and for sets whose even members each have at most one odd prime factor. |

## Check it yourself

You need [elan](https://github.com/leanprover/elan) (the Lean installer) and Python 3.

```sh
lake exe cache get          # download prebuilt Mathlib
lake build                  # checks every proof
lake env lean Audit.lean    # prints the main statements and the axioms they use
python3 results/symmetric-spiders/scripts/verify.py 200 --general-through 14
python3 results/symmetric-spiders/scripts/check_lean_construction.py
python3 results/backbite-dirac/scripts/verify_moves.py          # needs nauty's geng
python3 results/hyperbolic-polygons/scripts/verify.py           # needs mpmath
python3 results/hyperbolic-polygons/scripts/independent_check.py
python3 results/graph-excedances/scripts/check_small_graphs.py 6   # needs nauty's geng
python3 results/symmetric-trees/scripts/construct.py 12
python3 results/symmetric-trees/scripts/check_independent.py 17 13
python3 results/hajos-circulants/scripts/check.py 27 60 90
python3 results/bipartite-labelings/scripts/check_count.py
python3 results/erdos-635/scripts/check_prime_powers.py          # the 160 million check is described on its page
```

The same Lean build runs automatically on every push (see the Actions tab).

## Credits

Alpar Garib, together with Claude (Anthropic) and GPT Astra (OpenAI): 6.2 for results 1 and 3, 6.3 for results 2 and 4. Results 5, 6, 7 and 8 were made with Claude only.

The Lean proof of result 2 uses Yuyang Zhao's formalization of the Lindemann–Weierstrass theorem. See [NOTICE](NOTICE).

If you spot a gap or know of earlier work covering any result here, please open an issue.

## License

Apache-2.0
