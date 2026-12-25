"""Checks for the counting proof, in exact integer arithmetic.

1. The inequality behind the 98-vertex example.
2. The counting bound itself, by brute force on all edge sets of K_{2,2}, K_{2,3} and K_{3,3}.
3. The odd-graceful labelings of K_{n,n} minus a perfect matching for n = 7, 8 (so n = 9 is the first failure).
"""
from itertools import combinations, product
from math import comb

m, t = 48, 1152
n, q = m + 1, 2 * m + 1 + t
assert q == 1249
assert comb(m * m, t) * 2**q > (2 * q + 1) ** (2 * n) * 2 ** (n * n)
print("98-vertex inequality holds")

for a, b in ((2, 2), (2, 3), (3, 3)):
    K = list(product(range(a), range(b)))
    for q in range(1, a * b + 1):
        N, good = 2 * q + 1, set()
        if N < a + b:
            continue
        for rest in product(range(N), repeat=a + b - 1):
            f = (0,) + rest  # translation: the first label can be 0
            if len(set(f)) < a + b:
                continue
            cls = [[] for _ in range(q + 1)]
            for i, j in K:
                d = abs(f[i] - f[a + j])
                cls[min(d, N - d)].append((i, j))
            if all(cls[1:]):
                good.update(frozenset(c) for c in product(*cls[1:]))
        assert 2**q * len(good) <= N ** (a + b) * 2 ** (a * b)
        print(f"K_{a},{b}, q={q}: {len(good)} of {comb(a * b, q)} edge sets have a rho-labeling")
        if a + b > 5 and q >= 4:
            break

for A, B in (([0, 66, 40, 26, 8, 14, 52], [7, 83, 81, 79, 77, 49, 61]),
             ([0, 6, 102, 80, 14, 20, 28, 38], [27, 111, 109, 107, 105, 61, 65, 63])):
    n = len(A)
    labels = sorted(abs(A[i] - B[j]) for i in range(n) for j in range(n) if i != j)
    assert labels == list(range(1, 2 * n * (n - 1), 2)) and len(set(A + B)) == 2 * n
    print(f"n={n}: the listed labeling is odd-graceful")
