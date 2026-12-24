# Proof

$T(k_1,\dots,k_d)$ is the rooted tree in which every vertex at distance $i-1$ from the root has $k_i$ children, all $k_i\ge1$. A tree with $q$ edges is labeled *gracefully* if its vertices carry the labels $0,\dots,q$ and its edges the lengths (label differences) $1,\dots,q$, each once.

**Theorem 1.** For all $k_1,k,K\ge1$ and every vertex $v$ of $T(k_1,k,K)$ there is a graceful labeling with label $0$ at $v$.

**Theorem 2.** Let $m\ge1$ and $q=m+3$. The broom $T(1,1,1,m)$ has a graceful labeling with $0$ at a given vertex, except when the vertex is at distance two from the root and $q$ is divisible by neither $3$ nor $4$.

Theorem 2 is a special case of a theorem of van Bussel (see [README](README.md)). A short proof is included because the Lean files need one.

Two remarks used throughout. The *complement* $x\mapsto q-x$ of a graceful labeling is graceful. And if a labeling has $0$ at some vertex $w$ of a rooted symmetric tree, then it can be moved to any vertex on the level of $w$, because there is an automorphism that permutes siblings and takes one to the other. So for each level one labeling is enough.

## 1. Filling in equal branches

**Lemma.** Let $H$ be a rooted tree with $m$ vertices and a graceful labeling $g$. Let $S$ be a tree with a root, $p\ge0$, $c\ge0$, and let $q$ be $pm$ plus the number of edges of $S$. Suppose $S$ is labeled so that

* its labels are exactly $[0,c]\cup[c+pm+1,\,q]$ and its edge lengths exactly $[pm+1,\,q]$, each once,
* its root has label $c+1+g(\mathrm{root})-m$, and this is at most $c$.

Join the root of $S$ to the roots of $p$ copies of $H$, numbered $i=0,\dots,p-1$. Give a vertex $w$ of copy $i$ the label

```math
c+1+im+g(w)\ \text{ if } w \text{ has even depth in } H,\qquad c+1+(p-1-i)m+g(w)\ \text{ if it has odd depth.}
```

The result is a graceful labeling.

*Proof.* For fixed $w$ the numbers $i$ and $p-1-i$ both run through $0,\dots,p-1$, so the new labels are exactly $c+1,\dots,c+pm$. The edge from the root of $S$ to copy $i$ has length $(i+1)m$. An edge $ww'$ inside copy $i$ ($w$ of even depth) has length $|am+\delta|$ with $a=2i-(p-1)$ and $\delta=g(w)-g(w')$, where $0<|\delta|<m$. It is not a multiple of $m$, and it is less than $pm$ because both labels lie in an interval of $pm$ integers. Suppose $|am+\delta|=|a'm+\delta'|$ for two such edges. Then $am+\delta=\pm(a'm+\delta')$. Here $a\mp a'$ is even and $|\delta\mp\delta'|<2m$, so $a=\pm a'$ and $\delta=\pm\delta'$. As $g$ is graceful, $|\delta|=|\delta'|$ means that both edges are copies of the same edge of $H$, so $\delta=\delta'\ne0$, the sign is plus, and $a=a'$. So the $pm$ new lengths are different and lie in $[1,pm]$. $\square$

With $S$ a single vertex, $c=0$ and $g(\mathrm{root})=m-1$, the lemma gives a labeling with $0$ at the new root, and its complement has the largest label there. By induction **every rooted symmetric tree has a graceful labeling with $0$ at the root**, and one with the largest label at the root. This is the classical construction of Bermond and Sotteau, Stanton and Zarnke, and Koh, Rogers and Tan. In a labeling with $0$ at the root, the edge of length $q$ leads to a child of the root with label $q$. The complement has $0$ at that child. This settles the first two levels.

## 2. One branch: $k_1=1$

Let $u$ be the child of the root and $v_0$ one of the $k$ children of $u$. Removing the root, $v_0$ and the leaves below $v_0$ leaves the tree $T(k-1,K)$ with root $u$ and $s=1+(k-1)(K+1)$ vertices. Take a graceful labeling $g$ of it with $g(u)=0$. Label its vertices by $K+g$, the root by $s+K$, $v_0$ by $s+K+1=q$ and the leaves below $v_0$ by $0,\dots,K-1$. The lengths are $1,\dots,s-1$ inside, $s$ at the root, $s+1$ on $uv_0$, and $s+2,\dots,s+K+1$ at the leaves. So this is graceful, with $0$ at a leaf and $q$ at $v_0$. Its complement has $0$ at $v_0$.

## 3. Zero at a grandchild of the root: $k_1\ge2$

Write $m=1+k(K+1)$, $q=k_1m$, $N=2kK$, $p=k_1-2$. We label the root and two of its branches ($i=0,1$) and fill in the other $p$ branches by the lemma with $H=T(k,K)$, $g(\mathrm{root})=m-1$ and $c=2k$.

Number the grandchildren of the root in the two branches by $x=0,\dots,2k-1$, with $x<k$ in branch $0$ and $x\ge k$ in branch $1$. Number the leaves below each by $l=0,\dots,K-1$. The label $q-r$ is said to have *rank* $r$.

* The root gets $2k$ and grandchild $x$ gets $x$.
* The two children of the root get ranks $K-1$ (branch $0$) and $N+1$ (branch $1$).
* Leaf $l$ below $x$ gets rank
  * $l-1$ if $x=0$ and $l>0$,
  * $K-1+l(2k-1)+k-x/2+[l>0]$ for other even $x$, where $[l>0]$ is $1$ or $0$,
  * $K-1+l(2k-1)+(4k+1-x)/2$ if $x$ is odd.

*Labels.* The ranks of the leaves are: $0,\dots,K-2$ for $x=0$, $l>0$; then $K-1+[1,2k]$ for $l=0$; and $K-1+l(2k-1)+[2,2k]$ for each $l>0$. These last intervals follow one another without gaps and end at $K-1+(K-1)(2k-1)+2k=N$. With the ranks $K-1$ and $N+1$ of the two children, exactly the ranks $0,\dots,N+1$ occur. The labels below are $0,\dots,2k$. As $q=pm+N+2k+2$, the labels used are $[0,c]\cup[c+pm+1,q]$.

*Lengths.* Each edge joins a label $a\le 2k$ to a label of some rank $r$ and has length $q-(r+a)$. So the sums $r+a$ must be $0,\dots,N+2k+1$, each once. They are

| edges | sums |
| :-- | :-- |
| root to its two children | $K-1+2k$ and $N+2k+1$ |
| child $0$ to its children | $K-1,\dots,K+k-2$ |
| child $1$ to its children | $N+k+1,\dots,N+2k$ |
| $x=0$ to its leaves $l>0$ | $0,\dots,K-2$ |
| $x$ to its leaf $l=0$ | $K-1+k+x/2$ or $K-1+(4k+1+x)/2$: all of $K-1+[k,3k]$ except $K-1+2k$ |
| $x$ to its leaf $l>0$, without $x=0$ | $K-1+l(2k-1)+[k+2,3k]$ |

The intervals in the last line again follow one another, starting right after $K-1+3k$ and ending at $N+k$. Together these are $0,\dots,N+2k+1$, each once.

The root has label $2k=c+1+(m-1)-m$ as the lemma requires. So we get a graceful labeling of $T(k_1,k,K)$ with $0$ at the grandchild $x=0$. If $K\ge2$, then its leaf $l=1$ has rank $0$, that is label $q$, and the complement has $0$ at a leaf.

## 4. Zero at a leaf when $K=1$, $k_1\ge2$

Now $m=2k+1$, and there is one leaf below each grandchild.

*The pattern.* Label $H=T(k,1)$ as follows. The root gets $2k-1$. Its child $0$ gets $0$ and the leaf below it $2k$. Child $j$, for $1\le j\le k-1$, gets $2j-1$ and the leaf below it $2k-2j$. The lengths are $2k-1$, $2k$, then $2k-2j$, which are $2,4,\dots,2k-2$, and $|2k+1-4j|$. The last ones are $k-1$ odd numbers at most $2k-3$, and they are different, since $4j+4j'=4k+2$ is impossible. So this is graceful, with $g(\mathrm{root})=m-2$.

*A permutation.* For $n\ge1$ there is a permutation $s$ of $0,\dots,2n-1$ whose displacements $s(w)-w$ are exactly $\pm1,\dots,\pm n$. Let $e=\lfloor n/2\rfloor$ and $\varepsilon=n-2e$. Split $0,\dots,2n-1$ into five intervals and reverse each of them, $s(w)=C-w$:

| $w$ | $C$ | image | displacements (steps of 2) |
| :-- | :-- | :-- | :-- |
| $0,\dots,e+\varepsilon-2$ | $2e+\varepsilon-2$ | $e,\dots,2e+\varepsilon-2$ | $2-\varepsilon,\dots,n-2$ |
| $e+\varepsilon-1$ | $s(w)=2n-1-e$ | $2n-1-e$ | $n$ |
| $e+\varepsilon,\dots,2e+\varepsilon-1$ | $2e+\varepsilon-1$ | $0,\dots,e-1$ | $-(1+\varepsilon),\dots,-(n-1)$ |
| $2e+\varepsilon,\dots,3e+\varepsilon-1$ | $2n+2e+\varepsilon-1$ | $2n-e,\dots,2n-1$ | $1+\varepsilon,\dots,n-1$ |
| $3e+\varepsilon,\dots,2n-1$ | $2n+2e+\varepsilon-2$ | $2e+\varepsilon-1,\dots,2n-e-2$ | $-(2-\varepsilon),\dots,-n$ |

*The outer part.* Use $c=2k$ again, but give the root the label $2k-1=c+1+(m-2)-m$. Grandchild $x$ gets the label $x$ for $x\le2k-2$, and $2k$ for $x=2k-1$. The children of the root get ranks $1$ and $2k$. The leaf below $x$ gets rank $0$ for $x=0$, rank $2k+1$ for $x=2k-1$, and otherwise rank $2+s(2k-2-x)$, where $s$ is the permutation for $n=k-1$. The ranks are $0,\dots,2k+1$. The sums of rank and label are $2k$ and $4k-1$ at the root; $1,\dots,k$ below child $0$; $3k,\dots,4k-2$ and $4k$ below child $1$; $0$ and $4k+1$ at the leaves below $x=0$ and $x=2k-1$; and at the other leaves $2k+(s(w)-w)$ with $w=2k-2-x$, which are $k+1,\dots,3k-1$ without $2k$. Together $0,\dots,4k+1$, each once.

So the lemma applies. The leaf below $x=0$ has label $q$, and the complement has $0$ there. This completes Theorem 1. $\blacksquare$

## 5. Brooms

Let the path be $r,a,z,c$ (names also stand for labels) with $m$ leaves at $c$. Here $r$ is the root, and $q=m+3$.

**All vertices but $z$.** Leaves $0,\dots,m-1$, $z=m$, $r=m+1$, $a=m+2$, $c=q$ is graceful, with $0$ at a leaf and $q$ at $c$. Also $r=0$, $a=q$, $z=1$, $c=q-1$, leaves $2,\dots,q-2$ is graceful, with $0$ at $r$ and $q$ at $a$. The complements give $c$ and $a$.

**Zero at $z$, possible cases.** Take $c=q$ and give the leaves all labels left over. The leaf lengths are then all of $1,\dots,q-1$ except $q-a$ and $q-r$, and the path has the lengths $a$, $|a-r|$ and $q$. For $q=3t$ take $a=2t$, $r=t$. For $q=4t$ take $a=2t$, $r=3t$. In both cases $\lbrace a,|a-r|\rbrace=\lbrace q-a,q-r\rbrace$.

**Zero at $z$, impossible cases.** The edge of length $q$ joins $0$ to $q$, so $c=q$ or $a=q$.

*If $c=q$*, then as above $\lbrace a,|a-r|\rbrace=\lbrace q-a,q-r\rbrace$. If $a=q-a$, then $|a-r|=q-r$, so $2r=q+a=3a$ and $q=2a$ is divisible by $4$. If $a=q-r$, then $|a-r|=q-a=r$, so $a=2r$ and $q=3r$.

*If $a=q$*, the leaves have the labels $1,\dots,q-1$ except $r$ and $c$, and lengths $|x-c|$, which must avoid $c$ and $q-r$.
* $c=1$: label $2$ would give length $1=c$, so $r=2$. Then label $q-1$ gives length $q-2=q-r$. Impossible.
* $c=q-1$: $r\ne1$, since $q-r\neq c$. Label $r-1$ gives length $q-r$. Impossible.
* $2\le c\le q-2$: labels $c-1$ and $c+1$ would give equal lengths, so $r=c\pm1$. Then $c-2$ and $c+2$ cannot both be labels of leaves, so $c=2$ or $c=q-2$.
  * $c=2$ and $q\ge5$: label $4$ gives length $2=c$. Impossible.
  * $c=q-2$ and $q\ge5$: if $r=q-1$, label $q-3$ gives length $1=q-r$. If $r=q-3$, then $q-r=3$; for $q=5$ this equals $c$, and for $q\ge6$ label $q-5$ gives length $3$. Impossible.
  * $q=4$ is divisible by $4$. $\blacksquare$

## 6. More levels

Theorem 2 says that five levels is the first case with exceptions. I expect no others:

> **Conjecture.** A rooted symmetric tree is 0-rotatable unless it is a broom $T(1,1,1,m)$ with $m+3$ divisible by neither $3$ nor $4$.

This is what van Bussel's conjecture for all trees predicts. It holds for all trees with at most 20 vertices, by computer search. The method above needs, for two branches, a labeling in which every edge joins a small label to a large one and the root sits at the border. For five or more levels I have no such labeling in general.
