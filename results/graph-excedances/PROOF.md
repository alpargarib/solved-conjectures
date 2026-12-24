# Proof

Notation follows Yaqubi and Mirzavaziri, [arXiv:2612.39302](https://arxiv.org/abs/2612.39302). $G$ is a finite simple graph on $n$ vertices with a linear order $<$. A permutation $\sigma$ of the vertices is *supported by* $G$ if it moves every vertex to itself or to a neighbour. Then $\mathrm{cyc}(\sigma)$ is its number of cycles (fixed points included), $\mathrm{fix}(\sigma)$ its number of fixed points, $\mathrm{exc}(\sigma)$ the number of vertices $v$ with $v<\sigma(v)$, and

```math
E_{G,<}(x,y,t)=\sum_{\sigma}x^{\mathrm{cyc}(\sigma)}\,y^{\mathrm{fix}(\sigma)}\,t^{\mathrm{exc}(\sigma)} .
```

An arc $v\to\sigma(v)$ is *ascending* if $v<\sigma(v)$.

**Theorem.** Let $t_0\in\mathbb C\setminus\lbrace 0,1,-1\rbrace$ and $x_0\in\mathbb C\setminus\lbrace 0\rbrace$. The following are equivalent.

1. Every block of $G$ is complete.
2. $E_{G,<}(x,1,t_0)$, as a polynomial in $x$, is the same for all orders.
3. $E_{G,<}(x_0,y,t_0)$, as a polynomial in $y$, is the same for all orders.

That (1) implies (2) and (3) is Proposition 3.2 of the paper. Suppose now that some block of $G$ is not complete.

## Step 1: three vertices and four orders (from the paper)

There are vertices $a,b,c$ with $ab,bc\in E$ and $ac\notin E$ such that $a$ and $c$ are joined by a path in $G-b$. (In a block that is not complete, take $a,c$ at distance two and $b$ between them. A block has no cut vertex.)

Put $a,b,c$ in three consecutive places of an order on the other vertices. Let $E_w$ be the polynomial when they appear in the arrangement $w$. Let $T$ be the set of supported $\sigma$ with $a\to b\to c$ or $c\to b\to a$, and for $\sigma\in T$ let $e(\sigma)$ be the number of ascending arcs other than these two. Then

```math
E_{abc}-E_{bac}-E_{cab}+E_{cba}=(t-1)^2\sum_{\sigma\in T}x^{\mathrm{cyc}(\sigma)}\,y^{\mathrm{fix}(\sigma)}\,t^{e(\sigma)} .
```

To see it, fix $\sigma$. Arcs with an end outside $\lbrace a,b,c\rbrace$ contribute the same in all four orders, and there is no arc between $a$ and $c$. The arcs between $a$ and $b$ contribute $f_+$ or $f_-$ according to whether $a<b$ or $b<a$, and those between $b$ and $c$ contribute $g_+$ or $g_-$. The alternating sum is $(f_+-f_-)(g_+-g_-)$. A factor vanishes unless exactly one of the two possible arcs is present. As one arc enters $b$ and one leaves it, only $a\to b\to c$ and $c\to b\to a$ survive, and both give $(t-1)^2$.

If the polynomial does not depend on the order, the left side is $0$. As $t_0\ne1$, the sum over $T$ vanishes at $t=t_0$ **for every order of the other vertices**.

## Step 2: one coefficient

Let $m$ be the distance from $c$ to $a$ in $G-b$. Then $m\ge2$, because $ac\notin E$. In $\sigma\in T$ the cycle through $a,b,c$ consists of $b$ and a path from $c$ to $a$ in $G-b$, possibly reversed. So it has length at least $m+2$, and $\mathrm{cyc}(\sigma)\le n-m-1$. Equality holds exactly when this path is a shortest path $c=v_0,v_1,\dots,v_m=a$ and $\sigma$ fixes all other vertices.

So in case (2) the coefficient of $x^{n-m-1}$ gives

```math
\sum_{P}\bigl(t_0^{\,e(P)}+t_0^{\,e(\overline P)}\bigr)=0, \qquad (*)
```

where $P$ runs over the shortest paths from $c$ to $a$ in $G-b$, and $e(P)$, $e(\overline P)$ count the ascending arcs along $P$ and along its reverse. In case (3) the coefficient of $y^{n-m-2}$ gives the same equation times $x_0^{\,n-m-1}\neq0$: the cycle through $a,b,c$ has at least $m+2$ vertices, so exactly $n-m-2$ fixed points again means that $\sigma$ rotates a shortest cycle and nothing else.

## Step 3: order the vertices by layers

This is the new step. The paper averages $(*)$ over all orders, and the average contains the factor $A_{m-1}(t_0)$, an Eulerian polynomial. That is why its zeros had to be excluded. A single well-chosen order is enough.

On every shortest path, $v_i$ is at distance exactly $i$ from $c$ in $G-b$. Let $L_i$ be the set of vertices at distance $i$. Place $a,b,c$ lowest, and above them arrange the layers $L_1,\dots,L_{m-1}$ as blocks in any chosen order (all remaining vertices anywhere). Then for $1\le i\le m-2$ the arc $v_i\to v_{i+1}$ is ascending or not **for all shortest paths at once**. Let $j$ be the number of $i\in\lbrace1,\dots,m-2\rbrace$ with $L_i$ below $L_{i+1}$. The arc $c\to v_1$ ascends and $v_{m-1}\to a$ descends, so every $P$ has $e(P)=1+j$ and $e(\overline P)=1+(m-2-j)$. With $N\ge1$ the number of shortest paths, $(*)$ becomes

```math
N\,t_0\bigl(t_0^{\,j}+t_0^{\,m-2-j}\bigr)=0 .
```

* Layers in increasing order, $j=m-2$: $\;t_0^{\,m-2}=-1$. For $m=2$ this reads $1=-1$, and for $m=3$ it reads $t_0=-1$. Both are excluded.
* For $m\ge4$ take also an order with $j=1$: $L_1$ below $L_2$, then $L_2$ above $L_3$ above $L_4$ and so on. This gives $t_0+t_0^{\,m-3}=0$. Multiply by $t_0$ and use $t_0^{\,m-2}=-1$: $\;t_0^2=1$. This is excluded too.

So the polynomial does depend on the order. $\blacksquare$

## What happens at the excluded values

At $t=0$ only the identity contributes, and at $t=1$ the order plays no role, so every graph is order-independent there. At $t=-1$ the paper proves that the condition is "every block is complete or an odd cycle". The theorem therefore completes the list for all complex numbers.

## Corollary: Hermitian adjacency matrices

Let $\zeta\in\mathbb C$ with $|\zeta|=1$. For an order on the vertices let $H$ be the Hermitian matrix with $H_{uv}=\zeta$ and $H_{vu}=\overline\zeta$ for every edge $uv$ with $u<v$, and zeros elsewhere.

**Corollary.** If $\zeta^4\neq1$, the matrices $H$ of all orders have the same characteristic polynomial if and only if every block of $G$ is complete.

*Proof.* Let $M_0$ have $t=\zeta^2$ above and $1$ below, so that $H=\overline\zeta M_0$. Then $\det(yI-H)=(-\overline\zeta)^n\det(-\zeta y I+M_0)=\overline\zeta^{\,n}E_{G,<}(-1,-\zeta y,\zeta^2)$, using $\det(yI+M_0)=(-1)^nE_{G,<}(-1,y,t)$ from the paper. Now apply the theorem with $x_0=-1$ and $t_0=\zeta^2\notin\lbrace1,-1\rbrace$. $\blacksquare$

This includes $\zeta=e^{i\pi/3}$, Mohar's Hermitian adjacency matrix of the second kind. For $\zeta=\pm i$ the paper's skew-adjacency result applies, and odd cycles are also allowed.
