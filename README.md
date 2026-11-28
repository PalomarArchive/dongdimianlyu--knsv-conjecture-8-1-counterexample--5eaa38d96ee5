# A simple-graph counterexample to KNSV Conjecture 8.1

## Lean statement and scope

`Challenge.lean` uses the finite-palette coloring formula for the Tutte
symmetric function. Its quantification over arbitrary finite palettes and
commutative semirings includes polynomial rings in independent vertex and edge
weights. The edge expansion below explains why this gives ordinary U equality.

For loopy inequality, the Challenge uses the two-color specialization modulo
7. It states the edge-occurrence deletion–contraction identity separately,
including retention of the contracted edge. The argument below identifies
this specialization with the paper's recursive polynomial using its
one-vertex initial condition. The Lean development uses these coloring
formulas directly. The paper's general polynomial constructions, their
equivalence to the coloring formulas, and the graph counts and connectivity
are explained in this note.

The certificate reduces the difference to one term for each of the 28
six-element subsets of the eight binary triple patterns. The independent
Python and C++ calculations below use integer arithmetic.

**Theorem.** There are connected simple graphs $G_+$ and $G_-$ on 378 vertices and 2,888 edges for which
$$
U_{G_+}=U_{G_-},\qquad \mathcal L_{G_+}\ne\mathcal L_{G_-}.
$$
In fact, at $t=1$ and $x_j=2(2^j-3^j)$ in $\mathbb F_7$, the loopy polynomials take the respective values $5$ and $1$.

The definitions used here are those of Kirillov, Nenashev, Shapiro and Vaintrob in [arXiv:2609.07728v2, Definition 1.1 and Conjecture 8.1](https://arxiv.org/html/2609.07728v2).

## The two graphs

Take six disjoint ordered triples of vertices, indexed by $i=0,\ldots,5$. Write $a,b,c$ for the three positions in a triple. Give the triples the following internal edge sets, in order:
$$
D=(\varnothing,\{ab\},\{ac\},\{bc\},\{ab,ac\},\{ab,ac,bc\}).
$$
Independently specify six sets of positions:
$$
S=(\varnothing,\{a\},\{b\},\{a,b\},\{c\},\{a,b,c\}).
$$
For each even permutation $p$ of $\{0,\ldots,5\}$, add a vertex $h_p$ to $G_+$. Its neighbors in triple $i$ are exactly the vertices in positions $S_{p(i)}$. Construct $G_-$ by the identical rule using the odd permutations. These are all the edges.

Each graph has $18+360=378$ vertices and $8+360\cdot8=2,888$ edges. Every edge has distinct endpoints and occurs only once. The terminals in any one triple have a common neighbor, obtained by assigning that triple the role $\{a,b,c\}$. Terminals in different triples also have a common neighbor: assign the full role to the first triple and a suitable singleton role to the second. In both cases there are enough free roles to complete the assignment to either parity. Every hub has degree eight, so both graphs are connected.

## Equality of the full ordinary U-polynomials

Color the vertices of $G_+$ arbitrarily from a finite palette. Each triple induces one of the five equality patterns on its three ordered positions. Six triples force a repeated pattern. Choose the lexicographically first pair with the same pattern and let $\tau$ transpose its two indices.

Transport the coloring to $G_-$ by sending terminal $(i,d)$ to $(\tau(i),d)$ and $h_p$ to $h_{p\circ\tau}$. This bijection of vertices preserves each color multiplicity. It sends every hub edge to a hub edge, since $(p\circ\tau)(\tau(i))=p(i)$. Within each triple the equality pattern at its index is unchanged, including the two exchanged triples. Therefore every fixed internal edge has the same monochromatic indicator before and after the move. The entire list of patterns is unchanged, so the inverse rule selects the same transposition. This proves a bijection of colorings preserving both the color monomial and the total number of monochromatic edges.

For completeness, weight a coloring $f$ by $\prod_v w_{f(v)}(1+q)^{m(f)}$, where $m(f)$ counts monochromatic edges. The bijection proves equality of the coloring sums for every palette. Expanding the edge factors gives
$$
\sum_{A\subseteq E}q^{|A|}\prod_{C\in c(V,A)}p_{|C|},\qquad p_s=\sum_i w_i^s.
$$
In the ring of symmetric functions the products $p_\lambda$ form a basis over $\mathbb Q$. For $\lambda\vdash n$, the coefficient of $p_\lambda q^k$ thus agrees in the two graphs. This counts spanning edge subsets with $k$ edges and component-size partition $\lambda$. Each contributes $(y-1)^{k-n+\ell(\lambda)}\prod_{s\in\lambda}z_s$ to $U$. Hence the full $U$-polynomials agree.

## A two-color specialization of the loopy polynomial

In a red/blue coloring use vertex weights $d_R=2$, $d_B=3/2$. Give red-red edges weight $b_R=2$, blue-blue edges weight $b_B=3$, and mixed edges weight one. Let $Z(G)$ be the sum of the products of weights over all colorings, counting each edge including loops with its multiplicity. Then
$$
Z(G)=\mathcal L_G(1,\mathbf x),\qquad x_j=2\cdot2^j+\tfrac32\,3^j.
$$

To see this, subtract $Z(G-e)$ from $Z(G)$ for a nonloop edge $e$. Mixed endpoint colors cancel. For equal endpoint color $i$ the two endpoint factors and the edge difference contribute $d_i^2(b_i-1)$. In loopy contraction the merged vertex and retained loop contribute $d_ib_i$, the same value since $d_i(b_i-1)=b_i$. All other factors match, even if contraction produces parallel edges. Thus $Z(G)=Z(G-e)+Z(G/e)$ with the loopy contraction of the paper. The sum is multiplicative on disjoint unions and has value $x_j$ on one vertex with $j$ loops. These are exactly the defining rules at $t=1$.

For integer arithmetic let $W(G)=2^{|V|}Z(G)$. This replaces the vertex weights by $4,3$ and leaves the edge weights alone. Conditional on the colors of the eighteen terminals, all hubs can be summed out separately. A hub with $k$ red neighbors contributes
$$
h(k)=4\cdot2^k+3\cdot3^{8-k}.
$$

## Finite arithmetic certificate

Let $T$ run over the subsets of the eighteen terminals (the red terminals). Let $r(T)$ and $b(T)$ be the numbers of internal edges with both ends in $T$ and both ends outside $T$, respectively. If $N_p$ is the set of the eight terminals adjacent to $h_p$, then
$$
W(G_\pm)=\sum_T 4^{|T|}3^{18-|T|}2^{r(T)}3^{b(T)}
             \prod_{\operatorname{sgn}(p)=\pm1} h(|N_p\cap T|).
$$
Here is a standalone reproduction in Python. It uses only integer arithmetic. The masks for $a,b,c$ are $1,2,4$, and successive triples occupy successive blocks of three bits.

```python
from itertools import permutations
from math import prod

S = [0, 1, 2, 3, 4, 7]
D = [[], [3], [5], [6], [3, 5], [3, 5, 6]]
edges = [edge << (3*i) for i, slot in enumerate(D) for edge in slot]
hubs = [[], []]
for p in permutations(range(6)):
    parity = sum(p[i] > p[j] for j in range(6) for i in range(j)) % 2
    hubs[parity].append(sum(S[j] << (3*i) for i, j in enumerate(p)))
h = [(4*2**k + 3*3**(8-k)) % 7 for k in range(9)]
W = [0, 0]
for red in range(1 << 18):
    k = red.bit_count()
    r = sum((red & e) == e for e in edges)
    b = sum((red & e) == 0 for e in edges)
    base = (4**k * 3**(18-k) * 2**r * 3**b) % 7
    for side in (0, 1):
        W[side] += base * (prod(h[(red & n).bit_count()] for n in hubs[side]) % 7)
assert [v % 7 for v in W] == [5, 1]
```

Since $2^{378}\equiv1\pmod7$ and $3/2\equiv-2\pmod7$, these residues are the claimed evaluations of the loopy polynomials themselves. Distinct residues prove an inequality of polynomials over the integers.

## Independent verification

The accompanying C++ program evaluates the terminal-subset formula separately on each graph. It gives $(5,1)$ modulo $7$ and $(342456,303382)$ modulo $1000003$ for the two scaled integers $W$.

A second implementation computes the signed difference over the integers by a determinant. For a terminal triple record its red set $C_i\subseteq\{a,b,c\}$. Let $d(C_i,D_j)$ be the product of the internal edge weights for decoration $D_j$, and let $P_+(C),P_-(C)$ be the two products of hub factors for the ordered tuple $C$. Under a permutation of the six rows, $P_+-P_-$ is multiplied by the sign of that permutation. If two rows agree this difference vanishes. For six distinct rows, summing the internal edge products over the row orderings with these signs gives $\det[d(C_i,D_j)]$. Hence the full exact difference is the sum over only $\binom86=28$ unordered six-element subsets of the eight possible row types, each taken in any fixed order, of
$$
4^k3^{18-k}\det[d(C_i,D_j)]\,(P_+(C)-P_-(C)),\qquad k=\sum_i|C_i|.
$$
The Python verifier computes this integer without modular reduction. It is negative, has 1,005 decimal digits, and has residues $4$ and $39074$ at the two moduli, matching the direct enumeration. The script also regenerates both adjacency encodings and checks simplicity, order, size and connectivity.

The graph6 file contains $G_+$ on the first line and $G_-$ on the second. From this directory the checks can be replayed with

```sh
python3 verify.py
c++ -O2 -std=c++17 verify.cpp -o /tmp/verify-knsv
/tmp/verify-knsv
```

The pair violates the implication $U_G=U_H\Rightarrow\mathcal L_G=\mathcal L_H$. This disproves the stated biconditional. The converse implication remains a separate question.
