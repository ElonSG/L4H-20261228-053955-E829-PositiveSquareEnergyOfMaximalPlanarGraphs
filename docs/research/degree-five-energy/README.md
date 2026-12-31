# Positive square energy in triangulations of minimum degree five

Suppose a maximal planar graph has at least ten vertices, has no separating triangle, and has all degrees between 5 and 37. Then its positive square energy is strictly greater than three times its order. The same strict bound holds at maximum degree 38 when the order is at least 443, under the same minimum-degree and triangle hypotheses. The full conjecture remains open. [Akbari et al., Conjecture 9.5(i), v1, p. 22](https://arxiv.org/pdf/2506.07264v1#page=22) · [Frozen proposition](https://github.com/lean4human/L4H-20261228-053955-E829-PositiveSquareEnergyOfMaximalPlanarGraphs/blob/7f5768313a0d8a009b00a2366af326ea7224cf5c/lean/targets/proposition/Target.lean)

The proof refines the fourth-moment method of Correia, Sections 3–4. Correia proves the strict inequality at orders 10–14 and for every order at least ten when the maximum degree is at most 10. The topic’s later maximum-degree-13 argument uses the absence of separating triangles to exclude identical neighborhoods outside the bipyramid case. The bounds below use the occupied quadrangles of a common-neighbor embedding to force further losses in each codegree row. [Correia, v2.0](https://github.com/Toolbloxindex/solved-problems/blob/5d2cfbc903f96e91ed57441bf36ba18430170979/research/planar-sq-energy-brandt/paper.pdf) · [Maximum-degree-13 result](https://github.com/lean4human/L4H-20261228-053955-E829-PositiveSquareEnergyOfMaximalPlanarGraphs/issues/2#issuecomment-8203343314)

## Local constraints on common neighborhoods

Fix a spherical triangulation. The cyclic link of each vertex is induced, since a chord in the link makes a separating triangle. An adjacent pair has two common neighbors. Write $d_v$ for a vertex degree and $c_{vw}$ for the number of common neighbors of $v,w$, their codegree. For a nonadjacent pair put $x_{vw}=(c_{vw}-2)_+$. The bipartite plane graph between $N(v)$ and the set consisting of $v$ and the nonneighbors of positive excess gives
$$
\sum_{w\notin N(v)\cup\{v\}} x_{vw}\le d_v-2.
$$
Indeed if there are $q$ such nonneighbors, the graph has $d_v+q+1$ vertices and $d_v+\sum_w c_{vw}$ edges, with the sum restricted to the $q$ selected nonneighbors. The bipartite planar edge bound gives at most $2(d_v+q+1)-4$ edges.

Let two nonadjacent poles $v,w$ have $r\ge3$ common neighbors. Their embedded $K_{2,r}$ has $r$ quadrangular faces, each between successive common neighbors. Call a face occupied if it contains a vertex of the triangulation in its interior. In an empty face the common-neighbor diagonal is required. In an occupied face that diagonal would force both pole triangles covering its interior to be facial, because every triangle is facial. Thus the diagonal is absent. Each occupied face contains at least one neighbor of each pole, by considering the triangular face incident to a boundary edge at that pole. These two neighbors are distinct because all common neighbors lie on the boundary of the $K_{2,r}$ faces. Two adjacent empty quadrangles would leave their shared common neighbor of degree four. The number $b$ of occupied quadrangles is consequently at least $\lceil r/2\rceil$, and
$$
r+\lceil r/2\rceil\le\min(d_v,d_w).
$$

Any other nonneighbor $z$ of $v$ lies inside one of the quadrangles. It can be adjacent to at most two of the $r$ common neighbors. Of the $d_v-r$ other neighbors of $v$, at least $b-1$ lie outside that quadrangle and cannot be adjacent to $z$. Thus $c_{vz}\le d_v-r-b+3$. If $r$ is a largest codegree among the nonneighbors of $v$, the excess $x_{vz}$ for each other nonneighbor is at most
$$
e=\min(r-2,d_v-r-\lceil r/2\rceil+1).
$$
For example, at $r=3,d_v=5$ the bound gives $e=1$ and allows more than one excess-one entry in the row.

For a vertex of degree $d$, let $h=n-d-1$ and let $t$ be the number of edges induced by the $h$ vertices outside its closed neighborhood. The triangulation edge count and induced rim give exactly $d+3h-3-t$ edges from the rim into the complementary disk. Each rim vertex has at least two such edges, because its other neighbors are the pole and the two rim neighbors. The disk has a connected induced interior. Each face contains an interior vertex because the rim has length $d\ge5$ and has no chord. Any two faces sharing an interior edge share an interior vertex, since the edge cannot be a boundary chord. The dual graph connects the faces, and the interior vertices of each individual face form a clique. This gives $t\ge h-1$ and
$$
2d\le d+3h-3-t\le d+2h-2,\qquad 3d+4\le 2n.
$$

## Moment bounds

Put $M=6n-12=\operatorname{tr}(A^2)$, $C=\operatorname{tr}(A^3)=2M$, and $B=\operatorname{tr}(A^4)$. The formula for $C$ counts the $2n-4$ facial triangles, which are all the triangles by hypothesis. The entries of $A^2$ are the degrees on the diagonal and the codegrees off it. Summing $\sum_{w\ne v}c_{vw}=\sum_{z\in N(v)}(d_z-1)$ over $v$ gives
$$
B = \sum_v(3d_v^2-2d_v)+\sum_{v\ne w}c_{vw}(c_{vw}-2).
$$
Adjacent pairs contribute zero. Nonadjacent pairs contribute at most $x_{vw}(x_{vw}+2)$, including pairs of codegree at most two. When a row has largest nonneighbor codegree $r\ge3$, the selected term is $r(r-2)$ and the remaining excess sums to at most $d_v-r$. Since $x(x+2)\le(e+2)x$ for $0\le x\le e$, its extra contribution is at most $r(r-2)+(e+2)(d_v-r)$. When no positive excess occurs it is at most zero. The Lean definition `rowBound` takes the maximum of these bounds over $3\le r\le\lfloor 2d_v/3\rfloor$ and adds $3d_v^2-2d_v$. It is at least 74 for $5\le d_v\le37$ and equals 74 at degree five.

Use $u=61/20$. Applying Correia’s equation (4) with $C=2M$ gives $s^+>3n$ whenever
$$
B<R(n)=\frac{((2+2u)M)^2}{3n}-(8u+6u^2)M-u^4n.
$$
In integer comparisons, $160000nR(n)=35118959n^2-349872000n+503884800$. The module `FrozenEnergyBridge.lean` independently proves the shifted-square spectral estimate and its strict consequence for the frozen adjacency energy. The graph argument supplies its trace hypotheses.

## Degree-list comparisons

Write $k_v=d_v-5$, so $\sum_v k_v=n-12$. The `affineTable` certificate verifies the affine bound $32(\operatorname{rowBound}(k+5)-74)\le4539k$ for $0\le k\le32$. Summation gives $B\le 74n+(4539/32)(n-12)$. The comparison with $R$ holds for every $n\ge126$ by `largeOrders`.

For $15\le n\le55$, use the sharper cap $\lfloor 2(n-2)/3\rfloor$ on every degree. `smallOrderTable` checks
$$
74n+\frac{\operatorname{rowBound}(k+5)-74}{\max(1,k)}(n-12)<R(n)
$$
for every possible $k$, so it holds with the largest slope among those finitely many choices. Orders 10–14 follow from Correia’s Theorem 2.

For $56\le n\le125$, put
$$
D(k)=4539k-32(\operatorname{rowBound}(k+5)-74).
$$
Every $D(k)$ is nonnegative. `deficitBudget` checks that a total deficit of at least 7200 suffices on this entire interval. `deficitTable` shows that every excess outside $\{0,1,2,30,31,32\}$ supplies that deficit by itself. `multiplicityTable` verifies that three copies of 1, two of 2, two of 30, or three of 31 also supply it. There are at most three entries 32, since $n-12\le113$. These bounds leave at most $3\cdot2\cdot2\cdot3\cdot4=144$ lists of the degrees above five. The total excess determines the order. `unresolvedProfilesExact` compares every resulting list of the required order with $R$ and leaves these four candidate profiles.

| Order | Degrees above five | Refined upper bound for $B$ |
| --- | --- | ---: |
| 75 | 37, 36 | 14,070 |
| 76 | 37, 37 | 14,364 |
| 77 | 37, 37, 6 | 14,550 |
| 108 | 37, 37, 37 | 21,300 |

## Refinement for the four candidate profiles

Let a row at $v$ attain its largest nonneighbor codegree $r\ge3$ at $w$, and write $d=d_v,\ e'=d_w$. Let $H$ count the common neighbors of degree above five. An occupied quadrangle with a degree-five common-neighbor corner $s$ contains at least three private neighbors of the two poles in total. To prove this, suppose instead that there is exactly one private neighbor of each pole in that quadrangle, say $a$ next to $v$ and $a'$ next to $w$. At each pole the unique interior neighbor is consecutive in its link to both common-neighbor corners. Thus both $a,a'$ meet both corners. The vertex $s$ has four neighbors $v,w,a,a'$ and has a neighbor in the other quadrangle incident to $s$, supplied by a diagonal if that quadrangle is empty and by the third vertex of a face across a boundary edge if it is occupied. Since $s$ has degree five, the face between its edges to $a,a'$ in the occupied quadrangle must contain $aa'$. This edge cuts the remaining interior into two triangles. Both are facial, which fills the quadrangle and gives $a$ degree four. This contradicts the minimum degree.

At most $H$ of the occupied quadrangles can have both corners of degree above five, by counting the two corner incidences of each such quadrangle. Every occupied quadrangle contributes at least two private neighbors of the two poles. The interiors are disjoint, so
$$
2r+3\lceil r/2\rceil\le d+e'+H.
$$
When $r\ge4$, both poles have degree above five and $H\le p-2$, where $p$ counts the vertices of degree above five. For example, $r=24$ would require $48+36\le37+37$ in the order-76 candidate profile.

Fix an allowed largest codegree $r$. For another nonneighbor of degree five, the excess $x$ is at most one, so $x(x+2)=3x$. For another nonneighbor of degree $f>5$, let $b'=\min(e,\lfloor2f/3\rfloor-2)$. For integers $0\le x\le b'$,
$$
x(x+2)\le 3x+b'(b'-1).
$$
Sum the linear terms over the remaining excess budget $d-r$. Add the correction $b'(b'-1)$ for each other vertex of degree above five, allowing adjacent vertices as well since their true contribution is zero. The row vertex and selected pole are excluded. Maximize this bound plus the selected term $r(r-2)$ over the possible choices of pole and codegree. Every vertex of degree five keeps the earlier bound 74. `exceptionalTable` checks the four resulting sums and their strict comparisons with $R(n)$.

## Extension at maximum degree 38

For each vertex $v$ of degree above five, let $h_v$ be the number of its neighbors of degree above five. The quadrangle bound gives $2r+3\lceil r/2\rceil\le d_v+38+h_v$. `chargedRowsTable` checks that subtracting $3h_v$ from the row estimate makes it at most
$$
74+\frac{1592}{11}(d_v-5)-18
$$
for every $6\le d_v\le38$, including a row with no positive excess. For a row with largest codegree $r$, the table uses $h_v\ge(2r+3\lceil r/2\rceil-d_v-38)_+$. When $n\ge443$, the total degree excess $n-12$ requires at least three vertices of degree above five. Their induced planar graph has at most $3p-6$ edges for $p$ such vertices. Thus $\sum_v h_v\le6p-12$ over these vertices, and adding back the charges gives
$$
B\le 74n+\frac{1592}{11}(n-12)-36.
$$
For the shift $u=25/8$ the threshold for $B$ multiplied by $45056n$ is $9904213n^2-102001152n+147197952$. `largeOrders38` checks the strict comparison at all real $n\ge443$.

## Replay and attribution

The two Lean modules check the spectral transfer, fixed numerical bounds and finite profiles. The triangulation, common-neighbor and degree-list reductions are the written proof.

Use Lean 4.35.0, the topic’s pinned Lake project with Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, and a prepared Mathlib cache. From the topic root run `docs/research/degree-five-energy/replay.sh lean/environment`. The script checks the toolchain manifest and admitted target before building and replaying the kernel modules.

Codex (GPT-6) developed the quadrangle constraints, degree estimates and certificate and replayed the two Lean modules. The original research attachment is available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
