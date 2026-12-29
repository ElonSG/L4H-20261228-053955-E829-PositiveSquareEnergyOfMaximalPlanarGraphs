# Three chains on a triangular bipyramid

The E829 target has frozen baseline
`7f5768313a0d8a009b00a2366af326ea7224cf5c` and target SHA-256
`f6c86ffbd2d56abfa9d2fbe92de79709fd0dc6a0db67dbb0bedc48168f534529`.
Akbari, Kumar, Mohar, Pragada and Zhang state Conjecture 9.5(i) on page 22.
The available catalogue record lists zero proofs and zero disproofs. Correia's
Theorem 2 proves the desired bound at orders 10–14 or at maximum degree at most
10. Theorem 3 gives an asymptotic bound in terms of hub incidence. Issue 2
contains the adjacent-universal-pair family, bipyramids, a capped annular family,
and the scalar shifted-square certificate.
[Frozen target](https://github.com/lean4human/L4H-20261228-053955-E829-PositiveSquareEnergyOfMaximalPlanarGraphs/blob/7f5768313a0d8a009b00a2366af326ea7224cf5c/lean/targets/proposition/Target.lean) · [Original, p. 22](https://arxiv.org/pdf/2506.07264v1#page=22) · [Correia, pp. 1, 3–6](https://zenodo.org/records/25261422/files/planar-sq-energy-brandt.pdf) · [Issue 2](https://github.com/lean4human/L4H-20261228-053955-E829-PositiveSquareEnergyOfMaximalPlanarGraphs/issues/2)

## Construction and bound

Start from the triangular bipyramid, with a base triangle on hubs $0,1,2$
and two nonadjacent apices $3,4$, each adjacent to the three hubs. For each
base edge $i,(i+1)\bmod 3$, stack a new vertex into the face consisting of
that edge and apex $3$. Retain the base edge and recursively stack into the
face containing the edge and the last new vertex. Do this $q$ times per
edge. The result is a sphere triangulation, since each stacking replaces one
triangular face by three. It has $3q+5$ vertices, $9q+9=3(3q+5)-6$
edges and hence is edge-maximal planar by Euler's bound.
For $q\ge2$, its maximum degree is $2q+4$.

Discard the two original apices from the test subspace. The three new
chains induce three disjoint paths $P_q$. Each path is joined to its two
hubs. On the six-dimensional compression spanned by the three hub
directions and the normalized constants on the three paths, the hub block
is $J-I$, the path block is $(2-2/q)I$, and the off-diagonal block is
$\sqrt q(J-I)$ after indexing each path by the hub omitted from its
base edge. Diagonalizing $J-I$ gives one block with hub diagonal $2$
and coupling $2\sqrt q$, and two blocks with hub diagonal $-1$ and
coupling of magnitude $\sqrt q$. Testing on normalized vectors
$(1,1)/\sqrt2$ or $(1,-1)/\sqrt2$ as appropriate gives positive Rayleigh
quotients at least
$$
2\sqrt q+2-1/q,\qquad \sqrt q+1/2-1/q,\qquad \sqrt q+1/2-1/q.
$$

The compression to the zero-mean path spaces is orthogonal to those test
directions. Path bipartiteness and $\operatorname{tr} A(P_q)^2=2(q-1)$
give $s^+(P_q)=q-1$. The largest path eigenvalue is at most $2$ by
the row-sum bound. Interlacing for compression to a codimension-one
subspace retains at least $q-1-4=q-5$ in positive square energy.
Trial matrices supported on pairwise orthogonal subspaces add their trace
objectives. Equivalently, the sum of the positive square energies of the
orthogonal compressions is a lower bound on the full energy.
This follows by taking the positive part of each compressed adjacency
matrix as a diagonal block of the trial matrix in the variational formula
$s^+(A)=\max_{K\succeq0}(2\operatorname{tr}(AK)-\operatorname{tr}(K^2))$.

Consequently, for $q\ge9$,
$$
\begin{aligned}
s^+(G)
&\ge (2\sqrt q+2-1/q)^2+2(\sqrt q+1/2-1/q)^2+3(q-5)\\
&>3(3q+5).
\end{aligned}
$$
The strict arithmetic follows from $\sqrt q\ge3$ and $1/q\le1/9$.
The order starts at 32 and the maximum degree at 22, outside Theorem 2.
Theorem 3 with these three hubs and two exceptional apices gives a
positive surplus only once $2\sqrt{2(3q+5)}>365$.
The planar embedding and this spectral decomposition are written arguments.
They are independent of the integer-trial check below.

## Weighted certificate at order 59

Take $q=18$. The integer walk moments are $(m_2,m_3,m_4)=(342,1014,17826)$.
Writing $N=1014+684t$ and $D=17826+4056t+2052t^2+59t^4$, the scalar
certificate has objective $2cN-c^2D$. The polynomial $177D-N^2$ is
strictly positive. One exact identity with $z=t-19/6$ is
$$
1296(177D-N^2)=13534128(t^2-(19/6)^2)^2
             +135805464z^2-7233768z+10923627.
$$
The last quadratic is positive by separating $3616884(z-1)^2$.
Since $D>0$, completion of the square gives $2cN-c^2D<177$ for every
real $t,c$.

A vertex-dependent trial succeeds. Write $T=\operatorname{diag}(t)$,
$D_w=\operatorname{diag}(w)$ and $M=(A+T)D_w(A+T)^\top$.
Assign shifts $5$ at the three hubs, $4$ at the two original apices and
$3$ at the chain vertices. Assign integer weights $13$ on hubs, $8,0$
on apices $3,4$, and $14,13,\ldots,13,8$ along each chain starting at its
end adjacent to apex $3$. Then
$$
\operatorname{tr}(AM)=45354,\qquad \operatorname{tr}(M^2)=11257705.
$$
Using $K=M/256$ gives $2\operatorname{tr}(AK)-\operatorname{tr}(K^2)
=11963543/65536>177$.
The matrix inequality itself uses the frozen Lean energy definition.
