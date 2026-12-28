# Positive square energy of maximal planar graphs

## Original statement

Every maximal planar graph $G$ with $n\ge 10$ vertices satisfies $s^+(G)\ge 3n$, where $s^+(G)$ is the sum of the squares of all positive adjacency eigenvalues counted with multiplicity.

## Source or original work

Clive Elphick and William Linz asked how the positive and negative parts compare. Saieed Akbari, Hitesh Kumar, Bojan Mohar, Shivaramakrishna Pragada and Shengtong Zhang proposed the stronger lower bound. Tomás Correia reports partial results for restricted orders, degrees and vertex configurations.

## Definitions and assumptions

Graphs are finite, simple and undirected. A graph is planar if its vertices can be drawn as distinct points of the plane with each edge a simple continuous arc joining its ends. Arc interiors avoid all vertices and one another. A planar graph is maximal planar if adding any missing edge destroys planarity, even allowing a new drawing. The adjacency matrix has entry one for adjacent vertices and zero otherwise.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Section 9. Conjecture 9.5 part (i) on maximal planar graphs

https://arxiv.org/pdf/2506.07264v1

Paper 6b31cd5d05bc58848664e293 / 3 / planar

SHA-256: e00635a7fc8c20349f7dc2355de04f8b9da42d014471870f440a6c3aef0e2f7a

Section 9, page 22, Conjecture 9.5(i)

(i) Let $G$ be a maximal planar graph of order $n \ge 10$. Then $s^+(G) \ge 3n$.
