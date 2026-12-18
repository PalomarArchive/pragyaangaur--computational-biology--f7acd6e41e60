# Exact SAT encoding and lower-bound certificates

## Local cycle criterion

For a row $i$, write $P_i$ and $N_i$ for its positive and negative input sets. The signed arc $j\to i$ is active at a state $x$ precisely when $j$ is an input of $i$ and every other literal in that row is satisfied by $x$. Its sign is negative precisely when $j\in N_i$. This follows by comparing $f_i(x)$ with $f_i(x+e_j)$.

For a directed simple cycle $C$, let $a(i)$ be the predecessor of $i$ on the cycle. Simultaneous activity of all its arcs requires

$$x_j=1\quad(j\in P_i\setminus\{a(i)\}),\qquad x_j=0\quad(j\in N_i\setminus\{a(i)\}),\qquad i\in C.$$

These requirements are satisfiable exactly when no variable receives both values. Thus a global negative cycle is forbidden unless there exists a variable $j$ and two cycle rows, neither with predecessor $j$, requiring opposite values for that variable. This is the delocalizing-triple criterion in Proposition 1 of Ruet (2016). Since a negative closed walk contains a simple negative cycle, it suffices to check simple cycles.

The CNF represents each ordered input by two mutually exclusive Boolean variables $p_{ij},m_{ij}$. For every state, a clause requires some output to differ from the corresponding state coordinate. For every simple cycle, a clause requires an absent edge, an even number of negative edges, or one of the literal conflicts above. Each auxiliary Boolean gate has all directions of its defining equivalence encoded. Therefore, without minimality or symmetry constraints, satisfiability is exactly equivalent to existence of a counterexample.

A negative self-loop is excluded by a unit clause. A single negative loop always localizes because the other literals of its row can be simultaneously satisfied. Positive loops remain allowed in the general encoding. The relabeling constraints order the vertices lexicographically by the number of positive and negative inputs. Any signed network can be permuted to have this order, and the properties in question are permutation invariant.

## Minimal counterexamples

Suppose a counterexample has the smallest possible dimension. Fixing a coordinate whose row is constant to its constant value, or a coordinate with a positive self-loop to zero, preserves the possibility of lifting a fixed point of the restricted system. In the latter case the row is zero throughout the restricted face. Restrictions may turn other rows into constants zero or one. Iteratively fix those coordinates to their forced values and delete them. All remaining rows are conjunctions and their local graphs at each point are the induced subgraphs of the original local graph on the remaining coordinates. Thus the property of having no local negative cycle is inherited. A fixed point of the reduced system would lift to a fixed point of the original. If all coordinates were removed, the values fixed in this process would themselves form a fixed point. Consequently every counterexample of minimum dimension has no positive loop and no constant row.

The global graph of a minimum counterexample must also be strongly connected. Otherwise a source strongly connected component is a proper subsystem with no inputs from outside it. This subsystem has no local negative cycle and, by minimality, has a fixed point. Fix its coordinates to that point and simplify the remaining rows as above. A fixed point of the remaining system lifts to one of the original, contrary to the hypothesis. The CNF enforces strong connectivity by requiring an outgoing edge from each nonempty proper subset. These constraints are used only in the minimum-dimension search.

The optional face constraints follow from the same restriction argument. Fix any nonempty set of coordinates and their values. The restricted system on fewer free coordinates has no local negative cycle and must have a fixed point, after propagating any constants. Therefore some state in the chosen face has no mismatch in any free coordinate. For the optional enhanced symmetry constraints, permuting the vertices other than vertex zero within each equal-degree class permits sorting their input signs in row zero.

## Certified computations

CaDiCaL 3.0.1 produced LRAT refutations of the following deterministic CNFs. The independent checker in Lean's standard library accepted both certificates. Its soundness theorem `Std.Tactic.BVDecide.LRAT.check_sound` establishes unsatisfiability of the CNF when the checker succeeds. The mapping from signed networks to clauses is justified above; the generator is implemented in Python and is not itself formalized in Lean.

| Dimension | Encoding | Variables | Clauses | LRAT actions |
| --- | --- | ---: | ---: | ---: |
| 6 | General with relabeling | 4,365 | 15,824 | 198,904 |
| 7 | Minimum counterexample with relabeling | 18,390 | 64,901 | 2,392,135 |

The six-dimensional general encoding excludes all six-variable and-nets. Tonello, Farcot and Chaouiya exclude dimensions up to five for arbitrary Boolean networks. Any seven-dimensional counterexample would then be a minimum counterexample and satisfy the additional constraints. The second refutation excludes such a network. Together with the 12-dimensional example of Ruet, independently checked in `verify.py`, this gives the rigorous interval $8\leq d_\wedge\leq12$.

The LRAT files are generated by the replay script because their uncompressed sizes are approximately 31 MB and 635 MB. The exact certificate and CNF hashes from the checked runs are recorded in `certificates.json`.

## Further reductions used in anchored searches

A vertex with only positive outgoing edges can be removed by substituting its conjunction into every dependent row. The resulting functions are still conjunctions or constants. A vertex with one literal in its row and only negative outgoing edges can likewise be removed because the negation of a single literal is another literal. These substitutions preserve fixed points. They also preserve the absence of local negative cycles, as follows.

Take a state of the reduced system. Lift it to the original system by setting the deleted coordinate to one if its outgoing edges are positive, or to zero if they are negative. In the reduced system an active edge either has an original literal in the target row or enters the target through the substituted row. In the first case it is active at the lifted state, because all other original literals are satisfied and the deleted coordinate is at the value activating every outgoing edge. In the second case, the original two-edge path through the deleted coordinate is active at the lifted state. Indeed, all the other literals of the substituted conjunction and target conjunction are satisfied. In the negative outgoing case the substituted row is a single literal, so the same conclusion holds with the two signs multiplied. A contradictory substituted row is constant zero and has no active input. If a reduced cycle has negative sign, replacing each of its edges by the corresponding active edge or path produces a negative closed walk in the original local graph. Removing repetitions decomposes that walk into simple cycles, at least one of which must be negative. This contradicts the local condition in the original network. Constant rows can then be fixed and removed as before.

It follows that in a minimum counterexample every vertex has a negative outgoing edge. If its indegree is one, it must also have a positive outgoing edge. The optional `--reduce` constraints implement these necessary conditions.

Ruet's Theorem 1(4), citing the earlier work of Richard and Ruet, states that any fixed-point-free and-net contains a global negative cycle with no internal delocalizing triple. In a counterexample such a cycle needs an external delocalizing triple. Its length $k$ is therefore between two and $n-1$. Relabel the vertices cyclically as $0,\ldots,k-1$ around the cycle and choose the external variable $k$ with positive input to row zero and negative input to row $d$, for some $1\leq d<k$. Every counterexample has such a relabeling. For each pair $(k,d)$ the anchored CNF enforces the cycle edges with odd parity, the absence of internal conflicts, and the two external arcs with their prescribed signs. The permutation symmetry is then used only among vertices outside the anchor. Running all $\sum_{k=2}^{n-1}(k-1)$ cases exhausts the possible anchors without assuming an ordering among the anchored vertices.

For dimension eight, all 21 pairs $(k,d)$ were refuted with the anchored encoding, one-coordinate face constraints and the uniform outgoing-sign reduction above. Every certificate was independently checked with Lean. The case list and hashes are in `certificates-8.json`. Any eight-dimensional counterexample would be minimal after the lower-dimensional refutations, so this proves $9\leq d_\wedge\leq12$.

## Witness search encodings

For the upper-bound search, one may choose a restricted seed and introduce a duplicate variable $y=x_j$. Duplicate every outgoing literal of $j$ into each corresponding row with the same sign. At a fixed point, $y=x_j$ and repeated identical literals do not change the original functions. A localizable negative cycle containing a source $j$ with opposite-signed outgoing edges to its cycle successor and another cycle vertex is then delocalized: if the cycle goes directly from $j$ to its successor, the two duplicate edges impose incompatible values on $y$; if the cycle instead goes through $y$, the two original outgoing edges impose incompatible values on $x_j$. Independent evaluation of every state is required before accepting any expanded witness.

The optional `--base` and `--feedback` encodings choose a small set of base vertices and a topological order for the remaining vertices. They compute the uniquely forced auxiliary values at each base assignment, and require that at least one base row disagrees. These encodings are used for witness searches, as are radius-restricted searches around rejected networks. None of these additional search restrictions is used in the certified lower bounds. The independent verifier tests the complete Boolean state space for every candidate.

An alternative local-graph encoding assigns each vertex a rank and a sign color at each state. Along an active edge ranks do not decrease, and equal ranks require the two colors to agree or disagree according to the edge sign. A directed cycle has constant rank, so its signs must multiply to positive. Conversely, for a graph without negative cycles one can choose a topological rank of its strongly connected components and a consistent color within each component. This encoding is also used only in exploratory searches so far.
