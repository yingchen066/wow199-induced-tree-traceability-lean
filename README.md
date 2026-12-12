# WOWII Conjecture 199: Induced Trees, Connectivity, and Traceability in Lean 4

**The full conjecture remains open in this repository.** Write $k=\kappa(G)$, $n=|V(G)|$ and $i=\alpha(G)$. Under the original hypotheses, Lean now proves traceability whenever $2n\le 5k+9$ or $3n\le 7k+17$. The earlier $n\le 2k+8$ result continues to apply. The [independent-set argument](paper/independent-closure.md) now keeps every unrequested endpoint when moving disjoint three-vertex paths. Two free neighbors per affected center suffice to clear any pair outside the reserved endpoints.

**Independent leaves and two deletions.** In the [selected counterexample](WOW199.lean), let $F$ consist of all possible leaves of spanning trees with exactly three leaves. If $F$ is independent, every independent set $I$ satisfies $|I|+|I\setminus F|\le |F|$. Thus $F$ is the unique maximum independent set. For every $s\in F$ and every neighbor $x$, the [deletion and contraction argument](paper/leaf-exchange.md) gives $\kappa(G-s)=k$, $\kappa(G-s-x)=k-1$ and $t(G-s-x)=t(G)=k+2$. The first deletion is traceable and the second is not. In any counterexample, a two-path cover with an endpoint outside $F$ requires at least $4k+5$ vertices.

**Moving the leaves of a spanning tree.** In any counterexample, each possible endpoint of a two-path cover has at least $k+2$ distinct nonneighbors such that adding the edge to any one of them gives a spanning path. Given a spanning tree with exactly three leaves, fix two. There are [at least $k+1$ choices for the third](paper/three-leaves.md), allowing the tree to change. In the [counterexample selected below](WOW199.lean), the possible leaves form a dominating set of size at least $k+4$. Given any three forbidden sets of sizes at most $k+3,k+1,k$ respectively, a single spanning tree can be chosen with its three leaves avoiding the corresponding sets. Joining two leaves without adding an edge remains open.

**Adding edges.** The [same counterexample](WOW199.lean) can be chosen so that every strict supergraph $H$ on its vertex set is traceable or has $t(H)\ge\kappa(H)+3$. If $y$ cannot be an endpoint in any two-path cover, then for every nonneighbor $x\ne y$ there are [two disjoint induced trees](paper/edge-forests.md) containing $x$ and $y$ respectively, with no edge between them and total order at least $\kappa(G+xy)+3$. Every common neighbor of $x,y$ has a third neighbor among these trees. The proof minimizes the number of simplicial vertices to retain the prescribed walks when adding edges. This leaves open how to join the paths, including when every vertex is a possible endpoint.

**One graph satisfying the walk and cut restrictions.** [Induction on the independence number](paper/independent-reduction.md) allows the clique blow-up used for double visits, even when it increases the order. If the conjecture fails, [one counterexample](WOW199.lean) has both a two-path cover and the component bounds below. Its simplicial vertices form an independent set and deleting any one of them leaves a spanning path. Let $E$ be the set of possible endpoints over all two-path covers. Each vertex outside $E$ has three pairwise nonadjacent neighbors in $E$. All sets $W$ with $\pi(G-W)\ge |W|+2$ avoid $E$, even when $G-W$ is connected. Joining the two paths remains open.

**Replacing a connected region.** Complete its external neighborhood to a clique and replace the region by independent vertices with that common neighborhood. If the far side is nonempty and the number of new vertices is at most half the maximum induced tree order inside the region, rounded up, [connectivity cannot drop and maximum induced tree order cannot increase](paper/region-replacement.md). Write $\pi$ for the minimum number of vertex-disjoint paths covering a graph. In a [minimum-order counterexample](WOW199.lean), if a cut $W$ leaves at least two components and $\pi(G-W)\ge |W|+2$, then every nonsingleton component $D$ has $\pi(D)\ge3$ and $\kappa(D)+3\le t(D)\le 2\pi(D)-2$. Restoring a spanning path in the original graph remains open.

**Path covers and the number of missed vertices.** In any finite simple graph admitting a cover by two disjoint paths, minimize the order $m$ of the second path and put $p=n-m$. If $m\ge3$, then $n\ge4k$. If $k\ge4$ and $n\le3k+3$, [there is a path missing at most one vertex](WOW199.lean). The [proof](paper/two-paths.md) fixes one end of the shorter path and counts contacts of all possible other ends at once. It needs no induced-tree bound. For WOWII 199, [the sharper two-path reduction](WOW199.lean) retains $2p\ge5k+4$ and requires $p\ge3k+2$ for $m=2$ or $p+6\ge4k+\min(m,5)$ for $m\ge3$. The case $m=1$ remains possible.

**A packing test on the original graph.** For a maximum independent set $I$, let $S=V(G)\setminus I$ and $H=\{x\in S:k+|N(x)\cap I|>|S|\}$. If $2n\le 5k+13$ or $2n\le 2k+3i+1$, [traceability follows](WOW199.lean) whenever there are $b$ vertex-disjoint three-vertex paths with ends in $I$, centers in $S\setminus H$ and $|H|+1+b\ge i$. [The proof](paper/strict-closure.md) gives a stronger completion inequality and checks all degrees in the input graph. Existence of the required packing beyond the uniform bound is open.

**Using several omitted vertices at once.** Under the original hypotheses, [a longest path](WOW199.lean) has order $p\ge\min\{n,\lceil(5k+4)/2\rceil\}$. For arbitrary connected graphs, if $p<n$, $2p\le 5k+2$ and $i\le n-p+k+1$, all omitted vertices have the same $k$ neighbors. [The proof](paper/joint-replacements.md) combines replacement chains from different vertices and uses a common replacement position to insert two vertices while removing one.

**Edges missed by longest paths.** In any finite connected graph, [a longest path missing both ends of an edge](WOW199/OutsideOrder.lean) has order at least $3k+2$. Thus every longest path meets every edge if $n\le3k+3$. If the smallest exterior component over all longest paths has order at least three, a longest path has order at least $4k+3$. The [proof](paper/longest-exterior.md) counts the shortest gaps by modifying the cut that separates the exterior from the path.

**A local restriction on minimum-order counterexamples.** [The neighborhood proof](paper/local-deletions.md) splits a shortest spanning walk at the first and last visits to its repeated vertex. If a counterexample exists, a minimum-order one can be chosen in which each vertex either has a traceable deletion, has a neighbor with a traceable deletion, or has a four-cycle in the complement of its neighborhood. The [reduction](WOW199.lean) `wow199_local_deletion_reduction` retains the deletion and contraction conditions below.

**Maximum induced trees touch.** In every finite connected graph, two maximum induced trees intersect or have an edge between them. The [proof](paper/tree-contact.md) gives a bound for any two disjoint induced trees without a joining edge. Under the WOW hypotheses with $k\ge2$, deleting $s$ vertices to leave at least two components gives $\sum_C\lceil t(C)/2\rceil\le s+1$. For any putative counterexample, deleting $s$ vertices to leave a forest with $o$ odd components forces $n+o\le3s+2$. In particular [`wow199_traceable_of_large_forest`](WOW199.lean) settles the conjecture if some induced forest has order $f$ with $3f>2n+2$.

**Deletion and contraction.** An [independent reduction](paper/deletion-contraction.md) by induction on the order gives two cases. A minimum-order counterexample either admits a path omitting one vertex or satisfies $t(G)=k+2$, $t(G-x)=t(G)$ and $\kappa(G-x)=k-1$ for every $x$. In the latter case each edge lies in a common minimum vertex cut or joins the degree-three vertices of an induced bull. The [Lean theorem](WOW199.lean) is `wow199_deletion_reduction`. Both cases remain open.

**Reduction to joining two paths.** [`wow199_two_path_reduction`](WOW199.lean) reduces the full conjecture to graphs covered by two disjoint paths of orders $p,m$ with $1\le m$, $3m+1\le n$, $2p\ge n+2k$ and $p\ge L(k)$, where $L$ is given below. The [proof](paper/two-paths.md) selects a minimum second path and counts gaps between the positions where its endpoints could be inserted. The first three bounds hold in every nontraceable graph with a spanning tree consisting of three arms. They leave open whether the two paths can always be joined under the induced tree hypothesis.

**Reduction to a spanning tree with three arms.** [The general conjecture is equivalent](WOW199.lean) (`wow199_three_arm_reduction`) to its restriction to graphs with three nonempty paths meeting at a common center $x$ and otherwise disjoint, together covering all vertices. One of the paths must also end next to $x$, and $x$ may be required to be the center of an induced claw. The [proof](paper/double-visits.md) first completes neighborhoods and then replaces vertices by cliques. If a counterexample exists, one exists in which **every nonsimplicial vertex** can be visited exactly twice by a spanning walk that visits all other vertices once. The new graph may have more vertices. Eliminating these walks' repeated visits remains open.

**Small separating sets.** If $c(G-S)\ge s=|S|\ge2$, [`wow199_traceable_of_small_cut`](WOW199.lean) proves traceability for $3s\le4k+1$ and $2s+2<3k$ together. The [proof](paper/small-equality.md) assigns distinct entrances, counts viable exits and orders the components by a directed path. For $k\ge9$ the first inequality implies the second.

**The conjecture holds whenever $c(G-S)\ge |S|\ge 2k$.** The [boundary proof](paper/boundary-cut.md) handles $c(G-S)=|S|=2k$ with arbitrary edges inside $S$ and nonuniform attachments to its components. The proof keeps all contacts of two cut vertices, finds an alternating Hamiltonian cycle and opens it so that each clique needs at most one prescribed endpoint.

**The conjecture holds whenever an independent set covers at least half the graph**, with no upper bound on its size and arbitrary edges in its complement. The [weighted overlap proof](paper/equality-cut.md) shows that $c(G-S)<|S|$ for every $|S|>2k$ when $k\ge4$. Applied to the complement of an independent set of size $n/2$, this reduces the entire balanced case to the [uniform closure proof](paper/balanced-closure.md). The earlier separate cases for $(k,|I|)=(4,8),(5,9)$ are direct corollaries.

**Weighted cuts.** Let $S$ have size $s$ with $c=c(G-S)\ge2$, and assume $k\ge2$. For each component $C$, take the minimum, over its neighbors $x\in S$, of the maximum number of vertices of $C$ that induce a tree together with $x$. The [sum of these minima](paper/weighted-cut.md) satisfies
$$W\le\min\left\{(1+1/k)s,\ (1-1/k)s+4-6/(k+2),\ s+1\right\}.$$
In particular, at most $s+1-c$ components are non-cliques. Unit weights give the corresponding bound on $c$ itself.

For a putative counterexample, [`wow199_separator_matching`](WOW199.lean) starts with any separating set $R$. It gives a superset $S$ with $s-c\le|R|-c(G-R)$ whose deletion leaves components without cut vertices. At most $\lfloor(s-c+1)/2\rfloor$ of them lack a spanning path starting next to some vertex of $S$. Even when matching **all** components to distinct neighbors in $S$, at most $s-c$ components need fail to have a spanning path starting next to the assigned neighbor. The ordering problem remains open in general.

**Longer paths.** Write $L(k)=2k+4$ for $k\le8$, $2k+5$ for $9\le k\le15$ and $2k+6$ for $k\ge16$. The [endpoint and exterior count](paper/endpoint-weight.md) proves the existence of a path on at least $\min(n,L(k))$ vertices. A Hamiltonian part can be joined to a complementary traceable part of order less than $L(k)$.

A hypothetical counterexample is 1-tough and has a spanning 2-regular subgraph. Every such subgraph must have at least three cycles. For exactly three cycles, either $2n\ge3L(k)$ or one cycle has at least $2k+2$ vertices. The [path extension argument](paper/tight-cuts.md) also handles arbitrarily many cycles under a common neighborhood condition. That condition remains to be established or bypassed in general.

The conjecture also holds whenever **deleting one vertex leaves a bipartite graph**, with arbitrary edges from the deleted vertex to both sides. Read the Chinese supplements on [fixed-endpoint rotations](paper/fixed-endpoint.md), [one-vertex deletion](paper/apex-bipartite.md), [independent sets and path packing](paper/independent-closure.md) and [cuts and 2-factors](paper/tight-cuts.md). The [collected Lean theorem](WOW199.lean) `wow199_counterexample_constraints` applies to every putative counterexample, without a minimality assumption.

Machine-checked Lean 4 (`v4.36.0` + Mathlib4 `fc4f59e5`) formalization of original structural traceability theorems resolving **Written on the Wall II Conjecture 199** (Graffiti.pc, January 12, 2006) for:
1. **All finite connected graphs with $\kappa(G) \le 3$** (`WOW199.conjecture199_of_vertexConnectivity_le_three`), AND
2. **A comprehensive suite of major graph classes across every $\kappa(G) \ge 1$**:
   - **All claw-free graphs** (`WOW199.wow199_clawFree_complete` for all $\kappa \ge 1$; `WOW199.wow199_clawFree_isHamiltonian` for all $\kappa \ge 2$; plus unconditional **Zhan–Ryjáček 7-connected claw-free Hamiltonicity** `WOW199.clawFree_sevenConnected_isHamiltonian` with zero `tree(G)` assumption),
   - **All connected split graphs** (`WOW199.split_wow199_complete`),
   - **All connected non-uniform nested / $C_4$-free / chordal clique-star graphs** (`WOW199.nestedCliqueStar_wow199_complete`, `c4FreeCliqueStar_wow199_complete`, `chordalCliqueStar_wow199_complete`), plus **small-cut ($|S| \le \frac{3}{2}\kappa$) scattering-1 and inductively contractible general chordal graphs** (`WOW199.chordal_scattering_one_le_3k_div_2_traceable`, `chordal_inductively_contractible_wow199_complete`, and Clique-Hall path-cover engine `clique_hall_pathCover_traceable`),
   - **All connected quasi-split matching-deleted and bounded non-degree clique graphs** ($G[S] = K_s - M$ or non-degree $\le d$ with $|S| \ge |I| + 4d + 1$ or $|S| \ge 2\kappa + 8d + 3$, $\operatorname{disjNonAdj}(G, S) = 0$: `WOW199.quasiSplit_matching_wow199_complete`, `quasiSplit_boundedNonDeg_wow199`, `quasiSplit_boundedNonDeg_largeS_wow199`, plus exact $K_s - P_3$ obstruction `not_cliqueCompletion_lifting_P3`),
   - **All connected graphs that become bipartite after deleting one vertex** (`WOW199.wow199_traceable_of_vertex_deletion_bipartite`),
   - **All connected bipartite graphs** (`WOW199.bipartite_wow199_complete`, plus Hamiltonicity when $|A| = |B| \ge 2$),
   - **All connected interval graphs** (`WOW199.interval_wow199_complete`, via constructive Keil greedy-path duality),
   - **All connected cographs / $P_4$-free and complete multipartite graphs** (`WOW199.cograph_wow199_complete`, `WOW199.completeMultipartite_wow199_complete`, via Seinsche–Jung duality), and
   - **All arbitrary-diameter tree clique-blowups $T[w]$** (`WOW199.tree_cliqueBlowup_wow199_complete`, via exact induced-tree blow-up invariance),

together with **unconditional all-$\kappa$ general-graph traceability for $\alpha(G) \le \kappa(G) + 3$** (`WOW199.wow199_traceable_of_alpha_le_kappa_add_three`) and **$|V(G)| \le 2\kappa(G) + 8$** (`WOW199.wow199_traceable_of_card_le_two_kappa_add_seven`, `wow199_traceable_of_card_le_two_kappa_add_eight`, strictly surpassing Jung's sharp 1-tough-join threshold $2\kappa + 5$ by $3$), **Universal Toughness** (all $\kappa \ge 1$), the **General-Separator Plotkin Defect Inequality**, the **Universal Non-Clique & Weighted Branch-Weight Bounds**, **Universal-Vertex Bigalke–Jung Hamiltonicity** ($\alpha \le \kappa + 2$), **Tight Scattering-1 & Extended Balanced-Partition Traceability** (including $(\kappa = 5, |I| = 9)$ and $(\kappa = 4, |I| = 8)$ via Strict Hall Expansion), **Generalized Bauer–Broersma–Veldman Impossibility** (all $\kappa \ge 3$), the **All-$\kappa$ $m = 1$ Structural Suite & Universal $\operatorname{sc} \le 1$ $\operatorname{tree} \ge \kappa + 4$ Barriers**, and explicit infinite sharpness families ($M_m$, $G_k$ traceable-yet-non-Hamiltonian split graphs for all $k \ge 4$, cycle-blowup graphs $C_L(t; m)$ proving Universal Toughness slope $1$ is asymptotically sharp, and $K_s - P_3$ Jung-net graphs).

All definitions match `FormalConjectures/WrittenOnTheWallII/GraphConjecture199.lean` and `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/{Connectivity,LargestInducedTree}.lean` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) verbatim, compiled across **184 files / 168,723 lines** with `0 sorry` outside `Challenge.lean`, `0` custom axioms, `0 native_decide`, `0 maxHeartbeats` overrides, and `0` compiler warnings.

## Target Conjecture & Scope Disclosure

**WOWII Conjecture 199** (DeLaViña / Graffiti.pc, 2006) states:
> For every finite simple connected graph $G$ on $n > 1$ vertices, if $\operatorname{tree}(G) - 2 \le \kappa(G)$, then $G$ has a Hamiltonian path.

Any counterexample would be a **1-tough** graph satisfying all of the following conditions, with $k=\kappa(G)$.

- $k\ge4$, $\operatorname{tree}(G)\ge6$, $|V(G)|\ge2k+9$, and $k+4\le\alpha(G)<|V(G)|/2$.
- $2n\ge5k+10$, $3n\ge7k+18$, $3k+2i+2\le2n$ and $2k+5i\le3n+2$.
- $(k+2)(2k-1)i\le (k+2)(k-1)n+(4k+2)k$.
- Every $S$ with $c(S)=|S|\ge2$ has $k<|S|<2k$ and contains a vertex touching $k+1$ components. When $k\ge9$, $3|S|\ge4k+2$. All but at most one component are cliques, each with some $x\in S$ adjacent to its entire vertex set.
- Every $k$-vertex deletion leaves strictly fewer than $k$ components. Every nonempty independent set has strictly more neighbors than vertices.
- The graph satisfies `SatisfiesTwoFactorCriterion` and has a 2-factor (`HasTwoFactor`). It admits no partition into two Hamiltonian parts. If one part is Hamiltonian and the other traceable, the latter has at least $L(k)$ vertices.
- The graph has an induced claw and an induced $P_4$, has no universal vertex, and lies outside the resolved graph classes below.

The Lean proofs cover the following cases.

- **Independent sets and equality cuts.** [`wow199_traceable_of_half_independent`](WOW199.lean) applies to $2|I|\ge n$. For $k\ge4$, [`wow199_equality_cut_size`](WOW199/EqualityCut.lean) gives $|S|\le2k$ whenever $c(G-S)=|S|$. Theorem [`wow199_traceable_of_cut_no_full_row`](WOW199/MinimumCut.lean) handles such cuts of size at least two where each deleted vertex touches at most $k$ components. The proof forces both ends of a path through a bipartite Hamiltonian cycle.
- **The boundary at twice the connectivity.** [`wow199_traceable_of_large_cut`](WOW199.lean) combines the previous strict inequality for larger cuts with [`wow199_traceable_of_boundary_equality`](WOW199/BoundaryCut.lean). In the boundary case with $k\ge4$, more than $k$ vertices of $S$ meet $k+1$ components, and every component is a clique.
- **Ordering the components.** [`clique_exit_count`](WOW199/ExitPaths.lean) gives at least $k-1$ exits after prescribing an entrance to a clique. [DirectedCount](WOW199/DirectedCount.lean) proves the requisite path and cycle theorems. For $k\ge4$ and $c(G-S)=s=|S|\ge2$, [SmallEquality](WOW199/SmallEquality.lean) proves traceability for $3s\le4k+1$ if all components are cliques and for $2s+2<3k$ if any component is a non-clique.
- **Structure of equality cuts.** If $k\ge4$ and $c(G-S)=|S|\ge2$, any two components either have a common neighbor touching $k$ components or one has a neighbor touching $k+1$ components. The [pair and attachment theorems](WOW199/EqualityPair.lean) and their [proof](paper/equality-cut.md) also give a neighbor with branch weight at most two for each component.
- **Weighted incidence bounds.** [`wow199_weighted_cut`](WOW199/WeightedCut.lean) allows any natural weight per component supported at every incident cut vertex. [`wow199_nonclique_budget`](WOW199/MatchedCut.lean) counts each non-clique twice and each non-clique whose contacts all have branch weight at least three a third time.
- **Paths in separated components.** [`wow199_heavy_component_count`](WOW199/BranchCount.lean) bounds the number of components for which every contact has branch weight at least three. With $2\le c(G-S)\le|S|$ and $k\ge4$, the bound is $|S|-c(G-S)$. In a counterexample, any equality cut extends to one with a specified choice of entrance in each component, by [`wow199_maximal_equality_paths`](WOW199/MaximalCut.lean).
- **Three cycles.** Given a spanning 2-factor with at most three cycles, each of order at most $2k+1$, [`wow199_traceable_of_three_cycle_factor_bound`](WOW199.lean) proves traceability for $2n<3L(k)$. The integer upper bounds on $n$ are $3k+5$, $3k+7$ and $3k+8$ in the three ranges of $k$.
- **Any number of cycles.** Choose an edge $uv$ and a spanning 2-factor. For each cycle $C$ containing neither endpoint, count the vertices outside $C$ with no neighbor on $C$. If each count is at most $k+1$, [`wow199_traceable_of_factor_avoidance`](WOW199.lean) applies. [`wow199_traceable_of_part_avoidance_bound`](WOW199.lean) allows a traceable initial union and a weaker condition based on degeneracy of the complement.
- **Long paths and cycle splicing.** [Variable prefixes](WOW199/EndpointPrefix.lean) and [weighted branch counting](WOW199/EndpointDegree.lean) extend the [fixed-endpoint rotations](paper/fixed-endpoint.md). The [new proof](paper/endpoint-weight.md) yields [`wow199_long_path_bound` and `wow199_traceable_of_cycle_and_path_bound`](WOW199.lean).
- **Bipartite after one vertex deletion.** [The proof](paper/apex-bipartite.md) uses equality in the induced-tree bound, double counting of neighborhood differences and bipartite closure. There is no order bound in the theorem.
- **Linear order bounds via path closure and packing.** Theorems [`wow199_traceable_of_two_card_le_five_kappa_add_nine` and `wow199_traceable_of_three_card_le_seven_kappa_add_seventeen`](WOW199.lean) give the two new order bounds above. More generally, [`wow199_traceable_of_independent_order`](WOW199/JoinBound.lean) works with any independent set of size $j$ satisfying $3n+3\le 2k+5j$, or satisfying both $j\ge k+4$ and $2n\le3k+2j+1$.
- **Every nonempty cut with $c(G-S)=|S|+1$**, with arbitrary edges inside $S$ and arbitrary order. This includes every graph with an independent set larger than half its order. They also cover $c(G-S)=|S|=k$ for $k\ge4$, and the smaller values of $k$ are already settled.
- The entire **$\kappa(G) \le 3$** regime for all finite connected graphs (proving that every 2-connected graph with $\operatorname{tree}(G) \le 4$ and every 3-connected graph with $\operatorname{tree}(G) \le 5$ is traceable, advancing both `formal-conjectures` PR `#8949` ($\kappa \le 1$) and our Palomar-registered $\kappa \le 2$ baseline to $\kappa \le 3$).
- **All general graphs with $\alpha(G) \le \kappa(G) + 3$ or $|V(G)| \le 2\kappa(G) + 8$** across **all** $\kappa(G) \ge 1$ (`wow199_traceable_of_alpha_le_kappa_add_three`, `wow199_traceable_of_card_le_two_kappa_add_seven`, `wow199_traceable_of_card_le_two_kappa_add_eight`), alongside extended balanced-partition closures including $(\kappa = 5, |I| = 9)$ and $(\kappa = 4, |I| = 8)$.
- **All claw-free graphs** (`wow199_clawFree_complete` / `_isHamiltonian`, plus unconditional `clawFree_sevenConnected_isHamiltonian`), **split & non-uniform nested / $C_4$-free / chordal clique-stars**, **small-cut scattering-1 & inductively contractible chordal**, **quasi-split $K_s - M$ & bounded non-degree**, **bipartite**, **interval**, **cograph / complete multipartite**, and **arbitrary-diameter tree clique-blowups** across **all** $\kappa(G) \ge 1$.
- Sharp general-$\kappa$ structural, impossibility (generalized BBV for $\kappa \ge 3$, $m = 1$ structural suite, $\operatorname{sc} \le 1$ $\operatorname{tree} \ge \kappa + 4$ barriers), and asymptotic toughness-sharpness theorems valid for all finite connected graphs with $\kappa(G) \ge 1$.

The earlier manuscript covers the results through Stage 6 in [`paper/main.tex`](paper/main.tex) / [`paper/main.pdf`](paper/main.pdf). The [equality cut proof](paper/equality-cut.md), [balanced closure proof](paper/balanced-closure.md), [cut and factor proofs](paper/tight-cuts.md), [path packing proof](paper/independent-closure.md) and [one-vertex deletion proof](paper/apex-bipartite.md) extend that manuscript.

## Headline Theorems

### 1. Complete All-$\kappa$ Split-Graph & General-Graph $\kappa(G) \le 3$ Resolutions (`WOW199.lean` & `WOW199/`)

1. **`WOW199.split_wow199_complete`** (*Complete All-$\kappa$ Split-Graph Resolution of WOWII #199*):
   For **every** $\kappa(G) \ge 1$, every finite simple connected split graph $G = (K, I)$ on $n > 1$ vertices satisfying $\operatorname{tree}(G) - 2 \le \kappa(G)$ has a Hamiltonian path — with zero restrictions on $\kappa(G)$, $|K|$, or $|I|$. Proved via the **Linear-Forest 1-Swap Theorem** (`WOW199.split_linearForest_oneSwap`), **Cross-Distance & Concave-Chord Double-Counting** (`WOW199.split_cross_sum_le`, `split_phi_k_bound`, `split_phi_r_bound`, `split_cross_concave_chord_bound`), a single Woodall Hopping step at $u^* = \arg\max_{u \in I} d_K(u)$, and an exact 3-stage symbolic polynomial contradiction (`nlinarith` for all $\kappa \ge 15$ plus kernel `decide` for $4 \le \kappa \le 14$).
2. **`WOW199.conjecture199_of_vertexConnectivity_le_three`** (*Full $\kappa(G) \le 3$ Resolution of WOWII #199*):
   Every finite simple connected graph $G$ on $n > 1$ vertices with $\kappa(G) \le 3$ and $\operatorname{tree}(G) - 2 \le \kappa(G)$ has a Hamiltonian path.
3. **`WOW199.largestInducedTreeSize_le_five_traceable`** (*3-Connected $\operatorname{tree}(G) \le 5$ Traceability*):
   Every 3-connected graph $G$ with $\operatorname{tree}(G) \le 5$ (equivalently forbidding all six 6-vertex trees $\{P_6, K_{1,5}, S_{1,3}, S_{2,2}, S(3,1,1), S(2,2,1)\}$) has a Hamiltonian path.
4. **`WOW199.universal_toughness` & `WOW199.universal_toughness_odd_kappa`** (*Universal Toughness & Sharp Odd-$\kappa$ Parity Toughness, All $\kappa \ge 1$*):
   For every connected graph $G$ ($n > 1$) with $\operatorname{tree}(G) - 2 \le \kappa(G)$ and **every** vertex subset $S \subseteq V(G)$ (not necessarily a clique), $c(G - S) \le |S| + 1$; if $S \ne \emptyset$ and $s_+(S) < \kappa(G)$ or $s_+(S) \ge 2\kappa(G)$ (or $\kappa(G)$ is odd and $s_+(S)(\kappa(G) + 1) > 2\kappa(G)^2 - \kappa(G) + 1$), then $c(G - S) \le |S|$. At $\kappa = 3$, only $s_+ \in \{3, 4\}$ can achieve $c(G - S) = |S| + 1$ (sharp for $K_{3,4}$ and $K_{4,5} - M_4$).
5. **`WOW199.bigalke_jung_universal_hamiltonian` & `WOW199.wow199_traceable_of_alpha_le_kappa_add_two`** (*Universal-Vertex Bigalke–Jung & All-$\kappa$ $\alpha \le \kappa + 2$ Traceability*):
   Every 1-tough graph $H$ with $\kappa(H) \ge 3$, $\alpha(H) \le \kappa(H) + 1$, and a universal vertex is Hamiltonian. Via $G \vee K_1$, every 2-connected graph $G$ with scattering number $\le 1$ and $\alpha(G) \le \kappa(G) + 2$ is traceable; in particular, WOWII #199 holds for **all** $\kappa(G) \ge 2$ whenever $\alpha(G) \le \kappa(G) + 2$.
6. **`WOW199.clawFree_p6Free_isHamiltonian`** (*Broersma–Veldman 1990 & Claw-Free $\kappa = 3$ WOWII #199*):
   Every 2-connected $\{K_{1,3}, P_6\}$-free graph ($n \ge 3$) is Hamiltonian, immediately yielding claw-free WOWII #199 Hamiltonicity for $\kappa = 3$.
7. **`WOW199.openNonHamSplitGraph_spec`** (*Exact Traceability-vs-Hamiltonicity Boundary on Split Graphs, All $\kappa \ge 4$*):
   For every $k \ge 4$, `openNonHamSplitGraph k` is an explicit connected split graph $G_k = (K_k, I_k)$ on $3k + 3$ vertices with $|K_k| = 2k$, $|I_k| = k + 3$, $\kappa(G_k) = k$, and $\operatorname{tree}(G_k) = k + 2$ that is **traceable** yet **not Hamiltonian**. Together with `WOW199.split_wow199_complete`, this establishes that WOWII #199 holds unconditionally for all split graphs and is sharp: it cannot be strengthened to Hamiltonicity.
8. **`WOW199.bipartite_wow199_complete`, `WOW199.interval_wow199_complete`, `WOW199.cograph_wow199_complete`, `WOW199.completeMultipartite_wow199_complete`, `WOW199.uniformCliqueStar_wow199_complete`, `WOW199.tree_cliqueBlowup_wow199_complete`** (*Complete All-$\kappa$ Non-Split Class Resolutions & Clique-Separator Quotient Theory*):
   Full all-$\kappa$ resolutions of WOWII #199 for bipartite graphs (Hamiltonian when $|A| = |B| \ge 2$), interval graphs (self-contained Keil greedy-path / backward-closure duality), cographs / $P_4$-free and complete multipartite graphs (Seinsche cotree + Jung path-cover duality), uniform clique-star chordal graphs (via `cliqueSeparator_quotient_traceable` and `cliqueSeparator_piece_wow199`), and arbitrary-diameter tree clique-blowups $T[w]$ (via `cliqueBlowup_tree_eq`).
9. **`WOW199.generalSeparator_plotkin_bound`, `WOW199.nonClique_component_nbhd_bound`, `WOW199.scattering_one_small_cut_all_cliques`, `WOW199.wow199_traceable_of_tight_scattering_one`, `WOW199.wow199_traceable_of_card_le_two_kappa_add_five`** (*All-$\kappa$ General-Graph Structural Bounds & Jung $|V| \le 2\kappa + 5$ Order Threshold*):
   Exact Plotkin defect inequality $|S|\cdot 2c(G - S) \le |S|(|S| + 2\kappa + 1) + \operatorname{disjNonAdj}(G, S)$, universal non-clique branch bound $|M_S(x)| + |M_S^{\mathrm{nc}}(x)| \le \kappa + 1$ (forcing all components to be cliques for every scattering-1 cut with $1 \le |S| < 2\kappa$), tight scattering-1 traceability ($2|I| = |V| + 1, |I| \le 2\kappa$), and unconditional traceability for all graphs with $|V(G)| \le 2\kappa(G) + 5$.
10. **`WOW199.not_universal_cliquePlotkin_general_sep` & `WOW199.not_universal_sublinear_toughness`** (*Asymptotic Sharpness of Universal Toughness Slope $1$ via Cycle Blow-Ups $C_L(t; m)$*):
    Disproves $2c(G - S) \le |S| + 2\kappa + 1$ for general separators via the explicit 115-vertex WOWII #199 graph $C_5(12; 11)$ ($110 > 109$), and proves that for **every** rational slope $p/q < 1$ and **every** $C \in \mathbb{N}$, there exists a connected WOWII #199 graph $G$ and separator $S$ with $q\,c(G - S) > p|S| + q C\kappa(G)$.
11. **`WOW199.clawFree_sevenConnected_isHamiltonian`, `WOW199.wow199_clawFree_isHamiltonian`, & `WOW199.wow199_clawFree_complete`** (*Complete All-$\kappa$ Claw-Free Resolution & Unconditional Zhan–Ryjáček $\kappa \ge 7$ Hamiltonicity*):
    Proves from first principles (self-contained Nash-Williams–Tutte 2-tree packing, Jaeger leaf-peeling collapsibility, Hierholzer / Harary–Nash-Williams lifting) that every 7-connected claw-free graph is Hamiltonian with no `tree(G)` assumption, and resolves WOWII #199 for **all** claw-free graphs across every $\kappa(G) \ge 1$ (Hamiltonian for all $\kappa(G) \ge 2$).
12. **`WOW199.wow199_traceable_of_balanced_indep` & `WOW199.wow199_traceable_of_card_le_two_kappa_add_six`** (*All-$\kappa$ Balanced-Partition Traceability & Order Threshold $|V(G)| \le 2\kappa(G) + 6$*):
    Resolves WOWII #199 for arbitrary general graphs with $|V(G)| \le 2\kappa(G) + 6$ across all $\kappa(G) \ge 1$, strictly surpassing Jung's sharp 1-tough-join threshold $2\kappa + 5$.
13. **`WOW199.nestedCliqueStar_wow199_complete`, `WOW199.c4FreeCliqueStar_wow199_complete`, & `WOW199.chordalCliqueStar_wow199_complete`** (*Complete All-$\kappa$ Non-Uniform Nested / $C_4$-Free / Chordal Clique-Star Resolution*):
    Strictly generalizes `split_wow199_complete` and `uniformCliqueStar_wow199_complete` to arbitrary component bag sizes $|D_j| \ge 1$ and arbitrary non-uniform nested attachments via exact $K_2$-reduction, Case A collapse, hybrid linear-forest 1-swap, and 3-stage cross-distance elimination.
14. **`WOW199.quasiSplit_matching_wow199_complete` & `WOW199.not_wow199_of_generalized_BBV`** (*All-$\kappa$ Quasi-Split Matching-Deleted Cliques & Generalized BBV Impossibility*):
    Resolves WOWII #199 for all quasi-split graphs $G[S] = K_{|S|} - M$ with $\operatorname{disjNonAdj}(G, S) = 0$ (and `quasiSplit_matching_high_deg_wow199_complete`), and proves that no generalized Bauer–Broersma–Veldman construction ($m \ge 2|T| + 3$) can satisfy WOWII #199 for any $\kappa(G) \ge 3$.
15. **`WOW199.wow199_traceable_of_alpha_le_kappa_add_three`, `WOW199.wow199_traceable_of_card_le_two_kappa_add_seven`, & `WOW199.wow199_traceable_of_card_le_two_kappa_add_eight`** (*Unconditional All-$\kappa$ General-Graph $\alpha \le \kappa + 3$ & $|V| \le 2\kappa + 8$ Closures*):
    Resolves WOWII #199 for **every** finite connected nontrivial graph across all $\kappa(G) \ge 1$ whenever $\alpha(G) \le \kappa(G) + 3$ (advancing Bigalke–Jung $\alpha \le \kappa + 2$ via Case C, Case A, Subcase B1, $c(H - V(C)) = 1$ via `TwoCompCore`, `b2_exists_caseA`, and 8-step `b2_not_caseA`), and combines this with Strict Hall Expansion (`balanced_strict_hall_expansion`) and unconditional balanced-partition closures at $(\kappa = 5, |I| = 9)$ and $(\kappa = 4, |I| = 8)$ (`wow199_traceable_of_balanced_indep_extended`) to push the general-graph order threshold to $|V(G)| \le 2\kappa(G) + 8$.
16. **`WOW199.chordal_scattering_one_le_3k_div_2_traceable`, `WOW199.universal_branch_weight_bound`, `WOW199.chordal_inductively_contractible_wow199_complete`, & `WOW199.clique_hall_pathCover_traceable`** (*General All-$\kappa$ Chordal Structural Closures, Contractions, & Clique-Hall Path Cover*):
    Closes small-cut ($2|S| \le 3\kappa$) scattering-1 chordal graphs, proves the universal weighted branch-weight law $\sum_C \mathrm{bw}_S(x, C) \le \kappa + 1$, establishes twin-simplicial peeling, universal-pass component contraction, and min-cut star replacement (`chordal_universal_component_contraction`, `chordal_min_cut_star_replacement`), and supplies the Clique-Hall path-cover traceability engine.
17. **`WOW199.quasiSplit_boundedNonDeg_wow199`, `WOW199.quasiSplit_boundedNonDeg_largeS_wow199`, & `WOW199.not_cliqueCompletion_lifting_P3`** (*Bounded Non-Degree Quasi-Split & Exact $K_s - P_3$ Obstruction*):
    Extends quasi-split traceability to arbitrary non-degree $\le d$ inside $S$ whenever $|S| \ge |I| + 4d + 1$ or $|S| \ge 2\kappa + 8d + 3$ (via `digraph_hamCycle_of_nonDeg_le`), and proves exact sharpness of clique-completion lifting at $K_s - P_3$ (`d = 2`) for every $k \ge 2$.
18. **`WOW199.allKappa_no_disjoint_maxNbhd`, `WOW199.allKappa_m1_two_tough`, `WOW199.allKappa_m1_simultaneous_two_matching`, `WOW199.sc1_separatorJoin_tree_ge_kappa_add_four`, & `WOW199.generalizedJung_split_tree_ge_kappa_add_four`** (*All-$\kappa$ Disjoint Max-Neighborhood, $m = 1$ Suite, & Universal $\operatorname{sc} \le 1$ $\operatorname{tree} \ge \kappa + 4$ Barriers*):
    Proves the disjoint max-neighborhood obstruction (sharp at $m = k - 1$), the complete all-$\kappa$ $m = 1$ fiber/quotient/toughness/2-matching suite, $\alpha \ge \pi + 1$ for connected $\pi \ge 2$ graphs, and universal $\operatorname{tree}(G) \ge \kappa(G) + 4$ barriers ruling out all $\operatorname{sc} \le 1$ separator-join and generalized Jung split constructions.

### 2. Palomar v0.4 Baseline Interface (`Challenge.lean` / `Solution.lean`, Preserved Verbatim)

All seven original Palomar-compared theorems remain untouched in [`Challenge.lean`](Challenge.lean) and proved without `sorry` in [`Solution.lean`](Solution.lean):
- `WOW199Challenge.conjecture199_of_vertexConnectivity_le_two`
- `WOW199Challenge.largestInducedTreeSize_le_four_traceable`
- `WOW199Challenge.clawFree_p5Free_isHamiltonian`
- `WOW199Challenge.chvatal_erdos_traceable`
- `WOW199Challenge.cliqueSeparator_toughness`
- `WOW199Challenge.conjecture199_of_universal_vertex`
- `WOW199Challenge.unbounded_alpha_family`

## Module Architecture (`184` Lean files, `168,723` lines total)

| File | Lines | Role |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 150 | Self-contained Mathlib-only Palomar v0.4 specification ($\kappa \le 2$ baseline) |
| [`Solution.lean`](Solution.lean) | 128 | Discharges all 7 headline theorems of `Challenge.lean` from `WOW199` |
| [`AxiomAudit.lean`](AxiomAudit.lean) | 812 | Kernel `#print axioms` audit across 735 exported theorems (logged in [`AXIOM_AUDIT.log`](AXIOM_AUDIT.log)) |
| [`WOW199.lean`](WOW199.lean) | 1,672 | Top-level exports, low-connectivity results and `wow199_counterexample_constraints` |
| [`WOW199/TightCutBound.lean`](WOW199/TightCutBound.lean) | 560 | Size bound via two maximum rows of the component incidence matrix |
| [`WOW199/TightCutCycle.lean`](WOW199/TightCutCycle.lean) | 185 | Alternating Hamiltonian cycle after protecting one row |
| [`WOW199/TightCutLift.lean`](WOW199/TightCutLift.lean) | 226 | Opening the auxiliary cycle and orienting clique paths |
| [`WOW199/TightCut.lean`](WOW199/TightCut.lean) | 218 | Traceability for every nonempty cut with one extra component |
| [`WOW199/Overlap.lean`](WOW199/Overlap.lean) | 131 | Reciprocal weights and a Cauchy–Schwarz bound for rows restricted to a set of columns |
| [`WOW199/EqualityRows.lean`](WOW199/EqualityRows.lean) | 192 | Degree and incidence counts for a cut with as many components as deleted vertices |
| [`WOW199/EqualityScore.lean`](WOW199/EqualityScore.lean) | 247 | Charging the weighted overlap bound to row deficits |
| [`WOW199/EqualityEdge.lean`](WOW199/EqualityEdge.lean) | 296 | Boundary case with exactly $2k+1$ components |
| [`WOW199/EqualityPatterns.lean`](WOW199/EqualityPatterns.lean) | 206 | Full rows meeting an extremal row of size $k-1$ |
| [`WOW199/EqualityCut.lean`](WOW199/EqualityCut.lean) | 238 | Strict component inequality for $k\ge4$ and $|S|>2k$ |
| [`WOW199/EqualityPair.lean`](WOW199/EqualityPair.lean) | 362 | Two-column incidence bound, branch weights and complete attachments to clique components |
| [`WOW199/BoundaryRows.lean`](WOW199/BoundaryRows.lean) | 199 | More than $k$ full rows when $c(G-S)=\lvert S\rvert=2k$ |
| [`WOW199/BoundaryDeficit.lean`](WOW199/BoundaryDeficit.lean) | 136 | Redistribution of column excess and the total row deficit bound |
| [`WOW199/BoundaryCycle.lean`](WOW199/BoundaryCycle.lean) | 228 | Alternating Hamiltonian cycle with two protected rows |
| [`WOW199/BoundaryLift.lean`](WOW199/BoundaryLift.lean) | 115 | Opening the cycle so each clique has at most one protected neighbor |
| [`WOW199/BoundaryCut.lean`](WOW199/BoundaryCut.lean) | 123 | Traceability at equality for cuts of size twice the connectivity |
| [`WOW199/MaximalCut.lean`](WOW199/MaximalCut.lean) | 200 | Enlargement of a separating set and paths in components without cut vertices |
| [`WOW199/PrivateBranches.lean`](WOW199/PrivateBranches.lean) | 194 | Branch weights at equality in the two-row difference bound |
| [`WOW199/BranchCount.lean`](WOW199/BranchCount.lean) | 218 | Counting components with all incident branch weights at least three |
| [`WOW199/RootedBranch.lean`](WOW199/RootedBranch.lean) | 244 | Rooted branch weights and gluing induced trees along one vertex |
| [`WOW199/WeightedChains.lean`](WOW199/WeightedChains.lean) | 146 | Attaching branches to both ends of an induced path |
| [`WOW199/WeightedIncidence.lean`](WOW199/WeightedIncidence.lean) | 153 | Two weighted incidence counts using a row of maximum weight |
| [`WOW199/WeightedCut.lean`](WOW199/WeightedCut.lean) | 70 | Sum of minimum branch weights over any separating set |
| [`WOW199/MatchedCut.lean`](WOW199/MatchedCut.lean) | 161 | Bounds on inaccessible components and distinct entrance assignments |
| [`WOW199/EntranceMatching.lean`](WOW199/EntranceMatching.lean) | 200 | Strict Hall inequality and simultaneous distinct entrances |
| [`WOW199/ExitPaths.lean`](WOW199/ExitPaths.lean) | 146 | Counting feasible exits from a clique with prescribed entrance |
| [`WOW199/ExitOrder.lean`](WOW199/ExitOrder.lean) | 119 | Expanding a directed path into a Hamiltonian path |
| [`WOW199/DirectedCycle.lean`](WOW199/DirectedCycle.lean) | 177 | Longest directed cycles and the insertion bound |
| [`WOW199/DirectedCount.lean`](WOW199/DirectedCount.lean) | 281 | Indegree deficits and directed spanning paths and cycles |
| [`WOW199/ExitDegree.lean`](WOW199/ExitDegree.lean) | 171 | Degree bounds on the directed graph of feasible exits |
| [`WOW199/SplitRow.lean`](WOW199/SplitRow.lean) | 122 | Low row resulting from one additional deletion |
| [`WOW199/SmallEquality.lean`](WOW199/SmallEquality.lean) | 105 | Traceability for small equality cuts with arbitrary component graphs |
| [`WOW199/CutIncidence.lean`](WOW199/CutIncidence.lean) | 114 | Two incidence counts for the component bound at fixed connectivity |
| [`WOW199/PrescribedCycle.lean`](WOW199/PrescribedCycle.lean) | 261 | Forcing two specified edges at a column and opening the cycle there |
| [`WOW199/MinimumCut.lean`](WOW199/MinimumCut.lean) | 385 | Equality cuts without a row meeting $k+1$ components, including all minimum equality cuts |
| [`WOW199/Expansion.lean`](WOW199/Expansion.lean) | 79 | 1-toughness, independent set expansion and majority independent sets |
| [`WOW199/MixedCut.lean`](WOW199/MixedCut.lean) | 135 | Counting deleted vertices by their component incidences |
| [`WOW199/ComponentBudget.lean`](WOW199/ComponentBudget.lean) | 184 | Restoring groups with at most one incidence |
| [`WOW199/FactorCut.lean`](WOW199/FactorCut.lean) | 397 | The sharp bound for sparse incidences, including the three-column obstruction |
| [`WOW199/ToughBudget.lean`](WOW199/ToughBudget.lean) | 205 | The grouped component estimate for 1-tough graphs |
| [`WOW199/FactorCriterion.lean`](WOW199/FactorCriterion.lean) | 243 | All inequalities of Tutte’s 2-factor criterion in the 1-tough regime |
| [`WOW199/MatchingLabels.lean`](WOW199/MatchingLabels.lean) | 171 | Minimal labeled obstruction from Mathlib’s Tutte perfect matching theorem |
| [`WOW199/FactorGadget.lean`](WOW199/FactorGadget.lean) | 195 | Two copies and directed edges for each matching choice, with extraction of a 2-factor |
| [`WOW199/FactorParity.lean`](WOW199/FactorParity.lean) | 213 | Parity count of the odd classes in the auxiliary graph |
| [`WOW199/FactorExistence.lean`](WOW199/FactorExistence.lean) | 88 | Sufficiency of the factor inequalities, and the 1-tough WOW theorem |
| [`WOW199/FactorComponents.lean`](WOW199/FactorComponents.lean) | 79 | Hamiltonian components and traceability from a 2-factor with at most two components |
| [`WOW199/CycleSplice.lean`](WOW199/CycleSplice.lean) | 279 | Two Hamiltonian parts and a cycle with a short complementary path |
| [`WOW199/TightRotations.lean`](WOW199/TightRotations.lean) | 225 | Two successive prefix reversals and the common external neighborhood in the equality case |
| [`WOW199/FixedEndpoint.lean`](WOW199/FixedEndpoint.lean) | 209 | Strict expansion for the set of partners of any fixed endpoint |
| [`WOW199/LocalTrees.lean`](WOW199/LocalTrees.lean) | 153 | Lifting an induced tree through local completion of any neighborhood |
| [`WOW199/RepeatWalk.lean`](WOW199/RepeatWalk.lean) | 174 | Equivalence between traceability after completion and a spanning walk allowing one repetition vertex |
| [`WOW199/VisitWeights.lean`](WOW199/VisitWeights.lean) | 206 | Permutations of labels, exact visit counts and traceability of weighted clique blow-ups |
| [`WOW199/CriticalVisits.lean`](WOW199/CriticalVisits.lean) | 196 | Connectivity of clique blow-ups and simultaneous reduction to exact double visits |
| [`WOW199/ThreeArms.lean`](WOW199/ThreeArms.lean) | 241 | Spanning three-arm trees, forbidden endpoint edges and local claws |
| [`WOW199/OuterPaths.lean`](WOW199/OuterPaths.lean) | 123 | Nested traceable sets with flexible complementary paths away from claw centers |
| [`WOW199/PathDuo.lean`](WOW199/PathDuo.lean) | 152 | Two disjoint covering paths, minimization and insertions at one or two positions |
| [`WOW199/DuoSpacing.lean`](WOW199/DuoSpacing.lean) | 113 | Shifted position sets and the additional gap before a contact |
| [`WOW199/DuoContacts.lean`](WOW199/DuoContacts.lean) | 146 | Counting neighbors of both endpoints on each path and the internal degree sum |
| [`WOW199/LeafExchange.lean`](WOW199/LeafExchange.lean) | 139 | A second leaf next to each nonsimplicial vertex by moving the cut in a path |
| [`WOW199/LeafIndependence.lean`](WOW199/LeafIndependence.lean) | 92 | Charging two simplicial neighborhoods for each independent vertex outside the possible leaves |
| [`WOW199/LeafDeletion.lean`](WOW199/LeafDeletion.lean) | 164 | Sharpness after two deletions and opening a contraction through a deleted vertex |
| [`WOW199/NonleafEndpoints.lean`](WOW199/NonleafEndpoints.lean) | 139 | Bounds for both sides when an endpoint cannot occur as a leaf |
| [`WOW199/DuoLinks.lean`](WOW199/DuoLinks.lean) | 146 | Fixing one endpoint and counting the missing edges that give a spanning path |
| [`WOW199/LeafTriples.lean`](WOW199/LeafTriples.lean) | 220 | Minimizing a detached arm to vary the third leaf while fixing the other two |
| [`WOW199/LeafSet.lean`](WOW199/LeafSet.lean) | 123 | Domination, simplicial vertices and avoiding prescribed sets with three leaves |
| [`WOW199/EdgeForest.lean`](WOW199/EdgeForest.lean) | 235 | An exact criterion for exceeding a tree order bound after adding one edge |
| [`WOW199/EdgeCopies.lean`](WOW199/EdgeCopies.lean) | 139 | Preserving simplicial deletions in clique blow-ups and controlling the number of simplicial vertices |
| [`WOW199/EdgeSaturation.lean`](WOW199/EdgeSaturation.lean) | 150 | Maximality under edge additions with prescribed walks and simplicial deletions |
| [`WOW199/RegionIndep.lean`](WOW199/RegionIndep.lean) | 133 | Controlling the independence number under clique blow-ups and region replacement |
| [`WOW199/VisitDeletion.lean`](WOW199/VisitDeletion.lean) | 69 | Bypassing a simplicial vertex in a walk with a prescribed double visit |
| [`WOW199/VisitCut.lean`](WOW199/VisitCut.lean) | 107 | Preserving nonadjacent neighbors outside sets that require extra paths |
| [`WOW199/IndepRegions.lean`](WOW199/IndepRegions.lean) | 129 | Using one marker per covering path and identifying the necessary boundary obstruction |
| [`WOW199/DuoCut.lean`](WOW199/DuoCut.lean) | 114 | Simultaneous restrictions on endpoint sets and claws in two-path covers |
| [`WOW199/RegionFill.lean`](WOW199/RegionFill.lean) | 137 | Completing the external neighborhood of a connected region |
| [`WOW199/RegionConnectivity.lean`](WOW199/RegionConnectivity.lean) | 99 | Projecting walks after fewer than κ vertex deletions |
| [`WOW199/RegionTrees.lean`](WOW199/RegionTrees.lean) | 146 | Replacing independent leaves by an induced tree attached at a boundary vertex |
| [`WOW199/RegionCover.lean`](WOW199/RegionCover.lean) | 182 | Splitting a spanning path at a separator and counting isolated new vertices |
| [`WOW199/RegionPair.lean`](WOW199/RegionPair.lean) | 130 | Using a consecutive boundary pair to insert a second vertex |
| [`WOW199/RegionOrder.lean`](WOW199/RegionOrder.lean) | 111 | Bounding the path cover number on the far side of a cut |
| [`WOW199/RegionSeparation.lean`](WOW199/RegionSeparation.lean) | 144 | Restrictions on the individual components of a cut that requires too many paths |
| [`WOW199/DuoBlocks.lean`](WOW199/DuoBlocks.lean) | 157 | Counting intervals shared by contacts of the two endpoints and charging gaps of one vertex |
| [`WOW199/DuoLengths.lean`](WOW199/DuoLengths.lean) | 202 | Prefix insertion, cuts for possible starting points and the exact two-vertex bound |
| [`WOW199/DuoPartners.lean`](WOW199/DuoPartners.lean) | 220 | Simultaneous contacts of possible first vertices with one endpoint fixed |
| [`WOW199/DuoOrder.lean`](WOW199/DuoOrder.lean) | 136 | The cut between the margins and a long path covering at least half the graph plus its connectivity |
| [`WOW199/DuoEndpoints.lean`](WOW199/DuoEndpoints.lean) | 98 | Confinement and forbidden chords for the same optimal pair of paths |
| [`WOW199/DominatingHops.lean`](WOW199/DominatingHops.lean) | 109 | Woodall levels for a longest cycle when every longest cycle meets every edge |
| [`WOW199/CycleExchange.lean`](WOW199/CycleExchange.lean) | 108 | Preservation of the circle and of unchanged positions under one exchange |
| [`WOW199/JointHops.lean`](WOW199/JointHops.lean) | 118 | Independence of all replacement chains across different starting vertices |
| [`WOW199/PathExchange.lean`](WOW199/PathExchange.lean) | 103 | Transfer to longest paths by adjoining a universal vertex |
| [`WOW199/JointSlots.lean`](WOW199/JointSlots.lean) | 158 | An independent set on the path and its exterior closed under replacements |
| [`WOW199/CircleCount.lean`](WOW199/CircleCount.lean) | 138 | Lower bounds on common replacement positions from neighborhood sizes |
| [`WOW199/TwoInsertions.lean`](WOW199/TwoInsertions.lean) | 208 | Using a common replacement position to insert two vertices into a cycle |
| [`WOW199/JointOrder.lean`](WOW199/JointOrder.lean) | 105 | Two bounds on independent set size in terms of longest path order and exterior neighborhood |
| [`WOW199/LongestOutside.lean`](WOW199/LongestOutside.lean) | 163 | Exchange on a longest path and the smallest exterior component |
| [`WOW199/OutsideGaps.lean`](WOW199/OutsideGaps.lean) | 155 | Spacing and unique common neighbors at the ends of short gaps |
| [`WOW199/OutsideCount.lean`](WOW199/OutsideCount.lean) | 103 | Disjoint intervals and the last occurrence of a label |
| [`WOW199/OutsideCut.lean`](WOW199/OutsideCut.lean) | 141 | Short gaps and vertex cuts after moving contact positions |
| [`WOW199/OutsideOrder.lean`](WOW199/OutsideOrder.lean) | 159 | Order of a longest path that misses an edge and the stronger bound for a least exterior component |
| [`WOW199/WalkContacts.lean`](WOW199/WalkContacts.lean) | 220 | Shortest walks repeating one vertex give a traceable deletion or two anticomplete pairs |
| [`WOW199/LocalDeletions.lean`](WOW199/LocalDeletions.lean) | 66 | Local completion and vertex deletion on the same vertex set |
| [`WOW199/RootPartition.lean`](WOW199/RootPartition.lean) | 116 | Color a tree so each color class induces a tree with the new root |
| [`WOW199/ReachTree.lean`](WOW199/ReachTree.lean) | 135 | Retain half of a tree and all preceding internal vertices on a shortest route |
| [`WOW199/TreeTouch.lean`](WOW199/TreeTouch.lean) | 124 | Two maximum induced trees in a connected graph intersect or have a joining edge |
| [`WOW199/ComponentTrees.lean`](WOW199/ComponentTrees.lean) | 137 | Sum of half the maximum tree orders rounded up in separated components |
| [`WOW199/ForestBudget.lean`](WOW199/ForestBudget.lean) | 89 | Feedback vertex sets and odd components of induced forests |
| [`WOW199/TreeReplacement.lean`](WOW199/TreeReplacement.lean) | 118 | Replace a tree root by an induced tree with unique branch attachments |
| [`WOW199/BullContraction.lean`](WOW199/BullContraction.lean) | 162 | An increase in induced tree order after edge contraction requires an induced bull |
| [`WOW199/ContractionCut.lean`](WOW199/ContractionCut.lean) | 141 | Lift a cut through contraction to a cut containing both endpoints |
| [`WOW199/ContractionPath.lean`](WOW199/ContractionPath.lean) | 146 | Open a path in a contraction to cover all vertices or miss only one of the contracted endpoints |
| [`WOW199/DeletionCut.lean`](WOW199/DeletionCut.lean) | 128 | Connectivity and tree order after a vertex deletion in a smallest counterexample |
| [`WOW199/OmittedVertex.lean`](WOW199/OmittedVertex.lean) | 67 | A vertex with a traceable complement forces two private neighbors at each neighbor |
| [`WOW199/EndpointPrefix.lean`](WOW199/EndpointPrefix.lean) | 289 | Varying a prefix and exposing independent endpoints with different rotations |
| [`WOW199/EndpointDegree.lean`](WOW199/EndpointDegree.lean) | 286 | Counting exterior branches and the degrees of independent endpoints |
| [`WOW199/EndpointExterior.lean`](WOW199/EndpointExterior.lean) | 237 | Nonadjacent exterior pairs and improved bounds on confined paths |
| [`WOW199/EndpointMatching.lean`](WOW199/EndpointMatching.lean) | 214 | Counting distinct components represented by exposed endpoints and bounding longest paths |
| [`WOW199/BlockGrowth.lean`](WOW199/BlockGrowth.lean) | 258 | Extending a path by whole parts and finding a common obstruction for all omitted parts |
| [`WOW199/ThreeParts.lean`](WOW199/ThreeParts.lean) | 363 | The middle part of a chain, restrictions on cyclic successors and counting isolated vertices |
| [`WOW199/ThreeFactor.lean`](WOW199/ThreeFactor.lean) | 148 | Order bounds for partitions into three Hamiltonian parts and 2-factors with three cycles |
| [`WOW199/IndependentClosure.lean`](WOW199/IndependentClosure.lean) | 268 | Degree-sum bound by reversing path segments at a missing edge |
| [`WOW199/AnchoredPaths.lean`](WOW199/AnchoredPaths.lean) | 226 | Independent initial vertices and Hall matching into a maximum independent set |
| [`WOW199/PairPacking.lean`](WOW199/PairPacking.lean) | 203 | A path cover with one fewer part per disjoint triple and a complete join construction |
| [`WOW199/PackingExchange.lean`](WOW199/PackingExchange.lean) | 174 | Releasing two prescribed endpoints by relocating triples |
| [`WOW199/ExchangeBound.lean`](WOW199/ExchangeBound.lean) | 166 | Counting unused anchors to bound the number of centers with few available neighbors |
| [`WOW199/StrictClosure.lean`](WOW199/StrictClosure.lean) | 178 | A stronger closure inequality using the head of the first path and all endpoints of the second |
| [`WOW199/RowPacking.lean`](WOW199/RowPacking.lean) | 102 | Traceability from disjoint three-vertex paths chosen before completing the join |
| [`WOW199/JoinBound.lean`](WOW199/JoinBound.lean) | 300 | Traceability from independent-set degrees and either of the two packing inequalities |
| [`WOW199/ApexBridge.lean`](WOW199/ApexBridge.lean) | 300 | Induced five-vertex paths with private leaves and forced equalities for disjoint neighborhoods |
| [`WOW199/ApexDisjoint.lean`](WOW199/ApexDisjoint.lean) | 160 | Uncovered columns and pairwise intersection of rows on a large side |
| [`WOW199/ApexSize.lean`](WOW199/ApexSize.lean) | 144 | Counting ordered row differences and bounding column degree sums |
| [`WOW199/ApexBipartite.lean`](WOW199/ApexBipartite.lean) | 139 | Bipartite closure, spanning cycle and reinsertion of the deleted vertex |
| [`WOW199/Defs.lean`](WOW199/Defs.lean) | 576 | `vertexConnectivity`, `largestInducedTreeSize`, induced-tree builders, walk/list helpers |
| [`WOW199/ChvatalErdos.lean`](WOW199/ChvatalErdos.lean) | 1,101 | $\alpha \le 2$ decomposition, Menger-free Chvátal–Erdős traceability, $\operatorname{tree} \le 3$, universal-vertex stability |
| [`WOW199/ToughnessAndExtremal.lean`](WOW199/ToughnessAndExtremal.lean) | 812 | Clique-separator toughness ($2c(G-S) \le |S| + 2\kappa + 1$) and unbounded-$\alpha$ family $M_m$ |
| [`WOW199/ClawFreeP5Free.lean`](WOW199/ClawFreeP5Free.lean) | 2,439 | Self-contained Ryjáček closure, Type-P potential, and root-graph $\{K_{1,3}, P_5\}$-free Hamiltonicity |
| [`WOW199/ClawFreeP6Free.lean`](WOW199/ClawFreeP6Free.lean) | 1,851 | Broersma–Veldman $\{K_{1,3}, P_6\}$-free Hamiltonicity via dominating root cycles |
| [`WOW199/ClawFreeAllKappa.lean`](WOW199/ClawFreeAllKappa.lean) | 8,850 | Self-contained Nash-Williams–Tutte, Jaeger collapsibility, unconditional Zhan–Ryjáček $\kappa \ge 7$ Hamiltonicity, and **complete all-$\kappa$ claw-free resolution** |
| [`WOW199/ClawStructure.lean`](WOW199/ClawStructure.lean) | 1,517 | 13-class induced-claw partition, forced joins, and $B_2$ $\alpha(T \cup U) \le 2$ reduction |
| [`WOW199/ClawTraceable.lean`](WOW199/ClawTraceable.lean) | 2,050 | Distance-2 module theorem and $\kappa = 2$ induced-claw traceability proof |
| [`WOW199/UniversalToughness.lean`](WOW199/UniversalToughness.lean) | 1,702 | Arbitrary-separator Universal Toughness and odd-$\kappa$ parity upgrade (all $\kappa \ge 1$) |
| [`WOW199/SplitTraceable.lean`](WOW199/SplitTraceable.lean) | 3,024 | Bondy–Chvátal bipartite Hamiltonicity and dense-clique ($|K| < 2\kappa$) split traceability |
| [`WOW199/SplitGeneral.lean`](WOW199/SplitGeneral.lean) | 2,046 | Plotkin quadratic sum, balanced boundary $|I| = |K|$ (all $\kappa \ge 1$), and all $\kappa \le 3$ split graphs |
| [`WOW199/SplitAllKappa.lean`](WOW199/SplitAllKappa.lean) | 2,717 | Universal/Strong Flow, Two-Line Cancellation, $\frac{3}{2}$-Plotkin, 2-Hall + Woodall segment bound, $4|I| \le 5\kappa + 4$ & $|I| \le \kappa + 3$ traceability |
| [`WOW199/SplitNonHamiltonian.lean`](WOW199/SplitNonHamiltonian.lean) | 839 | Infinite open-regime non-Hamiltonian WOWII #199 split family $G_k$ ($k \ge 4$, $|K| = 2k, |I| = k + 3$) |
| [`WOW199/SplitLinearForest.lean`](WOW199/SplitLinearForest.lean) | 2,283 | Apex-augmented linear-forest theory, cherry-shift $K_0 = \emptyset$ elimination, and the Linear-Forest 1-Swap Theorem (`split_linearForest_oneSwap`) |
| [`WOW199/SplitComplete.lean`](WOW199/SplitComplete.lean) | 1,606 | Cross-distance & concave-chord double-counting, 3-stage symbolic + kernel `decide` elimination, and **complete all-$\kappa$ split-graph resolution (`split_wow199_complete`)** |
| [`WOW199/BipartiteAndChordal.lean`](WOW199/BipartiteAndChordal.lean) | 2,306 | All-$\kappa$ bipartite resolution (`bipartite_wow199_complete`, `_hamiltonian`), clique-separator quotient traceability & heredity, uniform clique-star chordal resolution |
| [`WOW199/NonUniformChordalStar.lean`](WOW199/NonUniformChordalStar.lean) | 9,689 | Exact $K_2$-reduction, Case A collapse, hybrid linear-forest 1-swap, and **complete all-$\kappa$ non-uniform nested / $C_4$-free / chordal clique-star resolution** |
| [`WOW199/ChordalGeneralClosure.lean`](WOW199/ChordalGeneralClosure.lean) | 4,390 | Small-cut ($2|S| \le 3\kappa$) scattering-1 chordal closure, universal branch weights, twin-simplicial peeling, universal-pass / min-cut star contractions, and Clique-Hall path-cover engine |
| [`WOW199/UniversalPlotkinAndBlowup.lean`](WOW199/UniversalPlotkinAndBlowup.lean) | 1,680 | General-separator Plotkin defect inequality, clique-separator asymptotic 2-toughness, exact clique blow-up tree invariance, and arbitrary-diameter tree clique-blowup closure |
| [`WOW199/GeneralOrderAndTightScattering.lean`](WOW199/GeneralOrderAndTightScattering.lean) | 452 | All-$\kappa$ tight scattering-1 traceability ($2|I| = |V| + 1, |I| \le 2\kappa$) and $|V(G)| \le 2\kappa(G) + 5$ Jung order threshold |
| [`WOW199/GeneralOrder2k6.lean`](WOW199/GeneralOrder2k6.lean) | 2,065 | All-$\kappa$ balanced-partition traceability and $|V(G)| \le 2\kappa(G) + 6$ general-graph order threshold |
| [`WOW199/BalancedClosure.lean`](WOW199/BalancedClosure.lean) | 482 | Cross-edge closure, full stars and the common neighbors of the remaining low rows |
| [`WOW199/BalancedIndepUpgrades.lean`](WOW199/BalancedIndepUpgrades.lean) | 245 | Strict Hall expansion, balanced traceability through part size $2k$ and the $+7$/$+8$ order transfers |
| [`WOW199/IntervalAndCograph.lean`](WOW199/IntervalAndCograph.lean) | 1,811 | All-$\kappa$ interval graphs (Keil greedy-path duality), cographs / $P_4$-free (Seinsche–Jung path-cover duality), and complete multipartite graphs |
| [`WOW199/NonCliquePlotkinSharpness.lean`](WOW199/NonCliquePlotkinSharpness.lean) | 1,624 | Non-clique component branch bound, small-cut all-cliques theorem, and infinite cycle-blowup family $C_L(t; m)$ proving Universal Toughness slope $1$ is asymptotically sharp |
| [`WOW199/QuasiSplitAndBBV.lean`](WOW199/QuasiSplitAndBBV.lean) | 1,818 | All-$\kappa$ quasi-split matching-deleted clique resolution ($G[S] = K_s - M, \operatorname{disjNonAdj} = 0$) and generalized BBV impossibility ($\kappa \ge 3$) |
| [`WOW199/QuasiSplitBoundedNonDeg.lean`](WOW199/QuasiSplitBoundedNonDeg.lean) | 1,882 | Directed non-degree Hamiltonian cycle lemma, bounded non-degree quasi-split traceability ($|S| \ge |I| + 4d + 1$ / $2\kappa + 8d + 3$), and $K_s - P_3$ lifting obstruction |
| [`WOW199/AllKappaStructuralBarriers.lean`](WOW199/AllKappaStructuralBarriers.lean) | 2,679 | Disjoint max-neighborhood obstruction + sharpness, all-$\kappa$ $m = 1$ fiber/quotient/toughness/2-matching suite, and universal $\operatorname{sc} \le 1$ $\operatorname{tree} \ge \kappa + 4$ barriers |
| [`WOW199/WoodallHopping.lean`](WOW199/WoodallHopping.lean) | 1,969 | Self-contained Woodall Hopping Lemma (1973) and 1-toughness $|Y| + 2 \le |X|$ bound |
| [`WOW199/BigalkeJungContraction.lean`](WOW199/BigalkeJungContraction.lean) | 1,907 | Minimal clique-component contraction $H^* = H / R$ and frozen linear Woodall setup |
| [`WOW199/BigalkeJung.lean`](WOW199/BigalkeJung.lean) | 3,402 | Universal-Vertex Bigalke–Jung Hamiltonicity & all-$\kappa$ $\alpha \le \kappa + 2$ traceability |
| [`WOW199/AlphaK3Context.lean`](WOW199/AlphaK3Context.lean) | 2,129 | Subcase B2 shared interface (`B2Setup`), path/rewiring engine, and $S^*$-cut double-counting |
| [`WOW199/AlphaK3Base.lean`](WOW199/AlphaK3Base.lean) | 6,149 | Extremal cycle, contraction, `PathCore` engine, and Case C (`alpha_le_kappa_add_three_caseC`) |
| [`WOW199/AlphaK3Subcases.lean`](WOW199/AlphaK3Subcases.lean) | 7,850 | `CaseACore`, Case A, shared $b \le 2$ path-cover engine, and Subcase B1 (`alpha_le_kappa_add_three_subcaseB1`) |
| [`WOW199/AlphaK3CaseB.lean`](WOW199/AlphaK3CaseB.lean) | 3,481 | Complete Case B elimination in Subcase B2 (`b2_not_all_segments_cliques`, `b2_nonHam_front_clique_cap`, `b2_exists_caseA`) |
| [`WOW199/AlphaK3CaseACore.lean`](WOW199/AlphaK3CaseACore.lean) | 6,097 | Subcase B2 Case A core engine, `b2_caseA_Wplus_indep`, and Steps 1–5 |
| [`WOW199/AlphaK3CaseA.lean`](WOW199/AlphaK3CaseA.lean) | 4,373 | Subcase B2 Case A Steps 6–8 and final elimination (`b2_not_caseA`) |
| [`WOW199/AlphaK3Main.lean`](WOW199/AlphaK3Main.lean) | 9,489 | `TwoCompCore`, $c(H - V(C)) = 1$, $s \ge 4$, and **unconditional all-$\kappa$ general-graph $\alpha \le \kappa + 3$, $|V| \le 2\kappa + 7$, and $|V| \le 2\kappa + 8$ closures** |
| [`WOW199/K3Structure.lean`](WOW199/K3Structure.lean) | 2,822 | Join-$K_1$ bridge, sharp $\kappa = 3$ toughness, $m = 1$ closure, Five-Core, 2-Cluster, Four-Core |
| [`WOW199/K3Assembly.lean`](WOW199/K3Assembly.lean) | 1,822 | Chvátal–Erdős Hamiltonicity, 2-vertex module-fan reduction, 3-Core propagation, 2-connected good-endpoint |
| [`WOW199/K3PathCover.lean`](WOW199/K3PathCover.lean) | 2,420 | Universal Good-Endpoint Path Cover theorem for all $k \le 3$ |
| [`WOW199/K3FanCover.lean`](WOW199/K3FanCover.lean) | 698 | Cut-edge splitting and multipartite fan 1-path / 2-path covers |
| [`WOW199/K3Classification.lean`](WOW199/K3Classification.lean) | 949 | Master exhaustive 8-case neighborhood-family taxonomy at $|I| \ge 6$ |
| [`WOW199/K3UniversalTools.lean`](WOW199/K3UniversalTools.lean) | 1,600 | $S_1$-cliques, multipartite interleaving, dual pure-$S_1$ reduction, no disjoint multi-leaf |
| [`WOW199/K3CoreSplice.lean`](WOW199/K3CoreSplice.lean) | 2,774 | `CoreBlocks` endpoint pinning and closed-form Hamiltonian-path / 2-path splicing engine |
| [`WOW199/K3M2.lean`](WOW199/K3M2.lean) | 6,435 | Complete closure of Case 2 ($m = 2$: $\nu(H_2) \ge 2$ and $\nu(H_2) = 1$) |
| [`WOW199/K3ModuleCases.lean`](WOW199/K3ModuleCases.lean) | 3,791 | Universal Anchored-Fan Template and Cases 5, 6, 8, 9, and Case 4 multi-leaf exception |
| [`WOW199/K3Case4.lean`](WOW199/K3Case4.lean) | 4,305 | Complete closure of Case 4 ($m = 4$, 3-Core without multi-leaf exception) |
| [`WOW199/K3Case7.lean`](WOW199/K3Case7.lean) | 3,991 | Complete closure of Case 7 ($m = 3$, 2-Core: propagation, fan kills, 1/2-Cluster) |
| [`WOW199/K3Main.lean`](WOW199/K3Main.lean) | 204 | Strong-induction assembly proving `largestInducedTreeSize_le_five_traceable` |

## Build & Verification

```bash
lake --wfail build WOW199 Solution AxiomAudit
lake build Challenge
lake env lean AxiomAudit.lean | diff -u AXIOM_AUDIT.log -
```

The 735 audited theorems use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. Sixteen avoid `Classical.choice`, including nine that require no axioms (recorded verbatim in [`AXIOM_AUDIT.log`](AXIOM_AUDIT.log)).

The seven placeholders in `Challenge.lean` belong to the original specification. They produce warnings in its separate build. `Solution.lean` proves those seven statements and the audit checks their dependencies alongside the structural theorems.

## References

- W. T. Tutte, *A short proof of the factor theorem for finite graphs*, Canadian Journal of Mathematics 6 (1954), 347–352.

- D. Bauer, H. J. Broersma, and H. J. Veldman, *Not every 2-tough graph is Hamiltonian*, Discrete Appl. Math. 99(1–3) (2000), 317–321 ([`doi:10.1016/S0166-218X(99)00141-9`](https://doi.org/10.1016/S0166-218X(99)00141-9))
- A. Bigalke and H. A. Jung, *Über Hamiltonsche Kreise und unabhängige Ecken in Graphen*, Monatsh. Math. 88(3) (1979), 195–210 ([`doi:10.1007/BF01295234`](https://doi.org/10.1007/BF01295234))
- J. A. Bondy and V. Chvátal, *A method in graph theory*, Discrete Math. 15(2) (1976), 111–135 ([`doi:10.1016/0012-365X(76)90078-9`](https://doi.org/10.1016/0012-365X(76)90078-9))
- H. J. Broersma and H. J. Veldman, *Restrictions on induced subgraphs ensuring hamiltonicity or pancyclicity of $K_{1,3}$-free graphs*, in Contemporary Methods in Graph Theory (1990), 181–194
- V. Chvátal and P. Erdős, *A Note on Hamiltonian Circuits*, Discrete Math. 2(2) (1972), 111–113 ([`doi:10.1016/0012-365X(72)90068-4`](https://doi.org/10.1016/0012-365X(72)90068-4))
- E. DeLaViña, *Written on the Wall II: Conjectures of Graffiti.pc* (Conjecture 199, Jan. 12, 2006), http://cms.uhd.edu/faculty/delavinae/research/wowII/all.html#conj199
- P. Hall, *On representatives of subsets*, J. London Math. Soc. s1-10(1) (1935), 26–30 ([`doi:10.1112/jlms/s1-10.37.26`](https://doi.org/10.1112/jlms/s1-10.37.26))
- F. Harary and C. St. J. A. Nash-Williams, *On Eulerian and Hamiltonian graphs and line graphs*, Canad. Math. Bull. 8(6) (1965), 701–709 ([`doi:10.4153/CMB-1965-051-3`](https://doi.org/10.4153/CMB-1965-051-3))
- F. Jaeger, *A note on subeulerian graphs*, J. Graph Theory 3(1) (1979), 91–93 ([`doi:10.1002/jgt.3190030110`](https://doi.org/10.1002/jgt.3190030110))
- H. A. Jung, *On a class of posets and the corresponding comparability graphs*, J. Combin. Theory Ser. B 24(2) (1978), 125–133 ([`doi:10.1016/0095-8956(78)90013-8`](https://doi.org/10.1016/0095-8956(78)90013-8))
- J. M. Keil, *Finding Hamiltonian circuits in interval graphs*, Inform. Process. Lett. 20(4) (1985), 201–206 ([`doi:10.1016/0020-0190(85)90050-X`](https://doi.org/10.1016/0020-0190(85)90050-X))
- C. St. J. A. Nash-Williams, *Edge-disjoint spanning trees of finite graphs*, J. London Math. Soc. s1-36(1) (1961), 445–450 ([`doi:10.1112/jlms/s1-36.1.445`](https://doi.org/10.1112/jlms/s1-36.1.445))
- Z. Ryjáček, *On a Closure Concept in Claw-Free Graphs*, J. Combin. Theory Ser. B 70(2) (1997), 217–224 ([`doi:10.1006/jctb.1996.1732`](https://doi.org/10.1006/jctb.1996.1732))
- D. Seinsche, *On a property of the class of $n$-colorable graphs*, J. Combin. Theory Ser. B 16(2) (1974), 191–193 ([`doi:10.1016/0095-8956(74)90063-X`](https://doi.org/10.1016/0095-8956(74)90063-X))
- W. T. Tutte, *On the problem of decomposing a graph into $n$ connected factors*, J. London Math. Soc. s1-36(1) (1961), 221–230 ([`doi:10.1112/jlms/s1-36.1.221`](https://doi.org/10.1112/jlms/s1-36.1.221))
- S. Wang and L. Xiong, *Forbidden Pairs for Traceability of 2-Connected Graphs*, Electron. J. Combin. 32(3) (2025), #P3.5 ([`doi:10.37236/12175`](https://doi.org/10.37236/12175))
- D. R. Woodall, *The Binding Number of a Graph and Its Anderson Number*, J. Combin. Theory Ser. B 15(3) (1973), 225–255 ([`doi:10.1016/0095-8956(73)90038-5`](https://doi.org/10.1016/0095-8956(73)90038-5))
- S. Zhan, *On Hamiltonian line graphs and connectivity*, Discrete Math. 89(1) (1991), 89–95 ([`doi:10.1016/0012-365X(91)90401-M`](https://doi.org/10.1016/0012-365X(91)90401-M))

## License

Apache License 2.0 ([`LICENSE`](LICENSE)).
