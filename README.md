# WOWII Conjecture 199: Induced Trees, Connectivity, and Traceability in Lean 4

Machine-checked Lean 4 (`v4.36.0` + Mathlib4 `fc4f59e5`) formalization of original structural traceability theorems resolving **Written on the Wall II Conjecture 199** (Graffiti.pc, January 12, 2006) for:
1. **All finite connected graphs with $\kappa(G) \le 3$** (`WOW199.conjecture199_of_vertexConnectivity_le_three`), AND
2. **A comprehensive suite of major graph classes across every $\kappa(G) \ge 1$**:
   - **All claw-free graphs** (`WOW199.wow199_clawFree_complete` for all $\kappa \ge 1$; `WOW199.wow199_clawFree_isHamiltonian` for all $\kappa \ge 2$; plus unconditional **Zhan–Ryjáček 7-connected claw-free Hamiltonicity** `WOW199.clawFree_sevenConnected_isHamiltonian` with zero `tree(G)` assumption),
   - **All connected split graphs** (`WOW199.split_wow199_complete`),
   - **All connected non-uniform nested / $C_4$-free / chordal clique-star graphs** (`WOW199.nestedCliqueStar_wow199_complete`, `c4FreeCliqueStar_wow199_complete`, `chordalCliqueStar_wow199_complete`, strictly generalizing split & uniform clique-star chordal),
   - **All connected quasi-split matching-deleted clique graphs** ($G[S] = K_s - M$, $\operatorname{disjNonAdj}(G, S) = 0$: `WOW199.quasiSplit_matching_wow199_complete`, `quasiSplit_matching_high_deg_wow199_complete`),
   - **All connected bipartite graphs** (`WOW199.bipartite_wow199_complete`, plus Hamiltonicity when $|A| = |B| \ge 2$),
   - **All connected interval graphs** (`WOW199.interval_wow199_complete`, via constructive Keil greedy-path duality),
   - **All connected cographs / $P_4$-free and complete multipartite graphs** (`WOW199.cograph_wow199_complete`, `WOW199.completeMultipartite_wow199_complete`, via Seinsche–Jung duality), and
   - **All arbitrary-diameter tree clique-blowups $T[w]$** (`WOW199.tree_cliqueBlowup_wow199_complete`, via exact induced-tree blow-up invariance),

together with **Universal Toughness** (all $\kappa \ge 1$), the **General-Separator Plotkin Defect Inequality**, the **Universal Non-Clique Component Branch Bound & Small-Cut All-Cliques Theorem**, **Universal-Vertex Bigalke–Jung Hamiltonicity** (all-$\kappa$ traceability for $\alpha(G) \le \kappa(G) + 2$), **Tight Scattering-1 & Balanced-Partition Traceability**, the **$|V(G)| \le 2\kappa(G) + 6$ General-Graph Order Threshold** (strictly surpassing Jung's sharp 1-tough-join threshold $2\kappa + 5$), **Generalized Bauer–Broersma–Veldman Impossibility** (all $\kappa \ge 3$), and three explicit infinite sharpness families ($M_m$, $G_k$ traceable-yet-non-Hamiltonian split graphs for all $k \ge 4$, and cycle-blowup graphs $C_L(t; m)$ proving that Universal Toughness slope $1$ is asymptotically sharp for general non-clique separators).

All definitions match `FormalConjectures/WrittenOnTheWallII/GraphConjecture199.lean` and `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/{Connectivity,LargestInducedTree}.lean` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) verbatim, compiled across **42 files / 94,513 lines / 1,506 declarations** with `0 sorry` outside `Challenge.lean`, `0` custom axioms, `0 native_decide`, `0 maxHeartbeats` overrides, and `0` compiler warnings.

## Target Conjecture & Scope Disclosure

**WOWII Conjecture 199** (DeLaViña / Graffiti.pc, 2006) states:
> For every finite simple connected graph $G$ on $n > 1$ vertices, if $\operatorname{tree}(G) - 2 \le \kappa(G)$, then $G$ has a Hamiltonian path.

**Scope disclosure**: The general conjecture remains open for finite connected graphs with $\kappa(G) \ge 4$, $|V(G)| \ge 2\kappa(G) + 7$, and $\alpha(G) \ge \kappa(G) + 3$ that are non-claw-free, lie outside all resolved all-$\kappa$ classes (split, non-uniform nested / $C_4$-free / chordal clique-star, quasi-split $K_s - M$ with $\operatorname{disjNonAdj} = 0$, bipartite, interval, cograph / $P_4$-free, and tree clique-blowup), and have no universal vertex. This repository completely resolves:
- The entire **$\kappa(G) \le 3$** regime for all finite connected graphs (proving that every 2-connected graph with $\operatorname{tree}(G) \le 4$ and every 3-connected graph with $\operatorname{tree}(G) \le 5$ is traceable, advancing both `formal-conjectures` PR `#8949` ($\kappa \le 1$) and our Palomar-registered $\kappa \le 2$ baseline to $\kappa \le 3$).
- **All claw-free graphs** (`wow199_clawFree_complete` / `_isHamiltonian`, plus unconditional `clawFree_sevenConnected_isHamiltonian`), **split & non-uniform nested / $C_4$-free / chordal clique-stars**, **quasi-split $K_s - M$**, **bipartite**, **interval**, **cograph / complete multipartite**, and **arbitrary-diameter tree clique-blowups** across **all** $\kappa(G) \ge 1$.
- Sharp general-$\kappa$ structural, order ($|V(G)| \le 2\kappa(G) + 6$), impossibility (generalized BBV for $\kappa \ge 3$), and asymptotic toughness-sharpness theorems valid for all finite connected graphs with $\kappa(G) \ge 1$.

Companion pure-mathematics manuscript: [`paper/main.tex`](paper/main.tex) / [`paper/main.pdf`](paper/main.pdf).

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

### 2. Palomar v0.4 Baseline Interface (`Challenge.lean` / `Solution.lean`, Preserved Verbatim)

All seven original Palomar-compared theorems remain untouched in [`Challenge.lean`](Challenge.lean) and proved without `sorry` in [`Solution.lean`](Solution.lean):
- `WOW199Challenge.conjecture199_of_vertexConnectivity_le_two`
- `WOW199Challenge.largestInducedTreeSize_le_four_traceable`
- `WOW199Challenge.clawFree_p5Free_isHamiltonian`
- `WOW199Challenge.chvatal_erdos_traceable`
- `WOW199Challenge.cliqueSeparator_toughness`
- `WOW199Challenge.conjecture199_of_universal_vertex`
- `WOW199Challenge.unbounded_alpha_family`

## Module Architecture (`42` Lean files, `94,513` lines total)

| File | Lines | Role |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 150 | Self-contained Mathlib-only Palomar v0.4 specification ($\kappa \le 2$ baseline) |
| [`Solution.lean`](Solution.lean) | 128 | Discharges all 7 headline theorems of `Challenge.lean` from `WOW199` |
| [`AxiomAudit.lean`](AxiomAudit.lean) | 184 | Kernel `#print axioms` audit across 141 exported theorems (logged in [`AXIOM_AUDIT.log`](AXIOM_AUDIT.log)) |
| [`WOW199.lean`](WOW199.lean) | 188 | Top-level exports and assembly of `conjecture199_of_vertexConnectivity_le_two` & `_le_three` |
| [`WOW199/Defs.lean`](WOW199/Defs.lean) | 576 | `vertexConnectivity`, `largestInducedTreeSize`, induced-tree builders, walk/list helpers |
| [`WOW199/ChvatalErdos.lean`](WOW199/ChvatalErdos.lean) | 1,101 | $\alpha \le 2$ decomposition, Menger-free Chvátal–Erdős traceability, $\operatorname{tree} \le 3$, universal-vertex stability |
| [`WOW199/ToughnessAndExtremal.lean`](WOW199/ToughnessAndExtremal.lean) | 812 | Clique-separator toughness ($2c(G-S) \le |S| + 2\kappa + 1$) and unbounded-$\alpha$ family $M_m$ |
| [`WOW199/ClawFreeP5Free.lean`](WOW199/ClawFreeP5Free.lean) | 2,439 | Self-contained Ryjáček closure, Type-P potential, and root-graph $\{K_{1,3}, P_5\}$-free Hamiltonicity |
| [`WOW199/ClawFreeP6Free.lean`](WOW199/ClawFreeP6Free.lean) | 1,851 | Broersma–Veldman $\{K_{1,3}, P_6\}$-free Hamiltonicity via dominating root cycles |
| [`WOW199/ClawFreeAllKappa.lean`](WOW199/ClawFreeAllKappa.lean) | 8,850 | Self-contained Nash-Williams–Tutte, Jaeger collapsibility, unconditional Zhan–Ryjáček $\kappa \ge 7$ Hamiltonicity, and **complete all-$\kappa$ claw-free resolution** |
| [`WOW199/ClawStructure.lean`](WOW199/ClawStructure.lean) | 1,517 | 13-class induced-claw partition, forced joins, and $B_2$ $\alpha(T \cup U) \le 2$ reduction |
| [`WOW199/ClawTraceable.lean`](WOW199/ClawTraceable.lean) | 2,050 | Distance-2 module theorem and $\kappa = 2$ induced-claw traceability proof |
| [`WOW199/UniversalToughness.lean`](WOW199/UniversalToughness.lean) | 1,618 | Arbitrary-separator Universal Toughness and odd-$\kappa$ parity upgrade (all $\kappa \ge 1$) |
| [`WOW199/SplitTraceable.lean`](WOW199/SplitTraceable.lean) | 3,024 | Bondy–Chvátal bipartite Hamiltonicity and dense-clique ($|K| < 2\kappa$) split traceability |
| [`WOW199/SplitGeneral.lean`](WOW199/SplitGeneral.lean) | 2,046 | Plotkin quadratic sum, balanced boundary $|I| = |K|$ (all $\kappa \ge 1$), and all $\kappa \le 3$ split graphs |
| [`WOW199/SplitAllKappa.lean`](WOW199/SplitAllKappa.lean) | 2,717 | Universal/Strong Flow, Two-Line Cancellation, $\frac{3}{2}$-Plotkin, 2-Hall + Woodall segment bound, $4|I| \le 5\kappa + 4$ & $|I| \le \kappa + 3$ traceability |
| [`WOW199/SplitNonHamiltonian.lean`](WOW199/SplitNonHamiltonian.lean) | 839 | Infinite open-regime non-Hamiltonian WOWII #199 split family $G_k$ ($k \ge 4$, $|K| = 2k, |I| = k + 3$) |
| [`WOW199/SplitLinearForest.lean`](WOW199/SplitLinearForest.lean) | 2,283 | Apex-augmented linear-forest theory, cherry-shift $K_0 = \emptyset$ elimination, and the Linear-Forest 1-Swap Theorem (`split_linearForest_oneSwap`) |
| [`WOW199/SplitComplete.lean`](WOW199/SplitComplete.lean) | 1,606 | Cross-distance & concave-chord double-counting, 3-stage symbolic + kernel `decide` elimination, and **complete all-$\kappa$ split-graph resolution (`split_wow199_complete`)** |
| [`WOW199/BipartiteAndChordal.lean`](WOW199/BipartiteAndChordal.lean) | 2,306 | All-$\kappa$ bipartite resolution (`bipartite_wow199_complete`, `_hamiltonian`), clique-separator quotient traceability & heredity, uniform clique-star chordal resolution |
| [`WOW199/NonUniformChordalStar.lean`](WOW199/NonUniformChordalStar.lean) | 9,689 | Exact $K_2$-reduction, Case A collapse, hybrid linear-forest 1-swap, and **complete all-$\kappa$ non-uniform nested / $C_4$-free / chordal clique-star resolution** |
| [`WOW199/UniversalPlotkinAndBlowup.lean`](WOW199/UniversalPlotkinAndBlowup.lean) | 1,680 | General-separator Plotkin defect inequality, clique-separator asymptotic 2-toughness, exact clique blow-up tree invariance, and arbitrary-diameter tree clique-blowup closure |
| [`WOW199/GeneralOrderAndTightScattering.lean`](WOW199/GeneralOrderAndTightScattering.lean) | 452 | All-$\kappa$ tight scattering-1 traceability ($2|I| = |V| + 1, |I| \le 2\kappa$) and $|V(G)| \le 2\kappa(G) + 5$ Jung order threshold |
| [`WOW199/GeneralOrder2k6.lean`](WOW199/GeneralOrder2k6.lean) | 2,065 | All-$\kappa$ balanced-partition traceability and **$|V(G)| \le 2\kappa(G) + 6$ general-graph order threshold** |
| [`WOW199/IntervalAndCograph.lean`](WOW199/IntervalAndCograph.lean) | 1,811 | All-$\kappa$ interval graphs (Keil greedy-path duality), cographs / $P_4$-free (Seinsche–Jung path-cover duality), and complete multipartite graphs |
| [`WOW199/NonCliquePlotkinSharpness.lean`](WOW199/NonCliquePlotkinSharpness.lean) | 1,624 | Non-clique component branch bound, small-cut all-cliques theorem, and infinite cycle-blowup family $C_L(t; m)$ proving Universal Toughness slope $1$ is asymptotically sharp |
| [`WOW199/QuasiSplitAndBBV.lean`](WOW199/QuasiSplitAndBBV.lean) | 1,818 | All-$\kappa$ quasi-split matching-deleted clique resolution ($G[S] = K_s - M, \operatorname{disjNonAdj} = 0$) and generalized BBV impossibility ($\kappa \ge 3$) |
| [`WOW199/WoodallHopping.lean`](WOW199/WoodallHopping.lean) | 1,969 | Self-contained Woodall Hopping Lemma (1973) and 1-toughness $|Y| + 2 \le |X|$ bound |
| [`WOW199/BigalkeJungContraction.lean`](WOW199/BigalkeJungContraction.lean) | 1,907 | Minimal clique-component contraction $H^* = H / R$ and frozen linear Woodall setup |
| [`WOW199/BigalkeJung.lean`](WOW199/BigalkeJung.lean) | 3,402 | Universal-Vertex Bigalke–Jung Hamiltonicity & all-$\kappa$ $\alpha \le \kappa + 2$ traceability |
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
```

All 141 exported headline theorems depend strictly on Lean 4's three standard logical axioms `[propext, Classical.choice, Quot.sound]` (recorded verbatim in [`AXIOM_AUDIT.log`](AXIOM_AUDIT.log)).

## References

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
