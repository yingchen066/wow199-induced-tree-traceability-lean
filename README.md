# WOWII Conjecture 199: Induced Trees, Connectivity, and Traceability in Lean 4

Machine-checked Lean 4 (`v4.36.0` + Mathlib4 `fc4f59e5`) formalization of original structural traceability theorems resolving **Written on the Wall II Conjecture 199** (Graffiti.pc, January 12, 2006) for:
1. **All finite connected graphs with $\kappa(G) \le 3$** (`WOW199.conjecture199_of_vertexConnectivity_le_three`), AND
2. **All finite connected split graphs across every $\kappa(G) \ge 1$** (`WOW199.split_wow199_complete`, with **zero** restrictions on $\kappa(G)$, $|K|$, or $|I|$),

together with **Universal Toughness** (all $\kappa \ge 1$), **Universal-Vertex Bigalke–Jung Hamiltonicity** (all-$\kappa$ traceability for $\alpha(G) \le \kappa(G) + 2$), **Broersma–Veldman $\{K_{1,3}, P_6\}$-free Hamiltonicity**, and an **open-regime non-Hamiltonian split-graph sharpness family** ($G_k$ for all $k \ge 4$) pinning down the exact traceability-vs-Hamiltonicity boundary.

All definitions match `FormalConjectures/WrittenOnTheWallII/GraphConjecture199.lean` and `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/{Connectivity,LargestInducedTree}.lean` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) verbatim, compiled across **33 files / 64,091 lines / 1,029 declarations** with `0 sorry` outside `Challenge.lean`, `0` custom axioms, `0 native_decide`, `0 maxHeartbeats` overrides, and `0` compiler warnings.

## Target Conjecture & Scope Disclosure

**WOWII Conjecture 199** (DeLaViña / Graffiti.pc, 2006) states:
> For every finite simple connected graph $G$ on $n > 1$ vertices, if $\operatorname{tree}(G) - 2 \le \kappa(G)$, then $G$ has a Hamiltonian path.

**Scope disclosure**: The general conjecture for **non-split** graphs with $\kappa(G) \ge 4$ remains open. This repository completely resolves:
- The entire **$\kappa(G) \le 3$** regime for all finite connected graphs (proving that every 2-connected graph with $\operatorname{tree}(G) \le 4$ and every 3-connected graph with $\operatorname{tree}(G) \le 5$ is traceable, advancing both `formal-conjectures` PR `#8949` ($\kappa \le 1$) and our Palomar-registered $\kappa \le 2$ baseline to $\kappa \le 3$).
- The entire **all-$\kappa$ split-graph class** (`WOW199.split_wow199_complete`): every finite connected split graph $G = (K, I)$ satisfying $\operatorname{tree}(G) - 2 \le \kappa(G)$ has a Hamiltonian path for **all** $\kappa(G) \ge 1$, with zero restrictions on $\kappa$, $|K|$, or $|I|$.
- Sharp general-$\kappa$ structural and traceability theorems valid for all finite connected graphs with $\kappa(G) \ge 1$.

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

### 2. Palomar v0.4 Baseline Interface (`Challenge.lean` / `Solution.lean`, Preserved Verbatim)

All seven original Palomar-compared theorems remain untouched in [`Challenge.lean`](Challenge.lean) and proved without `sorry` in [`Solution.lean`](Solution.lean):
- `WOW199Challenge.conjecture199_of_vertexConnectivity_le_two`
- `WOW199Challenge.largestInducedTreeSize_le_four_traceable`
- `WOW199Challenge.clawFree_p5Free_isHamiltonian`
- `WOW199Challenge.chvatal_erdos_traceable`
- `WOW199Challenge.cliqueSeparator_toughness`
- `WOW199Challenge.conjecture199_of_universal_vertex`
- `WOW199Challenge.unbounded_alpha_family`

## Module Architecture (`33` Lean files, `64,091` lines total)

| File | Lines | Role |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 150 | Self-contained Mathlib-only Palomar v0.4 specification ($\kappa \le 2$ baseline) |
| [`Solution.lean`](Solution.lean) | 128 | Discharges all 7 headline theorems of `Challenge.lean` from `WOW199` |
| [`AxiomAudit.lean`](AxiomAudit.lean) | 117 | Kernel `#print axioms` audit across 86 exported theorems (logged in [`AXIOM_AUDIT.log`](AXIOM_AUDIT.log)) |
| [`WOW199.lean`](WOW199.lean) | 128 | Top-level exports and assembly of `conjecture199_of_vertexConnectivity_le_two` & `_le_three` |
| [`WOW199/Defs.lean`](WOW199/Defs.lean) | 576 | `vertexConnectivity`, `largestInducedTreeSize`, induced-tree builders, walk/list helpers |
| [`WOW199/ChvatalErdos.lean`](WOW199/ChvatalErdos.lean) | 1,101 | $\alpha \le 2$ decomposition, Menger-free Chvátal–Erdős traceability, $\operatorname{tree} \le 3$, universal-vertex stability |
| [`WOW199/ToughnessAndExtremal.lean`](WOW199/ToughnessAndExtremal.lean) | 812 | Clique-separator toughness ($2c(G-S) \le |S| + 2\kappa + 1$) and unbounded-$\alpha$ family $M_m$ |
| [`WOW199/ClawFreeP5Free.lean`](WOW199/ClawFreeP5Free.lean) | 2,439 | Self-contained Ryjáček closure, Type-P potential, and root-graph $\{K_{1,3}, P_5\}$-free Hamiltonicity |
| [`WOW199/ClawFreeP6Free.lean`](WOW199/ClawFreeP6Free.lean) | 1,851 | Broersma–Veldman $\{K_{1,3}, P_6\}$-free Hamiltonicity via dominating root cycles |
| [`WOW199/ClawStructure.lean`](WOW199/ClawStructure.lean) | 1,517 | 13-class induced-claw partition, forced joins, and $B_2$ $\alpha(T \cup U) \le 2$ reduction |
| [`WOW199/ClawTraceable.lean`](WOW199/ClawTraceable.lean) | 2,050 | Distance-2 module theorem and $\kappa = 2$ induced-claw traceability proof |
| [`WOW199/UniversalToughness.lean`](WOW199/UniversalToughness.lean) | 1,618 | Arbitrary-separator Universal Toughness and odd-$\kappa$ parity upgrade (all $\kappa \ge 1$) |
| [`WOW199/SplitTraceable.lean`](WOW199/SplitTraceable.lean) | 3,024 | Bondy–Chvátal bipartite Hamiltonicity and dense-clique ($|K| < 2\kappa$) split traceability |
| [`WOW199/SplitGeneral.lean`](WOW199/SplitGeneral.lean) | 2,046 | Plotkin quadratic sum, balanced boundary $|I| = |K|$ (all $\kappa \ge 1$), and all $\kappa \le 3$ split graphs |
| [`WOW199/SplitAllKappa.lean`](WOW199/SplitAllKappa.lean) | 2,717 | Universal/Strong Flow, Two-Line Cancellation, $\frac{3}{2}$-Plotkin, 2-Hall + Woodall segment bound, $4|I| \le 5\kappa + 4$ & $|I| \le \kappa + 3$ traceability |
| [`WOW199/SplitNonHamiltonian.lean`](WOW199/SplitNonHamiltonian.lean) | 839 | Infinite open-regime non-Hamiltonian WOWII #199 split family $G_k$ ($k \ge 4$, $|K| = 2k, |I| = k + 3$) |
| [`WOW199/SplitLinearForest.lean`](WOW199/SplitLinearForest.lean) | 2,283 | Apex-augmented linear-forest theory, cherry-shift $K_0 = \emptyset$ elimination, and the Linear-Forest 1-Swap Theorem (`split_linearForest_oneSwap`) |
| [`WOW199/SplitComplete.lean`](WOW199/SplitComplete.lean) | 1,606 | Cross-distance & concave-chord double-counting, 3-stage symbolic + kernel `decide` elimination, and **complete all-$\kappa$ split-graph resolution (`split_wow199_complete`)** |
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

All 86 exported headline theorems depend strictly on Lean 4's three standard logical axioms `[propext, Classical.choice, Quot.sound]` (recorded verbatim in [`AXIOM_AUDIT.log`](AXIOM_AUDIT.log)).

## References

- A. Bigalke and H. A. Jung, *Über Hamiltonsche Kreise und unabhängige Ecken in Graphen*, Monatsh. Math. 88(3) (1979), 195–210 ([`doi:10.1007/BF01295234`](https://doi.org/10.1007/BF01295234))
- J. A. Bondy and V. Chvátal, *A method in graph theory*, Discrete Math. 15(2) (1976), 111–135 ([`doi:10.1016/0012-365X(76)90078-9`](https://doi.org/10.1016/0012-365X(76)90078-9))
- H. J. Broersma and H. J. Veldman, *Restrictions on induced subgraphs ensuring hamiltonicity or pancyclicity of $K_{1,3}$-free graphs*, in Contemporary Methods in Graph Theory (1990), 181–194
- V. Chvátal and P. Erdős, *A Note on Hamiltonian Circuits*, Discrete Math. 2(2) (1972), 111–113 ([`doi:10.1016/0012-365X(72)90068-4`](https://doi.org/10.1016/0012-365X(72)90068-4))
- E. DeLaViña, *Written on the Wall II: Conjectures of Graffiti.pc* (Conjecture 199, Jan. 12, 2006), http://cms.uhd.edu/faculty/delavinae/research/wowII/all.html#conj199
- P. Hall, *On representatives of subsets*, J. London Math. Soc. s1-10(1) (1935), 26–30 ([`doi:10.1112/jlms/s1-10.37.26`](https://doi.org/10.1112/jlms/s1-10.37.26))
- Z. Ryjáček, *On a Closure Concept in Claw-Free Graphs*, J. Combin. Theory Ser. B 70(2) (1997), 217–224 ([`doi:10.1006/jctb.1996.1732`](https://doi.org/10.1006/jctb.1996.1732))
- S. Wang and L. Xiong, *Forbidden Pairs for Traceability of 2-Connected Graphs*, Electron. J. Combin. 32(3) (2025), #P3.5 ([`doi:10.37236/12175`](https://doi.org/10.37236/12175))
- D. R. Woodall, *The Binding Number of a Graph and Its Anderson Number*, J. Combin. Theory Ser. B 15(3) (1973), 225–255 ([`doi:10.1016/0095-8956(73)90038-5`](https://doi.org/10.1016/0095-8956(73)90038-5))

## License

Apache License 2.0 ([`LICENSE`](LICENSE)).
