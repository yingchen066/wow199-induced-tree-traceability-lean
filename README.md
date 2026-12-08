# WOWII Conjecture 199: Induced Trees, Connectivity, and Traceability in Lean 4

Machine-checked Lean 4 (`v4.36.0` + Mathlib4 `fc4f59e5`) formalization of original structural traceability theorems toward **Written on the Wall II Conjecture 199** (Graffiti.pc, January 12, 2006), matching `FormalConjectures/WrittenOnTheWallII/GraphConjecture199.lean` and the verbatim definitions of `SimpleGraph.vertexConnectivity` and `SimpleGraph.largestInducedTreeSize` in `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/{Connectivity,LargestInducedTree}.lean` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) with `0 sorry` outside `Challenge.lean`, `0` custom axioms, and `0 native_decide`.

## Target Conjecture & Scope Disclosure

**WOWII Conjecture 199** (DeLaViña / Graffiti.pc, 2006) states:
> For every finite simple connected graph $G$ on $n > 1$ vertices, if $\operatorname{tree}(G) - 2 \le \kappa(G)$, then $G$ has a Hamiltonian path.

**Scope disclosure**: The general conjecture for $\kappa(G) \ge 3$ remains open. This repository resolves the full **$\kappa(G) \le 2$** regime (in particular proving that every 2-connected $\{P_5, K_{1,4}, \text{fork}\}$-free graph is traceable, strictly extending the $\kappa(G) \le 1$ case in `formal-conjectures` PR `#8949` and extending the forbidden-pair classification of Wang–Xiong, *Electron. J. Combin.* 32(3), #P3.5, 2025), and establishes general-$\kappa$ structural, toughness, and unbounded-independence-number results.

## Headline Theorems (`Challenge.lean` / `Solution.lean`)

All seven headline theorems are stated over Mathlib-only imports in [`Challenge.lean`](Challenge.lean) and proved without `sorry` in [`Solution.lean`](Solution.lean):

1. **`WOW199Challenge.conjecture199_of_vertexConnectivity_le_two`** (*Full $\kappa(G) \le 2$ Resolution of WOWII #199*):
   Every finite connected graph $G$ on $n > 1$ vertices with $\kappa(G) \le 2$ and $\operatorname{tree}(G) - 2 \le \kappa(G)$ has a Hamiltonian path.
2. **`WOW199Challenge.largestInducedTreeSize_le_four_traceable`** (*2-Connected $\{P_5, K_{1,4}, \text{fork}\}$-Free Traceability*):
   Every 2-connected graph $G$ with $\operatorname{tree}(G) \le 4$ has a Hamiltonian path. (Notice that $\{K_{1,4}, P_5\}$-free fails for 2-connected traceability — e.g. the 10-vertex split graph $K_4 + \binom{4}{2}$ contains a fork — so adding the third 5-vertex tree `fork` yields an exact boundary extension of Wang–Xiong 2025 Theorem 1.)
3. **`WOW199Challenge.clawFree_p5Free_isHamiltonian`** (*Self-Contained Ryjáček Closure & $\{K_{1,3}, P_5\}$-Free Hamiltonicity*):
   Every 2-connected $\{K_{1,3}, P_5\}$-free graph on at least 3 vertices is Hamiltonian (`G.IsHamiltonian`).
4. **`WOW199Challenge.chvatal_erdos_traceable`** (*Menger-Free Chvátal–Erdős Traceability, All $\kappa \ge 1$*):
   Every connected graph $G$ ($n > 1$) with $\alpha(G) \le \kappa(G) + 1$ has a Hamiltonian path.
5. **`WOW199Challenge.cliqueSeparator_toughness`** (*General-$\kappa$ Clique-Separator Toughness, All $\kappa \ge 1$*):
   In any connected graph $G$ ($n > 1$) with $\operatorname{tree}(G) - 2 \le \kappa(G)$, every clique $S$ satisfies both the exact traceability toughness bound $c(G - S) \le |S| + 1$ and the quadratic double-star bound $2\,c(G - S) \le |S| + 2\kappa(G) + 1$ (in particular $c(G - S) \le |S|$ whenever $|S| \ge 2\kappa(G)$).
6. **`WOW199Challenge.conjecture199_of_universal_vertex`** (*Universal-Vertex / Complete-Join Stability, All $\kappa \ge 1$*):
   Every graph on $n > 1$ vertices containing a universal vertex (in particular every complete join $K_\ell \vee F$ with $\ell \ge 1$) and satisfying $\operatorname{tree}(G) - 2 \le \kappa(G)$ has a Hamiltonian path.
7. **`WOW199Challenge.unbounded_alpha_family`** (*Sharpness & Failure of Chvátal–Erdős at $\kappa = 2, \operatorname{tree} = 4$*):
   For every $m \ge 1$, there exists an explicit connected split graph $M_m$ on $3m + 2$ vertices with $\kappa(M_m) = 2$, $\operatorname{tree}(M_m) = 4$ (exact WOWII #199 equality), and $\alpha(M_m) \ge m + 2$, proving that $\alpha(G)$ is unbounded under the hypothesis of WOWII #199 even at $\kappa = 2$.

## Module Architecture (`8,867` lines total)

| File | Lines | Role |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 150 | Self-contained Mathlib-only Palomar specification matching `formal-conjectures` verbatim |
| [`Solution.lean`](Solution.lean) | 128 | Discharges all 7 headline theorems of `Challenge.lean` from `WOW199` |
| [`AxiomAudit.lean`](AxiomAudit.lean) | 32 | `#print axioms` verification for all 7 headline theorems + 2 core theorems |
| [`WOW199.lean`](WOW199.lean) | 62 | Top-level assembly combining claw-free and induced-claw branches |
| [`WOW199/Defs.lean`](WOW199/Defs.lean) | 576 | `vertexConnectivity`, `largestInducedTreeSize`, induced-tree builders (`K_{1,m}`, double-star, `P₅`, `K_{1,4}`, `fork`), and list-to-walk Hamiltonian path helpers |
| [`WOW199/ChvatalErdos.lean`](WOW199/ChvatalErdos.lean) | 1,101 | `α ≤ 2` path/two-clique decomposition, Menger-free Chvátal–Erdős traceability, `tree(G) ≤ 3` traceability, and universal-vertex stability |
| [`WOW199/ToughnessAndExtremal.lean`](WOW199/ToughnessAndExtremal.lean) | 812 | General-$\kappa$ clique-separator toughness via star + double-star double-counting and the infinite extremal family $M_m$ |
| [`WOW199/ClawFreeP5Free.lean`](WOW199/ClawFreeP5Free.lean) | 2,439 | Self-contained Ryjáček local-completion closure (preserving 2-connectivity, claw-freeness, `P₅`-freeness, and Hamiltonicity via Type-P potential) + triangle-free `P₆`-free root graph classification (`Star`, `C₅`, dominating `C₄`) |
| [`WOW199/ClawStructure.lean`](WOW199/ClawStructure.lean) | 1,517 | Induced-claw 11-bucket forced join/clique table, Distance-2 Module Theorem for $R = V(G) \setminus N[K]$, pigeonhole independent-4-set classification in $N[K]$, and `α(T ∪ U) ≤ 2` bounds |
| [`WOW199/ClawTraceable.lean`](WOW199/ClawTraceable.lean) | 2,050 | Complete constructive traceability proof for induced-claw 2-connected graphs with $\operatorname{tree}(G) \le 4$: Subcases B1 (`α ≤ 3`), B2 (`R = ∅, α = 4`), B3a (single-bucket `R`-module contraction & expansion by strong induction), and B3b (multi-bucket `R`-attachment explicit spanning path) |

## Build & Verification

```bash
lake --wfail build WOW199 Solution
lake build Challenge
lake env lean -DwarningAsError=true AxiomAudit.lean
```

All exported theorems depend strictly on Lean 4's three foundational axioms `[propext, Classical.choice, Quot.sound]` (recorded in [`AXIOM_AUDIT.log`](AXIOM_AUDIT.log)).

## References

- E. DeLaViña, *Written on the Wall II: Conjectures of Graffiti.pc* (Conjecture 199, Jan. 12, 2006), http://cms.uhd.edu/faculty/delavinae/research/wowII/all.html#conj199
- S. Wang and L. Xiong, *Forbidden Pairs for Traceability of 2-Connected Graphs*, Electron. J. Combin. 32(3) (2025), #P3.5 ([`doi:10.37236/12175`](https://doi.org/10.37236/12175))
- Z. Ryjáček, *On a Closure Concept in Claw-Free Graphs*, J. Combin. Theory Ser. B 70 (1997), 217–224
- V. Chvátal and P. Erdős, *A Note on Hamiltonian Circuits*, Discrete Math. 2 (1972), 111–113

## License

Apache License 2.0 ([`LICENSE`](LICENSE)).
