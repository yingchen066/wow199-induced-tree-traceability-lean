/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import WOW199.Defs
public import WOW199.ChvatalErdos
public import WOW199.ToughnessAndExtremal
public import WOW199.ClawStructure
public import WOW199.ClawFreeP5Free
public import WOW199.ClawTraceable
public import WOW199.UniversalToughness
public import WOW199.SplitTraceable
public import WOW199.SplitGeneral
public import WOW199.ClawFreeP6Free
public import WOW199.K3Structure
public import WOW199.WoodallHopping
public import WOW199.K3Assembly

/-!
# Written on the Wall II — Conjecture 199: Main Assembly

Combines the claw-free `P₅`-free Ryjáček-closure theorem (`WOW199.ClawFreeP5Free`) and the
induced-claw bucket/module decomposition (`WOW199.ClawStructure`, `WOW199.ClawTraceable`)
with `WOW199.ChvatalErdos` and `WOW199.ToughnessAndExtremal` to prove:

1. `largestInducedTreeSize_le_four_traceable`: Every 2-connected graph with `tree(G) ≤ 4`
   (equivalently `{P₅, K_{1,4}, fork}`-free) has a Hamiltonian path — extending
   Wang–Xiong (*Electron. J. Combin.* 32(3), #P3.5, 2025).
2. `conjecture199_of_vertexConnectivity_le_two`: Full resolution of WOWII Conjecture 199
   for every graph with `κ(G) ≤ 2` — strictly advancing PR `#8949` (`κ ≤ 1`) to `κ ≤ 2`.
3. General-`κ` and `κ = 3` extensions across Routes A, B, and C:
   - `WOW199.UniversalToughness`: Universal Toughness (`c(G - S) ≤ |S| + 1` for all `κ ≥ 1`,
     plus sharp odd-`κ` parity toughness).
   - `WOW199.SplitTraceable` & `WOW199.SplitGeneral`: Split-graph WOWII #199 for all `κ ≥ 1`
     when `|K| < 2κ` or `|I| = |K|`, and for ALL connected split graphs with `κ(G) ≤ 3`.
   - `WOW199.ClawFreeP6Free`: Broersma–Veldman (1990) Hamiltonicity of `2`-connected
     `{K_{1,3}, P₆}`-free graphs and full claw-free WOWII #199 for `κ = 3`.
   - `WOW199.K3Structure`, `WOW199.WoodallHopping`, `WOW199.K3Assembly`: Woodall's Hopping
     Lemma (1973), Chvátal–Erdős Hamiltonicity (1972), `G ∨ K₁` `1`-toughness bridge, `m = 1`
     Hamiltonicity, Layer-3 five-core/four-core/two-cluster/distance-2/arbitrary-distance
     structural theorems, 2-vertex inductive module-fan reduction, and 2-connected good-endpoint
     Hamiltonian path theorem.
-/

@[expose] public section

namespace WOW199

open SimpleGraph

/-- Every 2-connected graph with `largestInducedTreeSize G ≤ 4` has a Hamiltonian path. -/
theorem largestInducedTreeSize_le_four_traceable
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α)
    (h2 : 2 ≤ vertexConnectivity G)
    (ht : largestInducedTreeSize G ≤ 4) :
    HasHamiltonianPath G := by
  by_cases hclaw : IsClawFree G
  · exact clawFree_p5Free_hasHamiltonianPath G h2 hclaw (isP5Free_of_tree_le_four ht)
  · unfold IsClawFree at hclaw
    push Not at hclaw
    obtain ⟨c, x, y, z, hxy, hxz, hyz, hcx, hcy, hcz, hnxy, hnxz, hnyz⟩ := hclaw
    exact inducedClaw_traceable G h2 ht ⟨c, x, y, z, hxy, hxz, hyz, hcx, hcy, hcz, hnxy, hnxz, hnyz⟩

/-- Full resolution of WOWII Conjecture 199 for all graphs with `vertexConnectivity G ≤ 2`. -/
theorem conjecture199_of_vertexConnectivity_le_two
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (h : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hκ2 : vertexConnectivity G ≤ 2) :
    HasHamiltonianPath G := by
  by_cases hle1 : vertexConnectivity G ≤ 1
  · exact largestInducedTreeSize_le_three_traceable G h (by omega)
  · have h2 : 2 ≤ vertexConnectivity G := by omega
    have ht : largestInducedTreeSize G ≤ 4 := by omega
    exact largestInducedTreeSize_le_four_traceable G h2 ht

end WOW199
