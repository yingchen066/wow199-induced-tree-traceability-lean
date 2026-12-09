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
