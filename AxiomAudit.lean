/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import WOW199
public import Solution

/-!
# Axiom Audit for `WOW199` and `Solution`

Verifies that all seven headline theorems in `WOW199Challenge` and all underlying
`WOW199` theorems (both `κ ≤ 2` baseline and Routes A/B/C general-`κ` / `κ = 3` extensions)
depend solely on standard Lean 4 logical axioms (`[propext, Classical.choice, Quot.sound]`):
- `0 sorryAx`
- `0 Lean.ofReduceBool` / `0 Lean.trustCompiler` (`0 native_decide`)
- `0` custom axioms
-/

@[expose] public section

#print axioms WOW199Challenge.conjecture199_of_vertexConnectivity_le_two
#print axioms WOW199Challenge.largestInducedTreeSize_le_four_traceable
#print axioms WOW199Challenge.clawFree_p5Free_isHamiltonian
#print axioms WOW199Challenge.chvatal_erdos_traceable
#print axioms WOW199Challenge.cliqueSeparator_toughness
#print axioms WOW199Challenge.conjecture199_of_universal_vertex
#print axioms WOW199Challenge.unbounded_alpha_family
#print axioms WOW199.inducedClaw_traceable
#print axioms WOW199.largestInducedTreeSize_le_three_traceable
-- Route A: Universal Toughness & Odd-κ Parity Toughness (all κ ≥ 1)
#print axioms WOW199.componentNeighborhood_bounds
#print axioms WOW199.universal_toughness
#print axioms WOW199.universal_toughness_odd_kappa
-- Route B: Split-Graph Traceability (all κ ≥ 1 for |K| < 2κ or |I| = |K|; all connected split graphs for κ ≤ 3)
#print axioms WOW199.bipartite_chvatal_hamiltonian
#print axioms WOW199.split_wow199_of_card_clique_lt_two_mul
#print axioms WOW199.split_high_deg_reinsertion
#print axioms WOW199.split_clique_vertex_reinsertion_of_adj_indep
#print axioms WOW199.split_clique_vertex_reinsertion_of_card_lt
#print axioms WOW199.split_plotkin_sum
#print axioms WOW199.split_wow199_of_card_indep_eq_card_clique
#print axioms WOW199.split_wow199_of_vertexConnectivity_le_three
-- Route C1: Claw-Free P₆-Free (Broersma–Veldman 1990) & κ = 3 Claw-Free WOWII #199
#print axioms WOW199.isP6Free_of_tree_le_five
#print axioms WOW199.clawFree_p6Free_isHamiltonian
#print axioms WOW199.clawFree_p6Free_hasHamiltonianPath
#print axioms WOW199.wow199_k3_clawFree_isHamiltonian
#print axioms WOW199.wow199_k3_clawFree_hasHamiltonianPath
-- Route C2/C3: κ = 3 Structural, Hopping & Assembly Theorems
#print axioms WOW199.joinK1_one_tough
#print axioms WOW199.joinK1_vertexConnectivity
#print axioms WOW199.joinK1_isHamiltonian_iff_hasHamiltonianPath
#print axioms WOW199.joinK1_indepSet_proj
#print axioms WOW199.sharp_toughness_k3
#print axioms WOW199.m1_extHub_isClique
#print axioms WOW199.k3_m1_isHamiltonian
#print axioms WOW199.k3_m1_hasHamiltonianPath
#print axioms WOW199.k3_fiveCore_elimination
#print axioms WOW199.k3_twoCluster_crossBlock
#print axioms WOW199.k3_fourCore_collapse
#print axioms WOW199.k3_k14_distance2_module
#print axioms WOW199.woodall_hopping_levels
#print axioms WOW199.woodall_hopping_lemma
#print axioms WOW199.woodall_hopping_one_tough
#print axioms WOW199.chvatal_erdos_hamiltonian
#print axioms WOW199.k3_module_fan_reduction
#print axioms WOW199.k3_threeCore_propagation
#print axioms WOW199.goodEndpoint_hamiltonianPath_of_twoConnected
-- Universal-Vertex Bigalke–Jung & All-κ α ≤ κ + 2 Traceability
#print axioms WOW199.exists_reduced_linear_setup
#print axioms WOW199.bigalke_jung_universal_hamiltonian
#print axioms WOW199.traceable_of_scattering_le_one_alpha_le_kappa_add_two
#print axioms WOW199.wow199_traceable_of_alpha_le_kappa_add_two
-- κ = 3 (tree(G) ≤ 5) Full 8-Case Closure & Headline General-Graph Theorems
#print axioms WOW199.goodEndpoint_pathCover
#print axioms WOW199.k3_maxNbhd_classification
#print axioms WOW199.k3_twoPureS1_reduction
#print axioms WOW199.k3_no_disjoint_multiLeaf
#print axioms WOW199.k3_m2_hasHamiltonianPath
#print axioms WOW199.k3_fan_kill_of_anchored_leaves
#print axioms WOW199.k3_case5_hasHamiltonianPath
#print axioms WOW199.k3_case6_hasHamiltonianPath
#print axioms WOW199.k3_case8_hasHamiltonianPath
#print axioms WOW199.k3_case9_hasHamiltonianPath
#print axioms WOW199.k3_case4_exception_hasHamiltonianPath
#print axioms WOW199.k3_case4_noException_hasHamiltonianPath
#print axioms WOW199.k3_case7_hasHamiltonianPath
#print axioms WOW199.largestInducedTreeSize_le_five_traceable
#print axioms WOW199.conjecture199_of_vertexConnectivity_le_three
-- Stage 2: All-κ Split-Graph Structural Theory, Linear-Factor & α ≤ κ + 3 Traceability, and Non-Hamiltonian Sharpness
#print axioms WOW199.split_wow199_universal_toughness
#print axioms WOW199.split_wow199_flow_condition
#print axioms WOW199.split_wow199_strong_flow_condition
#print axioms WOW199.split_wow199_twoLine_cancellation
#print axioms WOW199.split_wow199_plotkin_three_halves_threshold
#print axioms WOW199.split_stitch_of_twoHall
#print axioms WOW199.split_twoHall_reduction
#print axioms WOW199.split_woodall_segment_bound
#print axioms WOW199.split_minimal_obstruction
#print axioms WOW199.split_wow199_of_card_indep_le_five_fourths
#print axioms WOW199.split_wow199_of_card_indep_le_kappa_add_three
#print axioms WOW199.openNonHamSplitGraph_connected_and_kappa
#print axioms WOW199.openNonHamSplitGraph_tree
#print axioms WOW199.openNonHamSplitGraph_traceable
#print axioms WOW199.openNonHamSplitGraph_not_hamiltonian
#print axioms WOW199.openNonHamSplitGraph_spec
-- Stage 3: Complete All-κ Split-Graph Resolution (Linear-Forest 1-Swap + Cross-Distance Concavity + Exact All-κ Closure)
#print axioms WOW199.split_linearForest_oneSwap
#print axioms WOW199.split_cross_sum_le
#print axioms WOW199.split_phi_sum_le_int
#print axioms WOW199.split_phi_k_bound
#print axioms WOW199.split_phi_r_bound
#print axioms WOW199.split_cross_concave_chord_bound
#print axioms WOW199.split_wow199_complete
