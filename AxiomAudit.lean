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

Verifies that all seven headline theorems in `WOW199Challenge` and all underlying `WOW199`
theorems (the `κ ≤ 2` baseline, Routes A/B/C general-`κ` and `κ = 3` closure, Stages 2–3
all-`κ` split-graph resolution, Stage 4 all-`κ` general non-split theory, non-split class
resolutions, and asymptotic toughness sharpness, Stage 5 all-`κ` claw-free + Zhan–Ryjáček,
non-uniform chordal clique-star, `|V| ≤ 2κ + 6`, quasi-split, and generalized BBV impossibility
theorems, Stage 6 unconditional all-`κ` `α ≤ κ + 3`, `|V| ≤ 2κ + 7`, `|V| ≤ 2κ + 8`,
general chordal, bounded non-degree quasi-split, structural barrier theorems, tight cuts,
the 2-factor theorem via perfect matching, cycle splicing,
independent-set closure and triple packing) depend solely
on standard Lean 4 logical axioms (`[propext, Classical.choice, Quot.sound]`):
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
-- Stage 4A: All-κ Bipartite, Clique-Separator Quotient/Heredity, and Uniform Clique-Star Chordal
#print axioms WOW199.bipartite_wow199_hamiltonian
#print axioms WOW199.bipartite_wow199_complete
#print axioms WOW199.cliqueQuotGraph_tree_le
#print axioms WOW199.cliqueQuotGraph_kappa_ge
#print axioms WOW199.cliqueSeparator_quotient_traceable
#print axioms WOW199.cliqueSeparator_piece_wow199
#print axioms WOW199.uniformCliqueStar_wow199_complete
-- Stage 4B: Universal General-Separator Plotkin Defect Inequality & Arbitrary-Diameter Tree Clique-Blowup Chordal
#print axioms WOW199.generalSeparator_plotkin_bound
#print axioms WOW199.cliqueSeparator_plotkin_bound
#print axioms WOW199.generalSeparator_plotkin_nonEdge_bound
#print axioms WOW199.scattering_one_cut_missing_edges
#print axioms WOW199.cliqueBlowup_tree_eq
#print axioms WOW199.cliqueBlowup_hasHamiltonianPath_of_base
#print axioms WOW199.tree_cliqueBlowup_wow199_complete
-- Stage 4C: All-κ Tight Scattering-1 Traceability & Sharp |V| ≤ 2κ + 5 Jung Order Threshold
#print axioms WOW199.wow199_traceable_of_tight_scattering_one
#print axioms WOW199.wow199_traceable_of_card_le_two_kappa_add_five
-- Stage 4D: Complete All-κ Interval, Cograph (P₄-Free), and Complete-Multipartite Resolutions
#print axioms WOW199.interval_scattering_le_one_traceable
#print axioms WOW199.interval_wow199_complete
#print axioms WOW199.isP4Free_compl_iff
#print axioms WOW199.p4Free_disconnected_or_compl_disconnected
#print axioms WOW199.cograph_pathCover_of_scattering
#print axioms WOW199.cograph_scattering_le_one_traceable
#print axioms WOW199.cograph_wow199_complete
#print axioms WOW199.isP4Free_of_completeMultipartite
#print axioms WOW199.completeMultipartite_wow199_complete
-- Stage 4E: Universal Non-Clique Component Branch Bound, Small-Cut All-Cliques, and Cycle-Blowup Toughness Sharpness
#print axioms WOW199.nonClique_component_nbhd_bound
#print axioms WOW199.one_tough_of_all_nonClique_components
#print axioms WOW199.scattering_one_small_cut_all_cliques
#print axioms WOW199.cycleBlowupTrap_kappa_eq
#print axioms WOW199.cycleBlowupTrap_connected
#print axioms WOW199.cycleBlowupTrap_tree_le
#print axioms WOW199.cycleBlowupTrap_wow199
#print axioms WOW199.cycleBlowupTrap_sep_comps
#print axioms WOW199.not_universal_cliquePlotkin_general_sep
#print axioms WOW199.not_universal_sublinear_toughness
-- Stage 5A: Complete All-κ Claw-Free Resolution & Unconditional Zhan–Ryjáček κ ≥ 7 Hamiltonicity
#print axioms WOW199.isPkFree_of_tree_le
#print axioms WOW199.isPkFree_localComplete
#print axioms WOW199.clawFree_sevenConnected_isHamiltonian
#print axioms WOW199.wow199_clawFree_isHamiltonian
#print axioms WOW199.wow199_clawFree_complete
-- Stage 5B: All-κ Balanced-Partition Traceability & Sharp General-Graph Order Threshold |V| ≤ 2κ + 6
#print axioms WOW199.wow199_traceable_of_balanced_indep
#print axioms WOW199.wow199_traceable_of_card_le_two_kappa_add_six
-- Stage 5C: Complete All-κ Non-Uniform Nested / C₄-Free / Chordal Clique-Star Resolution
#print axioms WOW199.isC4Free_of_isChordal
#print axioms WOW199.isNestedCliqueStar_of_isC4Free
#print axioms WOW199.isNestedCliqueStar_of_isChordal
#print axioms WOW199.chordalStar_K2_reduction_step
#print axioms WOW199.chordalStar_caseA_uniform
#print axioms WOW199.chordalStar_caseA_collapse
#print axioms WOW199.chordalStar_delta_le_one_complete
#print axioms WOW199.nestedCliqueStar_wow199_complete
#print axioms WOW199.c4FreeCliqueStar_wow199_complete
#print axioms WOW199.chordalCliqueStar_wow199_complete
-- Stage 5D: All-κ Quasi-Split Matching-Deleted Clique Resolution & Generalized BBV Impossibility
#print axioms WOW199.quasiSplit_matching_wow199_complete
#print axioms WOW199.quasiSplit_matching_high_deg_wow199_complete
#print axioms WOW199.not_wow199_of_generalized_BBV
-- Stage 6A: All-κ General Chordal Structural Closures, Contractions, & Clique-Hall Path Cover
#print axioms WOW199.chordal_nonAdj_common_comp_le_one
#print axioms WOW199.chordal_nonAdj_touching_sum_le
#print axioms WOW199.chordal_scattering_one_small_cut_structure
#print axioms WOW199.chordal_scattering_one_le_3k_div_2_isCliqueStar
#print axioms WOW199.chordal_scattering_one_le_3k_div_2_traceable
#print axioms WOW199.universal_branch_weight_bound
#print axioms WOW199.pendant_star_branch_weight_ge
#print axioms WOW199.chordal_twin_simplicial_reduction
#print axioms WOW199.chordal_simplicial_indep_of_no_twins
#print axioms WOW199.chordal_simplicial_peeling_heredity
#print axioms WOW199.chordal_simplicial_peeling_traceable_iff
#print axioms WOW199.chordal_min_cut_isClique
#print axioms WOW199.chordal_clique_supported_vertex_deletion
#print axioms WOW199.hasUniversalPass_of_Cfull_ended_hamPath
#print axioms WOW199.hasUniversalPass_of_pendant_split_twoHall
#print axioms WOW199.chordal_universal_component_contraction
#print axioms WOW199.chordal_min_cut_star_replacement
#print axioms WOW199.clique_hall_pathCover_traceable
#print axioms WOW199.clique_hall_pathCover_traceable_of_hall
#print axioms WOW199.clique_hall_pathCover_traceable_of_deg_ge
#print axioms WOW199.chordal_inductively_contractible_wow199_complete
-- Stage 6B: All-κ Bounded Non-Degree Quasi-Split & K_s - P₃ Obstruction
#print axioms WOW199.digraph_hamCycle_of_nonDeg_le
#print axioms WOW199.quasiSplit_boundedNonDeg_wow199
#print axioms WOW199.quasiSplit_boundedNonDeg_largeS_wow199
#print axioms WOW199.not_cliqueCompletion_lifting_P3
-- Stage 6C: All-κ Disjoint-MaxNbhd, m = 1 Structural Suite, & Universal sc ≤ 1 Gap ≥ +2 Barriers
#print axioms WOW199.allKappa_no_disjoint_maxNbhd
#print axioms WOW199.allKappa_no_disjoint_maxNbhd_sharp
#print axioms WOW199.allKappa_m1_fiber_isClique
#print axioms WOW199.allKappa_m1_fiber_card_ge
#print axioms WOW199.allKappa_m1_corona_fiber_bound
#print axioms WOW199.allKappa_m1_quotient_isPkFree
#print axioms WOW199.allKappa_m1_quotient_isP4Free_k4_k5
#print axioms WOW199.allKappa_m1_toughness_general
#print axioms WOW199.allKappa_m1_two_tough
#print axioms WOW199.allKappa_m1_simultaneous_two_matching
#print axioms WOW199.connected_pi_ge_two_alpha_ge_pi_add_one
#print axioms WOW199.sc1_separatorJoin_tree_ge_kappa_add_four
#print axioms WOW199.generalizedJung_split_tree_ge_kappa_add_four
-- Stage 6D: All-κ Balanced-Partition Upgrades ((κ=5, m=9) & (κ=4, m=8)) & Order-Threshold Transfers
#print axioms WOW199.balanced_strict_hall_expansion
#print axioms WOW199.wow199_traceable_of_balanced_indep_k5_m9
#print axioms WOW199.wow199_traceable_of_balanced_indep_k4_m8
#print axioms WOW199.wow199_traceable_of_balanced_indep_extended
#print axioms WOW199.wow199_traceable_of_card_le_two_kappa_add_seven_of_alpha_le_add_three
#print axioms WOW199.wow199_traceable_of_card_le_two_kappa_add_eight_of_alpha_le_add_three
-- Stage 6E: Unconditional All-κ General-Graph α ≤ κ + 3, |V| ≤ 2κ + 7, and |V| ≤ 2κ + 8 Closures
#print axioms WOW199.alpha_le_kappa_add_three_caseC
#print axioms WOW199.alpha_le_kappa_add_three_caseA
#print axioms WOW199.alpha_le_kappa_add_three_subcaseB1
#print axioms WOW199.b2_not_all_segments_cliques
#print axioms WOW199.b2_nonHam_front_clique_cap
#print axioms WOW199.b2_exists_caseA
#print axioms WOW199.b2_caseA_Wplus_indep
#print axioms WOW199.b2_not_caseA
#print axioms WOW199.wow199_traceable_of_alpha_le_kappa_add_three
#print axioms WOW199.wow199_traceable_of_card_le_two_kappa_add_seven
#print axioms WOW199.wow199_traceable_of_card_le_two_kappa_add_eight
-- Tight cuts and minimum separators
#print axioms WOW199.tightCut_bridge
#print axioms WOW199.TightCut.Large.impossible
#print axioms WOW199.scattering_one_cut_lt_two_kappa
#print axioms WOW199.TightCut.protected_cycle
#print axioms WOW199.TightCut.lift_cycle
#print axioms WOW199.wow199_traceable_of_scattering_one
#print axioms WOW199.wow199_traceable_of_minimum_cut_equality
#print axioms WOW199.wow199_one_tough_of_not_traceable
#print axioms WOW199.wow199_independent_expansion
#print axioms WOW199.wow199_traceable_of_majority_independent
-- Incidence estimates, Tutte inequalities, and cycle splicing
#print axioms WOW199.mixed_cut_incidence_bound
#print axioms WOW199.mixed_cut_three_incidence
#print axioms WOW199.restore_sparse_groups
#print axioms WOW199.grouped_component_bound
#print axioms WOW199.factor_cut_bound
#print axioms WOW199.restore_component_loss
#print axioms WOW199.one_tough_grouped_component_bound
#print axioms WOW199.wow199_one_tough_two_factor_criterion
#print axioms WOW199.Factor.matching_of_no_reduced
#print axioms WOW199.Factor.of_matching
#print axioms WOW199.Factor.pattern
#print axioms WOW199.Factor.parity_contradiction
#print axioms WOW199.hasTwoFactor_of_criterion
#print axioms WOW199.wow199_one_tough_two_factor
#print axioms WOW199.two_factor_component_hamiltonian
#print axioms WOW199.traceable_of_two_factor_le_two
#print axioms WOW199.wow199_traceable_or_two_factor
#print axioms WOW199.traceable_of_two_hamiltonian_parts
#print axioms WOW199.wow199_traceable_of_cycle_and_path
#print axioms WOW199.wow199_counterexample_constraints
-- Independent-set path closure and disjoint triples
#print axioms WOW199.IndependentClosure.degree_sum
#print axioms WOW199.IndependentClosure.maximal_extension
#print axioms WOW199.AnchoredPaths.independent_heads
#print axioms WOW199.AnchoredPaths.anchored_cover
#print axioms WOW199.AnchoredPaths.traceable_of_packed_join
#print axioms WOW199.IndependentClosure.pack
#print axioms WOW199.traceable_of_independent_degree_bounds
#print axioms WOW199.wow199_traceable_of_independent_order
#print axioms WOW199.wow199_traceable_of_three_card_le_seven_kappa_add_seventeen

#print axioms WOW199.AnchoredPaths.movable
#print axioms WOW199.AnchoredPaths.no_extension
#print axioms WOW199.IndependentClosure.pack_exchange
#print axioms WOW199.wow199_traceable_of_two_card_le_five_kappa_add_six
-- Graphs admitting a bipartition after deletion of one vertex
#print axioms WOW199.Apex.Sides.bridge
#print axioms WOW199.Apex.Sides.miss
#print axioms WOW199.Apex.Sides.uncovered
#print axioms WOW199.Apex.Sides.large_side_meets
#print axioms WOW199.Apex.Sides.size_bound
#print axioms WOW199.Apex.Sides.cycle
#print axioms WOW199.Apex.Sides.traceable
#print axioms WOW199.wow199_traceable_of_vertex_deletion_bipartite
-- Fixed-endpoint rotations and sparse endpoint graphs
#print axioms WOW199.Rotation.Tight.third
#print axioms WOW199.Rotation.Tight.external
#print axioms WOW199.Rotation.Tight.contradiction
#print axioms WOW199.Rotation.fixed_endpoint
#print axioms WOW199.Rotation.confined
#print axioms WOW199.Rotation.sparse_bound
#print axioms WOW199.Rotation.confined_order
#print axioms WOW199.wow199_long_path_of_not_traceable
#print axioms WOW199.wow199_long_path
#print axioms WOW199.wow199_traceable_of_cycle_and_path_extended
-- Growing paths through a partition and three-cycle factors
#print axioms WOW199.Blocks.Grows.invariant
#print axioms WOW199.Blocks.maximal
#print axioms WOW199.Blocks.stopped
#print axioms WOW199.Blocks.Obstruction.many
#print axioms WOW199.Blocks.traceable
#print axioms WOW199.Blocks.obstruction_away_from_edge
#print axioms WOW199.Blocks.of_factor
#print axioms WOW199.ThreeParts.Chain.no_chord
#print axioms WOW199.ThreeParts.Chain.common
#print axioms WOW199.ThreeParts.Chain.isolated
#print axioms WOW199.ThreeParts.Chain.middle_bound
#print axioms WOW199.ThreeParts.alternative
#print axioms WOW199.ThreeParts.order
#print axioms WOW199.ThreeParts.factor
#print axioms WOW199.wow199_traceable_of_part_avoidance
#print axioms WOW199.wow199_traceable_of_factor_avoidance
#print axioms WOW199.wow199_traceable_of_three_cycle_factor
-- Incidence counts, forced endpoints and uniform balanced closure
#print axioms WOW199.CutIncidence.count
#print axioms WOW199.wow199_component_bound
#print axioms WOW199.wow199_component_bound_of_no_full_row
#print axioms WOW199.PrescribedCycle.force
#print axioms WOW199.PrescribedCycle.lift
#print axioms WOW199.wow199_traceable_of_cut_no_full_row
#print axioms WOW199.BalancedClosure.overlap
#print axioms WOW199.BalancedClosure.Data.low
#print axioms WOW199.BalancedClosure.Data.strict
#print axioms WOW199.BalancedClosure.Data.impossible
#print axioms WOW199.wow199_traceable_of_balanced_indep_two_kappa
#print axioms WOW199.wow199_traceable_of_balanced_independent
#print axioms WOW199.wow199_equality_cut_of_not_traceable
#print axioms WOW199.wow199_independent_ratio
-- Large equality cuts and the unrestricted half-order theorem
#print axioms WOW199.componentNeighborhood_bounds_with_bridge
#print axioms WOW199.Overlap.bound
#print axioms WOW199.Equality.Rows.distribute
#print axioms WOW199.Equality.Rows.large_contra
#print axioms WOW199.Equality.Rows.edge_contra
#print axioms WOW199.Equality.Rows.same_pattern
#print axioms WOW199.Equality.Rows.impossible
#print axioms WOW199.wow199_equality_cut_size
#print axioms WOW199.wow199_large_cut_strict
#print axioms WOW199.wow199_traceable_of_half_independent
#print axioms WOW199.wow199_strict_independent_expansion
-- Structure of the remaining equality cuts
#print axioms WOW199.wow199_equality_cut_pair
#print axioms WOW199.wow199_equality_cut_branch
#print axioms WOW199.wow199_equality_cut_attachments
-- Traceability at c(G−S) = |S| = 2κ
#print axioms WOW199.Equality.Rows.majority
#print axioms WOW199.Equality.Rows.deficit
#print axioms WOW199.Equality.Rows.protected_cycle
#print axioms WOW199.TightCut.lift_two
#print axioms WOW199.wow199_boundary_full_rows
#print axioms WOW199.wow199_boundary_attachments
#print axioms WOW199.wow199_traceable_of_boundary_equality
#print axioms WOW199.wow199_strict_of_large_cut_of_not_traceable
#print axioms WOW199.wow199_traceable_of_large_cut
-- Paths accessible from a separator
#print axioms WOW199.chain_of_branch_le_two
#print axioms WOW199.cutPart_no_cut_vertex
#print axioms WOW199.cutPart_chain_of_branch
#print axioms WOW199.exists_stable_cut
#print axioms WOW199.wow199_maximal_equality_paths
#print axioms WOW199.private_branch_one
#print axioms WOW199.disjoint_extreme_branch_one
#print axioms WOW199.BranchCount.outside
#print axioms WOW199.wow199_heavy_component_count
#print axioms WOW199.wow199_separator_paths
-- Ordering components of small equality cuts
#print axioms WOW199.cutNeighbors_strict
#print axioms WOW199.cut_matching_through
#print axioms WOW199.match_entrances
#print axioms WOW199.wow199_distinct_entrances
#print axioms WOW199.cutPart_neighbor_bound
#print axioms WOW199.clique_exit_count
#print axioms WOW199.traceable_of_exit_order
#print axioms WOW199.Directed.longest_cycle
#print axioms WOW199.Directed.count_on
#print axioms WOW199.Directed.spanning_cycle
#print axioms WOW199.Directed.spanning_path_or_low
#print axioms WOW199.Directed.spanning_path
#print axioms WOW199.cutArc_out
#print axioms WOW199.cutArc_in
#print axioms WOW199.cutArc_marked
#print axioms WOW199.traceable_of_clique_entrances
#print axioms WOW199.traceable_of_exceptional_entrances
#print axioms WOW199.restore_single_bound
#print axioms WOW199.equality_low_row_cliques
#print axioms WOW199.wow199_traceable_of_clique_equality
#print axioms WOW199.wow199_traceable_of_accessible_exception
#print axioms WOW199.wow199_traceable_of_nonclique_equality
#print axioms WOW199.wow199_small_equality
#print axioms WOW199.wow199_traceable_of_small_cut
-- Weighted bounds at arbitrary cuts and simultaneous entrances
#print axioms WOW199.componentNeighborhood_measure
#print axioms WOW199.graft_inducedTree
#print axioms WOW199.private_components_weight
#print axioms WOW199.weighted_chain_bound
#print axioms WOW199.WeightedIncidence.count
#print axioms WOW199.WeightedIncidence.rows
#print axioms WOW199.wow199_weighted_incidence
#print axioms WOW199.wow199_weighted_cut
#print axioms WOW199.Equality.branch_one_complete
#print axioms WOW199.wow199_nonclique_budget
#print axioms WOW199.wow199_few_inaccessible
#print axioms WOW199.wow199_matched_stable_cut
#print axioms WOW199.wow199_separator_matching
-- Variable prefixes, exterior branches and longer paths
#print axioms WOW199.Rotation.EndpointClique.prefix
#print axioms WOW199.Rotation.Path.usable.nonadj
#print axioms WOW199.Rotation.EndpointClique.later_count
#print axioms WOW199.Rotation.Path.later_independent
#print axioms WOW199.Rotation.EndpointClique.independent
#print axioms WOW199.Rotation.Clustered.components
#print axioms WOW199.Rotation.sparse_components
#print axioms WOW199.exists_confined
#print axioms WOW199.Rotation.external_independent
#print axioms WOW199.Rotation.endpoint_degree_le
#print axioms WOW199.Rotation.exterior_column
#print axioms WOW199.Rotation.exterior_row
#print axioms WOW199.Rotation.endpoint_weight
#print axioms WOW199.Rotation.small_endpoint_excess
#print axioms WOW199.Rotation.exterior_pair
#print axioms WOW199.Rotation.pair_count
#print axioms WOW199.Rotation.sparse_cut_bound
#print axioms WOW199.Rotation.four_extra
#print axioms WOW199.Rotation.confined_strengthened
#print axioms WOW199.Rotation.confined_length
#print axioms WOW199.ThreeParts.alternative_bound
#print axioms WOW199.ThreeParts.order_bound
#print axioms WOW199.ThreeParts.factor_bound
#print axioms WOW199.wow199_long_path_bound
#print axioms WOW199.wow199_traceable_of_cycle_and_path_bound
#print axioms WOW199.wow199_traceable_of_part_avoidance_bound
#print axioms WOW199.wow199_traceable_of_three_cycle_factor_bound

-- Local completion, exact double visits and spanning three-arm trees
#print axioms WOW199.inducedTree_of_component_roots
#print axioms WOW199.localComplete_lift_compl
#print axioms WOW199.localComplete_lift
#print axioms WOW199.largestInducedTreeSize_localComplete
#print axioms WOW199.localComplete_traceable_iff
#print axioms WOW199.HasSpanningWalkAt.repeats
#print axioms WOW199.nontraceable_local_extension
#print axioms WOW199.wow199_spanning_walk_reduction
#print axioms WOW199.VisitWeights.unit_iff
#print axioms WOW199.VisitWeights.blowup_iff
#print axioms WOW199.VisitWeights.extra_visit
#print axioms WOW199.VisitWeights.increment
#print axioms WOW199.VisitWeights.mono
#print axioms WOW199.CriticalVisits.maximal_weights
#print axioms WOW199.CriticalVisits.clique_lift
#print axioms WOW199.CriticalVisits.blowup
#print axioms WOW199.cliqueBlowup_connectivity
#print axioms WOW199.nontraceable_critical_blowup
#print axioms WOW199.wow199_double_visit_reduction
#print axioms WOW199.ThreeArms.of_double
#print axioms WOW199.ThreeArms.tip_head
#print axioms WOW199.ThreeArms.tip_tip
#print axioms WOW199.ThreeArms.heads
#print axioms WOW199.ThreeArms.apart
#print axioms WOW199.ThreeArms.outer_edge
#print axioms WOW199.ThreeArms.inner_edge
#print axioms WOW199.ThreeArms.through
#print axioms WOW199.ThreeArms.path_count
#print axioms WOW199.ThreeArms.singleton_middle
#print axioms WOW199.FlexibleComplement.confined
#print axioms WOW199.FlexibleComplement.length
#print axioms WOW199.ThreeArms.nested
#print axioms WOW199.HasDoubleVisits.nested
#print axioms WOW199.wow199_critical_counterexample
#print axioms WOW199.wow199_three_arm_reduction

-- Position gaps and simultaneous length bounds for two covering paths
#print axioms WOW199.ThreeArms.duo
#print axioms WOW199.PathDuo.order
#print axioms WOW199.PathDuo.minimize
#print axioms WOW199.OptimalDuo.margin
#print axioms WOW199.OptimalDuo.gap
#print axioms WOW199.DuoSpacing.Ordered.basic
#print axioms WOW199.DuoSpacing.Ordered.extra
#print axioms WOW199.DuoSpacing.Ordered.dense
#print axioms WOW199.OptimalDuo.hit_count
#print axioms WOW199.OptimalDuo.spacing
#print axioms WOW199.OptimalDuo.inside_sum
#print axioms WOW199.OptimalDuo.degree
#print axioms WOW199.OptimalDuo.margins_of_starts
#print axioms WOW199.OptimalDuo.flexible_size
#print axioms WOW199.OptimalDuo.small_size
#print axioms WOW199.OptimalDuo.size
#print axioms WOW199.ThreeArms.short_path
#print axioms WOW199.ThreeArms.two_paths
#print axioms WOW199.OptimalDuo.confined
#print axioms WOW199.OptimalDuo.chord_gap
#print axioms WOW199.OptimalDuo.long
#print axioms WOW199.CriticalConditions.two_paths
#print axioms WOW199.wow199_two_path_reduction

-- A minimum-order reduction by deletions and edge contractions
#print axioms WOW199.TreeReplacement.unique
#print axioms WOW199.TreeReplacement.boundary
#print axioms WOW199.TreeReplacement.replace
#print axioms WOW199.Contract.away
#print axioms WOW199.Contract.at_root
#print axioms WOW199.contractEdge_tree_lift
#print axioms WOW199.largestInducedTreeSize_contractEdge
#print axioms WOW199.Contract.merge_edge
#print axioms WOW199.Contract.project_compl
#print axioms WOW199.Contract.delete_card
#print axioms WOW199.vertexConnectivity_contractEdge
#print axioms WOW199.Contract.open_path
#print axioms WOW199.Contract.deletion_path
#print axioms WOW199.Contract.deletion_bound
#print axioms WOW199.Contract.delete_or_cut
#print axioms WOW199.SmallerAt.vertex
#print axioms WOW199.SmallerAt.edge
#print axioms WOW199.TraceableWithout.optimal
#print axioms WOW199.OptimalDuo.flanked
#print axioms WOW199.TraceableWithout.private_neighbors
#print axioms WOW199.wow199_minimum_order_alternative
#print axioms WOW199.wow199_minimum_order_strict
#print axioms WOW199.wow199_deletion_reduction
#print axioms WOW199.RootPartition.grow
#print axioms WOW199.RootPartition.of_adjacent
#print axioms WOW199.RootPartition.half
#print axioms WOW199.ToTree.exists_of_connected
#print axioms WOW199.ToTree.shortest
#print axioms WOW199.ToTree.no_chord
#print axioms WOW199.ToTree.attach
#print axioms WOW199.rooted_half
#print axioms WOW199.separated_tree_bound
#print axioms WOW199.maximum_induced_trees_touch
#print axioms WOW199.attain_induced_tree
#print axioms WOW199.compBranchWeight_distance
#print axioms WOW199.componentTreeSize_pos
#print axioms WOW199.compBranchWeight_half
#print axioms WOW199.wow199_component_tree_sum
#print axioms WOW199.wow199_component_tree_budget
#print axioms WOW199.componentTreeSize_of_forest
#print axioms WOW199.sum_cutPart_card
#print axioms WOW199.wow199_feedback_bound
#print axioms WOW199.wow199_traceable_of_feedback
#print axioms WOW199.wow199_traceable_of_large_forest
#print axioms WOW199.HasSpanningWalkAt.contacts
#print axioms WOW199.CommonMinCut.not_clique
#print axioms WOW199.SmallerAt.contacts
#print axioms WOW199.wow199_local_minimum
#print axioms WOW199.wow199_local_deletion_reduction
#print axioms WOW199.exists_longest_chain
#print axioms WOW199.exists_least_outside
#print axioms WOW199.LeastOutside.connected
#print axioms WOW199.LeastOutside.exterior
#print axioms WOW199.ExteriorPath.exchange
#print axioms WOW199.ExteriorPath.compare
#print axioms WOW199.ExteriorPath.gap
#print axioms WOW199.ExteriorPath.separate
#print axioms WOW199.ExteriorPath.unique
#print axioms WOW199.ExteriorPath.margins
#print axioms WOW199.OutsideCount.repeated
#print axioms WOW199.OutsideCount.three
#print axioms WOW199.OutsideCount.shortest_gaps
#print axioms WOW199.ExteriorPath.position
#print axioms WOW199.ExteriorPath.shift_cut
#print axioms WOW199.ExteriorPath.contacts
#print axioms WOW199.ExteriorPath.short_gaps
#print axioms WOW199.ExteriorPath.order
#print axioms WOW199.LongestChain.component
#print axioms WOW199.LongestChain.missed_edge
#print axioms WOW199.LongestChain.dominating
#print axioms WOW199.LeastOutside.total
#print axioms WOW199.LeastOutside.order_two
#print axioms WOW199.LeastOutside.order_three
#print axioms WOW199.LeastOutside.alternatives
#print axioms WOW199.LeastOutside.isolated
#print axioms WOW199.longest_path_exterior
#print axioms WOW199.longest_path_isolated
#print axioms WOW199.DominatingLongest.outside
#print axioms WOW199.DominatingLongest.pos
#print axioms WOW199.DominatingLongest.levels
#print axioms WOW199.DominatingLongest.source
#print axioms WOW199.DominatingLongest.Reached.contact
#print axioms WOW199.DominatingLongest.independent
#print axioms WOW199.DominatingLongest.Reached.step
#print axioms WOW199.DominatingLongest.exchange
#print axioms WOW199.DominatingLongest.missing
#print axioms WOW199.DominatingLongest.still_missing
#print axioms WOW199.DominatingLongest.unchanged
#print axioms WOW199.DominatingLongest.Route.reached
#print axioms WOW199.DominatingLongest.survive
#print axioms WOW199.DominatingLongest.route_avoids_hops
#print axioms WOW199.DominatingLongest.joint_independent
#print axioms WOW199.LongestChain.two
#print axioms WOW199.LongestChain.augment
#print axioms WOW199.LongestChain.short_augment
#print axioms WOW199.DominatingLongest.Route.append
#print axioms WOW199.DominatingLongest.Reached.separated
#print axioms WOW199.LongestChain.slots_of_augment
#print axioms WOW199.LongestChain.slots
#print axioms WOW199.DominatingLongest.pool_independent
#print axioms WOW199.DominatingLongest.pool_outside
#print axioms WOW199.DominatingLongest.contacts_subset
#print axioms WOW199.DominatingLongest.neighbors_subset
#print axioms WOW199.DominatingLongest.succ_card
#print axioms WOW199.DominatingLongest.pred_card
#print axioms WOW199.DominatingLongest.replace_of_slot
#print axioms WOW199.DominatingLongest.slot_subset
#print axioms WOW199.DominatingLongest.slots_lower
#print axioms WOW199.DominatingLongest.common_slots
#print axioms WOW199.DominatingLongest.no_consecutive
#print axioms WOW199.DominatingLongest.slot_avoids_successor
#print axioms WOW199.DominatingLongest.separate_successors
#print axioms WOW199.DominatingLongest.successor_union
#print axioms WOW199.LongestChain.alternatives
#print axioms WOW199.wow199_longest_alternatives
#print axioms WOW199.LongestChain.common_neighborhood
#print axioms WOW199.wow199_longest_linear
#print axioms WOW199.wow199_traceable_of_two_card_le_five_kappa_add_nine
#print axioms WOW199.wow199_long_path_linear
#print axioms WOW199.CycleSplice.endpoints
#print axioms WOW199.IndependentClosure.open_edge
#print axioms WOW199.IndependentClosure.split_sum
#print axioms WOW199.IndependentClosure.maximal_edges
#print axioms WOW199.IndependentClosure.closed_side
#print axioms WOW199.IndependentClosure.strict_sum
#print axioms WOW199.IndependentClosure.close_rows
#print axioms WOW199.IndependentClosure.traceable_of_rows
#print axioms WOW199.AnchoredPaths.Packed.thin
#print axioms WOW199.traceable_of_row_packing
#print axioms WOW199.traceable_of_degree_packing
#print axioms WOW199.wow199_traceable_of_degree_packing
#print axioms WOW199.OutsideCount.pack
#print axioms WOW199.DuoSpacing.Ordered.blocks
#print axioms WOW199.DuoSpacing.Ordered.two
#print axioms WOW199.OptimalDuo.insert_prefix
#print axioms WOW199.OptimalDuo.single
#print axioms WOW199.OptimalDuo.no_consecutive
#print axioms WOW199.OptimalDuo.start_gap
#print axioms WOW199.OptimalDuo.spaced_pairs
#print axioms WOW199.OptimalDuo.start_cut
#print axioms WOW199.OptimalDuo.flexible_contacts
#print axioms WOW199.OptimalDuo.length_two
#print axioms WOW199.OptimalDuo.longest_of_one
#print axioms WOW199.OptimalDuo.firsts_start
#print axioms WOW199.OptimalDuo.firsts_card
#print axioms WOW199.OptimalDuo.firsts_spacing
#print axioms WOW199.OptimalDuo.cover_bounds
#print axioms WOW199.OptimalDuo.four_k
#print axioms WOW199.OptimalDuo.short_of_small
#print axioms WOW199.PathDuo.omits_at_most_one
#print axioms WOW199.wow199_two_path_gap_reduction
