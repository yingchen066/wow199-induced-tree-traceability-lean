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
public import WOW199.BigalkeJungContraction
public import WOW199.BigalkeJung
public import WOW199.K3PathCover
public import WOW199.K3FanCover
public import WOW199.K3Classification
public import WOW199.K3UniversalTools
public import WOW199.K3CoreSplice
public import WOW199.K3M2
public import WOW199.K3ModuleCases
public import WOW199.K3Case4
public import WOW199.K3Case7
public import WOW199.K3Main
public import WOW199.SplitAllKappa
public import WOW199.SplitNonHamiltonian
public import WOW199.SplitLinearForest
public import WOW199.SplitComplete
public import WOW199.BipartiteAndChordal
public import WOW199.UniversalPlotkinAndBlowup
public import WOW199.GeneralOrderAndTightScattering
public import WOW199.IntervalAndCograph
public import WOW199.NonCliquePlotkinSharpness
public import WOW199.ClawFreeAllKappa
public import WOW199.GeneralOrder2k6
public import WOW199.NonUniformChordalStar
public import WOW199.QuasiSplitAndBBV
public import WOW199.ChordalGeneralClosure
public import WOW199.QuasiSplitBoundedNonDeg
public import WOW199.AllKappaStructuralBarriers
public import WOW199.BalancedIndepUpgrades
public import WOW199.AlphaK3Context
public import WOW199.AlphaK3Base
public import WOW199.AlphaK3Subcases
public import WOW199.AlphaK3CaseB
public import WOW199.AlphaK3CaseACore
public import WOW199.AlphaK3CaseA
public import WOW199.AlphaK3Main
public import WOW199.ComponentBudget
public import WOW199.Expansion
public import WOW199.CutIncidence
public import WOW199.EqualityCut
public import WOW199.EqualityPair
public import WOW199.BoundaryCut
public import WOW199.MaximalCut
public import WOW199.PrivateBranches
public import WOW199.BranchCount
public import WOW199.MatchedCut
public import WOW199.SmallEquality
public import WOW199.PrescribedCycle
public import WOW199.MinimumCut
public import WOW199.BalancedClosure
public import WOW199.FactorCriterion
public import WOW199.CycleSplice
public import WOW199.FactorComponents
public import WOW199.JoinBound
public import WOW199.ApexBipartite
public import WOW199.EndpointMatching
public import WOW199.EndpointExterior
public import WOW199.ThreeFactor
public import WOW199.OuterPaths
public import WOW199.DuoEndpoints
public import WOW199.DuoPartners
public import WOW199.LocalDeletions
public import WOW199.ForestBudget
public import WOW199.OutsideOrder
public import WOW199.JointOrder
public import WOW199.RowPacking
public import WOW199.NonleafEndpoints

/-!
# Written on the Wall II — Conjecture 199: Main Assembly

Combines the claw-free `P₅`-free Ryjáček-closure theorem (`WOW199.ClawFreeP5Free`) and the
induced-claw bucket/module decomposition (`WOW199.ClawStructure`, `WOW199.ClawTraceable`)
with `WOW199.ChvatalErdos`, `WOW199.ToughnessAndExtremal`, the Universal-Vertex Bigalke–Jung
theorem (`WOW199.BigalkeJung`), and the complete `κ = 3` (`tree(G) ≤ 5`) structural closure
(`WOW199.K3Main`) to prove:

1. `largestInducedTreeSize_le_four_traceable`: Every `2`-connected graph with `tree(G) ≤ 4`
   (equivalently `{P₅, K_{1,4}, fork}`-free) has a Hamiltonian path — extending
   Wang–Xiong (*Electron. J. Combin.* 32(3), #P3.5, 2025).
2. `conjecture199_of_vertexConnectivity_le_two`: Full resolution of WOWII Conjecture 199
   for every graph with `κ(G) ≤ 2` — strictly advancing PR `#8949` (`κ ≤ 1`) to `κ ≤ 2`.
3. `largestInducedTreeSize_le_five_traceable` & `conjecture199_of_vertexConnectivity_le_three`:
   **Full general-graph resolution of WOWII Conjecture 199 for ALL graphs with `κ(G) ≤ 3`**
   (equivalently, every `3`-connected graph with `tree(G) ≤ 5` is traceable).
4. General-`κ` structural breakthroughs across Routes A, B, and C:
   - `WOW199.UniversalToughness`: Universal Toughness (`c(G - S) ≤ |S| + 1` for all `κ ≥ 1`,
     plus sharp odd-`κ` parity toughness).
   - `WOW199.BigalkeJungContraction` & `WOW199.BigalkeJung`: Universal-Vertex Bigalke–Jung
     Hamiltonicity (`1`-tough with `α(H) ≤ κ(H) + 1` and a universal vertex) and the all-`κ`
     WOWII #199 traceability theorem for `α(G) ≤ κ(G) + 2`.
   - `WOW199.SplitTraceable`, `WOW199.SplitGeneral`, `WOW199.SplitAllKappa`,
     `WOW199.SplitNonHamiltonian`, `WOW199.SplitLinearForest`, and `WOW199.SplitComplete`:
     **Complete All-`κ` Split-Graph Resolution (`split_wow199_complete`)** — every finite
     connected split graph `G = (K, I)` satisfying `tree(G) - 2 ≤ κ(G)` has a Hamiltonian path
     for **all `κ(G) ≥ 1`** with zero restrictions on `κ`, `|K|`, or `|I|`, proved via the
     Linear-Forest 1-Swap Theorem (`split_linearForest_oneSwap`), the Cross-Distance /
     Plotkin-Concavity Double-Counting Inequality (`split_cross_concave_chord_bound`), and an
     exact 3-stage symbolic elimination (`nlinarith` for all `κ ≥ 15` plus kernel `decide` for
     `4 ≤ κ ≤ 14`); alongside the infinite sharp non-Hamiltonian boundary family
     `openNonHamSplitGraph k` (`k ≥ 4`, `|K| = 2k`, `|I| = k + 3`, `κ = k`, `tree = k + 2`,
     traceable yet non-Hamiltonian).
   - `WOW199.ClawFreeP6Free`: Broersma–Veldman (1990) Hamiltonicity of `2`-connected
     `{K_{1,3}, P₆}`-free graphs and full claw-free WOWII #199 for `κ = 3`.
   - `WOW199.K3Structure`, `WOW199.WoodallHopping`, `WOW199.K3Assembly`, `WOW199.K3PathCover`,
     `WOW199.K3FanCover`, `WOW199.K3Classification`, `WOW199.K3UniversalTools`,
     `WOW199.K3CoreSplice`, `WOW199.K3M2`, `WOW199.K3ModuleCases`, `WOW199.K3Case4`,
     `WOW199.K3Case7`, `WOW199.K3Main`: complete `|I| ≥ 6` 8-case structural closure for
     `3`-connected `tree(G) ≤ 5` graphs.
5. Stage 4 — All-`κ` General Non-Split Theory, Complete Non-Split Class Resolutions, and
   Asymptotic Toughness Sharpness:
   - `WOW199.BipartiteAndChordal`: Complete all-`κ` Bipartite resolution (`bipartite_wow199_complete`,
     plus Hamiltonicity `bipartite_wow199_hamiltonian`), Universal Clique-Separator Quotient
     Traceability & Heredity (`cliqueSeparator_quotient_traceable`, `cliqueSeparator_piece_wow199`),
     and complete all-`κ` Uniform Clique-Star Chordal resolution (`uniformCliqueStar_wow199_complete`).
   - `WOW199.UniversalPlotkinAndBlowup`: Universal General-Separator Plotkin Defect Inequality
     (`generalSeparator_plotkin_bound`, `generalSeparator_plotkin_nonEdge_bound`,
     `scattering_one_cut_missing_edges`), Clique-Separator Asymptotic 2-Toughness
     (`cliqueSeparator_plotkin_bound`), exact induced-tree invariance under clique blow-ups
     (`cliqueBlowup_tree_eq`), and complete all-`κ` Arbitrary-Diameter Tree Clique-Blowup
     Chordal resolution (`tree_cliqueBlowup_wow199_complete`).
   - `WOW199.GeneralOrderAndTightScattering`: All-`κ` Tight Scattering-1 General-Graph
     Traceability (`wow199_traceable_of_tight_scattering_one`: `2|I| = |V| + 1, |I| ≤ 2κ` with
     arbitrary `G[V \ I]`) and the sharp all-`κ` Jung Order Threshold
     (`wow199_traceable_of_card_le_two_kappa_add_five`: `|V| ≤ 2κ + 5`).
   - `WOW199.IntervalAndCograph`: Complete all-`κ` Interval-Graph resolution
     (`interval_scattering_le_one_traceable`, `interval_wow199_complete` via self-contained Keil
     greedy path construction), complete all-`κ` Cograph / `P₄`-free resolution
     (`p4Free_disconnected_or_compl_disconnected`, `cograph_pathCover_of_scattering`,
     `cograph_scattering_le_one_traceable`, `cograph_wow199_complete` via Seinsche + Jung duality),
     and Complete-Multipartite resolution (`completeMultipartite_wow199_complete`).
   - `WOW199.NonCliquePlotkinSharpness`: Universal Non-Clique Component Branch Bound
     (`nonClique_component_nbhd_bound`), All-Non-Clique-Components 1-Toughness
     (`one_tough_of_all_nonClique_components`), Small Scattering-1 Cut All-Cliques Theorem
     (`scattering_one_small_cut_all_cliques`), and the infinite Cycle-Blowup Refutation Family
     `C_L(t; m)` (`not_universal_cliquePlotkin_general_sep`, `not_universal_sublinear_toughness`)
     proving that Universal Toughness slope `1` is asymptotically sharp for general separators.
6. Stage 5 — Complete All-`κ` Claw-Free, Non-Uniform Chordal Clique-Star, Quasi-Split,
   `|V| ≤ 2κ + 6`, and Generalized BBV Impossibility Resolutions:
   - `WOW199.ClawFreeAllKappa`: Self-contained Nash-Williams–Tutte 2-edge-disjoint spanning tree
     packing, Jaeger leaf-peeling parity collapsibility, Hierholzer / Harary–Nash-Williams lifting,
     unconditional Zhan–Ryjáček 7-connected claw-free Hamiltonicity
     (`clawFree_sevenConnected_isHamiltonian`), and **Complete All-`κ` Claw-Free WOWII #199
     Resolution** (`wow199_clawFree_isHamiltonian` for all `κ ≥ 2`, `wow199_clawFree_complete`
     for all `κ ≥ 1`).
   - `WOW199.NonUniformChordalStar`: Exact `K₂`-reduction (`chordalStar_K2_reduction_step`),
     Case A uniformization/collapse (`chordalStar_caseA_uniform`, `chordalStar_caseA_collapse`),
     `δ_j ≤ 1` quotient lifting (`chordalStar_delta_le_one_complete`), and **Complete All-`κ`
     Non-Uniform Nested / `C₄`-Free / Chordal Clique-Star Resolution**
     (`nestedCliqueStar_wow199_complete`, `c4FreeCliqueStar_wow199_complete`,
     `chordalCliqueStar_wow199_complete`).
   - `WOW199.GeneralOrder2k6`: All-`κ` Balanced-Partition Traceability
     (`wow199_traceable_of_balanced_indep`) and **Sharp General-Graph Order Threshold
     `|V(G)| ≤ 2κ(G) + 6`** (`wow199_traceable_of_card_le_two_kappa_add_six`), strictly beating
     Jung's 1-tough-join threshold `2κ + 5`.
   - `WOW199.QuasiSplitAndBBV`: All-`κ` Quasi-Split Matching-Deleted Clique Resolution
     (`quasiSplit_matching_wow199_complete`, `quasiSplit_matching_high_deg_wow199_complete`:
     `G[S] = K_s - M, disjNonAdjPairs G S = 0`) and **Generalized Bauer–Broersma–Veldman
     Impossibility Theorem** (`not_wow199_of_generalized_BBV`, ruling out all generalized BBV
     constructions for `κ ≥ 3`).
7. Stage 6 — Unconditional All-`κ` General-Graph `α ≤ κ + 3`, `|V| ≤ 2κ + 7`, `|V| ≤ 2κ + 8`
   Resolutions, General Chordal Structural Closures, Bounded Non-Degree Quasi-Split, & Structural
   Barriers:
   - `WOW199.AlphaK3Context`, `WOW199.AlphaK3Base`, `WOW199.AlphaK3Subcases`, `WOW199.AlphaK3CaseB`,
     `WOW199.AlphaK3CaseACore`, `WOW199.AlphaK3CaseA`, `WOW199.AlphaK3Main`: **Unconditional All-`κ` General-Graph
     `α(G) ≤ κ(G) + 3` Traceability** (`wow199_traceable_of_alpha_le_kappa_add_three`, all
     `κ ≥ 1`, strictly advancing Bigalke–Jung `α ≤ κ + 2`), together with the unconditional
     all-`κ` general-graph order thresholds **`|V(G)| ≤ 2κ(G) + 7`**
     (`wow199_traceable_of_card_le_two_kappa_add_seven`) and **`|V(G)| ≤ 2κ(G) + 8`**
     (`wow199_traceable_of_card_le_two_kappa_add_eight`).
   - `WOW199.EqualityCut`, `WOW199.BalancedClosure` and `WOW199.BalancedIndepUpgrades`:
     traceability for any independent set covering at least half of the graph
     (`wow199_traceable_of_half_independent`).
     The earlier special cases and order transfers are corollaries.
   - `WOW199.ChordalGeneralClosure`: General all-`κ` chordal theorems — small-cut scattering-1
     clique-star classification and traceability (`chordal_scattering_one_le_3k_div_2_traceable`),
     universal branch-weight bound (`universal_branch_weight_bound`), twin-simplicial peeling
     (`chordal_simplicial_peeling_traceable_iff`), universal component contraction and min-cut
     star replacement (`chordal_universal_component_contraction`,
     `chordal_min_cut_star_replacement`, `chordal_inductively_contractible_wow199_complete`), and
     the Clique-Hall path-cover traceability engine (`clique_hall_pathCover_traceable`).
   - `WOW199.QuasiSplitBoundedNonDeg`: Ghouila–Houri–style directed Hamiltonian cycle lemma
     (`digraph_hamCycle_of_nonDeg_le`), all-`κ` bounded non-degree quasi-split traceability
     (`quasiSplit_boundedNonDeg_wow199`, `quasiSplit_boundedNonDeg_largeS_wow199`), and exact
     `K_s - P₃` clique-completion non-lifting obstruction (`not_cliqueCompletion_lifting_P3`).
   - `WOW199.AllKappaStructuralBarriers`: Universal disjoint max-neighborhood obstruction and
     sharpness (`allKappa_no_disjoint_maxNbhd`, `allKappa_no_disjoint_maxNbhd_sharp`), full
     all-`κ` `m = 1` fiber/quotient/toughness/2-matching suite (`allKappa_m1_fiber_isClique`,
     `allKappa_m1_corona_fiber_bound`, `allKappa_m1_quotient_isPkFree`,
     `allKappa_m1_quotient_isP4Free_k4_k5`, `allKappa_m1_toughness_general`,
     `allKappa_m1_two_tough`, `allKappa_m1_simultaneous_two_matching`), and the universal
     `gap ≥ +2` (`tree ≥ κ + 4`) scattering-1 separator-join & generalized Jung-split barriers
     (`connected_pi_ge_two_alpha_ge_pi_add_one`, `sc1_separatorJoin_tree_ge_kappa_add_four`,
     `generalizedJung_split_tree_ge_kappa_add_four`).
8. Tight cuts and counterexample reduction. `WOW199.TightCut` settles every
   nonempty cut with one more component than deleted vertices.
   `WOW199.MinimumCut` settles equality at minimum vertex cuts for κ ≥ 4.
   `WOW199.EqualityPair` proves that all but at most one component of any
   equality cut are cliques with a complete attachment in a row of degree at least κ.
   `WOW199.BoundaryCut` proves traceability whenever c(G−S) = |S| = 2κ.
   `WOW199.MaximalCut` and `WOW199.BranchCount` give an extension of
   every separating set controlling the components without an accessible path.
   `WOW199.SmallEquality` uses a matching of entrances and a directed
   path on the cut to settle 3|S| ≤ 4κ+1 and 2|S|+2 < 3κ simultaneously.
   `WOW199.ComponentBudget` counts groups of deleted vertices by incidences.
   `WOW199.Expansion` proves the independent set expansion below.
   `WOW199.FactorCut`, `WOW199.ToughBudget` and `WOW199.FactorCriterion`
   give all the inequalities in Tutte's 2-factor theorem for a hypothetical
   counterexample. `WOW199.MatchingLabels`, `WOW199.FactorGadget`,
   `WOW199.FactorParity` and `WOW199.FactorExistence` prove sufficiency
   via perfect matching. `WOW199.CycleSplice` and `WOW199.FactorComponents`
   join two cycles, or a cycle and a short path.
9. Independent-set closure. `WOW199.JoinBound` uses path rotations, Hall
   matching and a packing of vertex-disjoint triples to give a linear
   bound in the connectivity and independence number.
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

/-- **Full resolution of WOWII Conjecture 199 for ALL finite connected graphs with
`vertexConnectivity G ≤ 3`.** -/
theorem conjecture199_of_vertexConnectivity_le_three
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (h : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hκ3 : vertexConnectivity G ≤ 3) :
    HasHamiltonianPath G := by
  by_cases hle2 : vertexConnectivity G ≤ 2
  · exact conjecture199_of_vertexConnectivity_le_two G h hκ hle2
  · have h3 : 3 ≤ vertexConnectivity G := by omega
    have ht5 : largestInducedTreeSize G ≤ 5 := by omega
    exact largestInducedTreeSize_le_five_traceable G h3 ht5

/-- Uniform order bound, combining independent-set closure with the
traceability theorem for independence number at most κ+3. -/
theorem wow199_traceable_of_three_card_le_seven_kappa_add_seventeen
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hn : 3 * Fintype.card α ≤ 7 * vertexConnectivity G + 17) :
    HasHamiltonianPath G := by
  by_cases ha : ∀ I : Finset α, G.IsIndepSet (I : Set α) →
      I.card ≤ vertexConnectivity G + 3
  · exact wow199_traceable_of_alpha_le_kappa_add_three G hconn hκ ha
  push Not at ha
  obtain ⟨I,hi,hI⟩ := ha
  exact wow199_traceable_of_independent_order G hconn hκ I hi (by omega)

/-- The packing exchange improves the coefficient of connectivity from
two to five halves. No restriction on the independence number is needed. -/
theorem wow199_traceable_of_two_card_le_five_kappa_add_nine
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hn : 2 * Fintype.card α ≤ 5 * vertexConnectivity G + 9) :
    HasHamiltonianPath G := by
  by_cases ha : ∀ I : Finset α, G.IsIndepSet (I : Set α) →
      I.card ≤ vertexConnectivity G + 3
  · exact wow199_traceable_of_alpha_le_kappa_add_three G hconn hκ ha
  push Not at ha
  obtain ⟨I,hi,hI⟩ := ha
  exact wow199_traceable_of_independent_order G hconn hκ I hi (by omega)

/-- The earlier order bound follows from the two-neighbor exchange. -/
theorem wow199_traceable_of_two_card_le_five_kappa_add_six
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hn : 2 * Fintype.card α ≤ 5 * vertexConnectivity G + 6) :
    HasHamiltonianPath G := by
  exact wow199_traceable_of_two_card_le_five_kappa_add_nine G hconn hκ (by omega)

/-- A bipartition after deleting a single arbitrary vertex suffices.
The deleted vertex can have neighbors on both sides. -/
theorem wow199_traceable_of_vertex_deletion_bipartite
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (z : α) (A B : Finset α) (hza : z ∉ A) (hzb : z ∉ B)
    (hd : Disjoint A B) (hc : insert z (A ∪ B) = Finset.univ)
    (ha : G.IsIndepSet (A : Set α)) (hb : G.IsIndepSet (B : Set α)) :
    HasHamiltonianPath G := by
  by_cases hk : vertexConnectivity G ≤ 3
  · exact conjecture199_of_vertexConnectivity_le_three G hconn hκ hk
  have s : Apex.Sides G (vertexConnectivity G) z A B :=
    ⟨by omega, by omega, le_rfl, IndependentClosure.min_degree G, hza,hzb,hd,hc,ha,hb⟩
  exact s.traceable hconn hκ

/-- A complementary traceable part of order strictly below the
confined path bound can be joined to a Hamiltonian part. -/
theorem wow199_traceable_of_cycle_and_path_bound
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (A B : Finset α) (hdis : Disjoint A B) (hcov : A ∪ B = Finset.univ)
    (ha : (G.induce (A : Set α)).IsHamiltonian)
    (hb : HasHamiltonianPath (G.induce (B : Set α)))
    (hsize : B.card < pathOrderBound (vertexConnectivity G)) : HasHamiltonianPath G := by
  by_cases hk : vertexConnectivity G ≤ 3
  · exact conjecture199_of_vertexConnectivity_le_three G hconn hκ hk
  by_contra hno
  obtain ⟨E,hne,_,he,hnb,_⟩ := CycleSplice.separation hconn hno A B hdis hcov ha hb
  obtain ⟨a⟩ := ha.nonempty
  have hout : ∃ v, v ∉ B := ⟨a.1,Finset.disjoint_left.mp hdis a.2⟩
  have := Rotation.confined_length hconn hκ (by omega) hno he hne hout hnb
  omega

/-- A Hamiltonian part can be joined to a complementary path on up to
2κ+3 vertices. This also covers a singleton Hamiltonian part. -/
theorem wow199_traceable_of_cycle_and_path_extended
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (A B : Finset α) (hdis : Disjoint A B) (hcov : A ∪ B = Finset.univ)
    (ha : (G.induce (A : Set α)).IsHamiltonian)
    (hb : HasHamiltonianPath (G.induce (B : Set α)))
    (hsize : B.card ≤ 2 * vertexConnectivity G + 3) : HasHamiltonianPath G := by
  apply wow199_traceable_of_cycle_and_path_bound G hconn hκ A B hdis hcov ha hb
  have := pathOrderBound_le (vertexConnectivity G)
  omega

/-- The longest path bound improves by one vertex from κ = 9
and by a second vertex from κ = 16. -/
theorem wow199_long_path_bound
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) :
    ∃ P : List α, P.Nodup ∧ P.IsChain G.Adj ∧
      min (Fintype.card α) (pathOrderBound (vertexConnectivity G)) ≤ P.length := by
  by_cases hh : HasHamiltonianPath G
  · obtain ⟨_,_,p,hp⟩ := hh
    have hnd := hp.isPath.support_nodup
    refine ⟨p.support,hnd,p.isChain_adj_support,le_trans (min_le_left _ _) ?_⟩
    rw [← List.toFinset_card_of_nodup hnd,← Finset.card_univ]
    exact Finset.card_le_card (fun v _ => List.mem_toFinset.mpr (hp.mem_support v))
  have hk : 4 ≤ vertexConnectivity G := by
    by_contra! h
    exact hh (conjecture199_of_vertexConnectivity_le_three G hconn hκ (by omega))
  obtain ⟨B,E,he,hne,hout,hnb⟩ := exists_confined G hh
  have hlen := Rotation.confined_length hconn hκ hk hh he hne hout hnb
  obtain ⟨u,hu⟩ := hne
  obtain ⟨P,_,hnd,hc,hm,_⟩ := (he u).mp hu
  refine ⟨P,hnd,hc,le_trans (min_le_right _ _) ?_⟩
  rw [← List.toFinset_card_of_nodup hnd,show P.toFinset = B by ext v; simp [hm]]
  exact hlen

/-- A uniform lower bound on the number of vertices on a longest path. -/
theorem wow199_long_path
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) :
    ∃ P : List α, P.Nodup ∧ P.IsChain G.Adj ∧
      min (Fintype.card α) (2 * vertexConnectivity G + 4) ≤ P.length := by
  obtain ⟨P,hn,hc,hl⟩ := wow199_long_path_bound G hconn hκ
  exact ⟨P,hn,hc,le_trans (min_le_min le_rfl (pathOrderBound_le _)) hl⟩

/-- Any part not covered by the initial path must have a small
complement or satisfy the avoidance condition. -/
theorem wow199_traceable_of_part_avoidance_bound
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (D : α → Finset α) (p : Blocks.Partition G D) (S : Finset α) (hs : Blocks.Whole D S)
    (ht : HasHamiltonianPath (G.induce (S : Set α)))
    (ha : ∀ v, v ∉ S → Fintype.card α < pathOrderBound (vertexConnectivity G) + (D v).card ∨
      Blocks.AvoidanceBound G (D v)) : HasHamiltonianPath G := by
  by_cases hk : vertexConnectivity G ≤ 3
  · exact conjecture199_of_vertexConnectivity_le_three G hconn hκ hk
  by_contra hno
  obtain ⟨x,_,_,hx⟩ := ht
  obtain ⟨T,E,_,hsub,hwhole,hproper,he,hne,_,hnb,_,_,hobs⟩ :=
    Blocks.stopped p hs ⟨x.1,CycleSplice.of_walk hx⟩ hconn hκ (by omega) hno
  obtain ⟨v,hv⟩ : ∃ v, v ∉ T := by
    by_contra! h
    exact hproper (Finset.eq_univ_of_forall h)
  rcases ha v (fun h => hv (hsub h)) with h|h
  · have hl := Rotation.confined_length hconn hκ (by omega) hno he hne ⟨v,hv⟩ hnb
    have hu := Finset.card_le_univ (T ∪ D v)
    rw [Finset.card_union_of_disjoint (p.disjoint hwhole hv)] at hu
    omega
  · exact (hobs v hv).not_bound h

/-- Start with any traceable union of whole parts. Each remaining part
either has a small complement or its non-neighbors induce a k-degenerate
graph in the complement. There is no bound on the number of parts. -/
theorem wow199_traceable_of_part_avoidance
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (D : α → Finset α) (p : Blocks.Partition G D) (S : Finset α) (hs : Blocks.Whole D S)
    (ht : HasHamiltonianPath (G.induce (S : Set α)))
    (ha : ∀ v, v ∉ S → Fintype.card α ≤ 2 * vertexConnectivity G + 3 + (D v).card ∨
      Blocks.AvoidanceBound G (D v)) : HasHamiltonianPath G := by
  apply wow199_traceable_of_part_avoidance_bound G hconn hκ D p S hs ht
  intro v hv
  rcases ha v hv with h|h
  · have := pathOrderBound_le (vertexConnectivity G)
    exact .inl (by omega)
  · exact .inr h

/-- In any spanning 2-factor, exempt the cycles at both ends of one edge.
It suffices that each other cycle has at most k+1 vertices outside it
that have no neighbor on that cycle. -/
theorem wow199_traceable_of_factor_avoidance
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (F : SimpleGraph α) (hf : F ≤ G) (h2 : ∀ v, Nat.card (F.neighborSet v) = 2)
    (u v : α) (e : G.Adj u v)
    (ha : ∀ w, w ∉ Blocks.part F u ∪ Blocks.part F v →
      (Blocks.avoiding G (Blocks.part F w)).card ≤ vertexConnectivity G + 1) :
    HasHamiltonianPath G := by
  by_cases hk : vertexConnectivity G ≤ 3
  · exact conjecture199_of_vertexConnectivity_le_three G hconn hκ hk
  by_contra hno
  obtain ⟨w,hw,h⟩ := Blocks.obstruction_away_from_edge
    (Blocks.of_factor hf h2) hconn hκ (by omega) hno e
  exact h.not_bound (Blocks.avoidance_of_card (ha w hw))

/-- Test all three unions of two parts. If every cycle is short
enough, twice the order must reach three confined path bounds
in a counterexample. -/
theorem wow199_traceable_of_three_cycle_factor_bound
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (F : SimpleGraph α) (hf : F ≤ G) (h2 : ∀ v, Nat.card (F.neighborSet v) = 2)
    (hc : Nat.card F.ConnectedComponent ≤ 3)
    (hn : 2 * Fintype.card α < 3 * pathOrderBound (vertexConnectivity G))
    (hs : ∀ v, (Blocks.part F v).card ≤ 2 * vertexConnectivity G + 1) :
    HasHamiltonianPath G := by
  by_cases hk : vertexConnectivity G ≤ 3
  · exact conjecture199_of_vertexConnectivity_le_three G hconn hκ hk
  by_cases h : Nat.card F.ConnectedComponent ≤ 2
  · exact traceable_of_two_factor_le_two hconn hf h2 h
  by_contra hno
  rcases ThreeParts.factor_bound hconn hκ (by omega) hno hf h2 (by omega) with hl | ⟨v,hv⟩
  · omega
  · have := hs v; omega

/-- Three cycles suffice through order 3κ+5 provided each has order
at most 2κ+1. The cycles may have arbitrary chords and cross edges. -/
theorem wow199_traceable_of_three_cycle_factor
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (F : SimpleGraph α) (hf : F ≤ G) (h2 : ∀ v, Nat.card (F.neighborSet v) = 2)
    (hc : Nat.card F.ConnectedComponent ≤ 3)
    (hn : Fintype.card α ≤ 3 * vertexConnectivity G + 5)
    (hs : ∀ v, (Blocks.part F v).card ≤ 2 * vertexConnectivity G + 1) :
    HasHamiltonianPath G := by
  apply wow199_traceable_of_three_cycle_factor_bound G hconn hκ F hf h2 hc _ hs
  have := pathOrderBound_le (vertexConnectivity G)
  omega

/-- An independent set covering at least half the graph forces traceability.
There is no upper bound on its size and no assumption on the edges outside it. -/
theorem wow199_traceable_of_half_independent
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (I : Finset α) (hi : G.IsIndepSet (I : Set α)) (hh : Fintype.card α ≤ 2*I.card) :
    HasHamiltonianPath G := by
  rcases hh.eq_or_lt with he|hgt
  · by_cases hk : vertexConnectivity G ≤ 3
    · exact conjecture199_of_vertexConnectivity_le_three G hconn hκ hk
    let S := Finset.univ \ I
    have hc := (BalancedClosure.isolated hi (S := S) Finset.disjoint_sdiff
      (Finset.union_sdiff_of_subset (Finset.subset_univ _))).1
    have hs : S.card + I.card = Fintype.card α := by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),Finset.card_univ]
    have hle := wow199_equality_cut_size G hconn hκ (by omega) S (by omega)
    exact wow199_traceable_of_balanced_independent G hconn hκ I hi he.symm (by omega)
  · exact wow199_traceable_of_majority_independent G hconn hκ I hi hgt

open scoped Classical in
/-- On the four units beyond the uniform bound, a packing in the input
graph suffices. The independent-set alternative can be used at any order. -/
theorem wow199_traceable_of_degree_packing
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (hc : G.Connected)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (I : Finset α) (hi : G.IsIndepSet (I : Set α))
    (hm : ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ I.card)
    (hs : 2 * Fintype.card α ≤ 5 * vertexConnectivity G + 13 ∨
      2 * Fintype.card α ≤ 2 * vertexConnectivity G + 3 * I.card + 1)
    (hpack :
      let S := Finset.univ \ I
      let H := S.filter fun x => S.card < vertexConnectivity G + (I.filter (G.Adj x)).card
      ∃ R T, AnchoredPaths.Packed G R T ∧ R ⊆ S \ H ∧ T ⊆ I ∧
        I.card ≤ H.card + 1 + R.card) :
    HasHamiltonianPath G := by
  classical
  by_cases h : I.card ≤ vertexConnectivity G + 3
  · exact wow199_traceable_of_alpha_le_kappa_add_three G hc ht (fun J hj => (hm J hj).trans h)
  by_cases he : Fintype.card α ≤ 2 * I.card
  · exact wow199_traceable_of_half_independent G hc ht I hi he
  let S := Finset.univ \ I
  let H := S.filter fun x => S.card < vertexConnectivity G + (I.filter (G.Adj x)).card
  have hv : S.card + I.card = Fintype.card α := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),Finset.card_univ]
  obtain ⟨R,T,p,hr,hT,hb⟩ := hpack
  exact traceable_of_degree_packing (S := S) (H := H) hc hi hm
    (Finset.union_sdiff_of_subset (Finset.subset_univ _)) Finset.disjoint_sdiff
    (by omega) (by omega) (fun _ => Finset.mem_filter) p hr hT hb

/-- If there is no Hamiltonian path, every nonempty independent set has
strictly more neighbors than vertices, even if it and its neighbors cover G. -/
theorem wow199_strict_independent_expansion
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hno : ¬ HasHamiltonianPath G) (I S : Finset α)
    (hne : I.Nonempty) (hd : Disjoint I S)
    (hn : ∀ u ∈ I, ∀ v, G.Adj u v → v ∈ S) : I.card < S.card := by
  obtain ⟨hle,he⟩ := wow199_independent_expansion G hconn hκ hno I S hne hd hn
  refine hle.lt_of_ne fun heq => hno ?_
  have hi : G.IsIndepSet (I : Set α) :=
    fun u hu v hv _ ha => Finset.disjoint_left.mp hd hv (hn u hu v ha)
  apply wow199_traceable_of_half_independent G hconn hκ I hi
  have hc := Finset.card_union_of_disjoint hd
  rw [he heq, Finset.card_univ] at hc
  omega

/-- Deleting at least twice the connectivity and leaving at least
as many components as deleted vertices forces traceability. -/
theorem wow199_traceable_of_large_cut
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (S : Finset α) (hs : 2*vertexConnectivity G ≤ S.card)
    (hc : S.card ≤ Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent) :
    HasHamiltonianPath G := by
  by_cases hk : vertexConnectivity G ≤ 3
  · exact conjecture199_of_vertexConnectivity_le_three G hconn hκ hk
  by_contra hno
  exact hc.not_gt (wow199_strict_of_large_cut_of_not_traceable G hconn hκ (by omega) S hno hs)

/-- If deleting s ≥ 2 vertices leaves at least s components, the small
cut range follows by matching the entrances and ordering the exits. -/
theorem wow199_traceable_of_small_cut
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (S : Finset α) (hs : 2 ≤ S.card)
    (hc : S.card ≤ Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent)
    (hn : 3*S.card ≤ 4*vertexConnectivity G+1)
    (hm : 2*S.card+2 < 3*vertexConnectivity G) : HasHamiltonianPath G := by
  by_cases hk : vertexConnectivity G ≤ 3
  · exact conjecture199_of_vertexConnectivity_le_three G hconn hκ hk
  by_contra hno
  have ht := wow199_one_tough_of_not_traceable G hconn hκ hno S (Finset.card_pos.mp (by omega))
  exact hno (wow199_small_equality G hconn hκ (by omega) S hs (le_antisymm ht hc) hn hm)

/-- A spanning path inside a single component, accessible from some vertex
of the cut. No choice of entrances in other components is implied. -/
def HasEntrancePath {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (S : Finset α)
    (c : (G.induce ((S : Set α)ᶜ)).ConnectedComponent) : Prop :=
  ∃ x ∈ S, ∃ (P : List α) (hp : P ≠ []), P.Nodup ∧ P.IsChain G.Adj ∧
    (∀ v, v ∈ P ↔ v ∈ cutPart G S c) ∧ G.Adj x (P.head hp)

/-- Starting at any separating set R, enlarge it without increasing
the difference |R|−c(G−R). In a counterexample, at most the new
difference many components can lack an accessible spanning path. -/
theorem wow199_separator_paths
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hno : ¬ HasHamiltonianPath G)
    (R : Finset α) (hr : R.Nonempty)
    (hc : 2 ≤ Nat.card (G.induce ((R : Set α)ᶜ)).ConnectedComponent) :
    ∃ S : Finset α, R ⊆ S ∧
      Nat.card (G.induce ((R : Set α)ᶜ)).ConnectedComponent + S.card ≤
        Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent + R.card ∧
      (∀ c, NoCutVertexOn G (cutPart G S c)) ∧
      Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent +
        Nat.card {c // ¬ HasEntrancePath G S c} ≤ S.card := by
  classical
  have hk : 4 ≤ vertexConnectivity G := by
    by_contra! h
    exact hno (conjecture199_of_vertexConnectivity_le_three G hconn hκ (by omega))
  obtain ⟨S,hrs,hg,hstable⟩ := exists_stable_cut G R
  refine ⟨S,hrs,hg,hstable,?_⟩
  have hs := Finset.card_le_card hrs
  have ht := wow199_one_tough_of_not_traceable G hconn hκ hno S (hr.mono hrs)
  let H := G.induce ((S : Set α)ᶜ)
  let : Finite H.ConnectedComponent := Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let B := Finset.univ.filter fun c => ¬ HasEntrancePath G S c
  have hB : Nat.card {c // ¬ HasEntrancePath G S c} = B.card := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  rw [hB]
  apply wow199_heavy_component_count G hconn hκ hk S (by omega) ht B
  intro c hcb x hx hxc
  by_contra! hn
  exact (Finset.mem_filter.mp hcb).2 ⟨x,hx,
    cutPart_chain_of_branch (hstable c) hx hxc (by omega)⟩

/-- Starting at an arbitrary separating set in a putative counterexample,
assign distinct contacts to the components after enlarging the set.
Both the individual and simultaneous bounds hold at the same cut. -/
theorem wow199_separator_matching
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hno : ¬ HasHamiltonianPath G)
    (R : Finset α)
    (hc : 2 ≤ Nat.card (G.induce ((R : Set α)ᶜ)).ConnectedComponent) :
    ∃ S : Finset α, R ⊆ S ∧
      Nat.card (G.induce ((R : Set α)ᶜ)).ConnectedComponent + S.card ≤
        Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent + R.card ∧
      (∀ c, NoCutVertexOn G (cutPart G S c)) ∧
      Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent +
        2 * Nat.card {c // ¬ HasEntrancePath G S c} ≤ S.card + 1 ∧
      ∃ f : (G.induce ((S : Set α)ᶜ)).ConnectedComponent → α,
        Function.Injective f ∧ (∀ c, f c ∈ cutNeighbors G S c) ∧
        Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent +
          Nat.card {c // ¬ EntranceFrom G S c (f c)} ≤ S.card := by
  have hk : 2 ≤ vertexConnectivity G := by
    by_contra! h
    exact hno (conjecture199_of_vertexConnectivity_le_three G hconn hκ (by omega))
  obtain ⟨S,hrs,hg,hstable⟩ := exists_stable_cut G R
  have hs := Finset.card_le_card hrs
  have hsep : 2 ≤ Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent := by omega
  exact ⟨S,hrs,hg,hstable,wow199_few_inaccessible G hconn hκ hk S hsep hstable,
    wow199_matched_stable_cut G hconn hκ hk
      (wow199_one_tough_of_not_traceable G hconn hκ hno) S hsep hstable⟩

/-- An equality cut in a counterexample must have a row touching κ+1
components and has fewer than 4κ vertices. -/
theorem wow199_equality_cut_of_not_traceable
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hno : ¬ HasHamiltonianPath G)
    (S : Finset α) (hs : 2 ≤ S.card)
    (hc : Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent = S.card) :
    let k := vertexConnectivity G
    (k+2)*S.card ≤ (4*k+2)*k ∧
      ∃ x ∈ S, (compNbhd G S x).card = k+1 := by
  intro k
  have hk : 4 ≤ k := by
    by_contra! h
    exact hno (conjecture199_of_vertexConnectivity_le_three G hconn hκ (by omega))
  constructor
  · have h := wow199_component_bound G hconn hκ (show 2 ≤ k by omega) S
    dsimp only at h
    rw [hc] at h
    change (k+2)*(k*S.card) ≤ (k+2)*((k-1)*S.card) + (4*k+2)*k at h
    have he : k*S.card = (k-1)*S.card + S.card := by
      exact (congrArg (· * S.card) (Nat.sub_add_cancel (by omega : 1 ≤ k)).symm).trans
        (Nat.succ_mul (k-1) S.card)
    rw [he,mul_add] at h
    omega
  · by_contra! h
    exact hno (wow199_traceable_of_cut_no_full_row G hκ hk S hs hc
      (fun x hx => by
        have := nonClique_component_nbhd_bound G hκ S x hx
        have := h x hx
        unfold k at *
        omega))

/-- A size bound on every independent set, including sets of
less than half the order, obtained by deleting its complement. -/
theorem wow199_independent_ratio
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hk : 2 ≤ vertexConnectivity G)
    (I : Finset α) (hi : G.IsIndepSet (I : Set α)) :
    let k := vertexConnectivity G
    (k+2)*((2*k-1)*I.card) ≤ (k+2)*((k-1)*Fintype.card α) + (4*k+2)*k := by
  intro k
  let S := Finset.univ \ I
  have hc := (BalancedClosure.isolated hi (S := S) Finset.disjoint_sdiff
    (Finset.union_sdiff_of_subset (Finset.subset_univ _))).1
  have h := wow199_component_bound G hconn hκ hk S
  dsimp only at h
  rw [hc] at h
  have he : S.card + I.card = Fintype.card α := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),Finset.card_univ]
  rw [← he,show 2*k-1 = k+(k-1) by unfold k; omega]
  change (k+2)*(k*I.card) ≤ (k+2)*((k-1)*S.card) + (4*k+2)*k at h
  linarith only [h]

/-- Necessary conditions for a counterexample to the full conjecture.
These conditions do not assume minimality of the counterexample. -/
structure CounterexampleConstraints {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) : Prop where
  connectivity : 4 ≤ vertexConnectivity G
  tree_size : 6 ≤ largestInducedTreeSize G
  order : 2 * vertexConnectivity G + 9 ≤ Fintype.card α
  linear_order : 7 * vertexConnectivity G + 18 ≤ 3 * Fintype.card α
  independent_order : ∀ I : Finset α, G.IsIndepSet (I : Set α) →
    2 * vertexConnectivity G + 5 * I.card ≤ 3 * Fintype.card α + 2
  exchange_order : 5 * vertexConnectivity G + 10 ≤ 2 * Fintype.card α
  independent_exchange : ∀ I : Finset α, G.IsIndepSet (I : Set α) →
    3 * vertexConnectivity G + 2 * I.card + 2 ≤ 2 * Fintype.card α
  large_independent : ∃ I : Finset α, G.IsIndepSet (I : Set α) ∧ vertexConnectivity G + 4 ≤ I.card
  below_half : ∀ I : Finset α, G.IsIndepSet (I : Set α) → 2 * I.card < Fintype.card α
  independent_ratio : ∀ I : Finset α, G.IsIndepSet (I : Set α) →
    let k := vertexConnectivity G
    (k+2)*((2*k-1)*I.card) ≤ (k+2)*((k-1)*Fintype.card α) + (4*k+2)*k
  equality_cut : ∀ S : Finset α, 2 ≤ S.card →
    Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent = S.card →
      let k := vertexConnectivity G
      S.card < 2*k ∧ ∃ x ∈ S, (compNbhd G S x).card = k+1
  small_cut : ∀ S : Finset α, 2 ≤ S.card →
    3*S.card ≤ 4*vertexConnectivity G+1 → 2*S.card+2 < 3*vertexConnectivity G →
      Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent < S.card
  one_tough : ∀ S : Finset α, S.Nonempty →
    Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent ≤ S.card
  minimum_cut : ∀ S : Finset α, S.card = vertexConnectivity G →
    Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent < S.card
  expansion : ∀ I S : Finset α, I.Nonempty → Disjoint I S →
    (∀ u ∈ I, ∀ v, G.Adj u v → v ∈ S) →
      I.card < S.card
  feedback : ∀ S : Finset α, ∀ [Fintype (G.induce ((S : Set α)ᶜ)).ConnectedComponent],
    (G.induce ((S : Set α)ᶜ)).IsAcyclic →
      Fintype.card α + (Finset.univ.filter fun c => (cutPart G S c).card % 2 = 1).card ≤
        3*S.card + 2
  factor_criterion : SatisfiesTwoFactorCriterion G
  two_factor : HasTwoFactor G
  factor_components : ∀ F : SimpleGraph α, F ≤ G → (∀ v, Nat.card (F.neighborSet v) = 2) →
    3 ≤ Nat.card F.ConnectedComponent
  factor_obstruction : ∀ F : SimpleGraph α, F ≤ G → (∀ v, Nat.card (F.neighborSet v) = 2) →
    ∀ u v, G.Adj u v → ∃ w, w ∉ Blocks.part F u ∪ Blocks.part F v ∧
      Blocks.Obstruction G (Blocks.part F w)
  three_cycles : ∀ F : SimpleGraph α, F ≤ G → (∀ v, Nat.card (F.neighborSet v) = 2) →
    Nat.card F.ConnectedComponent = 3 → 3 * vertexConnectivity G + 6 ≤ Fintype.card α ∨
      ∃ v, 2 * vertexConnectivity G + 2 ≤ (Blocks.part F v).card
  two_parts : ∀ A B : Finset α, Disjoint A B → A ∪ B = Finset.univ →
    (G.induce (A : Set α)).IsHamiltonian → ¬ (G.induce (B : Set α)).IsHamiltonian
  long_complement : ∀ A B : Finset α, Disjoint A B → A ∪ B = Finset.univ →
    (G.induce (A : Set α)).IsHamiltonian → HasHamiltonianPath (G.induce (B : Set α)) →
      2 * vertexConnectivity G + 4 ≤ B.card
  has_claw : ¬ IsClawFree G
  has_P4 : ¬ IsP4Free G
  no_universal : ¬ ∃ u : α, ∀ v : α, v ≠ u → G.Adj u v
  not_split : ∀ K I : Finset α, ¬ IsSplitGraph G K I
  not_bipartite : ∀ A B : Finset α, ¬ IsBipartitePartition G A B
  not_apex_bipartite : ∀ (z : α) (A B : Finset α), z ∉ A → z ∉ B → Disjoint A B →
    insert z (A ∪ B) = Finset.univ → G.IsIndepSet (A : Set α) → ¬ G.IsIndepSet (B : Set α)

/-- Collect the bounds under the original hypotheses and failure of traceability. -/
theorem wow199_counterexample_constraints
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hno : ¬ HasHamiltonianPath G) :
    CounterexampleConstraints G := by
  have hk : 4 ≤ vertexConnectivity G := by
    by_contra! h
    exact hno (conjecture199_of_vertexConnectivity_le_three G hconn hκ (by omega))
  have ht := wow199_one_tough_of_not_traceable G hconn hκ hno
  refine ⟨hk, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    wow199_independent_ratio G hconn hκ (by omega),
    fun S hs hc => ⟨lt_of_not_ge fun h => hno (wow199_traceable_of_large_cut G hconn hκ S h hc.ge),
      (wow199_equality_cut_of_not_traceable G hconn hκ hno S hs hc).2⟩,
    fun S hs hn hm => lt_of_not_ge fun hc =>
      hno (wow199_traceable_of_small_cut G hconn hκ S hs hc hn hm),
    ht, ?_, wow199_strict_independent_expansion G hconn hκ hno,
    wow199_feedback_bound G hconn hκ (by omega) (by
      by_contra! h
      exact hno (wow199_traceable_of_card_le_two_kappa_add_eight G hconn hκ (by omega))),
    wow199_one_tough_two_factor_criterion G hconn hκ hk ht,
    wow199_one_tough_two_factor G hconn hκ hk ht,
    fun _ hf h2 => Nat.le_of_not_lt fun h =>
      hno (traceable_of_two_factor_le_two hconn hf h2 (by omega)),
    fun _ hf h2 _ _ e => Blocks.obstruction_away_from_edge
      (Blocks.of_factor hf h2) hconn hκ hk hno e,
    fun _ hf h2 hc => ThreeParts.factor hconn hκ hk hno hf h2 hc,
    fun A B hd hc ha hb => hno (traceable_of_two_hamiltonian_parts G hconn A B hd hc ha hb),
    fun A B hd hc ha hb => Nat.le_of_not_lt fun h =>
      hno (wow199_traceable_of_cycle_and_path_extended G hconn hκ A B hd hc ha hb (by omega)),
    fun h => hno (wow199_clawFree_complete G hconn hκ h),
    fun h => hno (cograph_wow199_complete G hconn hκ h),
    fun h => hno (conjecture199_of_universal_vertex G h hκ),
    fun _ _ h => hno (split_wow199_complete G h hconn hκ),
    fun _ _ h => hno (bipartite_wow199_complete G h hconn hκ),
    fun z A B hza hzb hd hc ha hb =>
      hno (wow199_traceable_of_vertex_deletion_bipartite G hconn hκ z A B hza hzb hd hc ha hb)⟩
  · by_contra! h
    exact hno (largestInducedTreeSize_le_five_traceable G (by omega) (by omega))
  · by_contra! h
    exact hno (wow199_traceable_of_card_le_two_kappa_add_eight G hconn hκ (by omega))
  · by_contra! h
    exact hno (wow199_traceable_of_three_card_le_seven_kappa_add_seventeen G hconn hκ (by omega))
  · intro I hi
    by_contra! h
    exact hno (wow199_traceable_of_independent_order G hconn hκ I hi (by omega))
  · by_contra! h
    exact hno (wow199_traceable_of_two_card_le_five_kappa_add_nine G hconn hκ (by omega))
  · intro I hi
    by_contra! h
    by_cases ha : vertexConnectivity G + 4 ≤ I.card
    · exact hno (wow199_traceable_of_independent_order G hconn hκ I hi (by omega))
    · exact hno (wow199_traceable_of_two_card_le_five_kappa_add_nine G hconn hκ (by omega))
  · by_contra! h
    exact hno (wow199_traceable_of_alpha_le_kappa_add_three G hconn hκ
      (fun I hi => by have := h I hi; omega))
  · intro I hi
    by_contra! h
    exact hno (wow199_traceable_of_half_independent G hconn hκ I hi h)
  · intro S hs
    have := ht S (Finset.card_pos.mp (by omega))
    by_contra! h
    exact hno (wow199_traceable_of_minimum_cut_equality G hκ hk S hs (by omega))

/-- For a longest path of order p ≤ 3κ+1, either the entire exterior
neighborhood S is small or the joint replacement pool bounds p. -/
theorem wow199_longest_alternatives
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (hc : G.Connected)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hn : ¬ HasHamiltonianPath G) {P : List α} (s : LongestChain G P)
    (hp : P.length ≤ 3 * vertexConnectivity G + 1) :
    (∃ S : Finset α, (∀ u, u ∈ S ↔ ∃ x ∉ P, G.Adj x u) ∧
        vertexConnectivity G ≤ S.card ∧
        3 * vertexConnectivity G + 2 * S.card + 4 ≤ 2 * P.length ∧
        2 * S.card + Fintype.card α + 3 ≤ 2 * P.length ∧
        2 * vertexConnectivity G + 5 * S.card + 2 * Fintype.card α + 3 ≤ 5 * P.length) ∨
      (15 * vertexConnectivity G + 10 ≤ 6 * P.length ∧
        12 * vertexConnectivity G + Fintype.card α + 9 ≤ 6 * P.length ∧
        32 * vertexConnectivity G + 2 * Fintype.card α + 18 ≤ 15 * P.length) := by
  have hs := wow199_counterexample_constraints G hc ht hn
  obtain ⟨I,hi,h⟩ := s.alternatives hc hn hp
  have ha := hs.independent_exchange I hi
  have hb := hs.below_half I hi
  have hd := hs.independent_order I hi
  rcases h with ⟨S,hS,hk,he⟩ | h
  · exact Or.inl ⟨S,hS,hk,by omega,by omega,by omega⟩
  · exact Or.inr ⟨by omega,by omega,by omega⟩

/-- The order of every longest path in a counterexample. -/
theorem wow199_longest_linear
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (hc : G.Connected)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hn : ¬ HasHamiltonianPath G) {P : List α} (s : LongestChain G P) :
    5 * vertexConnectivity G + 4 ≤ 2 * P.length := by
  have := (wow199_counterexample_constraints G hc ht hn).connectivity
  by_contra! h
  rcases wow199_longest_alternatives G hc ht hn s (by omega) with
    ⟨S,_,hS,hs,_⟩ | ⟨h',_⟩ <;> omega

/-- A path of order at least ⌈(5κ+4)/2⌉, or a spanning path if the
graph has fewer vertices. The earlier bound L(κ) is retained for small κ. -/
theorem wow199_long_path_linear
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (hc : G.Connected)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) :
    ∃ P : List α, P.Nodup ∧ P.IsChain G.Adj ∧
      min (Fintype.card α) (max (pathOrderBound (vertexConnectivity G))
        ((5 * vertexConnectivity G + 5) / 2)) ≤ P.length := by
  obtain ⟨P,s⟩ := exists_longest_chain G
  refine ⟨P,s.simple,s.chain,?_⟩
  by_cases hn : HasHamiltonianPath G
  · obtain ⟨_,_,p,hp⟩ := hn
    have hnd := hp.isPath.support_nodup
    apply le_trans (min_le_left _ _)
    apply le_trans _ (s.longest p.support hnd p.isChain_adj_support)
    rw [← List.toFinset_card_of_nodup hnd,← Finset.card_univ]
    exact Finset.card_le_card (fun v _ => List.mem_toFinset.mpr (hp.mem_support v))
  obtain ⟨Q,hq,hc',hl⟩ := wow199_long_path_bound G hc ht
  have ha := hl.trans (s.longest Q hq hc')
  have hb := wow199_longest_linear G hc ht hn s
  omega

/-- Deleting s vertices to leave a forest with o odd components suffices
for traceability if n+o exceeds 3s+2. -/
theorem wow199_traceable_of_feedback
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (hc : G.Connected)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (S : Finset α) [Fintype (G.induce ((S : Set α)ᶜ)).ConnectedComponent]
    (ha : (G.induce ((S : Set α)ᶜ)).IsAcyclic)
    (hb : 3*S.card + 2 < Fintype.card α +
      (Finset.univ.filter fun c => (cutPart G S c).card % 2 = 1).card) :
    HasHamiltonianPath G := by
  by_contra hn
  exact hb.not_ge ((wow199_counterexample_constraints G hc ht hn).feedback S ha)

/-- A version not requiring a component count. -/
theorem wow199_traceable_of_large_forest
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (hc : G.Connected)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (F : Finset α) (ha : (G.induce (F : Set α)).IsAcyclic)
    (hb : 2 * Fintype.card α + 2 < 3*F.card) :
    HasHamiltonianPath G := by
  classical
  let H := G.induce ((Fᶜ : Finset α) : Set α)ᶜ
  let : Finite H.ConnectedComponent := Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let : Fintype H.ConnectedComponent := Fintype.ofFinite _
  apply wow199_traceable_of_feedback G hc ht Fᶜ
  · rw [show ((Fᶜ : Finset α) : Set α)ᶜ = (F : Set α) by
      ext v
      rw [Set.mem_compl_iff,Finset.mem_coe,Finset.mem_compl,Finset.mem_coe,not_not]]
    exact ha
  · have := Finset.card_compl_add_card F
    omega

/-- Under the original hypotheses either a Hamiltonian path exists or the
graph has a spanning 2-regular subgraph. The alternatives can overlap. -/
theorem wow199_traceable_or_two_factor
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) :
    HasHamiltonianPath G ∨ HasTwoFactor G := by
  by_cases hk : vertexConnectivity G ≤ 3
  · exact .inl (conjecture199_of_vertexConnectivity_le_three G hconn hκ hk)
  by_cases h : HasHamiltonianPath G
  · exact .inl h
  exact .inr (wow199_one_tough_two_factor G hconn hκ (by omega)
    (wow199_one_tough_of_not_traceable G hconn hκ h))

/-- Simultaneous properties obtained after extending a hypothetical
counterexample and replacing vertices by cliques of copies. -/
structure CriticalConditions {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) : Prop extends CounterexampleConstraints G where
  visits : HasDoubleVisits G
  arms : ∀ x, ¬G.IsClique {y | G.Adj x y} →
    ∃ A B C, ThreeArms G x A B C ∧ (x :: B.reverse).IsChain G.Adj
  nested : ∀ x, ¬G.IsClique {y | G.Adj x y} → ¬ClawCenter G x →
    ∃ D : Finset α, x ∉ D ∧ FlexibleComplement G D ∧
      FlexibleComplement G (insert x D) ∧ pathOrderBound (vertexConnectivity G) ≤ D.card

theorem critical_of_visits
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α] {G : SimpleGraph α}
    (hc : G.Connected) (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hn : ¬HasHamiltonianPath G) (hd : HasDoubleVisits G) : CriticalConditions G := by
  have hs := wow199_counterexample_constraints G hc ht hn
  refine ⟨hs,hd,fun x hx => ?_,fun x hx he => ?_⟩
  · obtain ⟨_,hp,hc'⟩ := hd x hx
    exact ThreeArms.of_double hn hp hc'
  · obtain ⟨D,hx,h1,h2⟩ := hd.nested hn hx he
    exact ⟨D,hx,h1,h2,h1.length hc ht hs.connectivity hn⟩

/-- A failure on any finite type implies a failure with all the
critical conditions, possibly on a larger finite type. -/
theorem wow199_critical_counterexample
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (hc : G.Connected)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) (hn : ¬HasHamiltonianPath G) :
    ∃ (H : SimpleGraph α) (w : α → ℕ), G ≤ H ∧ (∀ v, 1 ≤ w v) ∧
      let K := cliqueBlowup H w
      K.Connected ∧ vertexConnectivity G ≤ vertexConnectivity K ∧
      largestInducedTreeSize K ≤ largestInducedTreeSize G ∧
      ¬HasHamiltonianPath K ∧ CriticalConditions K := by
  obtain ⟨H,w,hg,hw,hk,ht',hno,hd⟩ := nontraceable_critical_blowup G hc hn
  let : Nontrivial (Σ v, Fin (w v)) := cliqueBlowup_nontrivial hw
  have hc' := connected_of_one_le_vertexConnectivity ((one_le_vertexConnectivity_of_connected hc).trans hk)
  have hb : largestInducedTreeSize (cliqueBlowup H w) - 2 ≤ vertexConnectivity (cliqueBlowup H w) :=
    (Nat.sub_le_sub_right ht' 2).trans (ht.trans hk)
  exact ⟨H,w,hg,hw,hc',hk,ht',hno,critical_of_visits hc' hb hno hd⟩

/-- It suffices to settle graphs with a spanning tree consisting of
three nonempty arms, where the center is also adjacent to the far
end of one arm. Even the center can be required to induce a claw
with some three of its neighbors. -/
theorem wow199_three_arm_reduction.{u} :
    (∀ {α : Type u} [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α),
      G.Connected → largestInducedTreeSize G - 2 ≤ vertexConnectivity G →
      HasHamiltonianPath G) ↔
    (∀ {α : Type u} [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α),
      G.Connected → largestInducedTreeSize G - 2 ≤ vertexConnectivity G →
      ∀ x A B C, ClawCenter G x → ThreeArms G x A B C →
        (x :: B.reverse).IsChain G.Adj → HasHamiltonianPath G) := by
  constructor
  · exact fun h _ _ _ _ G hc ht _ _ _ _ _ _ _ => h G hc ht
  intro h α _ _ _ G hc ht
  by_contra hn
  obtain ⟨H,w,_,hw,hc',hk,ht',hno,hs⟩ := wow199_critical_counterexample G hc ht hn
  let : Nontrivial (Σ v, Fin (w v)) := cliqueBlowup_nontrivial hw
  apply hs.has_claw
  intro x a b c hab hac hbc ha hb hc
  by_contra he
  have hx : ClawCenter (cliqueBlowup H w) x :=
    ⟨a,b,c,hab,hac,hbc,ha,hb,hc,fun e => he (.inl e),
      fun e => he (.inr (.inl e)),fun e => he (.inr (.inr e))⟩
  obtain ⟨A,B,C,s,hr⟩ := hs.arms x (fun hq => he (.inl (hq ha hb hab)))
  exact hno (h _ hc' ((Nat.sub_le_sub_right ht' 2).trans (ht.trans hk)) x A B C hx s hr)

/-- A single pair suffices for all three size bounds, and minimizes
the order of the short path among all covers by two paths. -/
theorem CriticalConditions.two_paths
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α] {G : SimpleGraph α}
    (h : CriticalConditions G) (hc : G.Connected)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) (hn : ¬HasHamiltonianPath G) :
    ∃ P Q : List α, OptimalDuo G P Q ∧ Q ≠ [] ∧
      3*Q.length+1 ≤ Fintype.card α ∧
      Fintype.card α + 2*vertexConnectivity G ≤ 2*P.length ∧
      pathOrderBound (vertexConnectivity G) ≤ P.length := by
  by_contra hf
  apply h.has_claw
  intro x a b _ hab _ _ ha hb _
  by_contra he
  obtain ⟨_,_,_,s,_⟩ := h.arms x (fun hq => he (.inl (hq ha hb hab)))
  obtain ⟨P,Q,hs,hq,hm,_,hp⟩ := s.two_paths hn
  exact hf ⟨P,Q,hs,hq,hm,hp,hs.long hc ht h.connectivity hn⟩

/-- It suffices to solve the joining problem for two disjoint paths
of these orders. No minimality of the supplied cover is required. -/
theorem wow199_two_path_reduction.{u} :
    (∀ {α : Type u} [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α),
      G.Connected → largestInducedTreeSize G - 2 ≤ vertexConnectivity G →
      HasHamiltonianPath G) ↔
    (∀ {α : Type u} [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α),
      G.Connected → largestInducedTreeSize G - 2 ≤ vertexConnectivity G →
      ∀ P Q, PathDuo G P Q → Q ≠ [] → 3*Q.length+1 ≤ Fintype.card α →
        Fintype.card α + 2*vertexConnectivity G ≤ 2*P.length →
        pathOrderBound (vertexConnectivity G) ≤ P.length → HasHamiltonianPath G) := by
  constructor
  · exact fun h _ _ _ _ G hc ht _ _ _ _ _ _ _ => h G hc ht
  intro h α _ _ _ G hc ht
  by_contra hn
  obtain ⟨H,w,_,hw,hc',hk,ht',hno,hs⟩ := wow199_critical_counterexample G hc ht hn
  let : Nontrivial (Σ v, Fin (w v)) := cliqueBlowup_nontrivial hw
  have hb := (Nat.sub_le_sub_right ht' 2).trans (ht.trans hk)
  obtain ⟨P,Q,s,hq,hm,hp,hl⟩ := hs.two_paths hc' hb hno
  exact hno (h _ hc' hb P Q s.toPathDuo hq hm hp hl)

/-- A two-path cover below this order can always be rearranged to miss
at most one vertex. The induced-tree hypothesis is unnecessary here. -/
theorem PathDuo.omits_at_most_one
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α] {G : SimpleGraph α}
    {P Q : List α} (s : PathDuo G P Q) (hk : 4 ≤ vertexConnectivity G)
    (hn : Fintype.card α ≤ 3 * vertexConnectivity G + 3) :
    HasHamiltonianPath G ∨ ∃ x, TraceableWithout G x := by
  by_cases ht : HasHamiltonianPath G
  · exact Or.inl ht
  obtain ⟨L,R,h⟩ := s.minimize
  have := h.short_of_small hk hn
  have := List.length_pos_of_ne_nil (h.nonempty ht)
  obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp (show R.length = 1 by omega)
  refine Or.inr ⟨x,L,h.simple,h.first,fun v => ?_⟩
  constructor
  · intro hv e
    subst v
    exact Finset.disjoint_left.mp h.disjoint (List.mem_toFinset.mpr hv) (by simp)
  · intro he
    exact (h.mem v).resolve_right (by simpa using he)

/-- A sharper two-path formulation. In the nonsingleton cases the
bounds on the longer path are independent of induced trees. -/
theorem wow199_two_path_gap_reduction.{u} :
    (∀ {α : Type u} [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α),
      G.Connected → largestInducedTreeSize G - 2 ≤ vertexConnectivity G →
      HasHamiltonianPath G) ↔
    (∀ {α : Type u} [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α),
      G.Connected → largestInducedTreeSize G - 2 ≤ vertexConnectivity G →
      ∀ P Q, PathDuo G P Q → Q ≠ [] → 3*Q.length+1 ≤ Fintype.card α →
        Fintype.card α + 2*vertexConnectivity G ≤ 2*P.length →
        pathOrderBound (vertexConnectivity G) ≤ P.length →
        5*vertexConnectivity G + 4 ≤ 2*P.length →
        (Q.length = 1 ∨ (Q.length = 2 ∧ 3*vertexConnectivity G + 2 ≤ P.length) ∨
          (3 ≤ Q.length ∧ 4*vertexConnectivity G + min Q.length 5 ≤ P.length+6)) →
        HasHamiltonianPath G) := by
  constructor
  · exact fun h _ _ _ _ G hc ht _ _ _ _ _ _ _ _ _ => h G hc ht
  intro h
  apply wow199_two_path_reduction.mpr
  intro α _ _ _ G hc ht A B s _ hm hp hl
  by_contra hn
  obtain ⟨P,Q,t⟩ := s.minimize
  have hq := t.nonempty hn
  have := List.length_pos_of_ne_nil hq
  have := t.short _ _ s
  have := t.order
  have := s.order
  have hk := (wow199_counterexample_constraints G hc ht hn).connectivity
  have hr : 2*Q.length ≤ P.length := by omega
  have h₂ : Q.length = 2 → 3*vertexConnectivity G+2 ≤ P.length :=
    fun h' => t.length_two h' hr (by omega)
  have h₃ := (t.cover_bounds hq).2
  apply hn
  refine h G hc ht P Q t.toPathDuo hq (by omega) (by omega) (by omega) ?_ ?_
  · by_cases h₁ : Q.length = 1
    · exact wow199_longest_linear G hc ht hn (t.longest_of_one h₁ hn)
    by_cases he : Q.length = 2
    · have := h₂ he
      omega
    have := h₃ (by omega) hr
    omega
  · by_cases he : Q.length = 1
    · exact Or.inl he
    by_cases he' : Q.length = 2
    · exact Or.inr (Or.inl ⟨he',h₂ he'⟩)
    exact Or.inr (Or.inr ⟨by omega,h₃ (by omega) hr⟩)

/-- The branch of the minimum-order reduction in which no path
can omit just one vertex. These are conditions on the original graph
and its one-vertex deletions. -/
structure TightDeletions {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) : Prop where
  tight : largestInducedTreeSize G = vertexConnectivity G + 2
  cuts : ∀ x, CommonMinCut G x x
  connectivity : ∀ x, vertexConnectivity (G.induce ({x}ᶜ : Set α)) + 1 = vertexConnectivity G
  tree : ∀ x, largestInducedTreeSize (G.induce ({x}ᶜ : Set α)) = largestInducedTreeSize G
  edges : ∀ x y, G.Adj x y → CommonMinCut G x y ∨ BullEdge G x y

/-- In a minimum-order counterexample either a single vertex can be
omitted, or all deletions are tight and every edge outside common
minimum cuts must be the central edge of an induced bull. -/
theorem wow199_minimum_order_alternative
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α] {G : SimpleGraph α}
    (hc : G.Connected) (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hn : ¬HasHamiltonianPath G) (hmin : ∀ x : α, SmallerAt x) :
    (∃ x, TraceableWithout G x) ∨ TightDeletions G := by
  have hs := wow199_counterexample_constraints G hc ht hn
  have hk : 2 ≤ vertexConnectivity G := (by decide : 2 ≤ 4).trans hs.connectivity
  have hsize : vertexConnectivity G + 2 ≤ Fintype.card α := by have := hs.order; omega
  apply or_iff_not_imp_left.mpr
  intro h
  push Not at h
  have hv (v) := (hmin v).vertex ht hk hsize (h v)
  obtain ⟨v⟩ := (inferInstance : Nonempty α)
  exact ⟨(hv v).2.2.2,fun x => (hv x).1,fun x => (hv x).2.1,fun x => (hv x).2.2.1,
    fun x y e => (hmin y).edge ht hk hsize hn (h x) (h y) e⟩

/-- A strict tree bound in a minimum-order counterexample forces every
vertex deletion to be traceable. -/
theorem wow199_minimum_order_strict
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α] {G : SimpleGraph α}
    (hc : G.Connected) (ht : largestInducedTreeSize G < vertexConnectivity G + 2)
    (hn : ¬HasHamiltonianPath G) (hmin : ∀ x : α, SmallerAt x) :
    ∀ x, TraceableWithout G x := by
  have hle : largestInducedTreeSize G - 2 ≤ vertexConnectivity G := by omega
  have hs := wow199_counterexample_constraints G hc hle hn
  intro x
  by_contra h
  have hk := hs.connectivity
  have ho := hs.order
  exact ht.ne ((hmin x).vertex hle (by omega) (by omega) h).2.2.2

/-- Conditions that can be imposed simultaneously. Local completion
acts on the same vertex set, so the induction on the order still applies. -/
structure LocalDeletions {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) : Prop where
  walks : HasSpanningWalks G
  local_cases : ∀ x, TraceableWithout G x ∨
    (∃ y, G.Adj x y ∧ TraceableWithout G y) ∨ AnticompletePairs G x
  alternative : (∃ x, TraceableWithout G x) ∨ (TightDeletions G ∧ ∀ x, AnticompletePairs G x)

/-- Without changing the order of a minimum counterexample we may
arrange the neighborhood restriction at every vertex at once. -/
theorem wow199_local_minimum
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α] {G : SimpleGraph α}
    (hc : G.Connected) (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hn : ¬HasHamiltonianPath G) (hmin : ∀ x : α, SmallerAt x) :
    ∃ H : SimpleGraph α, G ≤ H ∧ H.Connected ∧
      largestInducedTreeSize H - 2 ≤ vertexConnectivity H ∧
      ¬ HasHamiltonianPath H ∧ LocalDeletions H := by
  obtain ⟨H,hle,hsize,hk,hno,hw⟩ := nontraceable_local_extension G hn
  have hc' := hc.mono hle
  have ht' : largestInducedTreeSize H - 2 ≤ vertexConnectivity H := by omega
  have h := wow199_counterexample_constraints H hc' ht' hno
  have hn' := h.order
  have hk' := h.connectivity
  have cases' (x : α) : TraceableWithout H x ∨
      (∃ y, H.Adj x y ∧ TraceableWithout H y) ∨ AnticompletePairs H x :=
    or_iff_not_imp_left.mpr fun hx =>
      (hmin x).contacts hw ht' (by omega) (by omega) hno hx
  refine ⟨H,hle,hc',ht',hno,hw,cases',?_⟩
  apply or_iff_not_imp_left.mpr
  intro hne
  refine ⟨(wow199_minimum_order_alternative hc' ht' hno hmin).resolve_left hne,fun x => ?_⟩
  exact ((cases' x).resolve_left (fun h => hne ⟨x,h⟩)).resolve_left
    (fun ⟨y,_,hy⟩ => hne ⟨y,hy⟩)

/-- In a cut that requires too many paths, each nonsingleton
component would itself violate the induced-tree inequality in the
opposite direction. The obstruction concerns the path cover number,
which can be larger than the number of components. -/
def CutRestriction {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) : Prop :=
  ∀ W : Finset α, ∀ c d : (G.induce ((W : Set α)ᶜ)).ConnectedComponent,
    c ≠ d → 2 ≤ (cutPart G W c).card →
    W.card + 2 ≤ pathCoverNumber (G.induce ((W : Set α)ᶜ)) →
    let H := G.induce (cutPart G W c : Set α)
    3 ≤ pathCoverNumber H ∧ vertexConnectivity H + 3 ≤ largestInducedTreeSize H ∧
      largestInducedTreeSize H + 2 ≤ 2 * pathCoverNumber H

theorem wow199_region_minimum
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α] {G : SimpleGraph α}
    (hc : G.Connected) (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (ih : ∀ U : Finset α, U.card < Fintype.card α → 1 < U.card →
      ∀ H : SimpleGraph ↥(U : Set α), H.Connected →
        largestInducedTreeSize H - 2 ≤ vertexConnectivity H → HasHamiltonianPath H) :
    RegionPaths G ∧ CutRestriction G := by
  have h := RegionPaths.of_smaller hc ht ih
  refine ⟨h,?_⟩
  intro W c d hne hl hgap H
  obtain ⟨hn,hp,_,htree⟩ := h.component_barrier W c d hne hl hgap
  obtain ⟨S,_,s,_⟩ := Region.of_component G W c d hne
  obtain ⟨v,hv⟩ := s.outside
  have hless : (cutPart G W c).card < Fintype.card α := by
    rw [← Finset.card_univ]
    exact Finset.card_lt_card ⟨Finset.subset_univ _,fun he =>
      hv (Finset.mem_union_left _ (he (Finset.mem_univ v)))⟩
  have bad : ¬largestInducedTreeSize H - 2 ≤ vertexConnectivity H :=
    fun h' => hn (ih _ hless hl H s.connected h')
  exact ⟨hp,by omega,htree⟩

/-- All region replacements and the restrictions at individual
vertices hold simultaneously in the smaller class of graphs. -/
theorem wow199_region_reduction.{u} :
    (∀ {α : Type u} [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α),
      G.Connected → largestInducedTreeSize G - 2 ≤ vertexConnectivity G →
      HasHamiltonianPath G) ↔
    (∀ {α : Type u} [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α),
      G.Connected → largestInducedTreeSize G - 2 ≤ vertexConnectivity G →
      LocalDeletions G → RegionPaths G → CutRestriction G → HasHamiltonianPath G) := by
  constructor
  · exact fun h _ _ _ _ G hc ht _ _ _ => h G hc ht
  intro h
  suffices aux : ∀ n : ℕ, ∀ {α : Type u} [Fintype α] [DecidableEq α] [Nontrivial α]
      (G : SimpleGraph α), Fintype.card α = n → G.Connected →
        largestInducedTreeSize G - 2 ≤ vertexConnectivity G → HasHamiltonianPath G from
    fun _ _ _ _ G => aux _ G rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro α _ _ _ G he hc ht
    by_contra hn
    have ho := (wow199_counterexample_constraints G hc ht hn).order
    suffices hm : ∀ x : α, SmallerAt x by
      obtain ⟨H,_,hc',ht',hn',ha⟩ := wow199_local_minimum hc ht hn hm
      have hi : ∀ U : Finset α, U.card < Fintype.card α → 1 < U.card →
          ∀ K : SimpleGraph ↥(U : Set α), K.Connected →
            largestInducedTreeSize K - 2 ≤ vertexConnectivity K → HasHamiltonianPath K := by
        intro U hu hh K
        have hu' : Fintype.card ↥(U : Set α) = U.card := Fintype.card_coe _
        let : Nontrivial ↥(U : Set α) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
        exact ih _ (show Fintype.card ↥(U : Set α) < n by omega) K rfl
      obtain ⟨hr,hcut⟩ := wow199_region_minimum hc' ht' hi
      exact hn' (h H hc' ht' ha hr hcut)
    intro x
    have hd := Contract.delete_card x
    let : Nontrivial ↥({x}ᶜ : Set α) :=
      Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    exact fun H => ih _ (show Fintype.card ↥({x}ᶜ : Set α) < n by omega) H rfl

/-- In the case without a traceable deletion, every neighborhood
complement may be required to contain a four-cycle. -/
theorem wow199_local_deletion_reduction.{u} :
    (∀ {α : Type u} [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α),
      G.Connected → largestInducedTreeSize G - 2 ≤ vertexConnectivity G →
      HasHamiltonianPath G) ↔
    (∀ {α : Type u} [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α),
      G.Connected → largestInducedTreeSize G - 2 ≤ vertexConnectivity G →
      LocalDeletions G → HasHamiltonianPath G) := by
  refine ⟨fun h _ _ _ _ G hc ht _ => h G hc ht,fun h => ?_⟩
  apply wow199_region_reduction.mpr
  intro α _ _ _ G hc ht hl _ _
  exact h G hc ht hl

/-- A second reduction by strong induction on the number of vertices.
All recursive instances have exactly one fewer vertex. -/
theorem wow199_deletion_reduction.{u} :
    (∀ {α : Type u} [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α),
      G.Connected → largestInducedTreeSize G - 2 ≤ vertexConnectivity G →
      HasHamiltonianPath G) ↔
    (∀ {α : Type u} [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α),
      G.Connected → largestInducedTreeSize G - 2 ≤ vertexConnectivity G →
      ((∃ x, TraceableWithout G x) ∨ TightDeletions G) → HasHamiltonianPath G) := by
  refine ⟨fun h _ _ _ _ G hc ht _ => h G hc ht,fun h => ?_⟩
  apply wow199_local_deletion_reduction.mpr
  intro α _ _ _ G hc ht hl
  exact h G hc ht (hl.alternative.imp_right And.left)

open Finset
open scoped Classical

/-- All of these conditions refer to the same graph. A region and a
smaller replacement are tested by their independence numbers, so no
order minimality is needed after a clique blow-up. -/
structure IndependentCritical {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) : Prop extends CriticalConditions G where
  simplicial : IndependentSimplicial G
  deletions : ∀ x, G.IsClique {v | G.Adj x v} → TraceableWithout G x
  regions : IndepRegions G
  pieces : ∀ C S : Finset α, Region G C S → 2 ≤ C.card →
    let D := G.induce (C : Set α)
    largestInducedTreeSize D - 2 ≤ vertexConnectivity D → HasHamiltonianPath D
  cuts : CutRestriction G

theorem wow199_independent_minimum
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α] {G : SimpleGraph α}
    (hc : G.Connected) (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hn : ¬HasHamiltonianPath G) (hv : HasDoubleVisits G)
    (hs : ∀ x, G.IsClique {v | G.Adj x v} → HasHamiltonianPath (G.induce ({x}ᶜ : Set α)))
    (ih : ∀ U : Finset α, 1 < U.card → ∀ H : SimpleGraph ↥(U : Set α),
      H.indepNum < G.indepNum → H.Connected →
      largestInducedTreeSize H - 2 ≤ vertexConnectivity H → HasHamiltonianPath H) :
    IndependentCritical G := by
  have h := critical_of_visits hc ht hn hv
  have ho := h.order
  have hi := independent_simplicial_of_deletions hc (by omega) hn hs
  have hr := IndepRegions.of_smaller hc ht ih
  refine ⟨h,hi,fun x hx => Contract.deletion_path (hs x hx),hr,
    fun C _ s hl => ih C hl _ s.indep_lt s.connected,?_⟩
  intro W c d hne hl hg D
  obtain ⟨S,hw,s,hd⟩ := Region.of_component G W c d hne
  obtain ⟨hno,h3,hup⟩ := hr.component s hv.walks hi hw hd hl hg
  have hbad : ¬largestInducedTreeSize D - 2 ≤ vertexConnectivity D :=
    fun e => hno (ih _ hl D s.indep_lt s.connected e)
  exact ⟨h3,by omega,hup⟩

/-- Minimize the independence number among all counterexamples.
Then minimize the order only among counterexamples admitting the
prescribed double visits. Deleting a simplicial vertex preserves
those visits unless the deletion is already traceable. -/
theorem wow199_independent_counterexample.{u}
    {α : Type u} [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α)
    (hc : G.Connected) (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hn : ¬HasHamiltonianPath G) :
    ∃ (β : Type u) (_ : Fintype β) (_ : DecidableEq β) (_ : Nontrivial β) (H : SimpleGraph β),
      H.indepNum ≤ G.indepNum ∧ H.Connected ∧
      largestInducedTreeSize H - 2 ≤ vertexConnectivity H ∧
        ¬HasHamiltonianPath H ∧ IndependentCritical H := by
  let P := fun a => ∃ (V : Type u) (_ : Fintype V) (_ : DecidableEq V) (_ : Nontrivial V)
    (H : SimpleGraph V), H.indepNum = a ∧ H.Connected ∧
      largestInducedTreeSize H - 2 ≤ vertexConnectivity H ∧ ¬HasHamiltonianPath H
  have hp : ∃ a, P a := ⟨_,α,_,_,inferInstance,G,rfl,hc,ht,hn⟩
  let a := Nat.find hp
  have ha : a ≤ G.indepNum := Nat.find_min' hp ⟨α,_,_,inferInstance,G,rfl,hc,ht,hn⟩
  let Q := fun n => ∃ (V : Type u) (_ : Fintype V) (_ : DecidableEq V) (_ : Nontrivial V)
    (H : SimpleGraph V), Fintype.card V = n ∧ H.indepNum ≤ a ∧ H.Connected ∧
      largestInducedTreeSize H - 2 ≤ vertexConnectivity H ∧
      ¬HasHamiltonianPath H ∧ HasDoubleVisits H
  have hq : ∃ n, Q n := by
    obtain ⟨V,f,d,t,H,he,hcH,htH,hnH⟩ := Nat.find_spec hp
    obtain ⟨K,w,hle,hw,hk,hl,hno,hd⟩ := nontraceable_critical_blowup H hcH hnH
    let : Nontrivial (Σ v, Fin (w v)) := cliqueBlowup_nontrivial hw
    exact ⟨_,(Σ v, Fin (w v)),_,_,inferInstance,cliqueBlowup K w,rfl,(indepNum_cliqueBlowup_le hle w).trans_eq he,
      connected_of_one_le_vertexConnectivity ((one_le_vertexConnectivity_of_connected hcH).trans hk),
      (Nat.sub_le_sub_right hl _).trans (htH.trans hk),hno,hd⟩
  obtain ⟨V,f,d,t,H,he,hi,hcH,htH,hnH,hd⟩ := Nat.find_spec hq
  refine ⟨V,f,d,t,H,hi.trans ha,hcH,htH,hnH,
    wow199_independent_minimum hcH htH hnH hd ?_ ?_⟩
  · have ho := (wow199_counterexample_constraints H hcH htH hnH).order
    apply hd.simplicial_path htH (one_le_vertexConnectivity_of_connected hcH) (by omega)
    intro x K hcK htK hiK hvK
    have hdel := Contract.delete_card x
    let : Nontrivial ↥({x}ᶜ : Set V) :=
      Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    by_contra hnK
    exact Nat.find_min hq (show Fintype.card ↥({x}ᶜ : Set V) < Nat.find hq by omega)
      ⟨↥({x}ᶜ : Set V),_,_,inferInstance,K,rfl,hiK.trans hi,hcK,htK,hnK,hvK⟩
  · intro U hu K hiK hcK htK
    have heU : Fintype.card ↥(U : Set V) = U.card := Fintype.card_coe _
    let : Nontrivial ↥(U : Set V) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    by_contra hnK
    exact Nat.find_min hp (hiK.trans_le hi) ⟨↥(U : Set V),_,_,inferInstance,K,rfl,hcK,htK,hnK⟩

/-- Vertices that can never be endpoints of two-path covers must
have three pairwise nonadjacent neighbors that can all be endpoints. -/
theorem IndependentCritical.ends
    {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
    (h : IndependentCritical G) (x : α) (hx : ¬DuoEnd G x) :
    ∃ a b c, DuoEnd G a ∧ DuoEnd G b ∧ DuoEnd G c ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G.Adj x a ∧ G.Adj x b ∧ G.Adj x c ∧
      ¬G.Adj a b ∧ ¬G.Adj a c ∧ ¬G.Adj b c := by
  obtain ⟨_,_,_,s,_⟩ := h.arms x (fun hs => hx (h.deletions x hs).endpoint)
  exact s.claw_endpoints hx

/-- A single choice of three leaves avoids every set that requires
too many paths after deletion, even if its complement is connected. -/
theorem IndependentCritical.cut_claw
    {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
    (h : IndependentCritical G) {W : Finset α}
    (hg : W.card+2 ≤ pathCoverNumber (G.induce ((W : Set α)ᶜ))) {x : α} (hx : x ∈ W) :
    pathCoverNumber (G.induce ((W : Set α)ᶜ)) = W.card+2 ∧
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G.Adj x a ∧ G.Adj x b ∧ G.Adj x c ∧
      ¬G.Adj a b ∧ ¬G.Adj a c ∧ ¬G.Adj b c ∧
      ∀ Z : Finset α, Z.card+2 ≤ pathCoverNumber (G.induce ((Z : Set α)ᶜ)) →
        a ∉ Z ∧ b ∉ Z ∧ c ∉ Z := by
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc,ea,eb,ec,h1,h2,h3⟩ := h.ends x (fun e => e.avoid hg hx)
  obtain ⟨A,B,s⟩ := ha
  exact ⟨le_antisymm (s.cut W) hg,a,b,c,hab,hac,hbc,ea,eb,ec,h1,h2,h3,
    fun _ hz => ⟨DuoEnd.avoid ⟨A,B,s⟩ hz,hb.avoid hz,hc.avoid hz⟩⟩

/-- One reduction retaining both the critical walks (hence the
two-path cover) and the restrictions on components after cuts. -/
theorem wow199_independent_reduction.{u} :
    (∀ {α : Type u} [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α),
      G.Connected → largestInducedTreeSize G - 2 ≤ vertexConnectivity G →
      HasHamiltonianPath G) ↔
    (∀ {α : Type u} [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α),
      G.Connected → largestInducedTreeSize G - 2 ≤ vertexConnectivity G →
      IndependentCritical G → HasHamiltonianPath G) := by
  refine ⟨fun h _ _ _ _ G hc ht _ => h G hc ht,fun h α _ _ _ G hc ht => ?_⟩
  by_contra hn
  obtain ⟨V,f,d,t,H,_,hc',ht',hn',hi⟩ := wow199_independent_counterexample G hc ht hn
  exact hn' (h H hc' ht' hi)

/-- The restrictions on cuts and walks can be imposed simultaneously
with maximality under arbitrary sets of added edges. -/
theorem wow199_minimal_counterexample.{u}
    {α : Type u} [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α)
    (hc : G.Connected) (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hn : ¬HasHamiltonianPath G) :
    ∃ (β : Type u) (_ : Fintype β) (_ : DecidableEq β) (_ : Nontrivial β) (H : SimpleGraph β),
      H.indepNum ≤ G.indepNum ∧ H.Connected ∧
      largestInducedTreeSize H - 2 ≤ vertexConnectivity H ∧
        ¬HasHamiltonianPath H ∧ IndependentCritical H ∧ ThresholdMaximal H ∧ MinimalIndependence H := by
  let P := fun a => ∃ (V : Type u) (_ : Fintype V) (_ : DecidableEq V) (_ : Nontrivial V)
    (H : SimpleGraph V), H.indepNum = a ∧ H.Connected ∧
      largestInducedTreeSize H - 2 ≤ vertexConnectivity H ∧ ¬HasHamiltonianPath H
  have hp : ∃ a, P a := ⟨_,α,_,_,inferInstance,G,rfl,hc,ht,hn⟩
  let a := Nat.find hp
  have ha : a ≤ G.indepNum := Nat.find_min' hp ⟨α,_,_,inferInstance,G,rfl,hc,ht,hn⟩
  obtain ⟨V,f,d,t,H,he,hcH,htH,hnH⟩ := Nat.find_spec hp
  obtain ⟨U,g,e,r,F,hi,hcF,htF,hnF,hF⟩ := wow199_independent_counterexample H hcH htH hnH
  obtain ⟨β,i,j,m,K,hiK',_,hcK,htK,hnK,hv,ho,hs⟩ :=
    saturate_visits hcF htF hnF hF.visits hF.deletions
  have hiK : K.indepNum ≤ a := hiK'.trans (hi.trans_eq he)
  have minimal : MinimalIndependence K := by
    intro X _ _ _ D hiD hcD htD
    by_contra hnD
    exact Nat.find_min hp (hiD.trans_le hiK) ⟨X,_,_,inferInstance,D,rfl,hcD,htD,hnD⟩
  refine ⟨β,i,j,m,K,hiK.trans ha,hcK,htK,hnK,
    wow199_independent_minimum hcK htK hnK hv (fun x hx => (ho x hx).induced) ?_,hs,minimal⟩
  intro W hw D hiD
  have heW : Fintype.card ↥(W : Set β) = W.card := Fintype.card_coe _
  let : Nontrivial ↥(W : Set β) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact minimal D hiD

theorem wow199_edge_counterexample.{u}
    {α : Type u} [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α)
    (hc : G.Connected) (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hn : ¬HasHamiltonianPath G) :
    ∃ (β : Type u) (_ : Fintype β) (_ : DecidableEq β) (_ : Nontrivial β) (H : SimpleGraph β),
      H.indepNum ≤ G.indepNum ∧ H.Connected ∧
      largestInducedTreeSize H - 2 ≤ vertexConnectivity H ∧
        ¬HasHamiltonianPath H ∧ IndependentCritical H ∧ ThresholdMaximal H := by
  obtain ⟨V,f,d,t,H,hi,hc',ht',hn',h,he,_⟩ := wow199_minimal_counterexample G hc ht hn
  exact ⟨V,f,d,t,H,hi,hc',ht',hn',h,he⟩

/-- It suffices to join the two paths in a maximal graph satisfying
the combined restrictions. -/
theorem wow199_edge_reduction.{u} :
    (∀ {α : Type u} [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α),
      G.Connected → largestInducedTreeSize G - 2 ≤ vertexConnectivity G →
      HasHamiltonianPath G) ↔
    (∀ {α : Type u} [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α),
      G.Connected → largestInducedTreeSize G - 2 ≤ vertexConnectivity G →
      IndependentCritical G → ThresholdMaximal G → HasHamiltonianPath G) := by
  refine ⟨fun h _ _ _ _ G hc ht _ _ => h G hc ht,fun h α _ _ _ G hc ht => ?_⟩
  by_contra hn
  obtain ⟨V,f,d,t,H,_,hc',ht',hn',hi,he⟩ := wow199_edge_counterexample G hc ht hn
  exact hn' (h H hc' ht' hi he)

namespace IndependentCritical

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α] {G : SimpleGraph α}

theorem leaf_dominating (h : IndependentCritical G) (hc : G.Connected)
    (hn : ¬HasHamiltonianPath G) (x : α) :
    x ∈ leafSet G ∨ ∃ u ∈ leafSet G, G.Adj x u := by
  by_cases hx : G.IsClique {y | G.Adj x y}
  · exact .inl (mem_leafSet.mpr ((h.deletions x hx).leaf hc hn))
  obtain ⟨u,_,_,e,t⟩ := h.visits.leaf_neighbor hn hx
  exact .inr ⟨u,t.mem,e⟩

/-- When the possible leaves are independent they form a maximum
independent set of simplicial vertices. -/
theorem independent_leaves (h : IndependentCritical G) (hc : G.Connected)
    (hn : ¬HasHamiltonianPath G) (hi : G.IsIndepSet (leafSet G : Set α)) :
    leafSet G = simplicialSet G ∧ (leafSet G).card = G.indepNum := by
  have hs (x) (hx : x ∈ leafSet G) : G.IsClique {y | G.Adj x y} := by
    by_contra he
    obtain ⟨_,_,_,e,t⟩ := h.visits.leaf_neighbor hn he
    exact hi hx t.mem e.ne e
  refine ⟨Subset.antisymm (fun x hx => mem_simplicialSet.mpr (hs x hx)) ?_,
    le_antisymm hi.card_le_indepNum (indepNum_le_of_simplicial_cover hs (h.leaf_dominating hc hn))⟩
  intro x hx
  exact mem_leafSet.mpr ((h.deletions x (mem_simplicialSet.mp hx)).leaf hc hn)

theorem leaf_count (h : IndependentCritical G) (hc : G.Connected)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) (hn : ¬HasHamiltonianPath G) :
    vertexConnectivity G + 4 ≤ (leafSet G).card := by
  by_cases hi : G.IsIndepSet (leafSet G : Set α)
  · obtain ⟨I,hi',hl⟩ := h.large_independent
    rw [(h.independent_leaves hc hn hi).2]
    exact hl.trans hi'.card_le_indepNum
  by_contra! hlt
  apply hi
  intro x hx y hy ne e
  obtain ⟨b,c,t⟩ := mem_leafSet.mp hx
  obtain ⟨S,hs,hsub,hp⟩ := t.neighbors hc ht (by have := h.connectivity; omega) hn
  have hx' : x ∉ S := fun u => (hp _ u).1.ne rfl
  have hy' : y ∉ insert x S := fun u => (mem_insert.mp u).elim ne.symm
    (fun v => (hp _ v).1.missing hn e)
  have hh := card_le_card (insert_subset hy (insert_subset hx hsub))
  rw [card_insert_of_notMem hy',card_insert_of_notMem hx'] at hh
  omega

/-- Each forbidden set is arbitrary. The three leaves also avoid all
sets whose deletion requires at least two more paths than vertices
deleted. Inserting any one edge between two leaves suffices. -/
theorem leaves (h : IndependentCritical G) (hc : G.Connected)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) (hn : ¬HasHamiltonianPath G)
    (U V W : Finset α) (hu : U.card ≤ vertexConnectivity G + 3)
    (hv : V.card ≤ vertexConnectivity G + 1) (hw : W.card ≤ vertexConnectivity G) :
    ∃ a b c, LeafTriple G a b c ∧ a ∉ U ∧ b ∉ V ∧ c ∉ W ∧
      JoinEnds G a b ∧ JoinEnds G b c ∧ JoinEnds G c a ∧
      ∀ Z : Finset α, Z.card+2 ≤ pathCoverNumber (G.induce ((Z : Set α)ᶜ)) →
        a ∉ Z ∧ b ∉ Z ∧ c ∉ Z := by
  have hk : 3 ≤ vertexConnectivity G := by have := h.connectivity; omega
  have large := h.leaf_count hc ht hn
  obtain ⟨a,ha,ha'⟩ := not_subset.mp (show ¬leafSet G ⊆ U from fun sub =>
    (show U.card < (leafSet G).card by omega).not_ge (card_le_card sub))
  obtain ⟨x,y,s⟩ := mem_leafSet.mp ha
  obtain ⟨S,hs,_,hp⟩ := s.neighbors hc ht hk hn
  obtain ⟨b,hb,hb'⟩ := not_subset.mp (show ¬S ⊆ V from fun sub =>
    (show V.card < S.card by omega).not_ge (card_le_card sub))
  obtain ⟨z,t⟩ := (hp b hb).2
  obtain ⟨T,ht',hl,_⟩ := t.alternatives hc ht hk hn
  obtain ⟨c,hc',hc''⟩ := not_subset.mp (show ¬T ⊆ W from fun sub =>
    (show W.card < T.card by omega).not_ge (card_le_card sub))
  have r := hl c hc'
  refine ⟨a,b,c,r,ha',hb',hc'',r.pair,r.rotate.pair,r.rotate.rotate.pair,fun _ hZ => ?_⟩
  exact ⟨r.pair.first.avoid hZ,r.rotate.pair.first.avoid hZ,r.rotate.rotate.pair.first.avoid hZ⟩

theorem leaf_independence (h : IndependentCritical G) (hc : G.Connected)
    (hn : ¬HasHamiltonianPath G) (hi : G.IsIndepSet (leafSet G : Set α)) :
    LeafBudget G ∧
    (∀ I : Finset α, G.IsNIndepSet G.indepNum I → I = leafSet G) ∧
    ∀ s ∈ leafSet G, (G.induce ({s}ᶜ : Set α)).indepNum < G.indepNum := by
  have he := (h.independent_leaves hc hn hi).1
  have hs (s) : s ∈ leafSet G ↔ G.IsClique {v | G.Adj s v} := by
    rw [he,mem_simplicialSet]
  have hb : LeafBudget G := fun _ => independent_double_count (fun s => (hs s).mp)
    (fun x hx => h.visits.two_leaves hn (by have := h.connectivity; omega)
      (fun e => hx ((hs x).mpr e)))
  exact ⟨hb,fun _ => hb.unique hi,fun _ => hb.delete hi⟩

/-- In the independent case the tree bound is sharp and it remains
sharp after deleting a leaf and one of its neighbors. The second
deletion costs a unit of connectivity, the first costs none. -/
theorem leaf_deletion (h : IndependentCritical G) (hc : G.Connected)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) (hn : ¬HasHamiltonianPath G)
    (hm : MinimalIndependence G) (hi : G.IsIndepSet (leafSet G : Set α))
    {s : α} (hs : s ∈ leafSet G) (x : ↥({s}ᶜ : Set α)) (ex : G.Adj x.val s) :
    let H := G.induce ({s}ᶜ : Set α)
    let D := H.induce ({x}ᶜ : Set ↥({s}ᶜ : Set α))
    HasHamiltonianPath H ∧ ¬HasHamiltonianPath D ∧
      vertexConnectivity H = vertexConnectivity G ∧ CommonMinCut H x x ∧
      vertexConnectivity D + 1 = vertexConnectivity G ∧
      largestInducedTreeSize D = largestInducedTreeSize G ∧
      largestInducedTreeSize G = vertexConnectivity G + 2 := by
  have e := mem_simplicialSet.mp ((h.independent_leaves hc hn hi).1 ▸ hs : s ∈ simplicialSet G)
  have hx : x.val ∉ leafSet G := fun he => hi he hs ex.ne ex
  have hk : 2 ≤ vertexConnectivity G := by have := h.connectivity; omega
  exact ⟨(h.deletions s e).induced,fun hp => nonleaf_pair hn hk hx ex (Contract.deletion_path hp),
    hm.neighbor hn hk ht (by have := h.order; omega) e
      ((h.leaf_independence hc hn hi).2.2 _ hs) hx ex⟩

theorem leaf_contraction (h : IndependentCritical G) (hc : G.Connected)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) (hn : ¬HasHamiltonianPath G)
    (hm : MinimalIndependence G) (hi : G.IsIndepSet (leafSet G : Set α))
    {s : α} (hs : s ∈ leafSet G) (x y : ↥({s}ᶜ : Set α))
    (ex : G.Adj x.val s) (ey : G.Adj y.val s) (ne : x ≠ y) :
    let H := G.induce ({s}ᶜ : Set α)
    let D := contractEdge H x y
    ¬HasHamiltonianPath D ∧
      (CommonMinCut H x y ∨ (vertexConnectivity G + 3 ≤ largestInducedTreeSize D ∧ BullEdge H x y)) :=
  hm.neighbors hn (by have := h.connectivity; omega) ht (by have := h.order; omega)
    (mem_simplicialSet.mp ((h.independent_leaves hc hn hi).1 ▸ hs : s ∈ simplicialSet G))
    ((h.leaf_independence hc hn hi).2.2 _ hs)
    (fun he => hi he hs ex.ne ex) (fun he => hi he hs ey.ne ey) ex ey ne

theorem sharp_or_adjacent (h : IndependentCritical G) (hc : G.Connected)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) (hn : ¬HasHamiltonianPath G)
    (hm : MinimalIndependence G) :
    largestInducedTreeSize G = vertexConnectivity G + 2 ∨
      ∃ x ∈ leafSet G, ∃ y ∈ leafSet G, G.Adj x y := by
  apply or_iff_not_imp_right.mpr
  intro hno
  have hi : G.IsIndepSet (leafSet G : Set α) :=
    fun x hx y hy _ e => hno ⟨x,hx,y,hy,e⟩
  obtain ⟨s,hs⟩ := card_pos.mp (show 0 < (leafSet G).card by
    have := h.leaf_count hc ht hn
    omega)
  obtain ⟨x,e⟩ := hc.preconnected.exists_adj_of_nontrivial s
  exact (h.leaf_deletion hc ht hn hm hi hs ⟨x,e.ne.symm⟩ e.symm).2.2.2.2.2.2

theorem three_neighbors (h : IndependentCritical G) (hc : G.Connected)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) (hn : ¬HasHamiltonianPath G)
    (ho : Fintype.card α < 2 * vertexConnectivity G + 1 + pathOrderBound (vertexConnectivity G))
    {x : α} (hx : x ∉ leafSet G) :
    ∃ a b c, a ∈ leafSet G ∧ b ∈ leafSet G ∧ c ∈ leafSet G ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G.Adj x a ∧ G.Adj x b ∧ G.Adj x c ∧
      ¬G.Adj a b ∧ ¬G.Adj a c ∧ ¬G.Adj b c := by
  have he (u) (hu : DuoEnd G u) : u ∈ leafSet G := by
    by_contra hh
    exact ho.not_ge (Nonleaf.order h.connectivity hc ht hn hh hu)
  obtain ⟨a,b,c,ha,hb,hd,hrest⟩ := h.ends x (fun h => hx (he _ h))
  exact ⟨a,b,c,he _ ha,he _ hb,he _ hd,hrest⟩

end IndependentCritical

/-- The same counterexample may be required to be minimal in
independence number, with all the preceding closure conditions. -/
theorem wow199_minimal_reduction.{u} :
    (∀ {α : Type u} [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α),
      G.Connected → largestInducedTreeSize G - 2 ≤ vertexConnectivity G →
      HasHamiltonianPath G) ↔
    (∀ {α : Type u} [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α),
      G.Connected → largestInducedTreeSize G - 2 ≤ vertexConnectivity G →
      IndependentCritical G → ThresholdMaximal G → MinimalIndependence G →
      HasHamiltonianPath G) := by
  refine ⟨fun h _ _ _ _ G hc ht _ _ _ => h G hc ht,fun h α _ _ _ G hc ht => ?_⟩
  by_contra hn
  obtain ⟨V,f,d,t,H,_,hc',ht',hn',hi,he,hm⟩ := wow199_minimal_counterexample G hc ht hn
  exact hn' (h H hc' ht' hi he hm)

end WOW199
