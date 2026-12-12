/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import WOW199.Defs
public import WOW199.UniversalToughness
public import WOW199.NonCliquePlotkinSharpness
public import WOW199.SplitTraceable
public import WOW199.ClawFreeP5Free
public import WOW199.ClawTraceable
public import WOW199.K3Main
public import WOW199.GeneralOrderAndTightScattering
public import WOW199.GeneralOrder2k6
public import WOW199.BalancedClosure

/-!
# Balanced independent sets and transfer of order bounds

A single proof in `BalancedClosure` handles all part sizes through 2κ.
The two earlier parameter-specific statements remain available as
corollaries. The strict Hall theorem below does not assume failure of
traceability.
-/

@[expose] public section

namespace WOW199

open SimpleGraph

section BalancedIndepUpgrades

variable {α : Type*} [Fintype α] [DecidableEq α]

private lemma biu_k_le_3_traceable [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hk3 : vertexConnectivity G ≤ 3) : HasHamiltonianPath G := by
  by_cases hk1 : vertexConnectivity G ≤ 1
  · exact largestInducedTreeSize_le_three_traceable G hconn (by omega)
  · by_cases hk2 : vertexConnectivity G ≤ 2
    · by_cases hclaw : IsClawFree G
      · exact clawFree_p5Free_hasHamiltonianPath G (by omega) hclaw (isP5Free_of_tree_le_four (by omega))
      · unfold IsClawFree at hclaw
        push Not at hclaw
        obtain ⟨c, x, y, z, hxy, hxz, hyz, hcx, hcy, hcz, hnxy, hnxz, hnyz⟩ := hclaw
        exact inducedClaw_traceable G (by omega) (by omega)
          ⟨c, x, y, z, hxy, hxz, hyz, hcx, hcy, hcz, hnxy, hnxz, hnyz⟩
    · exact largestInducedTreeSize_le_five_traceable G (by omega) (by omega)

/-- **ALL-`κ` STRICT HALL EXPANSION FOR BALANCED INDEPENDENT SETS (`balanced_strict_hall_expansion`)**:
For every connected WOWII #199 graph `G` (`|V| ≥ 2`) with an independent set `I` satisfying
`2 * |I| = |V|` and `|I| ≤ 2 * κ(G)`, setting `S := univ \ I`, every subset `X ⊆ S` with
`2 ≤ |X| < |I|` satisfies `|X| + 1 ≤ |N_I(X)|`! -/
theorem balanced_strict_hall_expansion [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (I : Finset α) (hIind : G.IsIndepSet (I : Set α))
    (hbal : 2 * I.card = Fintype.card α)
    (hIle : I.card ≤ 2 * vertexConnectivity G)
    (X : Finset α) (hXS : X ⊆ Finset.univ \ I) (hX2 : 2 ≤ X.card) (hXlt : X.card < I.card) :
    open scoped Classical in
    X.card + 1 ≤ (I.filter (fun u => ∃ x ∈ X, G.Adj x u)).card := by
  classical
  set S : Finset α := Finset.univ \ I
  have hdisj : Disjoint S I := Finset.sdiff_disjoint
  have hcov : S ∪ I = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ I)
  have hSc : S.card = I.card := by
    have hsum : S.card + I.card = Fintype.card α := by
      rw [← Finset.card_union_of_disjoint hdisj, hcov, Finset.card_univ]
    omega
  set S' : Finset α := S \ X
  have hS'c : S'.card = I.card - X.card := by
    rw [Finset.card_sdiff_of_subset hXS, hSc]
  have hS'ne : S'.Nonempty := Finset.card_pos.mp (by omega)
  have hS'lt : S'.card < 2 * vertexConnectivity G := by omega
  set U : Finset α := I.filter (fun u => ∃ x ∈ X, G.Adj x u)
  have hUI : U ⊆ I := Finset.filter_subset _ I
  by_contra hlt
  push Not at hlt
  set R : Finset α := I \ U
  have hRc : R.card = I.card - U.card := Finset.card_sdiff_of_subset hUI
  let H := G.induce ((S' : Set α)ᶜ)
  have : Finite H.ConnectedComponent := Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have hnotS'_of_I : ∀ u ∈ I, u ∉ S' := fun u hu hS' =>
    Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mp hS').1 hu
  have hnotS'_of_X : ∀ x ∈ X, x ∉ S' := fun x hx hS' =>
    (Finset.mem_sdiff.mp hS').2 hx
  have hR_iso : ∀ u ∈ R, ∀ w : ↥((S' : Set α)ᶜ), ¬G.Adj u w.1 := by
    intro u huR w huw
    have huI : u ∈ I := (Finset.mem_sdiff.mp huR).1
    have huNU : u ∉ U := (Finset.mem_sdiff.mp huR).2
    have hwUI : w.1 ∈ S ∪ I := hcov.symm ▸ Finset.mem_univ w.1
    rcases Finset.mem_union.mp hwUI with hwS | hwI
    · have hwX : w.1 ∈ X := by
        by_contra hnotX
        exact w.2 (Finset.mem_sdiff.mpr ⟨hwS, hnotX⟩)
      exact huNU (Finset.mem_filter.mpr ⟨huI, w.1, hwX, huw.symm⟩)
    · exact hIind huI hwI (G.ne_of_adj huw) huw
  have hR_comp_eq : ∀ u (hu : u ∈ R) (v : ↥((S' : Set α)ᶜ)),
      H.connectedComponentMk ⟨u, hnotS'_of_I u (Finset.mem_sdiff.mp hu).1⟩ = H.connectedComponentMk v →
      v.1 = u := by
    intro u hu v heq
    obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact heq
    cases w with
    | nil => rfl
    | @cons _ z _ huz _ => exact (hR_iso u hu z huz).elim
  obtain ⟨x₀, hx₀X⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
  have hx₀NR : x₀ ∉ R := fun h =>
    Finset.disjoint_left.mp hdisj (hXS hx₀X) (Finset.mem_sdiff.mp h).1
  let W : Finset α := insert x₀ R
  have hW_notS' : ∀ v ∈ W, v ∉ S' := by
    intro v hv
    rcases Finset.mem_insert.mp hv with hv0 | hvR
    · exact hv0 ▸ hnotS'_of_X x₀ hx₀X
    · exact hnotS'_of_I v (Finset.mem_sdiff.mp hvR).1
  let f : ↥W → H.ConnectedComponent := fun v => H.connectedComponentMk ⟨v.1, hW_notS' v.1 v.2⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ heq
    rcases Finset.mem_insert.mp ha with ha0 | haR
    · rcases Finset.mem_insert.mp hb with hb0 | hbR
      · exact Subtype.ext (ha0.trans hb0.symm)
      · have hab : a = b := hR_comp_eq b hbR ⟨a, hW_notS' a ha⟩ heq.symm
        exact (hx₀NR (ha0 ▸ hab ▸ hbR)).elim
    · exact Subtype.ext (hR_comp_eq a haR ⟨b, hW_notS' b hb⟩ heq).symm
  have hWcard : W.card = R.card + 1 := Finset.card_insert_of_notMem hx₀NR
  have hle_comp : W.card ≤ Nat.card H.ConnectedComponent := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe W]
    exact Fintype.card_le_of_injective f hf_inj
  have hut := (universal_toughness G hconn hκ S').1
  change Nat.card H.ConnectedComponent ≤ S'.card + 1 at hut
  have hUeq : U.card = X.card := by omega
  have htight : Nat.card (G.induce ((S' : Set α)ᶜ)).ConnectedComponent = S'.card + 1 := by
    change Nat.card H.ConnectedComponent = S'.card + 1; omega
  have hcard_eq : Fintype.card ↥W = Fintype.card H.ConnectedComponent := by
    rw [Fintype.card_coe, ← Nat.card_eq_fintype_card]; omega
  have hf_surj : Function.Surjective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard_eq⟩ |>.2
  -- Every `u ∈ U` lies in the component of `x₀` in `H`!
  have hU_in_x₀ : ∀ u (hu : u ∈ U),
      H.connectedComponentMk ⟨u, hnotS'_of_I u (hUI hu)⟩ =
        H.connectedComponentMk ⟨x₀, hnotS'_of_X x₀ hx₀X⟩ := by
    intro u hu
    obtain ⟨⟨v, hvW⟩, hv_eq⟩ := hf_surj (H.connectedComponentMk ⟨u, hnotS'_of_I u (hUI hu)⟩)
    rcases Finset.mem_insert.mp hvW with rfl | hvR
    · exact hv_eq.symm
    · exfalso
      have huv : u = v := hR_comp_eq v hvR ⟨u, hnotS'_of_I u (hUI hu)⟩ hv_eq
      exact (Finset.mem_sdiff.mp (huv ▸ hvR)).2 hu
  obtain ⟨u₁, hu₁, u₂, hu₂, hu12⟩ := Finset.one_lt_card.mp (by omega : 1 < U.card)
  have hcl := scattering_one_small_cut_all_cliques G hconn hκ S' hS'ne hS'lt htight
    (H.connectedComponentMk ⟨x₀, hnotS'_of_X x₀ hx₀X⟩)
  have hadj : G.Adj u₁ u₂ :=
    hcl ⟨hnotS'_of_I u₁ (hUI hu₁), hU_in_x₀ u₁ hu₁⟩
      ⟨hnotS'_of_I u₂ (hUI hu₂), hU_in_x₀ u₂ hu₂⟩ hu12
  exact hIind (hUI hu₁) (hUI hu₂) hu12 hadj

/-- A balanced independent set of size at most 2κ suffices for
traceability, allowing arbitrary edges on the complementary side. -/
theorem wow199_traceable_of_balanced_independent [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (I : Finset α) (hIind : G.IsIndepSet (I : Set α))
    (hbal : 2 * I.card = Fintype.card α)
    (hIle : I.card ≤ 2 * vertexConnectivity G) :
    HasHamiltonianPath G := by
  by_cases hk : vertexConnectivity G ≤ 3
  · exact biu_k_le_3_traceable G hconn hκ hk
  exact wow199_traceable_of_balanced_indep_two_kappa G hconn hκ (by omega) I hIind hbal hIle

theorem wow199_traceable_of_balanced_indep_k5_m9 [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hk5 : vertexConnectivity G = 5)
    (I : Finset α) (hIind : G.IsIndepSet (I : Set α))
    (hbal : 2 * I.card = Fintype.card α)
    (hI9 : I.card = 9) :
    HasHamiltonianPath G := by
  exact wow199_traceable_of_balanced_independent G hconn hκ I hIind hbal (by omega)

theorem wow199_traceable_of_balanced_indep_k4_m8 [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hk4 : vertexConnectivity G = 4)
    (I : Finset α) (hIind : G.IsIndepSet (I : Set α))
    (hbal : 2 * I.card = Fintype.card α) (hI8 : I.card = 8) :
    HasHamiltonianPath G := by
  exact wow199_traceable_of_balanced_independent G hconn hκ I hIind hbal (by omega)

theorem wow199_traceable_of_balanced_indep_extended [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (I : Finset α) (hIind : G.IsIndepSet (I : Set α))
    (hbal : 2 * I.card = Fintype.card α)
    (hbound : vertexConnectivity G ≤ 3 ∨
      (vertexConnectivity G = 4 ∧ I.card ≤ 8) ∨
      (vertexConnectivity G = 5 ∧ I.card ≤ 9) ∨
      (6 ≤ vertexConnectivity G ∧ I.card ≤ 2 * vertexConnectivity G - 2)) :
    HasHamiltonianPath G := by
  by_cases hk : vertexConnectivity G ≤ 3
  · exact biu_k_le_3_traceable G hconn hκ hk
  exact wow199_traceable_of_balanced_independent G hconn hκ I hIind hbal (by omega)

theorem wow199_traceable_of_card_le_two_kappa_add_seven_of_alpha_le_add_three [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hcard : Fintype.card α ≤ 2 * vertexConnectivity G + 7)
    (halpha3 : (∀ I : Finset α, G.IsIndepSet (I : Set α) → I.card ≤ vertexConnectivity G + 3) →
      HasHamiltonianPath G) :
    HasHamiltonianPath G := by
  by_contra hno
  have hle (I : Finset α) (hi : G.IsIndepSet (I : Set α)) : 2 * I.card ≤ Fintype.card α := by
    by_contra! h
    exact hno (wow199_traceable_of_majority_independent G hconn hκ I hi h)
  exact hno (halpha3 fun I hi => by have := hle I hi; omega)

theorem wow199_traceable_of_card_le_two_kappa_add_eight_of_alpha_le_add_three [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hcard : Fintype.card α ≤ 2 * vertexConnectivity G + 8)
    (halpha3 : (∀ I : Finset α, G.IsIndepSet (I : Set α) → I.card ≤ vertexConnectivity G + 3) →
      HasHamiltonianPath G) :
    HasHamiltonianPath G := by
  by_contra hno
  have hle (I : Finset α) (hi : G.IsIndepSet (I : Set α)) : 2 * I.card ≤ Fintype.card α := by
    by_contra! h
    exact hno (wow199_traceable_of_majority_independent G hconn hκ I hi h)
  by_cases hk : vertexConnectivity G ≤ 3
  · exact hno (biu_k_le_3_traceable G hconn hκ hk)
  apply hno
  apply halpha3
  intro I hi
  by_contra! hl
  have := hle I hi
  exact hno (wow199_traceable_of_balanced_independent G hconn hκ I hi (by omega) (by omega))

end BalancedIndepUpgrades

end WOW199
