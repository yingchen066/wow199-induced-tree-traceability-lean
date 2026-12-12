/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.TightCut

/-!
# A mixed vertex and incidence bound

Let S consist of ordinary deleted vertices and an exceptional subset W.
The contribution of W to the component bound can be charged by actual
incidences with the remaining components, at a rate of 1/κ.
-/

@[expose] public section

namespace WOW199
open Finset SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/-- Refine the component bound by charging W only for the components it
touches. The additive constant is strictly smaller than 2κ. -/
theorem mixed_cut_incidence_bound (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hk : 2 ≤ vertexConnectivity G) (S W : Finset α) (hw : W ⊆ S) :
    let k := vertexConnectivity G
    k * Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent + 2 ≤
      k * (S \ W).card + (2*k) + ∑ w ∈ W, (compNbhd G S w).card := by
  classical
  intro k
  let H := G.induce ((S : Set α)ᶜ)
  let : Finite H.ConnectedComponent := Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let M := compNbhd G S
  let R := S \ W
  let P := R.filter fun x => (M x).card = k+1
  have hk' : 2 ≤ k := hk
  change k * Nat.card H.ConnectedComponent + 2 ≤ k * R.card + 2*k + ∑ w ∈ W, (M w).card
  by_cases hsep : 2 ≤ Nat.card H.ConnectedComponent
  swap
  · nlinarith [show Nat.card H.ConnectedComponent ≤ 1 by omega,
      Nat.zero_le (∑ w ∈ W, (M w).card)]
  have hinc (U : Finset H.ConnectedComponent) : k*U.card ≤ ∑ x ∈ S, (U ∩ M x).card := by
    have he : ∑ x ∈ S, (U ∩ M x).card =
        ∑ c ∈ U, (S.filter fun x => adjComp G S x c).card := by
      simp only [← filter_mem_eq_inter, card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun c _ => sum_congr rfl fun x _ => ?_
      by_cases hc : adjComp G S x c
      · rw [ite_eq_left (show c ∈ M x from mem_compNbhd.mpr hc), ite_eq_left hc]
      · rw [ite_eq_right (show c ∉ M x from mt mem_compNbhd.mp hc), ite_eq_right hc]
    rw [he, mul_comm]
    simpa using sum_le_sum (s := U) (fun c _ => cgc_kappa_le_comp_deg G S hsep c)
  have hu : ∀ x ∈ S, (M x).card ≤ k+1 := by
    intro x hx
    have hb := nonClique_component_nbhd_bound G hκ S x hx
    unfold M k
    omega
  have ho (x) (hx : x ∈ R \ P) : (M x).card ≤ k := by
    obtain ⟨hr,hp⟩ := mem_sdiff.mp hx
    have hlt : (M x).card ≠ k+1 := fun he => hp (mem_filter.mpr ⟨hr,he⟩)
    have := hu x (mem_sdiff.mp hr).1
    omega
  have hsub : P ⊆ R := filter_subset _ _
  have hd : (R \ P).card + P.card = R.card := card_sdiff_add_card_eq_card hsub
  have hs : ∀ x ∈ P, x ∈ S := fun x hx => (mem_sdiff.mp (hsub hx)).1
  have hm : ∀ x ∈ P, (M x).card = k+1 := fun _ hx => (mem_filter.mp hx).2
  by_cases hp : P.card + 2 ≤ 2*k
  · have h1 := hinc univ
    simp only [card_univ, univ_inter] at h1
    rw [← sum_sdiff hw, ← sum_sdiff hsub] at h1
    have h2 := sum_le_sum ho
    rw [sum_const, smul_eq_mul] at h2
    rw [sum_congr rfl hm, sum_const, smul_eq_mul] at h1
    rw [Nat.card_eq_fintype_card]
    nlinarith [congrArg (k * ·) hd]
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < P.card)
  let U := univ \ M a
  have hU : U.card + (k+1) = Fintype.card H.ConnectedComponent := by
    rw [← hm a ha, card_sdiff_add_card_eq_card (subset_univ _), card_univ]
  have ht : largestInducedTreeSize G ≤ k+2 := by unfold k; omega
  obtain ⟨hclose,_,hfar⟩ :=
    componentNeighborhood_bounds G hconn (by omega : 1 ≤ k) ht S hu
  have hhalf : ∀ x ∈ P.erase a, 2*(U ∩ M x).card ≤ k := by
    intro x hx
    obtain ⟨hne,hxP⟩ := mem_erase.mp hx
    have hn : ¬ Disjoint (M x) (M a) := by
      intro h
      have he : (M x).card + (M a).card ≤ k-1+(k+1) :=
        hfar x (hs _ hxP) a (hs _ ha) hne h
      rw [hm _ hxP,hm _ ha] at he
      omega
    have hl : (M x \ M a).card + (M a \ M x).card ≤ k :=
      hclose x (hs _ hxP) a (hs _ ha) hne
        (.inr ((not_disjoint_iff.mp hn).imp fun _ => mem_inter.mpr))
    have h1 := card_sdiff_add_card_inter (M x) (M a)
    have h2 := card_sdiff_add_card_inter (M a) (M x)
    rw [inter_comm,hm a ha] at h2
    rw [hm x hxP] at h1
    rw [show U ∩ M x = M x \ M a by ext; simp [U,and_comm]]
    omega
  have hP : 2*(∑ x ∈ P, (U ∩ M x).card) + k ≤ P.card*k := by
    have hh := sum_le_sum hhalf
    rw [← mul_sum, sum_const, smul_eq_mul] at hh
    have hcard := card_erase_add_one ha
    rw [← add_sum_erase _ _ ha, show U ∩ M a = ∅ by ext; simp [U], card_empty, zero_add]
    nlinarith
  have hR := sum_le_sum (s := R \ P) (fun x hx =>
    (card_le_card (show U ∩ M x ⊆ M x from inter_subset_right)).trans (ho x hx))
  rw [sum_const,smul_eq_mul] at hR
  have hW := sum_le_sum (s := W) (fun x _ =>
    card_le_card (show U ∩ M x ⊆ M x from inter_subset_right))
  have h1 := hinc U
  rw [← sum_sdiff hw, ← sum_sdiff hsub] at h1
  rw [Nat.card_eq_fintype_card]
  nlinarith only [hk', hP, hR, hW, h1, congrArg (k * ·) hd, congrArg (k * ·) hU,
    Nat.mul_le_mul_left k (show 2*k ≤ P.card+1 by omega)]

/-- Deleting vertices with at most three incidences per unit of budget
creates at most one extra component beyond that budget and the other deletions. -/
theorem mixed_cut_three_incidence (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hk : 3 ≤ vertexConnectivity G) (S W : Finset α) (hw : W ⊆ S)
    {b : ℕ} (hb : ∑ w ∈ W, (compNbhd G S w).card ≤ 3*b) :
    Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent ≤ (S \ W).card + 1 + b := by
  have hh := mixed_cut_incidence_bound G hconn hκ (by omega) S W hw
  dsimp only at hh
  by_contra! h
  have h' : (S \ W).card + 2 + b ≤ Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent :=
    by omega
  nlinarith [Nat.mul_le_mul_left (vertexConnectivity G) h']

end WOW199
