/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.ExitDegree

/-!
# Enlarging an equality cut by one vertex

When deleting z creates exactly one extra component, the new row z
touches at most two components. The resulting large deficit in its
degree rules out a non-clique component for cuts of size below 2κ−2.
-/

@[expose] public section

namespace WOW199
open Finset SimpleGraph
open scoped Classical

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

omit [Nontrivial α] in
/-- Restoring one vertex merges all the components it touches. -/
theorem restore_single_bound (G : SimpleGraph α) (S : Finset α) {z : α} (hz : z ∉ S) :
    let T := insert z S
    Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent + (compNbhd G T z).card ≤
      Nat.card (G.induce ((T : Set α)ᶜ)).ConnectedComponent + 1 := by
  intro T
  let H := G.induce ((T : Set α)ᶜ)
  let J := G.induce ((S : Set α)ᶜ)
  let : Finite H.ConnectedComponent := Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let : Finite J.ConnectedComponent := Finite.of_surjective J.connectedComponentMk Quot.exists_rep
  let : Fintype J.ConnectedComponent := Fintype.ofFinite _
  let φ : H →g J := ⟨fun x => ⟨x.1,fun h => x.2 (mem_insert_of_mem h)⟩,fun h => h⟩
  let C := J.connectedComponentMk ⟨z,hz⟩
  let U := univ \ compNbhd G T z
  have hsub : univ ⊆ insert C (U.image (ConnectedComponent.map φ)) := by
    intro c _
    by_cases he : c = C
    · exact mem_insert.mpr (.inl he)
    obtain ⟨w,hw⟩ := Quot.exists_rep c
    change J.connectedComponentMk w = c at hw
    have hwz : w.val ≠ z := by
      intro h
      exact he (hw.symm.trans (congrArg J.connectedComponentMk (Subtype.ext h)))
    have hwt : w.val ∉ T := fun h => (mem_insert.mp h).elim hwz w.2
    let v : ↥((T : Set α)ᶜ) := ⟨w.val,hwt⟩
    refine mem_insert_of_mem (mem_image.mpr ⟨H.connectedComponentMk v,
      mem_sdiff.mpr ⟨mem_univ _,?_⟩,hw⟩)
    intro hm
    obtain ⟨u,hu,ha⟩ := mem_compNbhd.mp hm
    have hu' : J.connectedComponentMk (φ u) = J.connectedComponentMk w :=
      congrArg (ConnectedComponent.map φ) hu
    have hadj : J.Adj ⟨z,hz⟩ (φ u) := ha
    exact he (hw.symm.trans (hu'.symm.trans (ConnectedComponent.sound hadj.reachable).symm))
  have h := (card_le_card hsub).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right card_image_le 1))
  rw [card_univ,← Nat.card_eq_fintype_card] at h
  change Nat.card J.ConnectedComponent + _ ≤ Nat.card H.ConnectedComponent + 1
  have he : U.card + (compNbhd G T z).card = Nat.card H.ConnectedComponent := by
    unfold U
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Nat.card_eq_fintype_card,
      Nat.sub_add_cancel (card_le_univ _)]
  omega

/-- A row of degree at most two and a non-clique column would together
use at least 2κ−2 units of the total row deficit. -/
theorem equality_low_row_cliques (G : SimpleGraph α)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (S : Finset α) (hs : 2 ≤ S.card)
    (he : Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent = S.card)
    (hn : S.card+2 < 2*vertexConnectivity G)
    {z : α} (hz : z ∈ S) (hd : (compNbhd G S z).card ≤ 2) :
    ∀ c, G.IsClique (cutPart G S c : Set α) := by
  intro c
  by_contra hnc
  let H := G.induce ((S : Set α)ᶜ)
  let : Finite H.ConnectedComponent := Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let k := vertexConnectivity G
  let M := fun x : ↥S => compNbhd G S x.1
  let a : ↥S := ⟨z,hz⟩
  have hcol : ∀ d, k ≤ (univ.filter fun x => d ∈ M x).card :=
    tight_column_degree G S (by omega)
  have h₁ : k*S.card ≤ ∑ x, (M x).card := by
    rw [TightCut.total]
    have h := sum_le_sum (s := univ) fun d _ => hcol d
    rw [sum_const,smul_eq_mul,card_univ,← Nat.card_eq_fintype_card,he,mul_comm] at h
    exact h
  have hrow : ∀ x : ↥S, (M x).card + (if c ∈ M x then 1 else 0) +
      (if x = a then k-2 else 0) ≤ k+1 := by
    intro x
    by_cases hx : x = a
    · subst x
      have ha : (M a).card ≤ 2 := hd
      have hk : 2 ≤ k := by unfold k; omega
      split <;> simp only [ite_true] <;> omega
    rw [ite_eq_right hx,add_zero]
    let NC := (M x).filter fun d =>
      ¬ G.IsClique {v : α | ∃ hv : v ∉ S, H.connectedComponentMk ⟨v,hv⟩ = d}
    have hh : (M x).card + NC.card ≤ k+1 := nonClique_component_nbhd_bound G hκ S x.1 x.2
    split
    · rename_i hc
      have hc' : c ∈ NC := mem_filter.mpr ⟨hc,fun h => hnc fun _ hu _ hv hne =>
        h (mem_cutPart.mp hu) (mem_cutPart.mp hv) hne⟩
      have := card_pos.mpr (show NC.Nonempty from ⟨c,hc'⟩)
      omega
    · omega
  have h₂ := sum_le_sum (s := univ) fun x _ => hrow x
  rw [sum_add_distrib,sum_add_distrib,sum_boole,sum_const,smul_eq_mul,card_univ,
    Fintype.card_coe] at h₂
  have hz' : ∑ x : ↥S, (if x = a then k-2 else 0) = k-2 := by simp
  rw [hz',mul_add,mul_one,mul_comm] at h₂
  simp only [Nat.cast_id] at h₂
  have := hcol c
  change S.card+2 < 2*k at hn
  omega

end WOW199
