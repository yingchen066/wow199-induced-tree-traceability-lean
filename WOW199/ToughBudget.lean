/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.FactorCut
public import WOW199.Expansion

/-!
# The grouped component inequality for 1-tough graphs

For a connected group of deleted vertices the charge is half the total
number of incidences with components, rounded down. The bound is on
the number of components itself, including at equality.
-/

@[expose] public section

namespace WOW199
open SimpleGraph Finset
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Restoring W can merge only the components adjacent to W. -/
theorem restore_component_loss (G : SimpleGraph α) (S W : Finset α) (hw : W ⊆ S) :
    open scoped Classical in
    Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent + 1 ≤
      Nat.card (G.induce (((S \ W : Finset α) : Set α)ᶜ)).ConnectedComponent +
        max 1 (W.biUnion (compNbhd G S)).card := by
  classical
  by_cases h : W = ∅
  · subst W; rw [sdiff_empty]; simp
  let R := S \ W
  let H := G.induce ((S : Set α)ᶜ)
  let J := G.induce ((R : Set α)ᶜ)
  let : Finite H.ConnectedComponent := Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let : Finite J.ConnectedComponent := Finite.of_surjective J.connectedComponentMk Quot.exists_rep
  let : Fintype J.ConnectedComponent := Fintype.ofFinite _
  let B := W.biUnion (compNbhd G S)
  let U := univ \ B
  let label : ↥((R : Set α)ᶜ) → Option ↥U := fun v =>
    if hs : v.1 ∈ S then none else
    if hu : H.connectedComponentMk ⟨v.1,hs⟩ ∈ U then some ⟨_,hu⟩ else none
  have hedge (v w : ↥((R : Set α)ᶜ)) (hvw : J.Adj v w)
      (hv : v.1 ∈ S) (hw' : w.1 ∉ S) : label v = label w := by
    have hvw' : v.1 ∈ W := by
      by_contra hn
      exact v.2 (mem_sdiff.mpr ⟨hv,hn⟩)
    have hu : H.connectedComponentMk ⟨w.1,hw'⟩ ∉ U := fun hmem =>
      (mem_sdiff.mp hmem).2 (mem_biUnion.mpr ⟨v.1,hvw',
        mem_compNbhd.mpr ⟨⟨w.1,hw'⟩,rfl,hvw⟩⟩)
    simp [label,hv,hw',hu]
  have heq (v w : ↥((R : Set α)ᶜ)) (hvw : J.Adj v w) : label v = label w := by
    by_cases hv : v.1 ∈ S
    · by_cases ht : w.1 ∈ S
      · simp [label,hv,ht]
      · exact hedge _ _ hvw hv ht
    · by_cases ht : w.1 ∈ S
      · exact (hedge _ _ hvw.symm ht hv).symm
      · have he := ConnectedComponent.sound
          (show H.Adj ⟨v.1,hv⟩ ⟨w.1,ht⟩ from hvw).reachable
        simp only [label,hv,ht,↓reduceDIte,he]
  have hwalk : ∀ {v w}, J.Walk v w → label v = label w := by
    intro v w p
    induction p with
    | nil => rfl
    | cons h _ ih => exact (heq _ _ h).trans ih
  let g : J.ConnectedComponent → Option ↥U :=
    ConnectedComponent.lift label (fun _ _ p _ => hwalk p)
  have hsur : Function.Surjective g := by
    intro c
    cases c with
    | none =>
      obtain ⟨v,hv⟩ := nonempty_iff_ne_empty.mpr h
      have ht : v ∉ R := fun hr => (mem_sdiff.mp hr).2 hv
      exact ⟨J.connectedComponentMk ⟨v,ht⟩,by simp [g,label,hw hv]⟩
    | some c =>
      obtain ⟨c,hc⟩ := c
      obtain ⟨v,rfl⟩ := Quot.exists_rep c
      have ht : v.1 ∉ R := fun hr => v.2 (mem_sdiff.mp hr).1
      refine ⟨J.connectedComponentMk ⟨v.1,ht⟩,?_⟩
      have hv : v.1 ∉ S := v.2
      change label _ = _
      simp only [label,hv,↓reduceDIte]
      exact dite_eq_left hc
  have hl := Fintype.card_le_of_surjective _ hsur
  rw [Fintype.card_option,Fintype.card_coe] at hl
  have hc : U.card + B.card = Fintype.card H.ConnectedComponent := by
    rw [show U = _ from rfl,card_sdiff_add_card_eq_card (subset_univ _),card_univ]
  change Nat.card H.ConnectedComponent + 1 ≤ Nat.card J.ConnectedComponent + max 1 B.card
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  omega

variable [Nontrivial α]

private lemma tough_sparse_cut (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hk : 4 ≤ vertexConnectivity G)
    (ht : ∀ R : Finset α, R.Nonempty →
      Nat.card (G.induce ((R : Set α)ᶜ)).ConnectedComponent ≤ R.card)
    (S W : Finset α) (hw : W ⊆ S) (b : ℕ)
    (hd : (∑ w ∈ W, (compNbhd G S w).card) ≤ 3*b)
    (h0 : b = 0 → W = ∅)
    (hcon : b = 1 → (G.induce (W : Set α)).Connected) :
    Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent ≤ max 1 ((S \ W).card + b) := by
  classical
  let H := G.induce ((S : Set α)ᶜ)
  let : Finite H.ConnectedComponent := Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let M := compNbhd G S
  let B := W.biUnion M
  let d (c : H.ConnectedComponent) := (W.filter fun v => c ∈ M v).card
  have hd' : (∑ c, d c) ≤ 3*b := by
    have he : (∑ c, d c) = ∑ w ∈ W, (M w).card := by
      simp only [d,card_filter]
      rw [sum_comm]
      simp
    exact he.trans_le hd
  have ht' (R : Finset α) :
      Nat.card (G.induce ((R : Set α)ᶜ)).ConnectedComponent ≤ max 1 R.card := by
    by_cases hne : R.Nonempty
    · exact (ht R hne).trans (le_max_right _ _)
    · rw [not_nonempty_iff_eq_empty.mp hne]
      simpa using (universal_toughness G hconn hκ ∅).1
  change Nat.card H.ConnectedComponent ≤ _
  by_contra! h
  have hsep : 2 ≤ Nat.card H.ConnectedComponent := by omega
  have hb : 1 ≤ b := by
    by_contra! hb
    have he := h0 (by omega)
    rw [he,sdiff_empty] at h
    have hu : Nat.card H.ConnectedComponent ≤ max 1 S.card := ht' S
    omega
  have hB : 3 ≤ B.card := by
    have hl := restore_component_loss G S W hw
    have hle := ht' (S \ W)
    change Nat.card H.ConnectedComponent + 1 ≤ _ + max 1 B.card at hl
    by_contra! hn
    have hb1 : b = 1 := by omega
    have he : (S \ W).card = 0 := by omega
    have heq := Subset.antisymm (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp he)) hw
    obtain ⟨c⟩ := Fintype.card_pos_iff.mp (by rw [← Nat.card_eq_fintype_card]; omega :
      0 < Fintype.card H.ConnectedComponent)
    have hc : vertexConnectivity G ≤ d c := by
      apply (cgc_kappa_le_comp_deg G S hsep c).trans
      apply card_le_card
      exact fun v hv => mem_filter.mpr ⟨heq ▸ (mem_filter.mp hv).1,mem_compNbhd.mpr (mem_filter.mp hv).2⟩
    have hu := (single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (mem_univ c)).trans hd'
    omega
  have hsmall : ∃ c, 1 ≤ d c ∧ d c ≤ b := by
    by_contra! hn
    have hl : ∀ c ∈ B, b+1 ≤ d c := by
      intro c hc
      obtain ⟨v,hv,hcv⟩ := mem_biUnion.mp hc
      exact hn c (card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,hcv⟩⟩)
    have hh := (sum_le_sum hl).trans ((sum_le_sum_of_subset (subset_univ _)).trans hd')
    rw [sum_const,smul_eq_mul] at hh
    nlinarith only [hB,hh,Nat.mul_le_mul_right (b+1) hB]
  have hthin (he : b = 1) (w : α) (hw' : w ∈ W) : (M w).card ≤ 1 := by
    by_contra! hge
    have hl : ((W.erase w).biUnion M).card ≤ 1 := by
      apply card_biUnion_le.trans
      change (∑ v ∈ W, (M v).card) ≤ _ at hd
      rw [← add_sum_erase _ _ hw'] at hd
      omega
    have hrl := restore_component_loss G S (W.erase w) ((erase_subset _ _).trans hw)
    have heq : S \ W.erase w = insert w (S \ W) := by
      have hws := hw hw'
      ext v
      simp only [mem_insert,mem_sdiff,mem_erase]
      grind
    rw [heq] at hrl
    have hr := ht (insert w (S \ W)) (insert_nonempty _ _)
    have hc := card_insert_le w (S \ W)
    change Nat.card H.ConnectedComponent + 1 ≤ _ + max 1 ((W.erase w).biUnion M).card at hrl
    omega
  have hu : Nat.card H.ConnectedComponent ≤ (S \ W).card + b :=
    factor_cut_bound G hconn hκ hk S W hw b hb hd hsmall (fun _ => hB) hcon hthin
  omega

/-- For κ ≥ 4, the 1-tough version of the grouped bound has no additive loss
when the deletion leaves at least two components. Use the components of
G[U] as groups. In Tutte's 2-factor criterion one can replace the incidence
count by the larger number of edges from the corresponding group to V ∖ S. -/
theorem one_tough_grouped_component_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hk : 4 ≤ vertexConnectivity G)
    (ht : ∀ R : Finset α, R.Nonempty →
      Nat.card (G.induce ((R : Set α)ᶜ)).ConnectedComponent ≤ R.card)
    (S U : Finset α) (hu : U ⊆ S) (f : α → ι)
    (hf : ∀ u ∈ U, ∀ v ∈ U, G.Adj u v → f u = f v)
    (hc : ∀ i, (U.filter fun v => f v = i).Nonempty →
      (G.induce ((U.filter fun v => f v = i) : Set α)).Connected) :
    Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent ≤
      max 1 ((S \ U).card + ∑ i, (∑ v ∈ U with f v = i, (compNbhd G S v).card) / 2) := by
  obtain ⟨R,W,hwr,hRW,hcard,hsum,h0,h1⟩ := restore_sparse_groups G S U hu f hf
  have hb := tough_sparse_cut G hconn hκ hk ht R W hwr _ hsum h0 (fun h => by
    obtain ⟨i,he,hne⟩ := h1 h
    rw [he] at hne ⊢
    exact hc i hne)
  rw [hRW] at hb
  exact hcard.trans hb

end WOW199
