/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.RegionFill

/-!
# Vertex connectivity under replacement of a connected region

After fewer than κ deletions there is a surviving boundary vertex.
Project visits to the region onto that vertex, then attach every
remaining marker directly to it.
-/

@[expose] public section
namespace WOW199.Region
open SimpleGraph Finset
open scoped Classical

variable {α : Type*} [DecidableEq α] {G : SimpleGraph α} {C S U : Finset α}

lemma enough (s : Region G C S) (hu : ∀ v ∉ C, v ∈ U) : S.card < U.card := by
  obtain ⟨v,hv⟩ := s.outside
  refine card_lt_card ⟨fun x hx => hu x (fun h => s.off h hx),fun h => ?_⟩
  exact hv (mem_union_right _ (h (hu v (fun h' => hv (mem_union_left _ h')))))

private lemma project_edge (s : Region G C S) {b : α} (hb : b ∈ S) {u v : α}
    (e : G.Adj u v) :
    (if u ∈ C then b else u) = (if v ∈ C then b else v) ∨
    (frame G C S).Adj (if u ∈ C then b else u) (if v ∈ C then b else v) := by
  apply or_iff_not_imp_left.mpr
  split_ifs with h h' h'
  · exact fun h => (h rfl).elim
  · exact fun hn => ⟨hn,.inr (.inl ⟨hb,(mem_union.mp (s.close _ h _ e)).resolve_left h'⟩)⟩
  · exact fun hn => ⟨hn,.inr (.inl ⟨(mem_union.mp (s.close _ h' _ e.symm)).resolve_left h,hb⟩)⟩
  · exact fun hn => ⟨hn,.inl ⟨h,h',e⟩⟩

lemma connected_after (s : Region G C S) (hu : ∀ v ∉ C, v ∈ U)
    (W : Finset ↥(U : Set α)) (hsmall : W.card < S.card)
    (hc : (G.induce ((W.image Subtype.val : Finset α) : Set α)ᶜ).Connected) :
    ((reduced G C S U).induce ((W : Set ↥(U : Set α))ᶜ)).Connected := by
  let R := W.image Subtype.val
  have hle : R.card < S.card := lt_of_le_of_lt card_image_le hsmall
  obtain ⟨b,hb,hbr⟩ := not_subset.mp
    (show ¬ S ⊆ R from fun h => hle.not_ge (card_le_card h))
  have hbc : b ∉ C := fun h => s.off h hb
  let H := (reduced G C S U).induce ((W : Set ↥(U : Set α))ᶜ)
  let lift (v : α) (hv : v ∉ C) (hr : v ∉ R) : ↥((W : Set ↥(U : Set α))ᶜ) :=
    ⟨⟨v,hu v hv⟩,fun h => hr (mem_image.mpr ⟨⟨v,hu v hv⟩,h,rfl⟩)⟩
  let root := lift b hbc hbr
  let f : ↥((R : Set α)ᶜ) → ↥((W : Set ↥(U : Set α))ᶜ) :=
    fun a => if h : a.val ∈ C then root else lift _ h a.2
  have he (a : ↥((R : Set α)ᶜ)) :
      (f a).val.val = if a.val ∈ C then b else a.val := by
    unfold f
    split <;> rfl
  have step {a c : ↥((R : Set α)ᶜ)} (e : G.Adj a.val c.val) :
      H.Reachable (f a) (f c) := by
    have h := s.project_edge hb e
    rw [← he a,← he c] at h
    rcases h with h|h
    · rw [show f a = f c from Subtype.ext (Subtype.ext h)]
    · exact (show H.Adj (f a) (f c) from h).reachable
  have aux : ∀ {a c : ↥((R : Set α)ᶜ)}, (G.induce ((R : Set α)ᶜ)).Walk a c →
      H.Reachable (f a) (f c) := by
    intro a c p
    induction p with
    | nil => exact .refl _
    | cons e _ ih => exact (step e).trans ih
  have reach (v : ↥((W : Set ↥(U : Set α))ᶜ)) : H.Reachable root v := by
    by_cases hv : v.val.val ∈ C
    · exact (show H.Adj v root from (s.marker hv).mpr hb).symm.reachable
    have hv' : v.val.val ∉ R := by
      intro h
      obtain ⟨w,hw,heq⟩ := mem_image.mp h
      exact v.2 (Subtype.ext heq ▸ hw)
    obtain ⟨p⟩ := hc ⟨b,hbr⟩ ⟨v.val.val,hv'⟩
    have h := aux p
    convert h using 1
    · exact Subtype.ext (Subtype.ext (by rw [he]; simp [hbc,root,lift]))
    · exact Subtype.ext (Subtype.ext (by rw [he]; simp [hv]))
  let : Nonempty ↥((W : Set ↥(U : Set α))ᶜ) := ⟨root⟩
  exact ⟨fun a c => (reach a).symm.trans (reach c)⟩

variable [Fintype α] [Nontrivial α]

theorem connectivity (s : Region G C S) (hu : ∀ v ∉ C, v ∈ U) (hk : 1 ≤ vertexConnectivity G) :
    vertexConnectivity G ≤ vertexConnectivity (reduced G C S U) := by
  have h := s.enough hu
  have hc : Fintype.card ↥(U : Set α) = U.card := Fintype.card_coe _
  have hsize := s.boundary_size
  let : Nontrivial ↥(U : Set α) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  apply card_le_vertexConnectivity_of_forall_connected (by omega)
  intro W hw
  exact s.connected_after hu W (by omega) (connected_induce_compl_of_card_lt_vertexConnectivity
    (lt_of_le_of_lt card_image_le hw))

end WOW199.Region
