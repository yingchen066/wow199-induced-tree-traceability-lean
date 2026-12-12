/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.RegionSeparation
public import WOW199.CriticalVisits

/-!
# Induction on the independence number

A clique blow-up can increase the order but cannot increase the
independence number. Replacing a region by fewer markers than its
independence number decreases this parameter when the region is not a clique.
-/

@[expose] public section
namespace WOW199
open SimpleGraph Finset
open scoped Classical

variable {α β : Type*} [Fintype α] {G : SimpleGraph α} {H : SimpleGraph β}

/-- A map reflecting adjacency, with clique fibers, maps each independent
set injectively to an independent set. -/
theorem indepNum_projection (f : β → α)
    (h : ∀ u v, u ≠ v → f u = f v ∨ G.Adj (f u) (f v) → H.Adj u v) :
    H.indepNum ≤ G.indepNum := by
  obtain ⟨I,hi,he⟩ := H.exists_isNIndepSet_indepNum
  have hinj : Set.InjOn f I :=
    fun _ hu _ hv eq => by_contra fun ne => hi hu hv ne (h _ _ ne (.inl eq))
  have ha : G.IsIndepSet (↑(I.image f) : Set α) := by
    intro u hu v hv ne e
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
    have hn : a ≠ b := fun e => ne (congrArg f e)
    exact hi ha hb hn (h _ _ hn (.inr e))
  rw [← he,← card_image_of_injOn hinj]
  exact ha.card_le_indepNum

theorem indepNum_cliqueBlowup_le {K : SimpleGraph α} (h : G ≤ K) (w : α → ℕ) :
    (cliqueBlowup K w).indepNum ≤ G.indepNum :=
  indepNum_projection Sigma.fst fun _ _ ne hab => ⟨ne,hab.imp_right (fun e => h e)⟩

theorem indepNum_induce_le (G : SimpleGraph α) (A : Set α) [Fintype A] :
    (G.induce A).indepNum ≤ G.indepNum :=
  indepNum_projection Subtype.val fun _ _ ne h =>
    h.resolve_left fun he => ne (Subtype.ext he)

variable [DecidableEq α] {C S U : Finset α}

namespace Region

omit [Fintype α] in
private lemma maximum_inside (G : SimpleGraph α) (C : Finset α) :
    ∃ I ⊆ C, G.IsIndepSet (I : Set α) ∧ I.card = (G.induce (C : Set α)).indepNum := by
  obtain ⟨A,ha,he⟩ := (G.induce (C : Set α)).exists_isNIndepSet_indepNum
  refine ⟨A.image Subtype.val,?_,?_,(card_image_of_injective _ Subtype.val_injective).trans he⟩
  · intro v hv
    obtain ⟨x,_,rfl⟩ := mem_image.mp hv
    exact x.2
  · intro u hu v hv hn e
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    exact ha hx hy (fun h => hn (congrArg Subtype.val h)) e

theorem add_far (s : Region G C S) {A : Finset α}
    (ha : G.IsIndepSet (A : Set α)) (hf : ∀ x ∈ A, x ∉ C ∪ S) :
    A.card + (G.induce (C : Set α)).indepNum ≤ G.indepNum := by
  obtain ⟨I,hI,hi,he⟩ := maximum_inside G C
  have hd : Disjoint A I :=
    disjoint_left.mpr fun _ hx hy => hf _ hx (mem_union_left _ (hI hy))
  have sep (x) (hx : x ∈ I) (y) (hy : y ∈ A) (e : G.Adj x y) : False :=
    hf y hy (s.close _ (hI hx) _ e)
  have hind : G.IsIndepSet (↑(A ∪ I) : Set α) := by
    intro x hx y hy hn e
    rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
    · exact ha hx hy hn e
    · exact sep _ hy _ hx e.symm
    · exact sep _ hx _ hy e
    · exact hi hx hy hn e
  rw [← he,← card_union_of_disjoint hd]
  exact hind.card_le_indepNum

theorem indep_lt (s : Region G C S) :
    (G.induce (C : Set α)).indepNum < G.indepNum := by
  obtain ⟨x,hx⟩ := s.outside
  have h := s.add_far (A := {x})
    (by intro u hu v hv hn; exact (hn ((mem_singleton.mp hu).trans (mem_singleton.mp hv).symm)).elim)
    (by intro v hv; exact mem_singleton.mp hv ▸ hx)
  rw [card_singleton] at h
  omega

omit [Fintype α] in
private lemma few_near (s : Region G C S) {I : Finset α} (hi : I ⊆ U)
    (h : (frame G C S).IsIndepSet (I : Set α)) :
    (I ∩ (C ∪ S)).card ≤ max 1 (U ∩ C).card := by
  by_cases he : ∃ x ∈ I, x ∈ S
  · obtain ⟨x,hx,hxs⟩ := he
    have hs : I ∩ (C ∪ S) ⊆ {x} := by
      intro y hy
      obtain ⟨h1,h2⟩ := mem_inter.mp hy
      apply mem_singleton.mpr
      by_contra hn
      apply h h1 hx hn
      rcases mem_union.mp h2 with hc|hs
      · exact (s.marker hc).mpr hxs
      · exact ⟨hn,.inr (.inl ⟨hs,hxs⟩)⟩
    exact (card_le_card hs).trans ((card_singleton x).trans_le (le_max_left ..))
  · refine le_trans (card_le_card ?_) (le_max_right 1 (U ∩ C).card)
    intro x hx
    obtain ⟨h1,h2⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨hi h1,(mem_union.mp h2).resolve_right fun hh => he ⟨x,h1,hh⟩⟩

theorem indep_bound (s : Region G C S) (U : Finset α) :
    (reduced G C S U).indepNum + (G.induce (C : Set α)).indepNum ≤
      G.indepNum + max 1 (U ∩ C).card := by
  obtain ⟨I,hI,hi,he⟩ := maximum_inside (frame G C S) U
  have hfar : G.IsIndepSet (↑(I \ (C ∪ S)) : Set α) := by
    intro x hx y hy hn e
    obtain ⟨hx,ho⟩ := mem_sdiff.mp hx
    obtain ⟨hy,hp⟩ := mem_sdiff.mp hy
    exact hi hx hy hn ⟨hn,.inl ⟨fun h => ho (mem_union_left _ h),
      fun h => hp (mem_union_left _ h),e⟩⟩
  have := s.add_far hfar (fun _ h => (mem_sdiff.mp h).2)
  have := s.few_near hI hi
  have := card_sdiff_add_card_inter I (C ∪ S)
  unfold reduced
  omega

end Region

end WOW199
