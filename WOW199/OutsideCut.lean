/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.OutsideCount

/-!
# Charging the shortest gaps to connectivity

From the cut consisting of all contact positions remove the two
ends of selected short gaps. Insert their unique common neighbors
in the exterior instead. A cut survives as long as some vertex
of the exterior remains.
-/

@[expose] public section
namespace WOW199.ExteriorPath
open SimpleGraph Finset
open scoped Classical

variable {α : Type*} {G : SimpleGraph α} {P : List α} {R : Finset α} {i d : ℕ}

noncomputable def positions (G : SimpleGraph α) (P : List α) (R : Finset α) : Finset ℕ :=
  (range P.length).filter (Contact G P R)

lemma position : i ∈ positions G P R ↔ Contact G P R i :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_range.mpr h.choose,h⟩⟩

variable [Fintype α] [DecidableEq α] [Nontrivial α]

/-- X lists contacts to take out of the cut, Z lists their neighbors
to insert. The entry at position zero stays on the path side. -/
theorem shift_cut (s : ExteriorPath G P R d) (hr : 2 ≤ R.card) {X : Finset ℕ} {Z : Finset α}
    (hx : X ⊆ positions G P R) (hz : ∃ u ∈ R, u ∉ Z)
    (h : ∀ i ∈ X, ∀ hi : i < P.length, ∀ u ∈ R, G.Adj u P[i] → u ∈ Z) :
    vertexConnectivity G + X.card ≤ (positions G P R).card + Z.card := by
  let U := positions G P R
  obtain ⟨a,ha,ha'⟩ := hz
  let f : ℕ → α := fun i => if hi : i < P.length then P[i] else a
  let W := (U \ X).image f
  have hp : 0 < P.length := s.longest [a] (by simp) (.singleton _)
  have hl := s.lower
  have hout : P[0] ∉ R ∪ W := by
    intro hh
    rcases mem_union.mp hh with h0|h0
    · exact s.away _ h0 (List.getElem_mem _)
    obtain ⟨i,hi,e⟩ := mem_image.mp h0
    have he := position.mp (mem_sdiff.mp hi).1
    have hm := (s.margins hr he).1
    rw [show f i = P[i]'he.choose from dite_eq_left he.choose] at e
    have := s.simple.getElem_inj_iff.mp e
    omega
  have nb (u) (hu : u ∈ R \ Z) (v) (e : G.Adj u v) : v ∈ R ∪ W := by
    obtain ⟨hur,huz⟩ := mem_sdiff.mp hu
    rcases s.closed u hur v e with hv | hv
    · exact mem_union_left _ hv
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hv
    have hu' : i ∈ U := position.mpr ⟨hi,u,hur,e⟩
    have hi' : i ∉ X := fun hh => huz (h i hh hi u hur e)
    exact mem_union_right _ (mem_image.mpr ⟨i,mem_sdiff.mpr ⟨hu',hi'⟩,dite_eq_left hi⟩)
  have hk := CycleSplice.cut ⟨a,mem_sdiff.mpr ⟨ha,ha'⟩⟩
    (sdiff_subset.trans subset_union_left) ⟨_,hout⟩ nb
  have hsub : (R ∪ W) \ (R \ Z) ⊆ Z ∪ W := by
    intro v hv
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hv
    exact mem_union.mpr ((mem_union.mp h1).imp_left fun hv' =>
      by_contra fun hvz => h2 (mem_sdiff.mpr ⟨hv',hvz⟩))
  have hle := hk.trans ((card_le_card hsub).trans (card_union_le _ _))
  have hw : W.card ≤ (U \ X).card := card_image_le
  rw [card_sdiff_of_subset hx] at hw
  have := card_le_card hx
  omega

theorem contacts (s : ExteriorPath G P R d) (hr : 2 ≤ R.card) :
    vertexConnectivity G ≤ (positions G P R).card := by
  obtain ⟨a,ha⟩ := s.nonempty
  simpa using s.shift_cut hr (empty_subset _) (Z := ∅) ⟨a,ha,notMem_empty _⟩ (by simp)

private lemma discount (s : ExteriorPath G P R d) (hr : d ≤ R.card) (f : ℕ → α)
    (hf : ∀ i ∈ positions G P R, ∃ hi : i < P.length, f i ∈ R ∧ G.Adj (f i) P[i])
    (T : Finset ℕ) (ht : ∀ i ∈ T, i ∈ positions G P R ∧ i+d ∈ positions G P R)
    (hz : ∃ u ∈ R, u ∉ T.image f) :
    vertexConnectivity G + T.card ≤ (positions G P R).card := by
  have hlower := s.lower
  have he (i) (hi : i ∈ T) : f (i+d) = f i := by
    obtain ⟨h1,h2⟩ := ht i hi
    obtain ⟨ha,hu,e⟩ := hf i h1
    obtain ⟨hb,hv,g⟩ := hf _ h2
    exact (s.unique hr ha hb hu hv e g).symm
  let X := T ∪ T.image (· + d)
  have hx : X ⊆ positions G P R := by
    intro i hi
    rcases mem_union.mp hi with h|h
    · exact (ht _ h).1
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact (ht _ hj).2
  have hn (i) (hi : i ∈ X) (hp : i < P.length)
      (u) (hu : u ∈ R) (e : G.Adj u P[i]) : u ∈ T.image f := by
    rcases mem_union.mp hi with h|h
    · obtain ⟨hb,hv,g⟩ := hf _ (ht _ h).2
      exact mem_image.mpr ⟨i,h,(he i h).symm.trans (s.unique hr hp hb hu hv e g).symm⟩
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    obtain ⟨ha,hv,g⟩ := hf _ (ht _ hj).1
    exact mem_image.mpr ⟨j,hj,s.unique hr ha hp hv hu g e⟩
  have hk := s.shift_cut (by omega) hx hz hn
  have hl : T.card + (T.image f).card ≤ X.card := OutsideCount.repeated d (by omega) T f he
  omega

/-- Splitting the labels into two proper classes avoids exhausting
the exterior. Each class has at most s-κ shortest gaps. -/
theorem short_gaps (s : ExteriorPath G P R d) (hr : d ≤ R.card) :
    let U := positions G P R
    2 * vertexConnectivity G + (U.filter fun i => i+d ∈ U).card ≤ 2 * U.card := by
  intro U
  let T := U.filter fun i => i+d ∈ U
  obtain ⟨a,ha⟩ := s.nonempty
  have hlower := s.lower
  obtain ⟨b,hb,hba⟩ := exists_mem_ne (show 1 < R.card by omega) a
  let f := fun i => if h : i ∈ U then (position.mp h).choose_spec.choose else a
  have hf : ∀ i ∈ U, ∃ hi : i < P.length, f i ∈ R ∧ G.Adj (f i) P[i] := by
    intro i hi
    unfold f
    rw [dite_eq_left hi]
    exact ⟨(position.mp hi).choose,(position.mp hi).choose_spec.choose_spec⟩
  have h1 := s.discount hr f hf (T.filter fun i => f i = a)
    (fun _ h => mem_filter.mp (mem_filter.mp h).1) ⟨b,hb,by
      intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact hba (mem_filter.mp hi).2⟩
  have h2 := s.discount hr f hf (T.filter fun i => ¬f i = a)
    (fun _ h => mem_filter.mp (mem_filter.mp h).1) ⟨a,ha,by
      intro h
      obtain ⟨i,hi,e⟩ := mem_image.mp h
      exact (mem_filter.mp hi).2 e⟩
  have he := card_filter_add_card_filter_not (s := T) (fun i => f i = a)
  change 2 * vertexConnectivity G + T.card ≤ 2 * U.card
  change vertexConnectivity G + _ ≤ U.card at h1 h2
  omega

end WOW199.ExteriorPath
