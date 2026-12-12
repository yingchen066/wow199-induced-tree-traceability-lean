/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.DuoSpacing
public import WOW199.JoinBound

/-!
# Neighbor counts for a minimum second path

The contacts on the long path satisfy the two spacing bounds. On the
short path, if the internal endpoint degrees sum to its order or more,
a rotation closes the path and allows every start.
-/

@[expose] public section
namespace WOW199.OptimalDuo
open SimpleGraph Finset
open scoped Classical

variable {α : Type*} {G : SimpleGraph α} {P Q : List α} {x : α} {i : ℕ}

noncomputable def hits (G : SimpleGraph α) (P : List α) (x : α) : Finset ℕ :=
  (range P.length).filter fun i => ∃ hi : i < P.length, G.Adj x P[i]

lemma hit : i ∈ hits G P x ↔ ∃ hi : i < P.length, G.Adj x P[i] :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_range.mpr h.choose,h⟩⟩

variable [DecidableEq α]

lemma hit_count (h : P.Nodup) (G : SimpleGraph α) (x : α) :
    (hits G P x).card = (P.toFinset.filter (G.Adj x)).card := by
  apply card_bij (fun i hi => P[i]'(hit.mp hi).choose)
  · intro i hi
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem _),(hit.mp hi).choose_spec⟩
  · intro i hi j hj he
    exact h.getElem_inj_iff.mp he
  · intro v hv
    obtain ⟨hv,e⟩ := mem_filter.mp hv
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hv)
    exact ⟨i,hit.mpr ⟨hi,e⟩,rfl⟩

theorem spacing (s : OptimalDuo G P Q) (hq : Q ≠ []) (hsize : 2*Q.length ≤ P.length) :
    DuoSpacing.Ordered (hits G P (Q.head hq)) (hits G P (Q.getLast hq)) Q.length P.length := by
  refine ⟨List.length_pos_of_ne_nil hq,hsize,?_,?_,?_⟩
  · intro i hi
    obtain ⟨hi,e⟩ := hit.mp hi
    exact s.margin hq _ hi e
  · intro i hi
    obtain ⟨hi,e⟩ := hit.mp hi
    have hm := s.reverse.margin (by simpa using hq) i hi (by rw [List.head_reverse]; exact e)
    simpa using hm
  · intro i hi j hj h
    obtain ⟨hi,e⟩ := hit.mp hi
    obtain ⟨hj,f⟩ := hit.mp hj
    exact s.gap hq i j hi hj h e f

lemma inside (s : OptimalDuo G P Q) {y : α} (hy : y ∈ Q) :
    (hits G Q y).card < Q.length := by
  rw [hit_count s.swap.simple,← List.toFinset_card_of_nodup s.swap.simple]
  exact card_lt_card ⟨filter_subset _ _,fun h =>
    (mem_filter.mp (h (List.mem_toFinset.mpr hy))).2.ne rfl⟩

/-- A consecutive pair of contacts in the required order closes a cycle. -/
private lemma close (s : OptimalDuo G P Q) (hq : Q ≠ []) {i : ℕ}
    (ha : i ∈ hits G Q (Q.getLast hq)) (hb : i+1 ∈ hits G Q (Q.head hq)) :
    ∀ v ∈ Q.toFinset, CycleSplice.starts G Q.toFinset v := by
  obtain ⟨hi,ea⟩ := hit.mp ha
  obtain ⟨hj,eb⟩ := hit.mp hb
  let L := Q.take (i+1)
  let R := Q.drop (i+1)
  have hl : L ≠ [] := List.ne_nil_iff_length_pos.mpr (by simp [L];omega)
  have hr : R ≠ [] := List.ne_nil_iff_length_pos.mpr (by simp [R];omega)
  have hp : (L.reverse ++ R).Perm Q :=
    ((List.reverse_perm L).append_right R).trans (by rw [show L ++ R = Q from List.take_append_drop _ _])
  have h : L.reverse ++ R ≠ [] := List.append_ne_nil_of_right_ne_nil _ hr
  apply CycleSplice.start_any h (hp.nodup_iff.mpr s.swap.simple) _
    (fun v => hp.mem_iff.trans List.mem_toFinset.symm)
  · have hm : L.reverse ≠ [] := by simpa using hl
    rw [List.head_append_of_ne_nil hm,List.head_reverse,List.getLast_append_of_ne_nil _ hr]
    have he : L.getLast hl = Q[i] := by
      unfold L
      rw [List.getLast_take,Nat.add_sub_cancel,List.getElem?_eq_getElem hi]
      rfl
    rw [he]
    have he' : R.getLast hr = Q.getLast hq := by
      have hn : L ++ R ≠ [] := List.append_ne_nil_of_right_ne_nil _ hr
      rw [← List.getLast_append_of_ne_nil hn hr]
      simp [L,R]
    rw [he']
    exact ea.symm
  · apply MinimumCut.append_chain (List.isChain_reverse.mpr
      ((s.second.take _).imp fun _ _ e => e.symm)) (s.second.drop _)
    intro _ _
    rw [List.getLast_reverse,List.head_drop]
    simpa [List.head_eq_getElem] using eb

/-- Without the ability to start anywhere on the short path, the
internal degrees of its endpoints sum to at most its order minus one. -/
theorem inside_sum (s : OptimalDuo G P Q) (hq : Q ≠ [])
    (hn : ¬∀ v ∈ Q.toFinset, CycleSplice.starts G Q.toFinset v) :
    (hits G Q (Q.head hq)).card + (hits G Q (Q.getLast hq)).card < Q.length := by
  let U := hits G Q (Q.head hq)
  let V := hits G Q (Q.getLast hq)
  have hd : Disjoint U (V.image Nat.succ) := by
    refine disjoint_left.mpr fun i hi hh => ?_
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hh
    exact hn (s.close hq hj hi)
  have hu : U ∪ V.image Nat.succ ⊆ Ico 1 Q.length := by
    intro i hi
    rcases mem_union.mp hi with h|h
    · obtain ⟨hi,e⟩ := hit.mp h
      refine mem_Ico.mpr ⟨?_,hi⟩
      by_contra! hh
      obtain rfl : i = 0 := by omega
      exact e.ne (List.head_eq_getElem hq)
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      obtain ⟨hj,e⟩ := hit.mp hj
      refine mem_Ico.mpr ⟨by omega,?_⟩
      by_contra! hh
      apply e.ne
      rw [List.getLast_eq_getElem]
      congr 1
      omega
  have h := card_le_card hu
  rw [card_union_of_disjoint hd,card_image_of_injective _ Nat.succ_injective,Nat.card_Ico] at h
  change U.card + V.card < _
  have := List.length_pos_of_ne_nil hq
  omega

variable [Fintype α] [Nontrivial α]

lemma degree (s : OptimalDuo G P Q) (y : α) :
    vertexConnectivity G ≤ (hits G P y).card + (hits G Q y).card := by
  rw [hit_count s.simple,hit_count s.swap.simple]
  apply (IndependentClosure.min_degree G y).trans
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro v hv
  have e := (mem_filter.mp hv).2
  exact mem_union.mpr ((s.mem v).imp
    (fun h => mem_filter.mpr ⟨List.mem_toFinset.mpr h,e⟩)
    (fun h => mem_filter.mpr ⟨List.mem_toFinset.mpr h,e⟩))

end WOW199.OptimalDuo
