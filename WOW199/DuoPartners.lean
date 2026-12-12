/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.DuoLengths

/-!
# Simultaneous contacts of possible first vertices

Fix the last vertex of the shorter path. Its contacts are far from
the contacts of every possible first vertex. A cut at the latter set
recovers the cost of the internal degree of the fixed endpoint.
-/

@[expose] public section
namespace WOW199.OptimalDuo
open SimpleGraph Finset ExteriorPath
open scoped Classical

variable {α : Type*} [DecidableEq α] {G : SimpleGraph α} {P Q : List α}

noncomputable def firsts (G : SimpleGraph α) (Q : List α) (x : α) : Finset α :=
  Q.toFinset.filter fun v => ∃ (R : List α) (h : R ≠ []), R.Perm Q ∧ R.IsChain G.Adj ∧
    R.head h = v ∧ R.getLast h = x

lemma firsts_start (s : OptimalDuo G P Q) {x v : α} (hv : v ∈ firsts G Q x) :
    CycleSplice.starts G Q.toFinset v := by
  obtain ⟨_,R,h,hp,hc,rfl,_⟩ := mem_filter.mp hv
  exact ⟨R,h,hp.nodup_iff.mpr s.swap.simple,hc,
    fun _ => hp.mem_iff.trans List.mem_toFinset.symm,rfl⟩

/-- The predecessor of each neighbor of the first vertex can become first
without moving the last vertex. -/
theorem firsts_card (s : OptimalDuo G P Q) (hq : Q ≠ []) :
    (hits G Q (Q.head hq)).card ≤ (firsts G Q (Q.getLast hq)).card := by
  let U := hits G Q (Q.head hq)
  have hp (i) (hi : i ∈ U) : 0 < i := by
    by_contra! h
    obtain rfl : i = 0 := by omega
    exact (hit.mp hi).choose_spec.ne (List.head_eq_getElem hq)
  have hb (i) (hi : i ∈ U) : i-1 < Q.length := by have := (hit.mp hi).choose; omega
  let f (i : ℕ) := if h : i ∈ U then Q[i-1]'(hb i h) else Q.head hq
  apply card_le_card_of_injOn f
  · intro i hi
    change i ∈ U at hi
    have hpos := hp i hi
    obtain ⟨hlt,e⟩ := hit.mp hi
    let L := Q.take i
    let R := Q.drop i
    have hl : L ≠ [] := by simp [L,List.ne_nil_iff_length_pos]; omega
    have hr : R ≠ [] := by simp [R]; omega
    have h : L.reverse ++ R ≠ [] := List.append_ne_nil_of_right_ne_nil _ hr
    have he : L ++ R = Q := List.take_append_drop _ _
    rw [show f i = Q[i-1] from dite_eq_left hi]
    refine mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem _),_,h,
      ((List.reverse_perm L).append_right R).trans (by rw [he]),?_,?_,?_⟩
    · apply MinimumCut.append_chain (List.isChain_reverse.mpr
        ((s.second.take _).imp fun _ _ e => e.symm)) (s.second.drop _)
      intro _ _
      rw [List.getLast_reverse,List.head_take,List.head_drop]
      simpa [List.head_eq_getElem] using e
    · rw [List.head_append_of_ne_nil (by simpa using hl),List.head_reverse]
      unfold L
      rw [List.getLast_take,List.getElem?_eq_getElem (hb i hi)]
      rfl
    · rw [List.getLast_append_of_ne_nil _ hr,
        ← List.getLast_append_of_ne_nil (List.append_ne_nil_of_right_ne_nil L hr) hr]
      simp [L,R]
  · intro i hi j hj he
    change i ∈ U at hi
    change j ∈ U at hj
    simp only [f,dite_eq_left hi,dite_eq_left hj] at he
    have := s.swap.simple.getElem_inj_iff.mp he
    have := hp i hi
    have := hp j hj
    omega

theorem firsts_spacing (s : OptimalDuo G P Q) (hq : Q ≠ [])
    (hr : 2 * Q.length ≤ P.length) :
    let x := Q.getLast hq
    let U := positions G P (firsts G Q x)
    let V := hits G P x
    DuoSpacing.Ordered U V Q.length P.length ∧
    DuoSpacing.Ordered V U Q.length P.length ∧
    (∀ i ∈ U ∪ V, i+1 ∉ U ∪ V) := by
  intro x U V
  have hf (v : α) (hv : v ∈ firsts G Q x) := s.firsts_start hv
  have hb (i) (hi : i ∈ U) : Q.length ≤ i ∧ i+Q.length < P.length := by
    obtain ⟨hi,u,hu,e⟩ := position.mp hi
    exact s.margins_of_starts (hf u hu) i hi e
  have hv := (s.spacing hq hr).right
  have hx (i) (hi : i ∈ U) (j) (hj : j ∈ V) :
      (i < j → i + Q.length < j) ∧ (j < i → j + Q.length < i) := by
    obtain ⟨hi,u,hu,e⟩ := position.mp hi
    obtain ⟨_,R,h,hp,hc,rfl,hx⟩ := mem_filter.mp hu
    obtain ⟨hj,f⟩ := hit.mp hj
    change G.Adj x P[j] at f
    rw [← hx] at f
    have t := s.replace hc hp
    constructor
    · intro h'
      rw [← hp.length_eq]
      exact t.gap h i j hi hj h' e f
    · intro h'
      have hh := t.reverse.gap (by simpa using h) j i hj hi h'
      rw [List.head_reverse,List.getLast_reverse,List.length_reverse,hp.length_eq] at hh
      exact hh f e
  have hpos := List.length_pos_of_ne_nil hq
  refine ⟨⟨hpos,hr,hb,hv,fun i hi j hj => (hx i hi j hj).1⟩,
    ⟨hpos,hr,hv,hb,fun i hi j hj => (hx j hj i hi).2⟩,?_⟩
  intro i hi hj
  rcases mem_union.mp hi with h|h <;> rcases mem_union.mp hj with h'|h'
  · exact s.start_gap hf i h (position.mpr (by
      obtain ⟨hi,u,hu,e⟩ := position.mp h'
      exact ⟨hi,u,CycleSplice.mem (hf u hu),e⟩))
  · have := (hx i h _ h').1 (by omega)
    omega
  · have := (hx _ h' i h).2 (by omega)
    omega
  · exact s.no_consecutive hq hr i (mem_union_right _ h) (mem_union_right _ h')

variable [Fintype α] [Nontrivial α]

private lemma oriented (s : OptimalDuo G P Q) (hq : Q ≠ [])
    (hd : (hits G Q (Q.getLast hq)).card ≤ (hits G Q (Q.head hq)).card) :
    (2*vertexConnectivity G ≤ Q.length ∨ 2*Q.length < P.length) ∧
    (3 ≤ Q.length → 2*Q.length ≤ P.length →
      4*vertexConnectivity G + min Q.length 5 ≤ P.length+6) := by
  let x := Q.getLast hq
  let F := firsts G Q x
  let U := positions G P F
  let V := hits G P x
  have hfirst : Q.head hq ∈ F := mem_filter.mpr ⟨List.mem_toFinset.mpr (List.head_mem hq),
    Q,hq,List.Perm.refl _,s.second,rfl,rfl⟩
  have hu : hits G P (Q.head hq) ⊆ U := by
    intro i hi
    obtain ⟨hi,e⟩ := hit.mp hi
    exact position.mpr ⟨hi,_,hfirst,e⟩
  have he := card_le_card hu
  have hda := s.degree (Q.head hq)
  have hdb := s.degree (Q.getLast hq)
  have hsize : 2 * vertexConnectivity G ≤ U.card+V.card+Q.length := by
    have hk := s.start_cut hq ⟨_,hfirst⟩ (fun _ h => s.firsts_start h)
    have := s.firsts_card hq
    unfold U V F x at *
    omega
  constructor
  · by_cases hp : 2*Q.length < P.length
    · exact Or.inr hp
    have hU : U = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi => by
      obtain ⟨hi,u,hu,e⟩ := position.mp hi
      have := s.margins_of_starts (s.firsts_start hu) i hi e
      omega
    have hV : V = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi => by
      obtain ⟨hi,e⟩ := hit.mp hi
      have := s.reverse.margin (by simpa using hq) i hi (by rw [List.head_reverse]; exact e)
      rw [List.length_reverse] at this
      omega
    simp only [hU,hV,card_empty,zero_add] at hsize
    exact Or.inl hsize
  intro hm hr
  obtain ⟨hs,hs',h⟩ := s.firsts_spacing hq hr
  by_cases h2 : 2 ≤ U.card ∧ 2 ≤ V.card
  · have ht := hs.blocks hs' h2.1 h2.2 h hm
    change 2*(U.card+V.card)+3*Q.length ≤ P.length+6 at ht
    omega
  have hl : vertexConnectivity G ≤ Q.length := by
    have := s.inside (List.head_mem hq)
    have := s.inside (List.getLast_mem hq)
    unfold V x at *
    omega
  by_cases hf : ∀ v ∈ Q.toFinset, CycleSplice.starts G Q.toFinset v
  · have := (s.flexible_contacts hq hr hf).2
    omega
  have hi := s.inside_sum hq hf
  have h3 : 2*U.card+2*Q.length ≤ P.length+1 :=
    spaced_pairs hr hs.left (fun i h' h'' => h i (mem_union_left _ h') (mem_union_left _ h''))
  have h4 : 2*V.card+2*Q.length ≤ P.length+1 :=
    spaced_pairs hr hs.right (fun i h' h'' => h i (mem_union_right _ h') (mem_union_right _ h''))
  unfold V x at *
  omega

/-- The short member either has at least twice the connectivity
in vertices or occupies strictly less than one third of the graph. -/
theorem cover_bounds (s : OptimalDuo G P Q) (hq : Q ≠ []) :
    (2*vertexConnectivity G ≤ Q.length ∨ 2*Q.length < P.length) ∧
    (3 ≤ Q.length → 2*Q.length ≤ P.length →
      4*vertexConnectivity G + min Q.length 5 ≤ P.length+6) := by
  rcases le_total (hits G Q (Q.getLast hq)).card (hits G Q (Q.head hq)).card with h|h
  · exact s.oriented hq h
  have ht := s.reverse.oriented (by simpa using hq)
  rw [List.getLast_reverse,List.head_reverse,List.length_reverse,
    hit_count s.reverse.swap.simple,hit_count s.reverse.swap.simple,List.toFinset_reverse] at ht
  rw [hit_count s.swap.simple,hit_count s.swap.simple] at h
  exact ht h

/-- No initial size comparison between the two paths is needed. -/
theorem four_k (s : OptimalDuo G P Q) (hm : 3 ≤ Q.length) :
    4 * vertexConnectivity G ≤ Fintype.card α := by
  obtain ⟨hh,ht⟩ := s.cover_bounds (List.ne_nil_of_length_pos (by omega))
  have := s.short _ _ s.swap
  have := s.order
  rcases hh with h|h
  · omega
  have := ht hm h.le
  omega

theorem short_of_small (s : OptimalDuo G P Q) (hk : 4 ≤ vertexConnectivity G)
    (hn : Fintype.card α ≤ 3 * vertexConnectivity G + 3) : Q.length ≤ 1 := by
  by_contra! h
  by_cases hm : 3 ≤ Q.length
  · have := s.four_k hm
    omega
  have ht := (s.cover_bounds (List.ne_nil_of_length_pos (by omega))).1
  have := s.length_two (by omega) (by omega) (by omega)
  have := s.order
  omega

end WOW199.OptimalDuo
