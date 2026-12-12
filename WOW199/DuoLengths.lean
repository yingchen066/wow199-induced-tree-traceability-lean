/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.DuoBlocks
public import WOW199.DuoOrder
public import WOW199.OutsideOrder

/-!
# The longer path in an optimal two-path cover

When the shorter path has at least two vertices, a long gap between
different contacts combines with insertion of a prefix of the short path.
-/

@[expose] public section
namespace WOW199.OptimalDuo
open SimpleGraph Finset
open scoped Classical

variable {α : Type*} [DecidableEq α] {G : SimpleGraph α} {P Q : List α}

/-- A contact to the first vertex excludes the next position for
every vertex. Insert the prefix ending there, keeping the suffix. -/
theorem insert_prefix (s : OptimalDuo G P Q) (hq : Q ≠ []) (i : ℕ)
    (hi : i ∈ hits G P (Q.head hq)) {v : α} (hv : v ∈ Q) : i+1 ∉ hits G P v := by
  intro hj
  obtain ⟨h1,e⟩ := hit.mp hi
  obtain ⟨h2,f⟩ := hit.mp hj
  obtain ⟨L,R,he⟩ := List.append_of_mem hv
  have heq : Q = (L++[v]) ++ R := by simpa using he
  clear he
  subst Q
  rw [List.head_append_of_ne_nil (show L++[v] ≠ [] by simp)] at e
  have h : PathDuo G ((P.take (i+1) ++ (L++[v])) ++ P.drop (i+1)) R := by
    refine ⟨?_,s.second.right_of_append,fun a => ?_⟩
    · refine MinimumCut.append_chain
        (MinimumCut.append_chain (s.first.take _) s.second.left_of_append ?_)
        (s.first.drop _) ?_
      · intro hL _
        rw [List.getLast_take,Nat.add_sub_cancel,List.getElem?_eq_getElem h1]
        exact e.symm
      · intro _ _
        rw [List.getLast_append_of_ne_nil _ (by simp),List.getLast_append_singleton,
          List.head_drop]
        exact f
    · have ha := s.cover a
      have hh := congrArg (List.count a) (List.take_append_drop (i+1) P)
      simp only [List.count_append] at hh ha ⊢
      omega
  have := s.short _ _ h
  simp at this
  omega

lemma single (s : OptimalDuo G P Q) (hq : Q ≠ []) (i : ℕ)
    (hi : i ∈ hits G P (Q.head hq)) : i+1 ∉ hits G P (Q.head hq) :=
  s.insert_prefix hq i hi (List.head_mem hq)

theorem no_consecutive (s : OptimalDuo G P Q) (hq : Q ≠ [])
    (hr : 2 * Q.length ≤ P.length) :
    let U := hits G P (Q.head hq)
    let V := hits G P (Q.getLast hq)
    ∀ i ∈ U ∪ V, i+1 ∉ U ∪ V := by
  intro U V i hi hj
  have hv := s.reverse.spacing (by simpa using hq) (by simpa using hr)
  rw [List.head_reverse,List.getLast_reverse,List.length_reverse] at hv
  have hpos := List.length_pos_of_ne_nil hq
  rcases mem_union.mp hi with h|h <;> rcases mem_union.mp hj with h'|h'
  · exact s.single hq i h h'
  · have := (s.spacing hq hr).sep i h (i+1) h' (by omega)
    omega
  · have := hv.sep i h (i+1) h' (by omega)
    omega
  · have hlast := s.reverse.single (by simpa using hq) i
    rw [List.head_reverse] at hlast
    exact hlast h h'

open ExteriorPath

lemma start_gap (s : OptimalDuo G P Q) {F : Finset α}
    (hf : ∀ v ∈ F, CycleSplice.starts G Q.toFinset v)
    (i) (hi : i ∈ positions G P F) :
    i+1 ∉ positions G P Q.toFinset := by
  intro hj
  obtain ⟨hi,u,hu,e⟩ := position.mp hi
  obtain ⟨hj,v,hv,f⟩ := position.mp hj
  obtain ⟨L,hl,hn,hc,hm,rfl⟩ := hf u hu
  have hp : L.Perm Q := by
    apply List.perm_iff_count.mpr
    intro a
    simp only [hn.count,s.swap.simple.count,hm,List.mem_toFinset]
  exact (s.replace hc hp).insert_prefix hl i (hit.mpr ⟨hi,e⟩)
    ((hm v).mpr hv) (hit.mpr ⟨hj,f⟩)

lemma spaced_pairs {A : Finset ℕ} {m n : ℕ} (hr : 2*m ≤ n)
    (hb : ∀ i ∈ A, m ≤ i ∧ i+m < n) (hn : ∀ i ∈ A, i+1 ∉ A) :
    2*A.card + 2*m ≤ n+1 := by
  have h := OutsideCount.pack (U := A) (fun _ => 2) (show m ≤ n+1-m by omega)
    (fun i hi => by have := hb i hi; omega)
    (fun i hi j hj h => by
      have : i+1 ≠ j := fun h' => hn i hi (h' ▸ hj)
      omega)
  simp only [sum_const,smul_eq_mul,mul_comm A.card] at h
  omega

variable [Fintype α] [Nontrivial α]

/-- Remove the other short-path vertices together with all contacts of F. -/
theorem start_cut (s : OptimalDuo G P Q) (hq : Q ≠ [])
    {F : Finset α} (hne : F.Nonempty)
    (hf : ∀ v ∈ F, CycleSplice.starts G Q.toFinset v) :
    vertexConnectivity G + F.card ≤ (positions G P F).card + Q.length := by
  have hF : F ⊆ Q.toFinset := fun _ h => CycleSplice.mem (hf _ h)
  let A := positions G P F
  have hm := List.length_pos_of_ne_nil hq
  have hb (i) (hi : i ∈ A) : Q.length ≤ i ∧ i+Q.length < P.length := by
    obtain ⟨hi,u,hu,e⟩ := position.mp hi
    exact s.margins_of_starts (hf u hu) i hi e
  let f := fun i : ℕ => if h : i < P.length then P[i] else Q.head hq
  let W := A.image f
  have hh : 0 < P.length := hm.trans_le (s.short _ _ s.swap)
  have hout : P[0] ∉ Q.toFinset ∪ W := by
    intro h
    rcases mem_union.mp h with h|h
    · exact disjoint_left.mp s.disjoint (List.mem_toFinset.mpr (List.getElem_mem _)) h
    obtain ⟨i,hi,hf'⟩ := mem_image.mp h
    have := hb i hi
    have hlt : i < P.length := by omega
    rw [show f i = P[i] from dite_eq_left hlt] at hf'
    have := s.simple.getElem_inj_iff.mp hf'
    omega
  have nb (u) (hu : u ∈ F) (v) (e : G.Adj u v) : v ∈ Q.toFinset ∪ W := by
    rcases s.mem v with h|h
    · obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp h
      exact mem_union_right _ (mem_image.mpr
        ⟨i,position.mpr ⟨hi,u,hu,e⟩,dite_eq_left hi⟩)
    · exact mem_union_left _ (List.mem_toFinset.mpr h)
  have hsub : F ⊆ Q.toFinset ∪ W := hF.trans subset_union_left
  have hk := CycleSplice.cut hne hsub ⟨_,hout⟩ nb
  rw [card_sdiff_of_subset hsub] at hk
  have := card_le_card hsub
  have := card_union_le Q.toFinset W
  have := List.toFinset_card_of_nodup s.swap.simple
  have ht : W.card ≤ (positions G P F).card := card_image_le
  omega

/-- All contacts together when every vertex of Q can start a path. -/
theorem flexible_contacts (s : OptimalDuo G P Q) (hq : Q ≠ []) (hr : 2*Q.length ≤ P.length)
    (hf : ∀ v ∈ Q.toFinset, CycleSplice.starts G Q.toFinset v) :
    vertexConnectivity G ≤ (positions G P Q.toFinset).card ∧
    2*vertexConnectivity G + 2*Q.length ≤ P.length+1 := by
  have hn : Q.toFinset.Nonempty := ⟨_,List.mem_toFinset.mpr (List.head_mem hq)⟩
  have hk := s.start_cut hq hn hf
  rw [List.toFinset_card_of_nodup s.swap.simple] at hk
  have hb (i) (hi : i ∈ positions G P Q.toFinset) : Q.length ≤ i ∧ i+Q.length < P.length := by
    obtain ⟨hi,u,hu,e⟩ := position.mp hi
    exact s.margins_of_starts (hf u hu) i hi e
  have := spaced_pairs hr hb (s.start_gap hf)
  exact ⟨by omega,by omega⟩

theorem length_two (s : OptimalDuo G P Q) (hm : Q.length = 2)
    (hr : 2 * Q.length ≤ P.length) (hk : 1 ≤ vertexConnectivity G) :
    3 * vertexConnectivity G + 2 ≤ P.length := by
  obtain ⟨q,r,rfl⟩ := List.length_eq_two.mp hm
  have hq : [q,r] ≠ [] := by simp
  have hf : ∀ v ∈ [q,r].toFinset, CycleSplice.starts G [q,r].toFinset v := by
    intro v hv
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl
    · exact ⟨_,hq,s.swap.simple,s.second,fun _ => List.mem_toFinset.symm,rfl⟩
    · exact ⟨_,show [q,v].reverse ≠ [] by simp,s.reverse.swap.simple,s.reverse.second,
        fun _ => List.mem_reverse.trans List.mem_toFinset.symm,rfl⟩
  have hs := s.spacing hq hr
  have hs' := s.reverse.spacing (by simp) (by simpa using hr)
  rw [List.head_reverse,List.getLast_reverse,List.length_reverse] at hs'
  have ha := s.degree ([q,r].head hq)
  have hb := s.degree ([q,r].getLast hq)
  have h1 := s.inside (List.head_mem hq)
  have h2 := s.inside (List.getLast_mem hq)
  apply DuoSpacing.Ordered.two hs hs' (s.no_consecutive hq hr) hk (by omega) (by omega)
  refine (s.flexible_contacts hq hr hf).1.trans (card_le_card ?_)
  intro i hi
  obtain ⟨hlt,v,hv,e⟩ := position.mp hi
  simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl
  · exact mem_union_left _ (hit.mpr ⟨hlt,e⟩)
  · exact mem_union_right _ (hit.mpr ⟨hlt,e⟩)

/-- With exactly one vertex off the long path it is a longest path. -/
theorem longest_of_one (s : OptimalDuo G P Q) (hm : Q.length = 1)
    (hn : ¬HasHamiltonianPath G) : LongestChain G P := by
  refine ⟨s.simple,s.first,fun R hd hc => ?_⟩
  by_contra! h
  have ho := s.order
  have hb := List.toFinset_card_of_nodup hd
  have := card_le_univ R.toFinset
  have he := eq_univ_of_card R.toFinset (by omega)
  exact hn (hasHamiltonianPath_of_chain R hd hc (fun v => List.mem_toFinset.mp
    (he.symm ▸ mem_univ v)))

end WOW199.OptimalDuo
