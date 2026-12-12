/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.DuoContacts

/-!
# Order of the smaller path in a two-path cover

If a graph of connectivity k has a spanning tree consisting of three
paths from a center, it has a path of order at least n/2+k unless
already traceable. The remaining vertices admit a single spanning path.
-/

@[expose] public section
namespace WOW199
open SimpleGraph Finset
open scoped Classical

variable {α : Type*} [DecidableEq α] [Fintype α] {G : SimpleGraph α}
    {P Q : List α}

namespace OptimalDuo

omit [Fintype α] in
lemma margins_of_starts (s : OptimalDuo G P Q) {y : α}
    (hy : CycleSplice.starts G Q.toFinset y) (i : ℕ) (hi : i < P.length)
    (e : G.Adj y P[i]) : Q.length ≤ i ∧ i + Q.length < P.length := by
  obtain ⟨R,hr,hn,hc,hm,rfl⟩ := hy
  have hp : R.Perm Q := by
    apply List.perm_iff_count.mpr
    intro v
    simp only [hn.count,s.swap.simple.count,hm,List.mem_toFinset]
  have h := (s.replace hc hp).margin hr i hi e
  rwa [hp.length_eq] at h

variable [Nontrivial α]

/-- If the smaller path admits all possible starts, the middle of
the larger path contains a vertex cut separating it from both margins. -/
theorem flexible_size (s : OptimalDuo G P Q) (hq : Q ≠ []) (hr : 2*Q.length ≤ P.length)
    (hf : ∀ v ∈ Q.toFinset, CycleSplice.starts G Q.toFinset v) :
    2*Q.length + vertexConnectivity G ≤ P.length := by
  have hm := List.length_pos_of_ne_nil hq
  let f := fun i : ℕ => if h : i < P.length then P[i] else Q.head hq
  let W := (Ico Q.length (P.length - Q.length)).image f
  have hh : 0 < P.length := by omega
  have hout : P[0] ∉ Q.toFinset ∪ W := by
    intro h
    rcases mem_union.mp h with h|h
    · exact disjoint_left.mp s.disjoint (List.mem_toFinset.mpr (List.getElem_mem _)) h
    obtain ⟨i,hi,hf'⟩ := mem_image.mp h
    obtain ⟨h1,h2⟩ := mem_Ico.mp hi
    have hlt : i < P.length := by omega
    rw [show f i = P[i] from dite_eq_left hlt] at hf'
    have := s.simple.getElem_inj_iff.mp hf'
    omega
  have nb (u) (hu : u ∈ Q.toFinset) (v) (e : G.Adj u v) : v ∈ Q.toFinset ∪ W := by
    rcases s.mem v with h|h
    · obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp h
      have h := s.margins_of_starts (hf u hu) i hi e
      exact mem_union_right _ (mem_image.mpr
        ⟨i,mem_Ico.mpr ⟨h.1,by omega⟩,dite_eq_left hi⟩)
    · exact mem_union_left _ (List.mem_toFinset.mpr h)
  have hn : Q.toFinset.Nonempty := ⟨_,List.mem_toFinset.mpr (List.head_mem hq)⟩
  have hk := CycleSplice.cut hn subset_union_left ⟨_,hout⟩ nb
  have ht : (Q.toFinset ∪ W) \ Q.toFinset ⊆ W :=
    fun _ h => (mem_union.mp (mem_sdiff.mp h).1).resolve_left (mem_sdiff.mp h).2
  have h := hk.trans ((card_le_card ht).trans card_image_le)
  rw [Nat.card_Ico] at h
  omega

/-- The shifted positions give the bound with a bonus for a short
path of order less than k whose starts are restricted. -/
theorem small_size (s : OptimalDuo G P Q) (hq : Q ≠ []) (hr : 2*Q.length ≤ P.length)
    (hk : Q.length < vertexConnectivity G) :
    2*vertexConnectivity G + Q.length ≤ P.length ∧
    ((¬∀ v ∈ Q.toFinset, CycleSplice.starts G Q.toFinset v) →
      2*vertexConnectivity G + 2*Q.length ≤ P.length + 1) := by
  have ha := s.degree (Q.head hq)
  have hb := s.degree (Q.getLast hq)
  have h1 := s.inside (List.head_mem hq)
  have h2 := s.inside (List.getLast_mem hq)
  have hs := s.spacing hq hr
  have hu : 2 ≤ (hits G P (Q.head hq)).card := by omega
  have hv : 2 ≤ (hits G P (Q.getLast hq)).card := by omega
  have hs' := s.reverse.spacing (by simpa using hq) (by simpa using hr)
  rw [List.head_reverse,List.getLast_reverse,List.length_reverse] at hs'
  have he := hs.dense hs' hu hv
  refine ⟨by omega,fun h => ?_⟩
  have := s.inside_sum hq h
  omega

theorem size (s : OptimalDuo G P Q) (hq : Q ≠ []) (hr : 2*Q.length ≤ P.length) :
    2*vertexConnectivity G + 2*Q.length ≤ Fintype.card α := by
  have hn := s.order
  by_cases hk : Q.length < vertexConnectivity G
  · have := (s.small_size hq hr hk).1
    omega
  by_cases hf : ∀ v ∈ Q.toFinset, CycleSplice.starts G Q.toFinset v
  · have := s.flexible_size hq hr hf
    omega
  have ha := s.degree (Q.head hq)
  have hb := s.degree (Q.getLast hq)
  have hi := s.inside_sum hq hf
  have he := (s.spacing hq hr).basic
  omega

end OptimalDuo

theorem ThreeArms.short_path {x : α} {A B C : List α}
    (s : ThreeArms G x A B C) (h : OptimalDuo G P Q) :
    2*Q.length + 1 ≤ P.length := by
  have h1 := h.short _ _ s.duo
  have h2 := h.short _ _ s.swap.duo
  have h3 := h.short _ _ s.rotate.duo
  have ht := s.duo.order
  rw [List.length_append,List.length_reverse,List.length_cons] at ht
  have := h.order
  omega

/-- No induced-tree bound is required. -/
theorem ThreeArms.two_paths [Nontrivial α] {x : α} {A B C : List α}
    (s : ThreeArms G x A B C) (hn : ¬HasHamiltonianPath G) :
    ∃ P Q : List α, OptimalDuo G P Q ∧ Q ≠ [] ∧ 3*Q.length+1 ≤ Fintype.card α ∧
      2*vertexConnectivity G + 2*Q.length ≤ Fintype.card α ∧
      Fintype.card α + 2*vertexConnectivity G ≤ 2*P.length := by
  obtain ⟨P,Q,h⟩ := s.duo.minimize
  have ht := s.short_path h
  have hq := h.nonempty hn
  have hk := h.size hq (by omega)
  have := h.order
  exact ⟨P,Q,h,hq,by omega,hk,by omega⟩

end WOW199
