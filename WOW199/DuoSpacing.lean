/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.PathDuo

/-!
# Counting two sets of positions with a forbidden distance

Shift the first set one step to the right. The shifted set is disjoint
from the second. If two contacts occur in increasing order, at least
m-1 additional positions are missed by both sets.
-/

@[expose] public section
namespace WOW199.DuoSpacing
open Finset

variable {m n : ℕ} {U V : Finset ℕ}

structure Ordered (U V : Finset ℕ) (m n : ℕ) : Prop where
  pos : 1 ≤ m
  room : 2*m ≤ n
  left : ∀ i ∈ U, m ≤ i ∧ i + m < n
  right : ∀ j ∈ V, m ≤ j ∧ j + m < n
  sep : ∀ i ∈ U, ∀ j ∈ V, i < j → i + m < j

namespace Ordered

private lemma count (s : Ordered U V m n) (W : Finset ℕ)
    (h : ∀ x ∈ W, m ≤ x ∧ x + m ≤ n)
    (ha : ∀ i ∈ U, i + 1 ∉ W) (hb : Disjoint V W) :
    U.card + V.card + W.card + 2*m ≤ n+1 := by
  let A := U.image Nat.succ
  have hd : Disjoint A V := by
    refine disjoint_left.mpr fun x hx hv => ?_
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have := s.sep _ hi _ hv (Nat.lt_succ_self _)
    have := s.pos
    omega
  have hw : Disjoint (A ∪ V) W := by
    apply disjoint_union_left.mpr
    refine ⟨disjoint_left.mpr (fun x hx hx' => ?_),hb⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact ha _ hi hx'
  have sub : (A ∪ V) ∪ W ⊆ Ico m (n+1-m) := by
    intro x hx
    apply mem_Ico.mpr
    rcases mem_union.mp hx with h'|h'
    · rcases mem_union.mp h' with hu|hv
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
        have := s.left i hi
        omega
      · have := s.right x hv
        omega
    · have := h x h'
      omega
  have hcard := card_le_card sub
  have he : A.card = U.card := card_image_of_injective _ Nat.succ_injective
  rw [card_union_of_disjoint hw,card_union_of_disjoint hd,he,Nat.card_Ico] at hcard
  have := s.room
  omega

lemma basic (s : Ordered U V m n) : U.card + V.card + 2*m ≤ n+1 := by
  simpa using s.count ∅ (by simp) (by simp) (by simp)

lemma extra (s : Ordered U V m n) {a b : ℕ} (ha : a ∈ U) (hb : b ∈ V) (hab : a < b) :
    U.card + V.card + 3*m ≤ n+2 := by
  let T := V.filter (fun i => a < i)
  have ht : T.Nonempty := ⟨b,mem_filter.mpr ⟨hb,hab⟩⟩
  let j := T.min' ht
  obtain ⟨hj,haj⟩ := mem_filter.mp (T.min'_mem ht)
  have gap := s.sep a ha j hj haj
  have hu := s.left _ ha
  have hv := s.right _ hj
  let W := Ico (j-m+1) j
  have hw : W.card = m-1 := by
    unfold W
    rw [Nat.card_Ico]
    omega
  have hc : U.card + V.card + W.card + 2*m ≤ n+1 := by
    apply s.count
    · intro x hx
      have := mem_Ico.mp hx
      omega
    · intro i hi hh
      have := mem_Ico.mp hh
      have := s.sep i hi j hj (by omega)
      omega
    · refine disjoint_left.mpr fun x hx hh => ?_
      have := mem_Ico.mp hh
      have hl : j ≤ x := T.min'_le x (mem_filter.mpr ⟨hx,by omega⟩)
      omega
  omega

theorem dense (s : Ordered U V m n) (s' : Ordered V U m n)
    (hu : 2 ≤ U.card) (hv : 2 ≤ V.card) :
    U.card + V.card + 3*m ≤ n+2 := by
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hu
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < V.card by omega)
  have h : ∃ i ∈ U, i ≠ c := by
    by_cases he : a = c
    · exact ⟨b,hb,by subst c; exact hab.symm⟩
    · exact ⟨a,ha,he⟩
  obtain ⟨i,hi,hic⟩ := h
  rcases lt_or_gt_of_ne hic with h|h
  · exact s.extra hi hc h
  · rw [Nat.add_comm U.card]
    exact s'.extra hc hi h

end Ordered
end WOW199.DuoSpacing
