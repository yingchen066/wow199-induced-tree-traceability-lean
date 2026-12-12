/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.OutsideGaps

/-!
# Packing contacts and counting repeated labels

A gap of minimum length can use only one contact label.
Each run with a given label has at least one more position than gaps.
-/

@[expose] public section
namespace WOW199.OutsideCount
open Finset
open scoped Classical

variable {α : Type*} {U : Finset ℕ} {m n : ℕ}

/-- Take the last occurrence of each label. Its successor belongs to
the enlarged set but not to the original set. -/
theorem repeated [DecidableEq α] (d : ℕ) (hd : 0 < d) (X : Finset ℕ) (f : ℕ → α)
    (h : ∀ i ∈ X, f (i+d) = f i) :
    X.card + (X.image f).card ≤ (X ∪ X.image (· + d)).card := by
  let Y := X ∪ X.image (· + d)
  have hs : X.image f ⊆ (Y \ X).image f := by
    intro a ha
    obtain ⟨i,hi,e⟩ := mem_image.mp ha
    let T := X.filter (fun j => f j = a)
    have ht : T.Nonempty := ⟨i,mem_filter.mpr ⟨hi,e⟩⟩
    let t := T.max' ht
    obtain ⟨hx,he⟩ := mem_filter.mp (max'_mem T ht)
    have eq : f (t+d) = a := (h t hx).trans he
    refine mem_image.mpr ⟨t+d,mem_sdiff.mpr ⟨mem_union_right _ (mem_image_of_mem _ hx),?_⟩,eq⟩
    intro hh
    have : t+d ≤ t := le_max' T _ (mem_filter.mpr ⟨hh,eq⟩)
    omega
  have hle := (card_le_card hs).trans card_image_le
  have := card_sdiff_add_card_eq_card (show X ⊆ Y from subset_union_left)
  change _ ≤ Y.card
  omega

private lemma pack (w : ℕ → ℕ) (hstart : m ≤ n)
    (hb : ∀ i ∈ U, m ≤ i ∧ i+w i ≤ n)
    (hgap : ∀ i ∈ U, ∀ j ∈ U, i < j → i+w i ≤ j) :
    (∑ i ∈ U, w i) + m ≤ n := by
  let F := fun i => Ico i (i + w i)
  have hs : U.biUnion F ⊆ Ico m n := by
    intro a ha
    obtain ⟨i,hi,he⟩ := mem_biUnion.mp ha
    obtain ⟨hl,hr⟩ := mem_Ico.mp he
    exact mem_Ico.mpr ⟨(hb i hi).1.trans hl,hr.trans_le (hb i hi).2⟩
  have hd : (U : Set ℕ).PairwiseDisjoint F := by
    intro i hi j hj hne
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨hl,hr⟩ := mem_Ico.mp ha
    obtain ⟨hl',hr'⟩ := mem_Ico.mp hb
    rcases hne.lt_or_gt with h|h
    · exact hr.not_ge ((hgap _ hi _ hj h).trans hl')
    · exact hr'.not_ge ((hgap _ hj _ hi h).trans hl)
  have h := card_le_card hs
  rw [card_biUnion hd,Nat.card_Ico] at h
  simp only [F,Nat.card_Ico,Nat.add_sub_cancel_left] at h
  omega

theorem three (hne : U.Nonempty) (hb : ∀ i ∈ U, 2 ≤ i ∧ i+2 < n)
    (hgap : ∀ i ∈ U, ∀ j ∈ U, i < j → i+2 < j) :
    3 * U.card + 2 ≤ n := by
  obtain ⟨i,hi⟩ := hne
  have := hb i hi
  simpa [mul_comm] using pack (U := U) (fun _ => 3) (show 2 ≤ n by omega)
    (fun i hi => by have := hb i hi; omega) (fun i hi j hj h => hgap i hi j hj h)

theorem shortest_gaps (d : ℕ) (hd : 2 ≤ d) (hne : U.Nonempty) (hb : ∀ i ∈ U, d ≤ i ∧ i+d < n)
    (hgap : ∀ i ∈ U, ∀ j ∈ U, i < j → i+(d-1) < j) :
    (d+1) * U.card + d ≤ n + (U.filter fun i => i+d ∈ U).card := by
  let w := fun i => if i+d ∈ U then d else d+1
  obtain ⟨i,hi⟩ := hne
  have := hb i hi
  have h : (∑ i ∈ U, w i) + d ≤ n := by
    apply pack w (by omega)
    · intro i hi
      have := hb i hi
      unfold w
      split <;> omega
    · intro i hi j hj hij
      have := hgap i hi j hj hij
      unfold w
      split
      · omega
      · have : i + d ≠ j := fun e => ‹i + d ∉ U› (e.symm ▸ hj)
        omega
  have he : (∑ i ∈ U, w i) + (U.filter fun i => i+d ∈ U).card = (d+1)*U.card := by
    rw [card_filter,← sum_add_distrib]
    calc
      _ = ∑ _i ∈ U, (d+1) := sum_congr rfl (fun i _ => by unfold w; split <;> omega)
      _ = _ := by simp [mul_comm]
  omega

end WOW199.OutsideCount
