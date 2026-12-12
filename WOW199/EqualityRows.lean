/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.TightCutBound

/-!
# Incidences of an equality cut larger than twice the connectivity

The rows are the deleted vertices and the columns are the components.
A full row meets k+1 columns. The natural-number statements here are
also used for the extremal case of two disjoint rows of sizes k+1,k−1.
-/

@[expose] public section

namespace WOW199.Equality
open Finset TightCut TightCut.Large
open scoped Classical

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]

structure Rows (M : X → Finset Y) (k r : ℕ) : Prop where
  hk : 4 ≤ k
  hr : 1 ≤ r
  rows : Fintype.card X = 2*k+r
  cols : Fintype.card Y = 2*k+r
  lower : ∀ c, k ≤ (univ.filter fun x => c ∈ M x).card
  upper : ∀ x, (M x).card ≤ k+1
  full : (big M k).Nonempty
  far : ∀ x ∈ big M k, ∀ y, Disjoint (M x) (M y) → (M y).card < k
  near : ∀ x ∈ big M k, ∀ y, ¬ Disjoint (M x) (M y) →
    (M y).card + 1 ≤ 2*(M x ∩ M y).card
  bridge : ∀ x ∈ big M k, ∀ y v, Disjoint (M x) (M y) →
    ¬ Disjoint (M x) (M v) → ¬ Disjoint (M y) (M v) →
    (M y).card + 2 ≤ (M v).card
  witness : ∀ x ∈ big M k, ∀ y, Disjoint (M x) (M y) → (M y).card + 1 = k →
    ∃ z ∈ big M k, ¬ Disjoint (M z) (M y)

def low (M : X → Finset Y) (k : ℕ) := univ.filter fun x => (M x).card < k
def debt (M : X → Finset Y) (k : ℕ) (x : X) := k - (M x).card
def E (M : X → Finset Y) (k : ℕ) :=
  ∑ c : Y, ((univ.filter fun x => c ∈ M x).card - k)
def D (M : X → Finset Y) (k : ℕ) := ∑ x, cost M k x

namespace Rows

variable {M : X → Finset Y} {k r : ℕ} (h : Rows M k r)

include h

lemma balance : D M k + E M k = 2*k+r := by
  have hl : E M k + (2*k+r)*k = ∑ x, (M x).card := by
    rw [total, ← h.cols]
    have hh : ∑ _ : Y, k = Fintype.card Y * k := by simp
    rw [← hh, E, ← sum_add_distrib]
    exact sum_congr rfl fun c _ => Nat.sub_add_cancel (h.lower c)
  have hu : D M k + ∑ x, (M x).card = (2*k+r)*(k+1) := by
    rw [D, ← sum_add_distrib]
    simp [cost, Nat.sub_add_cancel (h.upper _), h.rows]
  linarith only [hl,hu]

lemma reserves : E M k + ∑ x, debt M k x = (big M k).card := by
  have hh : ∀ x, cost M k x + (if x ∈ big M k then 1 else 0) = debt M k x + 1 := by
    intro x
    have := h.upper x
    simp only [cost, debt, in_big]
    split <;> omega
  have hsum := sum_congr (s₁ := univ) rfl (fun x _ => hh x)
  simp only [sum_add_distrib, sum_boole, Nat.cast_id, filter_mem_eq_inter, univ_inter,
    sum_const, card_univ, smul_eq_mul, mul_one, h.rows] at hsum
  have hb := h.balance
  unfold D at hb
  omega

lemma upper_cols (U : Finset Y) : ∑ x, (U ∩ M x).card ≤ U.card*k + E M k := by
  rw [count_columns]
  have he : ∑ c ∈ U, (univ.filter fun x => c ∈ M x).card =
      ∑ c ∈ U, (k + ((univ.filter fun x => c ∈ M x).card - k)) :=
    sum_congr rfl fun c _ => (Nat.add_sub_of_le (h.lower c)).symm
  rw [he, sum_add_distrib, sum_const, smul_eq_mul]
  exact Nat.add_le_add_left (sum_le_sum_of_subset (subset_univ _)) _

lemma lower_cols (U : Finset Y) : U.card*k ≤ ∑ x, (U ∩ M x).card := by
  rw [count_columns]
  simpa using sum_le_sum (s := U) (fun c _ => h.lower c)

lemma full_meet {x z : X} (hx : x ∈ big M k) (hz : z ∈ big M k) :
    k+2 ≤ 2*(M x ∩ M z).card := by
  have hd : ¬ Disjoint (M x) (M z) := fun hd => by
    have := h.far x hx z hd
    rw [in_big.mp hz] at this
    omega
  exact (by simpa only [in_big.mp hz] using h.near x hx z hd)

lemma full_upper : (big M k).card < 2*k + E M k := by
  obtain ⟨x,hx⟩ := h.full
  have hu := h.upper_cols (M x)
  rw [in_big.mp hx] at hu
  have hs : (big M k).card*(k+2) ≤ 2*((k+1)*k + E M k) := by
    have hh := sum_le_sum (s := big M k) (fun z hz => h.full_meet hx hz)
    rw [sum_const, smul_eq_mul, ← mul_sum] at hh
    exact hh.trans (Nat.mul_le_mul_left 2
      ((sum_le_sum_of_subset (subset_univ _)).trans hu))
  by_contra! hn
  have := Nat.mul_le_mul_right (k+2) hn
  nlinarith [h.hk]


lemma debt_bound (B : Finset X) (hb : ∀ v ∈ B, (M v).card + 2 ≤ k) :
    2*(low M k).card + B.card + E M k ≤ 2*k+r := by
  have hpt : ∀ x : X,
      2*(if x ∈ low M k then 1 else 0) + (if x ∈ B then 1 else 0) +
        (if x ∈ big M k then 1 else 0) ≤ debt M k x + 1 := by
    intro x
    simp only [low, mem_filter, mem_univ, true_and, in_big, debt]
    by_cases hx : x ∈ B
    · have := hb x hx
      simp only [ite_eq_left hx]
      split_ifs <;> omega
    · simp only [ite_eq_right hx]
      split_ifs <;> omega
  have hs := sum_le_sum (s := univ) (fun x _ => hpt x)
  simp only [sum_add_distrib, ← mul_sum, sum_boole, Nat.cast_id, filter_mem_eq_inter,
    univ_inter, sum_const, card_univ, smul_eq_mul, mul_one, h.rows] at hs
  have := h.reserves
  omega

/-- At a full row, there are enough incidences outside its neighborhood
only if many other rows avoid it. -/
lemma demand {x : X} (hx : x ∈ big M k) (B : Finset X)
    (hb : ∀ v, v ∈ B ↔ Disjoint (M x) (M v)) (hd : ∀ v ∈ B, (M v).card + 2 ≤ k) :
    k*r + k + r ≤ (k-1)*B.card + E M k := by
  classical
  let U := univ \ M x
  have hu : U.card + 1 = k+r := by
    have := card_sdiff_add_card_eq_card (subset_univ (M x))
    rw [card_univ, h.cols, in_big.mp hx] at this
    unfold U
    omega
  have hpt : ∀ v, 2*(U ∩ M v).card + cost M k v + (if v = x then k else 0)
      ≤ k + (if v ∈ B then k-1 else 0) := by
    intro v
    have hv := h.upper v
    unfold cost
    by_cases he : v = x
    · subst v
      have hem : U ∩ M x = ∅ := disjoint_iff_inter_eq_empty.mp sdiff_disjoint
      rw [hem, card_empty, in_big.mp hx]
      split_ifs <;> omega
    rw [ite_eq_right he]
    by_cases hvb : v ∈ B
    · have := hd v hvb
      have hle := card_le_card (show U ∩ M v ⊆ M v from inter_subset_right)
      rw [ite_eq_left hvb]
      omega
    rw [ite_eq_right hvb]
    have hn := h.near x hx v (fun hg => hvb ((hb v).mpr hg))
    have heq : U ∩ M v = M v \ M x := by ext; simp [U, and_comm]
    rw [heq]
    have := card_inter_add_card_sdiff (M v) (M x)
    rw [inter_comm] at this
    omega
  have hs := sum_le_sum (s := univ) (fun v _ => hpt v)
  simp only [sum_add_distrib, sum_const, card_univ, h.rows, smul_eq_mul,
    ← mul_sum, sum_ite_eq', mem_univ, ite_true, ← sum_filter, filter_mem_eq_inter,
    univ_inter] at hs
  have h1 : k-1+1 = k := by have := h.hk; omega
  have h2 := h.balance
  unfold D at h2
  linarith only [hs, h.lower_cols U, h2, congrArg (· * k) hu, congrArg (· * B.card) h1]

lemma few_low {z : X} (hz : z ∈ big M k)
    (hd : ∀ v, Disjoint (M z) (M v) → (M v).card + 2 ≤ k) :
    3*(low M k).card + E M k < 3*k := by
  classical
  let B := exc M z
  have hb : ∀ v, v ∈ B ↔ Disjoint (M z) (M v) := fun _ => in_exc
  have he : ∀ v ∈ B, (M v).card + 2 ≤ k := fun v hv => hd _ ((hb v).mp hv)
  have h₁ := h.debt_bound B he
  have h₂ := h.demand hz B hb he
  by_contra! hn
  have hh : 3*B.card + E M k ≤ 3*r := by omega
  have hk := h.hk
  have := Nat.mul_le_mul_left (k-1) hh
  have h3 : 3*E M k ≤ (k-1)*E M k := Nat.mul_le_mul_right _ (by omega)
  rw [mul_add] at this
  have heq : k-1+1 = k := by omega
  linarith only [h₂, h3, this, congrArg (· * r) heq, hk]

end Rows
end WOW199.Equality
