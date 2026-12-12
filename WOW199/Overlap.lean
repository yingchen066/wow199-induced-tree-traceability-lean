/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-!
# A weighted overlap bound

For rows of size k+1 let T(x,y) be twice their overlap minus k+2.
If T is nonnegative, weight each row by the reciprocal of its row sum.
On a subfamily omitting d columns, Cauchy–Schwarz bounds the total
weight in terms of d, independently of the size of the subfamily.
-/

@[expose] public section

namespace WOW199.Overlap
open Finset
open scoped Classical

variable {X Y : Type*} [DecidableEq Y]

def T (M : X → Finset Y) (k : ℕ) (x y : X) : ℚ :=
  2*((M x ∩ M y).card : ℚ) - (k+2)

def R (M : X → Finset Y) (k : ℕ) (P : Finset X) (x : X) : ℚ :=
  ∑ y ∈ P, T M k x y

noncomputable def wt (M : X → Finset Y) (k : ℕ) (P : Finset X) (x : X) : ℚ :=
  (R M k P x)⁻¹

variable {M : X → Finset Y} {k : ℕ} {P F : Finset X}

lemma diagonal (hp : ∀ x ∈ P, (M x).card = k+1)
    (ht : ∀ x ∈ P, ∀ y ∈ P, 0 ≤ T M k x y) {x : X} (hx : x ∈ P) :
    (k : ℚ) ≤ R M k P x := by
  have h := single_le_sum (f := T M k x) (ht x hx) hx
  have hd : T M k x x = k := by simp [T, hp x hx]; ring
  exact hd ▸ h

lemma quadratic (ht : ∀ x ∈ P, ∀ y ∈ P, 0 ≤ T M k x y)
    (hf : F ⊆ P) (w : X → ℚ) :
    ∑ x ∈ F, ∑ y ∈ F, T M k x y * w x * w y ≤
      ∑ x ∈ F, R M k P x * (w x)^2 := by
  have h := sum_le_sum (s := F) fun x hx => sum_le_sum (s := F) fun y hy =>
    show 2*(T M k x y*w x*w y) ≤ T M k x y*(w x)^2 + T M k y x*(w y)^2 by
      have hs : T M k y x = T M k x y := by rw [T,T,inter_comm]
      rw [hs]
      linarith only [mul_nonneg (ht _ (hf hx) _ (hf hy)) (sq_nonneg (w x-w y))]
  simp only [← mul_sum, sum_add_distrib] at h
  rw [sum_comm (s := F) (t := F) (f := fun x y => T M k y x * (w y)^2)] at h
  have h' : ∑ x ∈ F, ∑ y ∈ F, T M k x y * (w x)^2 ≤
      ∑ x ∈ F, R M k P x * (w x)^2 := by
    refine sum_le_sum fun x hx => ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right
      (sum_le_sum_of_subset_of_nonneg hf fun y hy _ => ht x (hf hx) y hy) (sq_nonneg _)
  linarith only [h,h']

private lemma incidence (U : Finset Y) (A : Finset Y) (h : A ⊆ U) (t : ℚ) :
    ∑ c ∈ U, (if c ∈ A then t else 0) = A.card*t := by
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr h, sum_const, nsmul_eq_mul]

private lemma moments (U : Finset Y) (w : X → ℚ)
    (hs : ∀ x ∈ F, M x ⊆ U) (hp : ∀ x ∈ F, (M x).card = k+1) :
    (((k:ℚ)+1)*(∑ x ∈ F, w x))^2 ≤
      (U.card:ℚ) * ∑ x ∈ F, ∑ y ∈ F, ((M x ∩ M y).card:ℚ)*w x*w y := by
  let f (c : Y) (x : X) := if c ∈ M x then w x else 0
  have h₁ : ∑ c ∈ U, ∑ x ∈ F, f c x = ((k:ℚ)+1)*(∑ x ∈ F, w x) := by
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun x hx => ?_
    simpa [hp x hx, f] using incidence U (M x) (hs x hx) (w x)
  have h₂ : ∑ c ∈ U, (∑ x ∈ F, f c x)^2 =
      ∑ x ∈ F, ∑ y ∈ F, ((M x ∩ M y).card:ℚ)*w x*w y := by
    simp only [sq, sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x hx => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_assoc, ← incidence U _ (inter_subset_left.trans (hs x hx))]
    refine sum_congr rfl fun c _ => ?_
    by_cases h : c ∈ M x <;> simp [f, h]
  rw [← h₁, ← h₂]
  exact sq_sum_le_card_mul_sum_sq


/-- Weighted incidence bound. The division-free conclusion is convenient when
the coefficient on the left will be multiplied by a degree deficit. -/
lemma bound (hk : 0 < k) (hp : ∀ x ∈ P, (M x).card = k+1)
    (ht : ∀ x ∈ P, ∀ y ∈ P, 0 ≤ T M k x y)
    (hf : F ⊆ P) (U : Finset Y) (hs : ∀ x ∈ F, M x ⊆ U) :
    (2*((k:ℚ)+1)^2 - (k+2)*(U.card:ℚ)) * (∑ x ∈ F, wt M k P x) ≤ U.card := by
  let w := wt M k P
  let W := ∑ x ∈ F, w x
  have hr : ∀ x ∈ F, 0 < R M k P x := fun x hx =>
    lt_of_lt_of_le (by exact_mod_cast hk) (diagonal hp ht (hf hx))
  have hw : ∀ x ∈ F, 0 < w x := fun x hx => inv_pos.mpr (hr x hx)
  have h := quadratic ht hf w
  have he : ∑ x ∈ F, R M k P x * (w x)^2 = W := by
    refine sum_congr rfl fun x hx => ?_
    have h0 := (hr x hx).ne'
    simp only [w, wt, sq, ← mul_assoc, mul_inv_cancel₀ h0, one_mul]
  rw [he] at h
  have hq : 2 * (∑ x ∈ F, ∑ y ∈ F, ((M x ∩ M y).card:ℚ)*w x*w y) -
      ((k:ℚ)+2)*W^2 ≤ W := by
    apply le_trans _ h
    apply le_of_eq
    unfold W
    rw [sq, sum_mul_sum]
    simp only [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    unfold T
    ring
  have hlo := moments U w hs (fun x hx => hp x (hf hx))
  change (((k:ℚ)+1)*W)^2 ≤ _ at hlo
  by_cases hne : F.Nonempty
  · have hpos : 0 < W := sum_pos hw hne
    apply (mul_le_mul_iff_left₀ hpos).mp
    change (_ * W) * W ≤ _
    linarith only [hlo, mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg U.card : (0:ℚ) ≤ _)]
  · simp [not_nonempty_iff_eq_empty.mp hne]

end WOW199.Overlap
