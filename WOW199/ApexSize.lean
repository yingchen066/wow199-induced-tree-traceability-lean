/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.ApexDisjoint
public import Mathlib.Tactic.Linarith

/-!
# Bounding the larger side after one deletion

Count ordered row differences by columns. Near the threshold, keep the
linear term in the degree sum, which is bounded using the opposite side.
-/

@[expose] public section
namespace WOW199.Apex
open SimpleGraph Finset
open scoped Classical

variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
  {k : ℕ} {z : α} {A B : Finset α}

private lemma differences (s : Sides G k z A B)
    (hb : 2*k-1 ≤ B.card) :
    2 * ∑ u ∈ B, (N G A u).card * (A.card - (N G A u).card) ≤
      A.card * ((A.card-1)*(k-1)) := by
  let d := fun x y => (N G B x \ N G B y).card
  have hterm (x y) : d x y = ∑ u ∈ B, if G.Adj u x ∧ ¬ G.Adj u y then 1 else 0 := by
    rw [sum_boole,Nat.cast_id]
    unfold d
    congr 1
    ext u
    simp only [mem_sdiff,mem_N,mem_filter,adj_comm]
    tauto
  have he : ∑ x ∈ A, ∑ y ∈ A, d x y =
      ∑ u ∈ B, (N G A u).card * (A.card - (N G A u).card) := by
    simp_rw [hterm]
    conv_lhs => arg 2; ext x; rw [sum_comm]
    rw [sum_comm]
    apply sum_congr rfl
    intro u _
    have hn : A.card - (N G A u).card = (A.filter fun x => ¬G.Adj u x).card := by
      have he := card_filter_add_card_filter_not (s := A) (G.Adj u)
      unfold N
      omega
    rw [hn]
    trans ∑ x ∈ A, if G.Adj u x then (A.filter fun y => ¬G.Adj u y).card else 0
    · apply sum_congr rfl
      intro x _
      by_cases h : G.Adj u x
      · simp only [h,true_and,ite_true,sum_boole,Nat.cast_id]
      · simp [h]
    · rw [← sum_filter,sum_const,smul_eq_mul]; rfl
  have hh (x) (hx : x ∈ A) : ∑ y ∈ A, (d x y + d y x) ≤ (A.card-1)*(k-1) := by
    rw [← add_sum_erase _ _ hx]
    have hl := sum_le_sum (s := A.erase x) (fun y hy =>
      s.diff hx (mem_erase.mp hy).2 (s.large_side_meets hb hx (mem_erase.mp hy).2))
    rw [sum_const,smul_eq_mul,card_erase_of_mem hx] at hl
    simpa [d] using hl
  have hsum := sum_le_sum hh
  simp only [sum_add_distrib,sum_const,smul_eq_mul] at hsum
  rw [sum_comm (s := A) (t := A) (f := fun x y => d y x)] at hsum
  rw [← he,two_mul]
  exact hsum

omit [Fintype α] [DecidableEq α] in
private lemma sum_degree (G : SimpleGraph α) (A B : Finset α) :
    ∑ x ∈ A, (N G B x).card = ∑ y ∈ B, (N G A y).card := by
  simp only [N,card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by rw [adj_comm]

private lemma impossible_large {m k : ℕ} (hk : 4 ≤ k) (hm : 2*k ≤ m)
    (h : 2*(m*((k-1)*(m-k+1))) ≤ m*((m-1)*(k-1))) : False := by
  have hm0 : 0 < m := by omega
  have hk0 : 0 < k-1 := by omega
  rw [← mul_assoc,mul_comm 2 m,mul_assoc] at h
  have hh := le_of_mul_le_mul_left h hm0
  rw [← mul_assoc,mul_comm 2 _,mul_assoc,mul_comm (m-1)] at hh
  have := le_of_mul_le_mul_left hh hk0
  omega

private lemma impossible_close {m n k : ℕ} (hk : 4 ≤ k) (hn : 2*k-1 ≤ n)
    (hm : m+1 = 2*k ∨ (m+2 = 2*k ∧ 5 ≤ k))
    (h : 2*(n*((k-1)*(k+1))) ≤ m*((m-1)*(k-1)) + 2*((2*k-m)*(m*(k+1)))) :
    False := by
  have hh := (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right ((k-1)*(k+1)) hn)).trans h
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  rcases hm with hm | ⟨hm,hk'⟩
  · rw [show 2*(4+j)-1 = 7+2*j by omega,show 4+j-1 = 3+j by omega,
      show m-1 = 6+2*j by omega,show 2*(4+j)-m = 1 by omega,
      show m = 7+2*j by omega] at hh
    nlinarith
  · obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (show 1 ≤ j by omega)
    subst j
    rw [show 2*(4+(1+u))-1 = 9+2*u by omega,show 4+(1+u)-1 = 4+u by omega,
      show m-1 = 7+2*u by omega,show 2*(4+(1+u))-m = 2 by omega,
      show m = 8+2*u by omega] at hh
    nlinarith

theorem Sides.size_bound (s : Sides G k z A B) (hab : A.card ≤ B.card)
    (hbal : B.card ≤ A.card+1) (hn : 2*k+9 ≤ A.card+B.card+1) :
    B.card ≤ 2*k-2 := by
  have hk := s.pos
  by_contra! h
  have hb : 2*k-1 ≤ B.card := by omega
  have hu := differences s hb
  let d := fun u => (N G A u).card
  let e := fun u => d u * (A.card - d u)
  change 2 * ∑ u ∈ B, e u ≤ _ at hu
  by_cases ha : 2*k ≤ A.card
  · have hl (u) (hv : u ∈ B) : (k-1)*(A.card-k+1) ≤ e u := by
      have h1 : k-1 ≤ d u := s.flip.low hv
      have h2 : d u ≤ k+1 := s.flip.upper _
      have he : d u + (A.card-d u) = A.card := by omega
      have hh := congrArg (fun t => t * d u) he
      have hg := congrArg (fun t => t * (k-1)) (show A.card-k+1+(k-1) = A.card by omega)
      have hm : d u + (k-1) ≤ A.card := by omega
      unfold e
      nlinarith only [hh,hg,h1,hm]
    have hd := sum_le_sum hl
    rw [sum_const,smul_eq_mul] at hd
    exact impossible_large hk ha
      ((Nat.mul_le_mul_left 2 ((Nat.mul_le_mul_right _ hab).trans hd)).trans hu)
  have hm : A.card+1 = 2*k ∨ (A.card+2 = 2*k ∧ 5 ≤ k) := by omega
  have hl (u) (hv : u ∈ B) : (k-1)*(k+1) ≤ e u + (2*k-A.card)*d u := by
    have h1 : k-1 ≤ d u := s.flip.low hv
    have h2 : d u ≤ k+1 := s.flip.upper _
    have h3 : d u ≤ A.card := card_le_card (sub G A u)
    have he := congrArg (fun t => t*d u) (show A.card-d u+(2*k-A.card)+d u = (k-1)+(k+1) by omega)
    unfold e
    nlinarith only [he,h1,h2]
  have hh := sum_le_sum hl
  rw [sum_const,smul_eq_mul,sum_add_distrib,← mul_sum] at hh
  have hdeg : ∑ u ∈ B, d u ≤ A.card*(k+1) := by
    unfold d
    rw [sum_degree]
    simpa using sum_le_sum (s := A) (fun x _ => s.upper x)
  apply impossible_close hk hb hm
  have := Nat.mul_le_mul_left (2*k-A.card) hdeg
  linarith only [hu,hh,this]

end WOW199.Apex
