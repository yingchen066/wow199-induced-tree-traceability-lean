/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.EqualityPair

/-!
# More than k full rows at an equality cut of size 2k

The Cauchy–Schwarz charge is now non-strict at degree k−1.
Equality would force every low row to be the complement of a full
row. The bridge inequality then gives a full row meeting every row.
At equality in the incidence count its overlaps with the other full
rows and with the ordinary rows would require opposite parities.
-/

@[expose] public section

namespace WOW199.Equality.Rows
open Finset TightCut TightCut.Large Overlap
open scoped Classical

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
variable {M : X → Finset Y} {k : ℕ} (h : Rows M k 0)

include h

private lemma weight_le_one (hp : (big M k).card ≤ k) :
    ∑ x ∈ big M k, wt M k (big M k) x ≤ 1 := by
  apply (mul_le_mul_iff_right₀ h.hp).mp
  rw [mul_sum, mul_one]
  have hs : ∀ x ∈ big M k, (k:ℚ) * wt M k (big M k) x ≤ 1 := by
    intro x hx
    exact (mul_le_mul_of_nonneg_right (h.diag hx) (h.wt_pos hx).le).trans_eq
      (mul_inv_cancel₀ (h.hp.trans_le (h.diag hx)).ne')
  have := sum_le_sum hs
  rw [sum_const,nsmul_eq_mul,mul_one] at this
  exact this.trans (by exact_mod_cast hp)

omit h [Fintype X] [Fintype Y] [DecidableEq Y] in
private lemma gap {a d L : ℚ} (ha : 4 ≤ a) (hd : 0 ≤ d) (he : d + 1 ≤ a)
    (hl : 0 < L) (hu : L ≤ 1)
    (hm : (2+(a+2)*d)*L ≤ 2*a-d) :
    (d+1)*L ≤ a-d ∧ ((d+1)*L = a-d → d+1 = a) := by
  by_cases hz : d = 0
  · subst d
    exact ⟨by linarith,fun _ => by linarith⟩
  have hd' := lt_of_le_of_ne hd (Ne.symm hz)
  have ht : 0 < 2*a-d := by linarith
  have hi : (d+1)*(2*a-d) ≤ (a-d)*(2+(a+2)*d) := by
    have hh : 0 ≤ d*(a+1)*(a-d-1) :=
      mul_nonneg (by positivity) (by linarith)
    linarith only [hh]
  have hh := mul_le_mul_of_nonneg_left hm (show 0 ≤ a-d by linarith)
  constructor
  · apply (mul_le_mul_iff_left₀ ht).mp
    linarith only [hh, mul_le_mul_of_nonneg_right hi hl.le]
  · intro heq
    by_contra hn
    have hne := lt_of_le_of_ne he hn
    have hg : 0 < d*(a+1)*(a-d-1) :=
      mul_pos (by positivity) (by linarith)
    have hs : (d+1)*(2*a-d) < (a-d)*(2+(a+2)*d) := by linarith only [hg]
    linarith only [hh,mul_lt_mul_of_pos_right hs hl,congrArg (· * (2*a-d)) heq]

private lemma charge (hp : (big M k).card ≤ k) (v : X) :
    ((M v).card+1:ℚ)*amount M k v ≤ debt M k v ∧
    (((M v).card+1:ℚ)*amount M k v = debt M k v → (M v).card < k → Extreme M k v) := by
  by_cases hv : v ∈ bad M k
  · have hu : amount M k v ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ (big M k))
        (fun x hx _ => (h.wt_pos hx).le)).trans (h.weight_le_one hp)
    obtain ⟨x,hx,hdis⟩ := in_bad.mp hv
    have hl := h.far x hx _ hdis
    have hab := h.amt_bound v
    rw [Nat.cast_zero, add_zero] at hab
    have hm : (2+((k:ℚ)+2)*(M v).card)*amount M k v ≤ 2*(k:ℚ)-(M v).card := by
      linarith only [hab]
    have hh := gap (by exact_mod_cast h.hk) (Nat.cast_nonneg _)
      (by exact_mod_cast (show (M v).card+1 ≤ k by omega)) (h.amount_pos hv) hu hm
    unfold debt
    rw [Nat.cast_sub hl.le]
    exact ⟨hh.1, fun he _ => ⟨hv,by exact_mod_cast hh.2 he⟩⟩
  rw [amount_zero hv, mul_zero]
  refine ⟨Nat.cast_nonneg _, fun he hl => ?_⟩
  have : 0 < debt M k v := Nat.sub_pos_of_lt hl
  exact ((show (0:ℚ) < debt M k v by exact_mod_cast this).ne he).elim

private lemma low_extreme (hp : (big M k).card ≤ k) {v : X} (hv : (M v).card < k) :
    Extreme M k v := by
  have he : 2*(k:ℚ) + (∑ _ : X, (0:ℚ)) ≤ (E M k:ℚ) + D M k + (k:ℚ)*(↑(0:ℕ):ℚ) := by
    simp only [sum_const_zero, Nat.cast_zero, mul_zero, add_zero]
    exact_mod_cast (show 2*k ≤ E M k + D M k by have := h.balance; omega)
  have hs := h.distribute (fun _ => 0) (fun _ => le_rfl) _ he
  simp only [sub_zero, ← mul_sum] at hs
  have ht : (E M k:ℚ) + (∑ u, (debt M k u:ℚ)) = (big M k).card := by
    exact_mod_cast h.reserves
  have hh := mul_le_mul_of_nonneg_left (h.weight_le_one hp) (Nat.cast_nonneg (E M k) : (0:ℚ) ≤ _)
  apply (h.charge hp v).2 _ hv
  by_contra hn
  have hi := sum_lt_sum (s := univ) (fun u _ => (h.charge hp u).1)
    ⟨v,mem_univ _,lt_of_le_of_ne (h.charge hp v).1 hn⟩
  linarith only [hs,ht,hh,hi]

/-- A full row meeting one extremal row must meet every row. Otherwise
its complement would supply a second extremal row intersecting the first. -/
lemma meets_all (hext : ∀ {v : X}, (M v).card < k → Extreme M k v) :
    ∃ z ∈ big M k, ∀ v, ¬ Disjoint (M z) (M v) := by
  by_cases hd : ∀ v, k ≤ (M v).card
  · obtain ⟨x,hx⟩ := h.full
    exact ⟨x,hx,fun v hdis => (h.far x hx v hdis).not_ge (hd v)⟩
  push Not at hd
  obtain ⟨y,hy⟩ := hd
  have hey := hext hy
  obtain ⟨z,hz,hzy⟩ := h.met hey
  refine ⟨z,hz,fun v hd => ?_⟩
  have hev := hext (h.far z hz v hd)
  have hcov : M z ∪ M v = univ := by
    apply eq_univ_of_card
    rw [card_union_of_disjoint hd, in_big.mp hz, h.cols]
    have := hev.size
    omega
  have hyv : ¬ Disjoint (M y) (M v) := by
    intro hy'
    have hsub : M y ⊆ M z := by
      intro c hc
      exact (mem_union.mp (hcov.symm ▸ mem_univ c : c ∈ M z ∪ M v)).resolve_right
        (disjoint_left.mp hy' hc)
    have hh := (h.split_row hey hz hzy).1
    rw [inter_eq_right.mpr hsub] at hh
    have := hey.size
    have := h.hk
    omega
  have := h.bridge _ hz v y hd hzy (fun hg => hyv hg.symm)
  have := hey.size
  have := hev.size
  omega

theorem majority : k < (big M k).card := by
  classical
  by_contra! hp
  obtain ⟨z,hz,hv⟩ := h.meets_all (h.low_extreme hp)
  have he : E M k ≤ k := by have := h.reserves; omega
  have hd := h.balance
  have hh : (∑ v, (M v).card) = 2*k*k + E M k := by
    have hu : D M k + ∑ v, (M v).card = 2*k*(k+1) := by
      rw [D, ← sum_add_distrib]
      simp [cost, Nat.sub_add_cancel (h.upper _), h.rows]
    linarith only [hu,hd]
  let f := fun v => (M v).card + 1 + if v = z then k else 0
  let g := fun v => 2*(M z ∩ M v).card
  have hl : ∀ v, f v ≤ g v := by
    intro v
    unfold f g
    by_cases heq : v = z
    · subst v; rw [inter_self, in_big.mp hz, ite_eq_left rfl]; omega
    rw [ite_eq_right heq, add_zero]
    exact h.near z hz v (hv v)
  have h₁ : ∑ v, f v = 2*k*k + E M k + 2*k + k := by
    simp only [f, sum_add_distrib, sum_const, card_univ, smul_eq_mul,
      mul_one, sum_ite_eq', mem_univ, ite_true, h.rows, add_zero, hh]
  have h₂ : ∑ v, g v ≤ 2*((k+1)*k + E M k) := by
    unfold g
    rw [← mul_sum]
    have hu := h.upper_cols (M z)
    rw [in_big.mp hz] at hu
    exact Nat.mul_le_mul_left _ hu
  have hs := sum_le_sum (s := univ) (fun v _ => hl v)
  have heq : E M k = k := by linarith only [he,h₁,h₂,hs]
  have hpt : ∀ v, f v = g v := by
    intro v
    by_contra hn
    have hlt := sum_lt_sum (s := univ) (fun v _ => hl v)
      ⟨v,mem_univ _,lt_of_le_of_ne (hl v) hn⟩
    linarith only [he,h₁,h₂,hlt]
  have hcard : (big M k).card = k := by have := h.reserves; omega
  have hall : ∀ v, k ≤ (M v).card := by
    intro v
    have hv' := single_le_sum (f := debt M k) (fun _ _ => Nat.zero_le _) (mem_univ v)
    have := h.reserves
    unfold debt at *
    omega
  have hk := h.hk
  obtain ⟨v,hvb,hvz⟩ := exists_mem_ne (s := big M k) (by omega : 1 < (big M k).card) z
  obtain ⟨u,_,hu⟩ := exists_mem_notMem_of_card_lt_card
    (show (big M k).card < (univ : Finset X).card by rw [card_univ,h.rows]; omega)
  have huz : u ≠ z := fun h => hu (h.symm ▸ hz)
  have hd' : (M u).card = k := by
    have := hall u
    have := h.upper u
    rw [in_big] at hu
    omega
  have hv' := hpt v
  have hu' := hpt u
  simp only [f,g,ite_eq_right hvz,ite_eq_right huz,add_zero,hd',in_big.mp hvb] at hv' hu'
  omega

end WOW199.Equality.Rows
