/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.EqualityScore

/-!
# The boundary with exactly 2k+1 components

Separate rows of size at most k/2. They can pay their entire contribution
from their own deficit. The remaining deficit also bounds the number
of nonfull rows of size above k/2.
-/

@[expose] public section

namespace WOW199.Equality
open Finset TightCut TightCut.Large Overlap
open scoped Classical

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
variable {M : X → Finset Y} {k : ℕ}

def small (M : X → Finset Y) (k : ℕ) := univ.filter fun v => 2*(M v).card ≤ k
def pay (M : X → Finset Y) (k : ℕ) (v : X) :=
  if 2*(M v).card ≤ k then (M v).card + 1 else 0
def remn (M : X → Finset Y) (k : ℕ) (v : X) := cost M k v - pay M k v
def remDebt (M : X → Finset Y) (k : ℕ) (v : X) :=
  if 2*(M v).card ≤ k then 0 else debt M k v
def H (M : X → Finset Y) (k : ℕ) := ∑ v, remn M k v

namespace Rows

variable (h : Rows M k 1)
include h

lemma small_le : (small M k).card ≤ 3 := by
  have hpt : ∀ v ∈ small M k, k+2 ≤ 2*cost M k v := by
    intro v hv
    have := (mem_filter.mp hv).2
    unfold cost
    omega
  have hh := sum_le_sum hpt
  rw [sum_const, smul_eq_mul, ← mul_sum] at hh
  have hs : ∑ v ∈ small M k, cost M k v ≤ D M k :=
    sum_le_sum_of_subset (subset_univ _)
  by_contra! hn
  have h₀ := Nat.mul_le_mul_right (k+2) (show 4 ≤ (small M k).card by omega)
  linarith [h.balance]

omit h [Fintype X] [Fintype Y] [DecidableEq Y] in
lemma pay_eq (v : X) : pay M k v + remn M k v = cost M k v := by
  unfold remn cost pay
  split <;> omega

omit h [Fintype Y] [DecidableEq Y] in
lemma pay_sum : (∑ v, pay M k v) + H M k = D M k := by
  rw [H, D, ← sum_add_distrib]
  exact sum_congr rfl fun v _ => pay_eq v

lemma many : 2*k+1 + (∑ v, remDebt M k v) ≤ (big M k).card + H M k + 3 := by
  have hpt : ∀ v : X, 1 + remDebt M k v ≤ (if v ∈ big M k then 1 else 0) + remn M k v +
      (if v ∈ small M k then 1 else 0) := by
    intro v
    have := h.upper v
    simp only [in_big, remDebt, debt, remn, cost, pay, small, mem_filter, mem_univ, true_and]
    split_ifs <;> omega
  have hh := sum_le_sum (s := univ) fun v _ => hpt v
  simp only [sum_add_distrib, sum_boole, Nat.cast_id, filter_mem_eq_inter, univ_inter,
    sum_const, card_univ, h.rows, smul_eq_mul, mul_one] at hh
  unfold H
  have := h.small_le
  omega

private lemma all_full_contra (hf : ∀ x, x ∈ big M k) : False := by
  have hd : D M k = 0 := by simp [D, cost, fun x => in_big.mp (hf x)]
  have hmiss : ∀ c, (univ.filter fun x => c ∈ M x).card = k ∨
      (univ.filter fun x => c ∈ M x).card = 2*k+1 := by
    intro c
    by_cases ha : ∀ x, c ∈ M x
    · right
      simp [ha, h.rows]
    left
    push Not at ha
    obtain ⟨x,hx⟩ := ha
    let U := univ \ M x
    have hu : U.card = k := by
      have := card_sdiff_add_card_eq_card (subset_univ (M x))
      rw [card_univ, h.cols, in_big.mp (hf x)] at this
      unfold U
      omega
    have he : exc M x = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun v hv => ?_
      have := h.far _ (hf x) v (in_exc.mp hv)
      rw [in_big.mp (hf v)] at this
      omega
    have hs := h.away _ (hf x)
    change _ + _ + 2*∑ v, ((U ∩ M v).card:ℚ) ≤ _ at hs
    rw [he, sum_empty, hd] at hs
    have hs' : ∑ v, (U ∩ M v).card ≤ k*k := by
      have hl : ∑ v, ((U ∩ M v).card:ℚ) ≤ (k:ℚ)*k := by
        push_cast at hs
        linarith only [hs, h.diag (hf x)]
      exact_mod_cast hl
    rw [count_columns] at hs'
    by_contra hn
    have hc : c ∈ U := mem_sdiff.mpr ⟨mem_univ _, hx⟩
    have hh := sum_lt_sum (s := U) (fun c _ => h.lower c)
      ⟨c,hc,lt_of_le_of_ne (h.lower c) (Ne.symm hn)⟩
    rw [sum_const, smul_eq_mul, hu] at hh
    exact (not_lt_of_ge hs') hh
  have hv : k+1 ∣ E M k := by
    apply Finset.dvd_sum
    intro c _
    rcases hmiss c with he|he
    · rw [he,Nat.sub_self]
      exact dvd_zero _
    · rw [he,show 2*k+1-k = k+1 by omega]
  have hb := h.balance
  rw [hd, zero_add] at hb
  rw [hb] at hv
  have hk : k+1 ∣ k := by
    have := Nat.dvd_sub hv (dvd_refl (k+1))
    rwa [show 2*k+1-(k+1) = k by omega] at this
  have := Nat.le_of_dvd (by have := h.hk; omega : 0 < k) hk
  omega


lemma H_pos : 0 < H M k := by
  by_contra! hn
  have he : ∀ v, pay M k v = cost M k v := by
    intro v
    have hs : remn M k v ≤ H M k :=
      single_le_sum (f := remn M k) (fun _ _ => Nat.zero_le _) (mem_univ _)
    have := pay_eq (M := M) (k := k) v
    omega
  have hl : ∀ v, v ∉ big M k → 2*(M v).card = k := by
    intro v hv
    have := h.upper v
    have ha := he v
    simp only [in_big] at hv
    unfold pay cost at ha
    split at ha <;> omega
  apply h.all_full_contra
  intro v
  by_contra hv
  have hvd := hl v hv
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (M v).card by have := h.hk; omega)
  obtain ⟨x,hx,hcx⟩ : ∃ x ∈ big M k, c ∈ M x := by
    by_contra! ha
    have hsub : (univ.filter fun x => c ∈ M x) ⊆ small M k := by
      intro y hy
      have hny : y ∉ big M k := fun h => ha y h (mem_filter.mp hy).2
      exact mem_filter.mpr ⟨mem_univ _, (hl _ hny).le⟩
    have := (h.lower c).trans (card_le_card hsub)
    have := h.small_le
    have := h.hk
    omega
  have hs : D M k ≤ ∑ u ∈ exc M x, ((M u).card+1) := by
    have hr := h.score hx
    have hh : (D M k:ℚ) ≤ ∑ u ∈ exc M x, ((M u).card+1:ℚ) := by
      push_cast at hr
      linarith only [hr, h.diag hx]
    exact_mod_cast hh
  have hp : ∑ u ∈ exc M x, ((M u).card+1) = ∑ u ∈ exc M x, cost M k u := by
    refine sum_congr rfl fun u hu => ?_
    have hu' : u ∉ big M k := fun hb => by
      have := h.far x hx u (in_exc.mp hu)
      rw [in_big.mp hb] at this
      omega
    have := hl u hu'
    unfold cost
    omega
  rw [hp] at hs
  have hnot : v ∉ exc M x := fun hh => disjoint_left.mp (in_exc.mp hh) hcx hc
  have hi := sum_le_sum_of_subset (f := cost M k) (subset_univ (insert v (exc M x)))
  rw [sum_insert hnot] at hi
  unfold D at hs
  have ha : 0 < cost M k v := by unfold cost; omega
  omega

lemma less_H : ∑ v, remDebt M k v < H M k := by
  have hp : ∀ v, remDebt M k v ≤ remn M k v ∧
      (0 < remn M k v → remDebt M k v < remn M k v) := by
    intro v
    unfold remDebt remn pay cost debt
    split <;> omega
  obtain ⟨v,hv⟩ : ∃ v, 0 < remn M k v := by
    by_contra! hn
    have hw : H M k = 0 := sum_eq_zero fun v _ => Nat.eq_zero_of_le_zero (hn v)
    exact h.H_pos.ne' hw
  exact sum_lt_sum (fun v _ => (hp v).1) ⟨v,mem_univ _,(hp v).2 hv⟩

omit h [Fintype X] [Fintype Y] [DecidableEq Y] in
private lemma edge_charge {a d L : ℚ} (hd : 3 ≤ d) (he : d + 2 ≤ a) (hl : 0 < L)
    (h : (2*(a+1)^2 - (a+2)*(2*a+1-d))*L ≤ 2*a+1-d) :
    (d+1)*L ≤ a-d := by
  have ht : 0 < 2*a+1-d := by linarith
  have hi : (d+1)*(2*a+1-d) ≤ (a-d)*(2*(a+1)^2 - (a+2)*(2*a+1-d)) := by
    have hh : 0 ≤ (a+1)*((d-1)*(a-d-2)+(d-3)) := by
      have : 0 ≤ a-d-2 := by linarith
      have : 0 ≤ d-3 := by linarith
      have : 0 ≤ d-1 := by linarith
      have : 0 ≤ a := by linarith
      positivity
    linarith only [hh]
  apply (mul_le_mul_iff_left₀ ht).mp
  linarith only [mul_le_mul_of_nonneg_right hi hl.le,
    mul_le_mul_of_nonneg_left h (show 0 ≤ a-d by linarith)]


lemma edge_contra (hn : ∀ v ∈ bad M k, (M v).card + 2 ≤ k) : False := by
  let q := fun v => (pay M k v:ℚ)
  let C := (k:ℚ) - H M k
  let P := big M k
  have hk := h.hp
  have hc : 2*(k:ℚ) + (∑ v, q v) ≤ C + D M k + (k:ℚ)*(↑(1:ℕ):ℚ) := by
    have he : (∑ v, q v) + (H M k:ℚ) = D M k := by
      unfold q
      exact_mod_cast (pay_sum (M := M) (k := k))
    unfold C
    push_cast
    linarith only [he]
  have hs := h.distribute q (fun _ => Nat.cast_nonneg _) C hc
  have hpt : ∀ v, (((M v).card:ℚ)+1-q v)*amount M k v ≤ remDebt M k v := by
    intro v
    by_cases hv : v ∈ bad M k
    · by_cases hv' : 2*(M v).card ≤ k
      · simp [q,pay,hv']
      have hd := hn v hv
      have hk' := h.hk
      simp only [q,pay,remDebt,debt,ite_eq_right hv', Nat.cast_zero, sub_zero,
        Nat.cast_sub (show (M v).card ≤ k by omega)]
      have hab := h.amt_bound v
      rw [Nat.cast_one] at hab
      exact edge_charge (by exact_mod_cast (show 3 ≤ (M v).card by omega))
        (by exact_mod_cast hd) (h.amount_pos hv) hab
    · simp [amount_zero hv]
  have hb := hs.trans (add_le_add_right (sum_le_sum (s := univ) fun v _ => hpt v) _)
  have hw : (∑ v, (remDebt M k v:ℚ)) ≤ (P.card:ℚ) := by
    have hh : ∑ v, remDebt M k v ≤ ∑ v, debt M k v :=
      sum_le_sum fun v _ => by unfold remDebt; split <;> omega
    have : ∑ v, remDebt M k v ≤ P.card := by
      unfold P
      have := h.reserves
      omega
    exact_mod_cast this
  change (P.card:ℚ) ≤ (∑ x ∈ P, C * wt M k P x) + _ at hb
  by_cases hf : k < H M k
  · have hn' : C < 0 := sub_neg.mpr (by exact_mod_cast hf)
    have ht : (∑ x ∈ P, C * wt M k P x) < 0 :=
      sum_neg (fun x hx => mul_neg_of_neg_of_pos hn' (h.wt_pos hx)) h.full
    linarith only [ht, hb, hw]
  have hn' : 0 ≤ C := sub_nonneg.mpr (by exact_mod_cast (le_of_not_gt hf))
  have ht : (k:ℚ)*(∑ x ∈ P, C * wt M k P x) ≤ P.card*C := by
    rw [mul_sum, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun x hx => ?_
    have hl := mul_le_mul_of_nonneg_right (h.diag hx)
      (mul_nonneg hn' (h.wt_pos hx).le)
    have he : R M k P x * wt M k P x = 1 := mul_inv_cancel₀ (h.hp.trans_le (h.diag hx)).ne'
    change (k:ℚ)*(C*wt M k P x) ≤ _
    unfold P at *
    linarith only [hl, congrArg (C * ·) he]
  have hh : ((P.card:ℚ)*(H M k:ℚ)) ≤ k*(∑ v, (remDebt M k v:ℚ)) := by
    unfold C at ht hb
    linarith only [mul_le_mul_of_nonneg_left hb hk.le,ht]
  have hh' : (big M k).card * H M k ≤ k*(∑ v, remDebt M k v) := by exact_mod_cast hh
  let a := ∑ v, remDebt M k v
  have hl : a + 1 ≤ H M k := h.less_H
  have hm : k+a ≤ (big M k).card + 2 := by
    have := h.many
    unfold a
    omega
  have ha : a ≤ a*a := Nat.le_mul_self _
  have ha' := Nat.mul_le_mul_right (a+1) hm
  have hb' := Nat.mul_le_mul_left (big M k).card hl
  change (big M k).card * H M k ≤ k*a at hh'
  linarith only [ha,ha',hb',hh',h.hk]

end Rows

lemma Rows.extreme {r : ℕ} (h : Rows M k r) :
    ∃ y ∈ bad M k, (M y).card + 1 = k := by
  by_contra! hn
  have hd : ∀ y ∈ bad M k, (M y).card + 2 ≤ k := by
    intro y hy
    have := hn y hy
    obtain ⟨x,hx,ha⟩ := in_bad.mp hy
    have := h.far _ hx _ ha
    omega
  rcases (show r = 1 ∨ 2 ≤ r by have := h.hr; omega) with he|he
  · subst r; exact h.edge_contra hd
  · exact h.large_contra he hd

end WOW199.Equality
