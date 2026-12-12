/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.BoundaryRows

/-!
# Total row deficit at a balanced cut of size 2k

If the total column excess E were below k, every full row would
miss another row. Charge E to these missed rows as well. The resulting
inequality is sharp only at degree k−1, where the bridge condition
produces a full row missing no row.
-/

@[expose] public section

namespace WOW199.Equality.Rows
open Finset TightCut TightCut.Large Overlap
open scoped Classical

private lemma scaled_gap {k d e L : ℚ} (hk : 4 ≤ k) (hd : 2 ≤ d) (hdk : d+1 ≤ k)
    (he : 0 ≤ e) (he' : e ≤ k) (hm : (2+(k+2)*d)*L ≤ 2*k-d) :
    (2*k-e)*((d+1+e)*L) ≤ (2*k-e)*(k-d)+e*(k+1-d) ∧
    ((2*k-e)*((d+1+e)*L) = (2*k-e)*(k-d)+e*(k+1-d) → d+1 = k) := by
  have hk' : 0 < k := by linarith
  have hd' : 0 < d := by linarith
  have hD : 0 < 2*k-e := by linarith
  have hA : 0 < 2+(k+2)*d := by positivity
  have hB : 0 < 2*d*k*(k+1) + e*(d-2) + e^2 - 4*e*k := by
    linarith only [mul_le_mul_of_nonneg_right hd (show 0 ≤ k*(k+1) by positivity),
      mul_nonneg he (sub_nonneg.mpr hd), sq_nonneg e, mul_le_mul_of_nonneg_right he' hk'.le, hk']
  have hu := mul_le_mul_of_nonneg_left hm (show 0 ≤ (2*k-e)*(d+1+e) by positivity)
  have hs : 0 ≤ (k+1)*e^2 := by positivity
  constructor
  · apply (mul_le_mul_iff_right₀ hA).mp
    linarith only [hu,hs,mul_nonneg (show 0 ≤ k-1-d by linarith) hB.le]
  · intro heq
    by_contra hn
    have hg : 0 < k-1-d := by linarith only [lt_of_le_of_ne hdk hn]
    linarith only [hu,hs,mul_pos hg hB,congrArg ((2+(k+2)*d) * ·) heq]

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
variable {M : X → Finset Y} {k : ℕ} (h : Rows M k 0)
include h

private lemma scaled_charge (hmin : ∀ v, 2 ≤ (M v).card) (he : E M k < k) (v : X) :
    let l := (D M k:ℚ)*(((M v).card+1+(E M k:ℚ))*amount M k v)
    let r := (D M k:ℚ)*debt M k v + (E M k:ℚ)*cost M k v
    l ≤ r ∧ (l = r → (M v).card < k → Extreme M k v) := by
  dsimp only
  have hb := h.balance
  have hD : (D M k:ℚ) = 2*k-(E M k:ℚ) := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast hb
  by_cases hv : v ∈ bad M k
  · obtain ⟨x,hx,hdis⟩ := in_bad.mp hv
    have hl := h.far x hx v hdis
    have hab := h.amt_bound v
    rw [Nat.cast_zero, add_zero] at hab
    have hm : (2+((k:ℚ)+2)*(M v).card)*amount M k v ≤ 2*(k:ℚ)-(M v).card := by
      linarith only [hab]
    have hh := scaled_gap (by exact_mod_cast h.hk) (by exact_mod_cast hmin v)
      (by exact_mod_cast (show (M v).card+1 ≤ k by omega))
      (Nat.cast_nonneg (E M k)) (by exact_mod_cast he.le) hm
    rw [hD, debt, cost, Nat.cast_sub hl.le, Nat.cast_sub (h.upper _),
      Nat.cast_add, Nat.cast_one]
    exact ⟨hh.1, fun heq _ => ⟨hv,by exact_mod_cast hh.2 heq⟩⟩
  rw [amount_zero hv,mul_zero,mul_zero]
  refine ⟨by positivity,fun heq hl => ?_⟩
  have h₁ : 0 < D M k := by omega
  have h₂ : 0 < debt M k v := Nat.sub_pos_of_lt hl
  exact (ne_of_lt (show (0:ℚ) < D M k * (debt M k v:ℚ) + E M k * (cost M k v:ℚ)
    by positivity) heq).elim


private lemma misses (he : E M k < k) {x : X} (hx : x ∈ big M k) :
    (exc M x).Nonempty := by
  by_contra! hn
  have hs := h.score hx
  rw [hn,sum_empty,Nat.cast_zero,mul_zero,add_zero,add_zero] at hs
  have hd : k < D M k := by have := h.balance; omega
  linarith only [hs, h.diag hx, show (k:ℚ) < D M k by exact_mod_cast hd]

private lemma redistributed (he : E M k < k) :
    ((big M k).card:ℚ) ≤ ∑ v, ((M v).card+1+(E M k:ℚ))*amount M k v := by
  let g := fun v => ((M v).card+1+(E M k:ℚ))
  let w := wt M k (big M k)
  have hbal : (D M k:ℚ) + E M k = 2*k := by exact_mod_cast h.balance
  have hpt : ∀ x ∈ big M k, (1:ℚ) ≤ ∑ v, if Disjoint (M x) (M v) then g v*w x else 0 := by
    intro x hx
    have hc : (1:ℚ) ≤ (exc M x).card := by exact_mod_cast card_pos.mpr (h.misses he hx)
    have hh : R M k (big M k) x ≤ ∑ v ∈ exc M x, g v := by
      unfold g
      rw [sum_add_distrib,sum_const,nsmul_eq_mul]
      have hs := h.score hx
      rw [Nat.cast_zero,mul_zero,add_zero] at hs
      linarith only [hs,hbal,mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (E M k) : (0:ℚ) ≤ _)]
    have ht : R M k (big M k) x * w x = 1 := mul_inv_cancel₀ (h.hp.trans_le (h.diag hx)).ne'
    rw [← sum_filter, ← sum_mul, ← ht]
    exact mul_le_mul_of_nonneg_right hh (h.wt_pos hx).le
  have hs := sum_le_sum hpt
  rw [sum_const,nsmul_eq_mul,mul_one,sum_comm] at hs
  refine hs.trans_eq (sum_congr rfl ?_)
  intro v _
  rw [← sum_filter,amount,mul_sum]
  rfl

/-- If each row meets at least two components, the total incidence
deficit from degree k+1 is at most k. -/
theorem deficit (hmin : ∀ v, 2 ≤ (M v).card) : D M k ≤ k := by
  by_contra! hn
  have he : E M k < k := by have := h.balance; omega
  have hle := mul_le_mul_of_nonneg_left (h.redistributed he)
    (Nat.cast_nonneg (D M k) : (0:ℚ) ≤ _)
  rw [mul_sum] at hle
  have hsum : (∑ v, ((D M k:ℚ)*debt M k v + (E M k:ℚ)*cost M k v)) =
      (D M k:ℚ)*(big M k).card := by
    have hb : (E M k:ℚ) + (∑ v, (debt M k v:ℚ)) = (big M k).card := by
      exact_mod_cast h.reserves
    rw [sum_add_distrib,← mul_sum,← mul_sum,← Nat.cast_sum (f := cost M k),← hb]
    unfold D
    ring
  have hlow : ∀ {v}, (M v).card < k → Extreme M k v := by
    intro v hv
    apply (h.scaled_charge hmin he v).2 _ hv
    by_contra hne
    have hs := sum_lt_sum (s := univ) (fun u _ => (h.scaled_charge hmin he u).1)
      ⟨v,mem_univ _,lt_of_le_of_ne (h.scaled_charge hmin he v).1 hne⟩
    exact (hle.trans_lt hs).ne hsum.symm
  obtain ⟨z,hz,hm⟩ := h.meets_all hlow
  obtain ⟨v,hv⟩ := h.misses he hz
  exact hm v (in_exc.mp hv)

end WOW199.Equality.Rows
