/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.EqualityRows
public import WOW199.Overlap

/-!
# A weighted count for equality cuts

Every full row x has weight 1/R(x), where R is its total overlap
above the pairwise lower bound. Summing the missing-column inequalities
with these weights produces one unit per full row. A row y of degree d
can supply at most k−d units if d ≤ k−2.
-/

@[expose] public section

namespace WOW199.Equality
open Finset TightCut TightCut.Large Overlap
open scoped Classical

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
variable {M : X → Finset Y} {k r : ℕ}

noncomputable def blockers (M : X → Finset Y) (k : ℕ) (v : X) :=
  (big M k).filter fun x => Disjoint (M x) (M v)

noncomputable def amount (M : X → Finset Y) (k : ℕ) (v : X) :=
  ∑ x ∈ blockers M k v, wt M k (big M k) x

namespace Rows

variable (h : Rows M k r)
include h

lemma positive {x : X} (hx : x ∈ big M k) {y : X} (hy : y ∈ big M k) :
    0 ≤ T M k x y := by
  rw [T, sub_nonneg]
  exact_mod_cast h.full_meet hx hy

lemma diag {x : X} (hx : x ∈ big M k) : (k:ℚ) ≤ R M k (big M k) x :=
  diagonal (fun _ hy => in_big.mp hy) (fun _ hy _ hz => h.positive hy hz) hx

lemma hp : (0:ℚ) < k := by exact_mod_cast (show 0 < k by have := h.hk; omega)

lemma wt_pos {x : X} (hx : x ∈ big M k) : 0 < wt M k (big M k) x :=
  inv_pos.mpr (h.hp.trans_le (h.diag hx))

lemma amt_bound (v : X) :
    (2*((k:ℚ)+1)^2 - (k+2)*(2*k+(r:ℚ)-(M v).card)) * amount M k v ≤
      2*k+(r:ℚ)-(M v).card := by
  let U := univ \ M v
  have hu : (U.card:ℚ) = 2*k+(r:ℚ)-(M v).card := by
    rw [eq_sub_iff_add_eq]
    have := card_sdiff_add_card_eq_card (subset_univ (M v))
    rw [card_univ, h.cols] at this
    exact_mod_cast this
  have hf : blockers M k v ⊆ big M k := filter_subset _ _
  have hs : ∀ x ∈ blockers M k v, M x ⊆ U := by
    intro x hx c hc
    exact mem_sdiff.mpr ⟨mem_univ _, disjoint_left.mp (mem_filter.mp hx).2 hc⟩
  rw [← hu]
  exact bound (by have := h.hk; omega : 0 < k) (fun _ hx => in_big.mp hx)
    (fun _ hx _ hy => h.positive hx hy) hf U hs

lemma away (x : X) (hx : x ∈ big M k) :
    let U := univ \ M x
    R M k (big M k) x + D M k + 2*∑ v, ((U ∩ M v).card:ℚ) ≤
      ((2*k+(r:ℚ))*k) + ∑ v ∈ exc M x, ((M v).card+1:ℚ) := by
  intro U
  have hpt : ∀ v, (if v ∈ big M k then T M k x v else 0) + (cost M k v:ℚ) +
      2*((U ∩ M v).card:ℚ) ≤ (k:ℚ) + (if Disjoint (M x) (M v) then ((M v).card+1:ℚ) else 0) := by
    intro v
    have hs : (U ∩ M v).card + (M x ∩ M v).card = (M v).card := by
      have he : U ∩ M v = M v \ M x := by ext; simp [U, and_comm]
      rw [he, inter_comm (M x), add_comm]
      exact card_inter_add_card_sdiff _ _
    have hc : cost M k v + (M v).card = k+1 := Nat.sub_add_cancel (h.upper v)
    by_cases hd : Disjoint (M x) (M v)
    · have hv : v ∉ big M k := by
        intro hv
        have := h.far _ hx _ hd
        rw [in_big.mp hv] at this
        omega
      rw [ite_eq_left hd, ite_eq_right hv]
      exact_mod_cast (show 0 + cost M k v + 2*(U ∩ M v).card ≤ k + ((M v).card+1) by omega)
    rw [ite_eq_right hd]
    by_cases hv : v ∈ big M k
    · rw [ite_eq_left hv, T]
      have hc' : cost M k v = 0 := by have := in_big.mp hv; omega
      rw [hc', Nat.cast_zero]
      have hs' : ((U ∩ M v).card:ℚ) + (M x ∩ M v).card = (k:ℚ)+1 := by
        exact_mod_cast (hs.trans (in_big.mp hv))
      linarith only [hs']
    rw [ite_eq_right hv]
    have := h.near _ hx _ hd
    exact_mod_cast (show 0 + cost M k v + 2*(U ∩ M v).card ≤ k + 0 by omega)
  have hh := sum_le_sum (s := univ) fun v _ => hpt v
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum,
    ← sum_filter, filter_mem_eq_inter, univ_inter, ← sum_filter,
    sum_const, nsmul_eq_mul, card_univ, h.rows] at hh
  push_cast at hh
  simpa only [R, D, exc, Nat.cast_sum] using hh

lemma score {x : X} (hx : x ∈ big M k) :
    R M k (big M k) x + D M k + (k:ℚ)*r ≤
      2*(k:ℚ) + ∑ v ∈ exc M x, ((M v).card+1:ℚ) := by
  let U := univ \ M x
  have hu : U.card + 1 = k+r := by
    have := card_sdiff_add_card_eq_card (subset_univ (M x))
    rw [card_univ, h.cols, in_big.mp hx] at this
    unfold U
    omega
  have hc : (U.card:ℚ) + 1 = (k:ℚ)+r := by exact_mod_cast hu
  have hl : (U.card:ℚ)*k ≤ ∑ v, ((U ∩ M v).card:ℚ) := by exact_mod_cast h.lower_cols U
  have hh := h.away x hx
  dsimp only at hh
  unfold U at hl hc
  linarith only [hh, hl, congrArg (· * (k:ℚ)) hc]


lemma distribute (q : X → ℚ) (hq : ∀ v, 0 ≤ q v) (C : ℚ)
    (hc : (2:ℚ)*k + (∑ v, q v) ≤ C + D M k + (k:ℚ)*r) :
    ((big M k).card:ℚ) ≤
      (∑ x ∈ big M k, C * wt M k (big M k) x) +
      ∑ v, (((M v).card:ℚ) + 1 - q v)*amount M k v := by
  let w := wt M k (big M k)
  let g := fun v => ((M v).card:ℚ) + 1 - q v
  have hpt : ∀ x ∈ big M k, (1:ℚ) ≤ C*w x + ∑ v, if Disjoint (M x) (M v) then g v*w x else 0 := by
    intro x hx
    have hc' : ∑ v ∈ exc M x, q v ≤ ∑ v, q v :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _ => hq v)
    have hh : R M k (big M k) x ≤ C + ∑ v ∈ exc M x, g v := by
      unfold g
      rw [sum_sub_distrib]
      linarith only [h.score hx, hc', hc]
    have ha := mul_le_mul_of_nonneg_right hh (h.wt_pos hx).le
    have he : R M k (big M k) x * w x = 1 := mul_inv_cancel₀ (h.hp.trans_le (h.diag hx)).ne'
    rw [← sum_filter, ← sum_mul, ← add_mul, ← he]
    exact ha
  have hs := sum_le_sum hpt
  rw [sum_const, nsmul_eq_mul, mul_one, sum_add_distrib, sum_comm] at hs
  refine hs.trans_eq (congrArg (_ + ·) (sum_congr rfl ?_))
  intro v _
  rw [← sum_filter, amount, mul_sum]
  rfl

lemma amount_pos {v : X} (hv : v ∈ bad M k) : 0 < amount M k v := by
  obtain ⟨x,hx,hd⟩ := in_bad.mp hv
  exact sum_pos (fun _ hy => h.wt_pos (mem_filter.mp hy).1) ⟨x, mem_filter.mpr ⟨hx,hd⟩⟩

omit h [Fintype Y] in
lemma amount_zero {v : X} (hv : v ∉ bad M k) : amount M k v = 0 := by
  have he : blockers M k v = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
    hv (in_bad.mpr ⟨x,mem_filter.mp hx⟩)
  rw [amount, he, sum_empty]


lemma excess_lt (hn : ∀ v ∈ bad M k, (M v).card + 2 ≤ k) : r < k := by
  obtain ⟨x,hx⟩ := h.full
  let B := exc M x
  have hd : ∀ v ∈ B, (M v).card + 2 ≤ k := fun v hv => hn v (exc_sub hx hv)
  have h₀ := h.demand hx B (fun _ => in_exc) hd
  have hl : B ⊆ low M k := fun v hv => mem_filter.mpr ⟨mem_univ _, by have := hd v hv; omega⟩
  have h₁ : 3*B.card + E M k ≤ 2*k+r := by
    have := h.debt_bound B hd
    have := card_le_card hl
    omega
  have hk := h.hk
  have he : k-1+1 = k := by omega
  have hd' : k*r ≤ (k-4)*B.card + k := by
    have he' : k-4+4 = k := by omega
    linarith only [congrArg (· * B.card) he, congrArg (· * B.card) he', h₀, h₁]
  have h₂ := Nat.mul_le_mul_left (k-4) (show 3*B.card ≤ 2*k+r by omega)
  by_contra! hh
  have he' : k-4+4 = k := by omega
  linarith only [hd', h₂, congrArg (· * (2*k+r)) he', Nat.mul_le_mul_left k hh, hk, hh]

omit h [Fintype X] [Fintype Y] [DecidableEq Y] in
private lemma strict_charge {a b d L : ℚ} (ha : 4 ≤ a) (hb : 2 ≤ b)
    (hr : b < a) (hd : 0 ≤ d) (he : d + 2 ≤ a) (hl : 0 < L)
    (h : (2*(a+1)^2 - (a+2)*(2*a+b-d))*L ≤ 2*a+b-d) :
    (d+1 - (a+1)*b/(2*a+b)*(a+1-d))*L < a-d := by
  have hs : 0 < 2*a+b := by linarith
  have ht : 0 < 2*a+b-d := by linarith
  by_cases hz : d = 0
  · subst d
    have h₁ : 1 - (a+1)*b/(2*a+b)*(a+1-0) ≤ 0 := by
      rw [sub_nonpos, div_mul_eq_mul_div, le_div_iff₀ hs]
      nlinarith [mul_le_mul_of_nonneg_left hb (sq_nonneg (a+1))]
    rw [zero_add]
    exact (mul_nonpos_of_nonpos_of_nonneg h₁ hl.le).trans_lt (by linarith : 0 < a-0)
  have hd' := lt_of_le_of_ne hd (Ne.symm hz)
  have hx : 0 < a*(a-d-1)-b := by nlinarith
  have hi : (d+1 - (a+1)*b/(2*a+b)*(a+1-d)) * (2*a+b-d) <
      (a-d) * (2*(a+1)^2 - (a+2)*(2*a+b-d)) := by
    have hh : 0 < 2*d*(a+1)*(a*(a-d-1)-b) := by positivity
    rw [div_mul_eq_mul_div, sub_div' hs.ne', div_mul_eq_mul_div, div_lt_iff₀ hs]
    linarith only [hh]
  apply (mul_lt_mul_iff_left₀ ht).mp
  linarith only [mul_lt_mul_of_pos_right hi hl,
    mul_le_mul_of_nonneg_left h (show 0 ≤ a-d by linarith)]

lemma large_contra (hr : 2 ≤ r) (hn : ∀ v ∈ bad M k, (M v).card + 2 ≤ k) : False := by
  let L := ((k:ℚ)+1)*r/(2*k+(r:ℚ))
  let q := fun v => L*cost M k v
  have hk := h.hp
  have hs : (0:ℚ) < 2*k+(r:ℚ) := by positivity
  have hr' : (2:ℚ) ≤ r := by exact_mod_cast hr
  have hL : 1 ≤ L := by
    unfold L
    rw [le_div_iff₀ hs]
    nlinarith
  have hq : ∀ v, 0 ≤ q v := fun _ => mul_nonneg (by linarith) (Nat.cast_nonneg _)
  have hc : 2*(k:ℚ) + (∑ v, q v) ≤ 0 + D M k + (k:ℚ)*r := by
    unfold q
    rw [← mul_sum, ← Nat.cast_sum]
    have hl : (D M k:ℚ) ≤ 2*k+(r:ℚ) := by
      exact_mod_cast (show D M k ≤ 2*k+r by have := h.balance; omega)
    have he : L*(2*k+(r:ℚ)) = ((k:ℚ)+1)*r := div_mul_cancel₀ _ hs.ne'
    change 2*(k:ℚ) + L*(D M k:ℚ) ≤ _
    linarith only [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hL), he]
  have hs₀ := h.distribute q hq 0 hc
  simp only [zero_mul, sum_const_zero, zero_add] at hs₀
  have hpt : ∀ v, v ∈ bad M k → (((M v).card:ℚ)+1-q v)*amount M k v < debt M k v := by
    intro v hv
    have hd := hn v hv
    unfold q L cost debt
    rw [Nat.cast_sub (h.upper v), Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : (M v).card ≤ k)]
    exact strict_charge (by exact_mod_cast h.hk) hr' (by exact_mod_cast h.excess_lt hn)
      (Nat.cast_nonneg _) (by exact_mod_cast hd) (h.amount_pos hv) (h.amt_bound v)
  have hle : ∀ v, (((M v).card:ℚ)+1-q v)*amount M k v ≤ debt M k v := by
    intro v
    by_cases hv : v ∈ bad M k
    · exact (hpt v hv).le
    · simp [amount_zero hv]
  have hres : (∑ v, (debt M k v:ℚ)) ≤ (big M k).card := by
    exact_mod_cast (show (∑ v, debt M k v) ≤ (big M k).card by have := h.reserves; omega)
  by_cases hb : (bad M k).Nonempty
  · obtain ⟨v,hv⟩ := hb
    have hlt := sum_lt_sum (s := univ) (fun v _ => hle v) ⟨v,mem_univ _, hpt v hv⟩
    exact (not_lt_of_ge (hres.trans hs₀)) hlt
  · have he : ∀ v, amount M k v = 0 := fun v => amount_zero (fun hv => hb ⟨v,hv⟩)
    simp only [he,mul_zero,sum_const_zero] at hs₀
    exact (not_lt_of_ge hs₀) (by exact_mod_cast card_pos.mpr h.full)
