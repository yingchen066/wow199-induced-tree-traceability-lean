/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum
public import WOW199.SplitAllKappa
public import WOW199.SplitLinearForest

/-!
# Complete All-`κ` Resolution of WOWII Conjecture 199 for Split Graphs

This file proves **`split_wow199_complete`**: **every** finite connected split graph `G = (K, I)`
satisfying Written on the Wall II Conjecture 199
(`largestInducedTreeSize G - 2 ≤ vertexConnectivity G`) has a Hamiltonian path, across **all**
vertex connectivities `κ(G) ≥ 1`, with **zero** restrictions on `κ`, `|K|`, or `|I|`.

Together with `WOW199.openNonHamSplitGraph` (`WOW199/SplitNonHamiltonian.lean`), which exhibits
for every `k ≥ 4` a `k`-connected split graph with `tree(G) = k + 2` that is traceable yet
non-Hamiltonian, this completely resolves WOWII Conjecture 199 on the entire class of split
graphs and establishes the exact traceability-vs-Hamiltonicity boundary.

## Proof Architecture (Elementary 3-Stage Cross-Distance Closure)
Assume for contradiction that `G = (K, I)` is a minimum-order non-traceable connected split
graph with `k := vertexConnectivity G`, `m := K.card`, `n := I.card`, and `tree(G) ≤ k + 2`.
From `WOW199.SplitAllKappa` we already have `4 ≤ k`, `2 * k ≤ m`, `k + 3 ≤ n < m`,
`2 * n ≤ m + 2 * k + 1` (Plotkin), `splitNbhdK G K I = K`, and 2-Hall reduction.

1. **Exact Quadratic Cross-Distance Double-Counting & Three `ring` Identities**:
   For any bipartition `K = A ⊔ R` (`a = |A|`, `r = |R|`, `a + r = m`), summing
   `split_symmDiff_bound` over `(x, y) ∈ A × R` gives:
   `∑ u ∈ I, (a_u * (r - b_u) + (a - a_u) * b_u) ≤ a * r * k`.
   Combining with `∑ u ∈ I, a_u ≤ a * (k + 1)` yields the three exact algebraic bounds:
   - 3-branch quadratic lower bound on `φ_λ = Cross(A, R) + λ * E(A, I)` for `λ = min(r, k)`.
   - Pure cross-distance identity `8 * Cross_u = 4 * s_u * (m - s_u) - (a - r)^2 + (2*b_u - 2*a_u + a - r)^2`.
   - Concave-chord identity `s_u * (m - s_u) = k * (m - k) - (D + k - m) * (s_u - k) + (s_u - k) * (D - s_u)`
     valid whenever `∀ u ∈ I, k ≤ d_K(u) ≤ D`.
2. **Stage 1 (`split_linearForest_oneSwap`)**:
   Produces `(A_K, R_K, W)` with `|W| = k`, `m + k + 2 ≤ 2 * n`, and either Case I
   (`c = 0`, `a ≤ 2n - m - 2`, `b_W = 0`) or Case II (`c = 1`, `a ≤ 2n - m - 3`, `b_W ≤ 1`).
   Applying `φ_{min(r, k)}` forces `r < k` (for `k ≥ 11`), `2 * r ≤ k + 4`, `4 * d ≤ k`, and
   `4 * e ≤ k` (for `k ≥ 15`, where `e = m - 2k`, `d = m - n`).
3. **Stage 2 (Single Woodall at `u* = argmax_{u ∈ I} d_K(u)`)**:
   Running `split_woodall_segment_bound` once on `u*` yields `(Y, X)` with `D := d_K(u*) ≤ |X| =: x`.
   Applying `φ_{min(m - x, k)}` (Stage 2a) forces `4 * (x - k) ≤ k`; applying the concave-chord
   pure `Cross(X, K \ X)` bound with `D ≤ x` (Stage 2b) forces `x - k ≤ e` (so `D + k ≤ m`,
   eliminating the concave-chord slope term!) and `4 ≤ e`.
4. **Stage 3 (Pure `Cross(A_K, R_K)` with `D ≤ x ≤ k + e = m - k`)**:
   Plugging `D ≤ m - k` back into Stage 1's `(A_K, R_K, W)` with zero slope gives an immediate
   `nlinarith` contradiction for all `k ≥ 15`, while the 11 remaining small values `4 ≤ k ≤ 14`
   are eliminated by the exact Stage 1 + Stage 2 integer inequalities via kernel `decide`.
-/

@[expose] public section

namespace WOW199

open SimpleGraph

/-! ### Section 1: Exact Quadratic Cross-Distance Double-Counting & Three `ring` Identities -/

section CrossDistanceIdentities

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Exact double-counting bound for the cross-distance between two disjoint subsets `A, R ⊆ K`:
`∑ u ∈ I, (a_u * (|R| - b_u) + (|A| - a_u) * b_u) ≤ |A| * |R| * k`. -/
lemma split_cross_sum_le
    {G : SimpleGraph α} {K I : Finset α} (hS : IsSplitGraph G K I)
    {k : ℕ} (htree : largestInducedTreeSize G ≤ k + 2)
    {A R : Finset α} (hAK : A ⊆ K) (hRK : R ⊆ K) (hdisj : Disjoint A R) :
    open scoped Classical in
    ∑ u ∈ I,
      ((A.filter (G.Adj u)).card * (R.card - (R.filter (G.Adj u)).card) +
       (A.card - (A.filter (G.Adj u)).card) * (R.filter (G.Adj u)).card)
      ≤ A.card * R.card * k := by
  classical
  -- Step 1: Upper bound the double sum over `(x, y) ∈ A × R` via `split_symmDiff_bound`.
  have hupper : ∑ x ∈ A, ∑ y ∈ R,
      (((I.filter (G.Adj x)) \ (I.filter (G.Adj y))).card +
       ((I.filter (G.Adj y)) \ (I.filter (G.Adj x))).card) ≤ A.card * R.card * k := by
    calc ∑ x ∈ A, ∑ y ∈ R,
          (((I.filter (G.Adj x)) \ (I.filter (G.Adj y))).card +
           ((I.filter (G.Adj y)) \ (I.filter (G.Adj x))).card)
        ≤ ∑ _x ∈ A, ∑ _y ∈ R, k :=
          Finset.sum_le_sum (fun x hx => Finset.sum_le_sum (fun y hy =>
            split_symmDiff_bound hS htree (hAK hx) (hRK hy)
              (fun h => Finset.disjoint_left.mp hdisj hx (h ▸ hy))))
      _ = A.card * R.card * k := by simp [Nat.mul_assoc]
  -- Step 2: Show the two sums are EQUAL by swapping summation order!
  have hcomp_card : ∀ (S : Finset α) (u : α),
      S.card - (S.filter (G.Adj u)).card = (S.filter (fun z => ¬G.Adj u z)).card := by
    intro S u
    have h1 := Finset.card_filter_add_card_filter_not (s := S) (p := G.Adj u)
    omega
  have hpart1 : ∑ x ∈ A, ∑ y ∈ R, ((I.filter (G.Adj x)) \ (I.filter (G.Adj y))).card =
      ∑ u ∈ I, (A.filter (G.Adj u)).card * (R.card - (R.filter (G.Adj u)).card) := by
    have hrew : ∀ x ∈ A, ∀ y ∈ R,
        ((I.filter (G.Adj x)) \ (I.filter (G.Adj y))).card =
        ∑ u ∈ I, (if G.Adj u x then 1 else 0) * (if ¬G.Adj u y then 1 else 0) := by
      intro x _ y _
      have heq : (I.filter (G.Adj x)) \ (I.filter (G.Adj y)) =
          I.filter (fun u => G.Adj u x ∧ ¬G.Adj u y) := by
        ext u
        simp only [Finset.mem_sdiff, Finset.mem_filter]
        exact ⟨fun ⟨⟨hu, hxu⟩, hny⟩ => ⟨hu, hxu.symm, fun huy => hny ⟨hu, huy.symm⟩⟩,
          fun ⟨hu, hux, hnuy⟩ => ⟨⟨hu, hux.symm⟩, fun h => hnuy h.2.symm⟩⟩
      rw [heq, Finset.card_filter]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      by_cases h1 : G.Adj u x <;> by_cases h2 : G.Adj u y <;> simp [h1, h2]
    calc ∑ x ∈ A, ∑ y ∈ R, ((I.filter (G.Adj x)) \ (I.filter (G.Adj y))).card
        = ∑ x ∈ A, ∑ y ∈ R, ∑ u ∈ I, (if G.Adj u x then 1 else 0) * (if ¬G.Adj u y then 1 else 0) :=
          Finset.sum_congr rfl (fun x hx => Finset.sum_congr rfl (fun y hy => hrew x hx y hy))
      _ = ∑ x ∈ A, ∑ u ∈ I, ∑ y ∈ R, (if G.Adj u x then 1 else 0) * (if ¬G.Adj u y then 1 else 0) :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ u ∈ I, ∑ x ∈ A, ∑ y ∈ R, (if G.Adj u x then 1 else 0) * (if ¬G.Adj u y then 1 else 0) :=
          Finset.sum_comm
      _ = ∑ u ∈ I, (A.filter (G.Adj u)).card * (R.card - (R.filter (G.Adj u)).card) := by
          refine Finset.sum_congr rfl (fun u _ => ?_)
          rw [hcomp_card R u, Finset.card_filter, Finset.card_filter, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.mul_sum]
  have hpart2 : ∑ x ∈ A, ∑ y ∈ R, ((I.filter (G.Adj y)) \ (I.filter (G.Adj x))).card =
      ∑ u ∈ I, (A.card - (A.filter (G.Adj u)).card) * (R.filter (G.Adj u)).card := by
    have hrew : ∀ x ∈ A, ∀ y ∈ R,
        ((I.filter (G.Adj y)) \ (I.filter (G.Adj x))).card =
        ∑ u ∈ I, (if ¬G.Adj u x then 1 else 0) * (if G.Adj u y then 1 else 0) := by
      intro x _ y _
      have heq : (I.filter (G.Adj y)) \ (I.filter (G.Adj x)) =
          I.filter (fun u => ¬G.Adj u x ∧ G.Adj u y) := by
        ext u
        simp only [Finset.mem_sdiff, Finset.mem_filter]
        exact ⟨fun ⟨⟨hu, hyu⟩, hnx⟩ => ⟨hu, fun hux => hnx ⟨hu, hux.symm⟩, hyu.symm⟩,
          fun ⟨hu, hnux, huy⟩ => ⟨⟨hu, huy.symm⟩, fun h => hnux h.2.symm⟩⟩
      rw [heq, Finset.card_filter]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      by_cases h1 : G.Adj u x <;> by_cases h2 : G.Adj u y <;> simp [h1, h2]
    calc ∑ x ∈ A, ∑ y ∈ R, ((I.filter (G.Adj y)) \ (I.filter (G.Adj x))).card
        = ∑ x ∈ A, ∑ y ∈ R, ∑ u ∈ I, (if ¬G.Adj u x then 1 else 0) * (if G.Adj u y then 1 else 0) :=
          Finset.sum_congr rfl (fun x hx => Finset.sum_congr rfl (fun y hy => hrew x hx y hy))
      _ = ∑ x ∈ A, ∑ u ∈ I, ∑ y ∈ R, (if ¬G.Adj u x then 1 else 0) * (if G.Adj u y then 1 else 0) :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ u ∈ I, ∑ x ∈ A, ∑ y ∈ R, (if ¬G.Adj u x then 1 else 0) * (if G.Adj u y then 1 else 0) :=
          Finset.sum_comm
      _ = ∑ u ∈ I, (A.card - (A.filter (G.Adj u)).card) * (R.filter (G.Adj u)).card := by
          refine Finset.sum_congr rfl (fun u _ => ?_)
          rw [hcomp_card A u, Finset.card_filter, Finset.card_filter, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.mul_sum]
  have hsum_add : ∑ x ∈ A, ∑ y ∈ R,
      (((I.filter (G.Adj x)) \ (I.filter (G.Adj y))).card +
       ((I.filter (G.Adj y)) \ (I.filter (G.Adj x))).card) =
      ∑ u ∈ I,
        ((A.filter (G.Adj u)).card * (R.card - (R.filter (G.Adj u)).card) +
         (A.card - (A.filter (G.Adj u)).card) * (R.filter (G.Adj u)).card) := by
    simp only [Finset.sum_add_distrib, hpart1, hpart2]
  omega

/-- Combined `φ_λ = Cross(A, R) + λ * E(A, I)` integer sum upper bound. -/
lemma split_phi_sum_le_int
    {G : SimpleGraph α} {K I : Finset α} (hS : IsSplitGraph G K I)
    {k : ℕ} (htree : largestInducedTreeSize G ≤ k + 2)
    {A R : Finset α} (hAK : A ⊆ K) (hRK : R ⊆ K) (hdisj : Disjoint A R)
    (lam : ℤ) (hlam : 0 ≤ lam) :
    open scoped Classical in
    ∑ u ∈ I,
      (((A.filter (G.Adj u)).card : ℤ) * ((R.card : ℤ) - ((R.filter (G.Adj u)).card : ℤ)) +
       ((A.card : ℤ) - ((A.filter (G.Adj u)).card : ℤ)) * ((R.filter (G.Adj u)).card : ℤ) +
       lam * ((A.filter (G.Adj u)).card : ℤ))
      ≤ (A.card : ℤ) * (R.card : ℤ) * (k : ℤ) + lam * (A.card : ℤ) * ((k : ℤ) + 1) := by
  classical
  have hcross_nat := split_cross_sum_le hS htree hAK hRK hdisj
  have hcross_int : ∑ u ∈ I,
      (((A.filter (G.Adj u)).card : ℤ) * ((R.card : ℤ) - ((R.filter (G.Adj u)).card : ℤ)) +
       ((A.card : ℤ) - ((A.filter (G.Adj u)).card : ℤ)) * ((R.filter (G.Adj u)).card : ℤ))
      ≤ (A.card : ℤ) * (R.card : ℤ) * (k : ℤ) := by
    have hcast : ((∑ u ∈ I,
        ((A.filter (G.Adj u)).card * (R.card - (R.filter (G.Adj u)).card) +
         (A.card - (A.filter (G.Adj u)).card) * (R.filter (G.Adj u)).card) : ℕ) : ℤ)
        ≤ ((A.card * R.card * k : ℕ) : ℤ) := Int.ofNat_le.mpr hcross_nat
    push_cast at hcast
    convert hcast using 1
    refine Finset.sum_congr rfl (fun u _ => ?_)
    have hleR : (R.filter (G.Adj u)).card ≤ R.card := Finset.card_filter_le _ _
    have hleA : (A.filter (G.Adj u)).card ≤ A.card := Finset.card_filter_le _ _
    rw [Nat.cast_sub hleR, Nat.cast_sub hleA]
  have hedge_nat : ∑ u ∈ I, (A.filter (G.Adj u)).card ≤ A.card * (k + 1) := by
    rw [← split_sum_deg_eq G A I]
    calc ∑ x ∈ A, (I.filter (G.Adj x)).card
        ≤ ∑ _x ∈ A, (k + 1) := Finset.sum_le_sum (fun x hx => split_star_bound hS htree (hAK hx))
      _ = A.card * (k + 1) := by simp
  have hedge_int : ∑ u ∈ I, ((A.filter (G.Adj u)).card : ℤ) ≤ (A.card : ℤ) * ((k : ℤ) + 1) := by
    have h := Int.ofNat_le.mpr hedge_nat
    push_cast at h; exact h
  have hmul : lam * ∑ u ∈ I, ((A.filter (G.Adj u)).card : ℤ) ≤
      lam * ((A.card : ℤ) * ((k : ℤ) + 1)) := mul_le_mul_of_nonneg_left hedge_int hlam
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

/-- Exact 3-branch lower bound for `8 * (2 * b^2 - B * b + C)` on `0 ≤ b ≤ R`. -/
def min8Quad (B C R : ℤ) : ℤ :=
  if B ≤ 0 then 8 * C
  else if 4 * R ≤ B then 8 * (2 * R * R - B * R + C)
  else 8 * C - B * B

lemma min8Quad_le {b B C R : ℤ} (hb0 : 0 ≤ b) (hbR : b ≤ R) :
    min8Quad B C R ≤ 8 * (2 * b * b - B * b + C) := by
  unfold min8Quad
  split_ifs with h1 h2
  · nlinarith
  · have : 0 ≤ (R - b) * (B - 2 * R - 2 * b) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  · nlinarith [sq_nonneg (4 * b - B)]

/-- Pointwise lower bound for `8 * φ_k(a_u, b_u)` when `r ≥ k`. -/
lemma phi_k_lower {a r k a_u b_u : ℤ}
    (ha0 : 0 ≤ a_u) (haa : a_u ≤ a) (hb0 : 0 ≤ b_u) (hbr : b_u ≤ r)
    (hsum : k ≤ a_u + b_u) (hrk : k ≤ r) :
    min (8 * a * k) (min8Quad (r + 3 * k - a) (k * (r + k)) k) ≤
      8 * (a_u * (r - b_u) + (a - a_u) * b_u + k * a_u) := by
  by_cases hbk : k ≤ b_u
  · apply le_trans (min_le_left _ _)
    have h1 : 0 ≤ a_u * (r - b_u) := mul_nonneg ha0 (by linarith)
    have h2 : 0 ≤ (a - a_u) * (b_u - k) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  · apply le_trans (min_le_right _ _)
    have hq := min8Quad_le (b := b_u) (B := r + 3 * k - a) (C := k * (r + k)) (R := k)
      hb0 (by linarith)
    have hstep : 0 ≤ (a_u - (k - b_u)) * (r + k - 2 * b_u) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith

/-- Pointwise lower bound for `8 * φ_r(a_u, b_u)` when `0 ≤ r`. -/
lemma phi_r_lower {a r k a_u b_u : ℤ}
    (hb0 : 0 ≤ b_u) (hbr : b_u ≤ r) (hsum : k ≤ a_u + b_u) :
    min8Quad (2 * k + 2 * r - a) (2 * k * r) r ≤
      8 * (a_u * (r - b_u) + (a - a_u) * b_u + r * a_u) := by
  have hq := min8Quad_le (b := b_u) (B := 2 * k + 2 * r - a) (C := 2 * k * r) (R := r) hb0 hbr
  have hstep : 0 ≤ (a_u - (k - b_u)) * (r - b_u) := mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- Partition-sum lower bound for `8 * φ_k` (`r ≥ k`) over `W ⊆ I` and `I \ W`. -/
lemma split_phi_k_bound
    {G : SimpleGraph α} {K I : Finset α} (hS : IsSplitGraph G K I)
    {k : ℕ} (htree : largestInducedTreeSize G ≤ k + 2)
    (hdegI : open scoped Classical in ∀ u ∈ I, k ≤ (K.filter (G.Adj u)).card)
    {A W : Finset α} (hAK : A ⊆ K) (hWI : W ⊆ I)
    (hrk : k ≤ (K \ A).card) {minW : ℤ}
    (hWlb : open scoped Classical in ∀ u ∈ W,
      let au : ℤ := (A.filter (G.Adj u)).card
      let bu : ℤ := ((K \ A).filter (G.Adj u)).card
      minW ≤ au * (((K \ A).card : ℤ) - bu) + ((A.card : ℤ) - au) * bu + (k : ℤ) * au) :
    let a : ℤ := A.card
    let r : ℤ := (K \ A).card
    let n : ℤ := I.card
    let w : ℤ := W.card
    8 * w * minW + (n - w) * min (8 * a * (k : ℤ)) (min8Quad (r + 3 * (k : ℤ) - a) ((k : ℤ) * (r + (k : ℤ))) (k : ℤ))
      ≤ 8 * a * (k : ℤ) * (r + (k : ℤ) + 1) := by
  classical
  set R := K \ A
  have hdisjAR : Disjoint A R := Finset.disjoint_sdiff
  have hAR_eq : A ∪ R = K := Finset.union_sdiff_of_subset hAK
  have hsum_ub := split_phi_sum_le_int hS htree hAK Finset.sdiff_subset hdisjAR (k : ℤ) (Int.natCast_nonneg k)
  let Z := I \ W
  have hdisjWZ : Disjoint W Z := Finset.disjoint_sdiff
  have hWZ_eq : W ∪ Z = I := Finset.union_sdiff_of_subset hWI
  let f : α → ℤ := fun u =>
    ((A.filter (G.Adj u)).card : ℤ) * ((R.card : ℤ) - ((R.filter (G.Adj u)).card : ℤ)) +
    ((A.card : ℤ) - ((A.filter (G.Adj u)).card : ℤ)) * ((R.filter (G.Adj u)).card : ℤ) +
    (k : ℤ) * ((A.filter (G.Adj u)).card : ℤ)
  have hsplit : ∑ u ∈ I, f u = ∑ u ∈ W, f u + ∑ u ∈ Z, f u := by
    rw [← hWZ_eq, Finset.sum_union hdisjWZ]
  have hWsum : (W.card : ℤ) * minW ≤ ∑ u ∈ W, f u := by
    calc (W.card : ℤ) * minW = ∑ _u ∈ W, minW := by simp
      _ ≤ ∑ u ∈ W, f u := Finset.sum_le_sum (fun u hu => hWlb u hu)
  set mZ := min (8 * (A.card : ℤ) * (k : ℤ))
    (min8Quad ((R.card : ℤ) + 3 * (k : ℤ) - (A.card : ℤ)) ((k : ℤ) * ((R.card : ℤ) + (k : ℤ))) (k : ℤ))
  have hZsum : (Z.card : ℤ) * mZ ≤ 8 * ∑ u ∈ Z, f u := by
    rw [Finset.mul_sum]
    calc (Z.card : ℤ) * mZ = ∑ _u ∈ Z, mZ := by simp
      _ ≤ ∑ u ∈ Z, 8 * f u := Finset.sum_le_sum (fun u hu => by
          have huI : u ∈ I := (Finset.mem_sdiff.mp hu).1
          have hdeg_split : (A.filter (G.Adj u)).card + (R.filter (G.Adj u)).card =
              (K.filter (G.Adj u)).card := by
            rw [← Finset.card_union_of_disjoint (hdisjAR.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
              ← Finset.filter_union, hAR_eq]
          have hdu := hdegI u huI
          have hleA : (A.filter (G.Adj u)).card ≤ A.card := Finset.card_filter_le _ _
          have hleR : (R.filter (G.Adj u)).card ≤ R.card := Finset.card_filter_le _ _
          exact phi_k_lower (Int.natCast_nonneg _) (Int.ofNat_le.mpr hleA)
            (Int.natCast_nonneg _) (Int.ofNat_le.mpr hleR) (by omega) (Int.ofNat_le.mpr hrk))
  have hZcard : (Z.card : ℤ) = (I.card : ℤ) - (W.card : ℤ) := by
    have h1 : Z.card = I.card - W.card := Finset.card_sdiff_of_subset hWI
    have h2 : W.card ≤ I.card := Finset.card_le_card hWI
    rw [h1, Nat.cast_sub h2]
  rw [hZcard] at hZsum
  change ∑ u ∈ I, f u ≤ (A.card : ℤ) * (R.card : ℤ) * (k : ℤ) + (k : ℤ) * (A.card : ℤ) * ((k : ℤ) + 1) at hsum_ub
  linarith

/-- Partition-sum lower bound for `8 * φ_r` over `W ⊆ I` and `I \ W`. -/
lemma split_phi_r_bound
    {G : SimpleGraph α} {K I : Finset α} (hS : IsSplitGraph G K I)
    {k : ℕ} (htree : largestInducedTreeSize G ≤ k + 2)
    (hdegI : open scoped Classical in ∀ u ∈ I, k ≤ (K.filter (G.Adj u)).card)
    {A W : Finset α} (hAK : A ⊆ K) (hWI : W ⊆ I)
    {minW : ℤ}
    (hWlb : open scoped Classical in ∀ u ∈ W,
      let au : ℤ := (A.filter (G.Adj u)).card
      let bu : ℤ := ((K \ A).filter (G.Adj u)).card
      minW ≤ au * (((K \ A).card : ℤ) - bu) + ((A.card : ℤ) - au) * bu + ((K \ A).card : ℤ) * au) :
    let a : ℤ := A.card
    let r : ℤ := (K \ A).card
    let n : ℤ := I.card
    let w : ℤ := W.card
    8 * w * minW + (n - w) * min8Quad (2 * (k : ℤ) + 2 * r - a) (2 * (k : ℤ) * r) r
      ≤ 8 * a * r * (2 * (k : ℤ) + 1) := by
  classical
  set R := K \ A
  have hdisjAR : Disjoint A R := Finset.disjoint_sdiff
  have hAR_eq : A ∪ R = K := Finset.union_sdiff_of_subset hAK
  have hsum_ub := split_phi_sum_le_int hS htree hAK Finset.sdiff_subset hdisjAR (R.card : ℤ) (Int.natCast_nonneg R.card)
  let Z := I \ W
  have hdisjWZ : Disjoint W Z := Finset.disjoint_sdiff
  have hWZ_eq : W ∪ Z = I := Finset.union_sdiff_of_subset hWI
  let f : α → ℤ := fun u =>
    ((A.filter (G.Adj u)).card : ℤ) * ((R.card : ℤ) - ((R.filter (G.Adj u)).card : ℤ)) +
    ((A.card : ℤ) - ((A.filter (G.Adj u)).card : ℤ)) * ((R.filter (G.Adj u)).card : ℤ) +
    (R.card : ℤ) * ((A.filter (G.Adj u)).card : ℤ)
  have hsplit : ∑ u ∈ I, f u = ∑ u ∈ W, f u + ∑ u ∈ Z, f u := by
    rw [← hWZ_eq, Finset.sum_union hdisjWZ]
  have hWsum : (W.card : ℤ) * minW ≤ ∑ u ∈ W, f u := by
    calc (W.card : ℤ) * minW = ∑ _u ∈ W, minW := by simp
      _ ≤ ∑ u ∈ W, f u := Finset.sum_le_sum (fun u hu => hWlb u hu)
  set mZ := min8Quad (2 * (k : ℤ) + 2 * (R.card : ℤ) - (A.card : ℤ)) (2 * (k : ℤ) * (R.card : ℤ)) (R.card : ℤ)
  have hZsum : (Z.card : ℤ) * mZ ≤ 8 * ∑ u ∈ Z, f u := by
    rw [Finset.mul_sum]
    calc (Z.card : ℤ) * mZ = ∑ _u ∈ Z, mZ := by simp
      _ ≤ ∑ u ∈ Z, 8 * f u := Finset.sum_le_sum (fun u hu => by
          have huI : u ∈ I := (Finset.mem_sdiff.mp hu).1
          have hdeg_split : (A.filter (G.Adj u)).card + (R.filter (G.Adj u)).card =
              (K.filter (G.Adj u)).card := by
            rw [← Finset.card_union_of_disjoint (hdisjAR.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
              ← Finset.filter_union, hAR_eq]
          have hdu := hdegI u huI
          have hleR : (R.filter (G.Adj u)).card ≤ R.card := Finset.card_filter_le _ _
          exact phi_r_lower (Int.natCast_nonneg _) (Int.ofNat_le.mpr hleR) (by omega))
  have hZcard : (Z.card : ℤ) = (I.card : ℤ) - (W.card : ℤ) := by
    have h1 : Z.card = I.card - W.card := Finset.card_sdiff_of_subset hWI
    have h2 : W.card ≤ I.card := Finset.card_le_card hWI
    rw [h1, Nat.cast_sub h2]
  rw [hZcard] at hZsum
  change ∑ u ∈ I, f u ≤ (A.card : ℤ) * (R.card : ℤ) * (k : ℤ) + (R.card : ℤ) * (A.card : ℤ) * ((k : ℤ) + 1) at hsum_ub
  linarith

/-- Concave-chord pure `Cross(A, K \ A)` lower bound whenever `∀ u ∈ I, k ≤ d_K(u) ≤ D`. -/
lemma split_cross_concave_chord_bound
    {G : SimpleGraph α} {K I : Finset α} (hS : IsSplitGraph G K I)
    {k D : ℕ} (htree : largestInducedTreeSize G ≤ k + 2)
    (hdegI : open scoped Classical in ∀ u ∈ I, k ≤ (K.filter (G.Adj u)).card)
    (hdegD : open scoped Classical in ∀ u ∈ I, (K.filter (G.Adj u)).card ≤ D)
    {A W : Finset α} (hAK : A ⊆ K) (hWI : W ⊆ I)
    {minW : ℤ}
    (hWlb : open scoped Classical in ∀ u ∈ W,
      let au : ℤ := (A.filter (G.Adj u)).card
      let bu : ℤ := ((K \ A).filter (G.Adj u)).card
      minW ≤ au * (((K \ A).card : ℤ) - bu) + ((A.card : ℤ) - au) * bu) :
    let a : ℤ := A.card
    let r : ℤ := (K \ A).card
    let m : ℤ := K.card
    let n : ℤ := I.card
    let w : ℤ := W.card
    8 * w * minW + (n - w) * (4 * (k : ℤ) * (m - (k : ℤ)) - (a - r) ^ 2) -
      4 * max 0 ((D : ℤ) + (k : ℤ) - m) * (m * ((k : ℤ) + 1) - n * (k : ℤ))
      ≤ 8 * a * r * (k : ℤ) := by
  classical
  set R := K \ A
  have hdisjAR : Disjoint A R := Finset.disjoint_sdiff
  have hAR_eq : A ∪ R = K := Finset.union_sdiff_of_subset hAK
  have hAR_card : (A.card : ℤ) + (R.card : ℤ) = (K.card : ℤ) := by
    have h1 : A.card + R.card = K.card := by
      rw [← Finset.card_union_of_disjoint hdisjAR, hAR_eq]
    omega
  have hsum_ub := split_phi_sum_le_int hS htree hAK Finset.sdiff_subset hdisjAR 0 le_rfl
  let Z := I \ W
  have hdisjWZ : Disjoint W Z := Finset.disjoint_sdiff
  have hWZ_eq : W ∪ Z = I := Finset.union_sdiff_of_subset hWI
  let f : α → ℤ := fun u =>
    ((A.filter (G.Adj u)).card : ℤ) * ((R.card : ℤ) - ((R.filter (G.Adj u)).card : ℤ)) +
    ((A.card : ℤ) - ((A.filter (G.Adj u)).card : ℤ)) * ((R.filter (G.Adj u)).card : ℤ)
  have hsum_ub' : ∑ u ∈ I, f u ≤ (A.card : ℤ) * (R.card : ℤ) * (k : ℤ) := by
    simpa [f] using hsum_ub
  have hsplit : ∑ u ∈ I, f u = ∑ u ∈ W, f u + ∑ u ∈ Z, f u := by
    rw [← hWZ_eq, Finset.sum_union hdisjWZ]
  have hWsum : (W.card : ℤ) * minW ≤ ∑ u ∈ W, f u := by
    calc (W.card : ℤ) * minW = ∑ _u ∈ W, minW := by simp
      _ ≤ ∑ u ∈ W, f u := Finset.sum_le_sum (fun u hu => hWlb u hu)
  set sl : ℤ := max 0 ((D : ℤ) + (k : ℤ) - (K.card : ℤ))
  have hsl0 : 0 ≤ sl := le_max_left 0 _
  have hsl_ge : (D : ℤ) + (k : ℤ) - (K.card : ℤ) ≤ sl := le_max_right 0 _
  -- Pointwise lower bound on `Z`:
  have hZpt : ∀ u ∈ Z,
      4 * (k : ℤ) * ((K.card : ℤ) - (k : ℤ)) - ((A.card : ℤ) - (R.card : ℤ)) ^ 2 -
        4 * sl * (((K.filter (G.Adj u)).card : ℤ) - (k : ℤ)) ≤ 8 * f u := by
    intro u hu
    have huI : u ∈ I := (Finset.mem_sdiff.mp hu).1
    set au : ℤ := ((A.filter (G.Adj u)).card : ℤ)
    set bu : ℤ := ((R.filter (G.Adj u)).card : ℤ)
    set su : ℤ := ((K.filter (G.Adj u)).card : ℤ)
    have hsu_eq : au + bu = su := by
      have h1 : (A.filter (G.Adj u)).card + (R.filter (G.Adj u)).card = (K.filter (G.Adj u)).card := by
        rw [← Finset.card_union_of_disjoint (hdisjAR.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
          ← Finset.filter_union, hAR_eq]
      omega
    have hk_le : (k : ℤ) ≤ su := Int.ofNat_le.mpr (hdegI u huI)
    have hsu_le : su ≤ (D : ℤ) := Int.ofNat_le.mpr (hdegD u huI)
    have hid1 : 8 * f u = 4 * su * ((K.card : ℤ) - su) - ((A.card : ℤ) - (R.card : ℤ)) ^ 2 +
        (2 * bu - 2 * au + (A.card : ℤ) - (R.card : ℤ)) ^ 2 := by
      change 8 * (au * ((R.card : ℤ) - bu) + ((A.card : ℤ) - au) * bu) = _
      rw [← hsu_eq, ← hAR_card]; ring
    have hid2 : su * ((K.card : ℤ) - su) =
        (k : ℤ) * ((K.card : ℤ) - (k : ℤ)) - ((D : ℤ) + (k : ℤ) - (K.card : ℤ)) * (su - (k : ℤ)) +
        (su - (k : ℤ)) * ((D : ℤ) - su) := by ring
    have hsq : 0 ≤ (2 * bu - 2 * au + (A.card : ℤ) - (R.card : ℤ)) ^ 2 := sq_nonneg _
    have hprod : 0 ≤ (su - (k : ℤ)) * ((D : ℤ) - su) := mul_nonneg (by linarith) (by linarith)
    have hlin : ((D : ℤ) + (k : ℤ) - (K.card : ℤ)) * (su - (k : ℤ)) ≤ sl * (su - (k : ℤ)) :=
      mul_le_mul_of_nonneg_right hsl_ge (by linarith)
    linarith
  -- Sum `(s_u - k)` over `Z` is bounded by `m * (k + 1) - n * k`:
  have hexcess : ∑ u ∈ Z, (((K.filter (G.Adj u)).card : ℤ) - (k : ℤ)) ≤
      (K.card : ℤ) * ((k : ℤ) + 1) - (I.card : ℤ) * (k : ℤ) := by
    have hleI : ∑ u ∈ Z, (((K.filter (G.Adj u)).card : ℤ) - (k : ℤ)) ≤
        ∑ u ∈ I, (((K.filter (G.Adj u)).card : ℤ) - (k : ℤ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun u hu _ => by
        have := Int.ofNat_le.mpr (hdegI u hu); linarith)
    have htot_nat : ∑ u ∈ I, (K.filter (G.Adj u)).card ≤ K.card * (k + 1) := by
      rw [← split_sum_deg_eq G K I]
      calc ∑ x ∈ K, (I.filter (G.Adj x)).card
          ≤ ∑ _x ∈ K, (k + 1) := Finset.sum_le_sum (fun x hx => split_star_bound hS htree hx)
        _ = K.card * (k + 1) := by simp
    have htot_int : ∑ u ∈ I, ((K.filter (G.Adj u)).card : ℤ) ≤ (K.card : ℤ) * ((k : ℤ) + 1) := by
      have h := Int.ofNat_le.mpr htot_nat; push_cast at h; exact h
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hleI ⊢
    linarith [hleI, htot_int]
  have hZsum := Finset.sum_le_sum hZpt
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum] at hZsum
  have hZcard : (Z.card : ℤ) = (I.card : ℤ) - (W.card : ℤ) := by
    have h1 : Z.card = I.card - W.card := Finset.card_sdiff_of_subset hWI
    have h2 : W.card ≤ I.card := Finset.card_le_card hWI
    rw [h1, Nat.cast_sub h2]
  rw [hZcard] at hZsum
  have hsl_mul : 4 * sl * ∑ u ∈ Z, (((K.filter (G.Adj u)).card : ℤ) - (k : ℤ)) ≤
      4 * sl * ((K.card : ℤ) * ((k : ℤ) + 1) - (I.card : ℤ) * (k : ℤ)) :=
    mul_le_mul_of_nonneg_left hexcess (by linarith)
  linarith [hsum_ub', hsplit, hWsum, hZsum, hsl_mul]

end CrossDistanceIdentities

/-! ### Section 2: Pure Integer Algebraic Contradiction Engine (All `k ≥ 4`) -/

section ArithEngine

/-- **Lemma 1A**: Rules out `r ≥ k` with `k + 2 * r - e ≥ 4 * k` for ALL `k ≥ 4`. -/
private lemma arith_lemma_1A {k e d r c : ℤ}
    (hk4 : 4 ≤ k) (hc : c = 0 ∨ c = 1) (he0 : 0 ≤ e) (hd1 : 1 ≤ d)
    (he_le : e ≤ 2 * d + 1) (hr_lo : 2 * d + 2 + c ≤ r) (hr_hi : r ≤ k + e + c)
    (hBge : 4 * k ≤ k + 2 * r - e)
    (hS1 : 8 * k * ((r + k) * k - c * (2 * r + k - e - 2)) +
      (k + e - d) * (8 * (2 * k + e - r) * k) ≤ 8 * (2 * k + e - r) * k * (r + k + 1)) : False := by
  have ha_pos : 0 < 2 * k + e - r := by omega
  have hred : (r + k) * k - c * (2 * r + k - e - 2) + (2 * k + e - r) * (e - d - r - 1) ≤ 0 := by
    nlinarith
  have hsub : 2 * (k + e - r) ^ 2 + r * (r - e) + c * (3 * e - 5 * r + 4) ≤ 0 := by
    have h1 : 2 * ((r + k) * k - c * (2 * r + k - e - 2) + (2 * k + e - r) * (e - d - r - 1)) =
        2 * (k + e - r) ^ 2 + r * (r - e) + c * (3 * e - 5 * r + 4) +
        (2 * k + e - r) * (r - 2 * d - 2 - c) := by ring
    have h2 : 0 ≤ (2 * k + e - r) * (r - 2 * d - 2 - c) :=
      mul_nonneg (by omega) (by omega)
    linarith
  rcases hc with rfl | rfl
  · have hre : 1 ≤ r - e := by omega
    have hrk : 4 ≤ r := by omega
    nlinarith [sq_nonneg (k + e - r)]
  · set u := r - e
    have hu2 : 2 ≤ u := by omega
    have huk : u ≤ k + 1 := by omega
    have hru : 3 * k ≤ r + u := by omega
    have hid : 2 * (k + e - r) ^ 2 + r * (r - e) + 1 * (3 * e - 5 * r + 4) =
        2 * (k - u) ^ 2 + (r - 3) * u - 2 * r + 4 := by dsimp [u]; ring
    rw [hid] at hsub
    by_cases hu2' : u = 2
    · rw [hu2'] at hsub; nlinarith only [hk4, hsub]
    · by_cases hu3' : u = 3
      · rw [hu3'] at hsub; nlinarith only [hk4, hru, hu3', hsub]
      · have hu4 : 4 ≤ u := by omega
        have hr2k : 2 * k - 1 ≤ r := by omega
        have hid2 : (r - 3) * u - 2 * r + 4 = (r - 3) * (u - 4) + 2 * r - 8 := by ring
        nlinarith only [hk4, hu4, hr2k, hsub, hid2, sq_nonneg (k - u)]

/-- **Lemma 1B**: Rules out `r ≥ k` with `k + 2 * r - e < 4 * k` for ALL `k ≥ 11`. -/
private lemma arith_lemma_1B {k e d r c : ℤ}
    (hk11 : 11 ≤ k) (hc : c = 0 ∨ c = 1) (he0 : 0 ≤ e)
    (he_le : e ≤ 2 * d + 1) (hr_lo : 2 * d + 2 + c ≤ r) (hr_hi : r ≤ k + e + c)
    (hrk : k ≤ r) (hBlt : k + 2 * r - e < 4 * k)
    (hS1 : 8 * k * ((r + k) * k - c * (2 * r + k - e - 2)) +
      (k + e - d) * (8 * k * (r + k) - (k + 2 * r - e) ^ 2)
      ≤ 8 * (2 * k + e - r) * k * (r + k + 1)) : False := by
  have hmZ_pos : 0 < 8 * k * (r + k) - (k + 2 * r - e) ^ 2 := by
    have hB0 : 0 < k + 2 * r - e := by omega
    have hBsq : (k + 2 * r - e) ^ 2 < (4 * k) ^ 2 := by nlinarith
    nlinarith
  set s := r - k
  set A := k + s - e
  have hs0 : 0 ≤ s := by omega
  have hAlo : 1 + c ≤ A := by omega
  have hAhi : A ≤ k + c := by omega
  have hsA : s + A < 2 * k := by omega
  set P1B0 := 2 * A ^ 3 - A ^ 2 * c + 5 * A ^ 2 * k - 2 * A ^ 2 - 20 * A * c * k -
      4 * A * k ^ 2 + 8 * A * k - 20 * c * k ^ 2 + 32 * c * k + 4 * k ^ 3 - 8 * k ^ 2
  have hP1B_le : P1B0 + s * ((2 * k - A) ^ 2 - s ^ 2 + (k - c - 2) * s +
      4 * k ^ 2 + 2 * A * k + 2 * A ^ 2 - 2 * A * c - 4 * A - 12 * c * k + 8 * k) ≤ 0 := by
    have hid : 2 * (8 * k * ((r + k) * k - c * (2 * r + k - e - 2)) +
        (k + e - d) * (8 * k * (r + k) - (k + 2 * r - e) ^ 2) -
        8 * (2 * k + e - r) * k * (r + k + 1)) =
        P1B0 + s * ((2 * k - A) ^ 2 - s ^ 2 + (k - c - 2) * s +
          4 * k ^ 2 + 2 * A * k + 2 * A ^ 2 - 2 * A * c - 4 * A - 12 * c * k + 8 * k) +
        (r - 2 * d - 2 - c) * (8 * k * (r + k) - (k + 2 * r - e) ^ 2) := by
      dsimp [P1B0, A, s]; ring
    have hrem : 0 ≤ (r - 2 * d - 2 - c) * (8 * k * (r + k) - (k + 2 * r - e) ^ 2) :=
      mul_nonneg (by omega) (by linarith)
    linarith
  have hs_nonneg : 0 ≤ s * ((2 * k - A) ^ 2 - s ^ 2 + (k - c - 2) * s +
      4 * k ^ 2 + 2 * A * k + 2 * A ^ 2 - 2 * A * c - 4 * A - 12 * c * k + 8 * k) := by
    refine mul_nonneg hs0 ?_
    have hsq : 0 ≤ (2 * k - A) ^ 2 - s ^ 2 := by
      have : (2 * k - A) ^ 2 - s ^ 2 = (2 * k - A - s) * (2 * k - A + s) := by ring
      rw [this]; exact mul_nonneg (by omega) (by omega)
    rcases hc with rfl | rfl <;> nlinarith
  have h5P0 : 0 < 5 * P1B0 := by
    have hid5 : 5 * P1B0 = k * (5 * A - 2 * k - 10 * c) ^ 2 +
        5 * A ^ 2 * (2 * A - c - 2) + 40 * A * k +
        16 * k ^ 3 - (140 * c + 40) * k ^ 2 + (160 * c - 100 * c ^ 2) * k := by
      dsimp [P1B0]; ring
    rw [hid5]
    have hsq : 0 ≤ k * (5 * A - 2 * k - 10 * c) ^ 2 := mul_nonneg (by omega) (sq_nonneg _)
    rcases hc with rfl | rfl
    · have hA1 : 0 ≤ 5 * A ^ 2 * (2 * A - 0 - 2) := mul_nonneg (by nlinarith only [sq_nonneg A]) (by omega)
      have hAk : 0 ≤ 40 * A * k := mul_nonneg (by omega) (by omega)
      have hk3 : 0 < 8 * k ^ 2 * (2 * k - 5) := mul_pos (by nlinarith only [hk11]) (by omega)
      nlinarith only [hsq, hA1, hAk, hk3]
    · have hA2 : 0 ≤ 5 * A ^ 2 * (2 * A - 1 - 2) := mul_nonneg (by nlinarith only [sq_nonneg A]) (by omega)
      have hAk : 80 * k ≤ 40 * A * k := by nlinarith only [hk11, hAlo]
      have hcubic : 0 < 4 * k * (4 * k ^ 2 - 45 * k + 35) :=
        mul_pos (by omega) (by nlinarith only [hk11])
      nlinarith only [hsq, hA2, hAk, hcubic]
  linarith

/-- Reduce Stage 1 (`r < k`, `λ = r`) to the branchless single polynomial `P1 ≤ 0`. -/
private lemma arith_stage1_P1 {k e d r c : ℤ}
    (hc : c = 0 ∨ c = 1) (he0 : 0 ≤ e) (hd1 : 1 ≤ d)
    (he_le : e ≤ 2 * d + 1) (hr_lo : 2 * d + 2 + c ≤ r) (hrlt : r < k)
    (hS1 : 8 * k * (2 * r * k - c * (3 * r - e - 2)) +
      (k + e - d) * (16 * k * r - (3 * r - e) ^ 2) ≤ 8 * (2 * k + e - r) * r * (2 * k + 1)) :
    k * (2 * (6 * e * r - r ^ 2 - e ^ 2) - 16 * c * (2 * r - e - 2)) +
      (r - 2 * e - c) * (3 * r - e) ^ 2 - 2 * (r + e) ^ 2 ≤ 0 := by
  have hmZ_pos : 0 < 16 * k * r - (3 * r - e) ^ 2 := by
    have h1 : 0 < 3 * r - e := by omega
    have h2 : 3 * r - e ≤ 3 * r := by omega
    have h3 : (3 * r - e) ^ 2 ≤ 9 * r ^ 2 := by nlinarith
    nlinarith
  have hid : 2 * (8 * k * (2 * r * k - c * (3 * r - e - 2)) +
      (k + e - d) * (16 * k * r - (3 * r - e) ^ 2) - 8 * (2 * k + e - r) * r * (2 * k + 1)) =
      (k * (2 * (6 * e * r - r ^ 2 - e ^ 2) - 16 * c * (2 * r - e - 2)) +
        (r - 2 * e - c) * (3 * r - e) ^ 2 - 2 * (r + e) ^ 2) +
      (r - 2 * d - 2 - c) * (16 * k * r - (3 * r - e) ^ 2) := by ring
  have hrem : 0 ≤ (r - 2 * d - 2 - c) * (16 * k * r - (3 * r - e) ^ 2) :=
    mul_nonneg (by omega) (by linarith)
  linarith

/-- **Lemma 2.0**: When `k ≥ 15`, `r < k`, `4 ≤ e`, and `r ≤ 2 * e + 2`, Stage 1's `P1 > 0`. -/
private lemma arith_lemma_2_small_r {k e r c : ℤ}
    (hk15 : 15 ≤ k) (hc : c = 0 ∨ c = 1) (he4 : 4 ≤ e)
    (hr_lo : e + 1 + c ≤ r) (hr_hi : r ≤ 2 * e + 2) (hrlt : r < k)
    (hP1 : k * (2 * (6 * e * r - r ^ 2 - e ^ 2) - 16 * c * (2 * r - e - 2)) +
      (r - 2 * e - c) * (3 * r - e) ^ 2 - 2 * (r + e) ^ 2 ≤ 0) : False := by
  set TermA := 2 * (6 * e * r - r ^ 2 - e ^ 2) - 16 * c * (2 * r - e - 2)
  set TermB := (r - 2 * e - c) * (3 * r - e) ^ 2 - 2 * (r + e) ^ 2
  have hTermA_pos : 0 < TermA := by
    have hL : 0 < e + 1 - c := by omega
    have hinterp : (e + 1 - c) * TermA =
        2 * (e + 1 - c) * (r - (e + 1 + c)) * (2 * e + 2 - r) +
        (2 * e + 2 - r) * (2 * (6 * e * (e + 1 + c) - (e + 1 + c) ^ 2 - e ^ 2) -
          16 * c * (2 * (e + 1 + c) - e - 2)) +
        (r - (e + 1 + c)) * (2 * (6 * e * (2 * e + 2) - (2 * e + 2) ^ 2 - e ^ 2) -
          16 * c * (2 * (2 * e + 2) - e - 2)) := by dsimp [TermA]; ring
    have hmid : 0 ≤ 2 * (e + 1 - c) * (r - (e + 1 + c)) * (2 * e + 2 - r) :=
      mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
    rcases hc with rfl | rfl
    · have hv1 : 0 < 2 * (6 * e * (e + 1 + 0) - (e + 1 + 0) ^ 2 - e ^ 2) -
          16 * 0 * (2 * (e + 1 + 0) - e - 2) := by nlinarith
      have hv2 : 0 < 2 * (6 * e * (2 * e + 2) - (2 * e + 2) ^ 2 - e ^ 2) -
          16 * 0 * (2 * (2 * e + 2) - e - 2) := by nlinarith
      nlinarith
    · have hv1 : 0 < 2 * (6 * e * (e + 1 + 1) - (e + 1 + 1) ^ 2 - e ^ 2) -
          16 * 1 * (2 * (e + 1 + 1) - e - 2) := by nlinarith
      have hv2 : 0 < 2 * (6 * e * (2 * e + 2) - (2 * e + 2) ^ 2 - e ^ 2) -
          16 * 1 * (2 * (2 * e + 2) - e - 2) := by nlinarith
      nlinarith
  by_cases he6 : 6 ≤ e
  · have hstep : (r + 1) * TermA + TermB ≤ 0 := by nlinarith
    set w := r - (e + 1 + c)
    have hw0 : 0 ≤ w := by omega
    rcases hc with rfl | rfl
    · have hid : (r + 1) * TermA + TermB =
          4 * e ^ 3 + 8 * e ^ 2 + 9 * e + 3 +
          7 * w ^ 3 + w ^ 2 * (9 * e + 17) + w * (8 * e ^ 2 + 18 * e + 13) := by
        dsimp [TermA, TermB, w]; ring
      nlinarith [sq_nonneg w]
    · have hid : (r + 1) * TermA + TermB =
          4 * (e - 6) * (e ^ 2 + 5 * e + 13) + 220 +
          7 * w ^ 3 + w ^ 2 * (9 * e - 3) + w * (8 * (e - 6) * (e + 3) + 48) := by
        dsimp [TermA, TermB, w]; ring
      have h1 : 0 ≤ 4 * (e - 6) * (e ^ 2 + 5 * e + 13) := mul_nonneg (by omega) (by nlinarith)
      have h2 : 0 ≤ 7 * w ^ 3 := mul_nonneg (by norm_num) (by nlinarith)
      have h3 : 0 ≤ w ^ 2 * (9 * e - 3) := mul_nonneg (sq_nonneg w) (by omega)
      have h4 : 0 ≤ w * (8 * (e - 6) * (e + 3) + 48) := mul_nonneg hw0 (by nlinarith)
      linarith
  · have hstep : 15 * TermA + TermB ≤ 0 := by nlinarith
    have he45 : e = 4 ∨ e = 5 := by omega
    rcases he45 with rfl | rfl
    · rcases hc with rfl | rfl
      · have hr_cases : r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 := by omega
        rcases hr_cases with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [TermA, TermB] at hstep
      · have hr_cases : r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 := by omega
        rcases hr_cases with rfl | rfl | rfl | rfl | rfl <;> norm_num [TermA, TermB] at hstep
    · rcases hc with rfl | rfl
      · have hr_cases : r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 := by omega
        rcases hr_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [TermA, TermB] at hstep
      · have hr_cases : r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 := by omega
        rcases hr_cases with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [TermA, TermB] at hstep

/-- **Lemma 2**: From Stage 1 (`r < k`) at `k ≥ 15`, deduce `2 * r ≤ k + 4`, `4 * d ≤ k`,
and `4 * e ≤ k`. -/
private lemma arith_lemma_2_bounds {k e d r c : ℤ}
    (hk15 : 15 ≤ k) (hc : c = 0 ∨ c = 1) (he0 : 0 ≤ e) (hd1 : 1 ≤ d)
    (he_le : e ≤ 2 * d + 1) (hr_lo : 2 * d + 2 + c ≤ r) (hrlt : r < k)
    (hP1 : k * (2 * (6 * e * r - r ^ 2 - e ^ 2) - 16 * c * (2 * r - e - 2)) +
      (r - 2 * e - c) * (3 * r - e) ^ 2 - 2 * (r + e) ^ 2 ≤ 0) :
    2 * r ≤ k + 4 ∧ 4 * d ≤ k ∧ 4 * e ≤ k := by
  set TermA := 2 * (6 * e * r - r ^ 2 - e ^ 2) - 16 * c * (2 * r - e - 2)
  set TermB := (r - 2 * e - c) * (3 * r - e) ^ 2 - 2 * (r + e) ^ 2
  have h2r : 2 * r ≤ k + 4 := by
    by_contra hgt
    have hr10 : 10 ≤ r := by omega
    have hk_le : k ≤ 2 * r - 5 := by omega
    by_cases hApos : 0 < TermA
    · by_cases hre : r ≤ 2 * e + 2
      · exact arith_lemma_2_small_r hk15 hc (by omega) (by omega) hre hrlt hP1
      · have hBpos : 0 < TermB := by
          have h1 : 2 ≤ r - 2 * e - c := by omega
          have h2 : 2 * (3 * r - e) ^ 2 - 2 * (r + e) ^ 2 = 16 * r * (r - e) := by ring
          have h3 : (2 : ℤ) * (3 * r - e) ^ 2 ≤ (r - 2 * e - c) * (3 * r - e) ^ 2 :=
            mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
          nlinarith
        nlinarith
    · have hstep : (2 * r - 5) * TermA + TermB ≤ 0 := by nlinarith
      rcases hc with rfl | rfl
      · have hid : (2 * r - 5) * TermA + TermB =
            7 * r * (e - 4) ^ 2 + r * (5 * r ^ 2 - 112) + 8 * r * (r - e) +
            e ^ 2 * (2 * r - 2 * e + 8) := by dsimp [TermA, TermB]; ring
        have h1 : 0 ≤ 7 * r * (e - 4) ^ 2 := mul_nonneg (by omega) (sq_nonneg _)
        have h2 : 0 < r * (5 * r ^ 2 - 112) := mul_pos (by omega) (by nlinarith)
        have h3 : 0 ≤ 8 * r * (r - e) := mul_nonneg (by omega) (by omega)
        have h4 : 0 ≤ e ^ 2 * (2 * r - 2 * e + 8) := mul_nonneg (sq_nonneg _) (by omega)
        linarith
      · by_cases hr10' : r = 10
        · subst hr10'
          have hid10 : (2 * 10 - 5) * TermA + TermB =
              81 * (e - 2) ^ 2 + 2 * e ^ 2 * (8 - e) + (256 - 16 * e) := by
            dsimp [TermA, TermB]; ring
          have he8 : e ≤ 8 := by omega
          have h1 : 0 ≤ 81 * (e - 2) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
          have h2 : 0 ≤ 2 * e ^ 2 * (8 - e) := mul_nonneg (by nlinarith) (by omega)
          linarith
        · have hr11 : 11 ≤ r := by omega
          have hid11 : (2 * r - 5) * TermA + TermB =
              7 * r * (e - 2) ^ 2 + e ^ 2 * (2 * r - 2 * e + 7) + 2 * r * e +
              80 * (r - 2 - e) + r * (5 * r ^ 2 - 65 * r + 116) := by
            dsimp [TermA, TermB]; ring
          have h1 : 0 ≤ 7 * r * (e - 2) ^ 2 := mul_nonneg (by omega) (sq_nonneg _)
          have h2 : 0 ≤ e ^ 2 * (2 * r - 2 * e + 7) := mul_nonneg (sq_nonneg _) (by omega)
          have h3 : 0 ≤ 2 * r * e := mul_nonneg (by omega) he0
          have h4 : 0 ≤ 80 * (r - 2 - e) := mul_nonneg (by norm_num) (by omega)
          have h5 : 0 < r * (5 * r ^ 2 - 65 * r + 116) := mul_pos (by omega) (by nlinarith)
          linarith
  have h4d : 4 * d ≤ k := by omega
  have h4e : 4 * e ≤ k := by
    by_contra hgt
    exact arith_lemma_2_small_r hk15 hc (by omega) (by omega) (by omega) hrlt hP1
  exact ⟨h2r, h4d, h4e⟩

/-- **Lemma 3 (Stage 2a)**: For `k ≥ 15`, `4 * d ≤ k`, `4 * e ≤ k`, and `t > e`, Woodall's
`φ_{r'}` inequality forces `4 * t ≤ k`. -/
private lemma arith_lemma_3_stage2a {k e d t y : ℤ}
    (hk15 : 15 ≤ k) (he0 : 0 ≤ e) (hd1 : 1 ≤ d) (he_le : e ≤ 2 * d + 1)
    (h4d : 4 * d ≤ k) (h4e : 4 * e ≤ k)
    (hy_lo : 2 * t + 2 + d - e ≤ y) (hy_hi : y ≤ k + t)
    (h2a : 16 * y * k * (k + e - t) +
      (2 * k + e - d - y) * (16 * k * (k + e - t) - (3 * k + 2 * e - 3 * t) ^ 2)
      ≤ 8 * (k + t) * (k + e - t) * (2 * k + 1)) : 4 * t ≤ k := by
  have ht_hi : t ≤ k + e - d - 2 := by omega
  -- Monotonicity in `y` (`coeff of y` is `(3*k + 2*e - 3*t)^2 ≥ 0`)!
  set Q := 10 * t * k - 9 * t ^ 2 - k ^ 2 - 4 * e * k + 12 * e * t - 4 * e ^ 2
  set F4 := -10 * t ^ 2 + 4 * k * t + 6 * k ^ 2 + 16 * e * t - 8 * e ^ 2
  have hP2a_le : 2 * (k + e - d - t - 2) * Q + F4 ≤ 0 := by
    have hid : 16 * y * k * (k + e - t) +
        (2 * k + e - d - y) * (16 * k * (k + e - t) - (3 * k + 2 * e - 3 * t) ^ 2) -
        8 * (k + t) * (k + e - t) * (2 * k + 1) =
        2 * (k + e - d - t - 2) * Q + F4 +
        (y - (2 * t + 2 + d - e)) * (3 * k + 2 * e - 3 * t) ^ 2 := by
      dsimp [Q, F4]; ring
    have hy_rem : 0 ≤ (y - (2 * t + 2 + d - e)) * (3 * k + 2 * e - 3 * t) ^ 2 :=
      mul_nonneg (by omega) (sq_nonneg _)
    linarith
  by_contra hgt
  have h4t : k < 4 * t := by omega
  set U := k + e - d - 2
  set L := 4 * U - k
  have hL_pos : 0 < L := by omega
  have hQ_pos : 0 < Q := by
    have hidQ : 16 * L * Q =
        9 * L * (4 * t - k) * (4 * U - 4 * t) +
        (4 * U - 4 * t) * ((3 * k - 8 * e) * (5 * k + 8 * e)) +
        (4 * t - k) * (16 * (8 * d * k - 9 * d ^ 2 + 6 * d * e - e ^ 2 + 16 * k - 36 * d + 12 * e - 36)) := by
      dsimp [Q, L, U]; ring
    have h1 : 0 ≤ 9 * L * (4 * t - k) * (4 * U - 4 * t) :=
      mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
    have h2 : 0 < (3 * k - 8 * e) * (5 * k + 8 * e) := mul_pos (by omega) (by omega)
    have h3 : 0 < 8 * d * k - 9 * d ^ 2 + 6 * d * e - e ^ 2 + 16 * k - 36 * d + 12 * e - 36 := by
      have ha : 0 < d * (8 * k - 9 * d - 36) := mul_pos (by omega) (by omega)
      have hb : 0 ≤ e * (6 * d + 12 - e) := mul_nonneg he0 (by omega)
      linarith
    have h2' : 0 ≤ (4 * U - 4 * t) * ((3 * k - 8 * e) * (5 * k + 8 * e)) :=
      mul_nonneg (by omega) (by linarith)
    have h3' : 0 < (4 * t - k) * (16 * (8 * d * k - 9 * d ^ 2 + 6 * d * e - e ^ 2 + 16 * k - 36 * d + 12 * e - 36)) :=
      mul_pos (by omega) (by linarith)
    nlinarith only [hL_pos, hidQ, h1, h2', h3']
  have hF4_pos : 0 < F4 := by
    have hidF : 16 * L * F4 =
        10 * L * (4 * t - k) * (4 * U - 4 * t) +
        (4 * U - 4 * t) * (2 * (51 * k ^ 2 + 32 * e * k - 64 * e ^ 2)) +
        (4 * t - k) * (16 * (16 * d * k - 10 * d ^ 2 + 4 * d * e - 2 * e ^ 2 - 40 * d + 8 * e + 32 * k - 40)) := by
      dsimp [F4, L, U]; ring
    have h1 : 0 ≤ 10 * L * (4 * t - k) * (4 * U - 4 * t) :=
      mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
    have h2 : 0 < 51 * k ^ 2 + 32 * e * k - 64 * e ^ 2 := by nlinarith only [hk15, he0, h4e]
    have h3 : 0 < 16 * d * k - 10 * d ^ 2 + 4 * d * e - 2 * e ^ 2 - 40 * d + 8 * e + 32 * k - 40 := by
      have ha : 0 ≤ 2 * e * (2 * d + 4 - e) := mul_nonneg (by omega) (by omega)
      have hb : 0 < d * (16 * k - 10 * d - 40) := mul_pos (by omega) (by omega)
      linarith
    have h2' : 0 ≤ (4 * U - 4 * t) * (2 * (51 * k ^ 2 + 32 * e * k - 64 * e ^ 2)) :=
      mul_nonneg (by omega) (by linarith)
    have h3' : 0 < (4 * t - k) * (16 * (16 * d * k - 10 * d ^ 2 + 4 * d * e - 2 * e ^ 2 - 40 * d + 8 * e + 32 * k - 40)) :=
      mul_pos (by omega) (by linarith)
    nlinarith only [hL_pos, hidF, h1, h2', h3']
  have hterm1 : 0 ≤ 2 * (k + e - d - t - 2) * Q := mul_nonneg (by omega) (by linarith)
  linarith

/-- **Lemma 4 (Stage 2b)**: For `k ≥ 15`, `4 * d ≤ k`, `4 * e ≤ k`, Woodall's concave-chord
pure cross-distance bound (together with Lemma 3 when `t > e`) forces `t ≤ e` AND `4 ≤ e`. -/
private lemma arith_lemma_4_stage2b {k e d t y : ℤ}
    (hk15 : 15 ≤ k) (he0 : 0 ≤ e) (hd1 : 1 ≤ d) (he_le : e ≤ 2 * d + 1)
    (h4d : 4 * d ≤ k) (h4e : 4 * e ≤ k) (ht0 : 0 ≤ t)
    (hy_lo : 2 * t + 2 + d - e ≤ y) (hy_hi : y ≤ k + t)
    (h2a_when_gt : e < t →
      16 * y * k * (k + e - t) +
      (2 * k + e - d - y) * (16 * k * (k + e - t) - (3 * k + 2 * e - 3 * t) ^ 2)
      ≤ 8 * (k + t) * (k + e - t) * (2 * k + 1))
    (h2b : 8 * y * k * (k + e - t) +
      (2 * k + e - d - y) * (4 * k * (k + e) - (2 * t - e) ^ 2) -
      4 * max 0 (t - e) * (k * d + 2 * k + e) ≤ 8 * (k + t) * (k + e - t) * k) :
    t ≤ e ∧ 4 ≤ e := by
  have hte : t ≤ e := by
    by_contra hgt
    have hte' : e < t := by omega
    have h4t : 4 * t ≤ k := arith_lemma_3_stage2a hk15 he0 hd1 he_le h4d h4e hy_lo hy_hi (h2a_when_gt hte')
    have hmax : max 0 (t - e) = t - e := max_eq_right (by omega)
    rw [hmax] at h2b
    set s := t - e
    have hs1 : 1 ≤ s := by omega
    have hred : k * (8 * k * (e + s + 1) - 2 * (4 * d * e + 6 * d * s + e ^ 2 + 8 * e * s + 4 * e + 8 * s ^ 2 + 12 * s)) +
        (2 * d * e ^ 2 + 8 * d * e * s + 8 * d * s ^ 2 + 2 * e ^ 2 * s + 2 * e ^ 2 + 8 * e * s ^ 2 +
          4 * e * s + 8 * s ^ 3 + 8 * s ^ 2) ≤ 0 := by
      have hid : 8 * y * k * (k + e - t) +
          (2 * k + e - d - y) * (4 * k * (k + e) - (2 * t - e) ^ 2) -
          4 * (t - e) * (k * d + 2 * k + e) - 8 * (k + t) * (k + e - t) * k =
          k * (8 * k * (e + s + 1) - 2 * (4 * d * e + 6 * d * s + e ^ 2 + 8 * e * s + 4 * e + 8 * s ^ 2 + 12 * s)) +
          (2 * d * e ^ 2 + 8 * d * e * s + 8 * d * s ^ 2 + 2 * e ^ 2 * s + 2 * e ^ 2 + 8 * e * s ^ 2 +
            4 * e * s + 8 * s ^ 3 + 8 * s ^ 2) +
          (y - (2 * t + 2 + d - e)) * (2 * k + e - 2 * t) ^ 2 := by dsimp [s]; ring
      have hy_rem : 0 ≤ (y - (2 * t + 2 + d - e)) * (2 * k + e - 2 * t) ^ 2 :=
        mul_nonneg (by omega) (sq_nonneg _)
      linarith
    have hk0_pos : 0 ≤ 2 * d * e ^ 2 + 8 * d * e * s + 8 * d * s ^ 2 + 2 * e ^ 2 * s + 2 * e ^ 2 +
        8 * e * s ^ 2 + 4 * e * s + 8 * s ^ 3 + 8 * s ^ 2 := by
      have h1 : 0 ≤ d * e ^ 2 := mul_nonneg (by omega) (sq_nonneg _)
      have h2 : 0 ≤ d * e * s := mul_nonneg (mul_nonneg (by omega) he0) (by omega)
      have h3 : 0 ≤ d * s ^ 2 := mul_nonneg (by omega) (sq_nonneg _)
      have h4 : 0 ≤ e ^ 2 * s := mul_nonneg (sq_nonneg _) (by omega)
      have h5 : 0 ≤ e * s ^ 2 := mul_nonneg he0 (sq_nonneg _)
      have h6 : 0 ≤ s ^ 3 := by nlinarith
      nlinarith
    have hbr_pos : 0 < 8 * k * (e + s + 1) -
        2 * (4 * d * e + 6 * d * s + e ^ 2 + 8 * e * s + 4 * e + 8 * s ^ 2 + 12 * s) := by
      have h1 : 2 * (4 * d * e + 6 * d * s) ≤ 3 * k * (e + s) := by nlinarith
      have h2 : 2 * (e ^ 2 + 8 * e * s + 8 * s ^ 2) ≤ 4 * k * (e + s) := by
        have ha : e ^ 2 + 8 * e * s + 8 * s ^ 2 ≤ 8 * (e + s) ^ 2 := by nlinarith
        have hb : 4 * (e + s) ≤ k := by omega
        nlinarith
      have h3 : 2 * (4 * e + 12 * s) ≤ 6 * k := by omega
      nlinarith
    nlinarith
  have he4 : 4 ≤ e := by
    by_contra hlt
    have he3 : e ≤ 3 := by omega
    have hmax : max 0 (t - e) = 0 := max_eq_left (by omega)
    rw [hmax] at h2b
    have hred : 8 * k ^ 2 * (t + 1) - 2 * k * (4 * d * t + e ^ 2 - 8 * e * t - 4 * e + 8 * t ^ 2 + 8 * t) +
        2 * (2 * t - e) ^ 2 * (d - e + t + 1) ≤ 0 := by
      have hid : 8 * y * k * (k + e - t) +
          (2 * k + e - d - y) * (4 * k * (k + e) - (2 * t - e) ^ 2) -
          4 * 0 * (k * d + 2 * k + e) - 8 * (k + t) * (k + e - t) * k =
          8 * k ^ 2 * (t + 1) - 2 * k * (4 * d * t + e ^ 2 - 8 * e * t - 4 * e + 8 * t ^ 2 + 8 * t) +
          2 * (2 * t - e) ^ 2 * (d - e + t + 1) +
          (y - (2 * t + 2 + d - e)) * (2 * k + e - 2 * t) ^ 2 := by ring
      have hy_rem : 0 ≤ (y - (2 * t + 2 + d - e)) * (2 * k + e - 2 * t) ^ 2 :=
        mul_nonneg (by omega) (sq_nonneg _)
      linarith
    have ht3 : t ≤ 3 := by omega
    have hsq_le : (2 * t - e) ^ 2 ≤ 9 := by nlinarith
    have hlow : -36 ≤ 2 * (2 * t - e) ^ 2 * (d - e + t + 1) := by nlinarith
    have hmid : 0 ≤ 8 * k ^ 2 * t - 2 * k * (4 * d * t + 8 * t ^ 2 + 8 * t) := by
      have h1 : 4 * d * t ≤ k * t := mul_le_mul_of_nonneg_right h4d ht0
      have h2 : 8 * t ^ 2 + 8 * t ≤ 32 * t := by nlinarith
      nlinarith
    have he2 : e ^ 2 ≤ 9 := by nlinarith
    have htop : 1000 < 8 * k ^ 2 - 2 * k * e ^ 2 := by nlinarith
    nlinarith
  exact ⟨hte, he4⟩

/-- **Lemma 5 (Stage 3)**: With `t ≤ e`, `4 ≤ e`, and `2 * e + 3 ≤ r`, pure `Cross(A_K, R_K)`
at `slope = 0` gives an immediate contradiction! -/
private lemma arith_lemma_5_stage3 {k e d r c : ℤ}
    (hk15 : 15 ≤ k) (hc : c = 0 ∨ c = 1) (he4 : 4 ≤ e)
    (hr_lo : 2 * d + 2 + c ≤ r) (hr_ge : 2 * e + 3 ≤ r) (hrlt : r < k)
    (hS3 : 8 * k * (k * r - c * (2 * r - e - 2)) +
      (k + e - d) * (8 * k * r - (2 * r - e) ^ 2) ≤ 8 * (2 * k + e - r) * r * k) : False := by
  have hmZ_pos : 0 < 8 * k * r - (2 * r - e) ^ 2 := by
    have h1 : 0 < 2 * r - e := by omega
    have h2 : 2 * r - e ≤ 2 * r := by omega
    have h3 : (2 * r - e) ^ 2 ≤ 4 * r ^ 2 := by nlinarith
    nlinarith
  have hred : k * (2 * r * (4 * e + 8 - 12 * c) - 2 * e ^ 2 + 16 * c * (e + 2)) +
      (r - 2 * e - c - 2) * (2 * r - e) ^ 2 ≤ 0 := by
    have hid : 2 * (8 * k * (k * r - c * (2 * r - e - 2)) +
        (k + e - d) * (8 * k * r - (2 * r - e) ^ 2) - 8 * (2 * k + e - r) * r * k) =
        k * (2 * r * (4 * e + 8 - 12 * c) - 2 * e ^ 2 + 16 * c * (e + 2)) +
        (r - 2 * e - c - 2) * (2 * r - e) ^ 2 +
        (r - 2 * d - 2 - c) * (8 * k * r - (2 * r - e) ^ 2) := by ring
    have hrem : 0 ≤ (r - 2 * d - 2 - c) * (8 * k * r - (2 * r - e) ^ 2) :=
      mul_nonneg (by omega) (by linarith)
    linarith
  have h2 : 0 ≤ (r - 2 * e - c - 2) * (2 * r - e) ^ 2 := mul_nonneg (by omega) (sq_nonneg _)
  have h1 : 0 < 2 * r * (4 * e + 8 - 12 * c) - 2 * e ^ 2 + 16 * c * (e + 2) := by
    rcases hc with rfl | rfl <;> nlinarith
  nlinarith

/-- **Computable Boolean Checker for `4 ≤ k ≤ 14`** (verified strictly by kernel `decide`,
using ZERO `native_decide` and ZERO extra axioms!). -/
private def stage1SurvivesBool (k e d : ℕ) : Bool :=
  let ki : ℤ := k
  let ei : ℤ := e
  let di : ℤ := d
  let rHi := if k ≥ 11 then k - 1 else 3 * k - 2
  (List.range 2).any fun c =>
    let ci : ℤ := c
    let rLo := 2 * d + 2 + c
    let rMax := min rHi (k + e + c)
    (List.range (rMax + 1)).any fun r =>
      if r < rLo then false
      else
        let ri : ℤ := r
        let a : ℤ := 2 * ki + ei - ri
        if r ≥ k then
          let minW := (ri + ki) * ki - ci * (2 * ri + ki - ei - 2)
          let minZ8 := min (8 * a * ki) (min8Quad (ri + 3 * ki - a) (ki * (ri + ki)) ki)
          decide (8 * ki * minW + (ki + ei - di) * minZ8 ≤ 8 * a * ki * (ri + ki + 1))
        else
          let minW := 2 * ri * ki - ci * (3 * ri - ei - 2)
          let minZ8 := min8Quad (2 * ki + 2 * ri - a) (2 * ki * ri) ri
          decide (8 * ki * minW + (ki + ei - di) * minZ8 ≤ 8 * a * ri * (2 * ki + 1))

private def stage2SurvivesBool (k e d : ℕ) : Bool :=
  let ki : ℤ := k
  let ei : ℤ := e
  let di : ℤ := d
  let n : ℤ := 2 * ki + ei - di
  let tHi := k + e - d - 2
  (List.range (tHi + 1)).any fun t =>
    let ti : ℤ := t
    let x : ℤ := ki + ti
    let rp : ℤ := ki + ei - ti
    if rp ≤ 0 then false
    else
      let yLo : ℕ := max 1 (Int.toNat (2 * ti + 2 + di - ei))
      let yHi : ℕ := k + t
      (List.range (yHi + 1)).any fun y =>
        if y < yLo then false
        else
          let yi : ℤ := y
          let ok2a : Bool :=
            if rp ≥ ki then
              let minZ8 := min (8 * x * ki) (min8Quad (rp + 3 * ki - x) (ki * (rp + ki)) ki)
              decide (8 * yi * ki * (rp + ki) + (n - yi) * minZ8 ≤ 8 * x * ki * (rp + ki + 1))
            else
              let minZ8 := min8Quad (2 * ki + 2 * rp - x) (2 * ki * rp) rp
              decide (16 * yi * ki * rp + (n - yi) * minZ8 ≤ 8 * x * rp * (2 * ki + 1))
          let ok2b : Bool :=
            let sl := max 0 (ti - ei)
            decide (8 * yi * ki * rp + (n - yi) * (4 * ki * (ki + ei) - (2 * ti - ei) ^ 2) -
              4 * sl * (ki * di + 2 * ki + ei) ≤ 8 * x * rp * ki)
          ok2a && ok2b

private def checkSmallK (k : ℕ) : Bool :=
  let dHi := if k ≥ 11 then (k - 3) / 2 else (3 * k - 4) / 2
  (List.range (dHi + 1)).all fun d =>
    if d = 0 then true
    else
      let eHi := min (2 * d + 1) (if k ≥ 11 then k - 2 else 3 * k - 3)
      (List.range (eHi + 1)).all fun e =>
        !(stage1SurvivesBool k e d && stage2SurvivesBool k e d)

private lemma checkSmallK_4 : checkSmallK 4 = true := by decide
private lemma checkSmallK_5 : checkSmallK 5 = true := by decide
private lemma checkSmallK_6 : checkSmallK 6 = true := by decide
private lemma checkSmallK_7 : checkSmallK 7 = true := by decide
private lemma checkSmallK_8 : checkSmallK 8 = true := by decide
private lemma checkSmallK_9 : checkSmallK 9 = true := by decide
private lemma checkSmallK_10 : checkSmallK 10 = true := by decide
private lemma checkSmallK_11 : checkSmallK 11 = true := by decide
private lemma checkSmallK_12 : checkSmallK 12 = true := by decide
private lemma checkSmallK_13 : checkSmallK 13 = true := by decide
private lemma checkSmallK_14 : checkSmallK 14 = true := by decide

private lemma checkSmallK_all {k : ℕ} (hk4 : 4 ≤ k) (hk14 : k ≤ 14) :
    checkSmallK k = true := by
  interval_cases k
  · exact checkSmallK_4
  · exact checkSmallK_5
  · exact checkSmallK_6
  · exact checkSmallK_7
  · exact checkSmallK_8
  · exact checkSmallK_9
  · exact checkSmallK_10
  · exact checkSmallK_11
  · exact checkSmallK_12
  · exact checkSmallK_13
  · exact checkSmallK_14

/-- **Master Pure-Integer Contradiction Theorem (ALL `k ≥ 4` to `∞`)**:
Combines the Stage 1, Stage 2a, Stage 2b, and Stage 3 inequalities into `False` for every `k ≥ 4`. -/
private lemma split_complete_arith_false
    {k e d r c t y : ℕ}
    (hk4 : 4 ≤ k) (hc : c = 0 ∨ c = 1) (hd1 : 1 ≤ d)
    (he_le : e ≤ 2 * d + 1) (hr_lo : 2 * d + 2 + c ≤ r) (hr_hi : r ≤ k + e + c)
    (hr_lt_m : r < 2 * k + e)
    (hrp_pos : t < k + e) (hy1 : 1 ≤ y) (hy_hi : y ≤ k + t)
    (hy_lo : 2 * t + 2 + d ≤ y + e)
    (hS1_ge : k ≤ r →
      8 * (k : ℤ) * (((r : ℤ) + (k : ℤ)) * (k : ℤ) - (c : ℤ) * (2 * (r : ℤ) + (k : ℤ) - (e : ℤ) - 2)) +
      ((k : ℤ) + (e : ℤ) - (d : ℤ)) *
        min (8 * (2 * (k : ℤ) + (e : ℤ) - (r : ℤ)) * (k : ℤ))
            (min8Quad ((r : ℤ) + 3 * (k : ℤ) - (2 * (k : ℤ) + (e : ℤ) - (r : ℤ)))
                      ((k : ℤ) * ((r : ℤ) + (k : ℤ))) (k : ℤ))
      ≤ 8 * (2 * (k : ℤ) + (e : ℤ) - (r : ℤ)) * (k : ℤ) * ((r : ℤ) + (k : ℤ) + 1))
    (hS1_lt : r < k →
      8 * (k : ℤ) * (2 * (r : ℤ) * (k : ℤ) - (c : ℤ) * (3 * (r : ℤ) - (e : ℤ) - 2)) +
      ((k : ℤ) + (e : ℤ) - (d : ℤ)) *
        min8Quad (2 * (k : ℤ) + 2 * (r : ℤ) - (2 * (k : ℤ) + (e : ℤ) - (r : ℤ)))
                 (2 * (k : ℤ) * (r : ℤ)) (r : ℤ)
      ≤ 8 * (2 * (k : ℤ) + (e : ℤ) - (r : ℤ)) * (r : ℤ) * (2 * (k : ℤ) + 1))
    (h2a_ge : t ≤ e →
      8 * (y : ℤ) * (k : ℤ) * ((k : ℤ) + (e : ℤ) - (t : ℤ) + (k : ℤ)) +
      ((2 * (k : ℤ) + (e : ℤ) - (d : ℤ)) - (y : ℤ)) *
        min (8 * ((k : ℤ) + (t : ℤ)) * (k : ℤ))
            (min8Quad (((k : ℤ) + (e : ℤ) - (t : ℤ)) + 3 * (k : ℤ) - ((k : ℤ) + (t : ℤ)))
                      ((k : ℤ) * (((k : ℤ) + (e : ℤ) - (t : ℤ)) + (k : ℤ))) (k : ℤ))
      ≤ 8 * ((k : ℤ) + (t : ℤ)) * (k : ℤ) * (((k : ℤ) + (e : ℤ) - (t : ℤ)) + (k : ℤ) + 1))
    (h2a_lt : e < t →
      16 * (y : ℤ) * (k : ℤ) * ((k : ℤ) + (e : ℤ) - (t : ℤ)) +
      ((2 * (k : ℤ) + (e : ℤ) - (d : ℤ)) - (y : ℤ)) *
        min8Quad (2 * (k : ℤ) + 2 * ((k : ℤ) + (e : ℤ) - (t : ℤ)) - ((k : ℤ) + (t : ℤ)))
                 (2 * (k : ℤ) * ((k : ℤ) + (e : ℤ) - (t : ℤ))) ((k : ℤ) + (e : ℤ) - (t : ℤ))
      ≤ 8 * ((k : ℤ) + (t : ℤ)) * ((k : ℤ) + (e : ℤ) - (t : ℤ)) * (2 * (k : ℤ) + 1))
    (h2b :
      8 * (y : ℤ) * (k : ℤ) * ((k : ℤ) + (e : ℤ) - (t : ℤ)) +
      ((2 * (k : ℤ) + (e : ℤ) - (d : ℤ)) - (y : ℤ)) *
        (4 * (k : ℤ) * ((k : ℤ) + (e : ℤ)) - (2 * (t : ℤ) - (e : ℤ)) ^ 2) -
      4 * max 0 ((t : ℤ) - (e : ℤ)) * ((k : ℤ) * (d : ℤ) + 2 * (k : ℤ) + (e : ℤ))
      ≤ 8 * ((k : ℤ) + (t : ℤ)) * ((k : ℤ) + (e : ℤ) - (t : ℤ)) * (k : ℤ))
    (hS3_slope0 : t ≤ e →
      8 * (k : ℤ) * ((k : ℤ) * (r : ℤ) - (c : ℤ) * (2 * (r : ℤ) - (e : ℤ) - 2)) +
      ((k : ℤ) + (e : ℤ) - (d : ℤ)) * (8 * (k : ℤ) * (r : ℤ) - (2 * (r : ℤ) - (e : ℤ)) ^ 2)
      ≤ 8 * (2 * (k : ℤ) + (e : ℤ) - (r : ℤ)) * (r : ℤ) * (k : ℤ)) : False := by
  have hcZ : (c : ℤ) = 0 ∨ (c : ℤ) = 1 := by rcases hc with rfl | rfl <;> simp
  -- Universal simplification of `min (8*a*k) (min8Quad ...)` when `r ≥ k`:
  -- Note `8*a*k - (8*k*(r+k) - B^2) = (r - k - a)^2 ≥ 0`, so:
  --   if `4*k ≤ B` then min = `8*a*k`, else min = `8*k*(r+k) - B^2`!
  have hS1_ge_simp : k ≤ r →
      (4 * (k : ℤ) ≤ (k : ℤ) + 2 * (r : ℤ) - (e : ℤ) → False) ∧
      ((k : ℤ) + 2 * (r : ℤ) - (e : ℤ) < 4 * (k : ℤ) →
        8 * (k : ℤ) * (((r : ℤ) + (k : ℤ)) * (k : ℤ) - (c : ℤ) * (2 * (r : ℤ) + (k : ℤ) - (e : ℤ) - 2)) +
        ((k : ℤ) + (e : ℤ) - (d : ℤ)) * (8 * (k : ℤ) * ((r : ℤ) + (k : ℤ)) - ((k : ℤ) + 2 * (r : ℤ) - (e : ℤ)) ^ 2)
        ≤ 8 * (2 * (k : ℤ) + (e : ℤ) - (r : ℤ)) * (k : ℤ) * ((r : ℤ) + (k : ℤ) + 1)) := by
    intro hrk
    have h1 := hS1_ge hrk
    set B : ℤ := (r : ℤ) + 3 * (k : ℤ) - (2 * (k : ℤ) + (e : ℤ) - (r : ℤ))
    have hBeq : B = (k : ℤ) + 2 * (r : ℤ) - (e : ℤ) := by dsimp [B]; ring
    have hBpos : 0 < B := by omega
    have hq_simp : min (8 * (2 * (k : ℤ) + (e : ℤ) - (r : ℤ)) * (k : ℤ))
        (min8Quad B ((k : ℤ) * ((r : ℤ) + (k : ℤ))) (k : ℤ)) =
        if 4 * (k : ℤ) ≤ B then 8 * (2 * (k : ℤ) + (e : ℤ) - (r : ℤ)) * (k : ℤ)
        else 8 * ((k : ℤ) * ((r : ℤ) + (k : ℤ))) - B * B := by
      unfold min8Quad
      simp only [show ¬(B ≤ 0) by omega, ↓reduceIte]
      split_ifs with h4
      · have heq : 8 * (2 * (k : ℤ) * (k : ℤ) - B * (k : ℤ) + (k : ℤ) * ((r : ℤ) + (k : ℤ))) =
            8 * (2 * (k : ℤ) + (e : ℤ) - (r : ℤ)) * (k : ℤ) := by rw [hBeq]; ring
        rw [heq, min_self]
      · refine min_eq_right ?_
        have hdiff : 8 * (2 * (k : ℤ) + (e : ℤ) - (r : ℤ)) * (k : ℤ) -
            (8 * ((k : ℤ) * ((r : ℤ) + (k : ℤ))) - B * B) =
            (2 * (r : ℤ) - 3 * (k : ℤ) - (e : ℤ)) ^ 2 := by rw [hBeq]; ring
        nlinarith only [hdiff, sq_nonneg (2 * (r : ℤ) - 3 * (k : ℤ) - (e : ℤ))]
    rw [hq_simp] at h1
    constructor
    · intro h4
      simp only [show 4 * (k : ℤ) ≤ B by omega, ↓reduceIte] at h1
      exact arith_lemma_1A (by omega) hcZ (Int.natCast_nonneg e) (by omega)
        (by omega) (by omega) (by omega) h4 h1
    · intro hlt
      simp only [show ¬(4 * (k : ℤ) ≤ B) by omega, ↓reduceIte] at h1
      have hid : 8 * ((k : ℤ) * ((r : ℤ) + (k : ℤ))) - B * B =
          8 * (k : ℤ) * ((r : ℤ) + (k : ℤ)) - ((k : ℤ) + 2 * (r : ℤ) - (e : ℤ)) ^ 2 := by
        rw [hBeq]; ring
      rwa [hid] at h1
  -- Universal simplification of Stage 1 (`r < k`): `0 < 3*r - e < 4*r`!
  have hS1_lt_simp : r < k →
      8 * (k : ℤ) * (2 * (r : ℤ) * (k : ℤ) - (c : ℤ) * (3 * (r : ℤ) - (e : ℤ) - 2)) +
      ((k : ℤ) + (e : ℤ) - (d : ℤ)) * (16 * (k : ℤ) * (r : ℤ) - (3 * (r : ℤ) - (e : ℤ)) ^ 2)
      ≤ 8 * (2 * (k : ℤ) + (e : ℤ) - (r : ℤ)) * (r : ℤ) * (2 * (k : ℤ) + 1) := by
    intro hrlt
    have h1 := hS1_lt hrlt
    have hB_eq : 2 * (k : ℤ) + 2 * (r : ℤ) - (2 * (k : ℤ) + (e : ℤ) - (r : ℤ)) = 3 * (r : ℤ) - (e : ℤ) := by ring
    rw [hB_eq] at h1
    unfold min8Quad at h1
    simp only [show ¬(3 * (r : ℤ) - (e : ℤ) ≤ 0) by omega,
      show ¬(4 * (r : ℤ) ≤ 3 * (r : ℤ) - (e : ℤ)) by omega, ↓reduceIte] at h1
    have hid : 8 * (2 * (k : ℤ) * (r : ℤ)) - (3 * (r : ℤ) - (e : ℤ)) * (3 * (r : ℤ) - (e : ℤ)) =
        16 * (k : ℤ) * (r : ℤ) - (3 * (r : ℤ) - (e : ℤ)) ^ 2 := by ring
    rwa [hid] at h1
  -- Universal rule-out of `k ≤ r` when `11 ≤ k`!
  have hr_lt_of_11 : 11 ≤ k → r < k := by
    intro hk11
    by_contra hge
    have hrk : k ≤ r := by omega
    by_cases h4 : 4 * (k : ℤ) ≤ (k : ℤ) + 2 * (r : ℤ) - (e : ℤ)
    · exact (hS1_ge_simp hrk).1 h4
    · exact arith_lemma_1B (by omega) hcZ (Int.natCast_nonneg e)
        (by omega) (by omega) (by omega) (by omega) (by omega) ((hS1_ge_simp hrk).2 (by omega))
  -- Split: `15 ≤ k` (100% symbolic `nlinarith`) vs `4 ≤ k ≤ 14` (kernel `decide`)!
  by_cases hk15 : 15 ≤ k
  · have hrlt : r < k := hr_lt_of_11 (by omega)
    have hP1 := arith_stage1_P1 (k := k) (e := e) (d := d) (r := r) (c := c)
      hcZ (Int.natCast_nonneg e) (by omega) (by omega) (by omega) (by omega) (hS1_lt_simp hrlt)
    obtain ⟨_, h4d, h4e⟩ := arith_lemma_2_bounds (k := k) (e := e) (d := d) (r := r) (c := c)
      (by omega) hcZ (Int.natCast_nonneg e) (by omega) (by omega) (by omega) (by omega) hP1
    have h2a_simp : (e : ℤ) < (t : ℤ) →
        16 * (y : ℤ) * (k : ℤ) * ((k : ℤ) + (e : ℤ) - (t : ℤ)) +
        (2 * (k : ℤ) + (e : ℤ) - (d : ℤ) - (y : ℤ)) *
          (16 * (k : ℤ) * ((k : ℤ) + (e : ℤ) - (t : ℤ)) - (3 * (k : ℤ) + 2 * (e : ℤ) - 3 * (t : ℤ)) ^ 2)
        ≤ 8 * ((k : ℤ) + (t : ℤ)) * ((k : ℤ) + (e : ℤ) - (t : ℤ)) * (2 * (k : ℤ) + 1) := by
      intro hte
      have h1 := h2a_lt (by omega)
      have hBeq : 2 * (k : ℤ) + 2 * ((k : ℤ) + (e : ℤ) - (t : ℤ)) - ((k : ℤ) + (t : ℤ)) =
          3 * (k : ℤ) + 2 * (e : ℤ) - 3 * (t : ℤ) := by ring
      rw [hBeq] at h1
      unfold min8Quad at h1
      have hB2_pos : ¬(3 * (k : ℤ) + 2 * (e : ℤ) - 3 * (t : ℤ) ≤ 0) := by omega
      have hB2_lt : ¬(4 * ((k : ℤ) + (e : ℤ) - (t : ℤ)) ≤ 3 * (k : ℤ) + 2 * (e : ℤ) - 3 * (t : ℤ)) := by omega
      simp only [hB2_pos, hB2_lt, ↓reduceIte] at h1
      have hid : 8 * (2 * (k : ℤ) * ((k : ℤ) + (e : ℤ) - (t : ℤ))) -
          (3 * (k : ℤ) + 2 * (e : ℤ) - 3 * (t : ℤ)) * (3 * (k : ℤ) + 2 * (e : ℤ) - 3 * (t : ℤ)) =
          16 * (k : ℤ) * ((k : ℤ) + (e : ℤ) - (t : ℤ)) - (3 * (k : ℤ) + 2 * (e : ℤ) - 3 * (t : ℤ)) ^ 2 := by ring
      rwa [hid] at h1
    obtain ⟨hte, he4⟩ := arith_lemma_4_stage2b (k := k) (e := e) (d := d) (t := t) (y := y)
      (by omega) (Int.natCast_nonneg e) (by omega)
      (by omega) h4d h4e (Int.natCast_nonneg t) (by omega) (by omega) h2a_simp h2b
    have hr_ge : 2 * (e : ℤ) + 3 ≤ (r : ℤ) := by
      by_contra hlt
      exact arith_lemma_2_small_r (k := k) (e := e) (r := r) (c := c)
        (by omega) hcZ he4 (by omega) (by omega) (by omega) hP1
    exact arith_lemma_5_stage3 (k := k) (e := e) (d := d) (r := r) (c := c)
      (by omega) hcZ he4 (by omega) hr_ge (by omega)
      (hS3_slope0 (by omega))
  · -- Small `4 ≤ k ≤ 14`: deduce explicit bounds on `(d, e, r)` and apply `checkSmallK_all`!
    have hk14 : k ≤ 14 := by omega
    have hr_ub : r ≤ if k ≥ 11 then k - 1 else 3 * k - 2 := by
      split_ifs with hk11
      · have := hr_lt_of_11 hk11; omega
      · by_cases hrk : k ≤ r
        · have hnot4 : ¬(4 * (k : ℤ) ≤ (k : ℤ) + 2 * (r : ℤ) - (e : ℤ)) := (hS1_ge_simp hrk).1
          omega
        · omega
    have hd_ub : d ≤ if k ≥ 11 then (k - 3) / 2 else (3 * k - 4) / 2 := by
      split_ifs at hr_ub ⊢ <;> omega
    have he_ub : e ≤ min (2 * d + 1) (if k ≥ 11 then k - 2 else 3 * k - 3) := by
      split_ifs at hr_ub ⊢ <;> omega
    have hchk := checkSmallK_all hk4 hk14
    unfold checkSmallK at hchk
    rw [List.all_eq_true] at hchk
    have hd_in : d ∈ List.range ((if k ≥ 11 then (k - 3) / 2 else (3 * k - 4) / 2) + 1) :=
      List.mem_range.mpr (by omega)
    have hchk_d := hchk d hd_in
    simp only [show ¬(d = 0) by omega, ↓reduceIte, List.all_eq_true] at hchk_d
    have he_in : e ∈ List.range (min (2 * d + 1) (if k ≥ 11 then k - 2 else 3 * k - 3) + 1) :=
      List.mem_range.mpr (by omega)
    have hchk_e := hchk_d e he_in
    -- Prove BOTH `stage1SurvivesBool k e d = true` AND `stage2SurvivesBool k e d = true`!
    have hS1_true : stage1SurvivesBool k e d = true := by
      unfold stage1SurvivesBool
      rw [List.any_eq_true]
      refine ⟨c, List.mem_range.mpr (by omega), ?_⟩
      rw [List.any_eq_true]
      refine ⟨r, List.mem_range.mpr (by omega), ?_⟩
      simp only [show ¬(r < 2 * d + 2 + c) by omega, ↓reduceIte]
      split_ifs with hrk
      · exact decide_eq_true (hS1_ge hrk)
      · exact decide_eq_true (hS1_lt (by omega))
    have hS2_true : stage2SurvivesBool k e d = true := by
      unfold stage2SurvivesBool
      rw [List.any_eq_true]
      refine ⟨t, List.mem_range.mpr (by omega), ?_⟩
      simp only [show ¬((k : ℤ) + (e : ℤ) - (t : ℤ) ≤ 0) by omega, ↓reduceIte]
      rw [List.any_eq_true]
      refine ⟨y, List.mem_range.mpr (by omega), ?_⟩
      have hy_ge_lo : ¬(y < max 1 (Int.toNat (2 * (t : ℤ) + 2 + (d : ℤ) - (e : ℤ)))) := by omega
      simp only [hy_ge_lo, ↓reduceIte, Bool.and_eq_true]
      refine ⟨?_, decide_eq_true h2b⟩
      split_ifs with hrpge
      · exact decide_eq_true (h2a_ge (by omega))
      · exact decide_eq_true (h2a_lt (by omega))
    simp [hS1_true, hS2_true] at hchk_e

end ArithEngine

/-! ### Section 3: Master Headline Theorem — Complete All-`κ` Split-Graph Resolution -/

/-- **COMPLETE ALL-`κ` SPLIT-GRAPH RESOLUTION OF WOWII CONJECTURE 199 (`split_wow199_complete`)**:
For **every** `κ(G) ≥ 1`, every finite connected split graph `G = (K, I)` satisfying
`largestInducedTreeSize G - 2 ≤ vertexConnectivity G` has a Hamiltonian path! -/
theorem split_wow199_complete
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) {K I : Finset α}
    (hS : IsSplitGraph G K I)
    (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) :
    HasHamiltonianPath G := by
  suffices h : ∀ (N : ℕ) {β : Type _} [Fintype β] [DecidableEq β] [Nontrivial β]
      (H : SimpleGraph β) (K' I' : Finset β),
      Fintype.card β = N → IsSplitGraph H K' I' → H.Connected →
      largestInducedTreeSize H - 2 ≤ vertexConnectivity H →
      HasHamiltonianPath H from
    h (Fintype.card α) G K I rfl hS hconn hκ
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro β _ _ _ H K' I' hcard hS' hconn' hκ'
    classical
    by_contra hnoham
    have hmin : ∀ (S : Set β) [Fintype ↥S] [DecidableEq ↥S] [Nontrivial ↥S]
        (Ks Is : Finset ↥S),
        IsSplitGraph (H.induce S) Ks Is → (H.induce S).Connected →
        Fintype.card ↥S < Fintype.card β → Is.card ≤ I'.card →
        vertexConnectivity H ≤ vertexConnectivity (H.induce S) →
        largestInducedTreeSize (H.induce S) ≤ vertexConnectivity H + 2 →
        HasHamiltonianPath (H.induce S) := by
      intro S _ _ _ Ks Is hSsub hconn_sub hlt _ hκ_sub htree_sub
      exact ih (Fintype.card ↥S) (by omega) (H.induce S) Ks Is rfl hSsub hconn_sub (by omega)
    set k := vertexConnectivity H
    have hk1 : 1 ≤ k := one_le_vertexConnectivity_of_connected hconn'
    have htree : largestInducedTreeSize H ≤ k + 2 := by omega
    -- Base bounds from `SplitAllKappa.lean`:
    obtain ⟨hk4, hK2k, hIge, hIK, hplot, _⟩ :=
      split_minimal_obstruction hS' hconn' hκ' hnoham hmin
    have hI2 : 2 ≤ I'.card := by omega
    have hdegI : ∀ u ∈ I', k ≤ (K'.filter (H.Adj u)).card :=
      fun u hu => split_vertexConnectivity_le_deg hS' hI2 hu
    obtain ⟨hNKI, h2Hall⟩ := split_twoHall_reduction hS' hconn' hκ' hI2 hIK hnoham hmin
    -- Stage 1: Linear-Forest 1-Swap Theorem!
    obtain ⟨A_K, hAK_sub, W, hWI, hWcard, hK_k_le_2I, hCases⟩ :=
      split_linearForest_oneSwap hS' hdegI hNKI h2Hall hnoham
    -- Stage 2: Pick `u* ∈ I'` maximizing `d_K(u)`, delete `u*`, and run Woodall ONCE!
    have hI_ne : I'.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u_star, hu_starI, hu_star_max⟩ :=
      Finset.exists_max_image I' (fun u => (K'.filter (H.Adj u)).card) hI_ne
    -- Obtain `HasHamiltonianPath (H.induce ({u_star}ᶜ : Set β))` via minimality `hmin`:
    let S₀ : Set β := ((K' ∪ I'.erase u_star : Finset β) : Set β)
    have hS₀eq : S₀ = ({u_star}ᶜ : Set β) := by
      ext v
      simp only [S₀, Finset.mem_coe, Finset.mem_union, Finset.mem_erase, Set.mem_compl_iff,
        Set.mem_singleton_iff]
      rcases hS'.mem_K_or_I v with hvK | hvI
      · exact ⟨fun _ heq => hS'.not_mem_I_of_mem_K hvK (heq ▸ hu_starI), fun _ => Or.inl hvK⟩
      · exact ⟨fun h => by rcases h with hK | ⟨hne', _⟩; exact (hS'.not_mem_K_of_mem_I hvI hK).elim; exact hne',
          fun hne' => Or.inr ⟨hne', hvI⟩⟩
    obtain ⟨hS₀sub', hK₀sub_c, hI₀sub_c⟩ :=
      isSplitGraph_induce_union hS' Finset.Subset.rfl (Finset.erase_subset u_star I')
    let K₀sub : Finset ↥S₀ := Finset.univ.filter (fun v => v.1 ∈ K')
    let I₀sub : Finset ↥S₀ := Finset.univ.filter (fun v => v.1 ∈ I'.erase u_star)
    have hS₀sub : IsSplitGraph (H.induce S₀) K₀sub I₀sub := hS₀sub'
    change K₀sub.card = K'.card at hK₀sub_c
    change I₀sub.card = (I'.erase u_star).card at hI₀sub_c
    have hS₀_card : Fintype.card ↥S₀ = K₀sub.card + I₀sub.card := hS₀sub.card_add.symm
    have hcard₀_lt : Fintype.card ↥S₀ < Fintype.card β := by
      have h2 := hS'.card_add
      have h3 := Finset.card_erase_of_mem hu_starI
      omega
    have : Nontrivial ↥S₀ := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hdeg₀ : ∀ u ∈ I₀sub, k ≤ (K₀sub.filter ((H.induce S₀).Adj u)).card := by
      intro u hu
      have huI : u.1 ∈ I' := Finset.mem_of_mem_erase (Finset.mem_filter.mp hu).2
      have hceq : (K₀sub.filter ((H.induce S₀).Adj u)).card = (K'.filter (H.Adj u.1)).card := by
        refine Finset.card_bij (fun x _ => x.1)
          (fun x hx => Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2, (Finset.mem_filter.mp hx).2⟩)
          (fun a _ b _ hab => Subtype.ext hab)
          (fun y hy => ⟨⟨y, Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_filter.mp hy).1)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).1⟩,
              (Finset.mem_filter.mp hy).2⟩, rfl⟩)
      rw [hceq]; exact hdegI u.1 huI
    obtain ⟨hconn₀, hκ₀⟩ := split_connected_and_kappa_ge hS₀sub hk1 hdeg₀ (by omega)
    have hham_del : HasHamiltonianPath (H.induce ({u_star}ᶜ : Set β)) := by
      rw [← hS₀eq]
      exact hmin S₀ K₀sub I₀sub hS₀sub hconn₀ hcard₀_lt
        (by rw [hI₀sub_c]; exact Finset.card_le_card (Finset.erase_subset u_star I')) hκ₀
        ((largestInducedTreeSize_induce_le H S₀).trans htree)
    obtain ⟨Y, hYI, hu_starY, hXlt, hseg⟩ :=
      split_woodall_segment_bound hS' hI2 hIK hnoham hu_starI hham_del
    set X := splitNbhdK H K' Y
    have hXsub : X ⊆ K' := splitNbhdK_subset H K' Y
    have hY1 : 1 ≤ Y.card := Finset.card_pos.mpr ⟨u_star, hu_starY⟩
    have hYleX : Y.card ≤ X.card := (split_wow199_universal_toughness hS' hconn' hκ' Y hYI).2 hXlt
    -- EVERY `u ∈ I'` has `d_K(u) ≤ d_K(u*) ≤ X.card`!!
    have hdeg_le_X : ∀ u ∈ I', (K'.filter (H.Adj u)).card ≤ X.card := by
      intro u hu
      have h1 : (K'.filter (H.Adj u)).card ≤ (K'.filter (H.Adj u_star)).card := hu_star_max u hu
      have hsub : K'.filter (H.Adj u_star) ⊆ X := fun x hx =>
        mem_splitNbhdK.mpr ⟨(Finset.mem_filter.mp hx).1, u_star, hu_starY, (Finset.mem_filter.mp hx).2⟩
      exact le_trans h1 (Finset.card_le_card hsub)
    have hXk : k ≤ X.card := le_trans (hdegI u_star hu_starI) (hdeg_le_X u_star hu_starI)
    -- Every `u ∈ Y` has `0` neighbors in `K' \ X`!
    have hY_noR : ∀ u ∈ Y, ((K' \ X).filter (H.Adj u)).card = 0 := by
      intro u hu
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx hadj
      exact (Finset.mem_sdiff.mp hx).2 (mem_splitNbhdK.mpr ⟨(Finset.mem_sdiff.mp hx).1, u, hu, hadj⟩)
    -- Set canonical parameters `e, d, r, t, y`:
    set e := K'.card - 2 * k
    set d := K'.card - I'.card
    set r := (K' \ A_K).card
    set t := X.card - k
    set y := Y.card
    have hKeq : (K'.card : ℤ) = 2 * (k : ℤ) + (e : ℤ) := by omega
    have hIeq : (I'.card : ℤ) = 2 * (k : ℤ) + (e : ℤ) - (d : ℤ) := by omega
    have hAKeq : (A_K.card : ℤ) = 2 * (k : ℤ) + (e : ℤ) - (r : ℤ) := by
      have h1 : r = K'.card - A_K.card := Finset.card_sdiff_of_subset hAK_sub
      have h2 : A_K.card ≤ K'.card := Finset.card_le_card hAK_sub
      omega
    have hXeq : (X.card : ℤ) = (k : ℤ) + (t : ℤ) := by omega
    have hR'eq : ((K' \ X).card : ℤ) = (k : ℤ) + (e : ℤ) - (t : ℤ) := by
      have h1 : (K' \ X).card = K'.card - X.card := Finset.card_sdiff_of_subset hXsub
      omega
    have hd1 : 1 ≤ d := by omega
    have he_le : e ≤ 2 * d + 1 := by omega
    have hrp_pos : t < k + e := by omega
    have hy_lo : 2 * t + 2 + d ≤ y + e := by omega
    -- Stage 2a & Stage 2b bounds on `(Y, X)` (identical for both Case I and Case II!):
    have h2a_ge : t ≤ e →
        8 * (y : ℤ) * (k : ℤ) * ((k : ℤ) + (e : ℤ) - (t : ℤ) + (k : ℤ)) +
        ((2 * (k : ℤ) + (e : ℤ) - (d : ℤ)) - (y : ℤ)) *
          min (8 * ((k : ℤ) + (t : ℤ)) * (k : ℤ))
              (min8Quad (((k : ℤ) + (e : ℤ) - (t : ℤ)) + 3 * (k : ℤ) - ((k : ℤ) + (t : ℤ)))
                        ((k : ℤ) * (((k : ℤ) + (e : ℤ) - (t : ℤ)) + (k : ℤ))) (k : ℤ))
        ≤ 8 * ((k : ℤ) + (t : ℤ)) * (k : ℤ) * (((k : ℤ) + (e : ℤ) - (t : ℤ)) + (k : ℤ) + 1) := by
      intro hte
      have hr'k : k ≤ (K' \ X).card := by omega
      have hWlb : ∀ u ∈ Y,
          (k : ℤ) * (((K' \ X).card : ℤ) + (k : ℤ)) ≤
          ((X.filter (H.Adj u)).card : ℤ) * (((K' \ X).card : ℤ) - ((K' \ X).filter (H.Adj u)).card) +
          ((X.card : ℤ) - ((X.filter (H.Adj u)).card : ℤ)) * ((K' \ X).filter (H.Adj u)).card +
          (k : ℤ) * ((X.filter (H.Adj u)).card : ℤ) := by
        intro u hu
        have hb0 : ((K' \ X).filter (H.Adj u)).card = 0 := hY_noR u hu
        have ha_ge : k ≤ (X.filter (H.Adj u)).card := by
          have h1 : (X.filter (H.Adj u)).card + ((K' \ X).filter (H.Adj u)).card =
              (K'.filter (H.Adj u)).card := by
            rw [← Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono
              (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
              ← Finset.filter_union, Finset.union_sdiff_of_subset hXsub]
          have := hdegI u (hYI hu); omega
        simp only [hb0, Nat.cast_zero, sub_zero, mul_zero, add_zero]
        nlinarith only [Int.ofNat_le.mpr ha_ge, Int.natCast_nonneg (K' \ X).card, Int.natCast_nonneg k]
      have h := split_phi_k_bound hS' htree hdegI hXsub hYI hr'k hWlb
      dsimp only at h
      rw [hXeq, hR'eq, hIeq] at h
      have hmul_eq : 8 * (y : ℤ) * ((k : ℤ) * ((k : ℤ) + (e : ℤ) - (t : ℤ) + (k : ℤ))) =
          8 * (y : ℤ) * (k : ℤ) * ((k : ℤ) + (e : ℤ) - (t : ℤ) + (k : ℤ)) := by ring
      rwa [hmul_eq] at h
    have h2a_lt : e < t →
        16 * (y : ℤ) * (k : ℤ) * ((k : ℤ) + (e : ℤ) - (t : ℤ)) +
        ((2 * (k : ℤ) + (e : ℤ) - (d : ℤ)) - (y : ℤ)) *
          min8Quad (2 * (k : ℤ) + 2 * ((k : ℤ) + (e : ℤ) - (t : ℤ)) - ((k : ℤ) + (t : ℤ)))
                   (2 * (k : ℤ) * ((k : ℤ) + (e : ℤ) - (t : ℤ))) ((k : ℤ) + (e : ℤ) - (t : ℤ))
        ≤ 8 * ((k : ℤ) + (t : ℤ)) * ((k : ℤ) + (e : ℤ) - (t : ℤ)) * (2 * (k : ℤ) + 1) := by
      intro _
      have hWlb : ∀ u ∈ Y,
          2 * (k : ℤ) * ((K' \ X).card : ℤ) ≤
          ((X.filter (H.Adj u)).card : ℤ) * (((K' \ X).card : ℤ) - ((K' \ X).filter (H.Adj u)).card) +
          ((X.card : ℤ) - ((X.filter (H.Adj u)).card : ℤ)) * ((K' \ X).filter (H.Adj u)).card +
          ((K' \ X).card : ℤ) * ((X.filter (H.Adj u)).card : ℤ) := by
        intro u hu
        have hb0 : ((K' \ X).filter (H.Adj u)).card = 0 := hY_noR u hu
        have ha_ge : k ≤ (X.filter (H.Adj u)).card := by
          have h1 : (X.filter (H.Adj u)).card + ((K' \ X).filter (H.Adj u)).card =
              (K'.filter (H.Adj u)).card := by
            rw [← Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono
              (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
              ← Finset.filter_union, Finset.union_sdiff_of_subset hXsub]
          have := hdegI u (hYI hu); omega
        simp only [hb0, Nat.cast_zero, sub_zero, mul_zero, add_zero]
        nlinarith only [Int.ofNat_le.mpr ha_ge, Int.natCast_nonneg (K' \ X).card]
      have h := split_phi_r_bound hS' htree hdegI hXsub hYI hWlb
      dsimp only at h
      rw [hXeq, hR'eq, hIeq] at h
      have hmul_eq : 8 * (y : ℤ) * (2 * (k : ℤ) * ((k : ℤ) + (e : ℤ) - (t : ℤ))) =
          16 * (y : ℤ) * (k : ℤ) * ((k : ℤ) + (e : ℤ) - (t : ℤ)) := by ring
      rwa [hmul_eq] at h
    have h2b :
        8 * (y : ℤ) * (k : ℤ) * ((k : ℤ) + (e : ℤ) - (t : ℤ)) +
        ((2 * (k : ℤ) + (e : ℤ) - (d : ℤ)) - (y : ℤ)) *
          (4 * (k : ℤ) * ((k : ℤ) + (e : ℤ)) - (2 * (t : ℤ) - (e : ℤ)) ^ 2) -
        4 * max 0 ((t : ℤ) - (e : ℤ)) * ((k : ℤ) * (d : ℤ) + 2 * (k : ℤ) + (e : ℤ))
        ≤ 8 * ((k : ℤ) + (t : ℤ)) * ((k : ℤ) + (e : ℤ) - (t : ℤ)) * (k : ℤ) := by
      have hWlb : ∀ u ∈ Y,
          (k : ℤ) * ((K' \ X).card : ℤ) ≤
          ((X.filter (H.Adj u)).card : ℤ) * (((K' \ X).card : ℤ) - ((K' \ X).filter (H.Adj u)).card) +
          ((X.card : ℤ) - ((X.filter (H.Adj u)).card : ℤ)) * ((K' \ X).filter (H.Adj u)).card := by
        intro u hu
        have hb0 : ((K' \ X).filter (H.Adj u)).card = 0 := hY_noR u hu
        have ha_ge : k ≤ (X.filter (H.Adj u)).card := by
          have h1 : (X.filter (H.Adj u)).card + ((K' \ X).filter (H.Adj u)).card =
              (K'.filter (H.Adj u)).card := by
            rw [← Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono
              (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
              ← Finset.filter_union, Finset.union_sdiff_of_subset hXsub]
          have := hdegI u (hYI hu); omega
        simp only [hb0, Nat.cast_zero, sub_zero, mul_zero, add_zero]
        nlinarith only [Int.ofNat_le.mpr ha_ge, Int.natCast_nonneg (K' \ X).card]
      have h := split_cross_concave_chord_bound hS' htree hdegI hdeg_le_X hXsub hYI hWlb
      dsimp only at h
      rw [hXeq, hR'eq, hKeq, hIeq] at h
      have h1 : (k : ℤ) + (t : ℤ) + (k : ℤ) - (2 * (k : ℤ) + (e : ℤ)) = (t : ℤ) - (e : ℤ) := by ring
      have h2 : (2 * (k : ℤ) + (e : ℤ)) * ((k : ℤ) + 1) - (2 * (k : ℤ) + (e : ℤ) - (d : ℤ)) * (k : ℤ) =
          (k : ℤ) * (d : ℤ) + 2 * (k : ℤ) + (e : ℤ) := by ring
      have h3 : 4 * (k : ℤ) * (2 * (k : ℤ) + (e : ℤ) - (k : ℤ)) -
          ((k : ℤ) + (t : ℤ) - ((k : ℤ) + (e : ℤ) - (t : ℤ))) ^ 2 =
          4 * (k : ℤ) * ((k : ℤ) + (e : ℤ)) - (2 * (t : ℤ) - (e : ℤ)) ^ 2 := by ring
      have h4 : 8 * (y : ℤ) * ((k : ℤ) * ((k : ℤ) + (e : ℤ) - (t : ℤ))) =
          8 * (y : ℤ) * (k : ℤ) * ((k : ℤ) + (e : ℤ) - (t : ℤ)) := by ring
      rw [h1, h2, h3, h4] at h
      exact h
    -- Split Case I (`c = 0`) vs Case II (`c = 1`) from `split_linearForest_oneSwap`!
    rcases hCases with ⟨hAk_ge, hAk_ub, hWb0⟩ | ⟨hAk_ge, hAk_ub, hWb1⟩
    · -- Case I (`c = 0`, `b_W = 0`):
      have hr_lo : 2 * d + 2 + 0 ≤ r := by
        have h1 : r = K'.card - A_K.card := Finset.card_sdiff_of_subset hAK_sub
        have h2 : A_K.card ≤ K'.card := Finset.card_le_card hAK_sub
        omega
      have hr_hi : r ≤ k + e + 0 := by
        have h1 : r = K'.card - A_K.card := Finset.card_sdiff_of_subset hAK_sub
        have h2 : A_K.card ≤ K'.card := Finset.card_le_card hAK_sub
        omega
      have hr_lt_m : r < 2 * k + e := by
        have h1 : r = K'.card - A_K.card := Finset.card_sdiff_of_subset hAK_sub
        have h2 : A_K.card ≤ K'.card := Finset.card_le_card hAK_sub
        omega
      refine split_complete_arith_false (k := k) (e := e) (d := d) (r := r) (c := 0) (t := t) (y := y)
        hk4 (Or.inl rfl) hd1 he_le hr_lo hr_hi hr_lt_m hrp_pos hY1 (by omega) hy_lo
        ?_ ?_ h2a_ge h2a_lt h2b ?_
      · intro hrk
        have hWlb : ∀ u ∈ W,
            ((r : ℤ) + (k : ℤ)) * (k : ℤ) ≤
            ((A_K.filter (H.Adj u)).card : ℤ) * ((r : ℤ) - ((K' \ A_K).filter (H.Adj u)).card) +
            ((A_K.card : ℤ) - ((A_K.filter (H.Adj u)).card : ℤ)) * ((K' \ A_K).filter (H.Adj u)).card +
            (k : ℤ) * ((A_K.filter (H.Adj u)).card : ℤ) := by
          intro u hu
          have hb0 := hWb0 u hu
          have ha_ge : k ≤ (A_K.filter (H.Adj u)).card := by
            have h1 : (A_K.filter (H.Adj u)).card + ((K' \ A_K).filter (H.Adj u)).card =
                (K'.filter (H.Adj u)).card := by
              rw [← Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono
                (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
                ← Finset.filter_union, Finset.union_sdiff_of_subset hAK_sub]
            have := hdegI u (hWI hu); omega
          simp only [hb0, Nat.cast_zero, sub_zero, mul_zero, add_zero]
          nlinarith only [Int.ofNat_le.mpr ha_ge, Int.natCast_nonneg r, Int.natCast_nonneg k]
        have h := split_phi_k_bound hS' htree hdegI hAK_sub hWI hrk hWlb
        dsimp only at h
        rw [hWcard, hAKeq, hIeq] at h
        have hIdiff : 2 * (k : ℤ) + (e : ℤ) - (d : ℤ) - (k : ℤ) = (k : ℤ) + (e : ℤ) - (d : ℤ) := by ring
        rw [hIdiff] at h
        simpa using h
      · intro _
        have hWlb : ∀ u ∈ W,
            2 * (r : ℤ) * (k : ℤ) ≤
            ((A_K.filter (H.Adj u)).card : ℤ) * ((r : ℤ) - ((K' \ A_K).filter (H.Adj u)).card) +
            ((A_K.card : ℤ) - ((A_K.filter (H.Adj u)).card : ℤ)) * ((K' \ A_K).filter (H.Adj u)).card +
            (r : ℤ) * ((A_K.filter (H.Adj u)).card : ℤ) := by
          intro u hu
          have hb0 := hWb0 u hu
          have ha_ge : k ≤ (A_K.filter (H.Adj u)).card := by
            have h1 : (A_K.filter (H.Adj u)).card + ((K' \ A_K).filter (H.Adj u)).card =
                (K'.filter (H.Adj u)).card := by
              rw [← Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono
                (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
                ← Finset.filter_union, Finset.union_sdiff_of_subset hAK_sub]
            have := hdegI u (hWI hu); omega
          simp only [hb0, Nat.cast_zero, sub_zero, mul_zero, add_zero]
          nlinarith only [Int.ofNat_le.mpr ha_ge, Int.natCast_nonneg r]
        have h := split_phi_r_bound hS' htree hdegI hAK_sub hWI hWlb
        dsimp only at h
        rw [hWcard, hAKeq, hIeq] at h
        have hIdiff : 2 * (k : ℤ) + (e : ℤ) - (d : ℤ) - (k : ℤ) = (k : ℤ) + (e : ℤ) - (d : ℤ) := by ring
        rw [hIdiff] at h
        simpa using h
      · intro hte
        have hWlb : ∀ u ∈ W,
            (k : ℤ) * (r : ℤ) ≤
            ((A_K.filter (H.Adj u)).card : ℤ) * ((r : ℤ) - ((K' \ A_K).filter (H.Adj u)).card) +
            ((A_K.card : ℤ) - ((A_K.filter (H.Adj u)).card : ℤ)) * ((K' \ A_K).filter (H.Adj u)).card := by
          intro u hu
          have hb0 := hWb0 u hu
          have ha_ge : k ≤ (A_K.filter (H.Adj u)).card := by
            have h1 : (A_K.filter (H.Adj u)).card + ((K' \ A_K).filter (H.Adj u)).card =
                (K'.filter (H.Adj u)).card := by
              rw [← Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono
                (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
                ← Finset.filter_union, Finset.union_sdiff_of_subset hAK_sub]
            have := hdegI u (hWI hu); omega
          simp only [hb0, Nat.cast_zero, sub_zero, mul_zero, add_zero]
          nlinarith only [Int.ofNat_le.mpr ha_ge, Int.natCast_nonneg r]
        have h := split_cross_concave_chord_bound hS' htree hdegI hdeg_le_X hAK_sub hWI hWlb
        dsimp only at h
        rw [hWcard, hAKeq, hKeq, hIeq, hXeq] at h
        have hmax0 : max 0 ((k : ℤ) + (t : ℤ) + (k : ℤ) - (2 * (k : ℤ) + (e : ℤ))) = 0 :=
          max_eq_left (by omega)
        rw [hmax0] at h
        have hid_q : 4 * (k : ℤ) * (2 * (k : ℤ) + (e : ℤ) - (k : ℤ)) -
            (2 * (k : ℤ) + (e : ℤ) - (r : ℤ) - (r : ℤ)) ^ 2 =
            8 * (k : ℤ) * (r : ℤ) - (2 * (r : ℤ) - (e : ℤ)) ^ 2 := by ring
        rw [hid_q] at h
        have hIdiff : 2 * (k : ℤ) + (e : ℤ) - (d : ℤ) - (k : ℤ) = (k : ℤ) + (e : ℤ) - (d : ℤ) := by ring
        rw [hIdiff] at h
        simpa using h
    · -- Case II (`c = 1`, `b_W ≤ 1`):
      have hr_lo : 2 * d + 2 + 1 ≤ r := by
        have h1 : r = K'.card - A_K.card := Finset.card_sdiff_of_subset hAK_sub
        have h2 : A_K.card ≤ K'.card := Finset.card_le_card hAK_sub
        omega
      have hr_hi : r ≤ k + e + 1 := by
        have h1 : r = K'.card - A_K.card := Finset.card_sdiff_of_subset hAK_sub
        have h2 : A_K.card ≤ K'.card := Finset.card_le_card hAK_sub
        omega
      have hr_lt_m : r < 2 * k + e := by
        have h1 : r = K'.card - A_K.card := Finset.card_sdiff_of_subset hAK_sub
        have h2 : A_K.card ≤ K'.card := Finset.card_le_card hAK_sub
        omega
      refine split_complete_arith_false (k := k) (e := e) (d := d) (r := r) (c := 1) (t := t) (y := y)
        hk4 (Or.inr rfl) hd1 he_le hr_lo hr_hi hr_lt_m hrp_pos hY1 (by omega) hy_lo
        ?_ ?_ h2a_ge h2a_lt h2b ?_
      · intro hrk
        have hWlb : ∀ u ∈ W,
            ((r : ℤ) + (k : ℤ)) * (k : ℤ) - 1 * (2 * (r : ℤ) + (k : ℤ) - (e : ℤ) - 2) ≤
            ((A_K.filter (H.Adj u)).card : ℤ) * ((r : ℤ) - ((K' \ A_K).filter (H.Adj u)).card) +
            ((A_K.card : ℤ) - ((A_K.filter (H.Adj u)).card : ℤ)) * ((K' \ A_K).filter (H.Adj u)).card +
            (k : ℤ) * ((A_K.filter (H.Adj u)).card : ℤ) := by
          intro u hu
          have hb1 := hWb1 u hu
          have hsplit_u : (A_K.filter (H.Adj u)).card + ((K' \ A_K).filter (H.Adj u)).card =
              (K'.filter (H.Adj u)).card := by
            rw [← Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono
              (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
              ← Finset.filter_union, Finset.union_sdiff_of_subset hAK_sub]
          have hdu := hdegI u (hWI hu)
          have hb_cases : ((K' \ A_K).filter (H.Adj u)).card = 0 ∨ ((K' \ A_K).filter (H.Adj u)).card = 1 := by omega
          rcases hb_cases with hb0 | hb1'
          · simp only [hb0, Nat.cast_zero, sub_zero, mul_zero, add_zero]
            have ha_ge : (k : ℤ) ≤ (A_K.filter (H.Adj u)).card := by omega
            have hpen : 0 ≤ 2 * (r : ℤ) + (k : ℤ) - (e : ℤ) - 2 := by omega
            nlinarith only [ha_ge, hpen, Int.natCast_nonneg r, Int.natCast_nonneg k]
          · simp only [hb1', Nat.cast_one, mul_one]
            have ha_ge : (k : ℤ) - 1 ≤ (A_K.filter (H.Adj u)).card := by omega
            have hrk2 : 2 ≤ (r : ℤ) + (k : ℤ) := by omega
            rw [hAKeq]
            nlinarith only [ha_ge, hrk2]
        have h := split_phi_k_bound hS' htree hdegI hAK_sub hWI hrk hWlb
        dsimp only at h
        rw [hWcard, hAKeq, hIeq] at h
        have hIdiff : 2 * (k : ℤ) + (e : ℤ) - (d : ℤ) - (k : ℤ) = (k : ℤ) + (e : ℤ) - (d : ℤ) := by ring
        rw [hIdiff] at h
        simpa using h
      · intro _
        have hWlb : ∀ u ∈ W,
            2 * (r : ℤ) * (k : ℤ) - 1 * (3 * (r : ℤ) - (e : ℤ) - 2) ≤
            ((A_K.filter (H.Adj u)).card : ℤ) * ((r : ℤ) - ((K' \ A_K).filter (H.Adj u)).card) +
            ((A_K.card : ℤ) - ((A_K.filter (H.Adj u)).card : ℤ)) * ((K' \ A_K).filter (H.Adj u)).card +
            (r : ℤ) * ((A_K.filter (H.Adj u)).card : ℤ) := by
          intro u hu
          have hb1 := hWb1 u hu
          have hsplit_u : (A_K.filter (H.Adj u)).card + ((K' \ A_K).filter (H.Adj u)).card =
              (K'.filter (H.Adj u)).card := by
            rw [← Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono
              (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
              ← Finset.filter_union, Finset.union_sdiff_of_subset hAK_sub]
          have hdu := hdegI u (hWI hu)
          have hb_cases : ((K' \ A_K).filter (H.Adj u)).card = 0 ∨ ((K' \ A_K).filter (H.Adj u)).card = 1 := by omega
          rcases hb_cases with hb0 | hb1'
          · simp only [hb0, Nat.cast_zero, sub_zero, mul_zero, add_zero]
            have ha_ge : (k : ℤ) ≤ (A_K.filter (H.Adj u)).card := by omega
            have hpen : 0 ≤ 3 * (r : ℤ) - (e : ℤ) - 2 := by omega
            nlinarith only [ha_ge, hpen, Int.natCast_nonneg r]
          · simp only [hb1', Nat.cast_one, mul_one]
            have ha_ge : (k : ℤ) - 1 ≤ (A_K.filter (H.Adj u)).card := by omega
            have hr1 : 1 ≤ (r : ℤ) := by omega
            rw [hAKeq]
            nlinarith only [ha_ge, hr1]
        have h := split_phi_r_bound hS' htree hdegI hAK_sub hWI hWlb
        dsimp only at h
        rw [hWcard, hAKeq, hIeq] at h
        have hIdiff : 2 * (k : ℤ) + (e : ℤ) - (d : ℤ) - (k : ℤ) = (k : ℤ) + (e : ℤ) - (d : ℤ) := by ring
        rw [hIdiff] at h
        simpa using h
      · intro hte
        have hWlb : ∀ u ∈ W,
            (k : ℤ) * (r : ℤ) - 1 * (2 * (r : ℤ) - (e : ℤ) - 2) ≤
            ((A_K.filter (H.Adj u)).card : ℤ) * ((r : ℤ) - ((K' \ A_K).filter (H.Adj u)).card) +
            ((A_K.card : ℤ) - ((A_K.filter (H.Adj u)).card : ℤ)) * ((K' \ A_K).filter (H.Adj u)).card := by
          intro u hu
          have hb1 := hWb1 u hu
          have hsplit_u : (A_K.filter (H.Adj u)).card + ((K' \ A_K).filter (H.Adj u)).card =
              (K'.filter (H.Adj u)).card := by
            rw [← Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono
              (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
              ← Finset.filter_union, Finset.union_sdiff_of_subset hAK_sub]
          have hdu := hdegI u (hWI hu)
          have hb_cases : ((K' \ A_K).filter (H.Adj u)).card = 0 ∨ ((K' \ A_K).filter (H.Adj u)).card = 1 := by omega
          rcases hb_cases with hb0 | hb1'
          · simp only [hb0, Nat.cast_zero, sub_zero, mul_zero, add_zero]
            have ha_ge : (k : ℤ) ≤ (A_K.filter (H.Adj u)).card := by omega
            have hpen : 0 ≤ 2 * (r : ℤ) - (e : ℤ) - 2 := by omega
            nlinarith only [ha_ge, hpen, Int.natCast_nonneg r]
          · simp only [hb1', Nat.cast_one, mul_one]
            have ha_ge : (k : ℤ) - 1 ≤ (A_K.filter (H.Adj u)).card := by omega
            have hr2 : 2 ≤ (r : ℤ) := by omega
            rw [hAKeq]
            nlinarith only [ha_ge, hr2]
        have h := split_cross_concave_chord_bound hS' htree hdegI hdeg_le_X hAK_sub hWI hWlb
        dsimp only at h
        rw [hWcard, hAKeq, hKeq, hIeq, hXeq] at h
        have hmax0 : max 0 ((k : ℤ) + (t : ℤ) + (k : ℤ) - (2 * (k : ℤ) + (e : ℤ))) = 0 :=
          max_eq_left (by omega)
        rw [hmax0] at h
        have hid_q : 4 * (k : ℤ) * (2 * (k : ℤ) + (e : ℤ) - (k : ℤ)) -
            (2 * (k : ℤ) + (e : ℤ) - (r : ℤ) - (r : ℤ)) ^ 2 =
            8 * (k : ℤ) * (r : ℤ) - (2 * (r : ℤ) - (e : ℤ)) ^ 2 := by ring
        rw [hid_q] at h
        have hIdiff : 2 * (k : ℤ) + (e : ℤ) - (d : ℤ) - (k : ℤ) = (k : ℤ) + (e : ℤ) - (d : ℤ) := by ring
        rw [hIdiff] at h
        simpa using h

end WOW199
