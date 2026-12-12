/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.WeightedChains
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Weighted incidence counts

Any column weights simultaneously available at all incident vertices
satisfy the same cut inequalities as unit weights.
-/

@[expose] public section

namespace WOW199.WeightedIncidence
open Finset SimpleGraph
open scoped Classical

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y] [DecidableEq X]
    {k : ℕ} (M : X → Finset Y) (w : Y → ℕ)
    (hc : ∀ c, k ≤ (univ.filter fun x => c ∈ M x).card)

include hc

omit [DecidableEq X] [Fintype Y] in
lemma columns (U : Finset Y) :
    k * ∑ c ∈ U, w c ≤ ∑ x, ∑ c ∈ U ∩ M x, w c := by
  simp only [← filter_mem_eq_inter,sum_filter]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro c _
  have h := Nat.mul_le_mul_right (w c) (hc c)
  rw [card_filter,sum_mul] at h
  simpa only [ite_mul,one_mul,zero_mul] using h

omit [DecidableEq X] in
lemma total :
    k * ∑ c, w c ≤ ∑ x, ∑ c ∈ M x, w c := by
  simpa using columns M w hc univ

omit hc in
private lemma charge {k b d u : ℕ} (hk : 2 ≤ k) (hd : d ≤ k - 1 + b)
    (hu : u ≤ d) (h : k ≤ d → 2*u ≤ k) :
    (k-2)*d + 2*b*u ≤ (k-2+2*b)*(k-1) := by
  by_cases he : k ≤ d
  · have h1 := Nat.mul_le_mul_left (k-2) hd
    have h2 := Nat.mul_le_mul_left b (h he)
    zify [show 2 ≤ k by omega, show 1 ≤ k by omega] at h1 h2 ⊢
    linarith
  · have hd' : d ≤ k-1 := by omega
    exact (Nat.add_le_add (Nat.mul_le_mul_left (k-2) hd')
      (Nat.mul_le_mul_left (2*b) (hu.trans hd'))).trans_eq (add_mul _ _ _).symm

/-- Count incidences with multiplicity w, first on every column and
then outside a single row of maximum weight. -/
lemma count [Nonempty X] {b : ℕ} (hk : 2 ≤ k)
    (hr : ∀ x, ∑ c ∈ M x, w c ≤ k-1+b)
    (hp : ∀ x, (∀ y, ∑ c ∈ M y, w c ≤ ∑ c ∈ M x, w c) →
      ∀ y, k ≤ ∑ c ∈ M y, w c → 2 * ∑ c ∈ M y \ M x, w c ≤ k) :
    (k-2+2*b)*(k*∑ c, w c) + k*b ≤
      (k-2+2*b)*((k-1)*Fintype.card X) + 2*b*k*(k-1+b) := by
  let d := fun x => ∑ c ∈ M x, w c
  obtain ⟨x,_,hx⟩ := exists_max_image univ d univ_nonempty
  let U := univ \ M x
  let u := fun y => ∑ c ∈ U ∩ M y, w c
  have htot : k * ∑ c, w c ≤ ∑ x, d x := total M w hc
  have hout : k * ∑ c ∈ U, w c ≤ ∑ y, u y := columns M w hc U
  have hpt : ∀ y, (k-2)*d y + 2*b*u y + (if y = x then k*b else 0) ≤
      (k-2+2*b)*(k-1) := by
    intro y
    have he : U ∩ M y = M y \ M x := by ext; simp [U,and_comm]
    have hue : u y = ∑ c ∈ M y \ M x, w c := by unfold u; rw [he]
    split
    · subst y
      have hu0 : u x = 0 := by simpa using hue
      rw [hu0]
      have h₁ := Nat.mul_le_mul_left (k-2) (show d x ≤ k-1+b from hr x)
      zify [show 1 ≤ k by omega,hk] at h₁ ⊢
      linarith
    · rw [add_zero,hue]
      exact charge hk (hr y) (sum_le_sum_of_subset sdiff_subset)
        (hp x (fun v => hx v (mem_univ _)) y)
  have ht := sum_le_sum (s := univ) fun y _ => hpt y
  simp only [sum_add_distrib,← mul_sum,sum_ite_eq',mem_univ,↓reduceIte,
    sum_const,card_univ,smul_eq_mul] at ht
  have hu : ∑ c, w c ≤ (∑ c ∈ U, w c) + (k-1+b) :=
    (sum_sdiff (f := w) (subset_univ (M x))).symm.le.trans (Nat.add_le_add_left (hr x) _)
  linarith only [ht,Nat.mul_le_mul_left (k-2) htot,Nat.mul_le_mul_left (2*b) hout,
    Nat.mul_le_mul_left (2*b*k) hu]

omit hc in
lemma bound {s W : ℕ} (hk : 2 ≤ k)
    (h : k*W ≤ (k+1)*s ∧ ((k+2)*(k*W) ≤ (k+2)*((k-1)*s) + (4*k+2)*k)) :
    W ≤ s+1 := by
  by_contra! hn
  obtain ⟨h₁,h₂⟩ := h
  have hw : s+2 ≤ W := by omega
  have hs : 2*k ≤ s := by nlinarith [Nat.mul_le_mul_left k hw]
  have h₃ := Nat.mul_le_mul_left (k+2) (Nat.mul_le_mul_left k hw)
  zify [show 1 ≤ k by omega] at h₂ h₃ hs hk
  nlinarith [mul_nonneg (show (0:ℤ) ≤ k+2 by linarith) (sub_nonneg.mpr hs)]

end WOW199.WeightedIncidence

namespace WOW199.WeightedIncidence
open Finset SimpleGraph
open scoped Classical

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Incidence bound with a row capacity and an additive branch measure.
The graph need not have maximal or even minimum separators. -/
theorem rows (G : SimpleGraph α) (hconn : G.Connected)
    {k b : ℕ} (hk : 2 ≤ k) (ht : largestInducedTreeSize G ≤ k + 2)
    (S : Finset α) [Nonempty ↥S]
    [Fintype (G.induce ((S : Set α)ᶜ)).ConnectedComponent]
    (w : (G.induce ((S : Set α)ᶜ)).ConnectedComponent → ℕ)
    (hchain : BranchChainBound G S (fun U => ∑ c ∈ U, w c))
    (hc : ∀ c, k ≤ (univ.filter fun x : ↥S => c ∈ compNbhd G S x.val).card)
    (hr : ∀ x ∈ S, ∑ c ∈ compNbhd G S x, w c ≤ k-1+b) :
    (k-2+2*b)*(k*∑ c, w c) + k*b ≤
      (k-2+2*b)*((k-1)*S.card) + 2*b*k*(k-1+b) := by
  let M (x : ↥S) := compNbhd G S x.1
  let V := fun U : Finset (G.induce ((S : Set α)ᶜ)).ConnectedComponent => ∑ c ∈ U, w c
  rw [← Fintype.card_coe S]
  apply count M w hc (b := b) hk (fun x => hr x x.2)
  intro x hx y hy
  by_cases hxy : x = y
  · subst y; simp
  obtain ⟨hd,_,hf⟩ := componentNeighborhood_measure G hconn
    (show 1 ≤ k by omega) ht S V (fun h => sum_le_sum_of_subset h)
    (fun h => sum_union h) (fun A B => sum_inter_add_sum_sdiff A B w) hchain
    (m := V (M x)) (fun v hv => hx ⟨v,hv⟩)
  have hn : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
  have hi : ¬ Disjoint (M x) (M y) := by
    intro h
    have hh : V (M x) + V (M y) ≤ k-1 + V (M x) := (hf x.1 x.2 y.1 y.2 hn h).1
    change k ≤ V (M y) at hy
    omega
  have hh : V (M x \ M y) + V (M y \ M x) ≤ k :=
    hd x.1 x.2 y.1 y.2 hn (.inr ((not_disjoint_iff.mp hi).imp fun _ => mem_inter.mpr))
  have h1 := sum_inter_add_sum_sdiff (M x) (M y) w
  have h2 := sum_inter_add_sum_sdiff (M y) (M x) w
  rw [inter_comm] at h2
  have := hx y
  unfold V at hh
  omega

end WOW199.WeightedIncidence
