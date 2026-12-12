/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.BoundaryDeficit

/-!
# An alternating cycle with two protected rows

Retain every contact at the two rows of largest deficit. Elsewhere
retain only contacts complete to the corresponding clique. This costs
at most k−2 contacts in total, and the resulting graph meets the
bipartite degree-sequence criterion.
-/

@[expose] public section

namespace WOW199.Equality.Rows
open Finset TightCut TightCut.Large
open scoped Classical

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]

private lemma cycle {k : ℕ} (hk : 4 ≤ k) (hx : Fintype.card X = 2*k)
    (hy : Fintype.card Y = 2*k) (N : X → Finset Y)
    (hmin : ∀ x, 2 ≤ (N x).card) (hbig : k < (big N k).card)
    (hrow : ∑ x, (k+1-(N x).card) < 2*(k-1))
    (hcol : ∑ c, (k-(univ.filter fun x => c ∈ N x).card) < k-1) :
    HasBipHamCycle (2*k) (fun x c => c ∈ N x) := by
  classical
  apply bipartite_chvatal_hamiltonian (by omega) hx hy
  intro r q hr hq hrq h
  let A := univ.filter fun x => (N x).card ≤ r
  let B := univ.filter fun c => (univ.filter fun x => c ∈ N x).card ≤ q
  have hA : 2*k-q ≤ A.card := by
    simpa only [filter_mem_eq_inter,univ_inter,A] using h.1
  have hB : 2*k-r ≤ B.card := by
    refine h.2.trans_eq (congrArg card ?_)
    ext c
    simp only [B,mem_filter]
    apply and_congr Iff.rfl
    apply iff_of_eq
    refine congrArg (· ≤ q) (congrArg card ?_)
    ext x
    simp only [mem_filter]
  have hqk : k ≤ q := by
    by_contra! hn
    have hb : ∀ c ∈ B, k-q ≤ k-(univ.filter fun x => c ∈ N x).card := by
      intro c hc
      have := (mem_filter.mp hc).2
      omega
    have he := (sum_le_sum hb).trans_lt ((sum_le_sum_of_subset (subset_univ _)).trans_lt hcol)
    rw [sum_const, smul_eq_mul] at he
    by_cases hz : q = 0
    · have := Nat.mul_le_mul_right (k-q) (show 1 ≤ B.card by omega)
      simp only [hz, one_mul, Nat.sub_zero] at this he
      omega
    have hh := (Nat.mul_le_mul_right (k-q) (show q ≤ B.card by omega)).trans_lt he
    have hq1 : 1 ≤ q := by omega
    zify [show q ≤ k by omega, show 1 ≤ k by omega] at hh
    nlinarith
  let t := 2*k-q
  obtain ⟨x,hxa⟩ := card_pos.mp (show 0 < A.card by omega)
  have hr2 := (hmin x).trans (mem_filter.mp hxa).2
  have ht : 2 ≤ t := by unfold t; omega
  have hdis : Disjoint A (big N k) := by
    apply disjoint_left.mpr
    intro v ha hb
    have := (mem_filter.mp ha).2
    have := in_big.mp hb
    omega
  have hsum := card_le_univ (A ∪ big N k)
  rw [card_union_of_disjoint hdis, hx] at hsum
  have ht' : t ≤ k-1 := by unfold t; omega
  have ha : ∀ x ∈ A, k+1-t ≤ k+1-(N x).card := by
    intro i hi
    have := (mem_filter.mp hi).2
    unfold t
    omega
  have he := (sum_le_sum ha).trans_lt ((sum_le_sum_of_subset (subset_univ _)).trans_lt hrow)
  rw [sum_const, smul_eq_mul] at he
  have hh := (Nat.mul_le_mul_right (k+1-t) hA).trans_lt he
  change t*(k+1-t) < _ at hh
  zify [show t ≤ k+1 by omega, show 1 ≤ k by omega] at hh
  zify [show 1 ≤ k by omega] at ht'
  nlinarith


variable {M : X → Finset Y} {k : ℕ} (h : Rows M k 0)
include h

private lemma protect (hmin : ∀ x, 2 ≤ (M x).card) :
    ∃ a b : X, a ≠ b ∧ ∀ F : X → Finset Y,
      (∀ x, (M x).card + ((M x).card - (F x).card) ≤ k+1) →
      (F a = M a) → (F b = M b) →
      (∀ x, 2 ≤ (F x).card) ∧
      (∑ x, ((M x).card - (F x).card)) < k-1 ∧
      D M k + (∑ x, ((M x).card - (F x).card)) < 2*(k-1) := by
  classical
  let δ := cost M k
  have hk := h.hk
  have hD := h.deficit hmin
  have hx : (univ : Finset X).card = 2*k := by rw [card_univ,h.rows,add_zero]
  obtain ⟨a,_,ha⟩ := exists_max_image univ δ (card_pos.mp (by omega))
  obtain ⟨b,hb',hb⟩ := exists_max_image (univ.erase a) δ
    (card_pos.mp (by rw [card_erase_of_mem (mem_univ _)]; omega))
  let U := (univ.erase a).erase b
  have hrest : D M k = δ a + (δ b + ∑ x ∈ U, δ x) := by
    unfold U
    rw [add_sum_erase _ _ hb', add_sum_erase _ _ (mem_univ a)]
    rfl
  have hs : D M k = k → 3 ≤ δ a + δ b := by
    intro he
    have h₁ : 2 ≤ δ a := by
      by_contra! hn
      have hpt : ∀ x ∈ univ, δ x + (if x ∈ big M k then 1 else 0) ≤ 1 := by
        intro x hx
        have hxa := ha x hx
        by_cases hv : x ∈ big M k
        · rw [ite_eq_left hv,show δ x = 0 by simp [δ,cost,in_big.mp hv]]
        · rw [ite_eq_right hv]; omega
      have hh := sum_le_sum hpt
      rw [sum_add_distrib, sum_boole, Nat.cast_id, filter_mem_eq_inter,
        univ_inter, sum_const, smul_eq_mul, mul_one,hx] at hh
      change D M k + _ ≤ _ at hh
      have := h.majority
      omega
    have h₂ : 0 < δ b := by
      by_contra! hn
      have hz : ∀ x ∈ U, δ x = 0 := fun x hx =>
        Nat.eq_zero_of_le_zero ((hb x (mem_of_mem_erase hx)).trans hn)
      rw [sum_eq_zero hz] at hrest
      have : δ a < k := by unfold δ cost; have := hmin a; omega
      omega
    omega
  refine ⟨a,b,(mem_erase.mp hb').1.symm,fun F hw hfa hfb => ?_⟩
  let loss := fun x => (M x).card - (F x).card
  have hl : ∀ x, loss x ≤ δ x := by
    intro x
    have := hw x
    unfold loss δ cost
    omega
  have hL : (∑ x, loss x) ≤ ∑ x ∈ U, δ x := by
    have hla : loss a = 0 := by simp [loss,hfa]
    have hlb : loss b = 0 := by simp [loss,hfb]
    rw [← add_sum_erase univ loss (mem_univ a), ← add_sum_erase _ loss hb',hla,hlb,zero_add,zero_add]
    exact sum_le_sum fun x _ => hl x
  have hsave : D M k = k-1 → 1 ≤ δ a := by
    intro he
    by_contra! hn
    have hz : ∀ x ∈ univ, δ x = 0 := fun x hx =>
      Nat.eq_zero_of_le_zero (by have := ha x hx; omega)
    change (∑ x, δ x) = k-1 at he
    rw [sum_eq_zero hz] at he
    omega
  refine ⟨?_,by change (∑ x, loss x) < _; omega, by change D M k + (∑ x, loss x) < _; omega⟩
  intro x
  by_cases hxa : x = a
  · rw [hxa,hfa]; exact hmin _
  by_cases hxb : x = b
  · rw [hxb,hfb]; exact hmin _
  have hx' := mem_erase.mpr ⟨hxa,mem_univ x⟩
  have hu : x ∈ U := mem_erase.mpr ⟨hxb,hx'⟩
  have h₃ : 3*δ x ≤ k := by
    have := single_le_sum (f := δ) (fun _ _ => Nat.zero_le _) hu
    have := ha x (mem_univ x)
    have := hb x hx'
    omega
  have hxl := hl x
  unfold δ cost at h₃ hxl
  unfold loss at hxl
  omega


theorem protected_cycle (hmin : ∀ x, 2 ≤ (M x).card)
    (F : X → Finset Y) (hF : ∀ x, F x ⊆ M x)
    (hw : ∀ x, (M x).card + ((M x).card - (F x).card) ≤ k+1) :
    ∃ (a b : X) (N : X → Finset Y), a ≠ b ∧ (∀ x, N x ⊆ M x) ∧
      (∀ x, x ≠ a → x ≠ b → N x ⊆ F x) ∧
      HasBipHamCycle (2*k) (fun x c => c ∈ N x) := by
  classical
  obtain ⟨a,b,hab,hp⟩ := h.protect hmin
  let N := fun x => if x = a ∨ x = b then M x else F x
  have hn : ∀ x, N x ⊆ M x := by
    intro x
    unfold N
    split
    · exact Subset.rfl
    · exact hF x
  have hw' : ∀ x, (M x).card + ((M x).card - (N x).card) ≤ k+1 := by
    intro x
    unfold N
    split
    · simpa using h.upper x
    · exact hw x
  obtain ⟨hmin',hcol,hrow⟩ := hp N hw' (by simp [N]) (by simp [N])
  refine ⟨a,b,N,hab,hn,fun x hx hy => by simp [N,hx,hy],?_⟩
  apply cycle h.hk (by simpa using h.rows) (by simpa using h.cols) N hmin'
  · apply h.majority.trans_le (card_le_card ?_)
    intro x hx
    have := in_big.mp hx
    have := hw' x
    have := card_le_card (hn x)
    exact in_big.mpr (by omega)
  · unfold D at hrow
    rw [← sum_add_distrib] at hrow
    refine lt_of_le_of_lt (sum_le_sum (fun x _ => ?_)) hrow
    have := h.upper x
    unfold cost
    omega
  · let d := fun (R : X → Finset Y) (y : Y) => (univ.filter fun x => y ∈ R x).card
    have hdiff : (∑ y, (k - d N y)) + (∑ y, d N y) ≤ ∑ y, d M y := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun y _ => ?_
      have hle : d N y ≤ d M y := card_le_card
        (fun x h => mem_filter.mpr ⟨mem_univ _, hn x (mem_filter.mp h).2⟩)
      have := h.lower y
      unfold d at *
      omega
    unfold d at hdiff
    rw [← total, ← total] at hdiff
    have he : (∑ x, ((M x).card - (N x).card)) + (∑ x, (N x).card) = ∑ x, (M x).card := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun x _ => Nat.sub_add_cancel (card_le_card (hn x))
    omega

end WOW199.Equality.Rows
