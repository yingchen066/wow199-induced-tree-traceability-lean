/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.TightCutBound
public import WOW199.SplitTraceable

/-!
# A cycle through the components of a tight cut

Keep all incidences of one minimum-degree row and only full incidences
of the other rows. A degree-sequence argument still yields an alternating
cycle after adding one dummy row. The exceptional row can be accommodated
by orienting each clique separately.
-/

@[expose] public section

namespace WOW199.TightCut
open Finset

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

def padded (N : X → Finset Y) : Option X → Y → Prop
  | none, _ => True
  | some x, c => c ∈ N x

private lemma cycle_of_deficits {k m : ℕ} (hk : 2 ≤ k)
    (hm : k+1 ≤ m) (hm' : m ≤ 2*k) (hx : Fintype.card X + 1 = m)
    (hy : Fintype.card Y = m) (N : X → Finset Y)
    (hmin : ∀ x, 2 ≤ (N x).card)
    (hrow : ∑ x, (k+1-(N x).card) < 2*(k-1))
    (hcol : ∑ c, (k-(univ.filter fun x => c ∈ N x).card) < k) :
    HasBipHamCycle m (padded N) := by
  classical
  apply bipartite_chvatal_hamiltonian (by omega) (by rw [Fintype.card_option]; exact hx) hy
  intro r q hr hq hrq h
  let A := univ.filter fun x => (N x).card ≤ r
  let B := univ.filter fun c => (univ.filter fun x => c ∈ N x).card + 1 ≤ q
  have hA : m-q ≤ A.card := by
    have he : (univ.filter fun x => (univ.filter fun c => padded N x c).card ≤ r).card = A.card := by
      rw [card_filter, Fintype.sum_option]
      have h0 : (univ.filter fun c => padded N none c).card = m := by
        rw [show (univ.filter fun c => padded N none c) = univ by ext; rw [mem_filter]; simp [padded], card_univ, hy]
      rw [h0, ite_eq_right (by omega : ¬m ≤ r), zero_add]
      have hs : ∀ i, (univ.filter fun c => padded N (some i) c) = N i := by
        intro i; ext; rw [mem_filter]; simp [padded]
      simp only [hs]
      exact (card_filter _ _).symm
    exact h.1.trans_eq he
  have hB : m-r ≤ B.card := by
    have he : ∀ c, (univ.filter fun x => padded N x c).card =
        (univ.filter fun x => c ∈ N x).card + 1 := by
      intro c
      rw [card_filter, Fintype.sum_option]
      rw [ite_eq_left (show padded N none c from trivial), add_comm, card_filter]
      congr 1
      apply sum_congr rfl
      intro i _
      by_cases h : c ∈ N i <;> simp [padded,h]
    simpa only [he, B] using h.2
  have hq1 : 1 ≤ q := by
    obtain ⟨c,hc⟩ := card_pos.mp (show 0 < B.card by omega)
    have := (mem_filter.mp hc).2
    omega
  have hqk : k+1 ≤ q := by
    by_contra! hn
    have hb : ∀ c ∈ B, k+1-q ≤ k-(univ.filter fun x => c ∈ N x).card := by
      intro c hc
      have := (mem_filter.mp hc).2
      omega
    have he := (sum_le_sum hb).trans_lt ((sum_le_sum_of_subset (subset_univ _)).trans_lt hcol)
    rw [sum_const, smul_eq_mul] at he
    have hqB : q ≤ B.card := by omega
    have hh := (Nat.mul_le_mul_right (k+1-q) hqB).trans_lt he
    zify [show q ≤ k+1 by omega] at hh
    nlinarith
  let t := m-q
  obtain ⟨x,hxa⟩ := card_pos.mp (show 0 < A.card by omega)
  have hr2 := (hmin x).trans (mem_filter.mp hxa).2
  have ha : ∀ x ∈ A, k+1-t ≤ k+1-(N x).card := by
    intro i hi
    have := (mem_filter.mp hi).2
    unfold t
    omega
  have he := (sum_le_sum ha).trans_lt ((sum_le_sum_of_subset (subset_univ _)).trans_lt hrow)
  rw [sum_const, smul_eq_mul] at he
  have hh := (Nat.mul_le_mul_right (k+1-t) hA).trans_lt he
  have ht : 2 ≤ t := by unfold t; omega
  have ht' : t ≤ k-1 := by unfold t; omega
  change t*(k+1-t) < _ at hh
  zify [show t ≤ k+1 by omega, show 1 ≤ k by omega] at hh
  zify [show 1 ≤ k by omega] at ht'
  nlinarith

/-- Each row is charged one unit per incidence, plus another for each
partial incidence. Protecting one row of maximum deficit keeps minimum
degree at least two and saves a unit in the total row deficit. -/
theorem protected_cycle {k : ℕ} (hk : 2 ≤ k) (hs : Fintype.card X < 2*k)
    (hc : Fintype.card Y = Fintype.card X + 1)
    (M F : X → Finset Y) (hF : ∀ x, F x ⊆ M x)
    (hweight : ∀ x, (M x).card + ((M x).card - (F x).card) ≤ k+1)
    (hdeg : ∀ c, k ≤ (univ.filter fun x => c ∈ M x).card) :
    ∃ (a : X) (N : X → Finset Y), (∀ x, N x ⊆ M x) ∧ (∀ x, x ≠ a → N x ⊆ F x) ∧
      HasBipHamCycle (Fintype.card Y) (padded N) := by
  classical
  obtain ⟨c⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card Y)
  have hks := (hdeg c).trans (card_le_univ _)
  let D := fun x => k+1 - (M x).card
  have hsum : (∑ x, D x) < k := by
    have he : (∑ x, D x) + (∑ x, (M x).card) = Fintype.card X * (k+1) := by
      rw [← sum_add_distrib]
      have hpt : ∀ x, D x + (M x).card = k+1 := fun x =>
        Nat.sub_add_cancel (by have := hweight x; omega)
      simp [hpt]
    have hl := sum_le_sum (s := univ) (fun y _ => hdeg y)
    rw [sum_const, smul_eq_mul, card_univ, hc, ← total] at hl
    nlinarith
  obtain ⟨a,_,hmax⟩ := exists_max_image univ D
    (card_pos.mp (by rw [card_univ]; omega))
  let N := fun x => if x = a then M x else F x
  have hn : ∀ x, N x ⊆ M x := by
    intro x
    unfold N
    split
    · exact Subset.rfl
    · exact hF x
  refine ⟨a,N,hn,fun x hx => by simp [N,hx], ?_⟩
  have hcharge : ∀ x, (M x).card - (N x).card ≤ D x := by
    intro x
    have := hweight x
    unfold D N
    split <;> omega
  have hD : ∀ x, D x < k := fun x =>
    (single_le_sum (f := D) (fun _ _ => Nat.zero_le _) (mem_univ x)).trans_lt hsum
  apply cycle_of_deficits hk (by omega) (by omega) hc.symm rfl
  · intro x
    by_cases hx : x = a
    · have := hD x
      unfold D at this
      simp only [N,hx, ↓reduceIte]
      subst x
      omega
    have htwo : D x + D a < k := by
      rw [← sum_pair hx]
      exact (sum_le_sum_of_subset (subset_univ _)).trans_lt hsum
    have hle := hmax x (mem_univ x)
    have hd := hcharge x
    unfold D at htwo hle hd
    omega
  · have hl : ∀ x ∈ univ, k+1-(N x).card ≤ 2*D x := by
      intro x _
      have := hcharge x
      unfold D at this ⊢
      omega
    by_cases h0 : D a = 0
    · have he : ∀ x, D x = 0 := fun x => Nat.eq_zero_of_le_zero (h0 ▸ hmax x (mem_univ x) : D x ≤ 0)
      have hu := sum_le_sum hl
      simp only [he, mul_zero, sum_const_zero] at hu
      omega
    · have hlt : k+1-(N a).card < 2*D a := by
        have : N a = M a := by simp [N]
        rw [this]
        change D a < _
        omega
      have hu := sum_lt_sum hl ⟨a, mem_univ _, hlt⟩
      rw [← mul_sum] at hu
      omega
  · let d := fun (R : X → Finset Y) (y : Y) => (univ.filter fun x => y ∈ R x).card
    have hdiff : (∑ y, (k - d N y)) + (∑ y, d N y) ≤ ∑ y, d M y := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun y _ => ?_
      have hle : d N y ≤ d M y := card_le_card (fun x h => mem_filter.mpr ⟨mem_univ _, hn x (mem_filter.mp h).2⟩)
      have := hdeg y
      unfold d at *
      omega
    unfold d at hdiff
    rw [← total, ← total] at hdiff
    have he : (∑ x, (M x).card) ≤ (∑ x, D x) + (∑ x, (N x).card) := by
      rw [← sum_add_distrib]
      exact sum_le_sum fun x _ => by have := hcharge x; omega
    omega

end WOW199.TightCut
