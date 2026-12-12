/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.TightCut

/-!
# Cut bounds at fixed connectivity

Count all incidences, then count incidences outside one largest row.
The second count charges every row meeting at least κ components. A
linear combination of the two estimates has coefficient κ−1 per row
after normalization. No clique hypothesis is needed.
-/

@[expose] public section

namespace WOW199
open Finset SimpleGraph
open scoped Classical

namespace CutIncidence

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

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

/-- `b = 2` gives the general bound, and `b = 1` gives its refinement
when no row has degree κ+1. -/
lemma count [Nonempty X] {k b : ℕ} (hk : 2 ≤ k)
    (M : X → Finset Y)
    (hc : ∀ c, k ≤ (univ.filter fun x => c ∈ M x).card)
    (hr : ∀ x, (M x).card ≤ k-1+b)
    (hp : ∀ x, (∀ y, (M y).card ≤ (M x).card) →
      ∀ y, k ≤ (M y).card → 2*(M y \ M x).card ≤ k) :
    (k-2+2*b)*(k*Fintype.card Y) + k*b ≤
      (k-2+2*b)*((k-1)*Fintype.card X) + 2*b*k*(k-1+b) := by
  obtain ⟨x,_,hx⟩ := exists_max_image univ (fun y => (M y).card) univ_nonempty
  let U := univ \ M x
  have htot : k*Fintype.card Y ≤ ∑ y, (M y).card := by
    rw [TightCut.total]
    simpa [mul_comm] using sum_le_sum (s := univ) (fun c _ => hc c)
  have hout : k*U.card ≤ ∑ y, (U ∩ M y).card := by
    rw [TightCut.count_columns]
    simpa [mul_comm] using sum_le_sum (s := U) (fun c _ => hc c)
  have hpoint (y : X) :
      (k-2)*(M y).card + 2*b*(U ∩ M y).card + (if y = x then k*b else 0) ≤
        (k-2+2*b)*(k-1) := by
    have he : U ∩ M y = M y \ M x := by ext; simp [U,and_comm]
    rw [he]
    split
    · subst y
      simp only [sdiff_self,bot_eq_empty,card_empty,mul_zero,add_zero]
      have h1 := Nat.mul_le_mul_left (k-2) (hr x)
      zify [show 2 ≤ k by omega, show 1 ≤ k by omega] at h1 ⊢
      linarith
    · rw [add_zero]
      exact charge hk (hr y) (card_le_card sdiff_subset)
        (hp x (fun v => hx v (mem_univ _)) y)
  have ht := sum_le_sum (s := univ) (fun y _ => hpoint y)
  simp only [sum_add_distrib,← mul_sum, sum_ite_eq',mem_univ,↓reduceIte,
    sum_const,card_univ,smul_eq_mul] at ht
  have hu : Fintype.card Y ≤ U.card+(k-1+b) := by
    have h := card_sdiff_add_card_eq_card (subset_univ (M x))
    rw [card_univ] at h
    exact h.symm.le.trans (Nat.add_le_add_left (hr x) _)
  linarith only [ht, Nat.mul_le_mul_left (k-2) htot, Nat.mul_le_mul_left (2*b) hout,
    Nat.mul_le_mul_left (2*b*k) hu]

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

theorem bound (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    {k b : ℕ} (he : k = vertexConnectivity G) (hk : 2 ≤ k)
    (S : Finset α) (hsep : 2 ≤ Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent)
    (hr : ∀ x ∈ S, (compNbhd G S x).card ≤ k-1+b) :
    (k-2+2*b)*(k*Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent) + k*b ≤
      (k-2+2*b)*((k-1)*S.card) + 2*b*k*(k-1+b) := by
  classical
  let H := G.induce ((S : Set α)ᶜ)
  let : Finite H.ConnectedComponent := Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let M (x : ↥S) := compNbhd G S x.1
  have hc : ∀ c, k ≤ (univ.filter fun x => c ∈ M x).card := fun c =>
    he.le.trans (tight_column_degree G S hsep c)
  obtain ⟨c⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card H.ConnectedComponent by
    rw [← Nat.card_eq_fintype_card]; exact Nat.lt_of_lt_of_le (by decide) hsep)
  let : Nonempty ↥S := Fintype.card_pos_iff.mp
    (Nat.lt_of_lt_of_le (by omega) ((hc c).trans (card_le_univ _)))
  rw [Nat.card_eq_fintype_card,← Fintype.card_coe S]
  apply count (b := b) hk M hc (fun x => hr x x.2)
  intro x hx y hy
  by_cases hxy : x = y
  · subst y; simp
  obtain ⟨hd,_,hf⟩ := componentNeighborhood_bounds G hconn
    (show 1 ≤ k by omega) (by omega) S (m := (M x).card)
    (fun v hv => hx ⟨v,hv⟩)
  have hn : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
  have hi : ¬ Disjoint (M x) (M y) := by
    intro h
    have h' : (M x).card + (M y).card ≤ _ := hf x.1 x.2 y.1 y.2 hn h
    omega
  have hh : (M x \ M y).card + (M y \ M x).card ≤ k :=
    hd x.1 x.2 y.1 y.2 hn (.inr ((not_disjoint_iff.mp hi).imp fun _ => mem_inter.mpr))
  have h1 := card_sdiff_add_card_inter (M x) (M y)
  have h2 := card_sdiff_add_card_inter (M y) (M x)
  rw [inter_comm] at h2
  have := hx y
  omega

end CutIncidence

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/-- At fixed connectivity, the number of components is at most
`(1 − 1/k) |S| + 4 − 6/(k+2)`. The inequality is in integral form. -/
theorem wow199_component_bound (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hk : 2 ≤ vertexConnectivity G) (S : Finset α) :
    let k := vertexConnectivity G
    (k+2)*(k*Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent) ≤
      (k+2)*((k-1)*S.card) + (4*k+2)*k := by
  intro k
  by_cases hsep : 2 ≤ Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent
  · have h := CutIncidence.bound G hconn hκ (b := 2) (k := k) rfl hk S hsep
      (fun x hx => by have := nonClique_component_nbhd_bound G hκ S x hx; unfold k; omega)
    have hk' : 2 ≤ k := hk
    rw [show k-2+2*2 = k+2 by omega, show k-1+2 = k+1 by omega] at h
    linarith only [h]
  · have hle : k*Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent ≤ k*1 :=
      Nat.mul_le_mul_left _ (by omega)
    exact le_add_left ((Nat.mul_le_mul_left (k+2) hle).trans (by rw [mul_one]; gcongr; omega))

/-- If all rows meet at most κ components, the additive constant
improves from `4 − 6/(k+2)` to `2 − 1/k`. -/
theorem wow199_component_bound_of_no_full_row (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hk : 2 ≤ vertexConnectivity G) (S : Finset α)
    (hr : ∀ x ∈ S, (compNbhd G S x).card ≤ vertexConnectivity G) :
    let k := vertexConnectivity G
    k*Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent + 1 ≤
      (k-1)*S.card + 2*k := by
  intro k
  have hk' : 2 ≤ k := hk
  by_cases hsep : 2 ≤ Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent
  · have h := CutIncidence.bound G hconn hκ (b := 1) (k := k) rfl hk S hsep
      (fun x hx => by simpa [Nat.sub_add_cancel (show 1 ≤ k by omega)] using hr x hx)
    rw [show k-2+2*1 = k by omega, show k-1+1 = k by omega] at h
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < k)
    linarith only [h]
  · have hle : k*Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent ≤ k*1 :=
      Nat.mul_le_mul_left _ (by omega)
    omega

end WOW199
