/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.TightCut
public import WOW199.WeightedIncidence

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
  simpa using WeightedIncidence.count M (fun _ => 1) hc (b := b) hk
    (by simpa using hr) (by simpa using hp)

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
  have hchain : BranchChainBound G S (fun U => ∑ _c ∈ U, (1:ℕ)) := by
    simpa only [sum_const, smul_eq_mul, mul_one] using
      (show BranchChainBound G S Finset.card from chain_with_end_leaves_le_tree G S)
  have ht : largestInducedTreeSize G ≤ k + 2 := by omega
  have := WeightedIncidence.rows G hconn (b := b) hk ht S (fun _ => 1)
    hchain hc (by simpa using hr)
  rw [Nat.card_eq_fintype_card]
  simpa using this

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
