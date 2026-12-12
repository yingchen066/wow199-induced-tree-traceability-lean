/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.CutIncidence

/-!
# A bound for the sum of the minimum rooted branch sizes at a cut

The weight of a component may be any natural number attainable from
every cut vertex touching the component. No assumptions are made on
the graphs induced by the separator or by individual components.
-/

@[expose] public section

namespace WOW199
open Finset SimpleGraph
open scoped Classical

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/-- Two bounds for the total branch weight of the components after
deleting an arbitrary separating set. The first is useful for small
cuts, the second for large ones. -/
theorem wow199_weighted_incidence (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hk : 2 ≤ vertexConnectivity G) (S : Finset α)
    [Fintype (G.induce ((S : Set α)ᶜ)).ConnectedComponent]
    (hsep : 2 ≤ Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent)
    (w : (G.induce ((S : Set α)ᶜ)).ConnectedComponent → ℕ)
    (hw : ∀ x ∈ S, ∀ c ∈ compNbhd G S x, w c ≤ compBranchWeight G S x c) :
    let k := vertexConnectivity G
    k * ∑ c, w c ≤ (k+1) * S.card ∧
    (k+2) * (k * ∑ c, w c) ≤ (k+2) * ((k-1)*S.card) + (4*k+2)*k := by
  intro k
  have hk' : 2 ≤ k := hk
  let H := G.induce ((S : Set α)ᶜ)
  let M (x : ↥S) := compNbhd G S x.1
  have hc : ∀ c, k ≤ (univ.filter fun x => c ∈ M x).card :=
    tight_column_degree G S hsep
  have hr : ∀ x ∈ S, ∑ c ∈ compNbhd G S x, w c ≤ k+1 := fun x hx =>
    (sum_le_sum (hw x hx)).trans (universal_branch_weight_bound G hκ S x hx)
  obtain ⟨c⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card H.ConnectedComponent by
    rw [← Nat.card_eq_fintype_card]; exact Nat.lt_of_lt_of_le (by decide) hsep)
  let : Nonempty ↥S := Fintype.card_pos_iff.mp
    (Nat.lt_of_lt_of_le (by omega) ((hc c).trans (card_le_univ _)))
  constructor
  · refine (WeightedIncidence.total M w hc).trans ?_
    have ht := sum_le_sum (s := univ) fun (x : ↥S) _ => hr x x.2
    simpa only [sum_const,card_univ,Fintype.card_coe,smul_eq_mul,mul_comm S.card] using ht
  · have he : k-1+2 = k+1 := by omega
    have h := WeightedIncidence.rows G hconn (b := 2) hk' (by unfold k; omega) S w
      (weighted_chain_bound w hw) hc (by rw [he]; exact hr)
    rw [show k-2+2*2 = k+2 by omega,he] at h
    linarith only [h]

/-- Weighted version of the scattering bound. -/
theorem wow199_weighted_cut (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hk : 2 ≤ vertexConnectivity G) (S : Finset α)
    [Fintype (G.induce ((S : Set α)ᶜ)).ConnectedComponent]
    (hsep : 2 ≤ Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent)
    (w : (G.induce ((S : Set α)ᶜ)).ConnectedComponent → ℕ)
    (hw : ∀ x ∈ S, ∀ c ∈ compNbhd G S x, w c ≤ compBranchWeight G S x c) :
    ∑ c, w c ≤ S.card + 1 :=
  WeightedIncidence.bound hk (wow199_weighted_incidence G hconn hκ hk S hsep w hw)

end WOW199
