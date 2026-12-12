/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.TightCut

/-!
# Independent sets in a putative counterexample

Every nonempty cut leaves at most as many components as vertices deleted.
Consequently an independent set has strictly more neighbors than vertices
unless the set and its neighbors already cover the graph.
-/

@[expose] public section

namespace WOW199
open SimpleGraph Finset

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

theorem wow199_one_tough_of_not_traceable (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hno : ¬ HasHamiltonianPath G) (S : Finset α) (hne : S.Nonempty) :
    Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent ≤ S.card := by
  have := (universal_toughness G hconn hκ S).1
  by_contra! h
  exact hno (wow199_traceable_of_scattering_one G hconn hκ S hne (by omega))

/-- S may be any set disjoint from I containing all its neighbors. -/
theorem wow199_independent_expansion (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hno : ¬ HasHamiltonianPath G) (I S : Finset α) (hne : I.Nonempty)
    (hdis : Disjoint I S) (hnb : ∀ u ∈ I, ∀ v, G.Adj u v → v ∈ S) :
    I.card ≤ S.card ∧ (I.card = S.card → I ∪ S = univ) := by
  classical
  obtain ⟨x,hx⟩ := hne
  obtain ⟨y,hxy⟩ := hconn.preconnected.exists_adj_of_nontrivial x
  have ht := wow199_one_tough_of_not_traceable G hconn hκ hno S ⟨y,hnb x hx y hxy⟩
  let H := G.induce ((S : Set α)ᶜ)
  let : Finite H.ConnectedComponent := Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let j : ↥I → ↥((S : Set α)ᶜ) := fun u => ⟨u.1,Finset.disjoint_left.mp hdis u.2⟩
  let f := fun u => H.connectedComponentMk (j u)
  have hiso (u : ↥I) (v : ↥((S : Set α)ᶜ)) (he : f u = H.connectedComponentMk v) :
      j u = v := by
    obtain ⟨p⟩ := ConnectedComponent.exact he
    cases p with
    | nil => rfl
    | @cons _ z _ h _ => exact (z.2 (hnb _ u.2 z.1 h)).elim
  have hinj : Function.Injective f := fun u v h =>
    Subtype.ext (congrArg (fun t : ↥((S : Set α)ᶜ) => t.1) (hiso u (j v) h))
  have hle := Fintype.card_le_of_injective f hinj
  change Nat.card H.ConnectedComponent ≤ S.card at ht
  rw [Nat.card_eq_fintype_card] at ht
  rw [Fintype.card_coe] at hle
  refine ⟨hle.trans ht,fun he => eq_univ_of_forall fun v => ?_⟩
  by_cases hv : v ∈ S
  · exact mem_union_right _ hv
  have hsur := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hinj,by rw [Fintype.card_coe]; omega⟩
  obtain ⟨u,hu⟩ := hsur.2 (H.connectedComponentMk ⟨v,hv⟩)
  have heq : u.1 = v := congrArg (fun t : ↥((S : Set α)ᶜ) => t.1) (hiso _ _ hu)
  exact mem_union_left _ (heq ▸ u.2)

/-- No upper bound on the size of the independent set is needed. -/
theorem wow199_traceable_of_majority_independent (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (I : Finset α) (hi : G.IsIndepSet (I : Set α)) (h : Fintype.card α < 2 * I.card) :
    HasHamiltonianPath G := by
  by_contra hno
  have hle := (wow199_independent_expansion G hconn hκ hno I (univ \ I)
    (card_pos.mp (by omega)) disjoint_sdiff
    (fun u hu v huv => mem_sdiff.mpr ⟨mem_univ _,fun hv => hi hu hv huv.ne huv⟩)).1
  rw [card_sdiff_of_subset (subset_univ _),card_univ] at hle
  omega

end WOW199
