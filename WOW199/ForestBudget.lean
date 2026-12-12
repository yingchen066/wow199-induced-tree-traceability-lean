/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.ComponentTrees

/-!
# Feedback vertex sets and odd components

A component of an induced forest can be used in its entirety in
the component tree estimate. We include the cases of one tree
and the empty forest when the ambient order is at least 2κ+3.
-/

@[expose] public section
namespace WOW199
open SimpleGraph Finset
open scoped Classical

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem componentTreeSize_of_forest {G : SimpleGraph α} {S : Finset α}
    (ha : (G.induce ((S : Set α)ᶜ)).IsAcyclic)
    (c : (G.induce ((S : Set α)ᶜ)).ConnectedComponent) :
    componentTreeSize G S c = (cutPart G S c).card := by
  let H := G.induce (cutPart G S c : Set α)
  let f : H →g G.induce ((S : Set α)ᶜ) :=
    ⟨fun v => ⟨v.1,(mem_cutPart.mp v.2).choose⟩,fun e => e⟩
  have ht : H.IsTree := ⟨cutPart_connected _ _ _,ha.comap f
    (fun _ _ e => Subtype.ext (congrArg (fun t : ↥((S : Set α)ᶜ) => t.1) e))⟩
  apply le_antisymm
  · obtain ⟨T,hs,he,_⟩ := attain_induced_tree G _ ht.connected
    exact he.symm.trans_le (card_le_card hs)
  · have hu := H.induceUnivIso.isTree_iff.mpr ht
    rw [← coe_univ] at hu
    have h := card_le_largestInducedTreeSize hu
    rw [card_univ] at h
    exact (Fintype.card_coe (cutPart G S c)).symm.trans_le h

theorem sum_cutPart_card (G : SimpleGraph α) (S : Finset α)
    [Fintype (G.induce ((S : Set α)ᶜ)).ConnectedComponent] :
    (∑ c, (cutPart G S c).card) + S.card = Fintype.card α := by
  let H := G.induce ((S : Set α)ᶜ)
  have he : Sᶜ = univ.biUnion (cutPart G S) := by
    ext v
    rw [mem_compl,mem_biUnion]
    exact ⟨fun hv => ⟨H.connectedComponentMk ⟨v,hv⟩,mem_univ _,mem_cutPart.mpr ⟨hv,rfl⟩⟩,
      fun ⟨_,_,h⟩ => (mem_cutPart.mp h).choose⟩
  rw [← card_biUnion,← he]
  · exact card_compl_add_card _
  · intro c _ d _ h
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    obtain ⟨_,rfl⟩ := mem_cutPart.mp hv
    exact h (mem_cutPart.mp hv').choose_spec

variable [Nontrivial α]

/-- If a feedback vertex set has size s, the graph has at most
3s+2 vertices, less one vertex for each odd component left over. -/
theorem wow199_feedback_bound (G : SimpleGraph α) (hc : G.Connected)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hk : 2 ≤ vertexConnectivity G) (hn : 2 * vertexConnectivity G + 3 ≤ Fintype.card α)
    (S : Finset α) [Fintype (G.induce ((S : Set α)ᶜ)).ConnectedComponent]
    (ha : (G.induce ((S : Set α)ᶜ)).IsAcyclic) :
    Fintype.card α + (univ.filter fun c => (cutPart G S c).card % 2 = 1).card ≤
      3*S.card + 2 := by
  have hsum := sum_cutPart_card G S
  by_cases hs : 2 ≤ Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent
  · have h := (wow199_component_tree_budget G hc ht hk S hs).1
    simp only [componentTreeSize_of_forest ha] at h
    omega
  rw [Nat.card_eq_fintype_card] at hs
  have hodd := card_filter_le univ (fun c => (cutPart G S c).card % 2 = 1)
  rw [card_univ] at hodd
  have h : (∑ c, (cutPart G S c).card) ≤
      ∑ _c : (G.induce ((S : Set α)ᶜ)).ConnectedComponent, largestInducedTreeSize G := by
    apply sum_le_sum
    intro c _
    obtain ⟨T,_,he,hT⟩ := attain_induced_tree _ _ (cutPart_connected G S c)
    rw [← componentTreeSize_of_forest ha]
    exact he.symm.trans_le (card_le_largestInducedTreeSize hT)
  rw [sum_const,card_univ,smul_eq_mul] at h
  have := Nat.mul_le_mul_right (largestInducedTreeSize G) (show
    Fintype.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent ≤ 1 by omega)
  omega

end WOW199
