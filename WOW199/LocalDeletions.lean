/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.WalkContacts

/-!
# Combining minimum-order restrictions with local completion
-/

@[expose] public section
namespace WOW199
open SimpleGraph Finset
open scoped Classical

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    {G : SimpleGraph α} {x y : α}

/-- No simplicial vertex can belong to a minimum cut leaving at
least one vertex. Every cut vertex sees every component. -/
theorem CommonMinCut.not_clique (h : CommonMinCut G x y)
    (hs : vertexConnectivity G < Fintype.card α) : ¬G.IsClique {v | G.Adj x v} := by
  obtain ⟨S,he,hx,_,hn⟩ := h
  let H := G.induce ((S : Set α)ᶜ)
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (Sᶜ : Finset α).card by
    have := card_compl_add_card S
    omega)
  let : Nonempty ↥((S : Set α)ᶜ) := ⟨⟨u,mem_compl.mp hu⟩⟩
  let : Finite H.ConnectedComponent := Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have ht : Nontrivial H.ConnectedComponent := by
    by_contra! h
    apply hn
    exact ⟨fun a b => ConnectedComponent.exact (Subsingleton.elim _ _)⟩
  have hsep : 2 ≤ Nat.card H.ConnectedComponent := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card_iff_nontrivial.mpr ht
  have hall (c : H.ConnectedComponent) : c ∈ compNbhd G S x := by
    have eq : (univ.filter fun v : ↥S => c ∈ compNbhd G S v.1) = univ :=
      eq_of_subset_of_card_le (subset_univ _) (by
        rw [card_univ,Fintype.card_coe,he]
        exact tight_column_degree G S hsep c)
    have hm : (⟨x,hx⟩ : ↥S) ∈ (univ.filter fun v : ↥S => c ∈ compNbhd G S v.1) :=
      eq.symm ▸ mem_univ _
    exact (mem_filter.mp hm).2
  obtain ⟨a,b,hab⟩ := exists_pair_ne H.ConnectedComponent
  obtain ⟨v,hv,ev⟩ := mem_compNbhd.mp (hall a)
  obtain ⟨w,hw,ew⟩ := mem_compNbhd.mp (hall b)
  intro hcl
  have ne : v.1 ≠ w.1 := fun e => hab (hv.symm.trans
    ((congrArg H.connectedComponentMk (Subtype.ext e)).trans hw))
  have e : H.Adj v w := hcl ev ew ne
  exact hab (hv.symm.trans ((ConnectedComponent.sound e.reachable).trans hw))

/-- If x and all its neighbors fail to have a spanning path after
deletion, x must have two anticomplete pairs in its neighborhood. -/
theorem SmallerAt.contacts (hs : SmallerAt x) (hw : HasSpanningWalks G)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hk : 2 ≤ vertexConnectivity G) (hsize : vertexConnectivity G + 2 ≤ Fintype.card α)
    (hn : ¬HasHamiltonianPath G) (hx : ¬TraceableWithout G x) :
    (∃ b, G.Adj x b ∧ TraceableWithout G b) ∨ AnticompletePairs G x := by
  have h := (hs.vertex ht hk hsize hx).1
  exact (hw x (h.not_clique (by omega))).contacts hn

end WOW199
