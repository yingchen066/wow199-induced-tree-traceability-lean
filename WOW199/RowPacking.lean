/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.StrictClosure

/-!
# Packing in the original graph before closing the rows

Once the potential joining vertices are known, the required triples
can be chosen in the original graph. The additional edges are used only
to link the paths obtained from the packing.
-/

@[expose] public section
namespace WOW199
open Finset SimpleGraph IndependentClosure AnchoredPaths
open scoped Classical

variable {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    {I S H R T : Finset α}

lemma AnchoredPaths.Packed.thin (p : Packed G R T) {n : ℕ} (hn : n ≤ R.card) :
    ∃ U ⊆ R, ∃ V ⊆ T, Packed G U V ∧ U.card = n := by
  induction p with
  | empty => exact ⟨_,Subset.rfl,_,Subset.rfl,.empty,by rw [card_empty] at hn ⊢; omega⟩
  | @add R T x a b p hx ha hb hab e f ih =>
    by_cases h : n ≤ R.card
    · obtain ⟨U,hU,V,hV,q,he⟩ := ih h
      exact ⟨_,hU.trans (subset_insert ..),_,hV.trans
        ((subset_insert ..).trans (subset_insert ..)),q,he⟩
    · refine ⟨_,Subset.rfl,_,Subset.rfl,p.add hx ha hb hab e f,?_⟩
      rw [card_insert_of_notMem hx] at hn ⊢
      omega

variable [Fintype α] [Nontrivial α]

/-- A sufficient condition for traceability with a prescribed set H of
joining vertices. No condition on the edges within H is required. -/
theorem traceable_of_row_packing (hc : G.Connected)
    (hi : G.IsIndepSet (I : Set α))
    (hmax : ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ I.card)
    (hcov : I ∪ S = univ) (hdis : Disjoint I S)
    (hrow : ∀ x ∈ H, row G I S x)
    (htgt : ∀ y ∈ S \ H, target G I S y)
    (p : Packed G R T) (hr : R ⊆ S \ H) (ht : T ⊆ I)
    (hb : I.card ≤ H.card + 1 + R.card) :
    HasHamiltonianPath G := by
  by_contra hn
  obtain ⟨D,hle,hI,hno,hclose⟩ := close_rows hi hcov hdis hn
  have hs : H ⊆ S := fun x hx => (hrow x hx).1
  have hp : H ∪ (I ∪ (S \ H)) = univ := by
    rw [union_left_comm,union_sdiff_of_subset hs,hcov]
  have hj (x) (hx : x ∈ H) (y) (hy : y ∈ I ∪ (S \ H)) : D.Adj x y := by
    apply hclose _ (hrow x hx)
    · exact (mem_union.mp hy).elim Or.inl (htgt y)
    · rintro rfl
      exact (mem_union.mp hy).elim (disjoint_right.mp hdis (hs hx))
        fun h => (mem_sdiff.mp h).2 hx
  have hα (J : Finset α) (h : D.IsIndepSet (J : Set α)) : J.card ≤ I.card :=
    hmax J (fun _ hu _ hv hne e => h hu hv hne (hle e))
  apply hno
  by_cases h : I.card ≤ H.card+1
  · exact large_join (hc.mono hle) hp hj _ hα h (card_le_card subset_union_left)
  obtain ⟨U,hU,V,hV,q,he⟩ := p.thin (show I.card - (H.card+1) ≤ R.card by omega)
  have q' : Packed D U V := by
    clear hU hV he
    induction q with
    | empty => exact .empty
    | add _ hx ha hb hab e f ih => exact ih.add hx ha hb hab (hle e) (hle f)
  exact traceable_of_packed_join hI hα q' (hV.trans ht) (hU.trans hr)
    (hdis.symm.mono_left sdiff_subset) hp hj (by omega)

/-- Select H by the number of neighbors in a maximum independent set.
All parameters and all edges in the packing refer to the input graph. -/
theorem traceable_of_degree_packing (hc : G.Connected)
    (hi : G.IsIndepSet (I : Set α))
    (hmax : ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ I.card)
    (hcov : I ∪ S = univ) (hdis : Disjoint I S)
    (hsize : S.card ≤ 2 * vertexConnectivity G)
    (hbal : 2*S.card ≤ 2 * vertexConnectivity G + I.card + 1)
    (hh : ∀ x, x ∈ H ↔ x ∈ S ∧ S.card < vertexConnectivity G + (I.filter (G.Adj x)).card)
    (p : Packed G R T) (hr : R ⊆ S \ H) (ht : T ⊆ I)
    (hb : I.card ≤ H.card + 1 + R.card) :
    HasHamiltonianPath G := by
  apply traceable_of_row_packing hc hi hmax hcov hdis _ _ p hr ht hb
  · intro x hx
    obtain ⟨hxs,hx'⟩ := (hh x).mp hx
    refine ⟨hxs,fun a ha _ => ?_⟩
    have := column_bound hi hcov (min_degree G) a ha
    omega
  · intro y hy
    obtain ⟨hys,hny⟩ := mem_sdiff.mp hy
    have hle : vertexConnectivity G + (I.filter (G.Adj y)).card ≤ S.card :=
      le_of_not_gt fun h => hny ((hh y).mpr ⟨hys,h⟩)
    have hdeg := min_degree G y
    rw [← hcov,filter_union,card_union_of_disjoint
      (hdis.mono (filter_subset _ _) (filter_subset _ _))] at hdeg
    exact Or.inr ⟨hys,Or.inr ⟨hsize,by omega⟩⟩

end WOW199
