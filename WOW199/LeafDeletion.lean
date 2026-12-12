/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.LeafIndependence

/-!
# Deletion and contraction inside the neighborhood of a simplicial vertex

After deleting a simplicial vertex s the graph may already be
traceable. Opening an edge contraction must keep track of where
the two endpoints occur, so that s can be reinserted between them.
-/

@[expose] public section
namespace WOW199
open SimpleGraph Finset
open scoped Classical

/-- Induction on independence number, allowing changes of order and
vertex type. -/
def MinimalIndependence.{u} {α : Type u} (G : SimpleGraph α) : Prop :=
  ∀ {β : Type u} [Fintype β] [DecidableEq β] [Nontrivial β] (H : SimpleGraph β),
    H.indepNum < G.indepNum → H.Connected →
    largestInducedTreeSize H - 2 ≤ vertexConnectivity H → HasHamiltonianPath H

variable {α : Type*} [DecidableEq α] {G : SimpleGraph α} {s : α}
    {x y : ↥({s}ᶜ : Set α)}

theorem join_through_deleted (e : G.Adj x.val s) (f : G.Adj y.val s)
    (h : JoinEnds (G.induce ({s}ᶜ : Set α)) x y) : HasHamiltonianPath G := by
  obtain ⟨L,R,hp⟩ := h
  let : BEq ↥({s}ᶜ : Set α) := instBEqOfDecidableEq
  let P := (x :: L).reverse.map Subtype.val
  let Q := (y :: R).map Subtype.val
  have h1 : P.IsChain G.Adj := (List.isChain_map _).mpr
    (List.isChain_reverse.mpr (hp.first.imp fun _ _ a => a.symm))
  have hq : Q.IsChain G.Adj := (List.isChain_map _).mpr hp.second
  have h2 : (s :: Q).IsChain G.Adj := List.isChain_cons_cons.mpr ⟨f.symm,hq⟩
  have hc : (P ++ s :: Q).IsChain G.Adj := by
    apply MinimumCut.append_chain h1 h2
    intro _ _
    unfold P
    rw [List.getLast_map,List.getLast_reverse]
    exact e
  have hcount (v) : (P ++ s :: Q).count v = 1 := by
    rw [List.count_append]
    by_cases h : v = s
    · subst v
      have hs (A : List ↥({s}ᶜ : Set α)) : s ∉ A.map Subtype.val := by
        intro hh
        obtain ⟨a,_,h⟩ := List.mem_map.mp hh
        exact a.2 h
      rw [List.count_cons_self,List.count_eq_zero_of_not_mem (hs _),
        List.count_eq_zero_of_not_mem (hs _)]
    · let a : ↥({s}ᶜ : Set α) := ⟨v,h⟩
      rw [List.count_cons_of_ne (Ne.symm h)]
      change P.count a.val + Q.count a.val = _
      unfold P Q
      rw [List.count_map_of_injective _ _ Subtype.val_injective,
        List.count_map_of_injective _ _ Subtype.val_injective,List.count_reverse,hp.cover]
  let : Nonempty α := ⟨s⟩
  exact hasHamiltonianPath_of_chain _ (List.nodup_iff_count_le_one.mpr fun v => (hcount v).le)
    hc (fun v => List.count_pos_iff.mp (by rw [hcount]; decide))

variable [Fintype α] [Nontrivial α]

theorem nonleaf_contraction (hn : ¬HasHamiltonianPath G) (hk : 2 ≤ vertexConnectivity G)
    (hx : x.val ∉ leafSet G) (hy : y.val ∉ leafSet G)
    (ex : G.Adj x.val s) (ey : G.Adj y.val s) (e : G.Adj x.val y.val) :
    ¬HasHamiltonianPath (contractEdge (G.induce ({s}ᶜ : Set α)) x y) := by
  intro hp
  rcases Contract.cut_path (G := G.induce ({s}ᶜ : Set α)) (x := x) (y := y) e hp with h|h|h
  · exact hn (join_through_deleted ex ey h)
  · exact nonleaf_pair hn hk hx ex h
  · exact nonleaf_pair hn hk hy ey h

namespace MinimalIndependence

theorem neighbor (h : MinimalIndependence G)
    (hn : ¬HasHamiltonianPath G) (hk : 2 ≤ vertexConnectivity G)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (ho : vertexConnectivity G + 3 ≤ Fintype.card α)
    (hs : G.IsClique {v | G.Adj s v})
    (hi : (G.induce ({s}ᶜ : Set α)).indepNum < G.indepNum)
    (hx : x.val ∉ leafSet G) (ex : G.Adj x.val s) :
    let H := G.induce ({s}ᶜ : Set α)
    let D := H.induce ({x}ᶜ : Set ↥({s}ᶜ : Set α))
    vertexConnectivity H = vertexConnectivity G ∧
      CommonMinCut H x x ∧ vertexConnectivity D + 1 = vertexConnectivity G ∧
      largestInducedTreeSize D = largestInducedTreeSize G ∧
      largestInducedTreeSize G = vertexConnectivity G + 2 := by
  intro H D
  have hkH : vertexConnectivity G ≤ vertexConnectivity H :=
    (Contract.delete_or_cut G s (by omega) (by omega)).resolve_right fun e =>
      e.1.not_clique (by omega) hs
  have hc := Contract.delete_card s
  have hd := Contract.delete_card x
  let : Nontrivial ↥({s}ᶜ : Set α) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let : Nontrivial ↥({x}ᶜ : Set ↥({s}ᶜ : Set α)) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hkD : vertexConnectivity G - 1 ≤ vertexConnectivity D :=
    Contract.deletion_bound x _ (by omega) (by omega) (fun _ _ hS =>
      connected_induce_compl_of_card_lt_vertexConnectivity (by omega))
  have htH : largestInducedTreeSize H ≤ largestInducedTreeSize G :=
    largestInducedTreeSize_induce_le G _
  have htD : largestInducedTreeSize D ≤ largestInducedTreeSize H :=
    largestInducedTreeSize_induce_le H _
  have hbad : ¬largestInducedTreeSize D - 2 ≤ vertexConnectivity D := by
    intro hb
    have hiD : D.indepNum < G.indepNum := (indepNum_induce_le H _).trans_lt hi
    exact nonleaf_pair hn hk hx ex (Contract.deletion_path
      (h D hiD (connected_of_one_le_vertexConnectivity (by omega)) hb))
  have hkH' : vertexConnectivity H ≤ vertexConnectivity G := by
    by_contra! hl
    have hh : vertexConnectivity G ≤ vertexConnectivity D :=
      Contract.deletion_bound x _ (by omega) (by omega) (fun _ _ hS =>
        connected_induce_compl_of_card_lt_vertexConnectivity (by omega))
    omega
  have heq := le_antisymm hkH' hkH
  have cut := (Contract.delete_or_cut H x (by omega) (by omega)).resolve_left
    (show ¬vertexConnectivity H ≤ vertexConnectivity D from by omega)
  exact ⟨heq,cut.1,by omega,by omega,by omega⟩

/-- Since the joined endpoints would be consecutive, the contracted
graph cannot have a spanning path even when the deletion of s does. -/
theorem neighbors (h : MinimalIndependence G)
    (hn : ¬HasHamiltonianPath G) (hk : 2 ≤ vertexConnectivity G)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (ho : vertexConnectivity G + 3 ≤ Fintype.card α)
    (hs : G.IsClique {v | G.Adj s v})
    (hi : (G.induce ({s}ᶜ : Set α)).indepNum < G.indepNum)
    (hx : x.val ∉ leafSet G) (hy : y.val ∉ leafSet G)
    (ex : G.Adj x.val s) (ey : G.Adj y.val s) (ne : x ≠ y) :
    let H := G.induce ({s}ᶜ : Set α)
    let D := contractEdge H x y
    ¬HasHamiltonianPath D ∧
      (CommonMinCut H x y ∨ (vertexConnectivity G + 3 ≤ largestInducedTreeSize D ∧ BullEdge H x y)) := by
  intro H D
  have e : H.Adj x y := hs ex.symm ey.symm (fun he => ne (Subtype.ext he))
  have hno : ¬HasHamiltonianPath D := nonleaf_contraction hn hk hx hy ex ey e
  have he : vertexConnectivity H = vertexConnectivity G :=
    (h.neighbor hn hk ht ho hs hi hx ex).1
  have hc := Contract.delete_card s
  have hd := Contract.delete_card y
  let : Nontrivial ↥({s}ᶜ : Set α) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let : Nontrivial ↥({y}ᶜ : Set ↥({s}ᶜ : Set α)) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  refine ⟨hno,or_iff_not_imp_left.mpr fun hnc => ?_⟩
  have hkD : vertexConnectivity H ≤ vertexConnectivity D :=
    vertexConnectivity_contractEdge ne (by omega) (by omega) hnc
  have hiD : D.indepNum < G.indepNum := (indepNum_projection (G := H) (H := D) Subtype.val
    (fun _ _ n f => ⟨n,.inl (f.resolve_left (fun he => n (Subtype.ext he)))⟩)).trans_lt hi
  have hb : ¬largestInducedTreeSize D - 2 ≤ vertexConnectivity D :=
    fun hh => hno (h D hiD (connected_of_one_le_vertexConnectivity (by omega)) hh)
  refine ⟨by omega,?_⟩
  by_contra hbull
  have htD : largestInducedTreeSize D ≤ largestInducedTreeSize G :=
    (largestInducedTreeSize_contractEdge e hbull).trans (largestInducedTreeSize_induce_le G _)
  omega

end MinimalIndependence
end WOW199
