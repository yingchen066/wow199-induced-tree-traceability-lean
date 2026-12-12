/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.VisitCut

/-!
# Region replacement and spanning walks on the same graph

For a connected nonclique the path cover number is strictly smaller
than the independence number. This gives room for as many markers as
paths in a minimum cover, provided the rooted branches permit it.
-/

@[expose] public section
namespace WOW199
open SimpleGraph Finset
open scoped Classical

/-- The replacements whose independence number is forced to drop. -/
def IndepRegions {α : Type*} [DecidableEq α] (G : SimpleGraph α) : Prop :=
  ∀ C S, Region G C S → ∀ U : Finset α, (∀ v ∉ C, v ∈ U) →
    max 1 (U ∩ C).card < (G.induce (C : Set α)).indepNum →
    Region.Branches G C S (U ∩ C).card → HasHamiltonianPath (Region.reduced G C S U)

variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α} {C S W : Finset α}

theorem IndepRegions.of_smaller [Nontrivial α] (hc : G.Connected)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (ih : ∀ U : Finset α, 1 < U.card → ∀ H : SimpleGraph ↥(U : Set α),
      H.indepNum < G.indepNum → H.Connected →
      largestInducedTreeSize H - 2 ≤ vertexConnectivity H → HasHamiltonianPath H) :
    IndepRegions G := by
  intro C S s U hu hl hr
  have hk := one_le_vertexConnectivity_of_connected hc
  have hn := s.boundary_size.trans_lt (s.enough hu)
  have hcon := s.connectivity hu hk
  have hc' := connected_of_one_le_vertexConnectivity (hk.trans hcon)
  have := s.indep_bound U
  exact ih U (hk.trans_lt hn) _ (by omega) hc'
    ((Nat.sub_le_sub_right (s.tree_size hc' hr) 2).trans (ht.trans hcon))

theorem Region.cover_lt_indep (s : Region G C S)
    (hi : 2 ≤ (G.induce (C : Set α)).indepNum) :
    pathCoverNumber (G.induce (C : Set α)) < (G.induce (C : Set α)).indepNum := by
  let H := G.induce (C : Set α)
  by_cases h2 : 2 ≤ pathCoverNumber H
  · let : Nontrivial ↥(C : Set α) := by
      obtain ⟨A,_,he⟩ := H.exists_isNIndepSet_indepNum
      exact Fintype.one_lt_card_iff_nontrivial.mp ((hi.trans_eq he.symm).trans (card_le_univ A))
    obtain ⟨I,hI,he⟩ := connected_pi_ge_two_alpha_ge_pi_add_one H s.connected h2
      (pathCoverNumber_spec H).2
    exact he.symm.trans_le hI.card_le_indepNum
  exact lt_of_lt_of_le (not_le.mp h2) hi

namespace IndepRegions

theorem cover (h : IndepRegions G) (s : Region G C S)
    {r : ℕ} (hr : Region.Branches G C S r)
    (hl : max 1 r < (G.induce (C : Set α)).indepNum)
    (hw : S ⊆ W) (hd : Disjoint C W) :
    pathCoverNumber (G.induce ((↑(C ∪ W) : Set α)ᶜ)) + r ≤ W.card+1 := by
  obtain ⟨A,_,he⟩ := (G.induce (C : Set α)).exists_isNIndepSet_indepNum
  have hl' : (G.induce (C : Set α)).indepNum ≤ C.card :=
    he.symm.trans_le ((card_le_univ A).trans_eq (Fintype.card_coe C))
  obtain ⟨D,hD,hd'⟩ := exists_subset_card_eq (show r ≤ C.card by omega)
  let U := Cᶜ ∪ D
  have hu (v) (hv : v ∉ C) : v ∈ U := mem_union_left _ (mem_compl.mpr hv)
  have he' : U ∩ C = D := by
    ext v
    simp only [U,mem_inter,mem_union,mem_compl]
    exact ⟨fun h => h.1.resolve_left (not_not.mpr h.2),fun hv => ⟨.inr hv,hD hv⟩⟩
  have he'' : (U ∩ C).card = r := he' ▸ hd'
  have hp := h C S s U hu (by omega) (he''.symm ▸ hr)
  simpa only [he''] using s.path_cover hu hp hw hd

/-- Every nonsingleton component of such a cut must have a boundary
vertex whose rooted branch cannot supply one marker for each path. -/
theorem branch_gap (h : IndepRegions G) (s : Region G C S)
    (hv : HasSpanningWalks G) (hi : IndependentSimplicial G)
    (hw : S ⊆ W) (hd : Disjoint C W) (hl : 2 ≤ C.card)
    (hg : W.card+2 ≤ pathCoverNumber (G.induce ((W : Set α)ᶜ)))
    {r : ℕ} (hr : Region.Branches G C S r) :
    r < pathCoverNumber (G.induce (C : Set α)) := by
  have h2 := s.two_independent hv hi hw hl hg
  have hα := s.cover_lt_indep h2
  by_contra! hk
  have hb : Region.Branches G C S (pathCoverNumber (G.induce (C : Set α))) := by
    intro x hx
    obtain ⟨B,hB,he,ht⟩ := hr x hx
    exact ⟨B,hB,hk.trans he,ht⟩
  have := h.cover s hb (by omega) hw hd
  have := Region.combine_covers (G := G) hd
  omega

theorem component (h : IndepRegions G) (s : Region G C S)
    (hv : HasSpanningWalks G) (hi : IndependentSimplicial G)
    (hw : S ⊆ W) (hd : Disjoint C W) (hl : 2 ≤ C.card)
    (hg : W.card+2 ≤ pathCoverNumber (G.induce ((W : Set α)ᶜ))) :
    let D := G.induce (C : Set α)
    ¬HasHamiltonianPath D ∧ 3 ≤ pathCoverNumber D ∧
      largestInducedTreeSize D + 2 ≤ 2 * pathCoverNumber D := by
  intro D
  have h2 : 1 < pathCoverNumber D := h.branch_gap s hv hi hw hd hl hg s.one
  have hn : ¬HasHamiltonianPath D := by
    rintro ⟨_,_,p,hp⟩
    have hc : IsPathCover D [p.support] := by
      refine ⟨?_,by simpa using hp.isPath.support_nodup,fun v => by simpa using hp.mem_support v⟩
      intro L hL
      obtain rfl := List.mem_singleton.mp hL
      exact ⟨p.support_ne_nil,p.isChain_adj_support⟩
    exact h2.not_ge ((pathCoverNumber_spec D).2 _ hc)
  let : Nontrivial ↥(C : Set α) :=
    Fintype.one_lt_card_iff_nontrivial.mp (hl.trans_eq (Fintype.card_coe C).symm)
  have hn3 : ¬largestInducedTreeSize D ≤ 3 :=
    fun e => hn (largestInducedTreeSize_le_three_traceable D s.connected e)
  obtain ⟨T,hT,he,ht⟩ := attain_induced_tree G C s.connected
  have hb : Region.Branches G C S ((T.card+1)/2) := by
    intro x hx
    obtain ⟨v,hv,e⟩ := s.touch _ hx
    obtain ⟨B,hB,hs,hb⟩ := rooted_half s.connected hT ht (fun h' => s.off h' hx) hv e
    exact ⟨B,hB,by omega,hb⟩
  have := h.branch_gap s hv hi hw hd hl hg hb
  unfold D at *
  exact ⟨hn,by omega,by omega⟩

end IndepRegions
end WOW199
