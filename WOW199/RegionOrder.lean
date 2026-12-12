/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.RegionPair

/-!
# Boundary replacements in a minimum-order counterexample

The same graph satisfies all the replacement tests. The order
induction will be discharged in the main assembly.
-/

@[expose] public section
namespace WOW199
open SimpleGraph Finset
open scoped Classical

/-- For every region, every strictly smaller replacement with
at most the minimum rooted branch weight has a spanning path. -/
def RegionPaths {α : Type*} [DecidableEq α] (G : SimpleGraph α) : Prop :=
  ∀ C S, Region G C S → ∀ U : Finset α, (∀ v ∉ C, v ∈ U) →
    (U ∩ C).card < C.card → Region.Branches G C S (U ∩ C).card →
      HasHamiltonianPath (Region.reduced G C S U)

variable {α : Type*} [DecidableEq α] {G : SimpleGraph α} {C S U W : Finset α}

lemma Region.one (s : Region G C S) : Region.Branches G C S 1 := by
  intro x hx
  obtain ⟨v,hv,e⟩ := s.touch x hx
  exact ⟨{v},singleton_subset_iff.mpr hv,by simp,
    isTree_induce_insert_of_unique_adj (isTree_induce_singleton G v) (by simp [e.ne])
      (mem_singleton_self _) e (fun _ h _ => mem_singleton.mp h)⟩

variable [Fintype α]

/-- This is an ordinary strong induction hypothesis, specialized
to induced vertex types. No hypothesis about the path cover is used. -/
theorem RegionPaths.of_smaller [Nontrivial α] (hc : G.Connected)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (ih : ∀ U : Finset α, U.card < Fintype.card α → 1 < U.card →
      ∀ H : SimpleGraph ↥(U : Set α), H.Connected →
        largestInducedTreeSize H - 2 ≤ vertexConnectivity H → HasHamiltonianPath H) :
    RegionPaths G := by
  intro C S s U hu hl hr
  have hk := one_le_vertexConnectivity_of_connected hc
  have hn := s.boundary_size.trans_lt (s.enough hu)
  have he : U.card < Fintype.card α := by
    by_contra! h
    have he := eq_univ_of_card U (le_antisymm (card_le_univ _) h)
    simp [he] at hl
  have hcon := s.connectivity hu hk
  have hc' := connected_of_one_le_vertexConnectivity (hk.trans hcon)
  exact ih U he (hk.trans_lt hn) _ hc'
    ((Nat.sub_le_sub_right (s.tree_size hc' hr) 2).trans (ht.trans hcon))

namespace RegionPaths

theorem cover (h : RegionPaths G) (s : Region G C S)
    {r : ℕ} (hr : Region.Branches G C S r) (hl : r < C.card)
    (hw : S ⊆ W) (hd : Disjoint C W) :
    pathCoverNumber (G.induce ((↑(C ∪ W) : Set α)ᶜ)) + r ≤ W.card+1 := by
  obtain ⟨D,hD,he⟩ := exists_subset_card_eq hl.le
  let U := Cᶜ ∪ D
  have hu (v) (hv : v ∉ C) : v ∈ U := mem_union_left _ (mem_compl.mpr hv)
  have he' : U ∩ C = D := by
    ext v
    simp only [U,mem_inter,mem_union,mem_compl]
    exact ⟨fun h => h.1.resolve_left (not_not.mpr h.2),fun hv => ⟨.inr hv,hD hv⟩⟩
  have he'' : (U ∩ C).card = r := he' ▸ he
  have hp := h C S s U hu (by omega) (he''.symm ▸ hr)
  simpa only [he''] using s.path_cover hu hp hw hd

/-- A numerical bound that does not require computing rooted trees. -/
theorem half (h : RegionPaths G) (s : Region G C S) (hl : 2 ≤ C.card)
    (hw : S ⊆ W) (hd : Disjoint C W) :
    pathCoverNumber (G.induce ((↑(C ∪ W) : Set α)ᶜ)) +
      (largestInducedTreeSize (G.induce (C : Set α))+1)/2 ≤ W.card+1 := by
  obtain ⟨T,hT,he,ht⟩ := attain_induced_tree G C s.connected
  have := card_le_card hT
  refine h.cover s ?_ (by omega) hw hd
  intro x hx
  obtain ⟨v,hv,e⟩ := s.touch _ hx
  obtain ⟨B,hB,hs,hb⟩ := rooted_half s.connected hT ht (fun h' => s.off h' hx) hv e
  exact ⟨B,hB,by omega,hb⟩

theorem pair {x y : α} (h : RegionPaths G) (s : Region G {x,y} S) (e : G.Adj x y)
    (hn : ¬HasHamiltonianPath G) (hx : ¬TraceableWithout G x) (hy : ¬TraceableWithout G y) :
    HasHamiltonianPath (Region.reduced G {x,y} S univ) := by
  let U := (univ : Finset α).erase y
  have hu (v) (hv : v ∉ ({x,y} : Finset α)) : v ∈ U :=
    mem_erase.mpr ⟨fun h' => hv (by simp [h']),mem_univ _⟩
  have he : U ∩ {x,y} = {x} := by
    ext v
    simp [U]
    grind
  have hp := h _ _ s U hu (by simp [he,e.ne]) (by rw [he,card_singleton]; exact s.one)
  refine (s.restore e hp).resolve_left fun hh => ?_
  exact hy (((Contract.open_path e hh).resolve_left hn).resolve_left hx)

theorem pair_cover {x y : α} (h : RegionPaths G) (s : Region G {x,y} S) (e : G.Adj x y)
    (hn : ¬HasHamiltonianPath G) (hx : ¬TraceableWithout G x) (hy : ¬TraceableWithout G y)
    (hw : S ⊆ W) (hd : Disjoint ({x,y} : Finset α) W) :
    pathCoverNumber (G.induce ((↑(({x,y} : Finset α) ∪ W) : Set α)ᶜ)) + 1 ≤ W.card := by
  have := s.path_cover (fun v _ => mem_univ v) (h.pair s e hn hx hy) hw hd
  rw [univ_inter,card_pair e.ne] at this
  omega

end RegionPaths
end WOW199
