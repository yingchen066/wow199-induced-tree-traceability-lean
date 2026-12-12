/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.RegionOrder

/-!
# A cut forcing too many paths

In an order-minimal counterexample, a cut leaving more than |W|+1
paths in every path cover has severe restrictions on each nonsingleton
component. Use the replacement on just that component.
-/

@[expose] public section
namespace WOW199
open SimpleGraph Finset
open scoped Classical

namespace Region
variable {α β γ : Type*} [DecidableEq α] {G : SimpleGraph α} {C S W : Finset α}

omit [DecidableEq α] in
private lemma combine {H : SimpleGraph β} {K : SimpleGraph γ}
    {P : List (List β)} {Q : List (List γ)} (hp : IsPathCover H P) (hq : IsPathCover K Q)
    (f : H →g G) (g : K →g G) (hf : Function.Injective f) (hg : Function.Injective g)
    (hd : ∀ a b, f a ≠ g b) (hc : ∀ v, (∃ a, f a = v) ∨ ∃ b, g b = v) :
    IsPathCover G (P.map (List.map f) ++ Q.map (List.map g)) := by
  unfold IsPathCover
  simp only [List.flatten_append,← List.map_flatten]
  refine ⟨?_,List.nodup_append.mpr ⟨hp.2.1.map hf,hq.2.1.map hg,?_⟩,?_⟩
  · intro L h
    rcases List.mem_append.mp h with h|h
    · obtain ⟨A,hA,rfl⟩ := List.mem_map.mp h
      obtain ⟨hn,he⟩ := hp.1 _ hA
      exact ⟨by simpa using hn,(List.isChain_map _).mpr (he.imp fun _ _ e => f.map_adj e)⟩
    · obtain ⟨B,hB,rfl⟩ := List.mem_map.mp h
      obtain ⟨hn,he⟩ := hq.1 _ hB
      exact ⟨by simpa using hn,(List.isChain_map _).mpr (he.imp fun _ _ e => g.map_adj e)⟩
  · intro a ha b hb h
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hb
    exact hd u v h
  · intro v
    rcases hc v with ⟨a,rfl⟩|⟨b,rfl⟩
    · exact List.mem_append_left _ (List.mem_map_of_mem (hp.2.2 a))
    · exact List.mem_append_right _ (List.mem_map_of_mem (hq.2.2 b))

variable [Fintype α]

theorem combine_covers (hd : Disjoint C W) :
    pathCoverNumber (G.induce ((W : Set α)ᶜ)) ≤
    pathCoverNumber (G.induce (C : Set α)) +
      pathCoverNumber (G.induce ((↑(C ∪ W) : Set α)ᶜ)) := by
  let f : G.induce (C : Set α) →g G.induce ((W : Set α)ᶜ) :=
    ⟨fun v => ⟨v.val,disjoint_left.mp hd v.2⟩,fun h => h⟩
  let g : G.induce ((↑(C ∪ W) : Set α)ᶜ) →g G.induce ((W : Set α)ᶜ) :=
    ⟨fun v => ⟨v.val,fun h => v.2 (mem_union_right _ h)⟩,fun h => h⟩
  have hf : Function.Injective f := fun _ _ h =>
    Subtype.ext (congrArg (fun x : ↥((W : Set α)ᶜ) => x.val) h)
  have hg : Function.Injective g := fun _ _ h =>
    Subtype.ext (congrArg (fun x : ↥((W : Set α)ᶜ) => x.val) h)
  have hdis (a b) (h : f a = g b) : False := by
    have he : a.val = b.val := congrArg (fun x : ↥((W : Set α)ᶜ) => x.val) h
    exact b.2 (mem_union_left _ (he ▸ a.2 : b.val ∈ C))
  have hall (v : ↥((W : Set α)ᶜ)) : (∃ a, f a = v) ∨ ∃ b, g b = v := by
    by_cases h : v.val ∈ C
    · exact .inl ⟨⟨_,h⟩,rfl⟩
    · exact .inr ⟨⟨v.val,fun he => (mem_union.mp he).elim h v.2⟩,rfl⟩
  obtain ⟨P,hp,he⟩ := (pathCoverNumber_spec (G.induce (C : Set α))).1
  obtain ⟨Q,hq,he'⟩ := (pathCoverNumber_spec (G.induce ((↑(C ∪ W) : Set α)ᶜ))).1
  have := (pathCoverNumber_spec _).2 _ (combine hp hq f g hf hg hdis hall)
  rwa [List.length_append,List.length_map,List.length_map,he,he'] at this

/-- Realize the region hypothesis for a whole component of an arbitrary cut. -/
theorem of_component (G : SimpleGraph α) (W : Finset α)
    (c d : (G.induce ((W : Set α)ᶜ)).ConnectedComponent) (hne : c ≠ d) :
    ∃ S ⊆ W, Region G (cutPart G W c) S ∧ Disjoint (cutPart G W c) W := by
  let C := cutPart G W c
  let S := W.filter (fun v => ∃ u ∈ C, G.Adj v u)
  have hs : S ⊆ W := filter_subset ..
  have hd : Disjoint C W := disjoint_left.mpr fun _ h => (mem_cutPart.mp h).choose
  refine ⟨S,hs,⟨cutPart_connected ..,disjoint_of_subset_right hs hd,?_,
    fun _ h => (mem_filter.mp h).2,?_⟩,hd⟩
  · intro u hu v e
    by_cases h : v ∈ W
    · exact mem_union_right _ (mem_filter.mpr ⟨h,u,hu,e.symm⟩)
    obtain ⟨hu,he⟩ := mem_cutPart.mp hu
    have ev : (G.induce ((W : Set α)ᶜ)).Adj ⟨v,h⟩ ⟨u,hu⟩ := e.symm
    exact mem_union_left _ (mem_cutPart.mpr ⟨h,(ConnectedComponent.sound ev.reachable).trans he⟩)
  · obtain ⟨v,h⟩ := Quot.exists_rep d
    refine ⟨v.val,fun hv => ?_⟩
    obtain ⟨_,he⟩ := mem_cutPart.mp ((mem_union.mp hv).resolve_right (fun hh => v.2 (hs hh)))
    exact hne (he.symm.trans h)

end Region

namespace RegionPaths
variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α} {C S W : Finset α}

theorem overload (h : RegionPaths G) (s : Region G C S)
    (hw : S ⊆ W) (hd : Disjoint C W)
    {r : ℕ} (hr : Region.Branches G C S r) (hl : r < C.card)
    (hgap : W.card+2 ≤ pathCoverNumber (G.induce ((W : Set α)ᶜ))) :
    r+1 ≤ pathCoverNumber (G.induce (C : Set α)) := by
  have := h.cover s hr hl hw hd
  have := Region.combine_covers (G := G) hd
  omega

/-- A nonsingleton component cannot itself be covered by two paths
if the cut already forces more than |W|+1 paths in total. -/
theorem component_barrier (h : RegionPaths G) (W : Finset α)
    (c d : (G.induce ((W : Set α)ᶜ)).ConnectedComponent) (hne : c ≠ d)
    (hl : 2 ≤ (cutPart G W c).card)
    (hgap : W.card+2 ≤ pathCoverNumber (G.induce ((W : Set α)ᶜ))) :
    let H := G.induce (cutPart G W c : Set α)
    ¬HasHamiltonianPath H ∧ 3 ≤ pathCoverNumber H ∧
      4 ≤ largestInducedTreeSize H ∧ largestInducedTreeSize H + 2 ≤ 2 * pathCoverNumber H := by
  intro H
  obtain ⟨S,hs,s,hd⟩ := Region.of_component G W c d hne
  have ho : 2 ≤ pathCoverNumber H := h.overload s hs hd s.one hl hgap
  have hn : ¬HasHamiltonianPath H := by
    rintro ⟨_,_,p,hp⟩
    have hc : IsPathCover H [p.support] := by
      refine ⟨?_,by simpa using hp.isPath.support_nodup,fun v => by simpa using hp.mem_support v⟩
      intro L hL
      obtain rfl := List.mem_singleton.mp hL
      exact ⟨p.support_ne_nil,p.isChain_adj_support⟩
    have := (pathCoverNumber_spec H).2 _ hc
    simp only [List.length_singleton] at this
    omega
  have ht : 4 ≤ largestInducedTreeSize H := by
    let : Nontrivial ↥(cutPart G W c : Set α) :=
      Fintype.one_lt_card_iff_nontrivial.mp (hl.trans_eq (Fintype.card_coe (cutPart G W c)).symm)
    by_contra! h'
    exact hn (largestInducedTreeSize_le_three_traceable H s.connected (by omega))
  have hh := h.half s hl hs hd
  have ha := Region.combine_covers (G := G) hd
  unfold H at *
  exact ⟨hn,by omega,ht,by omega⟩

end RegionPaths
end WOW199
