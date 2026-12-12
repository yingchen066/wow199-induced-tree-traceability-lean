/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.LeafTriples

/-!
# The set of all possible leaves of spanning trees with three leaves
-/

@[expose] public section
namespace WOW199
open SimpleGraph Finset
open scoped Classical

variable {α : Type*} [DecidableEq α] {G : SimpleGraph α} {x y z : α}

/-- A repeated visit at a prescribed vertex exhibits a leaf next to it. -/
theorem HasDoubleVisits.leaf_neighbor (h : HasDoubleVisits G) (hn : ¬HasHamiltonianPath G)
    (hx : ¬G.IsClique {v | G.Adj x v}) :
    ∃ u v w, G.Adj x u ∧ LeafTriple G u v w := by
  obtain ⟨L,hc,hm⟩ := h x hx
  obtain ⟨A,B,C,s,hb⟩ := ThreeArms.of_double hn hc hm
  have e := (s.swap.turn hb).adj
  rw [List.head_reverse] at e
  exact ⟨_,_,_,e,_,_,_,_,s.swap,rfl,rfl,rfl⟩

theorem TraceableWithout.leaf [Nontrivial α] (h : TraceableWithout G x)
    (hc : G.Connected) (hn : ¬HasHamiltonianPath G) : ∃ y z, LeafTriple G x y z := by
  obtain ⟨u,e⟩ := hc.preconnected.exists_adj_of_nontrivial x
  obtain ⟨L,hl,hch,hm⟩ := h
  have hu : u ∈ L := (hm _).mpr e.ne.symm
  have he : L ≠ [] := List.ne_nil_of_mem hu
  have s : LeafTriple.Attached G x (L.getLast he) [] L := by
    refine ⟨⟨List.IsChain.singleton _,hch,fun v => ?_⟩,he,rfl,u,hu,e⟩
    by_cases hv : v = x
    · simp [hv,hl.count,hm]
    · rw [List.count_cons_of_ne (Ne.symm hv),List.count_nil,hl.count,ite_eq_left ((hm v).mpr hv)]
  exact ⟨_,_,s.restore hn⟩

variable [Fintype α]

noncomputable def leafSet (G : SimpleGraph α) : Finset α :=
  univ.filter fun x => ∃ y z, LeafTriple G x y z

lemma mem_leafSet : x ∈ leafSet G ↔ ∃ y z, LeafTriple G x y z :=
  mem_filter.trans (and_iff_right (mem_univ _))

lemma LeafTriple.mem (h : LeafTriple G x y z) : x ∈ leafSet G := mem_leafSet.mpr ⟨_,_,h⟩

theorem leafSet_avoid {W : Finset α}
    (hw : W.card+2 ≤ pathCoverNumber (G.induce ((W : Set α)ᶜ))) :
    Disjoint (leafSet G) W := by
  apply Finset.disjoint_left.mpr
  intro v hv
  obtain ⟨y,z,h⟩ := mem_leafSet.mp hv
  exact h.pair.first.avoid hw

omit [Fintype α] [DecidableEq α] in
/-- Each independent set meets each closed neighborhood of a
simplicial vertex at most once. -/
theorem indepNum_le_of_simplicial_cover {S : Finset α}
    (hs : ∀ x ∈ S, G.IsClique {y | G.Adj x y})
    (hd : ∀ u, u ∈ S ∨ ∃ y ∈ S, G.Adj u y) : G.indepNum ≤ S.card := by
  have hall (u) : ∃ v ∈ S, u = v ∨ G.Adj u v := by
    rcases hd u with hu|⟨v,hv,e⟩
    · exact ⟨u,hu,.inl rfl⟩
    · exact ⟨v,hv,.inr e⟩
  choose f hf h using hall
  obtain ⟨I,hi,he⟩ := G.exists_isNIndepSet_indepNum
  rw [← he]
  refine card_le_card_of_injOn f (fun u _ => hf u) ?_
  intro u hu v hv heq
  by_contra ne
  apply hi hu hv ne
  have hv' : v = f u ∨ G.Adj v (f u) := heq.symm ▸ h v
  rcases h u with a|a <;> rcases hv' with b|b
  · exact (ne (a.trans b.symm)).elim
  · rwa [a,adj_comm]
  · rwa [b]
  · exact hs _ (hf u) a.symm b.symm ne

variable [Nontrivial α]

theorem LeafTriple.neighbors (h : LeafTriple G x y z) (hc : G.Connected)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) (hk : 3 ≤ vertexConnectivity G)
    (hn : ¬HasHamiltonianPath G) :
    ∃ S : Finset α, vertexConnectivity G + 2 ≤ S.card ∧ S ⊆ leafSet G ∧
      ∀ u ∈ S, JoinEnds G x u ∧ ∃ v, LeafTriple G x u v := by
  obtain ⟨S,hs,hl,_⟩ := h.alternatives hc ht hk hn
  have hy : y ∉ S := fun hu => (hl _ hu).rotate.pair.ne rfl
  have hw (u) (hu : u ∈ insert y S) : ∃ v, LeafTriple G x u v := by
    rcases mem_insert.mp hu with rfl|hu
    · exact ⟨_,h⟩
    · exact ⟨_,(hl _ hu).rotate.rotate.swap⟩
  refine ⟨insert y S,by rw [card_insert_of_notMem hy]; omega,?_,?_⟩
  · intro u hu
    obtain ⟨v,t⟩ := hw u hu
    exact t.rotate.mem
  · intro u hu
    obtain ⟨v,t⟩ := hw u hu
    exact ⟨t.pair,v,t⟩

/-- The forbidden sets may differ for the three leaves. -/
theorem LeafTriple.avoid (h : LeafTriple G x y z) (hc : G.Connected)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) (hk : 3 ≤ vertexConnectivity G)
    (hn : ¬HasHamiltonianPath G) (U V W : Finset α)
    (hu : U.card ≤ vertexConnectivity G) (hv : V.card ≤ vertexConnectivity G)
    (hw : W.card ≤ vertexConnectivity G) :
    ∃ a b c, LeafTriple G a b c ∧ a ∉ U ∧ b ∉ V ∧ c ∉ W := by
  have step {a b c} (s : LeafTriple G a b c) {Z : Finset α} (hz : Z.card ≤ vertexConnectivity G) :
      ∃ d ∉ Z, LeafTriple G a b d := by
    obtain ⟨S,hs,hl,_⟩ := s.alternatives hc ht hk hn
    obtain ⟨d,hd,he⟩ := not_subset.mp (show ¬S ⊆ Z from fun sub =>
      (show Z.card < S.card by omega).not_ge (card_le_card sub))
    exact ⟨_,he,hl d hd⟩
  obtain ⟨a,ha,t⟩ := step h.rotate hu
  obtain ⟨b,hb,s⟩ := step t.rotate hv
  obtain ⟨c,hc',r⟩ := step s.rotate hw
  exact ⟨_,_,_,r,ha,hb,hc'⟩

end WOW199
