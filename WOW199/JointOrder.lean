/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.TwoInsertions
public import WOW199.JointSlots
public import WOW199.JoinBound

/-!
# The two independent set bounds for a longest path

Write p for its order and q for the number of omitted vertices. Either
the omitted vertices have at most α(G) - q - 1 neighbors in total, or
the pool of replacements gives 2p + α(G) ≥ 6κ + 4 + q.
-/

@[expose] public section
namespace WOW199.LongestChain
open SimpleGraph Finset DominatingLongest
open scoped Classical

variable {α : Type*} [DecidableEq α] [Fintype α] [Nontrivial α]
    {G : SimpleGraph α} {P : List α}

private lemma mem_contacts {β : Type*} [DecidableEq β] [Fintype β] {A : SimpleGraph β}
    {L : List β} {a : β} : a ∈ contacts A L ↔ ∃ u ∉ L, A.Adj u a := by
  simp [contacts]

theorem alternatives (s : LongestChain G P) (hc : G.Connected) (hn : ¬HasHamiltonianPath G)
    (hp : P.length ≤ 3 * vertexConnectivity G + 1) :
    ∃ I : Finset α, G.IsIndepSet (I : Set α) ∧
      ((∃ S : Finset α, (∀ u, u ∈ S ↔ ∃ x ∉ P, G.Adj x u) ∧
        vertexConnectivity G ≤ S.card ∧
        I.card + P.length = Fintype.card α + S.card + 1) ∨
       6 * vertexConnectivity G + 4 + Fintype.card α ≤ 3 * P.length + I.card) := by
  let H := joinK1 G
  let C := none :: P.map some
  have hd : DominatingLongest H C := s.short_augment hc hp
  have hmiss : ∃ v, v ∉ P := by
    by_contra! h
    exact hn (hasHamiltonianPath_of_chain P s.simple s.chain h)
  obtain ⟨v,hv⟩ := hmiss
  have he : some v ∉ C := by simp [C,hv]
  have hlen : C.length = P.length + 1 := by simp [C]
  have hq := card_compl_add_card C.toFinset
  rw [List.toFinset_card_of_nodup hd.cycle.2.1,Fintype.card_option,hlen] at hq
  have hm : 0 < C.toFinsetᶜ.card := card_pos.mpr ⟨some v,mem_compl.mpr
    (fun h => he (List.mem_toFinset.mp h))⟩
  have hk (x : Option α) : vertexConnectivity G + 1 ≤ (neighbors H x).card := by
    rw [← joinK1_vertexConnectivity G]
    exact IndependentClosure.min_degree H x
  by_cases h : ∀ x ∉ C, ∀ y ∉ C, (DominatingLongest.slots H C x ∩ DominatingLongest.slots H C y).Nonempty
  · obtain ⟨J,hJ,hj⟩ := hd.successor_union h
    have hbound := (hk (some v)).trans (card_le_card (neighbors_subset he))
    obtain ⟨I,hi,hI⟩ := (joinK1_indepSet_proj hJ (by omega)).2
    let S := univ.filter fun a => ∃ x ∉ P, G.Adj x a
    have hs (a : α) : a ∈ S ↔ ∃ x ∉ P, G.Adj x a := by simp [S]
    have ht : contacts H C = insert none (S.image some) := by
      ext a
      cases a with
      | none =>
        exact iff_of_true (mem_contacts.mpr ⟨some v,he,trivial⟩) (mem_insert_self ..)
      | some a =>
        simp only [mem_contacts,mem_insert,reduceCtorEq,false_or]
        simp only [Finset.mem_image,Option.some.injEq,exists_eq_right,hs]
        constructor
        · rintro ⟨(_|x),hx,e⟩
          · exact (hx (List.mem_cons_self ..)).elim
          · exact ⟨x,by simpa [C] using hx,e⟩
        · rintro ⟨x,hx,e⟩
          exact ⟨some x,by simp [C,hx],e⟩
    rw [ht,card_insert_of_notMem (by simp),card_image_of_injective _ (Option.some_injective α)]
      at hbound hj
    exact ⟨I,hI,Or.inl ⟨S,hs,by omega,by omega⟩⟩
  · push Not at h
    obtain ⟨x,hx,y,hy,h⟩ := h
    have h0 : (DominatingLongest.slots H C x ∩ DominatingLongest.slots H C y).card = 0 :=
      Finset.card_eq_zero.mpr h
    have hc' := hd.common_slots hx hy
    have h1 := hk x
    have h2 := hk y
    obtain ⟨I,hi,hI⟩ := (joinK1_indepSet_proj hd.pool_independent (by omega)).2
    exact ⟨I,hI,Or.inr (by omega)⟩

/-- A small independence number forces the omitted vertices to be
false twins. This statement does not use any induced-tree hypothesis. -/
theorem common_neighborhood (s : LongestChain G P) (hc : G.Connected)
    (hn : ¬HasHamiltonianPath G) (hp : 2 * P.length ≤ 5 * vertexConnectivity G + 2)
    (ha : ∀ I : Finset α, G.IsIndepSet (I : Set α) →
      I.card + P.length ≤ Fintype.card α + vertexConnectivity G + 1) :
    ∃ S : Finset α, S.card = vertexConnectivity G ∧
      ∀ x ∉ P, ∀ u, G.Adj x u ↔ u ∈ S := by
  obtain ⟨I,hi,h⟩ := s.alternatives hc hn (by omega)
  have := ha I hi
  rcases h with ⟨S,hs,hk,hu⟩ | h
  · have he : S.card = vertexConnectivity G := by omega
    refine ⟨S,he,fun x hx u => ?_⟩
    have hsub : univ.filter (G.Adj x) ⊆ S := fun v hv =>
      (hs v).mpr ⟨x,hx,(mem_filter.mp hv).2⟩
    rw [← eq_of_subset_of_card_le hsub (he.le.trans (IndependentClosure.min_degree G x))]
    simp
  · omega

end WOW199.LongestChain
