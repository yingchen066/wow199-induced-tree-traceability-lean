/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.LeafExchange

/-!
# Independent possible leaves

Each vertex in an independent set occupies at least one of the
simplicial closed neighborhoods, and each vertex outside the set
of possible leaves occupies at least two.
-/

@[expose] public section
namespace WOW199
open SimpleGraph Finset
open scoped Classical

variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
    {S I : Finset α} {s : α}

omit [Fintype α] in
theorem independent_double_count
    (hs : ∀ v ∈ S, G.IsClique {w | G.Adj v w})
    (h2 : ∀ x ∉ S, ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ G.Adj x a ∧ G.Adj x b)
    (hi : G.IsIndepSet (I : Set α)) : I.card + (I \ S).card ≤ S.card := by
  let B := fun x => S.filter fun y => x = y ∨ G.Adj x y
  have small (x) : (if x ∈ S then 1 else 2) ≤ (B x).card := by
    split
    · rename_i hx
      exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,.inl rfl⟩⟩
    · rename_i hx
      obtain ⟨a,ha,b,hb,ne,e,f⟩ := h2 x hx
      exact one_lt_card.mpr ⟨a,mem_filter.mpr ⟨ha,.inr e⟩,b,mem_filter.mpr ⟨hb,.inr f⟩,ne⟩
  have sep : Set.PairwiseDisjoint (I : Set α) B := by
    intro u hu v hv ne
    apply Finset.disjoint_left.mpr
    intro w hw hw'
    obtain ⟨hsw,h⟩ := mem_filter.mp hw
    have h' := (mem_filter.mp hw').2
    apply hi hu hv ne
    rcases h with a|a <;> rcases h' with b|b
    · exact (ne (a.trans b.symm)).elim
    · rwa [a,adj_comm]
    · rwa [b]
    · exact hs _ hsw a.symm b.symm ne
  have hsub : I.biUnion B ⊆ S := by
    intro y hy
    obtain ⟨v,_,hv⟩ := mem_biUnion.mp hy
    exact (mem_filter.mp hv).1
  have h : I \ S = I.filter fun x => x ∉ S := by ext; simp
  have hsum : I.card + (I \ S).card ≤ ∑ x ∈ I, (B x).card := by
    have he : I.card = ∑ _x ∈ I, (1 : ℕ) := by simp
    rw [h,card_filter,he,← sum_add_distrib]
    apply sum_le_sum
    intro x _
    by_cases hx : x ∈ S <;> simpa [hx] using small x
  exact hsum.trans ((card_biUnion sep).symm.trans_le (card_le_card hsub))

def LeafBudget (G : SimpleGraph α) : Prop :=
  ∀ I : Finset α, G.IsIndepSet (I : Set α) →
    I.card + (I \ leafSet G).card ≤ (leafSet G).card

theorem LeafBudget.unique (h : LeafBudget G) (hi : G.IsIndepSet (leafSet G : Set α))
    (hI : G.IsNIndepSet G.indepNum I) : I = leafSet G := by
  have hl := hi.card_le_indepNum
  have hu := h I hI.1
  have he := hI.2
  apply eq_of_subset_of_card_le _ (by omega)
  exact sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))

theorem LeafBudget.delete (h : LeafBudget G) (hi : G.IsIndepSet (leafSet G : Set α))
    (hs : s ∈ leafSet G) : (G.induce ({s}ᶜ : Set α)).indepNum < G.indepNum := by
  let H := G.induce ({s}ᶜ : Set α)
  obtain ⟨A,ha,he⟩ := H.exists_isNIndepSet_indepNum
  let J := A.image Subtype.val
  have hc : J.card = H.indepNum := (card_image_of_injective _ Subtype.val_injective).trans he
  have hj : G.IsIndepSet (J : Set α) := by
    intro u hu v hv ne e
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    exact ha hx hy (fun h => ne (congrArg Subtype.val h)) e
  have hm : s ∉ J := by
    intro he
    obtain ⟨x,_,h⟩ := mem_image.mp he
    exact x.2 h
  exact lt_of_le_of_ne (indepNum_induce_le _ _) (fun he =>
    hm ((h.unique hi (I := J) ⟨hj,hc.trans he⟩).symm ▸ hs))

end WOW199
