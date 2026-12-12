/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.JointHops

/-!
# Common replacement positions of two exterior vertices
-/

@[expose] public section
namespace WOW199.DominatingLongest
open SimpleGraph Finset
open scoped Classical

variable {α : Type*} [DecidableEq α] [Fintype α] {C : List α} {G : SimpleGraph α}
    {x y a b : α}

/-- The union of the closures of all exterior vertices. -/
noncomputable def pool (G : SimpleGraph α) (C : List α) : Finset α :=
  univ.filter fun a => ∃ x ∉ C, ∃ n, Route G C n x a

noncomputable def neighbors (G : SimpleGraph α) (x : α) : Finset α :=
  univ.filter (G.Adj x)

noncomputable def slots (G : SimpleGraph α) (C : List α) (x : α) : Finset α :=
  (neighbors G x).image (cycSucc C) ∩ (neighbors G x).image (cycPred C)

noncomputable def contacts (G : SimpleGraph α) (C : List α) : Finset α :=
  univ.filter fun a => ∃ x ∉ C, G.Adj x a

theorem pool_independent (s : DominatingLongest G C) :
    G.IsIndepSet (pool G C : Set α) :=
  fun _ ha _ hb h => s.joint_independent (mem_filter.mp ha).2 (mem_filter.mp hb).2 h

lemma pool_outside (G : SimpleGraph α) (C : List α) : C.toFinsetᶜ ⊆ pool G C := by
  intro u hu
  exact mem_filter.mpr ⟨mem_univ _,u,by simpa using hu,0,.nil _⟩

lemma contacts_subset (s : DominatingLongest G C) : contacts G C ⊆ C.toFinset := by
  intro u hu
  obtain ⟨x,hx,e⟩ := (mem_filter.mp hu).2
  exact List.mem_toFinset.mpr (s.outside hx e)

lemma neighbors_subset (hx : x ∉ C) : neighbors G x ⊆ contacts G C := fun _ ha =>
  mem_filter.mpr ⟨mem_univ _,x,hx,(mem_filter.mp ha).2⟩

omit [Fintype α] in
lemma succ_card (s : DominatingLongest G C) (S : Finset α) (hs : S ⊆ C.toFinset) :
    (S.image (cycSucc C)).card = S.card := by
  apply card_image_of_injOn
  intro a ha b hb h
  have he := congrArg (cycPred C) h
  rwa [cycPred_cycSucc s.cycle.2.1 s.pos (List.mem_toFinset.mp (hs ha)),
    cycPred_cycSucc s.cycle.2.1 s.pos (List.mem_toFinset.mp (hs hb))] at he

omit [Fintype α] in
lemma pred_card (s : DominatingLongest G C) (S : Finset α) (hs : S ⊆ C.toFinset) :
    (S.image (cycPred C)).card = S.card := by
  apply card_image_of_injOn
  intro a ha b hb h
  have he := congrArg (cycSucc C) h
  rwa [cycSucc_cycPred s.cycle.2.1 s.pos (List.mem_toFinset.mp (hs ha)),
    cycSucc_cycPred s.cycle.2.1 s.pos (List.mem_toFinset.mp (hs hb))] at he

lemma replace_of_slot (s : DominatingLongest G C) (hx : x ∉ C) (h : a ∈ slots G C x) :
    CanReplace G C x a := by
  obtain ⟨h1,h2⟩ := mem_inter.mp h
  obtain ⟨u,hu,eu⟩ := mem_image.mp h1
  obtain ⟨v,hv,ev⟩ := mem_image.mp h2
  have e := (mem_filter.mp hu).2
  have f := (mem_filter.mp hv).2
  refine ⟨eu ▸ cycSucc_mem s.pos u,?_,?_⟩
  · rwa [← eu,cycPred_cycSucc s.cycle.2.1 s.pos (s.outside hx e)]
  · rwa [← ev,cycSucc_cycPred s.cycle.2.1 s.pos (s.outside hx f)]

lemma slot_subset (s : DominatingLongest G C) (hx : x ∉ C) :
    slots G C x ⊆ pool G C ∩ C.toFinset := by
  intro a ha
  have h := s.replace_of_slot hx ha
  exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,x,hx,1,.cons h (.nil _)⟩,
    List.mem_toFinset.mpr h.1⟩

/-- Three sets on the cycle: neighbors, successors, predecessors.
Only the last two can intersect. -/
theorem slots_lower (s : DominatingLongest G C) (hx : x ∉ C) :
    3 * (neighbors G x).card ≤ C.length + (slots G C x).card := by
  let N := neighbors G x
  let A := N.image (cycSucc C)
  let B := N.image (cycPred C)
  have hs : N ⊆ C.toFinset := (neighbors_subset hx).trans s.contacts_subset
  have hd : Disjoint N (A ∪ B) := by
    apply Finset.disjoint_left.mpr
    intro v hv h
    have e := (mem_filter.mp hv).2
    rcases mem_union.mp h with h|h
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp h
      have h1 := s.levels hx 1
      exact h1.2 u (mem_hopX_succ.mpr ⟨x,mem_insert_self _ _,(mem_filter.mp hu).2⟩)
        (mem_hopX_succ.mpr ⟨x,mem_insert_self _ _,e⟩)
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    apply (s.levels hx 1).2 _ (mem_hopX_succ.mpr ⟨x,mem_insert_self _ _,e⟩)
    rw [cycSucc_cycPred s.cycle.2.1 s.pos (List.mem_toFinset.mp (hs hu))]
    exact mem_hopX_succ.mpr ⟨x,mem_insert_self _ _,(mem_filter.mp hu).2⟩
  have hsub : N ∪ (A ∪ B) ⊆ C.toFinset := by
    intro u hu
    rcases mem_union.mp hu with h|h
    · exact hs h
    rcases mem_union.mp h with h|h
    · obtain ⟨v,_,rfl⟩ := mem_image.mp h
      exact List.mem_toFinset.mpr (cycSucc_mem s.pos v)
    obtain ⟨v,_,rfl⟩ := mem_image.mp h
    exact List.mem_toFinset.mpr (cycPred_mem s.pos v)
  have he := card_le_card hsub
  rw [card_union_of_disjoint hd,List.toFinset_card_of_nodup s.cycle.2.1] at he
  have ha : A.card = N.card := s.succ_card _ hs
  have hb : B.card = N.card := s.pred_card _ hs
  have := card_union_add_card_inter A B
  change 3 * N.card ≤ _ + (A ∩ B).card
  omega

theorem common_slots (s : DominatingLongest G C) (hx : x ∉ C) (hy : y ∉ C) :
    3 * ((neighbors G x).card + (neighbors G y).card) + C.toFinsetᶜ.card ≤
      2*C.length + (pool G C).card + (slots G C x ∩ slots G C y).card := by
  let T := slots G C x ∪ slots G C y
  have ht : T ⊆ pool G C ∩ C.toFinset := union_subset (s.slot_subset hx) (s.slot_subset hy)
  have hd : Disjoint T C.toFinsetᶜ := Finset.disjoint_left.mpr fun _ h h' =>
    mem_compl.mp h' (mem_inter.mp (ht h)).2
  have he := card_le_card (union_subset (ht.trans inter_subset_left) (pool_outside G C))
  rw [card_union_of_disjoint hd] at he
  have h1 := s.slots_lower hx
  have h2 := s.slots_lower hy
  have h3 := card_union_add_card_inter (slots G C x) (slots G C y)
  unfold T at he
  omega

end WOW199.DominatingLongest
