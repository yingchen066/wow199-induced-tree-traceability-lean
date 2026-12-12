/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.MaximalCut
public import WOW199.ClawFreeP5Free

/-!
# Local completion does not increase the maximum induced tree order

A tree using an added edge has exactly two neighbors of the center.
Replacing that edge by the two edges through the center yields an
induced tree in the original graph.
-/

@[expose] public section
namespace WOW199
open SimpleGraph Finset
open scoped Classical

variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α} {S : Finset α}

/-- Glue all components of the complement of S to x when each component
is acyclic and has exactly one vertex adjacent to x. -/
lemma inducedTree_of_component_roots {x : α} (hx : x ∈ S)
    (ha : (G.induce ((S : Set α)ᶜ)).IsAcyclic)
    (h : ∀ c, ∃ v ∈ cutPart G S c, G.Adj x v ∧
      ∀ y ∈ cutPart G S c, G.Adj x y → y = v) :
    (G.induce ((insert x Sᶜ : Finset α) : Set α)).IsTree := by
  let H := G.induce ((S : Set α)ᶜ)
  let : Finite H.ConnectedComponent := Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have he : Sᶜ = univ.biUnion (cutPart G S) := by
    ext v
    rw [mem_compl,mem_biUnion]
    exact ⟨fun hv => ⟨H.connectedComponentMk ⟨v,hv⟩,mem_univ _,mem_cutPart.mpr ⟨hv,rfl⟩⟩,
      fun ⟨_,_,h⟩ => (mem_cutPart.mp h).choose⟩
  rw [he]
  have hxs (c : H.ConnectedComponent) : x ∉ cutPart G S c :=
    fun hm => (mem_cutPart.mp hm).choose hx
  apply inducedTree_biUnion
  · intro c _
    obtain ⟨v,hv,hxv,hu⟩ := h c
    apply isTree_induce_insert_of_unique_adj _ (hxs c) hv hxv hu
    refine ⟨cutPart_connected G S c,?_⟩
    let f : (G.induce (cutPart G S c : Set α)) →g H :=
      ⟨fun v => ⟨v.1,(mem_cutPart.mp v.2).choose⟩,fun e => e⟩
    exact ha.comap f (fun _ _ e =>
      Subtype.ext (congrArg (fun t : ↥((S : Set α)ᶜ) => t.1) e))
  · exact fun c _ => hxs c
  · intro c d _ _ hne u hu v hv hadj
    obtain ⟨hus,huc⟩ := mem_cutPart.mp hu
    obtain ⟨hvs,hvd⟩ := mem_cutPart.mp hv
    have e : H.Adj ⟨u,hus⟩ ⟨v,hvs⟩ := hadj
    exact hne (huc.symm.trans ((ConnectedComponent.sound e.reachable).trans hvd))

/-- If the induced tree in the completion is not already a tree in G,
it lifts to an induced tree with one additional vertex. -/
theorem localComplete_lift_compl (G : SimpleGraph α) (x : α) (S : Finset α)
    (ht : ((localComplete G x).induce ((S : Set α)ᶜ)).IsTree)
    (hn : ¬ (G.induce ((S : Set α)ᶜ)).IsTree) :
    x ∈ S ∧ (G.induce ((insert x Sᶜ : Finset α) : Set α)).IsTree := by
  let H := G.induce ((S : Set α)ᶜ)
  let D := (localComplete G x).induce ((S : Set α)ᶜ)
  have hle : H ≤ D := fun _ _ h => le_localComplete G x h
  have he : ¬ D ≤ H := fun h => hn (show H.IsTree from (le_antisymm hle h).symm ▸ ht)
  have hnc : ¬ H.Connected := fun h => he ((isTree_iff_minimal_connected.mp ht).2 h hle)
  obtain ⟨a,b,e,hab⟩ : ∃ a b, D.Adj a b ∧ ¬H.Adj a b := by
    by_contra! h
    exact he (fun _ _ e => h _ _ e)
  have hx : G.Adj x a.1 ∧ G.Adj x b.1 :=
    (show (localComplete G x).Adj a.1 b.1 from e).2.resolve_left hab
  have pair (u : ↥((S : Set α)ᶜ)) (hu : u.val = x ∨ G.Adj x u.val) : u = a ∨ u = b := by
    by_contra! h
    have ha : D.Adj u a := localComplete_adj_of_closedN (fun he => h.1 (Subtype.ext he))
      hu (.inr hx.1)
    have hb : D.Adj u b := localComplete_adj_of_closedN (fun he => h.2 (Subtype.ext he))
      hu (.inr hx.2)
    exact ht.dist_ne_of_adj u e ((dist_eq_one_iff_adj.mpr ha).trans
      (dist_eq_one_iff_adj.mpr hb).symm)
  have hxs : x ∈ S := by
    by_contra h
    rcases pair ⟨x,h⟩ (.inl rfl) with h|h
    · exact hx.1.ne (congrArg Subtype.val h)
    · exact hx.2.ne (congrArg Subtype.val h)
  have reach (u : ↥((S : Set α)ᶜ)) : H.Reachable u a ∨ H.Reachable u b := by
    obtain ⟨p⟩ := ht.connected u a
    have walk : ∀ {v w}, D.Walk v w → H.Reachable w a ∨ H.Reachable w b →
        H.Reachable v a ∨ H.Reachable v b := by
      intro v w q
      induction q with
      | nil => exact id
      | @cons y z w hyz q ih =>
        intro hw
        rcases (show (localComplete G x).Adj y.1 z.1 from hyz).2 with h|h
        · have h' : H.Adj y z := h
          exact (ih hw).imp h'.reachable.trans h'.reachable.trans
        · rcases pair y (.inr h.1) with rfl|rfl
          · exact .inl (.refl _)
          · exact .inr (.refl _)
    exact walk p (.inl (.refl _))
  have hne : H.connectedComponentMk a ≠ H.connectedComponentMk b := by
    intro h
    have hb := ConnectedComponent.exact h
    have all (u) : H.Reachable u b := (reach u).elim (·.trans hb) id
    let : Nonempty ↥((S : Set α)ᶜ) := ⟨a⟩
    exact hnc ⟨fun u v => (all u).trans (all v).symm⟩
  refine ⟨hxs,inducedTree_of_component_roots hxs (ht.isAcyclic.anti hle) ?_⟩
  intro c
  have unique (y : α) (hy : y ∈ cutPart G S c) (hxy : G.Adj x y) :
      (y = a.1 ∧ H.connectedComponentMk a = c) ∨
      (y = b.1 ∧ H.connectedComponentMk b = c) := by
    obtain ⟨hy',heq⟩ := mem_cutPart.mp hy
    rcases pair ⟨y,hy'⟩ (.inr hxy) with h|h
    · exact .inl ⟨congrArg Subtype.val h,(congrArg H.connectedComponentMk h).symm.trans heq⟩
    · exact .inr ⟨congrArg Subtype.val h,(congrArg H.connectedComponentMk h).symm.trans heq⟩
  obtain ⟨v,hv⟩ := Quot.exists_rep c
  rcases reach v with ha|hb
  · have hac := (ConnectedComponent.sound ha).symm.trans hv
    exact ⟨a.1,mem_cutPart.mpr ⟨a.2,hac⟩,hx.1,fun y hy e =>
      ((unique y hy e).resolve_right (fun h => hne (hac.trans h.2.symm))).1⟩
  · have hbc := (ConnectedComponent.sound hb).symm.trans hv
    exact ⟨b.1,mem_cutPart.mpr ⟨b.2,hbc⟩,hx.2,fun y hy e =>
      ((unique y hy e).resolve_left (fun h => hne (h.2.trans hbc.symm))).1⟩


theorem localComplete_lift (G : SimpleGraph α) (x : α) (T : Finset α)
    (ht : ((localComplete G x).induce (T : Set α)).IsTree) :
    (G.induce (T : Set α)).IsTree ∨
      (x ∉ T ∧ (G.induce ((insert x T : Finset α) : Set α)).IsTree) := by
  by_cases h : (G.induce (T : Set α)).IsTree
  · exact .inl h
  have he : ((Tᶜ : Finset α) : Set α)ᶜ = T := by simp
  have hh := localComplete_lift_compl G x Tᶜ (by rw [he]; exact ht) (by rw [he]; exact h)
  have he' : Tᶜᶜ = T := by ext; simp
  rw [he'] at hh
  exact .inr ⟨mem_compl.mp hh.1,hh.2⟩

/-- The bound holds for every local completion, without any hypothesis
on the graph induced by the neighbors. -/
theorem largestInducedTreeSize_localComplete [Nonempty α] (G : SimpleGraph α) (x : α) :
    largestInducedTreeSize (localComplete G x) ≤ largestInducedTreeSize G := by
  have hne : {n : ℕ | ∃ T : Finset α, T.card = n ∧
      ((localComplete G x).induce (T : Set α)).IsTree}.Nonempty :=
    ⟨1,{x},card_singleton _,isTree_induce_singleton _ _⟩
  refine csSup_le hne ?_
  rintro n ⟨T,rfl,ht⟩
  rcases localComplete_lift G x T ht with h|⟨hx,h⟩
  · exact card_le_largestInducedTreeSize h
  · exact (card_le_card (subset_insert x T)).trans (card_le_largestInducedTreeSize h)

end WOW199
