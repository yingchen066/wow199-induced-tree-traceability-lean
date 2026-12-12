/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.ReachTree

/-!
# Maximum induced trees touch

In an arbitrary connected graph two disjoint induced trees without
a joining edge each contribute at least half their order, rounded up,
to a single induced tree with an additional vertex.
-/

@[expose] public section
namespace WOW199
open SimpleGraph Finset
open scoped Classical

variable {α : Type*} [DecidableEq α] {G : SimpleGraph α} {A B T C : Finset α}
    {x y : α}

/-- Keep a large branch even if the contact does not see the tree itself. -/
theorem rooted_half (hc : (G.induce (C : Set α)).Connected) (hs : T ⊆ C)
    (ht : (G.induce (T : Set α)).IsTree) (hx : x ∉ C) (hy : y ∈ C) (e : G.Adj x y) :
    ∃ W : Finset α, W ⊆ C ∧ T.card ≤ 2*W.card ∧
      (G.induce ((insert x W : Finset α) : Set α)).IsTree := by
  obtain ⟨L,h,hm⟩ := ToTree.shortest (ToTree.exists_of_connected hc hs ht hy e)
  obtain ⟨W,hw,hl,hW⟩ := ToTree.attach ht hs hx h hm
  exact ⟨W,hw,by omega,hW⟩

private lemma glue_at (ha : (G.induce ((insert x A : Finset α) : Set α)).IsTree)
    (hb : (G.induce ((insert x B : Finset α) : Set α)).IsTree)
    (ha' : x ∉ A) (hb' : x ∉ B)
    (hne : ∀ a ∈ A, ∀ b ∈ B, ¬G.Adj a b) :
    (G.induce ((insert x (A ∪ B) : Finset α) : Set α)).IsTree := by
  let F : Bool → Finset α := fun i => if i then B else A
  have he : (univ : Finset Bool).biUnion F = A ∪ B := by
    ext v
    simp [F,or_comm]
  rw [← he]
  apply inducedTree_biUnion
  · intro i _
    cases i
    · exact ha
    · exact hb
  · intro i _
    cases i
    · exact ha'
    · exact hb'
  · intro i j _ _ h
    cases i <;> cases j
    · exact (h rfl).elim
    · exact hne
    · exact fun _ hb _ ha e => hne _ ha _ hb e.symm
    · exact (h rfl).elim

variable [Fintype α]

/-- Enlarge B inside the vertices with no contact to A, stopping
at a vertex which sees both A and the enlarged component. -/
private lemma between (hc : G.Connected) (ha : A.Nonempty)
    (hb : (G.induce (B : Set α)).Connected) (hd : Disjoint A B)
    (hne : ∀ a ∈ A, ∀ b ∈ B, ¬G.Adj a b) :
    ∃ (C : Finset α) (x : α), B ⊆ C ∧ Disjoint A C ∧
      (∀ a ∈ A, ∀ c ∈ C, ¬G.Adj a c) ∧ (G.induce (C : Set α)).Connected ∧
      x ∉ A ∧ x ∉ C ∧ (∃ a ∈ A, G.Adj x a) ∧ ∃ c ∈ C, G.Adj x c := by
  let S := univ.filter (fun v => v ∈ A ∨ ∃ a ∈ A, G.Adj a v)
  let H := G.induce ((S : Set α)ᶜ)
  have hs (v) (hv : v ∈ B) : v ∉ S := by
    intro h
    rcases (mem_filter.mp h).2 with h|⟨a,h,e⟩
    · exact disjoint_left.mp hd h hv
    · exact hne _ h _ hv e
  let f : G.induce (B : Set α) →g H := ⟨fun v => ⟨v.val,hs _ v.2⟩,fun e => e⟩
  obtain ⟨b⟩ := hb.nonempty
  let d := H.connectedComponentMk (f b)
  let C := cutPart G S d
  have hbc : B ⊆ C := by
    intro v hv
    exact mem_cutPart.mpr ⟨hs v hv,ConnectedComponent.sound ((hb ⟨v,hv⟩ b).map f)⟩
  have hno (c) (h : c ∈ C) : ¬(c ∈ A ∨ ∃ a ∈ A, G.Adj a c) :=
    fun hh => (mem_cutPart.mp h).choose (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have hdc : Disjoint A C := disjoint_left.mpr fun _ h h' => hno _ h' (.inl h)
  have hnc (a) (ha : a ∈ A) (c) (hc : c ∈ C) : ¬G.Adj a c :=
    fun e => hno _ hc (.inr ⟨a,ha,e⟩)
  obtain ⟨a,ha⟩ := ha
  obtain ⟨x,hx,c,hc',e⟩ := TreeReplacement.boundary hc (hbc b.2) (disjoint_left.mp hdc ha)
  have hxs : x ∈ S := by
    by_contra hh
    obtain ⟨hcS,he⟩ := mem_cutPart.mp hc'
    have he' : H.Adj ⟨x,hh⟩ ⟨c,hcS⟩ := e
    exact hx (mem_cutPart.mpr ⟨hh,(ConnectedComponent.sound he'.reachable).trans he⟩)
  have hxa : x ∉ A := fun h => hnc x h c hc' e
  obtain ⟨v,hv,ev⟩ := (mem_filter.mp hxs).2.resolve_left hxa
  exact ⟨C,x,hbc,hdc,hnc,cutPart_connected _ _ _,hxa,hx,⟨v,hv,ev.symm⟩,c,hc',e⟩

theorem separated_tree_bound (hc : G.Connected)
    (ha : (G.induce (A : Set α)).IsTree) (hb : (G.induce (B : Set α)).IsTree)
    (hd : Disjoint A B) (hne : ∀ a ∈ A, ∀ b ∈ B, ¬G.Adj a b) :
    (A.card+1)/2 + (B.card+1)/2 + 1 ≤ largestInducedTreeSize G := by
  obtain ⟨u⟩ := ha.connected.nonempty
  obtain ⟨C,x,hs,hac,hnc,hc',hxa,hxc,⟨a,hA,e⟩,c,hC,f⟩ :=
    between hc ⟨u.val,u.2⟩ hb.connected hd hne
  obtain ⟨U,hu,hou,ht⟩ := (RootPartition.of_adjacent ha hxa hA e).half
  obtain ⟨V,hv,hov,hv'⟩ := rooted_half hc' hs hb hxc hC f
  have hxu : x ∉ U := fun h => hxa (hu h)
  have hxv : x ∉ V := fun h => hxc (hv h)
  have h := card_le_largestInducedTreeSize (glue_at ht hv' hxu hxv
    (fun a h b h' => hnc a (hu h) b (hv h')))
  rw [card_insert_of_notMem (by simp [hxu,hxv]),card_union_of_disjoint (hac.mono hu hv)] at h
  omega

theorem maximum_induced_trees_touch (hc : G.Connected)
    (ha : (G.induce (A : Set α)).IsTree) (hb : (G.induce (B : Set α)).IsTree)
    (hA : A.card = largestInducedTreeSize G) (hB : B.card = largestInducedTreeSize G) :
    (A ∩ B).Nonempty ∨ ∃ a ∈ A, ∃ b ∈ B, G.Adj a b := by
  by_contra! h
  have hd : Disjoint A B := Finset.disjoint_iff_inter_eq_empty.mpr h.1
  have := separated_tree_bound hc ha hb hd h.2
  omega

end WOW199
