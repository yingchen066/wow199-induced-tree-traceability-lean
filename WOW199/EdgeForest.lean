/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.DuoCut
public import WOW199.IndependentClosure

/-!
# The obstruction to adding one edge

An induced tree created by the new edge separates into two induced
trees of the original graph. Each common neighbor of the designated
vertices must have an extra contact if their combined order is large.
-/

@[expose] public section
namespace WOW199
open SimpleGraph Finset
open scoped Classical

variable {α : Type*} [DecidableEq α] {G : SimpleGraph α} {x y : α} {S : Finset α}

/-- A Hamiltonian path using the new edge exposes an endpoint
of a two-path cover on either side. -/
theorem DuoEnd.of_edge (hn : ¬HasHamiltonianPath G)
    (hp : HasHamiltonianPath (G ⊔ edge x y)) : DuoEnd G y := by
  let : Nonempty α := ⟨y⟩
  obtain ⟨A,B,_,hb,_,he,hA,hB,hd,hm⟩ := IndependentClosure.open_edge hn hp
  obtain ⟨z,L,rfl⟩ := List.exists_cons_of_ne_nil hb
  have hy : z = y := he
  subst z
  refine ⟨L,A,hB,hA,fun v => ?_⟩
  rw [Nat.add_comm,← List.count_append,hd.count,ite_eq_left (hm v)]

variable [Fintype α]

/-- The roots live in the two components. -/
structure RootPair (G : SimpleGraph α) (x y : α) (A B : Finset α) : Prop where
  left : x ∈ A
  right : y ∈ B
  first : (G.induce (A : Set α)).IsTree
  second : (G.induce (B : Set α)).IsTree
  disjoint : Disjoint A B
  apart : ∀ a ∈ A, ∀ b ∈ B, ¬G.Adj a b

namespace RootPair

private lemma part {H : SimpleGraph α} (ht : (H.induce ((S : Set α)ᶜ)).IsTree)
    (hle : G ≤ H) (c : (G.induce ((S : Set α)ᶜ)).ConnectedComponent) :
    (G.induce (cutPart G S c : Set α)).IsTree := by
  let f : G.induce (cutPart G S c : Set α) →g H.induce ((S : Set α)ᶜ) :=
    ⟨fun v => ⟨v.1,(mem_cutPart.mp v.2).choose⟩,fun e => hle e⟩
  exact ⟨cutPart_connected _ _ _,ht.isAcyclic.comap f (fun _ _ e =>
    Subtype.ext (congrArg (fun v : ↥((S : Set α)ᶜ) => v.val) e))⟩

private lemma split (ht : ((G ⊔ edge x y).induce ((S : Set α)ᶜ)).IsTree)
    (hn : ¬(G.induce ((S : Set α)ᶜ)).IsTree) :
    ∃ A B : Finset α, RootPair G x y A B ∧ Sᶜ = A ∪ B := by
  let D := (G ⊔ edge x y).induce ((S : Set α)ᶜ)
  let H := G.induce ((S : Set α)ᶜ)
  change D.IsTree at ht
  change ¬H.IsTree at hn
  have hle : H ≤ D := fun _ _ e => (sup_adj _ _ _ _).mpr (.inl e)
  have hnc : ¬H.Connected := fun hc =>
    hn ((le_antisymm hle ((isTree_iff_minimal_connected.mp ht).2 hc hle)).symm ▸ ht)
  have he : ∃ u v, D.Adj u v ∧ ¬H.Adj u v := by
    by_contra! h
    have heq : H = D := le_antisymm hle (fun _ _ e => h _ _ e)
    exact hn (heq.symm ▸ ht)
  have mem : x ∉ S ∧ y ∉ S := by
    obtain ⟨u,v,e,h⟩ := he
    rcases ((edge_adj _ _ _ _).mp ((sup_adj _ _ _ _).mp
      (show (G ⊔ edge x y).Adj u.val v.val from e) |>.resolve_left h)).1 with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨u.2,v.2⟩
    · exact ⟨v.2,u.2⟩
  let a : ↥((S : Set α)ᶜ) := ⟨x,mem.1⟩
  let b : ↥((S : Set α)ᶜ) := ⟨y,mem.2⟩
  have reach (u : ↥((S : Set α)ᶜ)) : H.Reachable u a ∨ H.Reachable u b := by
    obtain ⟨p⟩ := ht.connected u a
    have walk : ∀ {v w}, D.Walk v w → H.Reachable w a ∨ H.Reachable w b →
        H.Reachable v a ∨ H.Reachable v b := by
      intro v w q
      induction q with
      | nil => exact id
      | @cons v z w hvz _ ih =>
        intro hw
        rcases (sup_adj _ _ _ _).mp (show (G ⊔ edge x y).Adj v.val z.val from hvz) with h|h
        · have h' : H.Adj v z := h
          exact (ih hw).imp h'.reachable.trans h'.reachable.trans
        rcases ((edge_adj _ _ _ _).mp h).1 with h|h
        · exact .inl ((show v = a from Subtype.ext h.1).symm ▸ (.refl a))
        · exact .inr ((show v = b from Subtype.ext h.1).symm ▸ (.refl b))
    exact walk p (.inl (.refl _))
  let c := H.connectedComponentMk a
  let d := H.connectedComponentMk b
  have hne : c ≠ d := by
    intro h
    have all (u) : H.Reachable u b := (reach u).elim (·.trans (ConnectedComponent.exact h)) id
    let : Nonempty ↥((S : Set α)ᶜ) := ⟨a⟩
    exact hnc ⟨fun u v => (all u).trans (all v).symm⟩
  refine ⟨cutPart G S c,cutPart G S d,⟨mem_cutPart.mpr ⟨mem.1,rfl⟩,mem_cutPart.mpr ⟨mem.2,rfl⟩,
    part ht le_sup_left _,part ht le_sup_left _,?_,?_⟩,?_⟩
  · apply Finset.disjoint_left.mpr
    intro v hc hd
    exact hne ((mem_cutPart.mp hc).choose_spec.symm.trans (mem_cutPart.mp hd).choose_spec)
  · intro u hu v hv e
    obtain ⟨hu,hc⟩ := mem_cutPart.mp hu
    obtain ⟨hv,hd⟩ := mem_cutPart.mp hv
    have e' : H.Adj ⟨u,hu⟩ ⟨v,hv⟩ := e
    exact hne (hc.symm.trans ((ConnectedComponent.sound e'.reachable).trans hd))
  · ext v
    rw [mem_compl,mem_union]
    constructor
    · intro hv
      exact (reach ⟨v,hv⟩).imp (fun e => mem_cutPart.mpr ⟨hv,ConnectedComponent.sound e⟩)
        (fun e => mem_cutPart.mpr ⟨hv,ConnectedComponent.sound e⟩)
    · exact fun h => h.elim (fun e => (mem_cutPart.mp e).choose)
        (fun e => (mem_cutPart.mp e).choose)

/-- The new maximum can be witnessed at exactly its order. -/
theorem of_growth (h : largestInducedTreeSize G < largestInducedTreeSize (G ⊔ edge x y)) :
    ∃ A B : Finset α, RootPair G x y A B ∧
      A.card + B.card = largestInducedTreeSize (G ⊔ edge x y) := by
  let K := G ⊔ edge x y
  let F := {n : ℕ | ∃ T : Finset α, T.card = n ∧ (K.induce (T : Set α)).IsTree}
  have hn : F.Nonempty := ⟨1,{x},card_singleton _,isTree_induce_singleton _ _⟩
  have hb : BddAbove F := ⟨Fintype.card α,by rintro _ ⟨t,rfl,_⟩; exact card_le_univ _⟩
  obtain ⟨T,he,ht⟩ := Nat.sSup_mem hn hb
  change T.card = largestInducedTreeSize K at he
  have eq : ((Tᶜ : Finset α) : Set α)ᶜ = T := by simp
  have hno : ¬(G.induce (T : Set α)).IsTree := fun h' =>
    h.not_ge (he.symm.trans_le (card_le_largestInducedTreeSize h'))
  obtain ⟨A,B,p,hu⟩ := split (S := Tᶜ) (G := G) (x := x) (y := y)
    (by rw [eq]; exact ht) (by rw [eq]; exact hno)
  rw [compl_compl] at hu
  exact ⟨A,B,p,(card_union_of_disjoint p.disjoint).symm.trans (hu ▸ he)⟩

variable {A B : Finset α} {z : α}

omit [Fintype α] [DecidableEq α] in
lemma flip (p : RootPair G x y A B) : RootPair G y x B A :=
  ⟨p.right,p.left,p.second,p.first,p.disjoint.symm,fun _ hb _ ha e => p.apart _ ha _ hb e.symm⟩

omit [Fintype α] [DecidableEq α] in
private lemma side (p : RootPair G x y A B) :
    ((G ⊔ edge x y).induce (A : Set α)).IsTree := by
  have hy : y ∉ A := fun h => Finset.disjoint_left.mp p.disjoint h p.right
  have h : (G ⊔ edge x y).induce (A : Set α) = G.induce (A : Set α) := by
    ext u v
    change (G ⊔ edge x y).Adj u.val v.val ↔ G.Adj u.val v.val
    rw [sup_adj,edge_adj]
    refine or_iff_left ?_
    rintro ⟨hh,_⟩
    exact hh.elim (fun e => hy (e.2 ▸ v.2)) (fun e => hy (e.1 ▸ u.2))
  rw [h]
  exact p.first

omit [Fintype α] in
theorem join (p : RootPair G x y A B) :
    ((G ⊔ edge x y).induce (↑(A ∪ B) : Set α)).IsTree := by
  let K := G ⊔ edge x y
  have hx : x ∉ B := Finset.disjoint_left.mp p.disjoint p.left
  have hy : y ∉ A := Finset.disjoint_left.mp p.disjoint.symm p.right
  have hxy : x ≠ y := fun he => hx (he.symm ▸ p.right)
  have ha : (K.induce (↑(insert x (A.erase x)) : Set α)).IsTree := by
    rw [insert_erase p.left]
    exact p.side
  have hb : (K.induce (B : Set α)).IsTree := by
    unfold K
    rw [edge_comm x y]
    exact p.flip.side
  have e : K.Adj x y := (sup_adj _ _ _ _).mpr
    (.inr ((edge_adj _ _ _ _).mpr ⟨.inl ⟨rfl,rfl⟩,hxy⟩))
  have hb' := isTree_induce_insert_of_unique_adj hb hx p.right e (by
    intro v hv f
    have h := (sup_adj _ _ _ _).mp f |>.resolve_left (p.apart _ p.left _ hv)
    exact (((edge_adj _ _ _ _).mp h).1.resolve_right (fun e => hxy e.1)).2)
  have sep (u) (hu : u ∈ A.erase x) (v) (hv : v ∈ B) (f : K.Adj u v) : False := by
    obtain ⟨hne,hu⟩ := mem_erase.mp hu
    have h := (sup_adj _ _ _ _).mp f |>.resolve_left (p.apart _ hu _ hv)
    exact ((edge_adj _ _ _ _).mp h).1.elim (fun h => hne h.1) (fun h => hy (h.1 ▸ hu))
  have h := glue_at ha hb' (notMem_erase _ _) hx sep
  rwa [← insert_union,insert_erase p.left] at h

/-- At any threshold at least the original maximum, a single edge
breaks the bound exactly when the two old trees can exceed it together. -/
theorem threshold {n : ℕ} (hn : largestInducedTreeSize G ≤ n) :
    n < largestInducedTreeSize (G ⊔ edge x y) ↔
      ∃ A B, RootPair G x y A B ∧ n < A.card + B.card := by
  constructor
  · intro h
    obtain ⟨A,B,p,he⟩ := of_growth (hn.trans_lt h)
    exact ⟨A,B,p,h.trans_eq he.symm⟩
  · rintro ⟨A,B,p,hl⟩
    exact hl.trans_le ((card_union_of_disjoint p.disjoint).symm.trans_le
      (card_le_largestInducedTreeSize p.join))

theorem extra_contact (p : RootPair G x y A B)
    (hl : largestInducedTreeSize G < A.card+B.card) (ex : G.Adj z x) (ey : G.Adj z y) :
    ∃ v ∈ A ∪ B, v ≠ x ∧ v ≠ y ∧ G.Adj z v := by
  have ha : z ∉ A := fun h => p.apart _ h _ p.right ey
  have hb : z ∉ B := fun h => p.apart _ p.left _ h ex.symm
  by_contra! hn
  have h1 := isTree_induce_insert_of_unique_adj p.first ha p.left ex
    (fun v hv e => by_contra fun h =>
      hn v (mem_union_left _ hv) h
        (fun he => Finset.disjoint_left.mp p.disjoint hv (he.symm ▸ p.right)) e)
  have h2 := isTree_induce_insert_of_unique_adj p.second hb p.right ey
    (fun v hv e => by_contra fun h =>
      hn v (mem_union_right _ hv)
        (fun he => Finset.disjoint_left.mp p.disjoint.symm hv (he.symm ▸ p.left)) h e)
  have := card_le_largestInducedTreeSize (glue_at h1 h2 ha hb p.apart)
  rw [card_insert_of_notMem (by simp [ha,hb]),card_union_of_disjoint p.disjoint] at this
  omega

/-- If a common neighbor has no extra contact on the first side, the
other side must absorb all the lost vertices in the rooted-tree estimate. -/
theorem one_side (p : RootPair G x y A B)
    (ex : G.Adj z x) (ey : G.Adj z y) (hu : ∀ v ∈ A, G.Adj z v → v = x) :
    A.card+(B.card+1)/2+1 ≤ largestInducedTreeSize G := by
  have ha : z ∉ A := fun h => p.apart _ h _ p.right ey
  have hb : z ∉ B := fun h => p.apart _ p.left _ h ex.symm
  have h1 := isTree_induce_insert_of_unique_adj p.first ha p.left ex (fun _ => hu _)
  obtain ⟨U,hs,hc,h2⟩ := (RootPartition.of_adjacent p.second hb p.right ey).half
  have hz : z ∉ U := fun h => hb (hs h)
  have := card_le_largestInducedTreeSize (glue_at h1 h2 ha hz
    (fun a haa b hu => p.apart a haa b (hs hu)))
  rw [card_insert_of_notMem (by simp [ha,hz]),
    card_union_of_disjoint (Finset.disjoint_of_subset_right hs p.disjoint)] at this
  omega

end RootPair
end WOW199
