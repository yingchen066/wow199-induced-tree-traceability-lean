/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.EntranceMatching

/-!
# Exits after prescribing an entrance

Each clique component of a separation allows at least κ − 1 different
exits from any prescribed entrance, even if contacts with the clique
are incomplete.
-/

@[expose] public section

namespace WOW199
open Finset SimpleGraph
open scoped Classical

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    {G : SimpleGraph α} {S : Finset α}

def CanExit (G : SimpleGraph α) (S : Finset α)
    (c : (G.induce ((S : Set α)ᶜ)).ConnectedComponent) (x y : α) : Prop :=
  x ≠ y ∧ ∃ (P : List α) (hp : P ≠ []), P.Nodup ∧ P.IsChain G.Adj ∧
    (∀ v, v ∈ P ↔ v ∈ cutPart G S c) ∧ G.Adj x (P.head hp) ∧ G.Adj (P.getLast hp) y

noncomputable def exits (G : SimpleGraph α) (S : Finset α)
    (c : (G.induce ((S : Set α)ᶜ)).ConnectedComponent) (x : α) :=
  S.filter (CanExit G S c x)

omit [Nontrivial α] in
lemma CanExit.contact {c : (G.induce ((S : Set α)ᶜ)).ConnectedComponent}
    {x y : α} (h : CanExit G S c x y) : c ∈ compNbhd G S y := by
  obtain ⟨_,L,hL,_,_,hm,_,ha⟩ := h
  obtain ⟨hv,he⟩ := mem_cutPart.mp ((hm _).mp (List.getLast_mem hL))
  exact mem_compNbhd.mpr ⟨⟨_,hv⟩,he,ha.symm⟩

/-- Deleting part of a component costs one vertex per deletion. Every
other neighbor needed to separate the remainder lies in the cut. -/
lemma cutPart_neighbor_bound
    (hs : 2 ≤ Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent)
    {c : (G.induce ((S : Set α)ᶜ)).ConnectedComponent}
    (A : Finset α) (ha : A ⊆ cutPart G S c) (hne : A.Nonempty) :
    vertexConnectivity G ≤ (cutPart G S c \ A).card +
      (S.filter (fun y => ∃ v ∈ A, G.Adj y v)).card := by
  let H := G.induce ((S : Set α)ᶜ)
  let : Finite H.ConnectedComponent := Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have : Nontrivial H.ConnectedComponent := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [← Nat.card_eq_fintype_card]; exact hs)
  obtain ⟨d,hd⟩ := exists_ne c
  obtain ⟨w,hw⟩ := Quot.exists_rep d
  have hwc : w.val ∉ cutPart G S c := by
    intro h
    exact hd ((show H.connectedComponentMk w = d from hw).symm.trans (mem_cutPart.mp h).choose_spec)
  let T := S.filter (fun y => ∃ v ∈ A, G.Adj y v)
  let R := (cutPart G S c \ A) ∪ T
  have had : Disjoint A R := by
    apply Finset.disjoint_left.mpr
    intro v hv hr
    rcases mem_union.mp hr with h|h
    · exact (mem_sdiff.mp h).2 hv
    · exact (mem_cutPart.mp (ha hv)).choose (mem_filter.mp h).1
  have hwr : w.val ∉ R := by
    intro hr
    rcases mem_union.mp hr with h|h
    · exact hwc (mem_sdiff.mp h).1
    · exact w.2 (mem_filter.mp h).1
  have hclosed : ∀ u ∈ A, ∀ v, G.Adj u v → v ∈ A ∨ v ∈ R := by
    intro u hu v huv
    by_cases hv : v ∈ A
    · exact .inl hv
    refine .inr (mem_union.mpr ?_)
    by_cases hvs : v ∈ S
    · exact .inr (mem_filter.mpr ⟨hvs,u,hu,huv.symm⟩)
    obtain ⟨hu',he⟩ := mem_cutPart.mp (ha hu)
    have hadj : H.Adj ⟨u,hu'⟩ ⟨v,hvs⟩ := huv
    exact .inl (mem_sdiff.mpr ⟨mem_cutPart.mpr ⟨hvs,
      (ConnectedComponent.sound hadj.reachable).symm.trans he⟩,hv⟩)
  exact (vertexConnectivity_le_of_not_connected_compl
    (ak3_not_connected_of_sep hne had hclosed (fun h => hwc (ha h)) hwr)).trans
      (card_union_le _ _)

omit [Nontrivial α] in
lemma clique_canExit {c : (G.induce ((S : Set α)ᶜ)).ConnectedComponent}
    (hcl : G.IsClique (cutPart G S c : Set α))
    {x y u v : α} (hxy : x ≠ y) (hu : u ∈ cutPart G S c) (hv : v ∈ cutPart G S c)
    (hxu : G.Adj x u) (hyv : G.Adj y v) (hne : u ≠ v) : CanExit G S c x y := by
  obtain ⟨L,hl,hnd,hch,hmem,_,hh,ht⟩ := ak3_clique_ham_between hcl hu hv hne
  exact ⟨hxy,L,hl,hnd,hch,hmem,hh.symm ▸ hxu,ht.symm ▸ hyv.symm⟩

/-- Distinct exits through a clique after fixing its entrance. -/
theorem clique_exit_count
    (hs : 2 ≤ Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent)
    {c : (G.induce ((S : Set α)ᶜ)).ConnectedComponent}
    (hcl : G.IsClique (cutPart G S c : Set α)) {x : α} (hx : x ∈ cutNeighbors G S c) :
    vertexConnectivity G ≤ (exits G S c x).card + 1 := by
  let C := cutPart G S c
  let T := fun A : Finset α => S.filter (fun y => ∃ v ∈ A, G.Adj y v)
  obtain ⟨u,hu,hxu⟩ := mem_compNbhd.mp (mem_cutNeighbors.mp hx).2
  have hu' : u.val ∈ C := mem_cutPart.mpr ⟨u.2,hu⟩
  by_cases hall : T C ⊆ insert x (exits G S c x)
  · have h := cutPart_neighbor_bound hs C (c := c) Subset.rfl ⟨u.val,hu'⟩
    change vertexConnectivity G ≤ (C \ C).card + (T C).card at h
    simp at h
    exact h.trans ((card_le_card hall).trans (card_insert_le _ _))
  obtain ⟨y,hy,hbad⟩ := not_subset.mp hall
  obtain ⟨hys,v,hv,hyv⟩ := mem_filter.mp hy
  have hxy : x ≠ y := fun h => hbad (mem_insert.mpr (.inl h.symm))
  have hno : ¬ CanExit G S c x y := fun h =>
    hbad (mem_insert.mpr (.inr (mem_filter.mpr ⟨hys,h⟩)))
  have huniq : ∀ w ∈ C, G.Adj x w → w = v := by
    intro w hw ha
    by_contra h
    exact hno (clique_canExit hcl hxy hw hv ha hyv h)
  have hxv : G.Adj x v := (huniq _ hu' hxu) ▸ hxu
  have hne : (C.erase v).Nonempty := by
    by_contra hn
    have he := insert_erase hv
    rw [not_nonempty_iff_eq_empty.mp hn] at he
    refine hno ⟨hxy,[v],by simp,by simp,by simp,?_,hxv,hyv.symm⟩
    intro w
    change w ∈ [v] ↔ w ∈ C
    rw [← he]; simp
  have hsub : T (C.erase v) ⊆ exits G S c x := by
    intro z hz
    obtain ⟨hzs,w,hw,hzw⟩ := mem_filter.mp hz
    obtain ⟨hwv,hwc⟩ := mem_erase.mp hw
    have hxz : x ≠ z := by
      rintro rfl
      exact hwv (huniq _ hwc hzw)
    exact mem_filter.mpr ⟨hzs,clique_canExit hcl hxz hv hwc hxv hzw hwv.symm⟩
  have h := cutPart_neighbor_bound hs _ (c := c) (erase_subset _ _) hne
  have he : C \ C.erase v ⊆ {v} := by
    intro a ha
    obtain ⟨ha₁,ha₂⟩ := mem_sdiff.mp ha
    exact mem_singleton.mpr (by_contra fun h => ha₂ (mem_erase.mpr ⟨h,ha₁⟩))
  have hl := card_le_card he
  rw [card_singleton] at hl
  rw [add_comm]
  exact h.trans (Nat.add_le_add hl (card_le_card hsub))

end WOW199
