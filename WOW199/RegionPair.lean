/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.RegionCover
public import WOW199.ContractionPath

/-!
# Restoring the second vertex of an edge

If the one-marker path is not a path of the contraction, it uses
a new boundary edge. The deleted endpoint can occupy that edge as
another marker, without needing a second branch at every contact.
-/

@[expose] public section
namespace WOW199.Region
open SimpleGraph Finset
open scoped Classical

variable {α : Type*} [DecidableEq α] {G : SimpleGraph α} {x y : α} {S U : Finset α}

private lemma lift_chain {H : SimpleGraph α} {L : List α}
    (hc : L.IsChain H.Adj) (hn : L.Nodup) (hm : ∀ v, v ∈ L ↔ v ∈ U)
    (hu : U.Nonempty) : HasHamiltonianPath (H.induce (U : Set α)) := by
  let : Nonempty ↥(U : Set α) := ⟨⟨_,hu.choose_spec⟩⟩
  let R := L.attachWith (· ∈ U) (fun v => (hm v).mp)
  have he : R.map Subtype.val = L := List.attachWith_map_subtype_val _
  rw [← he] at hn hc
  rw [List.isChain_map] at hc
  refine hasHamiltonianPath_of_chain R (List.Nodup.of_map _ hn) hc ?_
  intro v
  have h : v.val ∈ R.map Subtype.val := he.symm ▸ (hm v.val).mpr v.2
  obtain ⟨u,hu,e⟩ := List.mem_map.mp h
  exact Subtype.ext e ▸ hu

lemma complete_gap [Fintype α] {H : SimpleGraph α} (y : α) {L : List α}
    (hc : L.IsChain H.Adj) (hn : L.Nodup) (hm : ∀ v, v ∈ L ↔ v ≠ y)
    (i : ℕ) (hi : i+1 < L.length) (e : H.Adj L[i] y) (f : H.Adj y L[i+1]) :
    HasHamiltonianPath (H.induce ((univ : Finset α) : Set α)) := by
  let A := L.take (i+1)
  let B := L.drop (i+1)
  have ha : A ++ B = L := List.take_append_drop _ _
  have hpl : (A ++ [y] ++ B).IsChain H.Adj := by
    refine MinimumCut.append_chain
      (MinimumCut.append_chain (hc.take _) (List.IsChain.singleton _) ?_) (hc.drop _) ?_
    · intro _ _
      rw [List.getLast_take,Nat.add_sub_cancel,List.getElem?_eq_getElem (show i < L.length by omega)]
      exact e
    · intro _ _
      unfold B
      rw [List.getLast_append_of_ne_nil _ (by simp),List.head_drop]
      exact f
  have hp : (A ++ [y] ++ B).Perm (y :: L) := by
    rw [← ha]
    exact List.perm_append_comm.append_right _
  have hnd : (y :: L).Nodup := List.nodup_cons.mpr ⟨fun h => (hm _).mp h rfl,hn⟩
  apply lift_chain hpl (hp.nodup_iff.mpr hnd) _ ⟨y,mem_univ _⟩
  intro v
  rw [hp.mem_iff,List.mem_cons,hm]
  simp [em]


private lemma used_edge (s : Region G {x,y} S) {a b : α}
    (ha : a ≠ y) (hb : b ≠ y) (e : (frame G {x,y} S).Adj a b)
    (h : ¬(a ∈ S ∧ b ∈ S)) :
    (contractEdge G x y).Adj ⟨a,ha⟩ ⟨b,hb⟩ := by
  have contact {u} (hu : u ∈ S) : G.Adj u x ∨ G.Adj u y := by
    obtain ⟨v,hv,edge⟩ := s.touch _ hu
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl
    · exact Or.inl edge
    · exact Or.inr edge
  refine ⟨fun he => e.ne (congrArg Subtype.val he),?_⟩
  rcases e.2 with hh|hh|hh|hh
  · exact .inl hh.2.2
  · exact (h hh).elim
  · have he := (mem_insert.mp hh.1).resolve_right (fun h => ha (mem_singleton.mp h))
    subst a
    exact (contact hh.2).elim (fun h => .inl h.symm) fun h => .inr (.inl ⟨rfl,h.symm⟩)
  · have he := (mem_insert.mp hh.2).resolve_right (fun h => hb (mem_singleton.mp h))
    subst b
    exact (contact hh.1).elim (fun h => .inl h) fun h => .inr (.inr ⟨rfl,h.symm⟩)

variable [Fintype α]

theorem restore (s : Region G {x,y} S) (e : G.Adj x y)
    (h : HasHamiltonianPath (reduced G {x,y} S (univ.erase y))) :
    HasHamiltonianPath (contractEdge G x y) ∨
    HasHamiltonianPath (reduced G {x,y} S univ) := by
  obtain ⟨_,_,p,hp⟩ := h
  let L := p.support.map Subtype.val
  have hn : L.Nodup := hp.isPath.support_nodup.map Subtype.val_injective
  have hc : L.IsChain (frame G {x,y} S).Adj := (List.isChain_map _).mpr p.isChain_adj_support
  have hm (v) : v ∈ L ↔ v ≠ y := by
    unfold L
    rw [List.mem_map]
    exact ⟨by rintro ⟨a,_,rfl⟩; exact (mem_erase.mp a.2).1,
      fun h => ⟨⟨v,mem_erase.mpr ⟨h,mem_univ _⟩⟩,hp.mem_support _,rfl⟩⟩
  by_cases hgap : ∃ i, ∃ hi : i+1 < L.length, L[i] ∈ S ∧ L[i+1] ∈ S
  · obtain ⟨i,hi,h1,h2⟩ := hgap
    have hy : y ∈ ({x,y} : Finset α) := by simp
    exact .inr (complete_gap y hc hn hm i hi ((s.marker hy).mpr h1).symm
      ((s.marker hy).mpr h2))
  left
  let R := L.attachWith (fun v => v ∈ ({y}ᶜ : Set α)) (fun v => (hm v).mp)
  have he : R.map Subtype.val = L := List.attachWith_map_subtype_val _
  have hnd := List.Nodup.of_map Subtype.val (show (R.map Subtype.val).Nodup from he.symm ▸ hn)
  have hch : R.IsChain (contractEdge G x y).Adj := by
    apply List.isChain_iff_getElem.mpr
    intro i hi
    have hi' : i+1 < L.length := by rw [← he,List.length_map]; exact hi
    have eq (j) (hj : j < R.length) :
        (R[j]).val = L[j]'(by rw [← he,List.length_map]; exact hj) := by
      exact congrArg Subtype.val (List.getElem_attachWith
        (xs := L) (P := fun v => v ∈ ({y}ᶜ : Set α)) (H := fun v => (hm v).mp) hj)
    apply s.used_edge (R[i]).2 (R[i+1]).2
    · rw [eq,eq]
      exact List.isChain_iff_getElem.mp hc i hi'
    · rw [eq,eq]
      exact fun h => hgap ⟨i,hi',h⟩
  let : Nonempty ↥({y}ᶜ : Set α) := ⟨⟨x,e.ne⟩⟩
  refine hasHamiltonianPath_of_chain R hnd hch ?_
  intro v
  have h : v.val ∈ R.map Subtype.val := he.symm ▸ (hm v.val).mpr v.2
  obtain ⟨u,hu,heq⟩ := List.mem_map.mp h
  exact Subtype.ext heq ▸ hu

end WOW199.Region
