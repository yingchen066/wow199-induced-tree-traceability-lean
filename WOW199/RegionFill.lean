/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.ContractionCut
public import WOW199.TreeTouch
public import WOW199.CycleSplice

/-!
# Completing the boundary of a connected set

Completing neighborhoods at vertices of C turns its entire closed
neighborhood into a clique. All edges with an end farther away stay fixed.
-/

@[expose] public section
namespace WOW199
open SimpleGraph Finset
open scoped Classical

/-- C is connected, S is its external neighborhood, and a vertex remains
on the far side of S. -/
structure Region {α : Type*} [DecidableEq α] (G : SimpleGraph α) (C S : Finset α) : Prop where
  connected : (G.induce (C : Set α)).Connected
  apart : Disjoint C S
  close : ∀ u ∈ C, ∀ v, G.Adj u v → v ∈ C ∪ S
  touch : ∀ v ∈ S, ∃ u ∈ C, G.Adj v u
  outside : ∃ v, v ∉ C ∪ S

namespace Region
variable {α : Type*} [DecidableEq α] {G : SimpleGraph α} {C S : Finset α}

lemma nonempty (s : Region G C S) : C.Nonempty := by
  obtain ⟨v⟩ := s.connected.nonempty
  exact ⟨_,v.2⟩

lemma off (s : Region G C S) {x : α} (hx : x ∈ C) : x ∉ S :=
  disjoint_left.mp s.apart hx

lemma boundary_size [Fintype α] [Nontrivial α] (s : Region G C S) :
    vertexConnectivity G ≤ S.card := by
  have h := CycleSplice.cut s.nonempty subset_union_left s.outside s.close
  rwa [union_sdiff_left,sdiff_eq_self_of_disjoint s.apart.symm] at h

private lemma cross {H : SimpleGraph α} (s : Region G C S) (hle : G ≤ H)
    (h : ∀ x ∈ C, H.IsClique {y | H.Adj x y}) :
    H.IsClique (S : Set α) := by
  intro a ha b hb hab
  obtain ⟨x,hx,ex⟩ := s.touch a ha
  obtain ⟨y,hy,ey⟩ := s.touch b hb
  have aux : ∀ {u v : ↥(C : Set α)}, (G.induce (C : Set α)).Walk u v →
      H.Adj a u.val → H.Adj a v.val := by
    intro u v p
    induction p with
    | nil => exact id
    | @cons u w v e _ ih =>
      intro he
      apply ih
      exact h _ u.2 he.symm (hle (show G.Adj u.val w.val from e))
        (fun eq => s.off w.2 (eq ▸ ha))
  obtain ⟨p⟩ := s.connected ⟨x,hx⟩ ⟨y,hy⟩
  exact h _ hy (aux p (hle ex)).symm (hle ey).symm hab

variable [Fintype α]

/-- A supergraph with the same edges off the closed neighborhood
and no larger induced trees. -/
theorem fill (s : Region G C S) :
    ∃ H : SimpleGraph α, G ≤ H ∧ largestInducedTreeSize H ≤ largestInducedTreeSize G ∧
      H.IsClique (S : Set α) ∧ ∀ u v, H.Adj u v → ¬G.Adj u v → u ∈ C ∪ S ∧ v ∈ C ∪ S := by
  let : Nonempty α := ⟨s.nonempty.choose⟩
  let P := fun n => ∃ H : SimpleGraph α, G ≤ H ∧
    largestInducedTreeSize H ≤ largestInducedTreeSize G ∧
    (∀ u v, H.Adj u v → ¬G.Adj u v → u ∈ C ∪ S ∧ v ∈ C ∪ S) ∧ missingPairs H = n
  have hp : ∃ n, P n := ⟨_,G,le_rfl,le_rfl,fun _ _ e h => (h e).elim,rfl⟩
  obtain ⟨H,hle,ht,he,hm⟩ := Nat.find_spec hp
  refine ⟨H,hle,ht,s.cross hle ?_,he⟩
  intro x hx
  by_contra hn
  have hlt := (missingPairs_localComplete_lt hn).trans_eq hm
  refine Nat.find_min hp hlt ⟨_,hle.trans (le_localComplete H x),
    (largestInducedTreeSize_localComplete H x).trans ht,?_,rfl⟩
  have nb (v) (e : H.Adj x v) : v ∈ C ∪ S := by
    by_cases h : G.Adj x v
    · exact s.close x hx v h
    exact (he x v e h).2
  rintro u v ⟨_,e|⟨e,f⟩⟩ h
  · exact he u v e h
  · exact ⟨nb _ e,nb _ f⟩

/-- Complete S, and make all vertices in C independent copies with
neighborhood S. We will retain just some of those copies. -/
def frame (G : SimpleGraph α) (C S : Finset α) : SimpleGraph α where
  Adj u v := u ≠ v ∧ ((u ∉ C ∧ v ∉ C ∧ G.Adj u v) ∨
    (u ∈ S ∧ v ∈ S) ∨ (u ∈ C ∧ v ∈ S) ∨ (u ∈ S ∧ v ∈ C))
  symm := by
    constructor
    rintro u v ⟨h,⟨ha,hb,e⟩|h'|h'|h'⟩
    · exact ⟨h.symm,.inl ⟨hb,ha,e.symm⟩⟩
    · exact ⟨h.symm,.inr (.inl h'.symm)⟩
    · exact ⟨h.symm,.inr (.inr (.inr h'.symm))⟩
    · exact ⟨h.symm,.inr (.inr (.inl h'.symm))⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

omit [Fintype α] in
lemma marker {u v : α} (s : Region G C S) (hu : u ∈ C) :
    (frame G C S).Adj u v ↔ v ∈ S := by
  constructor
  · rintro ⟨_,h|h|h|h⟩
    · exact (h.1 hu).elim
    · exact h.2
    · exact h.2
    · exact (s.off hu h.1).elim
  · exact fun hv => ⟨fun he => s.off hu (he ▸ hv),.inr (.inr (.inl ⟨hu,hv⟩))⟩

omit [Fintype α] [DecidableEq α] in
lemma away {u v : α} (hu : u ∉ C) (hv : v ∉ C) :
    (frame G C S).Adj u v ↔ G.Adj u v ∨ (u ≠ v ∧ u ∈ S ∧ v ∈ S) := by
  change (u ≠ v ∧ _) ↔ _
  constructor
  · rintro ⟨hn,h|h|h|h⟩
    · exact .inl h.2.2
    · exact .inr ⟨hn,h⟩
    · exact (hu h.1).elim
    · exact (hv h.2).elim
  · rintro (e|⟨hn,h⟩)
    · exact ⟨e.ne,.inl ⟨hu,hv,e⟩⟩
    · exact ⟨hn,.inr (.inl h)⟩

/-- U is the set of retained labels and must contain all vertices
outside C. -/
abbrev reduced (G : SimpleGraph α) (C S U : Finset α) :=
  (frame G C S).induce (U : Set α)

end Region
end WOW199
