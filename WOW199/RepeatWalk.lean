/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.LocalTrees

/-!
# Spanning walks with a single allowed repetition vertex

Completing the neighborhood of x is exactly equivalent to allowing a
spanning walk to visit x more than once. Consequently it suffices to
consider graphs in which such a walk exists at every nonsimplicial vertex.
-/

@[expose] public section
namespace WOW199
open SimpleGraph Finset
open scoped Classical

variable {α : Type*} [DecidableEq α] {G : SimpleGraph α} {x : α}

/-- Every vertex is visited, and every vertex other than x is visited
exactly once. The number of visits to x is unrestricted. -/
def HasSpanningWalkAt (G : SimpleGraph α) (x : α) : Prop :=
  ∃ L : List α, L.IsChain G.Adj ∧ (∀ y, y ∈ L) ∧ ∀ y, y ≠ x → L.count y = 1

namespace RepeatWalk

/-- Insert x on each new edge of the completion. -/
private lemma expand (a : α) (L : List α) (hc : (a :: L).IsChain (localComplete G x).Adj) :
    ∃ W : List α, (a :: W).IsChain G.Adj ∧
      (∀ y, y ∈ a :: L → y ∈ a :: W) ∧
      ∀ y, y ≠ x → (a :: W).count y = (a :: L).count y := by
  induction L generalizing a with
  | nil => exact ⟨[],by simp,fun _ h => h,fun _ _ => rfl⟩
  | cons b L ih =>
    obtain ⟨e,hc⟩ := List.isChain_cons_cons.mp hc
    obtain ⟨W,hw,hm,he⟩ := ih b hc
    rcases e.2 with hab|⟨hxa,hxb⟩
    · refine ⟨b :: W,List.isChain_cons_cons.mpr ⟨hab,hw⟩,?_,?_⟩
      · intro y hy
        exact List.mem_cons.mpr ((List.mem_cons.mp hy).imp_right (hm y))
      · intro y hy
        rw [List.count_cons,he y hy,List.count_cons (b := a)]
    · refine ⟨x :: b :: W,List.isChain_cons_cons.mpr
        ⟨hxa.symm,List.isChain_cons_cons.mpr ⟨hxb,hw⟩⟩,?_,?_⟩
      · intro y hy
        exact List.mem_cons.mpr ((List.mem_cons.mp hy).imp_right
          (fun h => List.mem_cons_of_mem _ (hm y h)))
      · intro y hy
        rw [List.count_cons,List.count_cons_of_ne hy.symm,he y hy,List.count_cons (b := a)]

/-- Keep only the last occurrence of x. If the first vertex was
dropped, the new first vertex is an original neighbor of x. -/
private lemma compress (a : α) (L : List α) (hc : (a :: L).IsChain G.Adj)
    (hn : ∀ y, y ≠ x → (a :: L).count y ≤ 1) :
    ∃ b : α, ∃ Q : List α, (b :: Q).IsChain (localComplete G x).Adj ∧
      (b :: Q).Nodup ∧ (∀ y, y ∈ b :: Q ↔ y ∈ a :: L) ∧
      (b = a ∨ (a = x ∧ G.Adj x b)) := by
  induction L generalizing a with
  | nil => exact ⟨a,[],by simp,by simp,fun _ => Iff.rfl,.inl rfl⟩
  | cons c L ih =>
    obtain ⟨hac,hc⟩ := List.isChain_cons_cons.mp hc
    obtain ⟨b,Q,hq,hd,hm,hb⟩ := ih c hc (by
      intro y hy
      have h := hn y hy
      rw [List.count_cons] at h
      omega)
    by_cases ha : a ∈ c :: L
    · have he : a = x := by
        by_contra h
        have hl := hn a h
        rw [List.count_cons_self] at hl
        have := List.count_pos_iff.mpr ha
        omega
      have hbc := hb.resolve_right (fun h => hac.ne (he.trans h.1.symm))
      refine ⟨b,Q,hq,hd,fun y => ?_,.inr ⟨he,by rw [hbc,← he]; exact hac⟩⟩
      rw [hm]
      exact ⟨List.mem_cons_of_mem _,fun h =>
        (List.mem_cons.mp h).elim (fun h => h.symm ▸ ha) id⟩
    · have hab : a ∉ b :: Q := fun h => ha ((hm a).mp h)
      have e : (localComplete G x).Adj a b := by
        rcases hb with rfl|⟨rfl,hcb⟩
        · exact le_localComplete _ _ hac
        · exact ⟨fun h => hab (List.mem_cons.mpr (.inl h)),.inr ⟨hac.symm,hcb⟩⟩
      refine ⟨a,b :: Q,List.isChain_cons_cons.mpr ⟨e,hq⟩,
        List.nodup_cons.mpr ⟨hab,hd⟩,fun y => ?_,.inl rfl⟩
      exact List.mem_cons.trans ((or_congr Iff.rfl (hm y)).trans List.mem_cons.symm)

end RepeatWalk

/-- This equivalence holds without any induced tree or connectivity bound. -/
theorem localComplete_traceable_iff (G : SimpleGraph α) (x : α) :
    HasHamiltonianPath (localComplete G x) ↔ HasSpanningWalkAt G x := by
  constructor
  · rintro ⟨_,_,p,hp⟩
    obtain ⟨a,L,h⟩ := List.exists_cons_of_ne_nil p.support_ne_nil
    have hc := p.isChain_adj_support
    have hn := hp.isPath.support_nodup
    have hm (v : α) := hp.mem_support v
    rw [h] at hc hn
    have hall (y) : y ∈ a :: L := h ▸ hm y
    obtain ⟨W,hw,hcov,hct⟩ := RepeatWalk.expand a L hc
    refine ⟨a :: W,hw,fun y => hcov y (hall y),fun y hy => ?_⟩
    rw [hct y hy,List.Nodup.count hn,ite_eq_left (hall y)]
  · rintro ⟨L,hc,hm,hn⟩
    obtain ⟨a,L,rfl⟩ := List.exists_cons_of_ne_nil
      (show L ≠ [] from fun h => by have := hm x; simp [h] at this)
    obtain ⟨b,Q,hq,hd,hcov,_⟩ := RepeatWalk.compress a L hc (fun y h => (hn y h).le)
    let : Nonempty α := ⟨x⟩
    exact hasHamiltonianPath_of_chain (b :: Q) hd hq (fun v => (hcov v).mpr (hm v))


/-- In a nontraceable graph a spanning walk of this kind really must
visit x at least twice. -/
theorem HasSpanningWalkAt.repeats (h : HasSpanningWalkAt G x)
    (hno : ¬ HasHamiltonianPath G) :
    ∃ L : List α, L.IsChain G.Adj ∧ (∀ y, y ∈ L) ∧
      (∀ y, y ≠ x → L.count y = 1) ∧ 2 ≤ L.count x := by
  obtain ⟨L,hc,hm,hn⟩ := h
  refine ⟨L,hc,hm,hn,?_⟩
  by_contra! h
  let : Nonempty α := ⟨x⟩
  apply hno (hasHamiltonianPath_of_chain L _ hc hm)
  exact List.nodup_iff_count_le_one.mpr fun y => by
    by_cases he : y = x
    · rw [he]; omega
    · exact (hn y he).le

/-- Every nonsimplicial vertex individually suffices as the only
allowed repetition vertex of some spanning walk. -/
def HasSpanningWalks (G : SimpleGraph α) : Prop :=
  ∀ x, ¬G.IsClique {y | G.Adj x y} → HasSpanningWalkAt G x

variable [Fintype α] [Nontrivial α]

/-- Each nontraceable graph has a nontraceable extension on the same
vertices, with no larger induced trees and no smaller connectivity,
that admits all these walks. No WOW hypothesis is used. -/
theorem nontraceable_local_extension (G : SimpleGraph α)
    (hno : ¬ HasHamiltonianPath G) :
    ∃ H : SimpleGraph α, G ≤ H ∧
      largestInducedTreeSize H ≤ largestInducedTreeSize G ∧
      vertexConnectivity G ≤ vertexConnectivity H ∧
      ¬ HasHamiltonianPath H ∧ HasSpanningWalks H := by
  let P := fun m : ℕ => ∃ H : SimpleGraph α, G ≤ H ∧
    largestInducedTreeSize H ≤ largestInducedTreeSize G ∧
    ¬HasHamiltonianPath H ∧ missingPairs H = m
  have hp : ∃ m, P m := ⟨_,G,le_rfl,le_rfl,hno,rfl⟩
  obtain ⟨H,hle,ht,hn,hm⟩ := Nat.find_spec hp
  refine ⟨H,hle,ht,vertexConnectivity_mono hle,hn,fun x hx => ?_⟩
  apply (localComplete_traceable_iff _ _).mp
  by_contra h
  have hlt : missingPairs (localComplete H x) < Nat.find hp :=
    (missingPairs_localComplete_lt hx).trans_eq hm
  exact Nat.find_min hp hlt ⟨localComplete H x,hle.trans (le_localComplete H x),
    (largestInducedTreeSize_localComplete H x).trans ht,h,rfl⟩

/-- Reduction of the original conjecture on each vertex type. Any
hypothetical counterexample can be taken with all the spanning walks,
simultaneously with the original hypotheses. -/
theorem wow199_spanning_walk_reduction :
    (∀ H : SimpleGraph α, H.Connected →
      largestInducedTreeSize H - 2 ≤ vertexConnectivity H → HasHamiltonianPath H) ↔
    (∀ H : SimpleGraph α, H.Connected →
      largestInducedTreeSize H - 2 ≤ vertexConnectivity H →
      HasSpanningWalks H → HasHamiltonianPath H) := by
  refine ⟨fun h H hc ht _ => h H hc ht,fun h G hc ht => ?_⟩
  by_contra hn
  obtain ⟨H,hg,hw,hk,hno,ha⟩ := nontraceable_local_extension G hn
  exact hno (h H (hc.mono hg) (by omega) ha)

end WOW199
