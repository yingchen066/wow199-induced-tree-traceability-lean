/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.ThreeArms

/-!
# Two paths covering all vertices

Minimize the order of the second path. Every contact of an endpoint of
that path leaves a margin at both ends of the first path. Two distinct
contacts of opposite endpoints also leave a gap between them.
-/

@[expose] public section
namespace WOW199
open SimpleGraph Finset
open scoped Classical

variable {α : Type*} [DecidableEq α] {G : SimpleGraph α} {P Q : List α}

/-- Empty lists are allowed, so a minimal second list is empty
precisely when the graph is traceable (on a nonempty vertex type). -/
structure PathDuo (G : SimpleGraph α) (P Q : List α) : Prop where
  first : P.IsChain G.Adj
  second : Q.IsChain G.Adj
  cover : ∀ v, P.count v + Q.count v = 1

structure OptimalDuo (G : SimpleGraph α) (P Q : List α) : Prop extends PathDuo G P Q where
  short : ∀ L M, PathDuo G L M → Q.length ≤ M.length

theorem ThreeArms.duo {x : α} {A B C : List α} (h : ThreeArms G x A B C) :
    PathDuo G (A.reverse ++ x :: C) B :=
  ⟨h.through,h.cb.of_cons,h.path_count⟩

namespace PathDuo

lemma swap (s : PathDuo G P Q) : PathDuo G Q P :=
  ⟨s.second,s.first,fun v => (Nat.add_comm _ _).trans (s.cover v)⟩

lemma simple (s : PathDuo G P Q) : P.Nodup :=
  List.nodup_iff_count_le_one.mpr fun v => by have := s.cover v; omega

lemma disjoint (s : PathDuo G P Q) : Disjoint P.toFinset Q.toFinset := by
  refine disjoint_left.mpr fun y hy hy' => ?_
  have := s.cover y
  have := List.count_pos_iff.mpr (List.mem_toFinset.mp hy)
  have := List.count_pos_iff.mpr (List.mem_toFinset.mp hy')
  omega

lemma mem (s : PathDuo G P Q) (y : α) : y ∈ P ∨ y ∈ Q := by
  rw [← List.count_pos_iff,← List.count_pos_iff]
  have := s.cover y
  omega

theorem order [Fintype α] (s : PathDuo G P Q) : P.length + Q.length = Fintype.card α := by
  have hu : P.toFinset ∪ Q.toFinset = univ := by ext y; simp [s.mem y]
  rw [← List.toFinset_card_of_nodup s.simple,← List.toFinset_card_of_nodup s.swap.simple,
    ← card_union_of_disjoint s.disjoint,hu,card_univ]

lemma nonempty [Nonempty α] (s : PathDuo G P Q) (hn : ¬HasHamiltonianPath G) : Q ≠ [] := by
  rintro rfl
  exact hn (hasHamiltonianPath_of_chain _ s.simple s.first (fun y => by simpa using s.mem y))

theorem minimize (s : PathDuo G P Q) : ∃ L M, OptimalDuo G L M := by
  let F := fun n => ∃ L M, PathDuo G L M ∧ M.length = n
  have h : ∃ n, F n := ⟨_,_,_,s,rfl⟩
  obtain ⟨L,M,hm,he⟩ := Nat.find_spec h
  exact ⟨L,M,hm,fun U V hu => he.trans_le (Nat.find_min' h ⟨U,V,hu,rfl⟩)⟩

end PathDuo

namespace OptimalDuo

lemma replace (s : OptimalDuo G P Q) {R : List α} (hr : R.IsChain G.Adj) (hp : R.Perm Q) :
    OptimalDuo G P R :=
  ⟨⟨s.first,hr,fun v => by rw [hp.count_eq,s.cover]⟩,
    fun _ _ h => hp.length_eq.trans_le (s.short _ _ h)⟩

lemma reverse (s : OptimalDuo G P Q) : OptimalDuo G P Q.reverse :=
  s.replace (List.isChain_reverse.mpr (s.second.imp fun _ _ e => e.symm)) (List.reverse_perm _)

omit [DecidableEq α] in
private lemma last_take (i : ℕ) (hi : i < P.length) (h : P.take (i+1) ≠ []) :
    (P.take (i+1)).getLast h = P[i] := by
  rw [List.getLast_take,Nat.add_sub_cancel,List.getElem?_eq_getElem hi]
  rfl

/-- Zero-based indices. A contact at i leaves at least |Q| vertices
strictly before it and at least |Q| vertices strictly after it. -/
theorem margin (s : OptimalDuo G P Q) (hq : Q ≠ []) (i : ℕ) (hi : i < P.length)
    (e : G.Adj (Q.head hq) P[i]) : Q.length ≤ i ∧ i + Q.length < P.length := by
  have ct (j y) : (P.take j).count y + (P.drop j).count y = P.count y := by
    rw [← List.count_append,List.take_append_drop]
  constructor
  · have h : PathDuo G (Q.reverse ++ P.drop i) (P.take i) := by
      refine ⟨?_,s.first.take _,fun y => ?_⟩
      · apply MinimumCut.append_chain (List.isChain_reverse.mpr
          (s.second.imp fun _ _ e => e.symm)) (s.first.drop _)
        intro _ _
        rw [List.getLast_reverse,List.head_drop]
        exact e
      · rw [List.count_append,List.count_reverse]
        have := s.cover y
        have := ct i y
        omega
    simpa [List.length_take_of_le hi.le] using s.short _ _ h
  · have h : PathDuo G (P.take (i+1) ++ Q) (P.drop (i+1)) := by
      refine ⟨?_,s.first.drop _,fun y => ?_⟩
      · apply MinimumCut.append_chain (s.first.take _) s.second
        intro _ _
        rw [last_take i hi]
        exact e.symm
      · rw [List.count_append]
        have := s.cover y
        have := ct (i+1) y
        omega
    have := s.short _ _ h
    rw [List.length_drop] at this
    omega

theorem gap (s : OptimalDuo G P Q) (hq : Q ≠ []) (i j : ℕ)
    (hi : i < P.length) (hj : j < P.length) (hij : i < j)
    (e : G.Adj (Q.head hq) P[i]) (f : G.Adj (Q.getLast hq) P[j]) :
    i + Q.length < j := by
  let d := j - (i+1)
  let M := (P.drop (i+1)).take d
  have he : P.take (i+1) ++ (M ++ P.drop j) = P := by
    have h := List.drop_take_append_drop P (i+1) d
    rw [show i+1+d=j by unfold d; omega] at h
    rw [show M ++ P.drop j = _ from h,List.take_append_drop]
  have h : PathDuo G ((P.take (i+1) ++ Q) ++ P.drop j) M := by
    refine ⟨?_,(s.first.drop _).take _,fun y => ?_⟩
    · refine MinimumCut.append_chain ?_ (s.first.drop _) ?_
      · apply MinimumCut.append_chain (s.first.take _) s.second
        intro _ _
        rw [last_take i hi]
        exact e.symm
      · intro _ _
        rw [List.getLast_append_of_ne_nil _ hq,List.head_drop]
        exact f
    · have hh := congrArg (List.count y) he
      simp only [List.count_append] at hh ⊢
      have := s.cover y
      omega
  have h1 := (s.short _ _ h).trans (List.length_take_le _ _)
  unfold d at h1
  omega

end OptimalDuo
end WOW199
