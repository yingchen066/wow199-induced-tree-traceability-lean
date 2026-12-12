/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.CriticalVisits
public import WOW199.CycleSplice

/-!
# Spanning trees with three paths from one branch vertex

The arms are oriented outwards. In the decomposition of a double
visit, the second arm can also be traversed in reverse from the center.
-/

@[expose] public section
namespace WOW199
open SimpleGraph Finset
open scoped Classical

variable {α : Type*} [DecidableEq α] {G : SimpleGraph α} {x : α}
    {A B C : List α}

/-- The lists partition the vertices other than x. -/
structure ThreeArms (G : SimpleGraph α) (x : α) (A B C : List α) : Prop where
  ea : A ≠ []
  eb : B ≠ []
  ec : C ≠ []
  ca : (x :: A).IsChain G.Adj
  cb : (x :: B).IsChain G.Adj
  cc : (x :: C).IsChain G.Adj
  count : ∀ y, A.count y + B.count y + C.count y + [x].count y = 1

namespace ThreeArms

omit [DecidableEq α] in
private lemma rev {L : List α} (hc : L.IsChain G.Adj) :
    L.reverse.IsChain G.Adj := List.isChain_reverse.mpr (hc.imp fun _ _ e => e.symm)

private lemma trace {L : List α} (hc : L.IsChain G.Adj) (hn : ∀ y, L.count y = 1)
    (x : α) : HasHamiltonianPath G := by
  let : Nonempty α := ⟨x⟩
  exact hasHamiltonianPath_of_chain L (List.nodup_iff_count_le_one.mpr (fun v => (hn v).le))
    hc (fun v => List.count_pos_iff.mp (by rw [hn]; exact Nat.zero_lt_one))

private lemma split_twice {L : List α} (h : L.count x = 2) :
    ∃ A B C : List α, L = A ++ x :: (B ++ x :: C) := by
  obtain ⟨M,N,rfl⟩ := List.append_of_mem (List.count_pos_iff.mp (show 0 < L.count x by omega))
  by_cases hm : x ∈ M
  · obtain ⟨A,B,rfl⟩ := List.append_of_mem hm
    exact ⟨A,B,N,by simp⟩
  · rw [List.count_append,List.count_cons_self,List.count_eq_zero_of_not_mem hm] at h
    obtain ⟨B,C,rfl⟩ := List.append_of_mem (List.count_pos_iff.mp (show 0 < N.count x by omega))
    exact ⟨M,B,C,rfl⟩

theorem of_double (hno : ¬HasHamiltonianPath G) {P : List α} (hc : P.IsChain G.Adj)
    (hn : ∀ v, P.count v = if x = v then 2 else 1) :
    ∃ A B C, ThreeArms G x A B C ∧ (x :: B.reverse).IsChain G.Adj := by
  obtain ⟨L,M,R,rfl⟩ := split_twice (x := x) (by simpa using hn x)
  have hcount (y) : L.count y + M.count y + R.count y + [x].count y = 1 := by
    have h := hn y
    simp only [List.count_append,List.count_cons,List.count_nil,beq_iff_eq] at h ⊢
    split at h <;> simp_all only [↓reduceIte] <;> omega
  have hl : L ≠ [] := by
    rintro rfl
    apply hno
    apply trace hc.of_cons _ x
    intro y
    have := hcount y
    simp only [List.count_append,List.count_cons,List.count_nil] at this ⊢
    omega
  have hr : R ≠ [] := by
    rintro rfl
    have ht : ((L ++ x :: M) ++ [x]).IsChain G.Adj := by simpa using hc
    apply hno
    apply trace ht.left_of_append _ x
    intro y
    have := hcount y
    simp only [List.count_append,List.count_cons,List.count_nil] at this ⊢
    omega
  have hm : M ≠ [] := by
    rintro rfl
    exact hc.right_of_append.rel.ne rfl
  have h1 : ((L ++ [x]) ++ (M ++ x :: R)).IsChain G.Adj := by simpa using hc
  have h2 : ((x :: M) ++ x :: R).IsChain G.Adj := hc.right_of_append
  have h3 : ((M ++ [x]) ++ R).IsChain G.Adj := by simpa using h2.of_cons
  refine ⟨L.reverse,M,R,⟨by simpa,hm,hr,?_,h2.left_of_append,h2.right_of_append,?_⟩,?_⟩
  · simpa using rev h1.left_of_append
  · intro y
    rw [List.count_reverse]
    exact hcount y
  · simpa using rev h3.left_of_append

lemma swap (s : ThreeArms G x A B C) : ThreeArms G x B A C :=
  ⟨s.eb,s.ea,s.ec,s.cb,s.ca,s.cc,fun y => by rw [Nat.add_comm (B.count y),s.count]⟩

lemma rotate (s : ThreeArms G x A B C) : ThreeArms G x B C A :=
  ⟨s.eb,s.ec,s.ea,s.cb,s.cc,s.ca,fun y => by have := s.count y; omega⟩

lemma turn (s : ThreeArms G x A B C) (h : (x :: A.reverse).IsChain G.Adj) :
    ThreeArms G x A.reverse B C :=
  ⟨by simpa using s.ea,s.eb,s.ec,h,s.cb,s.cc,fun y => by rw [List.count_reverse,s.count]⟩

lemma disjoint (s : ThreeArms G x A B C) {a b : α} (ha : a ∈ A) (hb : b ∈ B) : a ≠ b := by
  rintro rfl
  have := s.count a
  have := List.count_pos_iff.mpr ha
  have := List.count_pos_iff.mpr hb
  omega

lemma adj (s : ThreeArms G x A B C) : G.Adj x (A.head s.ea) := by
  obtain ⟨a,L,rfl⟩ := List.exists_cons_of_ne_nil s.ea
  exact s.ca.rel


/-- Traverse one arm inwards, then the second outwards, then the
remaining path, in either orientation compatible with the given edge. -/
private lemma join (s : ThreeArms G x A B C) {D : List α}
    (hd : D ≠ []) (hc : D.IsChain G.Adj) (hn : ∀ y, D.count y = B.count y)
    (e : G.Adj (A.getLast s.ea) (D.head hd)) : HasHamiltonianPath G := by
  have h : (A ++ D).IsChain G.Adj :=
    MinimumCut.append_chain s.ca.of_cons hc (fun _ _ => e)
  have h' : (C.reverse ++ x :: (A ++ D)).IsChain G.Adj := by
    have hs : (x :: (A ++ D)).IsChain G.Adj := by
      apply MinimumCut.append_chain (L := x :: A) s.ca hc
      intro he _
      change G.Adj (([x] ++ A).getLast he) _
      rw [List.getLast_append_of_ne_nil _ s.ea]
      exact e
    apply MinimumCut.append_chain (rev s.cc.of_cons) hs
    intro _ _
    rw [List.getLast_reverse]
    exact s.rotate.rotate.adj.symm
  apply trace h' _ x
  intro y
  have := s.count y
  simp only [List.count_append,List.count_reverse,List.count_cons,List.count_nil,hn] at this ⊢
  omega

lemma tip_head (s : ThreeArms G x A B C) (hno : ¬HasHamiltonianPath G) :
    ¬G.Adj (A.getLast s.ea) (B.head s.eb) :=
  fun e => hno (s.join s.eb s.cb.of_cons (fun _ => rfl) e)

lemma tip_tip (s : ThreeArms G x A B C) (hno : ¬HasHamiltonianPath G) :
    ¬G.Adj (A.getLast s.ea) (B.getLast s.eb) := by
  intro e
  apply hno
  apply s.join (D := B.reverse) (by simpa using s.eb) (rev s.cb.of_cons)
    (fun _ => List.count_reverse)
  rw [List.head_reverse]
  exact e

lemma heads (s : ThreeArms G x A B C) (hno : ¬HasHamiltonianPath G)
    (hb : (x :: B.reverse).IsChain G.Adj) : ¬G.Adj (A.head s.ea) (B.head s.eb) := by
  have h := (s.swap.turn hb).tip_head hno
  rw [List.getLast_reverse] at h
  exact fun e => h e.symm

/-- No endpoints from the reversible arm can meet an endpoint of
either of the other arms. This includes single-vertex arms. -/
theorem apart (s : ThreeArms G x A B C) (hno : ¬HasHamiltonianPath G)
    (hb : (x :: B.reverse).IsChain G.Adj) :
    ∀ a ∈ ({A.head s.ea,A.getLast s.ea} : Finset α),
    ∀ b ∈ ({B.head s.eb,B.getLast s.eb} : Finset α), ¬G.Adj a b := by
  simp only [mem_insert,mem_singleton]
  rintro a (rfl|rfl) b (rfl|rfl)
  · exact s.heads hno hb
  · exact fun e => s.swap.tip_head hno e.symm
  · exact s.tip_head hno
  · exact s.tip_tip hno

lemma middle_distinct (s : ThreeArms G x A B C) (hn : ¬∃ b, B = [b]) :
    B.head s.eb ≠ B.getLast s.eb := by
  have hd : B.Nodup := List.nodup_iff_count_le_one.mpr fun y => by
    have := s.count y
    omega
  exact fun he => hn ((hd.head_eq_getLast_iff s.eb).mp he)

end ThreeArms

/-- A local version of the claw obstruction. -/
def ClawCenter (G : SimpleGraph α) (x : α) : Prop :=
  ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G.Adj x a ∧ G.Adj x b ∧ G.Adj x c ∧
    ¬G.Adj a b ∧ ¬G.Adj a c ∧ ¬G.Adj b c

namespace ThreeArms

theorem outer_edge (s : ThreeArms G x A B C) (hno : ¬HasHamiltonianPath G)
    (hb : (x :: B.reverse).IsChain G.Adj) (hx : ¬ClawCenter G x) :
    G.Adj (A.head s.ea) (C.head s.ec) := by
  by_contra he
  exact hx ⟨_,_,_,s.disjoint (List.head_mem _) (List.head_mem _),
    s.rotate.rotate.disjoint (List.head_mem _) (List.head_mem _) |>.symm,
    s.rotate.disjoint (List.head_mem _) (List.head_mem _),
    s.adj,s.rotate.adj,s.rotate.rotate.adj,s.heads hno hb,he,
    fun e => s.rotate.swap.heads hno hb e.symm⟩

theorem inner_edge (s : ThreeArms G x A B C) (hno : ¬HasHamiltonianPath G)
    (hb : (x :: B.reverse).IsChain G.Adj) (hx : ¬ClawCenter G x) :
    (∃ b, B = [b]) ∨ G.Adj (B.head s.eb) (B.getLast s.eb) := by
  apply or_iff_not_imp_left.mpr
  intro hn
  by_contra he
  have h := (s.swap.turn hb).adj
  rw [List.head_reverse] at h
  exact hx ⟨_,_,_,s.disjoint (List.head_mem _) (List.head_mem _),
    s.disjoint (List.head_mem _) (List.getLast_mem _),s.middle_distinct hn,
    s.adj,s.rotate.adj,h,s.heads hno hb,fun e => s.swap.tip_head hno e.symm,he⟩

/-- Leave one arm aside and traverse the others through the center. -/
theorem through (s : ThreeArms G x A B C) : (A.reverse ++ x :: C).IsChain G.Adj := by
  apply MinimumCut.append_chain (rev s.ca.of_cons) s.cc
  intro _ _
  rw [List.getLast_reverse]
  exact s.adj.symm

lemma path_count (s : ThreeArms G x A B C) (y : α) :
    (A.reverse ++ x :: C).count y + B.count y = 1 := by
  have := s.count y
  simp only [List.count_append,List.count_reverse,List.count_cons,List.count_nil] at this ⊢
  omega

/-- When the middle arm is a singleton, its deletion leaves a
spanning path through every other vertex. -/
theorem singleton_middle {b : α} (s : ThreeArms G x A [b] C) :
    ∃ L : List α, L.Nodup ∧ L.IsChain G.Adj ∧ ∀ y, y ∈ L ↔ y ≠ b := by
  refine ⟨_,List.nodup_iff_count_le_one.mpr (fun y => ?_),s.through,fun y => ?_⟩
  · have := s.path_count y
    omega
  · have h := s.path_count y
    rw [← List.count_pos_iff]
    by_cases hy : y = b
    · subst y
      simp at h
      simp [h]
    · rw [List.count_cons_of_ne (Ne.symm hy),List.count_nil,Nat.add_zero] at h
      rw [h]
      simp [hy]

end ThreeArms
end WOW199
