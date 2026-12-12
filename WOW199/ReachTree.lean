/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.RootPartition

/-!
# Attaching a distant induced tree to a root

Each internal point of a shortest path to a tree can be counted in
addition to half of the tree, rounded up.
-/

@[expose] public section
namespace WOW199
open SimpleGraph Finset
open scoped Classical

variable {α : Type*} [DecidableEq α] {G : SimpleGraph α} {x y : α}
    {C T : Finset α} {L : List α}

def ToTree (G : SimpleGraph α) (C T : Finset α) (x : α) (L : List α) : Prop :=
  (x :: L).IsChain G.Adj ∧ (∀ v ∈ L, v ∈ C) ∧
    (x :: L).getLast (List.cons_ne_nil _ _) ∈ T

namespace ToTree
omit [DecidableEq α] in
lemma last {A B : List α} (hne : B ≠ []) (ha : A ++ B ≠ []) :
    (A ++ B).getLast ha = B.getLast hne :=
  List.getLast_append_of_ne_nil ha hne

omit [DecidableEq α] in
lemma exists_of_connected (hc : (G.induce (C : Set α)).Connected)
    (hs : T ⊆ C) (ht : (G.induce (T : Set α)).IsTree)
    (hy : y ∈ C) (e : G.Adj x y) : ∃ L, ToTree G C T x L := by
  obtain ⟨a⟩ := ht.connected.nonempty
  obtain ⟨p⟩ := hc ⟨y,hy⟩ ⟨a.1,hs a.2⟩
  let f : G.induce (C : Set α) →g G := ⟨Subtype.val,fun e => e⟩
  refine ⟨(p.map f).support,?_,?_,?_⟩
  · apply (p.map f).isChain_adj_support.cons
    intro v hv
    have h : v = y := by
      rw [Option.mem_def,List.head?_eq_some_head (p.map f).support_ne_nil,
        Walk.head_support] at hv
      exact (Option.some.inj hv).symm
    exact h.symm ▸ e
  · intro v hv
    rw [Walk.support_map] at hv
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hv
    exact u.2
  · change (([x] ++ (p.map f).support).getLast _) ∈ T
    rw [last (p.map f).support_ne_nil,Walk.getLast_support]
    exact a.2

omit [DecidableEq α] in
lemma shortest (h : ∃ L, ToTree G C T x L) :
    ∃ L, ToTree G C T x L ∧ ∀ M, ToTree G C T x M → L.length ≤ M.length := by
  let P := fun n => ∃ L, ToTree G C T x L ∧ L.length = n
  obtain ⟨L,hL⟩ := h
  have hp : ∃ n, P n := ⟨_,_,hL,rfl⟩
  obtain ⟨Q,hq,he⟩ := Nat.find_spec hp
  exact ⟨Q,hq,fun M hm => he.trans_le (Nat.find_min' hp ⟨M,hm,rfl⟩)⟩

omit [DecidableEq α] in
lemma no_chord (h : ToTree G C T x (y :: L))
    (hm : ∀ M, ToTree G C T x M → (y :: L).length ≤ M.length) :
    ∀ v ∈ L, ¬ G.Adj x v := by
  intro v hv e
  obtain ⟨A,B,rfl⟩ := List.append_of_mem hv
  have hc : ((x :: y :: A) ++ v :: B).IsChain G.Adj := h.1
  have hx : ToTree G C T x (v :: B) := by
    refine ⟨.cons_cons e hc.right_of_append,
      fun z hz => h.2.1 z (List.mem_cons_of_mem _ (List.mem_append_right _ hz)),?_⟩
    have ht := h.2.2
    change (((x :: y :: A) ++ v :: B).getLast _) ∈ T at ht
    change (([x] ++ v :: B).getLast _) ∈ T
    rw [last (List.cons_ne_nil _ _)] at ht ⊢
    exact ht
  have := hm _ hx
  simp at this
  omega

/-- The shortest route contributes all its internal vertices. Its
last vertex need not belong to the larger of the two color classes. -/
theorem attach (ht : (G.induce (T : Set α)).IsTree)
    (hs : T ⊆ C) (hx : x ∉ C) (h : ToTree G C T x L)
    (hm : ∀ M, ToTree G C T x M → L.length ≤ M.length) :
    ∃ A : Finset α, A ⊆ C ∧ T.card + 2*(L.length-1) ≤ 2*A.card ∧
      (G.induce ((insert x A : Finset α) : Set α)).IsTree := by
  induction L generalizing C x with
  | nil => exact (hx (hs h.2.2)).elim
  | cons y L ih =>
    have e := h.1.rel
    have hy := h.2.1 y (List.mem_cons_self ..)
    by_cases hn : ∃ v ∈ T, G.Adj x v
    · obtain ⟨v,hv,ev⟩ := hn
      have hl := hm [v] ⟨.cons_cons ev (.singleton _),by simpa using hs hv,hv⟩
      obtain ⟨A,ha,hh,hat⟩ := (RootPartition.of_adjacent ht (fun h => hx (hs h)) hv ev).half
      refine ⟨A,ha.trans hs,?_,hat⟩
      simp only [List.length_cons,List.length_nil] at hl ⊢
      omega
    push Not at hn
    let D := T ∪ L.toFinset
    have hD : D ⊆ C := union_subset hs fun v hv =>
      h.2.1 _ (List.mem_cons_of_mem _ (List.mem_toFinset.mp hv))
    have none (v) (hv : v ∈ D) : ¬G.Adj x v :=
      (mem_union.mp hv).elim (hn v) (fun hh => h.no_chord hm v (List.mem_toFinset.mp hh))
    have hr : ToTree G D T y L := by
      refine ⟨h.1.of_cons,fun v hv => mem_union_right _ (List.mem_toFinset.mpr hv),?_⟩
      have he := h.2.2
      change (([x] ++ y :: L).getLast _) ∈ T at he
      rw [last (List.cons_ne_nil _ _)] at he
      exact he
    have minD (M : List α) (hr : ToTree G D T y M) : L.length ≤ M.length := by
      have he : ToTree G C T x (y :: M) := by
        refine ⟨.cons_cons e hr.1,fun v hv => ?_,?_⟩
        · exact (List.mem_cons.mp hv).elim (fun h => h.symm ▸ hy)
            (fun h => hD (hr.2.1 v h))
        · change (([x] ++ y :: M).getLast _) ∈ T
          rw [last (List.cons_ne_nil _ _)]
          exact hr.2.2
      simpa using hm _ he
    have hyD : y ∉ D := fun h => none y h e
    obtain ⟨A,ha,hl,hat⟩ := ih (C := D) subset_union_left hyD hr minD
    have hsub : insert y A ⊆ C := insert_subset hy (ha.trans hD)
    refine ⟨insert y A,hsub,?_,isTree_induce_insert_of_unique_adj hat
      (fun h => hx (hsub h)) (mem_insert_self _ _) e ?_⟩
    · rw [card_insert_of_notMem (show y ∉ A from fun h => hyD (ha h)),List.length_cons]
      omega
    · intro v hv ev
      exact (mem_insert.mp hv).resolve_right fun h => none v (ha h) ev

end ToTree
end WOW199
