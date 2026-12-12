/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.OmittedVertex

/-!
# Two anticomplete pairs in a neighborhood

In a shortest spanning walk repeating only x, split at the first and
last visits to x. The middle segment may contain further visits to x.
Its two ends avoid the two outer contacts. If the ends coincide,
the walk gives a spanning path missing just that common vertex.
-/

@[expose] public section
namespace WOW199
open SimpleGraph Finset
open scoped Classical

variable {α : Type*} {G : SimpleGraph α} {x : α} {A B C : List α}

/-- Four distinct neighbors. Each pair can have either internal
adjacency, and all four edges across the pairs are absent. -/
def AnticompletePairs (G : SimpleGraph α) (x : α) : Prop :=
  ∃ a b c d, a ≠ c ∧ b ≠ d ∧ a ≠ b ∧ a ≠ d ∧ c ≠ b ∧ c ≠ d ∧
    G.Adj x a ∧ G.Adj x b ∧ G.Adj x c ∧ G.Adj x d ∧
    ¬G.Adj a b ∧ ¬G.Adj a d ∧ ¬G.Adj c b ∧ ¬G.Adj c d

namespace WalkContacts

private lemma first {L : List α} (h : x ∈ L) :
    ∃ A B, L = A ++ x :: B ∧ x ∉ A := by
  induction L with
  | nil => simp at h
  | cons a L ih =>
    by_cases he : x = a
    · exact ⟨[],L,by simp [he],by simp⟩
    obtain ⟨M,N,rfl,hn⟩ := ih ((List.mem_cons.mp h).resolve_left he)
    exact ⟨a :: M,N,rfl,by simp [he,hn]⟩

private lemma rev {L : List α} (h : L.IsChain G.Adj) : L.reverse.IsChain G.Adj :=
  List.isChain_reverse.mpr (h.imp fun _ _ e => e.symm)

private lemma adj (h : (x :: A).IsChain G.Adj) (ha : A ≠ []) : G.Adj x (A.head ha) := by
  obtain ⟨a,L,rfl⟩ := List.exists_cons_of_ne_nil ha
  exact h.rel

variable [DecidableEq α]

private def Minimal (G : SimpleGraph α) (x : α) (n : ℕ) : Prop :=
  ∀ L : List α, L.IsChain G.Adj → x ∈ L → (∀ v, v ≠ x → L.count v = 1) → n ≤ L.length

private lemma shortest (h : HasSpanningWalkAt G x) (hn : ¬HasHamiltonianPath G) :
    ∃ L : List α, L.IsChain G.Adj ∧ (∀ v, v ≠ x → L.count v = 1) ∧
      2 ≤ L.count x ∧ Minimal G x L.length := by
  let P := fun n => ∃ L : List α, L.IsChain G.Adj ∧ x ∈ L ∧
    (∀ v, v ≠ x → L.count v = 1) ∧ L.length = n
  obtain ⟨W,hw,ha,hc⟩ := h
  have hp : ∃ n, P n := ⟨_,W,hw,ha _,hc,rfl⟩
  obtain ⟨L,hl,hx,he,he'⟩ := Nat.find_spec hp
  refine ⟨L,hl,he,?_,fun M hm hxm hcnt =>
    he'.trans_le (Nat.find_min' hp ⟨M,hm,hxm,hcnt,rfl⟩)⟩
  by_contra! ht
  let : Nonempty α := ⟨x⟩
  apply hn (hasHamiltonianPath_of_chain L _ hl _)
  · exact List.nodup_iff_count_le_one.mpr fun v => by
      by_cases e : v = x
      · subst v; omega
      · exact (he v e).le
  · intro v
    by_cases e : v = x
    · exact e.symm ▸ hx
    · exact List.count_pos_iff.mp (by rw [he v e]; omega)

/-- The middle list may contain x. The two outer lists never do. -/
private structure Segments (G : SimpleGraph α) (x : α) (A B C : List α) : Prop where
  ea : A ≠ []
  eb : B ≠ []
  ec : C ≠ []
  left : x ∉ A
  right : x ∉ C
  ca : (x :: A).IsChain G.Adj
  cb : (x :: B).IsChain G.Adj
  cr : (x :: B.reverse).IsChain G.Adj
  cc : (x :: C).IsChain G.Adj
  count : ∀ v, v ≠ x → A.count v + B.count v + C.count v = 1
  opt : Minimal G x (A.length + B.length + C.length + 2)

private lemma split_walk (h : HasSpanningWalkAt G x) (hn : ¬HasHamiltonianPath G) :
    ∃ A B C, Segments G x A B C := by
  obtain ⟨W,hw,he,hl,ho⟩ := shortest h hn
  obtain ⟨L,N,rfl,hL⟩ := first (List.count_pos_iff.mp (show 0 < W.count x by omega))
  have hx : x ∈ N.reverse := by
    rw [List.count_append,List.count_cons_self,List.count_eq_zero_of_not_mem hL] at hl
    exact List.mem_reverse.mpr (List.count_pos_iff.mp (by omega))
  obtain ⟨R,M,hN,hR⟩ := first hx
  have : N = M.reverse ++ x :: R.reverse := by simpa using congrArg List.reverse hN
  subst N
  have h1 : ((L ++ [x]) ++ (M.reverse ++ x :: R.reverse)).IsChain G.Adj := by simpa using hw
  have h2 : (x :: (M.reverse ++ x :: R.reverse)).IsChain G.Adj := hw.right_of_append
  have h3 : ((M.reverse ++ [x]) ++ R.reverse).IsChain G.Adj := by simpa using h2.of_cons
  refine ⟨L.reverse,M.reverse,R.reverse,?_,?_,?_,by simpa,by simpa,?_,h2.left_of_append,
    ?_,h2.of_cons.right_of_append,?_,?_⟩
  · intro e
    have : L = [] := by simpa using e
    subst L
    have hh := ho _ h2.of_cons (by simp) (fun v hv => by
      simpa [List.count_cons_of_ne hv.symm] using he v hv)
    simp at hh
  · intro e
    rw [e] at h2
    exact h2.rel.ne rfl
  · intro e
    rw [e] at hw he ho
    have hc : ((L ++ x :: M.reverse) ++ [x]).IsChain G.Adj := by simpa using hw
    have hh := ho _ hc.left_of_append (by simp) (fun v hv => by
      simpa [List.count_cons_of_ne hv.symm] using he v hv)
    simp at hh
  · simpa using rev h1.left_of_append
  · simpa using rev h3.left_of_append
  · intro v hv
    simpa [List.count_cons_of_ne hv.symm,add_assoc] using he v hv
  · simp only [List.length_append,List.length_cons,List.length_reverse] at ho ⊢
    convert ho using 1
    omega

namespace Segments

private lemma flip (s : Segments G x A B C) : Segments G x C B A :=
  ⟨s.ec,s.eb,s.ea,s.right,s.left,s.cc,s.cb,s.cr,s.ca,fun v hv => by
    have := s.count v hv
    omega,by
    convert s.opt using 1
    omega⟩

private lemma turn (s : Segments G x A B C) : Segments G x A B.reverse C :=
  ⟨s.ea,by simpa using s.eb,s.ec,s.left,s.right,s.ca,s.cr,by simpa using s.cb,s.cc,
    fun v hv => by rw [List.count_reverse,s.count v hv],by simpa using s.opt⟩

private lemma avoid (s : Segments G x A B C) :
    ¬G.Adj (A.head s.ea) (B.head s.eb) := by
  intro e
  have h1 : (B ++ x :: C).IsChain G.Adj := by
    apply MinimumCut.append_chain s.cb.of_cons s.cc
    intro _ _
    have h := adj s.cr (by simpa using s.eb)
    rw [List.head_reverse] at h
    exact h.symm
  have h2 : (A.reverse ++ (B ++ x :: C)).IsChain G.Adj := by
    apply MinimumCut.append_chain (rev s.ca.of_cons) h1
    intro _ _
    rw [List.getLast_reverse,List.head_append_of_ne_nil s.eb]
    exact e
  have h := s.opt _ h2 (by simp) fun v hv => by
    simpa [List.count_cons_of_ne hv.symm,add_assoc] using s.count v hv
  simp at h
  omega

private lemma different (s : Segments G x A B C) (ha : A.head s.ea ∈ B ∨ A.head s.ea ∈ C) :
    False := by
  have ea := List.count_pos_iff.mpr (List.head_mem s.ea)
  have := s.count _ (adj s.ca s.ea).ne.symm
  rcases ha with h|h <;> have := List.count_pos_iff.mpr h <;> omega

private lemma distinct (s : Segments G x A B C) (h : ¬∃ b, B = [b]) :
    B.head s.eb ≠ B.getLast s.eb := by
  obtain ⟨b,L,he⟩ := List.exists_cons_of_ne_nil s.eb
  have ht : L ≠ [] := fun e => h ⟨b,by rw [he,e]⟩
  have hx : b ≠ x := by simpa [he] using (adj s.cb s.eb).ne.symm
  have hb := s.count b hx
  rw [he,List.count_cons_self] at hb
  intro e
  simp only [he,List.head_cons,List.getLast_cons ht] at e
  have hl : b ∈ L := e ▸ List.getLast_mem ht
  have := List.count_pos_iff.mpr hl
  omega

private lemma pairs (s : Segments G x A B C) (h : ¬∃ b, B = [b]) :
    AnticompletePairs G x := by
  have d := adj s.cr (by simpa using s.eb)
  have h1 := s.turn.avoid
  have h2 := s.flip.turn.avoid
  rw [List.head_reverse] at d h1 h2
  exact ⟨A.head s.ea,B.head s.eb,C.head s.ec,B.getLast s.eb,
    fun e => s.different (.inr (e.symm ▸ List.head_mem _)),
    s.distinct h,fun e => s.different (.inl (e.symm ▸ List.head_mem _)),
    fun e => s.different (.inl (e.symm ▸ List.getLast_mem _)),
    fun e => s.flip.different (.inl (e.symm ▸ List.head_mem _)),
    fun e => s.flip.different (.inl (e.symm ▸ List.getLast_mem _)),
    adj s.ca s.ea,adj s.cb s.eb,adj s.cc s.ec,d,s.avoid,h1,s.flip.avoid,h2⟩

private lemma singleton {b : α} (s : Segments G x A [b] C) :
    TraceableWithout G b := by
  apply ThreeArms.singleton_middle (G := G) (x := x) (A := A) (C := C)
  refine ⟨s.ea,s.eb,s.ec,s.ca,s.cb,s.cc,fun y => ?_⟩
  by_cases e : y = x
  · subst y
    have : b ≠ x := (adj s.cb s.eb).ne.symm
    simp [List.count_eq_zero_of_not_mem s.left,List.count_eq_zero_of_not_mem s.right,this]
  · rw [s.count y e,List.count_cons_of_ne (Ne.symm e),List.count_nil]

end Segments

end WalkContacts

/-- Each nonsimplicial neighborhood in a locally completed extremal graph
either contains a neighbor whose deletion leaves a spanning path or
has a four-cycle in its complement. -/
theorem HasSpanningWalkAt.contacts [DecidableEq α]
    (h : HasSpanningWalkAt G x) (hn : ¬HasHamiltonianPath G) :
    (∃ b, G.Adj x b ∧ TraceableWithout G b) ∨ AnticompletePairs G x := by
  obtain ⟨A,B,C,s⟩ := WalkContacts.split_walk h hn
  by_cases he : ∃ b, B = [b]
  · obtain ⟨b,rfl⟩ := he
    exact .inl ⟨b,s.cb.rel,s.singleton⟩
  exact .inr (s.pairs he)

end WOW199
