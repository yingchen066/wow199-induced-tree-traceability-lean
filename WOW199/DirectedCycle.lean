/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.Defs

/-!
# Insertion into a longest directed cycle

A minimum outdegree gives a lower bound on the length of a longest
cycle. Each outside vertex sees at most one of the two possible arcs
needed to insert it at a given position.
-/

@[expose] public section

namespace WOW199.Directed
open Finset
open scoped Classical

variable {X : Type*} [DecidableEq X] {R : X → X → Prop} {A : Finset X}

def CycleOn (R : X → X → Prop) (A : Finset X) : Prop :=
  ∃ (x : X) (L : List X), (x :: L).Nodup ∧ (x :: L).toFinset = A ∧
    (x :: L ++ [x]).IsChain R

omit [DecidableEq X] in
private lemma split_first (p : X → Prop) {L : List X} (h : ∃ x ∈ L, p x) :
    ∃ (U : List X) (x : X) (V : List X), L = U ++ x :: V ∧ p x ∧ ∀ y ∈ U, ¬p y := by
  induction L with
  | nil => simp at h
  | cons a L ih =>
    by_cases ha : p a
    · exact ⟨[],a,L,rfl,ha,by simp⟩
    obtain ⟨U,x,V,he,hx,hu⟩ := ih (by
      obtain ⟨x,hx,hp⟩ := h
      exact ⟨x,(List.mem_cons.mp hx).resolve_left (by rintro rfl; contradiction),hp⟩)
    refine ⟨a :: U,x,V,by simp [he],hx,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact ha
    · exact hu y hy

/-- Start reading a directed cycle at any of its vertices. -/
lemma CycleOn.rotate (hc : CycleOn R A) {x : X} (hx : x ∈ A) :
    ∃ L : List X, (x :: L).Nodup ∧ (x :: L).toFinset = A ∧
      (x :: L ++ [x]).IsChain R := by
  obtain ⟨a,L,hn,rfl,h⟩ := hc
  rcases List.mem_cons.mp (List.mem_toFinset.mp hx) with rfl|hxl
  · exact ⟨L,hn,rfl,h⟩
  obtain ⟨U,V,rfl⟩ := List.append_of_mem hxl
  rw [List.cons_append,List.append_assoc,List.cons_append] at h
  obtain ⟨h₁,h₂⟩ := List.isChain_cons_split.mp h
  have hp := List.perm_append_comm (l₁ := a :: U) (l₂ := x :: V)
  refine ⟨V ++ a :: U,hp.nodup_iff.mp hn,?_,?_⟩
  · ext y
    exact List.mem_toFinset.trans (hp.mem_iff.symm.trans List.mem_toFinset.symm)
  rw [List.cons_append,List.append_assoc,List.cons_append]
  exact List.isChain_cons_split.mpr ⟨h₂,h₁⟩

variable [Fintype X]

private lemma long_cycle [Nonempty X] {k : ℕ} (hk : 2 ≤ k)
    (hloop : ∀ x, ¬R x x) (hout : ∀ x, k ≤ (univ.filter (R x)).card + 1) :
    ∃ A : Finset X, CycleOn R A ∧ k ≤ A.card := by
  let F := (univ : Finset (Finset X)).filter fun B =>
    ∃ (L : List X) (x : X), (L ++ [x]).Nodup ∧ (L ++ [x]).IsChain R ∧ (L ++ [x]).toFinset = B
  obtain ⟨a⟩ := ‹Nonempty X›
  obtain ⟨B,hB,hm⟩ := exists_max_image F card
    ⟨{a},mem_filter.mpr ⟨mem_univ _,[],a,by simp⟩⟩
  obtain ⟨L,x,hn,hc,rfl⟩ := (mem_filter.mp hB).2
  let N := univ.filter (R x)
  have hsub : ∀ y ∈ N, y ∈ L := by
    intro y hy
    have ha := (mem_filter.mp hy).2
    by_contra h
    have hy' : y ≠ x := by rintro rfl; exact hloop _ ha
    have hnd : ((L ++ [x]) ++ [y]).Nodup := by
      apply List.nodup_append.mpr
      refine ⟨hn,by simp,?_⟩
      intro u hu v hv
      rw [List.mem_singleton.mp hv]
      rintro rfl
      simp [h,hy'] at hu
    have hch : ((L ++ [x]) ++ [y]).IsChain R :=
      List.isChain_append.mpr ⟨hc,by simp,by simpa using ha⟩
    have hh := hm _ (mem_filter.mpr ⟨mem_univ _,L ++ [x],y,hnd,hch,rfl⟩)
    rw [List.toFinset_card_of_nodup hnd,List.toFinset_card_of_nodup hn] at hh
    simp at hh
  have hsize : k ≤ N.card + 1 := hout x
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < N.card by omega)
  obtain ⟨U,w,V,rfl,hw,hu⟩ := split_first (· ∈ N) ⟨y,hsub y hy,hy⟩
  have hle : N ⊆ (w :: V).toFinset := by
    intro v hv
    exact List.mem_toFinset.mpr ((List.mem_append.mp (hsub v hv)).resolve_left (fun h => hu v h hv))
  rw [List.append_assoc] at hn hc
  have hnd := (List.nodup_append.mp hn).2.1
  have hch := (List.isChain_append.mp hc).2.1
  refine ⟨(x :: w :: V).toFinset,⟨x,w :: V,List.nodup_append_comm.mp hnd,rfl,?_⟩,?_⟩
  · exact List.isChain_cons_cons.mpr ⟨(mem_filter.mp hw).2,hch⟩
  · have hh := card_le_card hle
    rw [List.toFinset_card_of_nodup (List.nodup_append.mp hnd).1] at hh
    rw [List.toFinset_card_of_nodup (show (x :: w :: V).Nodup from List.nodup_append_comm.mp hnd),List.length_cons]
    omega


omit [DecidableEq X] [Fintype X] in
private lemma no_insertion {v x a : X} {L : List X}
    (hc : (x :: L ++ [a]).IsChain R)
    (hno : ∀ L' : List X, L'.Perm (v :: L) → ¬(x :: L' ++ [a]).IsChain R) :
    (x :: L ++ [a]).IsChain (fun b c => ¬(R b v ∧ R v c)) := by
  induction L generalizing x with
  | nil =>
    have h := hno [v] (List.Perm.refl _)
    simpa using h
  | cons y L ih =>
    obtain ⟨hxy,hrest⟩ := List.isChain_cons_cons.mp hc
    refine List.isChain_cons_cons.mpr ⟨fun h => hno (v :: y :: L) (List.Perm.refl _)
      (List.isChain_cons_cons.mpr ⟨h.1,List.isChain_cons_cons.mpr ⟨h.2,hrest⟩⟩),?_⟩
    apply ih hrest
    intro W hw h
    exact hno (y :: W) ((hw.cons y).trans (List.Perm.swap _ _ _))
      (List.isChain_cons_cons.mpr ⟨hxy,h⟩)

omit [DecidableEq X] [Fintype X] in
private lemma filter_count {p q : X → Bool} {U V : List X}
    (h : List.Forall₂ (fun b c => ¬(p b = true ∧ q c = true)) U V) :
    (U.filter p).length + (V.filter q).length ≤ U.length := by
  induction h with
  | nil => simp
  | @cons b c _ _ h _ ih =>
    cases hb : p b <;> cases hc : q c <;> simp [hb,hc] at h ⊢ <;> omega

omit [Fintype X] in
private lemma insertion_bound (hc : CycleOn R A) {v : X} (hv : v ∉ A)
    (hno : ¬CycleOn R (insert v A)) :
    (A.filter (R · v)).card + (A.filter (R v)).card ≤ A.card := by
  obtain ⟨x,L,hn,rfl,h⟩ := hc
  have hh := no_insertion (v := v) h (by
    intro U hu hch
    apply hno
    have hp : (x :: U).Perm (v :: x :: L) := (hu.cons x).trans (List.Perm.swap _ _ _)
    refine ⟨x,U,hp.nodup_iff.mpr (List.nodup_cons.mpr ⟨by simpa using hv,hn⟩),?_,hch⟩
    rw [← List.toFinset_cons]
    ext y
    exact List.mem_toFinset.trans (hp.mem_iff.trans List.mem_toFinset.symm))
  let p := fun b => decide (R b v)
  let q := fun c => decide (R v c)
  have h' : (x :: L ++ [x]).IsChain (fun b c => ¬(p b = true ∧ q c = true)) := by
    simpa only [p,q,decide_eq_true_eq] using hh
  have hb := filter_count (List.isChain_cons_append_singleton_iff_forall₂.mp h')
  have hnd : (L ++ [x]).Nodup := List.nodup_append_comm.mpr hn
  rw [← List.toFinset_card_of_nodup (hn.filter p),
    ← List.toFinset_card_of_nodup (hnd.filter q),← List.toFinset_card_of_nodup hn] at hb
  have he : (L ++ [x]).toFinset = (x :: L).toFinset := by
    ext y
    simp
  simpa only [List.toFinset_filter,he,p,q,decide_eq_true_eq] using hb

/-- A longest cycle and the insertion inequalities for every outside vertex. -/
theorem longest_cycle [Nonempty X] {k : ℕ} (hk : 2 ≤ k)
    (hloop : ∀ x, ¬R x x) (hout : ∀ x, k ≤ (univ.filter (R x)).card + 1) :
    ∃ A : Finset X, CycleOn R A ∧ k ≤ A.card ∧
      ∀ v ∉ A, (A.filter (R · v)).card + (A.filter (R v)).card ≤ A.card := by
  obtain ⟨B,hB,hkB⟩ := long_cycle hk hloop hout
  let F := (univ : Finset (Finset X)).filter (CycleOn R)
  have hbf : B ∈ F := mem_filter.mpr ⟨mem_univ _,hB⟩
  obtain ⟨A,hA,hm⟩ := exists_max_image F card ⟨B,hbf⟩
  have hc := (mem_filter.mp hA).2
  refine ⟨A,hc,hkB.trans (hm B hbf),fun v hv => insertion_bound hc hv ?_⟩
  intro he
  have hh := hm _ (mem_filter.mpr ⟨mem_univ _,he⟩)
  rw [card_insert_of_notMem hv] at hh
  omega

end WOW199.Directed
