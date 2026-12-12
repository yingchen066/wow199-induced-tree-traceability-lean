/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.CycleSplice

/-!
# Path closure relative to an independent set

Keep I independent and take an edge-maximal nontraceable extension.
For each missing edge xy with x outside I, every neighbor of x in I
has a distinct successor outside I which is neither y nor adjacent to y.
The estimate also applies when y is outside I.
-/

@[expose] public section
namespace WOW199
open Finset SimpleGraph

namespace IndependentClosure
variable {α : Type*} {G : SimpleGraph α} {x y : α}

private lemma rev {L : List α} (h : L.IsChain G.Adj) : L.reverse.IsChain G.Adj :=
  List.isChain_reverse.mpr (h.imp fun _ _ h => h.symm)

/-- Find the unique new edge on a simple path, in either orientation. -/
private lemma gap {P : List α} (hn : P.Nodup)
    (hc : P.IsChain (G ⊔ edge x y).Adj) (hbad : ¬ P.IsChain G.Adj) :
    ∃ L R : List α, ∃ hl : L ≠ [], ∃ hr : R ≠ [],
      P = L ++ R ∧ L.IsChain G.Adj ∧ R.IsChain G.Adj ∧
      ((L.getLast hl = x ∧ R.head hr = y) ∨ (L.getLast hl = y ∧ R.head hr = x)) := by
  induction P with
  | nil => exact (hbad List.isChain_nil).elim
  | cons a t ih =>
    cases t with
    | nil => exact (hbad (List.isChain_singleton _)).elim
    | cons b t =>
      obtain ⟨hab,hc⟩ := List.isChain_cons_cons.mp hc
      obtain ⟨hna,hn⟩ := List.nodup_cons.mp hn
      by_cases he : G.Adj a b
      · obtain ⟨L,R,hl,hr,hp,hd,hf,h⟩ := ih hn hc
          (fun ht => hbad (List.isChain_cons_cons.mpr ⟨he,ht⟩))
        cases L with
        | nil => contradiction
        | cons c L =>
          obtain ⟨rfl,rfl⟩ := List.cons.inj hp
          exact ⟨_,R,List.cons_ne_nil a (b :: L),hr,rfl,List.isChain_cons_cons.mpr ⟨he,hd⟩,hf,h⟩
      · have hab' := ((edge_adj x y a b).mp ((sup_adj _ _ _ _).mp hab |>.resolve_left he)).1
        refine ⟨[a],b :: t,by simp,by simp,rfl,(List.isChain_singleton _),?_,hab'⟩
        apply List.isChain_iff_getElem.mpr
        intro i hi
        have ha := List.getElem_mem (l := b :: t) (show i < (b :: t).length by omega)
        have hb := List.getElem_mem (l := b :: t) hi
        rcases (sup_adj _ _ _ _).mp (hc.getElem i hi) with h | h
        · exact h
        · have hh := ((edge_adj _ _ _ _).mp h).1
          grind

variable [DecidableEq α] [Nonempty α]

lemma open_edge (hno : ¬ HasHamiltonianPath G)
    (hyes : HasHamiltonianPath (G ⊔ edge x y)) :
    ∃ L R : List α, ∃ hl : L ≠ [], ∃ hr : R ≠ [],
      L.getLast hl = x ∧ R.head hr = y ∧ L.IsChain G.Adj ∧ R.IsChain G.Adj ∧
      (L ++ R).Nodup ∧ (∀ v, v ∈ L ++ R) := by
  obtain ⟨_,_,p,hp⟩ := hyes
  have hn := hp.isPath.support_nodup
  have hm := hp.mem_support
  obtain ⟨L,R,hl,hr,hp',hc,hd,h⟩ := gap hn p.isChain_adj_support
    (fun h => hno (hasHamiltonianPath_of_chain _ hn h hm))
  rw [hp'] at hn hm
  rcases h with h | h
  · exact ⟨L,R,hl,hr,h.1,h.2,hc,hd,hn,hm⟩
  · refine ⟨R.reverse,L.reverse,by simpa,by simpa,?_,?_,rev hd,rev hc,?_,?_⟩
    · rw [List.getLast_reverse,h.2]
    · rw [List.head_reverse,h.1]
    · rw [← List.reverse_append]
      exact List.nodup_reverse.mpr hn
    · intro v
      rw [← List.reverse_append,List.mem_reverse]
      exact hm v

omit [DecidableEq α] [Nonempty α] in
private lemma at_split {P : List α} {a b : α}
    (hs : ∃ U V : List α, P = U ++ a :: b :: V) :
    ∃ i : ℕ, ∃ h : i+1 < P.length, P[i] = a ∧ P[i+1] = b := by
  obtain ⟨U,V,rfl⟩ := hs
  exact ⟨U.length,by simp,by simp,by simp [List.getElem_append_right]⟩

omit [DecidableEq α] [Nonempty α] in
private lemma at_join {L R : List α} (h : (L ++ R).IsChain G.Adj)
    (hl : L ≠ []) (hr : R ≠ []) : G.Adj (L.getLast hl) (R.head hr) :=
  (List.isChain_append.mp h).2.2 _ (List.getLast?_eq_some_getLast hl)
    _ (List.head?_eq_some_head hr)

private lemma successor {L R : List α} (hl : L ≠ []) (hr : R ≠ [])
    (hx : L.getLast hl = x) (hy : R.head hr = y) (hc : L.IsChain G.Adj)
    (hd : R.IsChain G.Adj) (hn : (L ++ R).Nodup) (hm : ∀ v, v ∈ L ++ R)
    (hno : ¬ HasHamiltonianPath G) {a : α} (ha : G.Adj x a) :
    ∃ b, (∃ U V : List α, L ++ R = U ++ a :: b :: V) ∧
      G.Adj a b ∧ b ≠ y ∧ ¬ G.Adj y b := by
  have avoid (P : List α) (hp : P.Perm (L ++ R)) (hch : P.IsChain G.Adj) : False :=
    hno (hasHamiltonianPath_of_chain P (hp.nodup_iff.mpr hn) hch
      (fun v => hp.mem_iff.mpr (hm v)))
  rcases List.mem_append.mp (hm a) with h | h
  · obtain ⟨U,V,hs⟩ := List.append_of_mem h
    have hsplit : L = U ++ [a] ++ V := by simpa using hs
    clear hs
    subst L
    have hv : V ≠ [] := by
      rintro rfl
      simp at hx
      exact ha.ne hx.symm
    let b := V.head hv
    refine ⟨b,?_,?_,?_,?_⟩
    · refine ⟨U,V.tail ++ R,?_⟩
      unfold b
      cases V with
      | nil => contradiction
      | cons => simp
    · simpa [b] using at_join hc (by simp) hv
    · have hy' : y ∈ R := hy ▸ List.head_mem hr
      exact (List.nodup_append.mp hn).2.2 _ (List.mem_append_right _
        (List.head_mem hv)) _ hy'
    · intro hby
      apply avoid ((U ++ [a]) ++ V.reverse ++ R)
      · exact (((List.reverse_perm V).append_left (U ++ [a])).append_right R)
      obtain ⟨hU,hV,_⟩ := List.isChain_append.mp hc
      apply MinimumCut.append_chain (MinimumCut.append_chain hU (rev hV) ?_) hd
      · intro _ _
        rw [List.getLast_append_of_ne_nil _ (by simpa using hv),List.getLast_reverse,hy]
        exact hby.symm
      · intro _ _
        rw [List.getLast_append_of_ne_nil _ hv] at hx
        rw [List.getLast_append_singleton,List.head_reverse,hx]
        exact ha.symm
  · obtain ⟨U,V,hs⟩ := List.append_of_mem h
    have hsplit : R = U ++ [a] ++ V := by simpa using hs
    clear hs
    subst R
    obtain ⟨hU,hV,_⟩ := List.isChain_append.mp hd
    have imp (hg : ∀ hv : V ≠ [], G.Adj y (V.head hv)) : False := by
      apply avoid (L ++ ((U ++ [a]).reverse ++ V))
      · simpa using (((List.reverse_perm (U ++ [a])).append_right V).append_left L)
      apply MinimumCut.append_chain hc (MinimumCut.append_chain (rev hU) hV ?_)
      · intro _ _
        rw [hx,List.head_append_of_ne_nil (by simp),List.head_reverse,List.getLast_append_singleton]
        exact ha
      · intro _ hv
        rw [List.head_append_of_ne_nil (by simp)] at hy
        rw [List.getLast_reverse,hy]
        exact hg hv
    have hv : V ≠ [] := fun he => imp fun hv => (hv he).elim
    refine ⟨V.head hv,⟨L ++ U,V.tail,?_⟩,?_,?_,fun h => imp fun _ => h⟩
    · simp
    · simpa using at_join hd (by simp) hv
    · rw [List.head_append_of_ne_nil (by simp)] at hy
      have hnd := (List.nodup_append.mp hn).2.1
      have hnd' := hnd
      exact ((List.nodup_append.mp hnd').2.2 _ (hy ▸ List.head_mem (l := U ++ [a]) (by simp))
        _ (List.head_mem hv)).symm

variable [Fintype α]

/-- No successor can be the initial vertex of the first path, and
that vertex cannot be adjacent to the initial vertex of the second. -/
theorem split_sum (hno : ¬ HasHamiltonianPath G)
    {L R : List α} (hl : L ≠ []) (hr : R ≠ [])
    (hx : L.getLast hl = x) (hy : R.head hr = y) (hc : L.IsChain G.Adj)
    (hd : R.IsChain G.Adj) (hn : (L ++ R).Nodup) (hm : ∀ v, v ∈ L ++ R)
    (I S : Finset α) (hi : G.IsIndepSet (I : Set α)) (hcov : I ∪ S = univ) :
    open scoped Classical in
    (I.filter (G.Adj x)).card + (S.filter (G.Adj y)).card ≤
      ((S.erase y).erase (L.head hl)).card := by
  classical
  let z := L.head hl
  have hz : ¬G.Adj y z := by
    intro e
    apply hno
    refine hasHamiltonianPath_of_chain (L.reverse ++ R)
      ((List.Perm.append_right _ (List.reverse_perm L)).nodup_iff.mpr hn) ?_
      (fun v => by simpa only [List.mem_append,List.mem_reverse] using List.mem_append.mp (hm v))
    apply MinimumCut.append_chain (rev hc) hd
    intro _ _
    rw [List.getLast_reverse,hy]
    exact e.symm
  let C := (S.erase y).erase z
  let A := I.filter (G.Adj x)
  let B := S.filter (G.Adj y)
  have aux (a) (ha : a ∈ A) : ∃ b, (∃ U V : List α, L ++ R = U ++ a :: b :: V) ∧
      b ∈ C \ B := by
    obtain ⟨ha',h⟩ := mem_filter.mp ha
    obtain ⟨b,hb,hab,hne,hna⟩ := successor hl hr hx hy hc hd hn hm hno h
    have hbs : b ∈ S := (mem_union.mp (hcov.symm ▸ mem_univ b : b ∈ I ∪ S)).resolve_left
      fun hbi => hi ha' hbi hab.ne hab
    have hne' : b ≠ z := by
      intro e
      obtain ⟨i,hj,_,hjb⟩ := at_split hb
      have h0 : (L ++ R)[0]'(by omega) = z := by
        rw [← List.head_eq_getElem,List.head_append_of_ne_nil hl]
        simp [hl]
      have := hn.getElem_inj_iff.mp (hjb.trans (e.trans h0.symm))
      omega
    exact ⟨b,hb,mem_sdiff.mpr ⟨mem_erase.mpr ⟨hne',mem_erase.mpr ⟨hne,hbs⟩⟩,fun h => hna (mem_filter.mp h).2⟩⟩
  choose f hf hmem using aux
  have hsub : B ⊆ C := fun v hv =>
    mem_erase.mpr ⟨fun h => hz (h ▸ (mem_filter.mp hv).2),
      mem_erase.mpr ⟨(mem_filter.mp hv).2.ne.symm,(mem_filter.mp hv).1⟩⟩
  have hle : A.card ≤ (C \ B).card := by
    apply card_le_card_of_injOn (fun a => if ha : a ∈ A then f a ha else a)
    · intro a ha
      simpa only [mem_coe,dite_eq_left (show a ∈ A from ha)] using hmem a ha
    · intro a ha b hb heq
      change a ∈ A at ha
      change b ∈ A at hb
      simp only [dite_eq_left ha,dite_eq_left hb] at heq
      obtain ⟨i,hi,hia,hif⟩ := at_split (hf a ha)
      obtain ⟨j,hj,hjb,hjf⟩ := at_split (hf b hb)
      have hh := hn.getElem_inj_iff.mp (hif.trans (heq.trans hjf.symm))
      exact hia.symm.trans ((hn.getElem_inj_iff.mpr (by omega)).trans hjb)
  exact (Nat.add_le_add_right hle B.card).trans_eq (card_sdiff_add_card_eq_card hsub)

/-- Successors give a one-sided degree-sum bound for path closure. -/
theorem degree_sum (hno : ¬ HasHamiltonianPath G) (hyes : HasHamiltonianPath (G ⊔ edge x y))
    (I S : Finset α) (hi : G.IsIndepSet (I : Set α)) (hcov : I ∪ S = univ) :
    open scoped Classical in
    (I.filter (G.Adj x)).card + (S.filter (G.Adj y)).card ≤ (S.erase y).card := by
  classical
  obtain ⟨L,R,hl,hr,hx,hy,hc,hd,hn,hm⟩ := open_edge hno hyes
  exact (split_sum hno hl hr hx hy hc hd hn hm I S hi hcov).trans
    (card_le_card (erase_subset _ _))

omit [Nonempty α] in
/-- Every allowed missing edge in this extension creates a spanning path. -/
theorem maximal_edges (hno : ¬ HasHamiltonianPath G)
    (I : Finset α) (hi : G.IsIndepSet (I : Set α)) :
    ∃ D : SimpleGraph α, G ≤ D ∧ D.IsIndepSet (I : Set α) ∧ ¬ HasHamiltonianPath D ∧
      ∀ x ∉ I, ∀ y, x ≠ y → ¬ D.Adj x y → HasHamiltonianPath (D ⊔ edge x y) := by
  classical
  let U := {D : SimpleGraph α | G ≤ D ∧ D.IsIndepSet (I : Set α) ∧ ¬ HasHamiltonianPath D}
  obtain ⟨D,⟨hgd,hdi,hnd⟩,hmax⟩ := U.toFinite.exists_maximal ⟨G,le_rfl,hi,hno⟩
  refine ⟨D,hgd,hdi,hnd,fun x hx y hxy hn => ?_⟩
  by_contra h
  have hle : D ⊔ edge x y ≤ D := by
    refine hmax ⟨hgd.trans le_sup_left,?_,h⟩ le_sup_left
    intro u hu v hv huv hadj
    rcases (sup_adj _ _ _ _).mp hadj with he | he
    · exact hdi hu hv huv he
    rcases ((edge_adj _ _ _ _).mp he).1 with ⟨rfl,_⟩ | ⟨_,rfl⟩
    · exact hx hu
    · exact hx hv
  exact hn (hle ((sup_adj _ _ _ _).mpr (.inr ((edge_adj _ _ _ _).mpr ⟨.inl ⟨rfl,rfl⟩,hxy⟩))))

/-- Close all edges compatible with keeping the specified set independent,
stopping just before traceability. -/
theorem maximal_extension (hno : ¬ HasHamiltonianPath G)
    (I S : Finset α) (hi : G.IsIndepSet (I : Set α)) (hcov : I ∪ S = univ) :
    open scoped Classical in
    ∃ D : SimpleGraph α, G ≤ D ∧ D.IsIndepSet (I : Set α) ∧ ¬ HasHamiltonianPath D ∧
      ∀ x ∉ I, ∀ y, x ≠ y → ¬ D.Adj x y →
        (I.filter (D.Adj x)).card + (S.filter (D.Adj y)).card ≤ (S.erase y).card := by
  obtain ⟨D,hgd,hdi,hnd,h⟩ := maximal_edges hno I hi
  exact ⟨D,hgd,hdi,hnd,fun x hx y hxy hn =>
    degree_sum hnd (h x hx y hxy hn) I S hdi hcov⟩

end IndependentClosure
end WOW199
