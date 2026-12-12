/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.RepeatWalk
public import WOW199.UniversalPlotkinAndBlowup

/-!
# Visit counts and clique blow-ups

Staying at a vertex is allowed in a weighted walk, so the number of
visits can be increased freely once a vertex has been reached.
-/

@[expose] public section
namespace WOW199
open SimpleGraph Finset
open scoped Classical

variable {α : Type*} [DecidableEq α] {G : SimpleGraph α} {w : α → ℕ}

def VisitWeights (G : SimpleGraph α) (w : α → ℕ) : Prop :=
  ∃ L : List α, L.IsChain (fun a b => a = b ∨ G.Adj a b) ∧ ∀ v, L.count v = w v

namespace VisitWeights

omit [DecidableEq α] in
/-- A permutation of labels can be lifted without any injectivity assumption. -/
private lemma lift_perm {β : Type*} (f : β → α) (L : List α) (M : List β)
    (hp : L.Perm (M.map f)) : ∃ P : List β, P.Perm M ∧ P.map f = L := by
  induction L generalizing M with
  | nil =>
    have h := hp.length_eq
    simp only [List.length_nil,List.length_map] at h
    exact ⟨[],by rw [List.length_eq_zero_iff.mp h.symm],rfl⟩
  | cons a L ih =>
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (hp.mem_iff.mp List.mem_cons_self)
    have h := List.perm_cons_erase hb
    obtain ⟨P,he,hq⟩ := ih (M.erase b) (hp.trans (h.map f)).cons_inv
    exact ⟨b :: P,(he.cons b).trans h.symm,by rw [List.map_cons,hq]⟩

omit [DecidableEq α] in
private lemma strict_of_nodup {L : List α} (hn : L.Nodup)
    (hc : L.IsChain (fun a b => a = b ∨ G.Adj a b)) : L.IsChain G.Adj := by
  have hd := (List.nodup_iff_pairwise_ne.mp hn).isChain
  exact List.isChain_iff_getElem.mpr fun i hi =>
    (List.isChain_iff_getElem.mp hc i hi).resolve_left (List.isChain_iff_getElem.mp hd i hi)

theorem unit_iff [Nonempty α] :
    VisitWeights G (fun _ => 1) ↔ HasHamiltonianPath G := by
  constructor
  · rintro ⟨L,hc,hn⟩
    have hd := List.nodup_iff_count_le_one.mpr (fun y => (hn y).le)
    exact hasHamiltonianPath_of_chain L hd (strict_of_nodup hd hc)
      (fun y => List.count_pos_iff.mp (by rw [hn]; exact Nat.zero_lt_one))
  · rintro ⟨_,_,p,hp⟩
    exact ⟨p.support,p.isChain_adj_support.imp (fun _ _ e => .inr e),fun v => hp v⟩

variable [Fintype α]

private lemma project_count (w : α → ℕ) (L : List (Σ v, Fin (w v)))
    (hn : L.Nodup) (hm : ∀ a, a ∈ L) (x : α) :
    (L.map Sigma.fst).count x = w x := by
  rw [List.count_eq_countP,List.countP_map,List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (hn.filter _),List.toFinset_filter,
    show L.toFinset = univ by ext; simp [hm],card_filter,Fintype.sum_sigma]
  simp

theorem blowup_iff [Nonempty α] (hw : ∀ v, 1 ≤ w v) :
    VisitWeights G w ↔ HasHamiltonianPath (cliqueBlowup G w) := by
  let β := Σ v, Fin (w v)
  constructor
  · rintro ⟨L,hc,hn⟩
    have h : L.Perm (univ.toList.map (@Sigma.fst α (fun v => Fin (w v)))) :=
      List.perm_iff_count.mpr fun v => (hn v).trans
        (project_count w _ (nodup_toList _) (by simp) v).symm
    obtain ⟨P,hp,rfl⟩ := lift_perm _ _ _ h
    have hd := hp.nodup_iff.mpr (nodup_toList _)
    let : Nonempty β := ⟨⟨Classical.arbitrary α,⟨0,hw _⟩⟩⟩
    refine hasHamiltonianPath_of_chain P hd ?_ (fun v => hp.mem_iff.mpr (by simp))
    have hne := (List.nodup_iff_pairwise_ne.mp hd).isChain
    exact List.isChain_iff_getElem.mpr fun i hi =>
      ⟨List.isChain_iff_getElem.mp hne i hi,
       List.isChain_iff_getElem.mp ((List.isChain_map _).mp hc) i hi⟩
  · rintro ⟨_,_,p,hp⟩
    refine ⟨p.support.map Sigma.fst,(List.isChain_map _).mpr ?_,
      project_count _ _ hp.isPath.support_nodup (fun a => hp.mem_support a)⟩
    exact p.isChain_adj_support.imp fun _ _ e => e.2


omit [Fintype α] in
private lemma remove_stays (a : α) (L : List α)
    (hc : (a :: L).IsChain (fun a b => a = b ∨ G.Adj a b)) :
    ∃ Q : List α, (a :: Q).IsChain G.Adj ∧
      (∀ y, y ∈ a :: L → y ∈ a :: Q) ∧ ∀ y, (a :: Q).count y ≤ (a :: L).count y := by
  induction L generalizing a with
  | nil => exact ⟨[],by simp,fun _ h => h,fun _ => le_rfl⟩
  | cons b L ih =>
    obtain ⟨Q,hq,hm,hn⟩ := ih b hc.of_cons
    rcases hc.rel with rfl|e
    · refine ⟨Q,hq,fun y hy => hm y (by simpa using hy),fun y => ?_⟩
      refine (hn y).trans ?_
      rw [List.count_cons (l := _ :: L)]
      omega
    · refine ⟨b :: Q,.cons_cons e hq,
        fun y hy => List.mem_cons.mpr ((List.mem_cons.mp hy).imp_right (hm y)),fun y => ?_⟩
      exact (List.count_cons (b := a)).trans_le (by
        rw [List.count_cons (b := a) (l := b :: L)]
        exact Nat.add_le_add_right (hn y) _)

omit [Fintype α] in
/-- Removing consecutive duplicate entries cannot eliminate the one
extra occurrence in a nontraceable graph. -/
theorem strict_double (z : α) (hno : ¬HasHamiltonianPath G)
    {P : List α} (hc' : P.IsChain (fun a b => a = b ∨ G.Adj a b))
    (hm : ∀ v, v ∈ P) (hn' : ∀ v, P.count v = if z = v then 2 else 1) :
    ∃ Q : List α, Q.IsChain G.Adj ∧ ∀ v, Q.count v = if z = v then 2 else 1 := by
  obtain ⟨a,Q,rfl⟩ := List.exists_cons_of_ne_nil (show P ≠ [] from fun h => by
    have := hm z
    simp [h] at this)
  obtain ⟨R,hcR,hmR,hnR⟩ := remove_stays _ _ hc'
  have ha (y) : y ∈ a :: R := hmR y (hm y)
  have h1 (y) (h : z ≠ y) : (a :: R).count y = 1 := by
    have hi := (hnR y).trans_eq (hn' y)
    rw [ite_eq_right h] at hi
    exact Nat.le_antisymm hi (List.count_pos_iff.mpr (ha y))
  refine ⟨a :: R,hcR,fun v => ?_⟩
  by_cases hv : z = v
  · subst v
    simp only [↓reduceIte]
    have hi := (hnR z).trans_eq (hn' z)
    simp only [↓reduceIte] at hi
    by_contra h
    let : Nonempty α := ⟨z⟩
    refine hno (hasHamiltonianPath_of_chain (a :: R) (List.nodup_iff_count_le_one.mpr ?_) hcR ha)
    intro y
    by_cases hy : z = y
    · subst y; omega
    · exact (h1 y hy).le
  · rw [ite_eq_right hv]
    exact h1 v hv


/-- One extra visit in the projected walk gives one repeated vertex in
the blow-up. It may be prescribed to be any member of the relevant clique. -/
theorem extra_visit (z : Σ v, Fin (w v)) (hno : ¬HasHamiltonianPath (cliqueBlowup G w))
    (h : VisitWeights G (fun y => w y + if z.1 = y then 1 else 0)) :
    ∃ P : List (Σ v, Fin (w v)), P.IsChain (cliqueBlowup G w).Adj ∧
      ∀ v, P.count v = if z = v then 2 else 1 := by
  obtain ⟨L,hc,hn⟩ := h
  have he : L.Perm ((z :: univ.toList).map Sigma.fst) := by
    apply List.perm_iff_count.mpr
    intro v
    rw [hn,List.map_cons,List.count_cons,project_count w _ (nodup_toList _) (by simp)]
    simp
  obtain ⟨P,hp,rfl⟩ := lift_perm _ _ _ he
  have hm (v) : v ∈ P := hp.mem_iff.mpr (by simp)
  have hc' : P.IsChain (fun a b => a = b ∨ (cliqueBlowup G w).Adj a b) :=
    ((List.isChain_map _).mp hc).imp fun a b e => or_iff_not_imp_left.mpr (fun h => ⟨h,e⟩)
  have hn' (v) : P.count v = if z = v then 2 else 1 := by
    rw [hp.count_eq,List.count_cons,List.Nodup.count (nodup_toList _)]
    by_cases h : z = v <;> simp [h]
  exact strict_double z hno hc' hm hn'

omit [Fintype α] in
theorem increment (h : VisitWeights G w) {x : α} (hx : 1 ≤ w x) :
    VisitWeights G (fun y => w y + if x = y then 1 else 0) := by
  obtain ⟨L,hc,hn⟩ := h
  obtain ⟨A,B,rfl⟩ := List.append_of_mem (List.count_pos_iff.mp (hx.trans_eq (hn x).symm))
  refine ⟨A ++ x :: x :: B,?_,fun y => ?_⟩
  · obtain ⟨ha,hb,hq⟩ := List.isChain_append.mp hc
    exact List.isChain_append.mpr ⟨ha,.cons_cons (.inl rfl) hb,hq⟩
  · dsimp only
    rw [← hn,List.count_append,List.count_append,List.count_cons (l := x :: B)]
    simp [Nat.add_assoc]

theorem mono {w u : α → ℕ} (h : VisitWeights G w) (hw : ∀ v, 1 ≤ w v) (hle : w ≤ u) :
    VisitWeights G u := by
  by_cases he : ∀ x, w x = u x
  · exact funext he ▸ h
  push Not at he
  obtain ⟨x,hx⟩ := he
  let w' := fun y => w y + if x = y then 1 else 0
  have hu : w' ≤ u := by
    intro y
    have := hle y
    by_cases hy : x = y
    · subst y
      simp only [w',↓reduceIte]
      exact lt_of_le_of_ne this hx
    · simpa [w',hy] using this
  have hg (y) : w y ≤ w' y := Nat.le_add_right _ _
  exact (h.increment (hw x)).mono (fun y => (hw y).trans (hg y)) hu
termination_by ∑ y, (u y - w y)
decreasing_by
  apply Finset.sum_lt_sum
  · intro y _
    exact Nat.sub_le_sub_left (hg y) _
  · refine ⟨x,mem_univ _,?_⟩
    have ht : w x < u x := lt_of_le_of_ne (hle x) hx
    simp only [↓reduceIte]
    exact Nat.sub_lt_sub_left ht (Nat.lt_succ_self _)

end VisitWeights
end WOW199
