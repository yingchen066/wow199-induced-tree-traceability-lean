/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.EdgeForest

/-!
# Keeping the simplicial vertices during clique expansion

A spanning path missing a simplicial vertex can be expanded when the
vertex has a unique copy. Projection is injective on all such copies.
-/

@[expose] public section
namespace WOW199.EdgeCopies
open SimpleGraph Finset
open scoped Classical

variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
    {w : α → ℕ} {x : Σ v, Fin (w v)}

private lemma expand (hw : ∀ v, 1 ≤ w v) {L : List α}
    (hd : L.Nodup) (hc : L.IsChain G.Adj) :
    ∃ P : List (Σ v, Fin (w v)), P.Nodup ∧ P.IsChain (cliqueBlowup G w).Adj ∧
      (∀ v, v ∈ P ↔ v.1 ∈ L) := by
  let f (v : α) := (⟨v,⟨0,hw v⟩⟩ : Σ a, Fin (w a))
  have hf (v : α) : (f v).1 = v := rfl
  let F (v : α) := f v :: univ.toList.filter (fun a : Σ v, Fin (w v) =>
    decide (a.1 = v ∧ a ≠ f v))
  have mem (u : α) (v : Σ a, Fin (w a)) : v ∈ F u ↔ v.1 = u := by
    simp only [F,List.mem_cons,List.mem_filter,mem_toList,mem_univ,true_and,decide_eq_true_eq]
    by_cases h : v = f u
    · simp [h,hf]
    · simp [h]
  have dn (v) : (F v).Nodup := List.nodup_cons.mpr
    ⟨by simp,(nodup_toList _).filter _⟩
  have ch (v) : (F v).IsChain (cliqueBlowup G w).Adj := by
    apply List.isChain_iff_getElem.mpr
    intro i hi
    have h1 : i < (F v).length := by omega
    exact ⟨fun h => Nat.ne_of_lt (Nat.lt_succ_self _) ((dn v).getElem_inj_iff.mp h),
      .inl (((mem v _).mp (List.getElem_mem h1)).trans ((mem v _).mp (List.getElem_mem hi)).symm)⟩
  have chain : ∀ M : List α, M.IsChain G.Adj → (M.flatMap F).IsChain (cliqueBlowup G w).Adj := by
    intro M
    induction M with
    | nil => exact fun _ => .nil
    | cons u M ih =>
      intro h
      cases M with
      | nil => simpa using ch u
      | cons v L =>
        have e := h.rel
        have ht := ih h.of_cons
        rw [List.flatMap_cons]
        apply MinimumCut.append_chain (ch u) ht
        intro h1 h2
        have ha := (mem u _).mp (List.getLast_mem h1)
        have hb : ((List.flatMap F (v :: L)).head h2).1 = v := hf v
        have hn := e.ne
        exact ⟨fun he => hn (ha.symm.trans ((congrArg Sigma.fst he).trans hb)),.inr (by rwa [ha,hb])⟩
  refine ⟨L.flatMap F,?_,chain _ hc,fun v => ?_⟩
  · exact List.nodup_flatMap.mpr ⟨fun u _ => dn u,hd.imp fun ne a ha hb =>
      ne (((mem _ _).mp ha).symm.trans ((mem _ _).mp hb))⟩
  · simp [List.mem_flatMap,mem]

theorem deletion (hw : ∀ v, 1 ≤ w v) (hx : w x.1 = 1) (ho : TraceableWithout G x.1) :
    TraceableWithout (cliqueBlowup G w) x := by
  obtain ⟨L,hl,hc,hm⟩ := ho
  obtain ⟨P,hp,hq,he⟩ := expand hw hl hc
  refine ⟨P,hp,hq,fun v => ?_⟩
  rw [he,hm]
  constructor
  · exact fun h e => h (congrArg Sigma.fst e)
  · intro h e
    apply h
    obtain ⟨a,i⟩ := v
    obtain ⟨b,j⟩ := x
    change a = b at e
    subst b
    have hx' : w a = 1 := hx
    exact congrArg (fun k => (⟨a,k⟩ : Σ v, Fin (w v))) (Fin.ext (by omega))

omit [Fintype α] [DecidableEq α] in
theorem base_clique (hw : ∀ v, 1 ≤ w v)
    (hs : (cliqueBlowup G w).IsClique {a | (cliqueBlowup G w).Adj x a}) :
    G.IsClique {v | G.Adj x.1 v} := by
  let f := fun u => (⟨u,⟨0,hw u⟩⟩ : Σ v, Fin (w v))
  have he (u) (e : G.Adj x.1 u) : (cliqueBlowup G w).Adj x (f u) :=
    ⟨fun h => e.ne (congrArg Sigma.fst h),.inr e⟩
  intro u hu v hv ne
  have e : (cliqueBlowup G w).Adj (f u) (f v) :=
    hs (he u hu) (he v hv) (fun h => ne (congrArg Sigma.fst h))
  exact e.2.resolve_left ne

end WOW199.EdgeCopies

namespace WOW199
open SimpleGraph Finset
open scoped Classical

variable {α : Type*} [Fintype α] [DecidableEq α] {G H : SimpleGraph α}

noncomputable def simplicialSet (G : SimpleGraph α) : Finset α :=
  univ.filter fun x => G.IsClique {y | G.Adj x y}

omit [DecidableEq α] in
lemma mem_simplicialSet {x : α} : x ∈ simplicialSet G ↔ G.IsClique {y | G.Adj x y} :=
  mem_filter.trans (and_iff_right (mem_univ _))

omit [DecidableEq α] in
theorem simplicialSet_copies {w : α → ℕ} (hw : ∀ v, 1 ≤ w v)
    (hs : ∀ x, G.IsClique {y | G.Adj x y} → w x = 1) :
    (simplicialSet (cliqueBlowup G w)).card ≤ (simplicialSet G).card := by
  apply card_le_card_of_injOn Sigma.fst
  · exact fun x hx => mem_simplicialSet.mpr (EdgeCopies.base_clique hw (mem_simplicialSet.mp hx))
  rintro ⟨a,i⟩ ha ⟨b,j⟩ _ he
  change a = b at he
  subst b
  have h : w a = 1 := hs a (EdgeCopies.base_clique hw (mem_simplicialSet.mp ha))
  exact congrArg (fun k => (⟨a,k⟩ : Σ v, Fin (w v))) (Fin.ext (by omega))

/-- Completing a neighborhood in the smaller graph already gives a
spanning path. Hence no such neighborhood can become a clique. -/
theorem HasSpanningWalks.simplicial_subset (h : HasSpanningWalks G)
    (he : G ≤ H) (hn : ¬HasHamiltonianPath H) : simplicialSet H ⊆ simplicialSet G := by
  intro x hx
  apply mem_simplicialSet.mpr
  by_contra hno
  obtain ⟨_,_,p,hp⟩ := (localComplete_traceable_iff _ _).mpr (h x hno)
  let : Nonempty α := ⟨x⟩
  apply hn
  refine hasHamiltonianPath_of_chain p.support hp.isPath.support_nodup
    (p.isChain_adj_support.imp ?_) hp.mem_support
  intro a b e
  exact e.2.elim (fun f => he f)
    (fun f => mem_simplicialSet.mp hx (he f.1) (he f.2) e.ne)

end WOW199
