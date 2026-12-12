/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.ContractionCut
public import WOW199.PathDuo

/-!
# Opening a Hamiltonian path of an edge contraction
-/

@[expose] public section
namespace WOW199
open SimpleGraph Finset

variable {α : Type*} {G : SimpleGraph α} {x y : α}

/-- The graph admits a path whose vertex set omits exactly x. -/
def TraceableWithout (G : SimpleGraph α) (x : α) : Prop :=
  ∃ L : List α, L.Nodup ∧ L.IsChain G.Adj ∧ ∀ v, v ∈ L ↔ v ≠ x

namespace Contract

variable {A B : List α}

private def step (G : SimpleGraph α) (x y a b : α) :=
  G.Adj a b ∨ (a = x ∧ G.Adj y b) ∨ (b = x ∧ G.Adj y a)

private lemma original (hc : A.IsChain (step G x y)) (hx : x ∉ A) : A.IsChain G.Adj := by
  apply List.isChain_iff_getElem.mpr
  intro i hi
  rcases List.isChain_iff_getElem.mp hc i hi with e|⟨e,_⟩|⟨e,_⟩
  · exact e
  · exact (hx (e ▸ List.getElem_mem _)).elim
  · exact (hx (e ▸ List.getElem_mem _)).elim

private lemma left (hc : (A ++ x :: B).IsChain (step G x y)) (hx : x ∉ A) :
    (∀ h, G.Adj (A.getLast h) x) ∨ (∀ h, G.Adj (A.getLast h) y) := by
  by_cases he : A = []
  · exact .inl fun h => (h he).elim
  have hh := (List.isChain_append.mp hc).2.2 _ (List.getLast?_eq_some_getLast he) x rfl
  rcases hh with e|⟨e,_⟩|⟨_,e⟩
  · exact .inl fun _ => e
  · exact (hx (e ▸ List.getLast_mem he)).elim
  · exact .inr fun _ => e.symm

private lemma right (hc : (x :: B).IsChain (step G x y)) (hx : x ∉ B) :
    (∀ h, G.Adj x (B.head h)) ∨ (∀ h, G.Adj y (B.head h)) := by
  cases B with
  | nil => exact .inl fun h => (h rfl).elim
  | cons b B =>
    rcases hc.rel with e|⟨_,e⟩|⟨e,_⟩
    · exact .inl fun _ => e
    · exact .inr fun _ => e
    · exact (hx (List.mem_cons.mpr (.inl e.symm))).elim

private lemma glue {D : List α} (hd : D ≠ []) (ha : A.IsChain G.Adj)
    (hb : B.IsChain G.Adj) (hc : D.IsChain G.Adj)
    (hl : ∀ h, G.Adj (A.getLast h) (D.head hd))
    (hr : ∀ h, G.Adj (D.getLast hd) (B.head h)) :
    ((A ++ D) ++ B).IsChain G.Adj := by
  apply MinimumCut.append_chain (MinimumCut.append_chain ha hc (fun h _ => hl h)) hb
  intro _ h
  rw [List.getLast_append_of_ne_nil _ hd]
  exact hr h

variable [DecidableEq α]

private lemma separate (ha : A.IsChain G.Adj) (hb : B.IsChain G.Adj)
    (hl : ∀ h, G.Adj (A.getLast h) x) (hr : ∀ h, G.Adj y (B.head h))
    (hn : ∀ v, A.count v + B.count v + [x].count v + [y].count v = 1) :
    PathDuo G (x :: A.reverse) (y :: B) := by
  have hleft := MinimumCut.append_chain ha (List.IsChain.singleton x) (fun h _ => hl h)
  have hright := MinimumCut.append_chain (List.IsChain.singleton y) hb (fun _ h => hr h)
  refine ⟨?_,hright,fun v => ?_⟩
  · simpa using List.isChain_reverse.mpr (hleft.imp fun _ _ e => e.symm)
  · have h := hn v
    simp only [List.count_cons,List.count_reverse,List.count_nil] at h ⊢
    omega

private lemma one (ha : A.IsChain G.Adj) (hb : B.IsChain G.Adj)
    (hl : ∀ h, G.Adj (A.getLast h) x) (hr : ∀ h, G.Adj x (B.head h))
    (hn : ∀ v, A.count v + B.count v + [x].count v + [y].count v = 1) :
    TraceableWithout G y := by
  have hc := glue (by simp : [x] ≠ []) ha hb (List.IsChain.singleton _) hl hr
  have h : PathDuo G (A ++ [x] ++ B) [y] := by
    refine ⟨hc,List.IsChain.singleton _,fun v => ?_⟩
    rw [List.count_append,List.count_append]
    have := hn v
    omega
  refine ⟨_,h.simple,h.first,fun v => ⟨fun hv h' => ?_,fun hv => ?_⟩⟩
  · subst v
    exact disjoint_left.mp h.disjoint (List.mem_toFinset.mpr hv) (by simp)
  · exact (h.mem v).resolve_right (fun h' => hv (List.mem_singleton.mp h'))

/-- Opening a contracted vertex either exposes both vertices at
the ends of separate paths or omits one vertex. -/
theorem cut_path (hxy : G.Adj x y) (hp : HasHamiltonianPath (contractEdge G x y)) :
    (∃ L R, PathDuo G (x :: L) (y :: R)) ∨ TraceableWithout G x ∨ TraceableWithout G y := by
  obtain ⟨_,_,p,hp⟩ := hp
  let L := p.support.map Subtype.val
  have hc : L.IsChain (step G x y) := (List.isChain_map _).mpr
    (p.isChain_adj_support.imp fun _ _ e => e.2)
  have hn : L.Nodup := hp.isPath.support_nodup.map Subtype.val_injective
  have hm (v) : v ∈ L ↔ v ≠ y := by
    rw [List.mem_map]
    exact ⟨by rintro ⟨z,_,rfl⟩; exact z.2,fun h => ⟨⟨v,h⟩,hp.mem_support _,rfl⟩⟩
  have h1 (v) : L.count v + [y].count v = 1 := by
    rw [hn.count]
    by_cases h : v = y
    · subst v; simp [hm]
    · simp [hm,h,Ne.symm h]
  obtain ⟨A,B,he⟩ := List.append_of_mem ((hm x).mpr hxy.ne)
  rw [he] at hn hc h1
  have hl : x ∉ A := fun h => (List.nodup_append.mp hn).2.2 _ h _ List.mem_cons_self rfl
  have hr : x ∉ B := (List.nodup_cons.mp (List.nodup_append.mp hn).2.1).1
  have ha := original hc.left_of_append hl
  have hb := original hc.right_of_append.of_cons hr
  have h2 (v) : A.count v + B.count v + [x].count v + [y].count v = 1 := by
    have := h1 v
    simp only [List.count_append,List.count_cons,List.count_nil] at this ⊢
    omega
  have h3 (v) : A.count v + B.count v + [y].count v + [x].count v = 1 := by
    have := h2 v; omega
  rcases left hc hl with l|l <;> rcases right hc.right_of_append hr with r|r
  · exact .inr (.inr (one ha hb l r h2))
  · exact .inl ⟨_,_,separate ha hb l r h2⟩
  · exact .inl ⟨_,_,(separate ha hb l r h3).swap⟩
  · exact .inr (.inl (one ha hb l r h3))

theorem open_path (hxy : G.Adj x y) (hp : HasHamiltonianPath (contractEdge G x y)) :
    HasHamiltonianPath G ∨ TraceableWithout G x ∨ TraceableWithout G y := by
  refine (cut_path hxy hp).imp_left ?_
  rintro ⟨L,R,s⟩
  have hc := MinimumCut.append_chain
    (List.isChain_reverse.mpr (s.first.imp fun _ _ e => e.symm)) s.second
    (fun _ _ => by rw [List.getLast_reverse]; exact hxy)
  have hc1 (v) : ((x :: L).reverse ++ y :: R).count v = 1 := by
    rw [List.count_append,List.count_reverse,s.cover]
  let : Nonempty α := ⟨x⟩
  exact hasHamiltonianPath_of_chain _ (List.nodup_iff_count_le_one.mpr fun v => (hc1 v).le)
    hc (fun v => List.count_pos_iff.mp (by rw [hc1]; decide))

end Contract
end WOW199
