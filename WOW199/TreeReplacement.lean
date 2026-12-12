/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.LocalTrees

/-!
# Replacing the root of an induced tree

The root can be replaced by another induced tree whenever each
former neighbor attaches to exactly one vertex of the replacement
and all other incidences are preserved.
-/

@[expose] public section
namespace WOW199.TreeReplacement
open SimpleGraph Finset
open scoped Classical

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {G : SimpleGraph α}
  {T : SimpleGraph β} {W : Finset β} {a b z : β}

omit [DecidableEq β] in
lemma unique (ht : T.IsAcyclic) (hw : (T.induce (W : Set β)).Connected)
    (hz : z ∉ W) (ha : a ∈ W) (hb : b ∈ W) (ea : T.Adj z a) (eb : T.Adj z b) : b = a := by
  obtain ⟨p,hp⟩ := hw.exists_isPath ⟨a,ha⟩ ⟨b,hb⟩
  let f : T.induce (W : Set β) →g T := ⟨Subtype.val,fun e => e⟩
  have h : z ∉ (p.map f).support := by
    rw [Walk.support_map]
    intro hm
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
    exact hz i.2
  have hu := (hp.map (f := f) Subtype.val_injective).cons (h := ea) h
  exact (ht.eq_snd_of_adj_start hu eb (Walk.end_mem_support _)).trans (Walk.snd_cons _ ea)

omit [DecidableEq β] in
lemma boundary (ht : T.Connected) (ha : a ∈ W) (hb : b ∉ W) :
    ∃ z ∉ W, ∃ c ∈ W, T.Adj z c := by
  by_contra! h
  have aux : ∀ {x y}, T.Walk x y → x ∈ W → y ∈ W := by
    intro x y p
    induction p with
    | nil => exact id
    | @cons x y z e p ih =>
      intro hx
      exact ih (by by_contra hy; exact h y hy x hx e.symm)
  obtain ⟨p⟩ := ht a b
  exact hb (aux p ha)

variable [Fintype β]

theorem replace (ht : T.IsTree) (r : β) (f : β → α) (hf : Function.Injective f)
    (D : Finset α) (hd : (G.induce (D : Set α)).IsTree)
    (out : ∀ z, z ≠ r → f z ∉ D)
    (same : ∀ z, z ≠ r → ∀ w, w ≠ r → (T.Adj z w ↔ G.Adj (f z) (f w)))
    (root : ∀ z, z ≠ r → (T.Adj z r ↔ ∃ a ∈ D, G.Adj (f z) a))
    (one : ∀ z, z ≠ r → ∀ a ∈ D, ∀ b ∈ D, G.Adj (f z) a → G.Adj (f z) b → b = a) :
    ∃ X : Finset α, Fintype.card β ≤ X.card ∧ (G.induce (X : Set α)).IsTree := by
  let X (W : Finset β) := D ∪ (W.erase r).image f
  let P := fun W : Finset β => r ∈ W ∧ (T.induce (W : Set β)).IsTree ∧
    W.card ≤ (X W).card ∧ (G.induce (X W : Set α)).IsTree
  have h0 : P {r} := by
    have he : X {r} = D := by simp [X]
    have hne : D.Nonempty := by
      obtain ⟨v⟩ := hd.connected.nonempty
      exact ⟨v.1,v.2⟩
    unfold P
    rw [he,card_singleton]
    exact ⟨mem_singleton_self _,isTree_induce_singleton _ _,card_pos.mpr hne,hd⟩
  obtain ⟨W,hw,hm⟩ := exists_max_image (univ.filter P) Finset.card
    ⟨_,mem_filter.mpr ⟨mem_univ _,h0⟩⟩
  obtain ⟨hr,tw,hcnt,tx⟩ := (mem_filter.mp hw).2
  suffices W = univ by
    refine ⟨X W,?_,tx⟩
    simpa [this] using hcnt
  by_contra he
  obtain ⟨b,hb⟩ : ∃ b, b ∉ W := by
    by_contra! h
    exact he (eq_univ_of_forall h)
  obtain ⟨z,hz,a,ha,ea⟩ := boundary ht.connected hr hb
  have hzr : z ≠ r := fun h => hz (h.symm ▸ hr)
  have hu := fun {b} (hb : b ∈ W) (e : T.Adj z b) =>
    unique ht.isAcyclic tw.connected hz ha hb ea e
  have hzX : f z ∉ X W := by
    intro h
    obtain ⟨b,hb,he⟩ := mem_image.mp ((mem_union.mp h).resolve_left (out z hzr))
    exact hz (hf he ▸ (mem_erase.mp hb).2)
  have eq : X (insert z W) = insert (f z) (X W) := by
    simp [X,erase_insert_of_ne hzr,union_insert]
  have link : ∃ u ∈ X W, G.Adj (f z) u ∧ ∀ v ∈ X W, G.Adj (f z) v → v = u := by
    by_cases har : a = r
    · subst a
      obtain ⟨u,hd',eu⟩ := (root z hzr).mp ea
      refine ⟨u,mem_union_left _ hd',eu,fun v hv ev => ?_⟩
      rcases mem_union.mp hv with hv|hv
      · exact one z hzr u hd' v hv eu ev
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
      obtain ⟨hbr,hbw⟩ := mem_erase.mp hb
      exact (hbr (hu hbw ((same z hzr b hbr).mpr ev))).elim
    · refine ⟨f a,mem_union_right _ (mem_image_of_mem _ (mem_erase.mpr ⟨har,ha⟩)),
        (same z hzr a har).mp ea,fun v hv ev => ?_⟩
      rcases mem_union.mp hv with hv|hv
      · exact (har (hu hr ((root z hzr).mpr ⟨v,hv,ev⟩)).symm).elim
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
      obtain ⟨hbr,hbw⟩ := mem_erase.mp hb
      exact congrArg f (hu hbw ((same z hzr b hbr).mpr ev))
  obtain ⟨u,hux,eu,hu'⟩ := link
  have hp : P (insert z W) := by
    unfold P
    rw [eq,card_insert_of_notMem hz,card_insert_of_notMem hzX]
    exact ⟨mem_insert_of_mem hr,isTree_induce_insert_of_unique_adj tw hz ha ea (@hu),
      Nat.succ_le_succ hcnt,isTree_induce_insert_of_unique_adj tx hzX hux eu hu'⟩
  have := hm _ (mem_filter.mpr ⟨mem_univ _,hp⟩)
  rw [card_insert_of_notMem hz] at this
  omega

end WOW199.TreeReplacement
