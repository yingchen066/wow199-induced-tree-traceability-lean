/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.TreeReplacement

/-!
# Edge contraction and the induced bull

If contracting an edge increases the largest induced tree order, that
edge is the one between the two degree-three vertices of an induced bull.
-/

@[expose] public section
namespace WOW199
open SimpleGraph Finset
open scoped Classical

variable {α β : Type*} {G : SimpleGraph α} {x y : α}

/-- Contract xy onto x. The adjacency formula is useful also before
imposing the edge hypothesis. -/
def contractEdge (G : SimpleGraph α) (x y : α) : SimpleGraph ↥({y}ᶜ : Set α) where
  Adj a b := a ≠ b ∧ (G.Adj a.1 b.1 ∨ (a.1 = x ∧ G.Adj y b.1) ∨
    (b.1 = x ∧ G.Adj y a.1))
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1,h.2.elim (fun e => .inl e.symm)
    (fun h => .inr h.symm)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- On the triangle x,y,c, attach one leaf to x and one to y. -/
def BullEdge (G : SimpleGraph α) (x y : α) : Prop :=
  G.Adj x y ∧ ∃ a b c,
    G.Adj a x ∧ ¬G.Adj a y ∧ G.Adj b y ∧ ¬G.Adj b x ∧
    G.Adj c x ∧ G.Adj c y ∧ ¬G.Adj a b ∧ ¬G.Adj a c ∧ ¬G.Adj b c ∧
    a ≠ y ∧ b ≠ x

namespace Contract

lemma away {u v : ↥({y}ᶜ : Set α)} (hu : u.val ≠ x) (hv : v.val ≠ x) :
    (contractEdge G x y).Adj u v ↔ G.Adj u.val v.val := by
  constructor
  · rintro ⟨_,e|⟨e,_⟩|⟨e,_⟩⟩
    · exact e
    · exact (hu e).elim
    · exact (hv e).elim
  · exact fun e => ⟨fun h => e.ne (congrArg Subtype.val h),.inl e⟩

lemma at_root {u v : ↥({y}ᶜ : Set α)} (hu : u.val ≠ x) (hv : v.val = x) :
    (contractEdge G x y).Adj u v ↔ G.Adj u.val x ∨ G.Adj u.val y := by
  constructor
  · rintro ⟨_,e|⟨e,_⟩|⟨_,e⟩⟩
    · exact .inl (hv ▸ e)
    · exact (hu e).elim
    · exact .inr e.symm
  · intro e
    refine ⟨fun h => hu ((congrArg Subtype.val h).trans hv),?_⟩
    rcases e with e|e
    · exact .inl (hv.symm ▸ e)
    · exact .inr (.inr ⟨hv,e.symm⟩)

variable [DecidableEq α] [DecidableEq β] [Fintype β]

private lemma lift (T : SimpleGraph β) (ht : T.IsTree) (r : β)
    (f : β → α) (hf : Function.Injective f) (ha : f r = x)
    (hy : ∀ z, z ≠ r → f z ≠ y)
    (same : ∀ z, z ≠ r → ∀ w, w ≠ r → (T.Adj z w ↔ G.Adj (f z) (f w)))
    (root : ∀ z, z ≠ r → (T.Adj z r ↔ G.Adj (f z) x ∨ G.Adj (f z) y))
    (he : x = y ∨ G.Adj x y) (hb : ¬BullEdge G x y) :
    ∃ X : Finset α, Fintype.card β ≤ X.card ∧ (G.induce (X : Set α)).IsTree := by
  have hx (z) (hz : z ≠ r) : f z ≠ x := fun h => hz (hf (h.trans ha.symm))
  by_cases hl : ∀ z, z ≠ r → G.Adj (f z) y → G.Adj (f z) x
  · apply TreeReplacement.replace ht r f hf {x} (isTree_induce_singleton _ _)
      (fun z hz h => hx z hz (mem_singleton.mp h)) same
    · intro z hz
      rw [root z hz]
      simp only [mem_singleton,exists_eq_left]
      exact or_iff_left_of_imp (hl z hz)
    · intro _ _ a ha b hb _ _
      exact (mem_singleton.mp hb).trans (mem_singleton.mp ha).symm
  by_cases hr : ∀ z, z ≠ r → G.Adj (f z) x → G.Adj (f z) y
  · apply TreeReplacement.replace ht r f hf {y} (isTree_induce_singleton _ _)
      (fun z hz h => hy z hz (mem_singleton.mp h)) same
    · intro z hz
      rw [root z hz]
      simp only [mem_singleton,exists_eq_left]
      exact or_iff_right_of_imp (hr z hz)
    · intro _ _ a ha b hb _ _
      exact (mem_singleton.mp hb).trans (mem_singleton.mp ha).symm
  push Not at hl hr
  obtain ⟨a,har,eax,eay⟩ := hr
  obtain ⟨b,hbr,eby,ebx⟩ := hl
  have e : G.Adj x y := he.resolve_left (fun h => eay (h ▸ eax))
  have hpair : (G.induce (({x,y} : Finset α) : Set α)).IsTree :=
    isTree_induce_insert_of_unique_adj (isTree_induce_singleton G y) (by simp [e.ne])
      (mem_singleton_self _) e (fun _ h _ => mem_singleton.mp h)
  have no_common (c) (hcr : c ≠ r) (ecx : G.Adj (f c) x) (ecy : G.Adj (f c) y) : False := by
    have apart (i) (hi : i ≠ r) (ei : T.Adj i r) (j) (hj : j ≠ r) (ej : T.Adj j r) :
        ¬G.Adj (f i) (f j) := fun h =>
      ht.dist_ne_of_adj r ((same i hi j hj).mpr h)
        ((dist_eq_one_iff_adj.mpr ei.symm).trans (dist_eq_one_iff_adj.mpr ej.symm).symm)
    have ea := (root a har).mpr (.inl eax)
    have eb := (root b hbr).mpr (.inr eby)
    have ec := (root c hcr).mpr (.inl ecx)
    exact hb ⟨e,_,_,_,eax,eay,eby,ebx,ecx,ecy,apart _ har ea _ hbr eb,
      apart _ har ea _ hcr ec,apart _ hbr eb _ hcr ec,hy a har,hx b hbr⟩
  apply TreeReplacement.replace ht r f hf {x,y} hpair _ same
  · intro z hz
    rw [root z hz]
    simp
  · intro z hz u hu v hv eu ev
    simp only [mem_insert,mem_singleton] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
    · rfl
    · exact (no_common z hz eu ev).elim
    · exact (no_common z hz ev eu).elim
    · rfl
  · intro z hz
    simp [hx _ hz,hy _ hz]

end Contract

variable [Fintype α] [DecidableEq α]

omit [Fintype α] in
/-- Unless xy is the central edge of an induced bull, every tree of
the contraction lifts to an induced tree of at least the same order. -/
theorem contractEdge_tree_lift (hxy : G.Adj x y) (hb : ¬BullEdge G x y)
    (S : Finset ↥({y}ᶜ : Set α)) (ht : ((contractEdge G x y).induce (S : Set _)).IsTree) :
    ∃ X : Finset α, S.card ≤ X.card ∧ (G.induce (X : Set α)).IsTree := by
  let β := ↥(S : Set ↥({y}ᶜ : Set α))
  let T := (contractEdge G x y).induce (S : Set _)
  let f : β → α := fun z => z.val.val
  have hf : Function.Injective f := fun _ _ he => Subtype.ext (Subtype.ext he)
  have hc : Fintype.card β = S.card := Fintype.card_coe _
  rw [← hc]
  by_cases h : ∃ r, f r = x
  · obtain ⟨r,hr⟩ := h
    have hne (z) (hz : z ≠ r) : f z ≠ x := fun h => hz (hf (h.trans hr.symm))
    exact Contract.lift T ht r f hf hr (fun z _ => z.val.2)
      (fun z hz w hw => Contract.away (hne z hz) (hne w hw))
      (fun z hz => Contract.at_root (hne z hz) hr) (.inr hxy) hb
  · push Not at h
    obtain ⟨r⟩ := ht.connected.nonempty
    have hsame (z w : β) : T.Adj z w ↔ G.Adj (f z) (f w) :=
      Contract.away (h z) (h w)
    exact Contract.lift T ht r f hf rfl (fun _ hz e => hz (hf e))
      (fun z _ w _ => hsame z w) (fun z _ => by rw [hsame,or_self])
      (.inl rfl) (fun h => h.1.ne rfl)

theorem largestInducedTreeSize_contractEdge (hxy : G.Adj x y) (hb : ¬BullEdge G x y) :
    largestInducedTreeSize (contractEdge G x y) ≤ largestInducedTreeSize G := by
  let v : ↥({y}ᶜ : Set α) := ⟨x,hxy.ne⟩
  have hn : {n : ℕ | ∃ S : Finset ↥({y}ᶜ : Set α), S.card = n ∧
      ((contractEdge G x y).induce (S : Set _)).IsTree}.Nonempty :=
    ⟨1,{v},card_singleton _,isTree_induce_singleton _ _⟩
  refine csSup_le hn ?_
  rintro n ⟨S,rfl,ht⟩
  obtain ⟨X,hc,hX⟩ := contractEdge_tree_lift hxy hb S ht
  exact hc.trans (card_le_largestInducedTreeSize hX)

end WOW199
