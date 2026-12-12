/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.CircleCount
public import WOW199.MinimumCut

/-!
# Inserting two exterior vertices through one common replacement

Open the cycle at two contacts. An intact common replacement position
lets us remove one vertex and close a longer cycle using both exterior
vertices, traversing one half of the open path in reverse.
-/

@[expose] public section
namespace WOW199.DominatingLongest
open SimpleGraph Finset
open scoped Classical

variable {α : Type*} [DecidableEq α] {G : SimpleGraph α} {C P : List α}
    {x y a b u : α}

omit [DecidableEq α] in
private lemma close_one (s : DominatingLongest G C) (hx : x ∉ C)
    (hlen : P.length = C.length) (hn : P.Nodup) (hc : P.IsChain G.Adj)
    (hm : ∀ v, v ∈ P ↔ v ∈ C) (hp : P ≠ [])
    (ha : G.Adj x (P.head hp)) (hb : G.Adj x (P.getLast hp)) : False := by
  have hn' : x ∉ P := fun h => hx ((hm x).mp h)
  have h3 := s.cycle.1
  have h : IsSimpleCycle G (x :: P) := by
    refine ⟨by simp; omega,List.nodup_cons.mpr ⟨hn',hn⟩,?_,?_⟩
    · exact MinimumCut.append_chain (L := [x]) (.singleton _) hc (fun _ _ => ha)
    · intro _
      rw [List.getLast_cons hp,List.head_cons]
      exact hb.symm
  have := s.longest _ h
  simp at this
  omega

private lemma close_two (s : DominatingLongest G C) (hx : x ∉ C) (hy : y ∉ C)
    (hne : x ≠ y)
    (hlen : P.length = C.length) (hn : P.Nodup) (hc : P.IsChain G.Adj)
    (hm : ∀ v, v ∈ P ↔ v ∈ C) (hp : P ≠ [])
    (ha : G.Adj x (P.head hp)) (hb : G.Adj y (P.getLast hp))
    (h1 : CanReplace G C x u) (h2 : CanReplace G C y u) (h3 : IsIntact C P u) : False := by
  obtain ⟨L,R,hl,hr,rfl,hh⟩ := h3
  have ex : G.Adj x (R.head hr) := by
    rcases hh with h|h
    · rw [h.2]; exact h1.2.2
    · rw [h.2]; exact h1.2.1
  have ey : G.Adj y (L.getLast hl) := by
    rcases hh with h|h
    · rw [h.1]; exact h2.2.1
    · rw [h.1]; exact h2.2.2
  rw [List.head_append_of_ne_nil hl] at ha
  rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),List.getLast_cons hr] at hb
  have hrr : R.reverse ≠ [] := by simpa
  let Q := x :: (L ++ y :: R.reverse)
  have he : Q.length = C.length + 1 := by
    simp only [Q,List.length_cons,List.length_append,List.length_reverse] at hlen ⊢
    omega
  have hd : Q.Nodup := by
    have hnot (v) (hv : v ∉ C) : v ∉ L ∧ v ∉ R := by
      have h := mt (hm v).mp hv
      simp only [List.mem_append,List.mem_cons,not_or] at h
      exact ⟨h.1,h.2.2⟩
    apply List.nodup_cons.mpr
    refine ⟨by simp [hne,(hnot _ hx).1,(hnot _ hx).2],?_⟩
    obtain ⟨hnl,hnr,hdis⟩ := List.nodup_append.mp hn
    refine List.nodup_append.mpr ⟨hnl,List.nodup_cons.mpr
      ⟨by simp [(hnot _ hy).2],by simpa using (List.nodup_cons.mp hnr).2⟩,?_⟩
    intro v hv w hv' evw
    subst w
    rcases List.mem_cons.mp hv' with he'|h
    · exact (hnot _ hy).1 (he' ▸ hv)
    exact hdis v hv v (List.mem_cons_of_mem _ (List.mem_reverse.mp h)) rfl
  have ht : Q.IsChain G.Adj := by
    have hc' : R.reverse.IsChain G.Adj :=
      List.isChain_reverse.mpr (hc.right_of_append.of_cons.imp fun _ _ e => e.symm)
    have hy' : (y :: R.reverse).IsChain G.Adj := by
      apply MinimumCut.append_chain (L := [y]) (.singleton _) hc'
      intro _ _
      rw [List.head_reverse]
      exact hb
    have hl' : (L ++ y :: R.reverse).IsChain G.Adj :=
      MinimumCut.append_chain hc.left_of_append hy' (fun _ _ => ey.symm)
    apply MinimumCut.append_chain (L := [x]) (.singleton _) hl'
    intro _ _
    rw [List.head_append_of_ne_nil hl]
    exact ha
  have hcy : IsSimpleCycle G Q := by
    have := s.cycle.1
    refine ⟨by omega,hd,ht,fun h => ?_⟩
    unfold Q
    rw [List.head_cons,List.getLast_cons (by simp),
      List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),List.getLast_cons hrr,
      List.getLast_reverse]
    exact ex.symm
  have := s.longest _ hcy
  omega

variable [Fintype α]

/-- Two exterior vertices having a common position cannot see
consecutive contacts. -/
theorem no_consecutive (s : DominatingLongest G C) (hx : x ∉ C) (hy : y ∉ C)
    (h : (slots G C x ∩ slots G C y).Nonempty) (e : G.Adj x a) :
    ¬G.Adj y (cycSucc C a) := by
  intro f
  by_cases hxy : y = x
  · subst y
    exact (s.levels hx 1).2 a
      (mem_hopX_succ.mpr ⟨x,mem_insert_self _ _,e⟩)
      (mem_hopX_succ.mpr ⟨x,mem_insert_self _ _,f⟩)
  obtain ⟨v,hv⟩ := h
  have hvx := (s.slot_subset hx (mem_inter.mp hv).1)
  have hvy := s.replace_of_slot hy (mem_inter.mp hv).2
  have hx' := pool_outside G C (show x ∈ C.toFinsetᶜ by simpa)
  have hy' := pool_outside G C (show y ∈ C.toFinsetᶜ by simpa)
  have hn : v ≠ a := fun he => s.pool_independent hx' (mem_inter.mp hvx).1
    (by rw [he]; exact e.ne) (by rw [he]; exact e)
  have hn' : v ≠ cycSucc C a := fun he => s.pool_independent hy' (mem_inter.mp hvx).1
    (by rw [he]; exact f.ne) (by rw [he]; exact f)
  obtain ⟨P,hp,hl,hd,hc,hm,hh,ht,hi⟩ := path_of_cycle_open s.cycle (s.outside hx e)
  exact s.close_two hy hx hxy hl hd hc hm (List.ne_nil_of_length_pos (by omega))
    (by rw [hh]; exact f) (by rw [ht]; exact e) hvy (s.replace_of_slot hx (mem_inter.mp hv).1)
    (hi v hvy.1 hn hn')


/-- A position that can be filled from x cannot see the
successor of any neighbor of x. -/
theorem slot_avoids_successor (s : DominatingLongest G C) (hx : x ∉ C)
    (h : u ∈ slots G C x) (e : G.Adj x a) :
    ¬G.Adj u (cycSucc C a) := by
  intro f
  obtain ⟨k,hk⟩ := (source _ _ _).step (s.replace_of_slot hx h)
  exact (s.levels hx (k+1)).2 _ (mem_hopX_succ.mpr ⟨x,mem_insert_self _ _,e⟩)
    (mem_hopX_succ.mpr ⟨u,hk,f⟩)

theorem separate_successors (s : DominatingLongest G C) (hx : x ∉ C) (hy : y ∉ C)
    (h : (slots G C x ∩ slots G C y).Nonempty)
    (e : G.Adj x a) (f : G.Adj y b) : ¬G.Adj (cycSucc C a) (cycSucc C b) := by
  intro g
  have ha := s.outside hx e
  have hb := s.outside hy f
  have hab : a ≠ b := fun he => g.ne (congrArg _ he)
  have hs : b ≠ cycSucc C a := fun he => s.no_consecutive hx hy h e (he ▸ f)
  have hp : b ≠ cycPred C a := by
    intro he
    apply s.no_consecutive hy hx (by rw [inter_comm]; exact h) f
    rwa [he,cycSucc_cycPred s.cycle.2.1 s.pos ha]
  obtain ⟨P,hp',hl,hd,hc,hm,hh,ht,hi⟩ := path_of_cycle_succ_adj s.cycle ha hb hab hs hp g
  have hne : P ≠ [] := List.ne_nil_of_length_pos (by omega)
  by_cases he : x = y
  · subst y
    exact s.close_one hx hl hd hc hm hne (by rw [hh]; exact e) (by rw [ht]; exact f)
  obtain ⟨v,hv⟩ := h
  obtain ⟨hvx,hvy⟩ := mem_inter.mp hv
  have hm' := (mem_inter.mp (s.slot_subset hx hvx)).1
  have hn : v ≠ a := by
    intro eq
    subst v
    exact s.pool_independent (pool_outside G C (by simpa using hx)) hm' e.ne e
  have hn' : v ≠ b := by
    intro eq
    subst v
    exact s.pool_independent (pool_outside G C (by simpa using hy)) hm' f.ne f
  have hsa : v ≠ cycSucc C a :=
    fun he => s.slot_avoids_successor hy hvy f (he.symm ▸ g)
  have hsb : v ≠ cycSucc C b :=
    fun he => s.slot_avoids_successor hx hvx e (he.symm ▸ g.symm)
  have h1 := s.replace_of_slot hx hvx
  exact s.close_two hx hy he hl hd hc hm hne (by rw [hh]; exact e) (by rw [ht]; exact f)
    h1 (s.replace_of_slot hy hvy) (hi v h1.1 hn hn' hsa hsb)

/-- If all pairs of exterior vertices share a replacement position,
the whole exterior can be added to the successors of all contacts. -/
theorem successor_union (s : DominatingLongest G C)
    (h : ∀ x ∉ C, ∀ y ∉ C, (slots G C x ∩ slots G C y).Nonempty) :
    ∃ I : Finset α, G.IsIndepSet (I : Set α) ∧
      I.card = C.toFinsetᶜ.card + (contacts G C).card := by
  let U := (contacts G C).image (cycSucc C)
  have hd : Disjoint C.toFinsetᶜ U := by
    apply Finset.disjoint_left.mpr
    intro v hv hm
    obtain ⟨w,_,rfl⟩ := mem_image.mp hm
    exact mem_compl.mp hv (List.mem_toFinset.mpr (cycSucc_mem s.pos _))
  have avoid (a) (ha : a ∈ C.toFinsetᶜ) (b) (hb : b ∈ U) : ¬G.Adj a b := by
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hb
    obtain ⟨x,hx,e⟩ := (mem_filter.mp hw).2
    have hn : a ∉ C := by simpa using ha
    exact s.no_consecutive hx hn (h x hx a hn) e
  refine ⟨C.toFinsetᶜ ∪ U,?_,(card_union_of_disjoint hd).trans
    (congrArg _ (s.succ_card _ s.contacts_subset))⟩
  intro a ha b hb _ e
  rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
  · exact mem_compl.mp hb (List.mem_toFinset.mpr (s.outside (by simpa using ha) e))
  · exact avoid a ha b hb e
  · exact avoid b hb a ha e.symm
  · obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
    obtain ⟨x,hx,ex⟩ := (mem_filter.mp hu).2
    obtain ⟨y,hy,ey⟩ := (mem_filter.mp hv).2
    exact s.separate_successors hx hy (h x hx y hy) ex ey e

end WOW199.DominatingLongest
