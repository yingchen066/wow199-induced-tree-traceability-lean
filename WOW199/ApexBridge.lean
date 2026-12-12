/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.UniversalToughness

/-!
# Neighborhoods after deleting one vertex to obtain a bipartite graph

A pair of disjoint rows forces an equality in the induced-tree bound.
A second application on the opposite side restricts the uncovered columns.
-/

@[expose] public section
namespace WOW199.Apex
open SimpleGraph Finset
open scoped Classical

variable {α : Type*} [DecidableEq α] {G : SimpleGraph α} {A B : Finset α}
  {x y v z : α} {k : ℕ}

open scoped Classical in
noncomputable def N (G : SimpleGraph α) (B : Finset α) (x : α) := B.filter (G.Adj x)

omit [DecidableEq α] in
@[simp] lemma mem_N {a : α} : a ∈ N G B x ↔ a ∈ B ∧ G.Adj x a := mem_filter

omit [DecidableEq α] in
lemma sub (G : SimpleGraph α) (B : Finset α) (x : α) : N G B x ⊆ B :=
  filter_subset _ _

variable [Fintype α]

structure Sides (G : SimpleGraph α) (k : ℕ) (z : α) (A B : Finset α) : Prop where
  pos : 4 ≤ k
  tree : largestInducedTreeSize G ≤ k+2
  min : k ≤ vertexConnectivity G
  deg : ∀ w, k ≤ (N G univ w).card
  left : z ∉ A
  right : z ∉ B
  disj : Disjoint A B
  parts : insert z (A ∪ B) = univ
  row : G.IsIndepSet (A : Set α)
  col : G.IsIndepSet (B : Set α)

lemma Sides.flip (s : Sides G k z A B) : Sides G k z B A :=
  ⟨s.pos,s.tree,s.min,s.deg,s.right,s.left,s.disj.symm,by rw [union_comm,s.parts],s.col,s.row⟩

lemma Sides.upper (s : Sides G k z A B) (v) : (N G B v).card ≤ k+1 := by
  have := card_add_one_le_largestInducedTreeSize_of_star v (N G B v)
    (fun _ h => (mem_N.mp h).2) (s.col.mono (sub G B v))
  have := s.tree
  omega

open scoped Classical in
lemma Sides.lower (s : Sides G k z A B) (hx : x ∈ A) :
    k ≤ (N G B x).card + (if G.Adj z x then 1 else 0) := by
  classical
  have hsub : N G univ x ⊆ insert z (N G B x) := by
    intro y hy
    have e := (mem_N.mp hy).2
    have h : y ∈ insert z (A ∪ B) := s.parts.symm ▸ mem_univ _
    rcases mem_insert.mp h with rfl | h
    · exact mem_insert_self ..
    rcases mem_union.mp h with h | h
    · exact (s.row hx h e.ne e).elim
    · exact mem_insert_of_mem (mem_N.mpr ⟨h,e⟩)
  have hl : k ≤ (N G univ x).card := s.deg x
  split
  · exact hl.trans ((card_le_card hsub).trans (card_insert_le _ _))
  · rename_i h
    exact hl.trans (card_le_card (show N G univ x ⊆ N G B x from fun w hw =>
      (mem_insert.mp (hsub hw)).resolve_left fun e => h ((e ▸ (mem_N.mp hw).2 : G.Adj x z).symm)))

private lemma leaves {T X Y : Finset α}
    (hs : largestInducedTreeSize G ≤ k+2)
    (ht : (G.induce (T : Set α)).IsTree) (hx : x ∈ T) (hy : y ∈ T)
    (hi : G.IsIndepSet (B : Set α)) (hd : Disjoint X Y)
    (hx' : X ⊆ N G B x) (hy' : Y ⊆ N G B y)
    (hxd : Disjoint X T) (hyd : Disjoint Y T)
    (hxp : ∀ a ∈ X, ∀ u ∈ T, G.Adj u a → u = x)
    (hyp : ∀ a ∈ Y, ∀ u ∈ T, G.Adj u a → u = y) :
    T.card + X.card + Y.card ≤ k+2 := by
  have hbx := hx'.trans (sub G B x)
  have hby := hy'.trans (sub G B y)
  have h1 := isTree_induce_union_leaves ht hx hxd
    (fun _ h => (mem_N.mp (hx' h)).2) (fun _ h _ h' e => hxp _ h _ h' e.symm)
    (hi.mono hbx)
  have h2 := isTree_induce_union_leaves h1 (mem_union_left _ hy)
    (disjoint_union_right.mpr ⟨hyd,hd.symm⟩) (fun _ h => (mem_N.mp (hy' h)).2)
    (fun a ha u hu e => (mem_union.mp hu).elim (fun h => hyp _ ha _ h e.symm)
      fun h => (hi (hby ha) (hbx h) e.ne e).elim) (hi.mono hby)
  have hle := (card_le_largestInducedTreeSize h2).trans hs
  rwa [card_union_of_disjoint (disjoint_union_left.mpr ⟨hyd.symm,hd⟩),
    card_union_of_disjoint hxd.symm] at hle

lemma Sides.diff (s : Sides G k z A B) (hx : x ∈ A) (hy : y ∈ A)
    (hmeet : ¬ Disjoint (N G B x) (N G B y)) :
    (N G B x \ N G B y).card + (N G B y \ N G B x).card ≤ k-1 := by
  by_cases hxy : x = y
  · subst y; simp
  obtain ⟨a,hax,hay⟩ := not_disjoint_iff.mp hmeet
  obtain ⟨ha,exa⟩ := mem_N.mp hax
  have eya := (mem_N.mp hay).2
  have ht := isTree_induce_star a ({x,y} : Finset α)
    (by
      intro b hb
      rcases mem_insert.mp hb with rfl | hb
      · exact exa.symm
      · rw [mem_singleton.mp hb]; exact eya.symm)
    (s.row.mono (insert_subset hx (singleton_subset_iff.mpr hy)))
  have hsep (u w : α) (h : a ∈ N G B w) :
      Disjoint (N G B u \ N G B w) (insert a {x,y}) := by
    apply Finset.disjoint_left.mpr
    intro b hb he
    obtain ⟨hbu,hbw⟩ := mem_sdiff.mp hb
    have hnb := disjoint_right.mp s.disj (sub _ _ _ hbu)
    simp only [mem_insert,mem_singleton] at he
    grind
  have hp (u w) (b) (hb : b ∈ N G B u \ N G B w) (e : G.Adj a b ∨ G.Adj w b) : False := by
    obtain ⟨hbu,hbw⟩ := mem_sdiff.mp hb
    have hbb := sub _ _ _ hbu
    exact e.elim (fun h => s.col ha hbb h.ne h) (fun h => hbw (mem_N.mpr ⟨hbb,h⟩))
  have hl := leaves s.tree ht (x := x) (y := y) (by simp) (by simp) s.col
    (show Disjoint (N G B x \ N G B y) (N G B y \ N G B x) from
      sdiff_disjoint.mono_right sdiff_subset) sdiff_subset sdiff_subset
    (hsep x y hay) (hsep y x hax)
    (by intro b hb u hu e; simp only [mem_insert,mem_singleton] at hu
        by_contra h; apply hp x y _ hb; grind)
    (by intro b hb u hu e; simp only [mem_insert,mem_singleton] at hu
        by_contra h; apply hp y x _ hb; grind)
  rw [card_insert_of_notMem (by simp [exa.ne.symm,eya.ne.symm]),card_pair hxy] at hl
  omega

lemma Sides.apex_diff (s : Sides G k z A B) (hx : x ∈ A) (he : G.Adj z x) :
    (N G B z \ N G B x).card + (N G B x \ N G B z).card ≤ k := by
  let P := N G B z \ N G B x
  let Q := N G B x \ N G B z
  have hp : P ⊆ B := sdiff_subset.trans (sub G B z)
  have hq : Q ⊆ B := sdiff_subset.trans (sub G B x)
  have hnb := Finset.disjoint_left.mp s.disj hx
  have hzb := s.right
  have hzp : z ∉ P := fun h => hzb (hp h)
  have hxq : x ∉ Q := fun h => hnb (hq h)
  have hzq : z ∉ Q := fun h => hzb (hq h)
  have hxp : x ∉ P := fun h => hnb (hp h)
  have ht := isTree_induce_doubleStar he P Q hzp hxp hzq hxq
    (fun _ h => (mem_N.mp (mem_sdiff.mp h).1).2)
    (fun _ h e => (mem_sdiff.mp h).2 (mem_N.mpr ⟨hp h,e⟩))
    (fun _ h => (mem_N.mp (mem_sdiff.mp h).1).2)
    (fun _ h e => (mem_sdiff.mp h).2 (mem_N.mpr ⟨hq h,e⟩))
    (s.col.mono (union_subset hp hq))
  have hl := (card_le_largestInducedTreeSize ht).trans s.tree
  have hd : Disjoint P Q := sdiff_disjoint.mono_right sdiff_subset
  rw [card_insert_of_notMem (by simp [he.ne,hzp,hzq]),
    card_insert_of_notMem (by simp [hxp,hxq]),card_union_of_disjoint hd] at hl
  change P.card + Q.card ≤ k
  omega

/-- A row meeting both members of a disjoint pair must spend all its
neighbors on that pair. Both outer rows have the minimum possible degree. -/
lemma Sides.bridge (s : Sides G k z A B) (hx : x ∈ A) (hy : y ∈ A) (hv : v ∈ A)
    (hd : Disjoint (N G B x) (N G B y))
    (hxv : ¬ Disjoint (N G B x) (N G B v)) (hyv : ¬ Disjoint (N G B y) (N G B v)) :
    (N G B x).card = k-1 ∧ (N G B v).card = k+1 ∧
      N G B v ⊆ N G B x ∪ N G B y := by
  obtain ⟨a,hax,hav⟩ := not_disjoint_iff.mp hxv
  obtain ⟨b,hby,hbv⟩ := not_disjoint_iff.mp hyv
  have hnoa := Finset.disjoint_left.mp hd hax
  have hnob := Finset.disjoint_right.mp hd hby
  have hab : a ≠ b := fun e => hnoa (e ▸ hby)
  have hxv : x ≠ v := fun e => hnob (e ▸ hbv)
  have hyv : y ≠ v := fun e => hnoa (e ▸ hav)
  have hxy : x ≠ y := fun e => hnoa (e ▸ hax)
  obtain ⟨ha,ex⟩ := mem_N.mp hax
  obtain ⟨hb,ey⟩ := mem_N.mp hby
  have hev := (mem_N.mp hav).2
  have hfv := (mem_N.mp hbv).2
  have hxb : ¬ G.Adj x b := fun e => hnob (mem_N.mpr ⟨hb,e⟩)
  have hya : ¬ G.Adj y a := fun e => hnoa (mem_N.mpr ⟨ha,e⟩)
  have nx (u) (hu : u ∈ A) : u ∉ B := Finset.disjoint_left.mp s.disj hu
  have hx' := nx _ hx
  have hy' := nx _ hy
  have hv' := nx _ hv
  have nxa : x ≠ a := ex.ne
  have nxb : x ≠ b := fun h => hx' (h ▸ hb)
  have nya : y ≠ a := fun h => hy' (h ▸ ha)
  have nyb : y ≠ b := ey.ne
  have ht := isTree_induce_star v ({a,b} : Finset α)
    (by intro u hu; simp only [mem_insert,mem_singleton] at hu; grind)
    (s.col.mono (insert_subset ha (singleton_subset_iff.mpr hb)))
  have ht' := isTree_induce_insert_of_unique_adj ht (by simp [hxv,nxa,nxb])
    (by simp) ex (by
      intro u hu e; simp only [mem_insert,mem_singleton] at hu
      have hne : ¬ G.Adj x v := s.row hx hv hxv
      grind)
  have ht'' := isTree_induce_insert_of_unique_adj ht' (by simp [hxy.symm,hyv,nya,nyb])
    (by simp) ey (by
      intro u hu e; simp only [mem_insert,mem_singleton] at hu
      have hne : ¬ G.Adj y v := s.row hy hv hyv
      have hne' : ¬ G.Adj y x := s.row hy hx hxy.symm
      grind)
  let T : Finset α := {y,x,v,a,b}
  have sep (u) : Disjoint (N G B u \ N G B v) T := by
    apply Finset.disjoint_left.mpr
    intro t ht h
    have htb := sub _ _ _ (mem_sdiff.mp ht).1
    have htn := (mem_sdiff.mp ht).2
    simp only [T,mem_insert,mem_singleton] at h
    grind
  have priv (u w) (huw : Disjoint (N G B u) (N G B w)) (t)
      (h : t ∈ N G B u \ N G B v) (j) (e : G.Adj j t) :
      j ≠ a ∧ j ≠ b ∧ j ≠ v ∧ j ≠ w := by
    have htb := sub _ _ _ (mem_sdiff.mp h).1
    have hjb : j ∉ B := fun h => s.col h htb e.ne e
    have hjn : j ∉ ({v,w} : Finset α) := by
      intro hj'
      rcases mem_insert.mp hj' with rfl | h'
      · exact (mem_sdiff.mp h).2 (mem_N.mpr ⟨htb,e⟩)
      · exact Finset.disjoint_left.mp huw (mem_sdiff.mp h).1
          (mem_N.mpr ⟨htb,mem_singleton.mp h' ▸ e⟩)
    simp only [mem_insert,mem_singleton] at hjn
    grind
  have hle := leaves (T := T) s.tree ht'' (x := x) (y := y) (by simp [T]) (by simp [T])
    s.col (hd.mono (sdiff_subset (t := N G B v)) (sdiff_subset (t := N G B v)))
    sdiff_subset sdiff_subset (sep x) (sep y)
    (by intro t h j hj e; have := priv _ _ hd t h j e
        simp only [T,mem_insert,mem_singleton] at hj; tauto)
    (by intro t h j hj e; have := priv _ _ hd.symm t h j e
        simp only [T,mem_insert,mem_singleton] at hj; tauto)
  have hct : T.card = 5 := by simp [T,hab,hxy.symm,hxv,hyv,nya,nyb,nxa,nxb,hev.ne,hfv.ne]
  have hl := s.lower hx
  have hr := s.lower hy
  have hu := s.upper v
  have he : (N G B x \ N G B v).card + (N G B y \ N G B v).card +
      ((N G B x ∪ N G B y) ∩ N G B v).card = (N G B x).card + (N G B y).card := by
    rw [← card_union_of_disjoint (hd.mono sdiff_subset sdiff_subset),← union_sdiff_distrib,
      card_sdiff_add_card_inter,card_union_of_disjoint hd]
  have hsub := inter_subset_right (s₁ := N G B x ∪ N G B y) (s₂ := N G B v)
  have := card_le_card hsub
  have := s.pos
  refine ⟨by split at hl <;> split at hr <;> omega,by split at hl <;> split at hr <;> omega,?_⟩
  exact fun _ ht => (mem_inter.mp
    (show _ ∈ (N G B x ∪ N G B y) ∩ N G B v from
      (eq_of_subset_of_card_le hsub (by split at hl <;> split at hr <;> omega)).symm ▸ ht)).1

lemma Sides.low (s : Sides G k z A B) (hx : x ∈ A) :
    k-1 ≤ (N G B x).card := by
  have := s.lower hx
  split at this <;> omega

lemma Sides.full_meets (s : Sides G k z A B) (hx : x ∈ A) (hy : y ∈ A)
    (hd : k ≤ (N G B x).card) : ¬ Disjoint (N G B x) (N G B y) := by
  let good (v : α) := ¬ Disjoint (N G B x) (N G B v)
  let P (v : α) := (v ∈ A ∧ good v) ∨
    (v ∈ B ∧ ∃ u ∈ A, good u ∧ G.Adj u v)
  have step {u w} (hu : P u) (hw : w ≠ z) (e : G.Adj u w) : P w := by
    have hm : w ∈ insert z (A ∪ B) := s.parts.symm ▸ mem_univ _
    rcases mem_union.mp ((mem_insert.mp hm).resolve_left hw) with hw | hw
    · rcases hu with ⟨ha,_⟩ | ⟨hb,v,hv,hg,hvu⟩
      · exact (s.row ha hw e.ne e).elim
      refine Or.inl ⟨hw,fun h => ?_⟩
      have hwv : ¬Disjoint (N G B w) (N G B v) :=
        not_disjoint_iff.mpr ⟨u,mem_N.mpr ⟨hb,e.symm⟩,mem_N.mpr ⟨hb,hvu⟩⟩
      have := (s.bridge hx hw hv h hg hwv).1
      have := s.pos
      omega
    · rcases hu with ⟨ha,hg⟩ | ⟨hb,_⟩
      · exact Or.inr ⟨hw,u,ha,hg,e⟩
      · exact (s.col hb hw e.ne e).elim
  have hpath : ∀ {a b : ↥(({z} : Finset α) : Set α)ᶜ},
      (G.induce (({z} : Finset α) : Set α)ᶜ).Walk a b → P a.1 → P b.1 := by
    intro a b p
    induction p with
    | nil => exact id
    | @cons a b _ e _ ih => exact fun hu => ih (step hu (by simpa using b.2) e)
  have hconn := connected_induce_compl_of_card_lt_vertexConnectivity
    (G := G) (S := {z}) (by rw [card_singleton]; have := s.min; have := s.pos; omega)
  have hnx : x ≠ z := fun e => s.left (e ▸ hx)
  have hny : y ≠ z := fun e => s.left (e ▸ hy)
  obtain ⟨p⟩ := hconn ⟨x,by simpa⟩ ⟨y,by simpa⟩
  have hg : good x := by
    intro h
    rw [show N G B x = ∅ from disjoint_self.mp h,card_empty] at hd
    have := s.pos
    omega
  exact ((hpath p (.inl ⟨hx,hg⟩)).resolve_right
    (fun h => Finset.disjoint_left.mp s.disj hy h.1)).2

lemma Sides.miss (s : Sides G k z A B) (hx : x ∈ A) (hy : y ∈ A)
    (hd : Disjoint (N G B x) (N G B y)) :
    (N G B x).card = k-1 ∧ G.Adj z x := by
  have hl := s.lower hx
  have hh : ¬ k ≤ (N G B x).card := fun h => s.full_meets hx hy h hd
  split at hl
  · exact ⟨by omega,by assumption⟩
  · omega

end WOW199.Apex
