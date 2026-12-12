/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.RegionConnectivity
public import WOW199.ComponentTrees

/-!
# Induced trees after replacing a region by independent vertices

A tree containing a marker and another vertex meets the boundary
at exactly one vertex. Replace all its markers by a single branch
rooted there. Trees avoiding the markers use ordinary local completion.
-/

@[expose] public section
namespace WOW199.Region
open SimpleGraph Finset
open scoped Classical

variable {α : Type*} [DecidableEq α] {G : SimpleGraph α} {C S T U : Finset α}

def Branches (G : SimpleGraph α) (C S : Finset α) (r : ℕ) : Prop :=
  ∀ x ∈ S, ∃ B : Finset α, B ⊆ C ∧ r ≤ B.card ∧
    (G.induce ((insert x B : Finset α) : Set α)).IsTree

private lemma unique_root (s : Region G C S)
    (ht : ((frame G C S).induce (T : Set α)).IsTree)
    (hm : (T ∩ C).Nonempty) (hl : 2 ≤ T.card) :
    ∃ x ∈ T, x ∈ S ∧ ∀ y ∈ T, y ∈ S → y = x := by
  obtain ⟨a,ha⟩ := hm
  obtain ⟨hat,hac⟩ := mem_inter.mp ha
  let z : ↥(T : Set α) := ⟨a,hat⟩
  obtain ⟨b,hb,hba⟩ := exists_mem_ne hl a
  have hb' : (⟨b,hb⟩ : ↥(T : Set α)) ∉ ({z} : Finset _) :=
    fun h => hba (congrArg Subtype.val (mem_singleton.mp h))
  obtain ⟨x,_,w,hw,e⟩ := TreeReplacement.boundary ht.connected (mem_singleton_self z) hb'
  obtain rfl : w = z := mem_singleton.mp hw
  have hx : x.val ∈ S := (s.marker hac).mp e.symm
  refine ⟨x.val,x.2,hx,?_⟩
  intro y hy hys
  by_contra h
  have he : ((frame G C S).induce (T : Set α)).Adj ⟨y,hy⟩ x :=
    ⟨h,.inr (.inl ⟨hys,hx⟩)⟩
  have hy' : ((frame G C S).induce (T : Set α)).Adj z ⟨y,hy⟩ := (s.marker hac).mpr hys
  exact ht.dist_ne_of_adj z he ((dist_eq_one_iff_adj.mpr hy').trans
    (dist_eq_one_iff_adj.mpr e.symm).symm)

private lemma prune (s : Region G C S)
    (ht : ((frame G C S).induce (T : Set α)).IsTree)
    {x : α} (hx : x ∈ T) (hxs : x ∈ S) (hu : ∀ y ∈ T, y ∈ S → y = x) :
    (G.induce ((T \ C : Finset α) : Set α)).IsTree := by
  let W := T \ C
  have hxw : x ∈ W := mem_sdiff.mpr ⟨hx,fun h => s.off h hxs⟩
  have eq (u v : ↥(W : Set α)) : (frame G C S).Adj u.val v.val ↔ G.Adj u.val v.val := by
    obtain ⟨hut,huc⟩ := mem_sdiff.mp u.2
    obtain ⟨hvt,hvc⟩ := mem_sdiff.mp v.2
    rw [away huc hvc]
    exact or_iff_left (fun h => h.1 ((hu _ hut h.2.1).trans (hu _ hvt h.2.2).symm))
  let f : ↥(T : Set α) → ↥(W : Set α) :=
    fun v => if h : v.val ∈ C then ⟨x,hxw⟩ else ⟨v.val,mem_sdiff.mpr ⟨v.2,h⟩⟩
  have proj (u v : ↥(T : Set α)) (e : (frame G C S).Adj u.val v.val) :
      f u = f v ∨ (G.induce (W : Set α)).Adj (f u) (f v) := by
    by_cases h : u.val ∈ C
    · left
      have h' := (s.marker h).mp e
      have hn : v.val ∉ C := fun a => s.off a h'
      exact Subtype.ext (by simp only [f,dite_eq_left h,dite_eq_right hn]; exact (hu _ v.2 h').symm)
    by_cases h' : v.val ∈ C
    · left
      have h'' := hu _ u.2 ((s.marker h').mp e.symm)
      exact Subtype.ext (by simp only [f,dite_eq_right h,dite_eq_left h']; exact h'')
    right
    apply (eq (f u) (f v)).mp
    simpa only [f,dite_eq_right h,dite_eq_right h'] using e
  constructor
  · apply Contract.project ht.connected f _ proj
    intro v
    obtain ⟨h1,h2⟩ := mem_sdiff.mp v.2
    exact ⟨⟨_,h1⟩,Subtype.ext (by simp [f,h2])⟩
  · let g : G.induce (W : Set α) →g (frame G C S).induce (T : Set α) :=
      ⟨fun u => ⟨u.val,(mem_sdiff.mp u.2).1⟩,fun {u v} e => (eq u v).mpr e⟩
    exact ht.isAcyclic.comap g (fun _ _ h => Subtype.ext (congrArg (fun a : ↥(T : Set α) => a.val) h))


variable [Fintype α]

private lemma plain (s : Region G C S) (ht : ((frame G C S).induce (T : Set α)).IsTree)
    (hn : ¬(T ∩ C).Nonempty) : T.card ≤ largestInducedTreeSize G := by
  obtain ⟨H,hle,hsize,hcl,hedge⟩ := s.fill
  have ho (x : ↥(T : Set α)) : x.val ∉ C := fun h => hn ⟨_,mem_inter.mpr ⟨x.2,h⟩⟩
  have eq : (frame G C S).induce (T : Set α) = H.induce (T : Set α) := by
    ext a b
    change (frame G C S).Adj a.val b.val ↔ H.Adj a.val b.val
    rw [away (ho a) (ho b)]
    constructor
    · exact fun h => h.elim (fun e => hle e) fun ⟨hne,h1,h2⟩ => hcl h1 h2 hne
    · intro e
      apply or_iff_not_imp_left.mpr
      intro h
      obtain ⟨h1,h2⟩ := hedge _ _ e h
      exact ⟨e.ne,(mem_union.mp h1).resolve_left (ho a),(mem_union.mp h2).resolve_left (ho b)⟩
  rw [eq] at ht
  exact (card_le_largestInducedTreeSize ht).trans hsize

/-- Retaining r markers is safe if every boundary vertex supports
a branch with at least r vertices in the region. -/
theorem tree_bound (s : Region G C S) {r : ℕ} (hr : Branches G C S r)
    (ht : ((frame G C S).induce (T : Set α)).IsTree)
    (hc : (T ∩ C).card ≤ r) : T.card ≤ largestInducedTreeSize G := by
  by_cases hl : 2 ≤ T.card
  · by_cases hm : (T ∩ C).Nonempty
    · obtain ⟨x,hx,hxs,hu⟩ := s.unique_root ht hm hl
      obtain ⟨B,hb,hsize,hb'⟩ := hr x hxs
      let A := T \ C
      have hxc : x ∉ C := fun h => s.off h hxs
      have hxa : x ∈ A := mem_sdiff.mpr ⟨hx,hxc⟩
      have hp : (G.induce ((insert x (A.erase x) : Finset α) : Set α)).IsTree := by
        rw [insert_erase hxa]
        exact s.prune ht hx hxs hu
      have hsep (a) (ha : a ∈ A.erase x) (b) (h : b ∈ B) (e : G.Adj a b) : False := by
        obtain ⟨hne,ha'⟩ := mem_erase.mp ha
        obtain ⟨hat,hac⟩ := mem_sdiff.mp ha'
        exact hne (hu a hat ((mem_union.mp (s.close b (hb h) a e.symm)).resolve_left hac))
      have hg := glue_at hp hb' (notMem_erase _ _) (fun h => hxc (hb h)) hsep
      rw [← insert_union,insert_erase hxa] at hg
      have hd : Disjoint A B := disjoint_left.mpr fun _ ha h => (mem_sdiff.mp ha).2 (hb h)
      have h := card_le_largestInducedTreeSize hg
      rw [card_union_of_disjoint hd] at h
      have : A.card + (T ∩ C).card = T.card := card_sdiff_add_card_inter T C
      omega
    · exact s.plain ht hm
  obtain ⟨x,_⟩ := s.nonempty
  have := card_le_largestInducedTreeSize (isTree_induce_singleton G x)
  rw [card_singleton] at this
  omega

theorem tree_size (s : Region G C S) (hu : (reduced G C S U).Connected)
    (hr : Branches G C S (U ∩ C).card) :
    largestInducedTreeSize (reduced G C S U) ≤ largestInducedTreeSize G := by
  obtain ⟨T,hs,he,ht⟩ := attain_induced_tree (frame G C S) U hu
  rw [← he]
  exact s.tree_bound hr ht (card_le_card (inter_subset_inter_right hs))

end WOW199.Region
