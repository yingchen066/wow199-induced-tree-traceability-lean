/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.PairPacking

/-!
# Moving triples to unused anchors

Reserve the endpoints of triples whose centers have at most one
neighbor among unused anchors. Any other pair of anchors can be
freed, by relocating at most two triples.
-/

@[expose] public section
namespace WOW199
open Finset SimpleGraph
namespace AnchoredPaths
variable {α : Type*} [DecidableEq α] {G : SimpleGraph α}
  {R T I L : Finset α}

private lemma hit {a b : α} (A T : Finset α) (ha : a ∉ T) (hb : b ∉ T)
    (h : ¬ (a ∉ A ∧ b ∉ A)) :
    (A ∩ T).card + 1 ≤ (A ∩ insert a (insert b T)).card := by
  have aux (x : α) (hx : x ∈ A) (hxt : x ∉ T) (hxin : x ∈ insert a (insert b T)) :
      (A ∩ T).card + 1 ≤ (A ∩ insert a (insert b T)).card := by
    have hs : insert x (A ∩ T) ⊆ A ∩ insert a (insert b T) := by
      intro v hv
      simp only [mem_inter,mem_insert] at *
      grind
    rw [← card_insert_of_notMem (show x ∉ A ∩ T from fun e => hxt (mem_inter.mp e).2)]
    exact card_le_card hs
  by_cases hh : a ∈ A
  · exact aux a hh ha (by simp)
  · exact aux b (by tauto) hb (by simp)

open scoped Classical in
/-- A weak center has fewer than two free neighbors. -/
noncomputable def weak (G : SimpleGraph α) (F R : Finset α) : Finset α :=
  R.filter fun x => (F.filter (G.Adj x)).card ≤ 1

theorem movable (p : Packed G R T) (F : Finset α) (hd : Disjoint T F) :
    ∃ B ⊆ T, B.card = 2 * (weak G F R).card ∧
      ∀ A : Finset α, A.card ≤ 2 → Disjoint A B →
        ∃ T', Packed G R T' ∧ T' ⊆ T ∪ F ∧ Disjoint A T' ∧
          (T' ∩ F).card ≤ (A ∩ T).card := by
  classical
  induction p with
  | empty => exact ⟨∅,Subset.rfl,by simp [weak],fun _ _ _ =>
      ⟨∅,.empty,empty_subset _,by simp,by simp⟩⟩
  | @add R T x a b p hx ha hb hab e₁ e₂ ih =>
    obtain ⟨haf,hdf⟩ := disjoint_insert_left.mp hd
    obtain ⟨hbf,hdt⟩ := disjoint_insert_left.mp hdf
    obtain ⟨B,hB,hsize,hmove⟩ := ih hdt
    let D := if (F.filter (G.Adj x)).card ≤ 1 then insert a (insert b B) else B
    have hBD : B ⊆ D := by unfold D; split <;> grind
    refine ⟨D,?_,?_,?_⟩
    · unfold D; split <;> grind
    · rw [weak,filter_insert]
      change D.card = 2 * (if _ then insert x (weak G F R) else weak G F R).card
      unfold D
      split
      · have haB : a ∉ B := fun h => ha (hB h)
        have hbB : b ∉ B := fun h => hb (hB h)
        have hxW : x ∉ weak G F R := fun h => hx (mem_filter.mp h).1
        rw [card_insert_of_notMem (by simp [hab,haB]),card_insert_of_notMem hbB,
          card_insert_of_notMem hxW,hsize]
        omega
      · exact hsize
    intro A hA hAD
    obtain ⟨T',pt,ht',hdt',htc⟩ := hmove A hA (hAD.mono_right hBD)
    have hsub : T' ⊆ insert a (insert b T) ∪ F := by
      intro v hv; have := ht' hv; simp only [mem_union,mem_insert] at *; tauto
    by_cases hkeep : a ∉ A ∧ b ∉ A
    · have hat : a ∉ T' := fun h => (mem_union.mp (ht' h)).elim ha haf
      have hbt : b ∉ T' := fun h => (mem_union.mp (ht' h)).elim hb hbf
      refine ⟨_,pt.add hx hat hbt hab e₁ e₂,insert_subset (by simp)
        (insert_subset (by simp) hsub),?_,?_⟩
      · exact disjoint_insert_right.mpr ⟨hkeep.1,disjoint_insert_right.mpr ⟨hkeep.2,hdt'⟩⟩
      · have he : insert a (insert b T') ∩ F = T' ∩ F := by
          ext v; simp only [mem_insert,mem_inter]; grind
        rw [he]
        exact htc.trans (card_le_card (by
          intro v hv; simp only [mem_insert,mem_inter] at *; tauto))
    have hbig : 2 ≤ (F.filter (G.Adj x)).card := by
      by_contra! h
      have he : D = insert a (insert b B) := ite_eq_left (by omega)
      rw [he,disjoint_insert_right,disjoint_insert_right] at hAD
      exact hkeep ⟨hAD.1,hAD.2.1⟩
    have hhit := hit A T ha hb hkeep
    let U := (T' ∩ F) ∪ (A ∩ F)
    let W := F.filter (G.Adj x) \ U
    have hcount : (A ∩ insert a (insert b T)).card ≤ W.card + (A ∩ T).card := by
      have hs : (A ∩ insert a (insert b T)) ∪ (A ∩ F) ⊆ A := union_subset
        inter_subset_left inter_subset_left
      have hh := card_le_card hs
      rw [card_union_of_disjoint (hd.mono inter_subset_right inter_subset_right)] at hh
      have hU : U.card ≤ (T' ∩ F).card + (A ∩ F).card := card_union_le _ _
      have := card_sdiff_add_card_inter (F.filter (G.Adj x)) U
      have := card_le_card (inter_subset_right (s₁ := F.filter (G.Adj x)) (s₂ := U))
      unfold W
      omega
    have fresh (v) (hv : v ∈ F.filter (G.Adj x) \ U) :
        v ∉ T' ∧ v ∉ A ∧ v ∈ F ∧ G.Adj x v := by
      obtain ⟨h1,h2⟩ := mem_sdiff.mp hv
      obtain ⟨h3,h4⟩ := mem_filter.mp h1
      exact ⟨fun e => h2 (mem_union_left _ (mem_inter.mpr ⟨e,h3⟩)),
        fun e => h2 (mem_union_right _ (mem_inter.mpr ⟨e,h3⟩)),h3,h4⟩
    have hsol (u : α) (hu : u ∈ insert a (insert b T)) (huA : u ∉ A)
        (hut : u ∉ T') (huf : u ∉ F) (ex : G.Adj x u) :
        ∃ Q, Packed G (insert x R) Q ∧ Q ⊆ insert a (insert b T) ∪ F ∧ Disjoint A Q ∧
          (Q ∩ F).card ≤ (A ∩ insert a (insert b T)).card := by
      obtain ⟨i,hi⟩ := card_pos.mp (show 0 < W.card by omega)
      obtain ⟨hit',hia,hif,hix⟩ := fresh i hi
      have hui : u ≠ i := fun h => huf (h ▸ hif)
      refine ⟨_,pt.add hx hut hit' hui ex hix,insert_subset (mem_union_left _ hu)
        (insert_subset (mem_union_right _ hif) hsub),?_,?_⟩
      · exact disjoint_insert_right.mpr ⟨huA,disjoint_insert_right.mpr ⟨hia,hdt'⟩⟩
      · rw [insert_inter_of_notMem huf,insert_inter_of_mem hif]
        exact (card_insert_le _ _).trans (by omega)
    by_cases h₁ : a ∈ A
    · by_cases h₂ : b ∈ A
      · have hh : (A ∩ insert a (insert b T)).card = (A ∩ T).card + 2 := by
          rw [inter_comm,insert_inter_of_mem h₁,insert_inter_of_mem h₂,
            card_insert_of_notMem (by simp [hab,ha]),card_insert_of_notMem (by simp [hb]),
            inter_comm]
        obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (show 1 < W.card by omega)
        obtain ⟨hit',hia,hif,hix⟩ := fresh i hi
        obtain ⟨hjt',hja,hjf,hjx⟩ := fresh j hj
        refine ⟨_,pt.add hx hit' hjt' hij hix hjx,insert_subset (mem_union_right _ hif)
          (insert_subset (mem_union_right _ hjf) hsub),?_,?_⟩
        · exact disjoint_insert_right.mpr ⟨hia,disjoint_insert_right.mpr ⟨hja,hdt'⟩⟩
        · rw [insert_inter_of_mem hif,insert_inter_of_mem hjf]
          have := card_insert_le i (insert j (T' ∩ F))
          have := card_insert_le j (T' ∩ F)
          omega
      · exact hsol b (by simp) h₂ (fun h => (mem_union.mp (ht' h)).elim hb hbf) hbf e₂
    · exact hsol a (by simp) h₁ (fun h => (mem_union.mp (ht' h)).elim ha haf) haf e₁

open scoped Classical in
/-- A packing that cannot grow by one imposes two simultaneous degree
bounds on each unused center. -/
theorem no_extension (p : Packed G R T) (hr : R ⊆ L) (ht : T ⊆ I)
    (hno : ∀ R' T', Packed G R' T' → R' ⊆ L → T' ⊆ I → R'.card ≠ R.card + 1)
    (x) (hx : x ∈ L \ R) :
    ((I \ T).filter (G.Adj x)).card ≤ 1 ∧
      (I.filter (G.Adj x)).card ≤ 2*(weak G (I \ T) R).card+1 := by
  classical
  obtain ⟨B,hB,hsize,hmove⟩ := movable p (I \ T) disjoint_sdiff
  have hsmall : (I.filter (G.Adj x) \ B).card ≤ 1 := by
    by_contra! h
    obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp h
    obtain ⟨ha',han⟩ := mem_sdiff.mp ha
    obtain ⟨hb',hbn⟩ := mem_sdiff.mp hb
    obtain ⟨T',p',ht',hd,_⟩ := hmove {a,b} (by rw [card_pair hab]) (by simp [han,hbn])
    obtain ⟨hax,htb⟩ := disjoint_insert_left.mp hd
    have hbx := disjoint_left.mp htb (mem_singleton_self _)
    rw [union_sdiff_of_subset ht] at ht'
    obtain ⟨hxL,hxR⟩ := mem_sdiff.mp hx
    exact hno _ _ (p'.add hxR hax hbx hab (mem_filter.mp ha').2 (mem_filter.mp hb').2)
      (insert_subset hxL hr) (insert_subset (mem_filter.mp ha').1
        (insert_subset (mem_filter.mp hb').1 ht')) (card_insert_of_notMem hxR)
  constructor
  · refine (card_le_card ?_).trans hsmall
    intro v hv
    obtain ⟨h,hv⟩ := mem_filter.mp hv
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp h).1,hv⟩,fun e => (mem_sdiff.mp h).2 (hB e)⟩
  · have := card_sdiff_add_card_inter (I.filter (G.Adj x)) B
    have := card_le_card (inter_subset_right (s₁ := I.filter (G.Adj x)) (s₂ := B))
    omega

end AnchoredPaths
end WOW199
