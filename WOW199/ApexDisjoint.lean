/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.ApexBridge

/-!
# A large side rules out disjoint neighborhoods

An uncovered column must be adjacent to all neighbors of z on the
opposite side except the two chosen rows. Applying this rule twice
would place a whole row and the uncovered column in the neighborhood
of z, which violates the double-star bound.
-/

@[expose] public section
namespace WOW199.Apex
open SimpleGraph Finset
variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
  {k : ℕ} {z x y w b : α} {A B : Finset α}
namespace Sides

lemma uncovered (s : Sides G k z A B) (hx : x ∈ A) (hy : y ∈ A)
    (hd : Disjoint (N G B x) (N G B y)) (hb : b ∈ B)
    (hx' : b ∉ N G B x) (hy' : b ∉ N G B y) :
    G.Adj z b ∧ insert x (insert y (N G A b)) = N G A z := by
  obtain ⟨hcx,ezx⟩ := s.miss hx hy hd
  have ezy := (s.miss hy hx hd.symm).2
  have hk := s.pos
  have hxy : x ≠ y := by
    rintro rfl
    rw [show N G B x = ∅ from disjoint_self.mp hd,card_empty] at hcx
    omega
  have hxb : x ∉ N G A b := fun h => hx' (mem_N.mpr ⟨hb,(mem_N.mp h).2.symm⟩)
  have hyb : y ∉ N G A b := fun h => hy' (mem_N.mpr ⟨hb,(mem_N.mp h).2.symm⟩)
  have hsub : insert x (insert y (N G A b)) ⊆ N G A z := by
    refine insert_subset (mem_N.mpr ⟨hx,ezx⟩) (insert_subset (mem_N.mpr ⟨hy,ezy⟩) ?_)
    intro u hu
    obtain ⟨ha,he⟩ := mem_N.mp hu
    refine mem_N.mpr ⟨ha,?_⟩
    by_cases h : Disjoint (N G B x) (N G B u)
    · exact (s.miss ha hx h.symm).2
    by_cases h' : Disjoint (N G B y) (N G B u)
    · exact (s.miss ha hy h'.symm).2
    have := (s.bridge hx hy ha hd h h').2.2 (mem_N.mpr ⟨hb,he.symm⟩)
    exact ((mem_union.mp this).elim hx' hy').elim
  have hc : (insert x (insert y (N G A b))).card = (N G A b).card + 2 := by
    rw [card_insert_of_notMem (by simp [hxy,hxb]),card_insert_of_notMem hyb]
  have := card_le_card hsub
  have := s.flip.upper z
  have hl := s.flip.lower hb
  split at hl
  · exact ⟨by assumption,eq_of_subset_of_card_le hsub (by omega)⟩
  · omega

private lemma outer (s : Sides G k z A B) (hx : x ∈ A) (hy : y ∈ A)
    (hd : Disjoint (N G B x) (N G B y)) (hb : 2*k-1 ≤ B.card) :
    ∃ b ∈ B, b ∉ N G B x ∧ b ∉ N G B y := by
  have hk := s.pos
  have he := (s.miss hx hy hd).1
  have he' := (s.miss hy hx hd.symm).1
  have hlt : (N G B x ∪ N G B y).card < B.card := by
    rw [card_union_of_disjoint hd]; omega
  obtain ⟨b,hb,h⟩ := not_subset.mp (show ¬ B ⊆ N G B x ∪ N G B y from
    fun h => (not_lt_of_ge (card_le_card h)) hlt)
  exact ⟨b,hb,fun e => h (mem_union_left _ e),fun e => h (mem_union_right _ e)⟩

lemma overlap (s : Sides G k z A B) (hx : x ∈ A) (he : G.Adj z x)
    (hsmall : (N G B x).card = k-1) :
    (N G B z).card ≤ 2*((N G B z) ∩ (N G B x)).card+1 := by
  have hd := s.apex_diff hx he
  have h1 := card_sdiff_add_card_inter (N G B z) (N G B x)
  have h2 := card_sdiff_add_card_inter (N G B x) (N G B z)
  rw [inter_comm] at h2
  omega

private lemma unique_outer (s : Sides G k z A B) (hx : x ∈ A) (hy : y ∈ A)
    (hd : Disjoint (N G B x) (N G B y)) :
    (B \ (N G B x ∪ N G B y)).card ≤ 1 := by
  obtain ⟨hcx,he⟩ := s.miss hx hy hd
  obtain ⟨hcy,he'⟩ := s.miss hy hx hd.symm
  have h1 := s.overlap hx he hcx
  have h2 := s.overlap hy he' hcy
  have hsub : B \ (N G B x ∪ N G B y) ⊆ N G B z \ (N G B x ∪ N G B y) := by
    intro v hv
    obtain ⟨hv,h⟩ := mem_sdiff.mp hv
    have hh := s.uncovered hx hy hd hv (fun e => h (mem_union_left _ e))
      (fun e => h (mem_union_right _ e))
    exact mem_sdiff.mpr ⟨mem_N.mpr ⟨hv,hh.1⟩,h⟩
  have h3 := card_sdiff_add_card_inter (N G B z) (N G B x ∪ N G B y)
  rw [inter_union_distrib_left,card_union_of_disjoint
    (hd.mono inter_subset_right inter_subset_right)] at h3
  have := card_le_card hsub
  omega

private lemma third (s : Sides G k z A B) (hx : x ∈ A) (hy : y ∈ A)
    (hd : Disjoint (N G B x) (N G B y)) (hbig : 2*k-1 ≤ B.card)
    (hb : b ∈ B) (hx' : b ∉ N G B x) (hy' : b ∉ N G B y)
    (hw : w ∈ A) (ew : G.Adj b w)
    (hxw : Disjoint (N G B x) (N G B w)) : False := by
  obtain ⟨c,hc,hcx,hcw⟩ := s.outer hx hw hxw hbig
  have hcy : c ∈ N G B y := by
    by_contra h
    have he := card_le_one.mp (s.unique_outer hx hy hd) b
      (mem_sdiff.mpr ⟨hb,fun e => (mem_union.mp e).elim hx' hy'⟩) c
      (mem_sdiff.mpr ⟨hc,fun e => (mem_union.mp e).elim hcx h⟩)
    exact hcw (he ▸ mem_N.mpr ⟨hb,ew.symm⟩)
  obtain ⟨ezb,he⟩ := s.uncovered hx hy hd hb hx' hy'
  obtain ⟨_,he'⟩ := s.uncovered hx hw hxw hc hcx hcw
  have hsub : insert b (N G B x) ⊆ N G B z \ N G B y := by
    refine insert_subset (mem_sdiff.mpr ⟨mem_N.mpr ⟨hb,ezb⟩,hy'⟩) ?_
    intro v hv
    have hvB := (mem_N.mp hv).1
    have hbd : Disjoint (N G A b) (N G A v) := by
      apply Finset.disjoint_left.mpr
      intro u hu huv
      have huv' := mem_N.mpr ⟨hvB,(mem_N.mp huv).2.symm⟩
      have hnx : u ≠ x := by
        rintro rfl; exact hx' (mem_N.mpr ⟨hb,(mem_N.mp hu).2.symm⟩)
      have hnw : u ≠ w := fun e => Finset.disjoint_left.mp hxw hv (e ▸ huv')
      have hz : u ∈ insert x (insert w (N G A c)) := by
        rw [he',← he]
        exact mem_insert_of_mem (mem_insert_of_mem hu)
      have huc := (mem_insert.mp ((mem_insert.mp hz).resolve_left hnx)).resolve_left hnw
      have huA := (mem_N.mp hu).1
      have hxU := not_disjoint_iff.mpr ⟨v,hv,huv'⟩
      have hyU := not_disjoint_iff.mpr ⟨c,hcy,mem_N.mpr ⟨hc,(mem_N.mp huc).2.symm⟩⟩
      have hh := (s.bridge hx hy huA hd hxU hyU).2.2 (mem_N.mpr ⟨hb,(mem_N.mp hu).2.symm⟩)
      exact (mem_union.mp hh).elim hx' hy'
    exact mem_sdiff.mpr ⟨mem_N.mpr ⟨hvB,(s.flip.miss hvB hb hbd.symm).2⟩,
      Finset.disjoint_left.mp hd hv⟩
  have hle := card_le_card hsub
  rw [card_insert_of_notMem hx',(s.miss hx hy hd).1] at hle
  obtain ⟨hcy',ezy⟩ := s.miss hy hx hd.symm
  have hu := s.upper z
  have := s.pos
  have := s.apex_diff hy ezy
  have h1 := card_sdiff_add_card_inter (N G B y) (N G B z)
  have h2 := card_sdiff_add_card_inter (N G B z) (N G B y)
  rw [inter_comm] at h1
  omega

theorem large_side_meets (s : Sides G k z A B) (hbig : 2*k-1 ≤ B.card)
    (hx : x ∈ A) (hy : y ∈ A) : ¬ Disjoint (N G B x) (N G B y) := by
  intro hd
  obtain ⟨b,hb,hx',hy'⟩ := s.outer hx hy hd hbig
  have := s.flip.low hb
  have := s.pos
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (N G A b).card by omega)
  obtain ⟨hw,ew⟩ := mem_N.mp hw
  by_cases hxw : Disjoint (N G B x) (N G B w)
  · exact s.third hx hy hd hbig hb hx' hy' hw ew hxw
  by_cases hyw : Disjoint (N G B y) (N G B w)
  · exact s.third hy hx hd.symm hbig hb hy' hx' hw ew hyw
  have hh := (s.bridge hx hy hw hd hxw hyw).2.2 (mem_N.mpr ⟨hb,ew.symm⟩)
  exact (mem_union.mp hh).elim hx' hy'

end Sides
end WOW199.Apex
