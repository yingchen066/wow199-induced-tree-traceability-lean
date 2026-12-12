/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.EqualityEdge

/-!
# Rows of size k−1 missing a full row

Such a row splits the full rows into those meeting it and those avoiding
it. Two different splits would either force a common set of columns on
every large row, or leave two columns whose incidence requirements
exceed the total degree deficit.
-/

@[expose] public section

namespace WOW199.Equality
open Finset TightCut TightCut.Large
open scoped Classical

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
variable {M : X → Finset Y} {k r : ℕ}

structure Extreme (M : X → Finset Y) (k : ℕ) (y : X) : Prop where
  miss : y ∈ bad M k
  size : (M y).card + 1 = k

namespace Rows

variable (h : Rows M k r) {x y z v w : X}
include h

lemma met (hy : Extreme M k y) : ∃ z ∈ big M k, ¬ Disjoint (M z) (M y) := by
  obtain ⟨x,hx,hd⟩ := in_bad.mp hy.miss
  exact h.witness _ hx _ hd hy.size

lemma cross_full (hy : Extreme M k y) (hv : k ≤ (M v).card)
    (hd : ¬ Disjoint (M v) (M y)) : v ∈ big M k := by
  obtain ⟨x,hx,hxy⟩ := in_bad.mp hy.miss
  have hxv : ¬ Disjoint (M x) (M v) := fun hg => (h.far _ hx _ hg).not_ge hv
  have := h.bridge _ hx y v hxy hxv (fun hg => hd hg.symm)
  have := hy.size
  have := h.upper v
  exact in_big.mpr (by omega)

lemma split_row (hy : Extreme M k y) (hz : z ∈ big M k)
    (hzy : ¬ Disjoint (M z) (M y)) :
    2*(M z ∩ M y).card = k ∧ 2*(M z \ M y).card = k+2 := by
  obtain ⟨x,hx,hxy⟩ := in_bad.mp hy.miss
  have hs : M z ∩ M x ⊆ M z \ M y := by
    intro c hc
    exact mem_sdiff.mpr ⟨(mem_inter.mp hc).1,
      disjoint_left.mp hxy (mem_inter.mp hc).2⟩
  have := h.near z hz y hzy
  have := hy.size
  have := h.full_meet hz hx
  have := card_le_card hs
  have := card_inter_add_card_sdiff (M z) (M y)
  have := in_big.mp hz
  omega

lemma contains (hy : Extreme M k y) (hz : z ∈ big M k)
    (hzy : ¬ Disjoint (M z) (M y)) (hv : k ≤ (M v).card)
    (hvy : Disjoint (M v) (M y)) : M z \ M y ⊆ M v := by
  have hs : M z ∩ M v ⊆ M z \ M y := by
    intro c hc
    exact mem_sdiff.mpr ⟨(mem_inter.mp hc).1, disjoint_left.mp hvy (mem_inter.mp hc).2⟩
  have hn := h.near z hz v (fun hd => (h.far _ hz _ hd).not_ge hv)
  have := (h.split_row hy hz hzy).2
  have he : M z ∩ M v = M z \ M y := eq_of_subset_of_card_le hs (by omega)
  rw [← he]
  exact inter_subset_right

private lemma common_impossible (hr : 1 ≤ r) (U : Finset Y) (hu : 3 ≤ U.card)
    (hs : ∀ v, k ≤ (M v).card → U ⊆ M v) : False := by
  have hpt : ∀ v, U.card ≤ (U ∩ M v).card + (if v ∈ low M k then U.card else 0) := by
    intro v
    by_cases hv : k ≤ (M v).card
    · rw [inter_eq_left.mpr (hs v hv)]
      omega
    · rw [ite_eq_left (show v ∈ low M k from mem_filter.mpr ⟨mem_univ _,by omega⟩)]
      omega
  have hh := sum_le_sum (s := univ) fun v _ => hpt v
  rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, sum_const,
    card_univ, h.rows, smul_eq_mul, smul_eq_mul] at hh
  have hl := h.debt_bound ∅ (by simp)
  rw [card_empty] at hl
  have he : 2*E M k ≤ U.card * E M k := Nat.mul_le_mul_right _ (by omega)
  have hr := Nat.mul_pos hr (by omega : 0 < U.card)
  linarith only [h.upper_cols U, hh, Nat.mul_le_mul_right U.card hl, he,hr]

private lemma separate (hr : 1 ≤ r) (hy : Extreme M k y) (hv : Extreme M k v)
    (hz : z ∈ big M k) (hzy : ¬ Disjoint (M z) (M y)) (hzv : Disjoint (M z) (M v))
    (hn : ∀ w ∈ big M k, ¬ Disjoint (M w) (M y) → Disjoint (M w) (M v)) :
    False := by
  obtain ⟨b,hb,hbv⟩ := h.met hv
  have hby : Disjoint (M b) (M y) := by_contra fun hg => hbv (hn b hb hg)
  have hb' : k ≤ (M b).card := by rw [in_big.mp hb]; omega
  have hsub : M z \ M y ⊆ M b \ M v := by
    intro c hc
    exact mem_sdiff.mpr ⟨h.contains hy hz hzy hb' hby hc,
      disjoint_left.mp hzv (mem_sdiff.mp hc).1⟩
  have hsize := (h.split_row hy hz hzy).2
  apply h.common_impossible hr (M z \ M y) (by have := h.hk; omega)
  intro u hu
  by_cases huy : Disjoint (M u) (M y)
  · exact h.contains hy hz hzy hu huy
  · exact hsub.trans (h.contains hv hb hbv hu (hn u (h.cross_full hy hu huy) huy))

private lemma excluded (hy : Extreme M k y) (hv : Extreme M k v)
    (hyv : Disjoint (M y) (M v)) (hz : z ∈ big M k)
    (hzy : ¬ Disjoint (M z) (M y)) (hzv : Disjoint (M z) (M v))
    (hw : w ∈ big M k) (hwy : ¬ Disjoint (M w) (M y))
    (hwv : ¬ Disjoint (M w) (M v)) :
    ∃ c ∈ M y, ∀ u ∈ big M k, c ∉ M u := by
  have hsub : ∀ a b, a ∈ big M k → ¬ Disjoint (M a) (M v) →
      b ∈ big M k → Disjoint (M b) (M v) → M a ∩ M y ⊆ M b ∩ M y := by
    intro a b ha hav hb hbv c hc
    obtain ⟨hca,hcy⟩ := mem_inter.mp hc
    exact mem_inter.mpr ⟨h.contains hv ha hav (by rw [in_big.mp hb]; omega) hbv
      (mem_sdiff.mpr ⟨hca, disjoint_left.mp hyv hcy⟩), hcy⟩
  have hz' := (h.split_row hy hz hzy).1
  have hw' := (h.split_row hy hw hwy).1
  have hlt : (M w ∩ M y).card < (M y).card := by
    have := h.hk
    have := hy.size
    omega
  obtain ⟨c,hcy,hc⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨c,hcy,fun u hu hcu => hc ?_⟩
  have hcu' : c ∈ M u ∩ M y := mem_inter.mpr ⟨hcu,hcy⟩
  have huy : ¬ Disjoint (M u) (M y) := fun hd => disjoint_left.mp hd hcu hcy
  by_cases huv : Disjoint (M u) (M v)
  · have hu' := (h.split_row hy hu huy).1
    rw [eq_of_subset_of_card_le (hsub w u hw hwv hu huv) (by omega)]
    exact hcu'
  · rw [eq_of_subset_of_card_le (hsub w z hw hwv hz hzv) (by omega)]
    exact hsub u z hu huv hz hzv hcu'


lemma same_pattern (hr : 1 ≤ r) (hy : Extreme M k y) (hv : Extreme M k v)
    (hz : z ∈ big M k) (hzy : ¬ Disjoint (M z) (M y)) :
    ¬ Disjoint (M z) (M v) := by
  intro hzv
  have hyv : Disjoint (M y) (M v) := by
    by_contra hn
    have hh := h.bridge z hz v y hzv hzy (fun hd => hn hd.symm)
    have := hy.size
    have := hv.size
    omega
  obtain ⟨w,hw,hwy,hwv⟩ : ∃ w ∈ big M k, ¬ Disjoint (M w) (M y) ∧
      ¬ Disjoint (M w) (M v) := by
    by_contra! hn
    exact h.separate hr hy hv hz hzy hzv hn
  obtain ⟨x,hx,hxy⟩ := in_bad.mp hy.miss
  have hxv : ¬ Disjoint (M x) (M v) := by
    obtain ⟨c,hcw,hcv⟩ := not_disjoint_iff.mp hwv
    have hc : c ∈ M x := h.contains hy hw hwy (by rw [in_big.mp hx]; omega)
      hxy (mem_sdiff.mpr ⟨hcw,disjoint_left.mp hyv.symm hcv⟩)
    exact not_disjoint_iff.mpr ⟨c,hc,hcv⟩
  obtain ⟨c,hcy,hc⟩ := h.excluded hy hv hyv hz hzy hzv hw hwy hwv
  obtain ⟨d,hdv,hd⟩ := h.excluded hv hy hyv.symm hx hxv hxy hw hwv hwy
  have hpt : ∀ u, (if c ∈ M u then 1 else 0) + (if d ∈ M u then 1 else 0) ≤
      debt M k u := by
    intro u
    unfold debt
    by_cases hu : k ≤ (M u).card
    · have hcu : c ∉ M u := fun a => hc u
        (h.cross_full hy hu (not_disjoint_iff.mpr ⟨c,a,hcy⟩)) a
      have hdu : d ∉ M u := fun a => hd u
        (h.cross_full hv hu (not_disjoint_iff.mpr ⟨d,a,hdv⟩)) a
      simp [hcu,hdu]
    by_cases hcu : c ∈ M u
    · by_cases hdu : d ∈ M u
      · have huy : ¬ Disjoint (M y) (M u) := not_disjoint_iff.mpr ⟨c,hcy,hcu⟩
        have hvu : ¬ Disjoint (M v) (M u) := not_disjoint_iff.mpr ⟨d,hdv,hdu⟩
        have hzu : Disjoint (M z) (M u) := by
          by_contra hn
          have := h.bridge z hz v u hzv hn hvu
          have := hv.size
          omega
        have := h.bridge z hz u y hzu hzy (fun hg => huy hg.symm)
        have := hy.size
        split_ifs; omega
      · simp only [ite_eq_left hcu, ite_eq_right hdu]; omega
    · simp only [ite_eq_right hcu]; split <;> omega
  have hh := sum_le_sum (s := univ) fun u _ => hpt u
  rw [sum_add_distrib, sum_boole, sum_boole, Nat.cast_id, Nat.cast_id] at hh
  have := h.lower c
  have := h.lower d
  have := h.reserves
  have := h.full_upper
  omega

lemma scarce (hr : 1 ≤ r) (hy : Extreme M k y) : 3*(low M k).card + E M k < 3*k := by
  obtain ⟨z,hz,hzy⟩ := h.met hy
  apply h.few_low hz
  intro v hd
  have := h.far z hz v hd
  by_contra! hn
  have hv : Extreme M k v := ⟨in_bad.mpr ⟨z,hz,hd⟩,by omega⟩
  exact h.same_pattern hr hy hv hz hzy hd

end Rows
end WOW199.Equality
