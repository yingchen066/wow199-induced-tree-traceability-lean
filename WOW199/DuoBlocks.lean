/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WOW199.DuoSpacing
public import WOW199.OutsideCount

/-!
# Counting both kinds of contacts of the shorter path

Each contact uses two positions. A contact common to the two
endpoints can use up to four. At a transition between the two
kinds of contacts we can use an additional m-3 positions.
-/

@[expose] public section
namespace WOW199.DuoSpacing
open Finset

variable {m n : ℕ} {U V : Finset ℕ}

private lemma transition (s : Ordered U V m n) {a b : ℕ} (ha : a ∈ U)
    (hb : b ∈ V) (hab : a < b) :
    ∃ z ∈ U ∪ V, (∃ i ∈ U ∪ V, z < i) ∧
      ∀ i ∈ U ∪ V, z < i → z + m < i := by
  let W := V.filter (a < ·)
  have hw : W.Nonempty := ⟨b,mem_filter.mpr ⟨hb,hab⟩⟩
  let j := W.min' hw
  obtain ⟨hj,haj⟩ := mem_filter.mp (W.min'_mem hw)
  let T := U.filter (· < j)
  have ht : T.Nonempty := ⟨a,mem_filter.mpr ⟨ha,haj⟩⟩
  let z := T.max' ht
  obtain ⟨hz,hzj⟩ := mem_filter.mp (T.max'_mem ht)
  have haz : a ≤ z := le_max' _ _ (mem_filter.mpr ⟨ha,haj⟩ : a ∈ T)
  refine ⟨z,mem_union_left _ hz,⟨j,mem_union_right _ hj,hzj⟩,?_⟩
  intro i hi hzi
  refine (s.sep z hz j hj hzj).trans_le ?_
  rcases mem_union.mp hi with h|h
  · exact le_of_not_gt fun hij => hzi.not_ge
      (le_max' T _ (mem_filter.mpr ⟨h,hij⟩))
  · exact min'_le W _ (mem_filter.mpr ⟨h,haz.trans_lt hzi⟩)

private lemma place (s : Ordered U V m n) (s' : Ordered V U m n)
    (hu : 2 ≤ U.card) (hv : 2 ≤ V.card) :
    ∃ z ∈ U ∪ V, (∃ i ∈ U ∪ V, z < i) ∧
      ∀ i ∈ U ∪ V, z < i → z + m < i := by
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < V.card by omega)
  obtain ⟨a,ha,hab⟩ := exists_mem_ne hu b
  rcases hab.lt_or_gt with h|h
  · exact transition s ha hb h
  · rw [union_comm]
    exact transition s' hb ha h

private lemma weight (s : Ordered U V m n) (s' : Ordered V U m n)
    (hu : 2 ≤ U.card) (hv : 2 ≤ V.card)
    (hh : ∀ i ∈ U ∪ V, i+1 ∉ U ∪ V) (t r : ℕ) (he : t+r+1 = m) :
    2*(U ∪ V).card + t*(U ∩ V).card + r + 2*m ≤ n+1+t := by
  obtain ⟨z,hz,⟨a,ha,hza⟩,hstep⟩ := place s s' hu hv
  let w (i : ℕ) := 2 + (if i ∈ U ∩ V then t else 0) + (if i = z then r else 0)
  have bound (i : ℕ) (hi : i ∈ U ∪ V) : m ≤ i ∧ i+m < n :=
    (mem_union.mp hi).elim (s.left i) (s.right i)
  have big (i : ℕ) : w i ≤ m+1 := by unfold w; split_ifs <;> omega
  have siz (i : ℕ) (hi : i ∈ U ∪ V) : m ≤ i ∧ i+w i ≤ n+1+t-m := by
    obtain ⟨h1,h2⟩ := bound i hi
    refine ⟨h1,?_⟩
    by_cases h : i = z
    · have := hstep a ha hza
      have := bound a ha
      have := big i
      omega
    · unfold w
      split_ifs <;> omega
  have gap (i : ℕ) (hi : i ∈ U ∪ V) (j : ℕ) (hj : j ∈ U ∪ V) (h : i < j) :
      i+w i ≤ j := by
    have hb := big i
    by_cases heq : i = z
    · subst i
      have := hstep j hj h
      omega
    by_cases hd : i ∈ U ∩ V
    · obtain ⟨h1,h2⟩ := mem_inter.mp hd
      have h3 : i+m < j := (mem_union.mp hj).elim (fun h' => s'.sep i h2 j h' h)
        (fun h' => s.sep i h1 j h' h)
      omega
    have hne : i+1 ≠ j := fun h' => hh i hi (h' ▸ hj)
    simp only [w,ite_eq_right hd,ite_eq_right heq]
    omega
  have hsz := s.room
  have hx := OutsideCount.pack w (by omega) siz gap
  have hsum : (∑ i ∈ U ∪ V, w i) =
      2*(U ∪ V).card + t*(U ∩ V).card + r := by
    have hfilter : (U ∪ V).filter (· ∈ U ∩ V) = U ∩ V := by
      ext i
      simp only [mem_filter,mem_inter,mem_union]
      tauto
    simp only [w,sum_add_distrib,sum_ite_eq' _ z,ite_eq_left hz,← sum_filter,
      hfilter,sum_const,smul_eq_mul,mul_comm]
  rw [hsum] at hx
  omega

theorem Ordered.blocks (s : Ordered U V m n) (s' : Ordered V U m n)
    (hu : 2 ≤ U.card) (hv : 2 ≤ V.card)
    (hh : ∀ i ∈ U ∪ V, i+1 ∉ U ∪ V) (hm : 3 ≤ m) :
    2*(U.card+V.card)+3*m ≤ n+6 := by
  have hsum := card_union_add_card_inter U V
  have hw := weight s s' hu hv hh 2 (m-3) (by omega)
  omega

private lemma short_count (A : Finset ℕ) (V : Finset ℕ) (hv : V ⊆ A) (k : ℕ)
    (ha : k ≤ A.card) (hk : k ≤ V.card+1) :
    ((A \ V).filter (fun i => i+2 ∈ A \ V)).card + k ≤ A.card := by
  by_cases h : (A \ V).Nonempty
  · have hl : (A \ V).filter (fun i => i+2 ∈ A \ V) ⊂ A \ V := by
      refine ⟨filter_subset ..,fun hx => ?_⟩
      have he := (mem_filter.mp (hx ((A \ V).max'_mem h))).2
      have := le_max' _ _ he
      omega
    have := card_lt_card hl
    rw [card_sdiff_of_subset hv] at this
    omega
  · simpa [not_nonempty_iff_eq_empty.mp h]

/-- For two vertices, each gap of one point is charged to a
nonfinal occurrence of a contact seeing only one endpoint. -/
theorem Ordered.two (s : Ordered U V 2 n) (s' : Ordered V U 2 n)
    (hh : ∀ i ∈ U ∪ V, i+1 ∉ U ∪ V) {k : ℕ} (he : 1 ≤ k)
    (hu : k ≤ U.card+1) (hv : k ≤ V.card+1) (ha : k ≤ (U ∪ V).card) :
    3*k+2 ≤ n := by
  let A := U ∪ V
  have hb (i) (hi : i ∈ A) : 2 ≤ i ∧ i+2 < n :=
    (mem_union.mp hi).elim (s.left i) (s.right i)
  have hg (i) (hi : i ∈ A) (j) (hj : j ∈ A) (hij : i < j) : i+(2-1) < j := by
    have : i+1 ≠ j := fun h' => hh i hi (h' ▸ hj)
    omega
  have h := OutsideCount.shortest_gaps 2 le_rfl (card_pos.mp (he.trans ha)) hb hg
  let T (B : Finset ℕ) := B.filter fun i => i+2 ∈ B
  have hsub : T A ⊆ T (A \ U) ∪ T (A \ V) := by
    intro i hi
    obtain ⟨h1,h2⟩ := mem_filter.mp hi
    have h3 (h : i ∈ U) (h' : i+2 ∈ V) : False := by
      have := s.sep i h _ h' (by omega)
      omega
    have h4 (h : i ∈ V) (h' : i+2 ∈ U) : False := by
      have := s'.sep i h _ h' (by omega)
      omega
    simp only [T,mem_union,mem_filter,mem_sdiff]
    have := mem_union.mp h1
    have := mem_union.mp h2
    tauto
  have hle := (card_le_card hsub).trans (card_union_le _ _)
  have hu' := short_count A U subset_union_left k ha hu
  have hv' := short_count A V subset_union_right k ha hv
  unfold T A at *
  omega

end WOW199.DuoSpacing
