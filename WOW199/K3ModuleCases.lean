/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import WOW199.Defs
public import WOW199.K3Structure
public import WOW199.K3FanCover
public import WOW199.K3Assembly
public import WOW199.K3Classification
public import WOW199.K3UniversalTools

/-!
# Module 2: The Six Non-Core Module-Fan Reduction Corollaries (`κ = 3`, `tree(G) ≤ 5`)

Closes all six non-core regimes of `k3_maxNbhd_classification` via one shared Master Lemma
(`k3_fan_kill_of_anchored_leaves`) backed by `k3_module_fan_reduction`, `block_one_and_two_pathCover`,
`multipartite_fan_covers`, `k3_twoPureS1_reduction`, and `k3_no_disjoint_multiLeaf`:

1. `k3_fan_kill_of_anchored_leaves`: Universal anchored-fan reduction template `(H1)–(H5)`.
2. `k3_case5_hasHamiltonianPath`: `m = 4`, 3-of-5 Core (`|I| ≥ 6`).
3. `k3_case6_hasHamiltonianPath`: `m = 4`, `|ℱ₄| = 1` (both 1-Fan and 2-Fan, `|I| ≥ 6`).
4. `k3_case8_hasHamiltonianPath`: `m = 3`, 4-Core (`|I| ≥ 6`).
5. `k3_case9_hasHamiltonianPath`: `m = 3`, `|ℱ₃| = 1` (`|I| ≥ 6`).
6. `k3_case4_exception_hasHamiltonianPath`: `m = 4`, `|ℱ₄| = 2` with multi-leaf exception
   `M(x) = {a₀, b₁, b₂}` (`|I| ≥ 6`).
-/

@[expose] public section

namespace WOW199

open SimpleGraph

/-! ### Section 1: Shared Building Blocks & Universal Anchored-Fan Master Lemma -/

/-- The `S₁`-bucket of an independent-set vertex `b ∈ I`. -/
noncomputable def mcS1 {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (I : Finset α) (b : α) : Finset α :=
  Finset.univ.filter (fun u => u ∉ I ∧ indepNbhd G I u = {b})

/-- The anchored high-fan bucket `{y ∉ I | M(y) = insert b T}`. -/
noncomputable def mcB {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (I T : Finset α) (b : α) : Finset α :=
  Finset.univ.filter (fun y => y ∉ I ∧ indepNbhd G I y = insert b T)

private lemma mem_mcS1 {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {I : Finset α} {b u : α} :
    u ∈ mcS1 G I b ↔ u ∉ I ∧ indepNbhd G I u = {b} := by
  simp [mcS1]

private lemma mem_mcB {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {I T : Finset α} {b y : α} :
    y ∈ mcB G I T b ↔ y ∉ I ∧ indepNbhd G I y = insert b T := by
  simp [mcB]

private lemma mc_adj_of_mem_M {α : Type*} [DecidableEq α]
    {G : SimpleGraph α} {I : Finset α} {v a : α} (h : a ∈ indepNbhd G I v) : G.Adj v a :=
  (mem_indepNbhd.mp h).2

private lemma mc_not_adj_of_not_mem_M {α : Type*} [DecidableEq α]
    {G : SimpleGraph α} {I : Finset α} {v a : α} (haI : a ∈ I) (h : a ∉ indepNbhd G I v) :
    ¬G.Adj v a := fun hadj => h (mem_indepNbhd.mpr ⟨haI, hadj⟩)

private lemma mc_ut2_adj {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I : Finset α} (hIind : G.IsIndepSet (I : Set α))
    {x z : α} (hx : x ∉ I) (hz : z ∉ I) (hxz : x ≠ z) (hadj : G.Adj x z) :
    (indepNbhd G I x \ indepNbhd G I z).card + (indepNbhd G I z \ indepNbhd G I x).card ≤ 3 := by
  have h := (indepNbhd_symmDiff_bounds ht5 hIind hx hz hxz).1
  dsimp only at h
  exact h hadj

private lemma mc_ut2_nonadj {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I : Finset α} (hIind : G.IsIndepSet (I : Set α))
    {x z : α} (hx : x ∉ I) (hz : z ∉ I) (hxz : x ≠ z) (hnadj : ¬G.Adj x z)
    (hinter : (indepNbhd G I x ∩ indepNbhd G I z).Nonempty) :
    (indepNbhd G I x \ indepNbhd G I z).card + (indepNbhd G I z \ indepNbhd G I x).card ≤ 2 := by
  have h := (indepNbhd_symmDiff_bounds ht5 hIind hx hz hxz).2
  dsimp only at h
  exact h hnadj hinter

/-- If `M(x)` and `M(z)` intersect and have symmetric difference `3`, then `G.Adj x z`. -/
private lemma mc_adj_of_symmDiff_three {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I : Finset α} (hIind : G.IsIndepSet (I : Set α))
    {x z : α} (hx : x ∉ I) (hz : z ∉ I)
    (hinter : (indepNbhd G I x ∩ indepNbhd G I z).Nonempty)
    (hsd3 : 3 ≤ (indepNbhd G I x \ indepNbhd G I z).card + (indepNbhd G I z \ indepNbhd G I x).card) :
    G.Adj x z := by
  have hxz : x ≠ z := fun h => by subst h; simp at hsd3
  by_contra hnadj
  have := mc_ut2_nonadj ht5 hIind hx hz hxz hnadj hinter
  omega

/-- If `M(x)` and `M(z)` have symmetric difference `≥ 4`, then `¬G.Adj x z`. -/
private lemma mc_not_adj_of_symmDiff_ge4 {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I : Finset α} (hIind : G.IsIndepSet (I : Set α))
    {x z : α} (hx : x ∉ I) (hz : z ∉ I)
    (hsd4 : 4 ≤ (indepNbhd G I x \ indepNbhd G I z).card + (indepNbhd G I z \ indepNbhd G I x).card) :
    ¬G.Adj x z := by
  intro hadj
  have := mc_ut2_adj ht5 hIind hx hz hadj.ne hadj
  omega

/-- If `M(x)` and `M(z)` intersect, their symmetric difference is at most `3`. -/
private lemma mc_symmDiff_le3_of_inter {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I : Finset α} (hIind : G.IsIndepSet (I : Set α))
    {x z : α} (hx : x ∉ I) (hz : z ∉ I)
    (hinter : (indepNbhd G I x ∩ indepNbhd G I z).Nonempty) :
    (indepNbhd G I x \ indepNbhd G I z).card + (indepNbhd G I z \ indepNbhd G I x).card ≤ 3 := by
  by_cases hxz : x = z
  · subst hxz; simp
  · by_cases hadj : G.Adj x z
    · exact mc_ut2_adj ht5 hIind hx hz hxz hadj
    · exact (mc_ut2_nonadj ht5 hIind hx hz hxz hadj hinter).trans (by omega)

/-- Exact formula for `|M(x) \ M(z)| + |M(z) \ M(x)|` when `M(x) = insert b T`, `T ⊆ M(z)`,
`b ∉ M(z)`, `|M(z) \ T| = 2`: the symmetric difference is `3`! -/
private lemma mc_symmDiff_insert_sub {α : Type*} [DecidableEq α]
    {T Mz : Finset α} {b : α} (hTMz : T ⊆ Mz) (hbMz : b ∉ Mz) (hdiff2 : (Mz \ T).card = 2) :
    ((insert b T) \ Mz).card + (Mz \ insert b T).card = 3 := by
  have h1 : (insert b T) \ Mz = {b} := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | hxT, hxMz⟩
      · rfl
      · exact (hxMz (hTMz hxT)).elim
    · rintro rfl; exact ⟨Or.inl rfl, hbMz⟩
  have h2 : Mz \ insert b T = Mz \ T := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · rintro ⟨hxM, hnot⟩; exact ⟨hxM, fun hxT => hnot (Or.inr hxT)⟩
    · rintro ⟨hxM, hxT⟩; exact ⟨hxM, by rintro (rfl | h); exact hbMz hxM; exact hxT h⟩
  rw [h1, h2, Finset.card_singleton, hdiff2]

/-- Extract two distinct elements from a Finset of cardinality `≥ 2`. -/
private lemma exists_two_of_card_ge2 {α : Type*} [DecidableEq α] {S : Finset α} (h : 2 ≤ S.card) :
    ∃ a₁ ∈ S, ∃ a₂ ∈ S, a₁ ≠ a₂ :=
  Finset.one_lt_card.mp (by omega)

/-- Forbidden 6-tree: 4-star at `z` with leaves `a₁, a₂, q, y` plus pendant `b` at `y`. -/
private lemma no_star4_pendant6 {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {z a₁ a₂ q y b : α}
    (hza1 : G.Adj z a₁) (hza2 : G.Adj z a₂) (hzq : G.Adj z q) (hzy : G.Adj z y) (hyb : G.Adj y b)
    (hna1a2 : ¬G.Adj a₁ a₂) (hna1q : ¬G.Adj a₁ q) (hna1y : ¬G.Adj a₁ y)
    (hna2q : ¬G.Adj a₂ q) (hna2y : ¬G.Adj a₂ y) (hnqy : ¬G.Adj q y)
    (hnbz : ¬G.Adj b z) (hnba1 : ¬G.Adj b a₁) (hnba2 : ¬G.Adj b a₂) (hnbq : ¬G.Adj b q)
    (ha1a2 : a₁ ≠ a₂) (ha1q : a₁ ≠ q) (ha1y : a₁ ≠ y) (ha2q : a₂ ≠ q) (ha2y : a₂ ≠ y) (hqy : q ≠ y)
    (hbz : b ≠ z) (hba1 : b ≠ a₁) (hba2 : b ≠ a₂) (hbq : b ≠ q) : False := by
  have hstar : (G.induce ((insert z ({a₁, a₂, q, y} : Finset α) : Finset α) : Set α)).IsTree :=
    isTree_induce_star z {a₁, a₂, q, y} (fun w hw => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> assumption) (fun u hu v hv hne hadj => by
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
      all_goals first
        | exact hne rfl
        | exact hna1a2 hadj | exact hna1a2 hadj.symm
        | exact hna1q hadj | exact hna1q hadj.symm
        | exact hna1y hadj | exact hna1y hadj.symm
        | exact hna2q hadj | exact hna2q hadj.symm
        | exact hna2y hadj | exact hna2y hadj.symm
        | exact hnqy hadj | exact hnqy hadj.symm)
  have hb_not : b ∉ insert z ({a₁, a₂, q, y} : Finset α) := by
    simp [hbz, hba1, hba2, hbq, hyb.ne.symm]
  have hT6 := isTree_induce_insert_of_unique_adj hstar hb_not (by simp) hyb.symm (fun w hw hbw => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact (hnbz hbw).elim
    · exact (hnba1 hbw).elim
    · exact (hnba2 hbw).elim
    · exact (hnbq hbw).elim
    · rfl)
  have hcard : (insert b (insert z ({a₁, a₂, q, y} : Finset α))).card = 6 := by
    rw [Finset.card_insert_of_notMem hb_not]
    simp [hza1.ne, hza2.ne, hzq.ne, hzy.ne, ha1a2, ha1q, ha1y, ha2q, ha2y, hqy]
  have hle := card_le_largestInducedTreeSize hT6
  omega

/-- Forbidden 6-tree: double star with central edge `y ~ z`, leaves `b, q` at `y`, leaves `a₁, a₂` at `z`. -/
private lemma no_doubleStar6 {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {y z b q a₁ a₂ : α}
    (hyz : G.Adj y z) (hyb : G.Adj y b) (hyq : G.Adj y q) (hza1 : G.Adj z a₁) (hza2 : G.Adj z a₂)
    (hnbq : ¬G.Adj b q) (hna1a2 : ¬G.Adj a₁ a₂)
    (hnbz : ¬G.Adj b z) (hnqz : ¬G.Adj q z) (hnya1 : ¬G.Adj y a₁) (hnya2 : ¬G.Adj y a₂)
    (hnba1 : ¬G.Adj b a₁) (hnba2 : ¬G.Adj b a₂) (hnqa1 : ¬G.Adj q a₁) (hnqa2 : ¬G.Adj q a₂)
    (hbq : b ≠ q) (ha1a2 : a₁ ≠ a₂) (hbz : b ≠ z) (hqz : q ≠ z) (hya1 : y ≠ a₁) (hya2 : y ≠ a₂)
    (hba1 : b ≠ a₁) (hba2 : b ≠ a₂) (hqa1 : q ≠ a₁) (hqa2 : q ≠ a₂) : False := by
  have hT := isTree_induce_doubleStar hyz ({b, q} : Finset α) ({a₁, a₂} : Finset α)
    (by simp [hyb.ne, hyq.ne]) (by simp [hbz.symm, hqz.symm])
    (by simp [hya1, hya2]) (by simp [hza1.ne, hza2.ne])
    (fun w hw => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption)
    (fun w hw => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact fun h => hnbz h.symm
      · exact fun h => hnqz h.symm)
    (fun w hw => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption)
    (fun w hw => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption)
    (fun u hu v hv hne hadj => by
      simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with (rfl | rfl) | (rfl | rfl) <;> rcases hv with (rfl | rfl) | (rfl | rfl)
      all_goals first
        | exact hne rfl
        | exact hnbq hadj | exact hnbq hadj.symm
        | exact hna1a2 hadj | exact hna1a2 hadj.symm
        | exact hnba1 hadj | exact hnba1 hadj.symm
        | exact hnba2 hadj | exact hnba2 hadj.symm
        | exact hnqa1 hadj | exact hnqa1 hadj.symm
        | exact hnqa2 hadj | exact hnqa2 hadj.symm)
  have hle := card_le_largestInducedTreeSize hT
  have hcard : (insert y (insert z (({b, q} : Finset α) ∪ ({a₁, a₂} : Finset α)))).card = 6 := by
    have h1 : y ∉ insert z (({b, q} : Finset α) ∪ ({a₁, a₂} : Finset α)) := by
      simp [hyz.ne, hyb.ne, hyq.ne, hya1, hya2]
    have h2 : z ∉ (({b, q} : Finset α) ∪ ({a₁, a₂} : Finset α)) := by
      simp [hbz.symm, hqz.symm, hza1.ne, hza2.ne]
    have hdj : Disjoint ({b, q} : Finset α) ({a₁, a₂} : Finset α) :=
      Finset.disjoint_left.mpr fun w hw1 hw2 => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
        rcases hw1 with rfl | rfl <;> rcases hw2 with h | h
        · exact hba1 h
        · exact hba2 h
        · exact hqa1 h
        · exact hqa2 h
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_union_of_disjoint hdj, Finset.card_pair hbq, Finset.card_pair ha1a2]
  omega

/-- **Universal `S₁`-vs-`S_A` Killer**: If `u ∈ S₁(b)`, `q ∉ I`, `M(q) ⊆ M(z)`,
`M(q).Nonempty`, `b ∉ M(z)`, and `∃ a₁ ≠ a₂ ∈ M(z) \ M(q)`, then `¬G.Adj u q`! -/
private lemma mc_s1_no_q_of_diff2 {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I : Finset α} (hIind : G.IsIndepSet (I : Set α))
    {b u q z a₁ a₂ : α}
    (hbI : b ∈ I) (huS : u ∈ mcS1 G I b) (hqI : q ∉ I) (hzI : z ∉ I)
    (hbMz : b ∉ indepNbhd G I z)
    (hMq_sub : indepNbhd G I q ⊆ indepNbhd G I z)
    (hMq_ne : (indepNbhd G I q).Nonempty)
    (ha1 : a₁ ∈ indepNbhd G I z \ indepNbhd G I q)
    (ha2 : a₂ ∈ indepNbhd G I z \ indepNbhd G I q) (ha12 : a₁ ≠ a₂)
    (hnuz : ¬G.Adj u z) : ¬G.Adj u q := by
  intro huq
  obtain ⟨huI, hMu⟩ := mem_mcS1.mp huS
  have ha1Mz := (Finset.mem_sdiff.mp ha1).1
  have ha1Mq := (Finset.mem_sdiff.mp ha1).2
  have ha2Mz := (Finset.mem_sdiff.mp ha2).1
  have ha2Mq := (Finset.mem_sdiff.mp ha2).2
  have ha1I : a₁ ∈ I := (mem_indepNbhd.mp ha1Mz).1
  have ha2I : a₂ ∈ I := (mem_indepNbhd.mp ha2Mz).1
  have hba1 : b ≠ a₁ := fun h => hbMz (h ▸ ha1Mz)
  have hba2 : b ≠ a₂ := fun h => hbMz (h ▸ ha2Mz)
  have hbMq : b ∉ indepNbhd G I q := fun h => hbMz (hMq_sub h)
  have huz_ne : u ≠ z := fun h => hbMz (h ▸ (hMu.symm ▸ Finset.mem_singleton_self b))
  have hqz_ne : q ≠ z := fun h => ha1Mq (h ▸ ha1Mz)
  by_cases hqz : G.Adj q z
  · exact no_broom6_of_tree_le_five ht5
      (mc_adj_of_mem_M (hMu.symm ▸ Finset.mem_singleton_self b)).symm huq hqz
      (mc_adj_of_mem_M ha1Mz) (mc_adj_of_mem_M ha2Mz)
      (fun h => mc_not_adj_of_not_mem_M hbI hbMq h.symm)
      (fun h => mc_not_adj_of_not_mem_M hbI hbMz h.symm)
      (hIind hbI ha1I hba1) (hIind hbI ha2I hba2)
      hnuz
      (mc_not_adj_of_not_mem_M ha1I (by rw [hMu]; simp [hba1.symm]))
      (mc_not_adj_of_not_mem_M ha2I (by rw [hMu]; simp [hba2.symm]))
      (mc_not_adj_of_not_mem_M ha1I ha1Mq) (mc_not_adj_of_not_mem_M ha2I ha2Mq)
      (hIind ha1I ha2I ha12)
      (fun h => hqI (h ▸ hbI)) (fun h => hzI (h ▸ hbI)) hba1 hba2
      huz_ne (fun h => huI (h ▸ ha1I)) (fun h => huI (h ▸ ha2I))
      (fun h => hqI (h ▸ ha1I)) (fun h => hqI (h ▸ ha2I)) ha12
  · obtain ⟨a₀, ha0Mq⟩ := hMq_ne
    have ha0Mz : a₀ ∈ indepNbhd G I z := hMq_sub ha0Mq
    have ha0I : a₀ ∈ I := (mem_indepNbhd.mp ha0Mz).1
    have ha0a1 : a₀ ≠ a₁ := fun h => ha1Mq (h ▸ ha0Mq)
    have ha0a2 : a₀ ≠ a₂ := fun h => ha2Mq (h ▸ ha0Mq)
    have hba0 : b ≠ a₀ := fun h => hbMz (h ▸ ha0Mz)
    exact no_broom6_of_tree_le_five ht5
      huq (mc_adj_of_mem_M ha0Mq) (mc_adj_of_mem_M ha0Mz).symm
      (mc_adj_of_mem_M ha1Mz) (mc_adj_of_mem_M ha2Mz)
      (mc_not_adj_of_not_mem_M ha0I (by rw [hMu]; simp [hba0.symm]))
      hnuz
      (mc_not_adj_of_not_mem_M ha1I (by rw [hMu]; simp [hba1.symm]))
      (mc_not_adj_of_not_mem_M ha2I (by rw [hMu]; simp [hba2.symm]))
      hqz
      (mc_not_adj_of_not_mem_M ha1I ha1Mq) (mc_not_adj_of_not_mem_M ha2I ha2Mq)
      (hIind ha0I ha1I ha0a1) (hIind ha0I ha2I ha0a2) (hIind ha1I ha2I ha12)
      (fun h => huI (h ▸ ha0I)) huz_ne
      (fun h => huI (h ▸ ha1I)) (fun h => huI (h ▸ ha2I))
      hqz_ne (fun h => hqI (h ▸ ha1I)) (fun h => hqI (h ▸ ha2I))
      ha0a1 ha0a2 ha12

/-- **Universal `S₁(b)` vs `B(b')` (`b' ≠ b`) Killer**: `{z; a₁, a₂, y' - u - b}` is a 6-broom! -/
private lemma mc_s1_no_other_B {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I : Finset α} (hIind : G.IsIndepSet (I : Set α))
    {b u y' z a₁ a₂ : α}
    (hbI : b ∈ I) (huS : u ∈ mcS1 G I b) (hy'I : y' ∉ I) (hzI : z ∉ I)
    (hbMz : b ∉ indepNbhd G I z) (hbMy' : b ∉ indepNbhd G I y')
    (hy'z : G.Adj y' z) (hnuz : ¬G.Adj u z)
    (ha1 : a₁ ∈ indepNbhd G I z \ indepNbhd G I y')
    (ha2 : a₂ ∈ indepNbhd G I z \ indepNbhd G I y') (ha12 : a₁ ≠ a₂) : ¬G.Adj u y' := by
  intro huy'
  obtain ⟨huI, hMu⟩ := mem_mcS1.mp huS
  have ha1Mz := (Finset.mem_sdiff.mp ha1).1
  have ha1My' := (Finset.mem_sdiff.mp ha1).2
  have ha2Mz := (Finset.mem_sdiff.mp ha2).1
  have ha2My' := (Finset.mem_sdiff.mp ha2).2
  have ha1I : a₁ ∈ I := (mem_indepNbhd.mp ha1Mz).1
  have ha2I : a₂ ∈ I := (mem_indepNbhd.mp ha2Mz).1
  have hba1 : b ≠ a₁ := fun h => hbMz (h ▸ ha1Mz)
  have hba2 : b ≠ a₂ := fun h => hbMz (h ▸ ha2Mz)
  have huz_ne : u ≠ z := fun h => hbMz (h ▸ (hMu.symm ▸ Finset.mem_singleton_self b))
  exact no_broom6_of_tree_le_five ht5
    (mc_adj_of_mem_M (hMu.symm ▸ Finset.mem_singleton_self b)).symm huy' hy'z
    (mc_adj_of_mem_M ha1Mz) (mc_adj_of_mem_M ha2Mz)
    (fun h => mc_not_adj_of_not_mem_M hbI hbMy' h.symm)
    (fun h => mc_not_adj_of_not_mem_M hbI hbMz h.symm)
    (hIind hbI ha1I hba1) (hIind hbI ha2I hba2)
    hnuz
    (mc_not_adj_of_not_mem_M ha1I (by rw [hMu]; simp [hba1.symm]))
    (mc_not_adj_of_not_mem_M ha2I (by rw [hMu]; simp [hba2.symm]))
    (mc_not_adj_of_not_mem_M ha1I ha1My') (mc_not_adj_of_not_mem_M ha2I ha2My')
    (hIind ha1I ha2I ha12)
    (fun h => hy'I (h ▸ hbI)) (fun h => hzI (h ▸ hbI)) hba1 hba2
    huz_ne (fun h => huI (h ▸ ha1I)) (fun h => huI (h ▸ ha2I))
    (fun h => hy'I (h ▸ ha1I)) (fun h => hy'I (h ▸ ha2I)) ha12

/-- **Universal `S₁(b)`-to-`B(b)` Complete Join**: `{z; a₁, a₂, y - b - u}` is a 6-broom! -/
private lemma mc_s1_adj_same_B {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I : Finset α} (hIind : G.IsIndepSet (I : Set α))
    {b u y z a₁ a₂ : α}
    (hbI : b ∈ I) (huS : u ∈ mcS1 G I b) (hyI : y ∉ I) (hzI : z ∉ I)
    (hbMz : b ∉ indepNbhd G I z) (hbMy : b ∈ indepNbhd G I y)
    (hMy2 : 2 ≤ (indepNbhd G I y).card)
    (hyz : G.Adj y z) (hnuz : ¬G.Adj u z)
    (ha1 : a₁ ∈ indepNbhd G I z \ indepNbhd G I y)
    (ha2 : a₂ ∈ indepNbhd G I z \ indepNbhd G I y) (ha12 : a₁ ≠ a₂) : G.Adj u y := by
  by_contra hnuy
  obtain ⟨huI, hMu⟩ := mem_mcS1.mp huS
  have ha1Mz := (Finset.mem_sdiff.mp ha1).1
  have ha1My := (Finset.mem_sdiff.mp ha1).2
  have ha2Mz := (Finset.mem_sdiff.mp ha2).1
  have ha2My := (Finset.mem_sdiff.mp ha2).2
  have ha1I : a₁ ∈ I := (mem_indepNbhd.mp ha1Mz).1
  have ha2I : a₂ ∈ I := (mem_indepNbhd.mp ha2Mz).1
  have hba1 : b ≠ a₁ := fun h => hbMz (h ▸ ha1Mz)
  have hba2 : b ≠ a₂ := fun h => hbMz (h ▸ ha2Mz)
  have huz_ne : u ≠ z := fun h => hbMz (h ▸ (hMu.symm ▸ Finset.mem_singleton_self b))
  have huy_ne : u ≠ y := fun h => by
    subst h; rw [hMu] at hMy2; simp at hMy2
  exact no_broom6_of_tree_le_five ht5
    (mc_adj_of_mem_M (hMu.symm ▸ Finset.mem_singleton_self b))
    (mc_adj_of_mem_M hbMy).symm hyz
    (mc_adj_of_mem_M ha1Mz) (mc_adj_of_mem_M ha2Mz)
    hnuy hnuz
    (mc_not_adj_of_not_mem_M ha1I (by rw [hMu]; simp [hba1.symm]))
    (mc_not_adj_of_not_mem_M ha2I (by rw [hMu]; simp [hba2.symm]))
    (fun h => mc_not_adj_of_not_mem_M hbI hbMz h.symm)
    (hIind hbI ha1I hba1) (hIind hbI ha2I hba2)
    (mc_not_adj_of_not_mem_M ha1I ha1My) (mc_not_adj_of_not_mem_M ha2I ha2My)
    (hIind ha1I ha2I ha12)
    huy_ne huz_ne (fun h => huI (h ▸ ha1I)) (fun h => huI (h ▸ ha2I))
    (fun h => hzI (h ▸ hbI)) hba1 hba2
    (fun h => hyI (h ▸ ha1I)) (fun h => hyI (h ▸ ha2I)) ha12

/-- **Universal `S₁(b)` vs `S₁(b')` Killer**: `(b, u, u', y', z, a₁)` is an induced `P₆`! -/
private lemma mc_s1_no_S1_via_P6 {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I : Finset α} (hIind : G.IsIndepSet (I : Set α))
    {b b' u u' y' z a₁ : α}
    (hbI : b ∈ I) (hbb' : b ≠ b')
    (huS : u ∈ mcS1 G I b) (hu'S : u' ∈ mcS1 G I b') (hy'I : y' ∉ I) (hzI : z ∉ I)
    (hbMz : b ∉ indepNbhd G I z) (hb'Mz : b' ∉ indepNbhd G I z) (hbMy' : b ∉ indepNbhd G I y')
    (ha1 : a₁ ∈ indepNbhd G I z \ indepNbhd G I y')
    (hu'y' : G.Adj u' y') (hy'z : G.Adj y' z)
    (hnuy' : ¬G.Adj u y') (hnuz : ¬G.Adj u z) (hnu'z : ¬G.Adj u' z) : ¬G.Adj u u' := by
  intro huu'
  obtain ⟨huI, hMu⟩ := mem_mcS1.mp huS
  obtain ⟨hu'I, hMu'⟩ := mem_mcS1.mp hu'S
  have ha1Mz := (Finset.mem_sdiff.mp ha1).1
  have ha1My' := (Finset.mem_sdiff.mp ha1).2
  have ha1I : a₁ ∈ I := (mem_indepNbhd.mp ha1Mz).1
  have hba1 : b ≠ a₁ := fun h => hbMz (h ▸ ha1Mz)
  have hb'a1 : b' ≠ a₁ := fun h => hb'Mz (h ▸ ha1Mz)
  have huz_ne : u ≠ z := fun h => hbMz (h ▸ (hMu.symm ▸ Finset.mem_singleton_self b))
  have hu'z_ne : u' ≠ z := fun h => hb'Mz (h ▸ (hMu'.symm ▸ Finset.mem_singleton_self b'))
  have huy'_ne : u ≠ y' := fun h => hbMy' (h ▸ (hMu.symm ▸ Finset.mem_singleton_self b))
  exact no_P6_of_tree_le_five ht5
    (mc_adj_of_mem_M (hMu.symm ▸ Finset.mem_singleton_self b)).symm huu' hu'y' hy'z (mc_adj_of_mem_M ha1Mz)
    (fun h => mc_not_adj_of_not_mem_M hbI (by rw [hMu']; simp [hbb']) h.symm)
    (fun h => mc_not_adj_of_not_mem_M hbI hbMy' h.symm)
    (fun h => mc_not_adj_of_not_mem_M hbI hbMz h.symm)
    (hIind hbI ha1I hba1)
    hnuy' hnuz (mc_not_adj_of_not_mem_M ha1I (by rw [hMu]; simp [hba1.symm]))
    hnu'z (mc_not_adj_of_not_mem_M ha1I (by rw [hMu']; simp [hb'a1.symm]))
    (mc_not_adj_of_not_mem_M ha1I ha1My')
    (fun h => hu'I (h ▸ hbI)) (fun h => hy'I (h ▸ hbI)) (fun h => hzI (h ▸ hbI)) hba1
    huy'_ne huz_ne (fun h => huI (h ▸ ha1I))
    hu'z_ne (fun h => hu'I (h ▸ ha1I)) (fun h => hy'I (h ▸ ha1I))

/-- **Universal Complete Multipartite Cross-Block Join**: `{z; a₁, y₁ - b₁, y₂ - b₂}` is a 6-subdivided-claw! -/
private lemma mc_cross_B_adj {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I T : Finset α} (hIind : G.IsIndepSet (I : Set α))
    {b₁ b₂ y₁ y₂ z a₁ : α}
    (hb1I : b₁ ∈ I) (hb2I : b₂ ∈ I) (hb12 : b₁ ≠ b₂) (hb1T : b₁ ∉ T) (hb2T : b₂ ∉ T)
    (hy1 : y₁ ∈ mcB G I T b₁) (hy2 : y₂ ∈ mcB G I T b₂) (hzI : z ∉ I)
    (hb1Mz : b₁ ∉ indepNbhd G I z) (hb2Mz : b₂ ∉ indepNbhd G I z)
    (ha1Mz : a₁ ∈ indepNbhd G I z) (ha1T : a₁ ∉ T)
    (hy1z : G.Adj y₁ z) (hy2z : G.Adj y₂ z) : G.Adj y₁ y₂ := by
  by_contra hny12
  obtain ⟨hy1I, hMy1⟩ := mem_mcB.mp hy1
  obtain ⟨hy2I, hMy2⟩ := mem_mcB.mp hy2
  have ha1I : a₁ ∈ I := (mem_indepNbhd.mp ha1Mz).1
  have ha1b1 : a₁ ≠ b₁ := fun h => hb1Mz (h ▸ ha1Mz)
  have ha1b2 : a₁ ≠ b₂ := fun h => hb2Mz (h ▸ ha1Mz)
  have hy1y2 : y₁ ≠ y₂ := fun h => by
    have : b₁ ∈ indepNbhd G I y₂ := h ▸ (hMy1.symm ▸ Finset.mem_insert_self b₁ T)
    rw [hMy2, Finset.mem_insert] at this
    rcases this with h' | h'
    · exact hb12 h'
    · exact hb1T h'
  exact no_subdividedClaw6_of_tree_le_five ht5
    (mc_adj_of_mem_M ha1Mz) hy1z.symm hy2z.symm
    (mc_adj_of_mem_M (hMy1.symm ▸ Finset.mem_insert_self b₁ T))
    (mc_adj_of_mem_M (hMy2.symm ▸ Finset.mem_insert_self b₂ T))
    hny12
    (fun h => mc_not_adj_of_not_mem_M ha1I (by rw [hMy1]; simp [ha1b1, ha1T]) h.symm)
    (fun h => mc_not_adj_of_not_mem_M ha1I (by rw [hMy2]; simp [ha1b2, ha1T]) h.symm)
    (mc_not_adj_of_not_mem_M hb1I hb1Mz) (hIind ha1I hb1I ha1b1)
    (mc_not_adj_of_not_mem_M hb1I (by rw [hMy2]; simp [hb12, hb1T]))
    (mc_not_adj_of_not_mem_M hb2I hb2Mz) (hIind ha1I hb2I ha1b2)
    (mc_not_adj_of_not_mem_M hb2I (by rw [hMy1]; simp [hb12.symm, hb2T]))
    (hIind hb1I hb2I hb12)
    (fun h => hy1I (h ▸ ha1I)) (fun h => hy2I (h ▸ ha1I)) hy1y2
    (fun h => hzI (h ▸ hb1I)) ha1b1 (fun h => hy2I (h ▸ hb1I))
    (fun h => hzI (h ▸ hb2I)) ha1b2 (fun h => hy1I (h ▸ hb2I)) hb12

/-- **Universal `α(B(b)) ≤ 2`**: 3 independent vertices in `B(b)` + `a₁, a₂` give `K_{1,5}` at `z`! -/
private lemma mc_alpha_B_le2 {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I T : Finset α} (hIind : G.IsIndepSet (I : Set α))
    {b z a₁ a₂ : α} (hbMz : b ∉ indepNbhd G I z)
    (ha1Mz : a₁ ∈ indepNbhd G I z) (ha2Mz : a₂ ∈ indepNbhd G I z)
    (ha1T : a₁ ∉ T) (ha2T : a₂ ∉ T) (ha12 : a₁ ≠ a₂)
    (hBz : ∀ y ∈ mcB G I T b, G.Adj z y)
    {J : Finset α} (hJB : J ⊆ mcB G I T b) (hJind : G.IsIndepSet (J : Set α)) :
    J.card ≤ 2 := by
  by_contra hgt
  have ha1I : a₁ ∈ I := (mem_indepNbhd.mp ha1Mz).1
  have ha2I : a₂ ∈ I := (mem_indepNbhd.mp ha2Mz).1
  have ha1b : a₁ ≠ b := fun h => hbMz (h ▸ ha1Mz)
  have ha2b : a₂ ≠ b := fun h => hbMz (h ▸ ha2Mz)
  have ha1_notJ : a₁ ∉ J := fun h => (mem_mcB.mp (hJB h)).1 ha1I
  have ha2_notJ : a₂ ∉ J := fun h => (mem_mcB.mp (hJB h)).1 ha2I
  have hstar := card_add_one_le_largestInducedTreeSize_of_star z (insert a₁ (insert a₂ J))
    (fun w hw => by
      simp only [Finset.mem_insert] at hw
      rcases hw with rfl | rfl | hwJ
      · exact mc_adj_of_mem_M ha1Mz
      · exact mc_adj_of_mem_M ha2Mz
      · exact hBz w (hJB hwJ))
    (fun u hu v hv hne hadj => by
      simp only [Finset.mem_coe, Finset.mem_insert] at hu hv
      rcases hu with hu1 | hu2 | huJ <;> rcases hv with hv1 | hv2 | hvJ
      · exact hne (hu1.trans hv1.symm)
      · subst u; subst v; exact hIind ha1I ha2I ha12 hadj
      · subst u; exact mc_not_adj_of_not_mem_M ha1I (by rw [(mem_mcB.mp (hJB hvJ)).2]; simp [ha1b, ha1T]) hadj.symm
      · subst u; subst v; exact hIind ha2I ha1I ha12.symm hadj
      · exact hne (hu2.trans hv2.symm)
      · subst u; exact mc_not_adj_of_not_mem_M ha2I (by rw [(mem_mcB.mp (hJB hvJ)).2]; simp [ha2b, ha2T]) hadj.symm
      · subst v; exact mc_not_adj_of_not_mem_M ha1I (by rw [(mem_mcB.mp (hJB huJ)).2]; simp [ha1b, ha1T]) hadj
      · subst v; exact mc_not_adj_of_not_mem_M ha2I (by rw [(mem_mcB.mp (hJB huJ)).2]; simp [ha2b, ha2T]) hadj
      · exact hJind huJ hvJ hne hadj)
  have ha1_not : a₁ ∉ insert a₂ J := by simp [ha12, ha1_notJ]
  rw [Finset.card_insert_of_notMem ha1_not, Finset.card_insert_of_notMem ha2_notJ] at hstar
  omega

/-- **Universal Exact-Module Killer A (`M(q) ⊆ T`)**: `q` with `M(q) ⊆ T` cannot split `y₁ ∈ B(b₁)`
and `y₂ ∈ B(b₂)` (`q ~ y₁, q ≁ y₂`) when `z` sees `y₁, y₂` and has `a₁ ≠ a₂ ∈ M(z) \ T`! -/
private lemma mc_no_split_of_Mq_sub_T {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I T : Finset α} (hIind : G.IsIndepSet (I : Set α))
    {b₁ b₂ y₁ y₂ q z a₁ a₂ : α}
    (hb1I : b₁ ∈ I) (hb2I : b₂ ∈ I) (hb1T : b₁ ∉ T) (hb2T : b₂ ∉ T)
    (hy1 : y₁ ∈ mcB G I T b₁) (hy2 : y₂ ∈ mcB G I T b₂)
    (hqI : q ∉ I) (hMq : indepNbhd G I q ⊆ T) (hzI : z ∉ I)
    (hb1Mz : b₁ ∉ indepNbhd G I z) (hb2Mz : b₂ ∉ indepNbhd G I z)
    (ha1Mz : a₁ ∈ indepNbhd G I z) (ha2Mz : a₂ ∈ indepNbhd G I z)
    (ha1T : a₁ ∉ T) (ha2T : a₂ ∉ T) (ha12 : a₁ ≠ a₂)
    (hy1z : G.Adj y₁ z) (hy2z : G.Adj y₂ z)
    (hqy1 : G.Adj q y₁) (hnqy2 : ¬G.Adj q y₂) : False := by
  obtain ⟨hy1I, hMy1⟩ := mem_mcB.mp hy1
  obtain ⟨hy2I, hMy2⟩ := mem_mcB.mp hy2
  have ha1I : a₁ ∈ I := (mem_indepNbhd.mp ha1Mz).1
  have ha2I : a₂ ∈ I := (mem_indepNbhd.mp ha2Mz).1
  have ha1b1 : a₁ ≠ b₁ := fun h => hb1Mz (h ▸ ha1Mz)
  have ha2b1 : a₂ ≠ b₁ := fun h => hb1Mz (h ▸ ha2Mz)
  have ha1b2 : a₁ ≠ b₂ := fun h => hb2Mz (h ▸ ha1Mz)
  have ha2b2 : a₂ ≠ b₂ := fun h => hb2Mz (h ▸ ha2Mz)
  have ha1Mq : a₁ ∉ indepNbhd G I q := fun h => ha1T (hMq h)
  have ha2Mq : a₂ ∉ indepNbhd G I q := fun h => ha2T (hMq h)
  have hb1Mq : b₁ ∉ indepNbhd G I q := fun h => hb1T (hMq h)
  have hb2Mq : b₂ ∉ indepNbhd G I q := fun h => hb2T (hMq h)
  have hqy2_ne : q ≠ y₂ := fun h => hb2Mq (h ▸ (hMy2.symm ▸ Finset.mem_insert_self b₂ T))
  have hqz_ne : q ≠ z := fun h => ha1Mq (h ▸ ha1Mz)
  by_cases hqz : G.Adj z q
  · exact no_star4_pendant6 ht5
      (mc_adj_of_mem_M ha1Mz) (mc_adj_of_mem_M ha2Mz) hqz hy2z.symm
      (mc_adj_of_mem_M (hMy2.symm ▸ Finset.mem_insert_self b₂ T))
      (hIind ha1I ha2I ha12)
      (fun h => mc_not_adj_of_not_mem_M ha1I ha1Mq h.symm)
      (fun h => mc_not_adj_of_not_mem_M ha1I (by rw [hMy2]; simp [ha1b2, ha1T]) h.symm)
      (fun h => mc_not_adj_of_not_mem_M ha2I ha2Mq h.symm)
      (fun h => mc_not_adj_of_not_mem_M ha2I (by rw [hMy2]; simp [ha2b2, ha2T]) h.symm)
      hnqy2
      (fun h => mc_not_adj_of_not_mem_M hb2I hb2Mz h.symm)
      (hIind hb2I ha1I ha1b2.symm) (hIind hb2I ha2I ha2b2.symm)
      (fun h => mc_not_adj_of_not_mem_M hb2I hb2Mq h.symm)
      ha12 (fun h => hqI (h ▸ ha1I)) (fun h => hy2I (h ▸ ha1I))
      (fun h => hqI (h ▸ ha2I)) (fun h => hy2I (h ▸ ha2I)) hqy2_ne
      (fun h => hzI (h ▸ hb2I)) ha1b2.symm ha2b2.symm (fun h => hqI (h ▸ hb2I))
  · exact no_doubleStar6 ht5
      hy1z (mc_adj_of_mem_M (hMy1.symm ▸ Finset.mem_insert_self b₁ T)) hqy1.symm
      (mc_adj_of_mem_M ha1Mz) (mc_adj_of_mem_M ha2Mz)
      (fun h => mc_not_adj_of_not_mem_M hb1I hb1Mq h.symm)
      (hIind ha1I ha2I ha12)
      (fun h => mc_not_adj_of_not_mem_M hb1I hb1Mz h.symm)
      (fun h => hqz h.symm)
      (mc_not_adj_of_not_mem_M ha1I (by rw [hMy1]; simp [ha1b1, ha1T]))
      (mc_not_adj_of_not_mem_M ha2I (by rw [hMy1]; simp [ha2b1, ha2T]))
      (hIind hb1I ha1I ha1b1.symm) (hIind hb1I ha2I ha2b1.symm)
      (mc_not_adj_of_not_mem_M ha1I ha1Mq)
      (mc_not_adj_of_not_mem_M ha2I ha2Mq)
      (fun h => hqI (h ▸ hb1I)) ha12
      (fun h => hzI (h ▸ hb1I)) hqz_ne
      (fun h => hy1I (h ▸ ha1I)) (fun h => hy1I (h ▸ ha2I))
      ha1b1.symm ha2b1.symm (fun h => hqI (h ▸ ha1I)) (fun h => hqI (h ▸ ha2I))

/-- **Universal Exact-Module Killer B (`a ∈ M(q) \ M(z')`, `q ~ z'`, `y₂ ~ z'`, `q ≁ y₂`)**:
`{z'; a', q - a, y₂ - b₂}` is an induced 6-subdivided-claw! -/
private lemma mc_no_split_via_third_z {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I T : Finset α} (hIind : G.IsIndepSet (I : Set α))
    {b₂ y₂ q z' a a' : α}
    (hb2I : b₂ ∈ I) (_hb2T : b₂ ∉ T)
    (hy2 : y₂ ∈ mcB G I T b₂) (hqI : q ∉ I) (hz'I : z' ∉ I)
    (hb2Mz' : b₂ ∉ indepNbhd G I z') (hb2Mq : b₂ ∉ indepNbhd G I q)
    (haMq : a ∈ indepNbhd G I q) (haMz' : a ∉ indepNbhd G I z') (haT : a ∉ T)
    (ha'Mz' : a' ∈ indepNbhd G I z') (ha'Mq : a' ∉ indepNbhd G I q) (ha'T : a' ∉ T)
    (hqz' : G.Adj q z') (hy2z' : G.Adj y₂ z') (hnqy2 : ¬G.Adj q y₂) : False := by
  obtain ⟨hy2I, hMy2⟩ := mem_mcB.mp hy2
  have haI : a ∈ I := (mem_indepNbhd.mp haMq).1
  have ha'I : a' ∈ I := (mem_indepNbhd.mp ha'Mz').1
  have ha'a : a' ≠ a := fun h => haMz' (h ▸ ha'Mz')
  have hab2 : a ≠ b₂ := fun h => hb2Mq (h ▸ haMq)
  have ha'b2 : a' ≠ b₂ := fun h => hb2Mz' (h ▸ ha'Mz')
  have hqy2_ne : q ≠ y₂ := fun h => hb2Mq (h ▸ (hMy2.symm ▸ Finset.mem_insert_self b₂ T))
  exact no_subdividedClaw6_of_tree_le_five ht5
    (mc_adj_of_mem_M ha'Mz') hqz'.symm hy2z'.symm
    (mc_adj_of_mem_M haMq)
    (mc_adj_of_mem_M (hMy2.symm ▸ Finset.mem_insert_self b₂ T))
    hnqy2
    (fun h => mc_not_adj_of_not_mem_M ha'I ha'Mq h.symm)
    (fun h => mc_not_adj_of_not_mem_M ha'I (by rw [hMy2]; simp [ha'b2, ha'T]) h.symm)
    (mc_not_adj_of_not_mem_M haI haMz') (hIind ha'I haI ha'a)
    (mc_not_adj_of_not_mem_M haI (by rw [hMy2]; simp [hab2, haT]))
    (mc_not_adj_of_not_mem_M hb2I hb2Mz') (hIind ha'I hb2I ha'b2)
    (mc_not_adj_of_not_mem_M hb2I hb2Mq) (hIind haI hb2I hab2)
    (fun h => hqI (h ▸ ha'I)) (fun h => hy2I (h ▸ ha'I)) hqy2_ne
    (fun h => hz'I (h ▸ haI)) ha'a (fun h => hy2I (h ▸ haI))
    (fun h => hz'I (h ▸ hb2I)) ha'b2 (fun h => hqI (h ▸ hb2I)) hab2

/-- **Universal Exact-Module Killer C (`a ∈ M(q) \ T`, `b₁ ≠ b₂`, `y₁ ~ y₂`, `q ~ y₁`, `q ≁ y₂`)**:
`{y₁; b₁, q - a, y₂ - b₂}` is an induced 6-subdivided-claw! -/
private lemma mc_no_split_distinct_leaves {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I T : Finset α} (hIind : G.IsIndepSet (I : Set α))
    {b₁ b₂ y₁ y₂ q a : α}
    (hb1I : b₁ ∈ I) (hb2I : b₂ ∈ I) (hb12 : b₁ ≠ b₂) (hb1T : b₁ ∉ T) (hb2T : b₂ ∉ T)
    (hy1 : y₁ ∈ mcB G I T b₁) (hy2 : y₂ ∈ mcB G I T b₂)
    (hqI : q ∉ I) (hb1Mq : b₁ ∉ indepNbhd G I q) (hb2Mq : b₂ ∉ indepNbhd G I q)
    (haMq : a ∈ indepNbhd G I q) (haT : a ∉ T)
    (hy1y2 : G.Adj y₁ y₂) (hqy1 : G.Adj q y₁) (hnqy2 : ¬G.Adj q y₂) : False := by
  obtain ⟨hy1I, hMy1⟩ := mem_mcB.mp hy1
  obtain ⟨hy2I, hMy2⟩ := mem_mcB.mp hy2
  have haI : a ∈ I := (mem_indepNbhd.mp haMq).1
  have hab1 : a ≠ b₁ := fun h => hb1Mq (h ▸ haMq)
  have hab2 : a ≠ b₂ := fun h => hb2Mq (h ▸ haMq)
  have hqy2_ne : q ≠ y₂ := fun h => hb2Mq (h ▸ (hMy2.symm ▸ Finset.mem_insert_self b₂ T))
  exact no_subdividedClaw6_of_tree_le_five ht5
    (mc_adj_of_mem_M (hMy1.symm ▸ Finset.mem_insert_self b₁ T)) hqy1.symm hy1y2
    (mc_adj_of_mem_M haMq)
    (mc_adj_of_mem_M (hMy2.symm ▸ Finset.mem_insert_self b₂ T))
    hnqy2
    (fun h => mc_not_adj_of_not_mem_M hb1I hb1Mq h.symm)
    (fun h => mc_not_adj_of_not_mem_M hb1I (by rw [hMy2]; simp [hb12, hb1T]) h.symm)
    (mc_not_adj_of_not_mem_M haI (by rw [hMy1]; simp [hab1, haT])) (hIind hb1I haI hab1.symm)
    (mc_not_adj_of_not_mem_M haI (by rw [hMy2]; simp [hab2, haT]))
    (mc_not_adj_of_not_mem_M hb2I (by rw [hMy1]; simp [hb12.symm, hb2T])) (hIind hb1I hb2I hb12)
    (mc_not_adj_of_not_mem_M hb2I hb2Mq) (hIind haI hb2I hab2)
    (fun h => hqI (h ▸ hb1I)) (fun h => hy2I (h ▸ hb1I)) hqy2_ne
    (fun h => hy1I (h ▸ haI)) hab1.symm (fun h => hy2I (h ▸ haI))
    (fun h => hy1I (h ▸ hb2I)) hb12 (fun h => hqI (h ▸ hb2I)) hab2

/-- **Master Classification of Outside Vertices (`outside_vertex_classification`)**:
For `m ∈ {3, 4}` (`∀ v ∉ I, (M v).card ≤ m`), core `A ⊆ I` containing `⋃_{z ∈ S_m} M(z)`
(with `S_m` nonempty and `A = ⋃_{z ∈ S_m} M(z)` — or more generally every `a ∈ A` covered by some `z ∈ S_m`),
every vertex `v ∉ I` with `M v ⊄ A` hits a UNIQUE `b ∈ I \ A`, with either `M v = {b}` (`v ∈ mcS1 G I b`)
or `(M v).card = m - 1 ∧ b ∈ M v ∧ (M v).erase b ⊆ A`! -/
private lemma outside_vertex_classification {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (hconn : G.Connected) (ht5 : largestInducedTreeSize G ≤ 5)
    {I A : Finset α} (hIind : G.IsIndepSet (I : Set α))
    (hImax : ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ I.card)
    {m : ℕ} (hm3 : 3 ≤ m)
    (hle : ∀ v : α, v ∉ I → (indepNbhd G I v).card ≤ m)
    (hSm_ne : (Finset.univ.filter (fun z : α => z ∉ I ∧ (indepNbhd G I z).card = m)).Nonempty)
    (hA_cov : ∀ a ∈ A, ∃ z : α, z ∉ I ∧ (indepNbhd G I z).card = m ∧ a ∈ indepNbhd G I z)
    (hSm_sub : ∀ z : α, z ∉ I → (indepNbhd G I z).card = m → indepNbhd G I z ⊆ A)
    {v : α} (hvI : v ∉ I) (hv_notA : ¬indepNbhd G I v ⊆ A) :
    ∃ b ∈ I \ A,
      (v ∈ mcS1 G I b) ∨
      ((indepNbhd G I v).card = m - 1 ∧ b ∈ indepNbhd G I v ∧ (indepNbhd G I v).erase b ⊆ A) := by
  classical
  have hMsub : indepNbhd G I v ⊆ I := fun a ha => (mem_indepNbhd.mp ha).1
  let S_m := Finset.univ.filter (fun z : α => z ∉ I ∧ (indepNbhd G I z).card = m)
  have hA_eq : A = S_m.biUnion (indepNbhd G I) := by
    ext a; simp only [Finset.mem_biUnion, S_m, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro ha; obtain ⟨z, hzI, hzm, haz⟩ := hA_cov a ha; exact ⟨z, ⟨hzI, hzm⟩, haz⟩
    · rintro ⟨z, ⟨hzI, hzm⟩, haz⟩; exact hSm_sub z hzI hzm haz
  -- First show `(M v ∩ (I \ A)).Nonempty`.
  have hL_ne : (indepNbhd G I v ∩ (I \ A)).Nonempty := by
    obtain ⟨b, hbM, hbA⟩ := Finset.not_subset.mp hv_notA
    exact ⟨b, Finset.mem_inter.mpr ⟨hbM, Finset.mem_sdiff.mpr ⟨hMsub hbM, hbA⟩⟩⟩
  by_cases hA_ne : (indepNbhd G I v ∩ A).Nonempty
  · -- `M v` hits BOTH `A` and `I \ A`!
    obtain ⟨a, ha_in⟩ := hA_ne
    have haM := (Finset.mem_inter.mp ha_in).1
    have haA := (Finset.mem_inter.mp ha_in).2
    obtain ⟨z, hzI, hzm, haz⟩ := hA_cov a haA
    have hdiff_le1 : (indepNbhd G I v \ indepNbhd G I z).card ≤ 1 := by
      by_contra hgt
      exact k3_no_hitA_and_twoL ht5 hIind hm3 hle hvI hzI hzm
        ⟨a, Finset.mem_inter.mpr ⟨haM, haz⟩⟩ (by omega)
    have hL_sub_diff : indepNbhd G I v ∩ (I \ A) ⊆ indepNbhd G I v \ indepNbhd G I z := fun x hx => by
      have ⟨hxM, hxL⟩ := Finset.mem_inter.mp hx
      exact Finset.mem_sdiff.mpr ⟨hxM, fun hxz => (Finset.mem_sdiff.mp hxL).2 (hSm_sub z hzI hzm hxz)⟩
    have hL_card1 : (indepNbhd G I v ∩ (I \ A)).card = 1 := by
      have hpos := Finset.card_pos.mpr hL_ne
      have hle1 := (Finset.card_le_card hL_sub_diff).trans hdiff_le1
      omega
    obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hL_card1
    have hb_in : b ∈ indepNbhd G I v ∩ (I \ A) := hb_eq.symm ▸ Finset.mem_singleton_self b
    have hbM := (Finset.mem_inter.mp hb_in).1
    have hbL := (Finset.mem_inter.mp hb_in).2
    have her_sub : (indepNbhd G I v).erase b ⊆ A := fun x hx => by
      have ⟨hxb, hxM⟩ := Finset.mem_erase.mp hx
      by_contra hxA
      have hx_in : x ∈ indepNbhd G I v ∩ (I \ A) := Finset.mem_inter.mpr ⟨hxM, Finset.mem_sdiff.mpr ⟨hMsub hxM, hxA⟩⟩
      rw [hb_eq, Finset.mem_singleton] at hx_in
      exact hxb hx_in
    -- Also `|M v| = m - 1`: `|M v| < m` since `b ∉ A` and `hSm_sub`, and `|M v ∆ M z| ≤ 3` gives `|M v| ≥ m - 1`!
    have hvm_lt : (indepNbhd G I v).card < m := by
      have hle_m := hle v hvI
      by_contra hge
      have hmeq : (indepNbhd G I v).card = m := by omega
      exact (Finset.mem_sdiff.mp hbL).2 (hSm_sub v hvI hmeq hbM)
    have hsd := mc_symmDiff_le3_of_inter ht5 hIind hvI hzI ⟨a, Finset.mem_inter.mpr ⟨haM, haz⟩⟩
    have h1 := Finset.card_sdiff_add_card_inter (indepNbhd G I v) (indepNbhd G I z)
    have h2 : (indepNbhd G I z \ indepNbhd G I v).card + (indepNbhd G I v ∩ indepNbhd G I z).card =
        (indepNbhd G I z).card := by
      rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter _ _
    have hdiff_pos : 1 ≤ (indepNbhd G I v \ indepNbhd G I z).card := by
      have : b ∈ indepNbhd G I v \ indepNbhd G I z :=
        Finset.mem_sdiff.mpr ⟨hbM, fun hbz => (Finset.mem_sdiff.mp hbL).2 (hSm_sub z hzI hzm hbz)⟩
      exact Finset.card_pos.mpr ⟨b, this⟩
    refine ⟨b, hbL, Or.inr ⟨by omega, hbM, her_sub⟩⟩
  · -- `M v ∩ A = ∅`, so `M v ⊆ I \ A`! By `k3_no_disjoint_multiLeaf`, `|M v| ≤ 1`, hence `|M v| = 1`!
    have hMv_subL : indepNbhd G I v ⊆ I \ A := fun x hx =>
      Finset.mem_sdiff.mpr ⟨hMsub hx, fun hxA => hA_ne ⟨x, Finset.mem_inter.mpr ⟨hx, hxA⟩⟩⟩
    have hle1 : (indepNbhd G I v).card ≤ 1 := by
      have h := k3_no_disjoint_multiLeaf G hconn ht5 hIind hm3 hle hSm_ne
      dsimp only at h
      rw [← hA_eq] at h
      exact h v hvI hMv_subL
    have hge1 : 1 ≤ (indepNbhd G I v).card := (indepNbhd_card_bounds ht5 hIind hImax hvI).1
    obtain ⟨b, hbM⟩ := Finset.card_eq_one.mp (by omega : (indepNbhd G I v).card = 1)
    have hbL : b ∈ I \ A := hMv_subL (hbM.symm ▸ Finset.mem_singleton_self b)
    exact ⟨b, hbL, Or.inl (mem_mcS1.mpr ⟨hvI, hbM⟩)⟩

/-- Helper: If `K ⊆ V` is nonempty, disjoint from `F`, misses `a₀ ∉ K ∪ F`, and every edge out of `K`
lands in `K ∪ F`, then `3 ≤ F.card` whenever `3 ≤ vertexConnectivity G`. -/
private lemma mc_card_ge3_of_isolated {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (h3 : 3 ≤ vertexConnectivity G)
    {K F : Finset α} {a₀ : α}
    (hKne : K.Nonempty) (ha₀K : a₀ ∉ K) (ha₀F : a₀ ∉ F) (hdisj : Disjoint K F)
    (hisol : ∀ u ∈ K, ∀ w : α, G.Adj u w → w ∈ K ∨ w ∈ F) : 3 ≤ F.card := by
  by_contra hlt
  have hF_lt3 : F.card < 3 := by omega
  have hconnF : (G.induce ((F : Set α)ᶜ)).Connected :=
    connected_induce_compl_of_card_lt_vertexConnectivity (lt_of_lt_of_le hF_lt3 h3)
  obtain ⟨u, huK⟩ := hKne
  have huC : u ∈ (F : Set α)ᶜ := fun h => Finset.disjoint_left.mp hdisj huK h
  have haC : a₀ ∈ (F : Set α)ᶜ := ha₀F
  obtain ⟨p⟩ := hconnF ⟨u, huC⟩ ⟨a₀, haC⟩
  have hstay : ∀ {x y : ↥((F : Set α)ᶜ)} (q : (G.induce ((F : Set α)ᶜ)).Walk x y),
      x.1 ∈ K → y.1 ∈ K := by
    intro x y q
    induction q with
    | nil => exact id
    | @cons v₁ v₂ v₃ hadj _ ih =>
      intro hv1K
      apply ih
      rcases hisol v₁.1 hv1K v₂.1 hadj with hK | hF
      · exact hK
      · exact (v₂.2 hF).elim
  exact ha₀K (hstay p huK)

/-- **Universal Template Lemma (`k3_fan_kill_of_anchored_leaves`, Blueprint Lemma 2.1)**:
Given a nonempty leaf subset `L_star ⊆ I \ A` and anchor `T ⊆ A` satisfying `(H1)–(H5)`,
`G` has a Hamiltonian path via `block_one_and_two_pathCover` (`|L_star| = 1`) or
`multipartite_fan_covers` (`|L_star| ≥ 2`) + `k3_module_fan_reduction` + `hmin`! -/
theorem k3_fan_kill_of_anchored_leaves
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α)
    (h3 : 3 ≤ vertexConnectivity G)
    (hmin : ∀ W : Finset α, W.card < Fintype.card α →
      3 ≤ vertexConnectivity (G.induce (W : Set α)) →
      HasHamiltonianPath (G.induce (W : Set α)))
    (I T L_star : Finset α)
    (hIind : G.IsIndepSet (I : Set α))
    (hImax : ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ I.card)
    (hLsub : L_star ⊆ I) (hLdisjT : Disjoint L_star T) (hLne : L_star.Nonempty)
    (_hH1_ne : ∀ b ∈ L_star, (mcB G I T b).Nonempty)
    (hH1_b_nbhd : ∀ b ∈ L_star, ∀ w : α, G.Adj b w → w ∈ mcB G I T b ∨ w ∈ mcS1 G I b)
    (hH2_join : ∀ b ∈ L_star, ∀ u ∈ mcS1 G I b, ∀ y ∈ mcB G I T b, G.Adj u y)
    (hH2_isol : ∀ b ∈ L_star, ∀ u ∈ mcS1 G I b, ∀ w : α, G.Adj u w →
      w ∈ mcB G I T b ∨ w ∈ insert b (mcS1 G I b))
    (hH3_cross : ∀ b₁ ∈ L_star, ∀ b₂ ∈ L_star, b₁ ≠ b₂ →
      ∀ y₁ ∈ mcB G I T b₁, ∀ y₂ ∈ mcB G I T b₂, G.Adj y₁ y₂)
    (hH3_alpha : ∀ b ∈ L_star, ∀ J : Finset α, J ⊆ mcB G I T b →
      G.IsIndepSet (J : Set α) → J.card ≤ 2)
    (hH4_mod : ∀ v ∈ Finset.univ \ L_star.biUnion (fun b => mcB G I T b ∪ insert b (mcS1 G I b)),
      (∀ y ∈ L_star.biUnion (mcB G I T), G.Adj v y) ∨
      (∀ y ∈ L_star.biUnion (mcB G I T), ¬G.Adj v y))
    (hH5_card : 2 ≤ (Finset.univ \ L_star.biUnion (fun b => mcB G I T b ∪ insert b (mcS1 G I b))).card)
    (hH5_conn : (G.induce ((Finset.univ \ L_star.biUnion (fun b => mcB G I T b ∪ insert b (mcS1 G I b)) : Finset α) : Set α)).Connected) :
    HasHamiltonianPath G := by
  classical
  let Fb (b : α) : Finset α := mcB G I T b
  let Kb (b : α) : Finset α := insert b (mcS1 G I b)
  let Vb (b : α) : Finset α := Fb b ∪ Kb b
  let F : Finset α := L_star.biUnion Fb
  let F_all : Finset α := L_star.biUnion Vb
  let H_A : Finset α := Finset.univ \ F_all
  have hF_sub : F ⊆ F_all := fun z hz => by
    obtain ⟨b, hb, hzF⟩ := Finset.mem_biUnion.mp hz
    exact Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_union_left _ hzF⟩
  have hdisj_FK : ∀ b ∈ L_star, Disjoint (Fb b) (Kb b) := by
    intro b hb
    refine Finset.disjoint_left.mpr fun z hzF hzK => ?_
    obtain ⟨hzI, hMz⟩ := mem_mcB.mp hzF
    rcases Finset.mem_insert.mp hzK with hzb | hzS
    · subst z; exact hzI (hLsub hb)
    · -- `hH2_join` gives complete adjacency between `mcS1` and `mcB`, so irreflexivity implies disjointness.
      exact (hH2_join b hb z hzS z hzF).ne rfl
  have hKb_isol : ∀ b ∈ L_star, ∀ u ∈ Kb b, ∀ w : α, G.Adj u w → w ∈ Kb b ∨ w ∈ Fb b := by
    intro b hb u hu w huw
    rcases Finset.mem_insert.mp hu with hub | huS
    · subst u
      rcases hH1_b_nbhd b hb w huw with hB | hS
      · exact Or.inr hB
      · exact Or.inl (Finset.mem_insert_of_mem hS)
    · rcases hH2_isol b hb u huS w huw with hB | hK
      · exact Or.inr hB
      · exact Or.inl hK
  have hFb_ge3 : ∀ b ∈ L_star, 3 ≤ (Fb b).card := by
    intro b hb
    obtain ⟨a₀, ha₀HA⟩ := Finset.card_pos.mp (by dsimp only [H_A, F_all, Vb, Fb, Kb]; omega : 0 < H_A.card)
    have ha₀_notFall := (Finset.mem_sdiff.mp ha₀HA).2
    have ha₀_notK : a₀ ∉ Kb b := fun h => ha₀_notFall (Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_union_right _ h⟩)
    have ha₀_notF : a₀ ∉ Fb b := fun h => ha₀_notFall (Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_union_left _ h⟩)
    exact mc_card_ge3_of_isolated h3 ⟨b, Finset.mem_insert_self b _⟩ ha₀_notK ha₀_notF
      (hdisj_FK b hb).symm (hKb_isol b hb)
  have hFall_ge3 : 3 ≤ F_all.card := by
    obtain ⟨b₀, hb₀⟩ := hLne
    exact (hFb_ge3 b₀ hb₀).trans (Finset.card_le_card (fun z hz =>
      Finset.mem_biUnion.mpr ⟨b₀, hb₀, Finset.mem_union_left _ hz⟩))
  have hmod_full : ∀ v ∈ H_A, (∀ y ∈ F, G.Adj v y) ∨ (∀ y ∈ F_all, ¬G.Adj v y) := by
    intro v hvHA
    rcases hH4_mod v hvHA with hall | hnone
    · exact Or.inl hall
    · right; intro y hyF_all hvy
      obtain ⟨b, hb, hyV⟩ := Finset.mem_biUnion.mp hyF_all
      rcases Finset.mem_union.mp hyV with hyF | hyK
      · exact hnone y (Finset.mem_biUnion.mpr ⟨b, hb, hyF⟩) hvy
      · rcases hKb_isol b hb y hyK v hvy.symm with hvK | hvF
        · exact (Finset.mem_sdiff.mp hvHA).2 (Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_union_right _ hvK⟩)
        · exact (Finset.mem_sdiff.mp hvHA).2 (Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_union_left _ hvF⟩)
  have hKb_clq : ∀ b ∈ L_star, ∀ x ∈ Kb b, ∀ y ∈ Kb b, x ≠ y → G.Adj x y := fun b hb =>
    s1_insert_clique_of_max_indep hIind hImax (hLsub hb)
  have hKb_join : ∀ b ∈ L_star, ∀ u ∈ Kb b, ∀ y ∈ Fb b, G.Adj u y := by
    intro b hb u hu y hy
    rcases Finset.mem_insert.mp hu with hub | huS
    · subst u; exact (mc_adj_of_mem_M ((mem_mcB.mp hy).2 ▸ Finset.mem_insert_self b T)).symm
    · exact hH2_join b hb u huS y hy
  -- Obtain `(y₁, y₂)` + 1-path & 2-path covers of `F_all` (single block if `|L_star| = 1`, multi if `≥ 2`)!
  have hcovers : (∃ y₁ ∈ F, ∃ y₂ ∈ F, G.Adj y₁ y₂) ∧
      (∃ (P_F : List α) (hPF : P_F ≠ []), P_F.Nodup ∧ P_F.IsChain G.Adj ∧
        (∀ x, x ∈ P_F ↔ x ∈ F_all) ∧ P_F.head hPF ∈ F ∧ P_F.getLast hPF ∈ F) ∧
      (∃ (P₁ P₂ : List α) (h1 : P₁ ≠ []) (h2 : P₂ ≠ []),
        (P₁ ++ P₂).Nodup ∧ P₁.IsChain G.Adj ∧ P₂.IsChain G.Adj ∧
        (∀ x, x ∈ P₁ ++ P₂ ↔ x ∈ F_all) ∧
        P₁.head h1 ∈ F ∧ P₁.getLast h1 ∈ F ∧ P₂.head h2 ∈ F ∧ P₂.getLast h2 ∈ F) := by
    by_cases hL1 : L_star.card = 1
    · obtain ⟨b₀, hb₀eq⟩ := Finset.card_eq_one.mp hL1
      have hb₀ : b₀ ∈ L_star := hb₀eq.symm ▸ Finset.mem_singleton_self b₀
      have hFeq : F = Fb b₀ := by simp [F, hb₀eq]
      have hFalleq : F_all = Vb b₀ := by simp [F_all, hb₀eq]
      rw [hFeq, hFalleq]
      exact block_one_and_two_pathCover G (hdisj_FK b₀ hb₀) ⟨b₀, Finset.mem_insert_self b₀ _⟩
        (hFb_ge3 b₀ hb₀) (hH3_alpha b₀ hb₀) (hKb_clq b₀ hb₀) (hKb_join b₀ hb₀)
    · have hVb_disj : ∀ b₁ ∈ L_star, ∀ b₂ ∈ L_star, b₁ ≠ b₂ → Disjoint (Vb b₁) (Vb b₂) := by
        intro b₁ hb1 b₂ hb2 hb12
        have hb1T : b₁ ∉ T := Finset.disjoint_left.mp hLdisjT hb1
        have hb2T : b₂ ∉ T := Finset.disjoint_left.mp hLdisjT hb2
        refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
        rcases Finset.mem_union.mp hz1 with hF1 | hK1 <;> rcases Finset.mem_union.mp hz2 with hF2 | hK2
        · have : b₁ ∈ indepNbhd G I z := (mem_mcB.mp hF1).2 ▸ Finset.mem_insert_self b₁ T
          rw [(mem_mcB.mp hF2).2, Finset.mem_insert] at this
          rcases this with h | h
          · exact hb12 h
          · exact hb1T h
        · rcases Finset.mem_insert.mp hK2 with h2 | hS2
          · subst z; exact (mem_mcB.mp hF1).1 (hLsub hb2)
          · have : b₁ ∈ indepNbhd G I z := (mem_mcB.mp hF1).2 ▸ Finset.mem_insert_self b₁ T
            rw [(mem_mcS1.mp hS2).2, Finset.mem_singleton] at this
            exact hb12 this
        · rcases Finset.mem_insert.mp hK1 with h1 | hS1
          · subst z; exact (mem_mcB.mp hF2).1 (hLsub hb1)
          · have : b₂ ∈ indepNbhd G I z := (mem_mcB.mp hF2).2 ▸ Finset.mem_insert_self b₂ T
            rw [(mem_mcS1.mp hS1).2, Finset.mem_singleton] at this
            exact hb12 this.symm
        · rcases Finset.mem_insert.mp hK1 with h1 | hS1 <;> rcases Finset.mem_insert.mp hK2 with h2 | hS2
          · exact hb12 (h1.symm.trans h2)
          · subst z; exact (mem_mcS1.mp hS2).1 (hLsub hb1)
          · subst z; exact (mem_mcS1.mp hS1).1 (hLsub hb2)
          · have : b₁ ∈ indepNbhd G I z := (mem_mcS1.mp hS1).2 ▸ Finset.mem_singleton_self b₁
            rw [(mem_mcS1.mp hS2).2, Finset.mem_singleton] at this
            exact hb12 this
      have h1block : ∀ b ∈ L_star, ∃ (P : List α) (hP : P ≠ []),
          P.Nodup ∧ P.IsChain G.Adj ∧ (∀ z, z ∈ P ↔ z ∈ Vb b) ∧
          P.head hP ∈ Fb b ∧ P.getLast hP ∈ Fb b := fun b hb =>
        block_one_pathCover G (hdisj_FK b hb) (by have := hFb_ge3 b hb; omega) (hH3_alpha b hb)
          (hKb_clq b hb) (hKb_join b hb) (Or.inl ⟨b, Finset.mem_insert_self b _⟩)
      exact multipartite_fan_covers G L_star hLne Vb Fb hVb_disj hH3_cross h1block (fun h => (hL1 h).elim)
  obtain ⟨⟨y₁, hy₁F, y₂, hy₂F, hy12⟩, ⟨P_F, hPFne, hPFnd, hPFch, hPFcov, hPFh, hPFl⟩,
      ⟨P_F1, P_F2, hPF1ne, hPF2ne, hPF12nd, hPF1ch, hPF2ch, hPF12cov, hPF1h, hPF1l, hPF2h, hPF2l⟩⟩ := hcovers
  have ⟨hPF1nd, hPF2nd, hdisj12⟩ := List.nodup_append.mp hPF12nd
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp
    (by have := card_ge_three_of_two_le_vertexConnectivity (G := G) (by omega); omega)
  have hred := k3_module_fan_reduction G h3 H_A F_all F Finset.sdiff_disjoint
    (Finset.sdiff_union_of_subset (Finset.subset_univ _)) hF_sub hH5_card hFall_ge3 hH5_conn hmod_full
    hy₁F hy₂F hy12 P_F hPFne hPFnd hPFch hPFcov hPFh hPFl
    P_F1 P_F2 hPF1ne hPF2ne hPF1nd hPF2nd (fun x hx1 hx2 => hdisj12 x hx1 x hx2 rfl)
    hPF1ch hPF2ch (fun x => by simpa only [List.mem_append] using hPF12cov x) hPF1h hPF1l hPF2h hPF2l
  have hVcard_lt : (H_A ∪ {y₁, y₂}).card < Fintype.card α := by
    have hlt := hred.2.2.1
    simp only [Finset.coe_sort_coe, Fintype.card_coe] at hlt
    exact hlt
  exact hred.2.2.2 (hmin (H_A ∪ {y₁, y₂}) hVcard_lt hred.2.1)


/-- Connectedness of an induced subgraph from reachability to a single base vertex `r ∈ H`. -/
private lemma mc_connected_of_reach {α : Type*} [DecidableEq α]
    (G : SimpleGraph α) (H : Finset α) (r : α) (hr : r ∈ H)
    (hreach : ∀ v (hv : v ∈ H), (G.induce (H : Set α)).Reachable ⟨v, hv⟩ ⟨r, hr⟩) :
    (G.induce (H : Set α)).Connected := by
  have : Nonempty ↥(H : Set α) := ⟨⟨r, hr⟩⟩
  exact ⟨fun x y => (hreach x.1 x.2).trans (hreach y.1 y.2).symm⟩

/-- Given `U` of size `r + 1` and `S` whose `M`-images are `r`-subsets of `U` with `3 ≤ (S.image M).card`,
extract 3 pairwise distinct `d₁, d₂, d₃ ∈ U` and `z₁, z₂, z₃ ∈ S` with `M zᵢ = U.erase dᵢ`. -/
private lemma mc_extract_three_erased {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (I U S : Finset α) {r : ℕ}
    (hU : U.card = r + 1)
    (hS : ∀ z ∈ S, (indepNbhd G I z).card = r ∧ indepNbhd G I z ⊆ U)
    (h3 : 3 ≤ (S.image (indepNbhd G I)).card) :
    ∃ d₁ ∈ U, ∃ d₂ ∈ U, ∃ d₃ ∈ U,
      d₁ ≠ d₂ ∧ d₁ ≠ d₃ ∧ d₂ ≠ d₃ ∧
      ∃ z₁ ∈ S, ∃ z₂ ∈ S, ∃ z₃ ∈ S,
        indepNbhd G I z₁ = U.erase d₁ ∧
        indepNbhd G I z₂ = U.erase d₂ ∧
        indepNbhd G I z₃ = U.erase d₃ := by
  let ℱ := S.image (indepNbhd G I)
  have h1pos : 0 < ℱ.card := by dsimp only [ℱ]; omega
  obtain ⟨A₁, hA₁⟩ := Finset.card_pos.mp h1pos
  have h2pos : 0 < (ℱ.erase A₁).card := by rw [Finset.card_erase_of_mem hA₁]; dsimp only [ℱ]; omega
  obtain ⟨A₂, hA₂'⟩ := Finset.card_pos.mp h2pos
  have hA₂ : A₂ ∈ ℱ := Finset.mem_of_mem_erase hA₂'
  have hA12 : A₂ ≠ A₁ := Finset.ne_of_mem_erase hA₂'
  have h3pos : 0 < ((ℱ.erase A₁).erase A₂).card := by
    rw [Finset.card_erase_of_mem hA₂', Finset.card_erase_of_mem hA₁]; dsimp only [ℱ]; omega
  obtain ⟨A₃, hA₃''⟩ := Finset.card_pos.mp h3pos
  have hA₃' : A₃ ∈ ℱ.erase A₁ := Finset.mem_of_mem_erase hA₃''
  have hA₃ : A₃ ∈ ℱ := Finset.mem_of_mem_erase hA₃'
  have hA32 : A₃ ≠ A₂ := Finset.ne_of_mem_erase hA₃''
  have hA31 : A₃ ≠ A₁ := Finset.ne_of_mem_erase hA₃'
  obtain ⟨z₁, hz₁, hMz₁⟩ := Finset.mem_image.mp hA₁
  obtain ⟨z₂, hz₂, hMz₂⟩ := Finset.mem_image.mp hA₂
  obtain ⟨z₃, hz₃, hMz₃⟩ := Finset.mem_image.mp hA₃
  have herase : ∀ z ∈ S, ∃ d ∈ U, indepNbhd G I z = U.erase d := by
    intro z hz
    have ⟨hcr, hsub⟩ := hS z hz
    have hs1 : (U \ indepNbhd G I z).card = 1 := by
      have := Finset.card_sdiff_add_card_eq_card hsub; omega
    obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hs1
    have hds : d ∈ U \ indepNbhd G I z := hd_eq.symm ▸ Finset.mem_singleton_self d
    refine ⟨d, (Finset.mem_sdiff.mp hds).1, ?_⟩
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hds).2 (h ▸ hx), hsub hx⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mp hds).1, hU, hcr]; omega
  obtain ⟨d₁, hd₁U, hzd₁⟩ := herase z₁ hz₁
  obtain ⟨d₂, hd₂U, hzd₂⟩ := herase z₂ hz₂
  obtain ⟨d₃, hd₃U, hzd₃⟩ := herase z₃ hz₃
  refine ⟨d₁, hd₁U, d₂, hd₂U, d₃, hd₃U, ?_, ?_, ?_, z₁, hz₁, z₂, hz₂, z₃, hz₃, hzd₁, hzd₂, hzd₃⟩
  · intro h; apply hA12.symm; rw [← hMz₁, ← hMz₂, hzd₁, hzd₂, h]
  · intro h; apply hA31.symm; rw [← hMz₁, ← hMz₃, hzd₁, hzd₃, h]
  · intro h; apply hA32.symm; rw [← hMz₂, ← hMz₃, hzd₂, hzd₃, h]

/-- **Universal Pure-`S₁` & Isolation Eliminator**:
Given core `A ⊆ I` (`A.Nonempty`, `3 ≤ I.card`) and high-fan buckets `B_hi b` (`b ∈ I \ A`),
if `S₁(b)` has zero edges to `S_A` and `B_hi b'` (`b' ≠ b`), and cannot touch `S₁(b')` when
`(B_hi b').Nonempty`, then EITHER `G` already has a Hamiltonian path (via `k3_twoPureS1_reduction`)
OR every leaf `b ∈ I \ A` has `(B_hi b).Nonempty` AND `S₁(b)` is isolated inside `B_hi b ∪ {b} ∪ S₁(b)`! -/
private lemma mc_no_pure_S1_of_isol {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (h3 : 3 ≤ vertexConnectivity G) (ht5 : largestInducedTreeSize G ≤ 5)
    (hmin : ∀ W : Finset α, W.card < Fintype.card α →
      3 ≤ vertexConnectivity (G.induce (W : Set α)) → HasHamiltonianPath (G.induce (W : Set α)))
    {I A : Finset α} (hIind : G.IsIndepSet (I : Set α))
    (hImax : ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ I.card)
    (hI3 : 3 ≤ I.card) (hAI : A ⊆ I) (hAne : A.Nonempty)
    (B_hi : α → Finset α)
    (hclass : ∀ v : α, v ∉ I → ¬indepNbhd G I v ⊆ A →
      ∃ b ∈ I \ A, v ∈ mcS1 G I b ∨ v ∈ B_hi b)
    (hB_spec : ∀ b ∈ I \ A, ∀ y ∈ B_hi b,
      y ∉ I ∧ b ∈ indepNbhd G I y ∧ (indepNbhd G I y).erase b ⊆ A)
    (hS1_no_SA : ∀ b ∈ I \ A, ∀ u ∈ mcS1 G I b, ∀ q : α, q ∉ I → indepNbhd G I q ⊆ A → ¬G.Adj u q)
    (hS1_no_otherB : ∀ b ∈ I \ A, ∀ u ∈ mcS1 G I b, ∀ b' ∈ I \ A, b' ≠ b → ∀ y' ∈ B_hi b', ¬G.Adj u y')
    (hS1_no_S1_if_B : ∀ b ∈ I \ A, ∀ b' ∈ I \ A, b ≠ b' → (B_hi b').Nonempty →
      ∀ u ∈ mcS1 G I b, ∀ u' ∈ mcS1 G I b', ¬G.Adj u u') :
    HasHamiltonianPath G ∨
      ((∀ b ∈ I \ A, (B_hi b).Nonempty) ∧
       (∀ b ∈ I \ A, ∀ u ∈ mcS1 G I b, ∀ w : α, G.Adj u w →
         w ∈ B_hi b ∨ w ∈ insert b (mcS1 G I b))) := by
  have hpure_of_empty : ∀ {b : α}, b ∈ I \ A → B_hi b = ∅ →
      ∀ x : α, x ∉ I → G.Adj x b → indepNbhd G I x = {b} := by
    intro b hbL hBe x hxI hxb
    have hbI := (Finset.mem_sdiff.mp hbL).1
    have hbA := (Finset.mem_sdiff.mp hbL).2
    have hbMx : b ∈ indepNbhd G I x := mem_indepNbhd.mpr ⟨hbI, hxb⟩
    have hnotA : ¬indepNbhd G I x ⊆ A := fun hsub => hbA (hsub hbMx)
    obtain ⟨b', hb'L, hxS | hxB⟩ := hclass x hxI hnotA
    · have hMx := (mem_mcS1.mp hxS).2
      have hbb' : b = b' := by simpa [hMx] using hbMx
      rw [hMx, hbb']
    · have her := (hB_spec b' hb'L x hxB).2.2
      have hbb' : b = b' := by
        by_contra hne
        exact hbA (her (Finset.mem_erase.mpr ⟨hne, hbMx⟩))
      rw [← hbb', hBe] at hxB
      exact (Finset.notMem_empty x hxB).elim
  by_cases htwo : ∃ b₁ ∈ I \ A, ∃ b₂ ∈ I \ A, b₁ ≠ b₂ ∧ B_hi b₁ = ∅ ∧ B_hi b₂ = ∅
  · obtain ⟨b₁, hb1L, b₂, hb2L, hb12, hB1, hB2⟩ := htwo
    exact Or.inl (k3_twoPureS1_reduction G h3 ht5 hmin I hIind hImax hI3
      (Finset.mem_sdiff.mp hb1L).1 (Finset.mem_sdiff.mp hb2L).1 hb12
      (hpure_of_empty hb1L hB1) (hpure_of_empty hb2L hB2))
  · push Not at htwo
    have hBne : ∀ b ∈ I \ A, (B_hi b).Nonempty := by
      intro b₀ hb0L
      by_contra hB0_not
      have hB0 : B_hi b₀ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB0_not
      have hother_ne : ∀ b' ∈ I \ A, b' ≠ b₀ → (B_hi b').Nonempty := fun b' hb'L hb'0 =>
        htwo b₀ hb0L b' hb'L hb'0.symm hB0
      let K : Finset α := insert b₀ (mcS1 G I b₀)
      obtain ⟨a₀, ha₀A⟩ := hAne
      have ha₀_notK : a₀ ∉ K := by
        intro h
        rcases Finset.mem_insert.mp h with h1 | h2
        · exact (Finset.mem_sdiff.mp hb0L).2 (h1 ▸ ha₀A)
        · exact (mem_mcS1.mp h2).1 (hAI ha₀A)
      have hisol : ∀ u ∈ K, ∀ w : α, G.Adj u w → w ∈ K ∨ w ∈ (∅ : Finset α) := by
        intro u huK w huw
        left
        rcases Finset.mem_insert.mp huK with hu0 | huS
        · subst u
          have hwI : w ∉ I := fun hw => hIind (Finset.mem_sdiff.mp hb0L).1 hw huw.ne huw
          exact Finset.mem_insert_of_mem (mem_mcS1.mpr ⟨hwI, hpure_of_empty hb0L hB0 w hwI huw.symm⟩)
        · by_cases hwI : w ∈ I
          · have : w ∈ indepNbhd G I u := mem_indepNbhd.mpr ⟨hwI, huw⟩
            rw [(mem_mcS1.mp huS).2, Finset.mem_singleton] at this
            exact this ▸ Finset.mem_insert_self b₀ _
          · by_cases hwA : indepNbhd G I w ⊆ A
            · exact (hS1_no_SA b₀ hb0L u huS w hwI hwA huw).elim
            · obtain ⟨b', hb'L, hwS | hwB⟩ := hclass w hwI hwA
              · by_cases hb'0 : b' = b₀
                · subst b'; exact Finset.mem_insert_of_mem hwS
                · exact (hS1_no_S1_if_B b₀ hb0L b' hb'L (Ne.symm hb'0) (hother_ne b' hb'L hb'0)
                    u huS w hwS huw).elim
              · by_cases hb'0 : b' = b₀
                · subst b'; rw [hB0] at hwB; exact (Finset.notMem_empty w hwB).elim
                · exact (hS1_no_otherB b₀ hb0L u huS b' hb'L hb'0 w hwB huw).elim
      have h3le := mc_card_ge3_of_isolated h3 ⟨b₀, Finset.mem_insert_self b₀ _⟩ ha₀_notK
        (Finset.notMem_empty a₀) (Finset.disjoint_empty_right K) hisol
      simp at h3le
    refine Or.inr ⟨hBne, ?_⟩
    intro b hbL u huS w huw
    by_cases hwI : w ∈ I
    · have : w ∈ indepNbhd G I u := mem_indepNbhd.mpr ⟨hwI, huw⟩
      rw [(mem_mcS1.mp huS).2, Finset.mem_singleton] at this
      rw [this]; exact Or.inr (Finset.mem_insert_self b _)
    · by_cases hwA : indepNbhd G I w ⊆ A
      · exact (hS1_no_SA b hbL u huS w hwI hwA huw).elim
      · obtain ⟨b', hb'L, hwS | hwB⟩ := hclass w hwI hwA
        · by_cases hb'b : b' = b
          · subst b'; exact Or.inr (Finset.mem_insert_of_mem hwS)
          · exact (hS1_no_S1_if_B b hbL b' hb'L (Ne.symm hb'b) (hBne b' hb'L) u huS w hwS huw).elim
        · by_cases hb'b : b' = b
          · subst b'; exact Or.inl hwB
          · exact (hS1_no_otherB b hbL u huS b' hb'L hb'b w hwB huw).elim

/-- **Universal Split Arithmetic (`|T| = 2`, `|M(q)| ≤ 3`)**:
If `q ∉ I` (`(M q).card ≤ 3`, `b₁, b₂ ∉ M q`) sees `y₁ ∈ mcB G I T b₁` and misses `y₂ ∈ mcB G I T b₂`,
then EITHER `M(q) ⊆ T` OR `∃ a ∈ M(q) \ T, M(q) = insert a T`! -/
private lemma mc_split_forces_insert_T {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I T : Finset α} (hIind : G.IsIndepSet (I : Set α)) (hT2 : T.card = 2)
    {b₁ b₂ y₁ y₂ q : α} (hb1T : b₁ ∉ T) (hb2T : b₂ ∉ T)
    (hy1 : y₁ ∈ mcB G I T b₁) (hy2 : y₂ ∈ mcB G I T b₂)
    (hqI : q ∉ I) (hq_le3 : (indepNbhd G I q).card ≤ 3)
    (hb1Mq : b₁ ∉ indepNbhd G I q) (hb2Mq : b₂ ∉ indepNbhd G I q)
    (hqy1 : G.Adj q y₁) (hnqy2 : ¬G.Adj q y₂) :
    indepNbhd G I q ⊆ T ∨ ∃ a ∈ indepNbhd G I q \ T, indepNbhd G I q = insert a T := by
  by_cases hsub : indepNbhd G I q ⊆ T
  · exact Or.inl hsub
  · right
    obtain ⟨a, haMq, haT⟩ := Finset.not_subset.mp hsub
    obtain ⟨hy1I, hMy1⟩ := mem_mcB.mp hy1
    obtain ⟨hy2I, hMy2⟩ := mem_mcB.mp hy2
    have hq_inter1 : indepNbhd G I q ∩ indepNbhd G I y₁ = indepNbhd G I q ∩ T := by
      ext x; simp only [Finset.mem_inter, hMy1, Finset.mem_insert]
      constructor
      · rintro ⟨hxq, rfl | hxT⟩
        · exact (hb1Mq hxq).elim
        · exact ⟨hxq, hxT⟩
      · rintro ⟨hxq, hxT⟩; exact ⟨hxq, Or.inr hxT⟩
    have hq_inter2 : indepNbhd G I q ∩ indepNbhd G I y₂ = indepNbhd G I q ∩ T := by
      ext x; simp only [Finset.mem_inter, hMy2, Finset.mem_insert]
      constructor
      · rintro ⟨hxq, rfl | hxT⟩
        · exact (hb2Mq hxq).elim
        · exact ⟨hxq, hxT⟩
      · rintro ⟨hxq, hxT⟩; exact ⟨hxq, Or.inr hxT⟩
    have hy1_c : (indepNbhd G I y₁).card = 3 := by rw [hMy1, Finset.card_insert_of_notMem hb1T, hT2]
    have hy2_c : (indepNbhd G I y₂).card = 3 := by rw [hMy2, Finset.card_insert_of_notMem hb2T, hT2]
    have hsd1 := mc_ut2_adj ht5 hIind hqI hy1I hqy1.ne hqy1
    have h1a := Finset.card_sdiff_add_card_inter (indepNbhd G I q) (indepNbhd G I y₁)
    have h1b : (indepNbhd G I y₁ \ indepNbhd G I q).card + (indepNbhd G I q ∩ indepNbhd G I y₁).card =
        (indepNbhd G I y₁).card := by rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter _ _
    rw [hq_inter1] at h1a h1b
    have hstrict : (indepNbhd G I q ∩ T).card < (indepNbhd G I q).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, fun heq =>
        haT (Finset.mem_inter.mp (heq ▸ haMq)).2⟩)
    have hk_pos : 0 < (indepNbhd G I q ∩ T).card := by omega
    have hinter2_ne : (indepNbhd G I q ∩ indepNbhd G I y₂).Nonempty := by
      rw [hq_inter2]; exact Finset.card_pos.mp hk_pos
    have hqy2_ne : q ≠ y₂ := fun h => hb2Mq (h ▸ (hMy2.symm ▸ Finset.mem_insert_self b₂ T))
    have hsd2 := mc_ut2_nonadj ht5 hIind hqI hy2I hqy2_ne hnqy2 hinter2_ne
    have h2a := Finset.card_sdiff_add_card_inter (indepNbhd G I q) (indepNbhd G I y₂)
    have h2b : (indepNbhd G I y₂ \ indepNbhd G I q).card + (indepNbhd G I q ∩ indepNbhd G I y₂).card =
        (indepNbhd G I y₂).card := by rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter _ _
    rw [hq_inter2] at h2a h2b
    have hk_le2 : (indepNbhd G I q ∩ T).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_right).trans hT2.le
    have hk2 : (indepNbhd G I q ∩ T).card = 2 := by omega
    have hq3 : (indepNbhd G I q).card = 3 := by omega
    have hTsub : T ⊆ indepNbhd G I q := by
      have hTeq : indepNbhd G I q ∩ T = T :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact hTeq ▸ Finset.inter_subset_left
    refine ⟨a, Finset.mem_sdiff.mpr ⟨haMq, haT⟩, ?_⟩
    symm
    exact Finset.eq_of_subset_of_card_le (Finset.insert_subset haMq hTsub)
      (by rw [Finset.card_insert_of_notMem haT, hT2, hq3])

/-! ### Section 2: Corollary 2.1 — Case 5 (`m = 4`, 3-of-5 Core, `|I| ≥ 6`) -/

/-- **Case 5 (`m = 4`, 3-of-5 Core, `|I| ≥ 6`)**:
Every 3-connected `tree(G) ≤ 5` minimal counterexample falling in the 3-of-5 Core branch
(`|U| = 5`, `|ℱ₄| = 3`, `∀ A ∈ ℱ₄, A ⊆ U`) has a Hamiltonian path via `k3_fan_kill_of_anchored_leaves`! -/
theorem k3_case5_hasHamiltonianPath
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α)
    (h3 : 3 ≤ vertexConnectivity G)
    (ht5 : largestInducedTreeSize G ≤ 5)
    (hmin : ∀ W : Finset α, W.card < Fintype.card α →
      3 ≤ vertexConnectivity (G.induce (W : Set α)) →
      HasHamiltonianPath (G.induce (W : Set α)))
    (I : Finset α) (hIind : G.IsIndepSet (I : Set α))
    (hImax : ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ I.card)
    (hI6 : 6 ≤ I.card)
    (U : Finset α) (hUI : U ⊆ I) (hU5 : U.card = 5)
    (hF4_eq3 : (((Finset.univ \ I).filter (fun x => (indepNbhd G I x).card = 4)).image (indepNbhd G I)).card = 3)
    (hUall : ∀ A ∈ ((Finset.univ \ I).filter (fun x => (indepNbhd G I x).card = 4)).image (indepNbhd G I), A ⊆ U) :
    HasHamiltonianPath G := by
  classical
  have hconn : G.Connected := connected_of_one_le_vertexConnectivity (by omega)
  let S₄ : Finset α := (Finset.univ \ I).filter (fun x => (indepNbhd G I x).card = 4)
  have hMbounds : ∀ v : α, v ∉ I → 1 ≤ (indepNbhd G I v).card ∧ (indepNbhd G I v).card ≤ 4 :=
    fun v hv => indepNbhd_card_bounds ht5 hIind hImax hv
  have hS4_spec : ∀ z ∈ S₄, (indepNbhd G I z).card = 4 ∧ indepNbhd G I z ⊆ U := fun z hz =>
    ⟨(Finset.mem_filter.mp hz).2, hUall _ (Finset.mem_image.mpr ⟨z, hz, rfl⟩)⟩
  obtain ⟨d₁, hd1U, d₂, hd2U, d₃, hd3U, hd12, hd13, hd23,
      z₁, hz1S, z₂, hz2S, z₃, hz3S, hMz1, hMz2, hMz3⟩ :=
    mc_extract_three_erased G I U S₄ (r := 4) (by omega) hS4_spec (by dsimp only [S₄]; omega)
  have hz1I : z₁ ∉ I := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz1S).1).2
  have hz2I : z₂ ∉ I := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz2S).1).2
  have hz3I : z₃ ∉ I := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz3S).1).2
  have hS4_cases : ∀ z : α, z ∉ I → (indepNbhd G I z).card = 4 →
      indepNbhd G I z = U.erase d₁ ∨ indepNbhd G I z = U.erase d₂ ∨ indepNbhd G I z = U.erase d₃ := by
    have htri_sub : ({U.erase d₁, U.erase d₂, U.erase d₃} : Finset (Finset α)) ⊆ S₄.image (indepNbhd G I) := by
      intro X hX; simp only [Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl | rfl
      · exact Finset.mem_image.mpr ⟨z₁, hz1S, hMz1⟩
      · exact Finset.mem_image.mpr ⟨z₂, hz2S, hMz2⟩
      · exact Finset.mem_image.mpr ⟨z₃, hz3S, hMz3⟩
    have hne12 : U.erase d₁ ≠ U.erase d₂ := fun h => by
      have : d₂ ∈ U.erase d₁ := Finset.mem_erase.mpr ⟨hd12.symm, hd2U⟩
      rw [h] at this; exact (Finset.notMem_erase d₂ U) this
    have hne13 : U.erase d₁ ≠ U.erase d₃ := fun h => by
      have : d₃ ∈ U.erase d₁ := Finset.mem_erase.mpr ⟨hd13.symm, hd3U⟩
      rw [h] at this; exact (Finset.notMem_erase d₃ U) this
    have hne23 : U.erase d₂ ≠ U.erase d₃ := fun h => by
      have : d₃ ∈ U.erase d₂ := Finset.mem_erase.mpr ⟨hd23.symm, hd3U⟩
      rw [h] at this; exact (Finset.notMem_erase d₃ U) this
    have htri_card : ({U.erase d₁, U.erase d₂, U.erase d₃} : Finset (Finset α)).card = 3 := by
      simp [hne12, hne13, hne23]
    have hFeq : S₄.image (indepNbhd G I) = {U.erase d₁, U.erase d₂, U.erase d₃} :=
      (Finset.eq_of_subset_of_card_le htri_sub (by rw [htri_card]; exact hF4_eq3.le)).symm
    intro z hzI hz4
    have hmem : indepNbhd G I z ∈ S₄.image (indepNbhd G I) :=
      Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzI⟩, hz4⟩, rfl⟩
    rw [hFeq] at hmem; simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem
  let D : Finset α := {d₁, d₂, d₃}
  let T : Finset α := U \ D
  have hDsubU : D ⊆ U := by intro x hx; simp only [D, Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption
  have hD3 : D.card = 3 := by simp [D, hd12, hd13, hd23]
  have hT2 : T.card = 2 := by have := Finset.card_sdiff_add_card_eq_card hDsubU; dsimp only [T]; omega
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  have hTU : T ⊆ U := Finset.sdiff_subset
  have hU_cov : ∀ a ∈ U, ∃ z : α, z ∉ I ∧ (indepNbhd G I z).card = 4 ∧ a ∈ indepNbhd G I z := by
    intro a haU
    by_cases h1 : a = d₁
    · exact ⟨z₂, hz2I, (hS4_spec z₂ hz2S).1, by rw [hMz2]; exact Finset.mem_erase.mpr ⟨h1 ▸ hd12, haU⟩⟩
    · exact ⟨z₁, hz1I, (hS4_spec z₁ hz1S).1, by rw [hMz1]; exact Finset.mem_erase.mpr ⟨h1, haU⟩⟩
  have hSm_sub : ∀ z : α, z ∉ I → (indepNbhd G I z).card = 4 → indepNbhd G I z ⊆ U := fun z hzI hz4 =>
    hUall _ (Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzI⟩, hz4⟩, rfl⟩)
  -- `T ⊆ M zᵢ` and `M zᵢ \ T` has exact pair `{dⱼ, dₖ}`!
  have hTsub_er : ∀ {d : α}, d ∈ D → T ⊆ U.erase d := fun hd x hx =>
    Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hx).2 (h ▸ hd), (Finset.mem_sdiff.mp hx).1⟩
  have hMz1_diff : indepNbhd G I z₁ \ T = {d₂, d₃} := by
    rw [hMz1]; ext x; simp only [T, D, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hx1, hxU⟩, hnot⟩
      by_contra h23; push Not at h23; exact hnot ⟨hxU, by rintro (rfl | rfl | rfl); exact hx1 rfl; exact h23.1 rfl; exact h23.2 rfl⟩
    · rintro (rfl | rfl)
      · exact ⟨⟨hd12.symm, hd2U⟩, fun ⟨_, h⟩ => h (Or.inr (Or.inl rfl))⟩
      · exact ⟨⟨hd13.symm, hd3U⟩, fun ⟨_, h⟩ => h (Or.inr (Or.inr rfl))⟩
  have hMz2_diff : indepNbhd G I z₂ \ T = {d₁, d₃} := by
    rw [hMz2]; ext x; simp only [T, D, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hx2, hxU⟩, hnot⟩
      by_contra h13; push Not at h13; exact hnot ⟨hxU, by rintro (rfl | rfl | rfl); exact h13.1 rfl; exact hx2 rfl; exact h13.2 rfl⟩
    · rintro (rfl | rfl)
      · exact ⟨⟨hd12, hd1U⟩, fun ⟨_, h⟩ => h (Or.inl rfl)⟩
      · exact ⟨⟨hd23.symm, hd3U⟩, fun ⟨_, h⟩ => h (Or.inr (Or.inr rfl))⟩
  have hMz3_diff : indepNbhd G I z₃ \ T = {d₁, d₂} := by
    rw [hMz3]; ext x; simp only [T, D, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hx3, hxU⟩, hnot⟩
      by_contra h12; push Not at h12; exact hnot ⟨hxU, by rintro (rfl | rfl | rfl); exact h12.1 rfl; exact h12.2 rfl; exact hx3 rfl⟩
    · rintro (rfl | rfl)
      · exact ⟨⟨hd13, hd1U⟩, fun ⟨_, h⟩ => h (Or.inl rfl)⟩
      · exact ⟨⟨hd23, hd2U⟩, fun ⟨_, h⟩ => h (Or.inr (Or.inl rfl))⟩
  -- Every outside vertex `v ∉ I` with `¬M v ⊆ U` lies in `mcS1 G I b` or `mcB G I T b` (`b ∈ I \ U`)!
  have hclass : ∀ v : α, v ∉ I → ¬indepNbhd G I v ⊆ U →
      ∃ b ∈ I \ U, v ∈ mcS1 G I b ∨ v ∈ mcB G I T b := by
    intro v hvI hv_notU
    obtain ⟨b, hbL, hS1 | ⟨hv3, hbM, herU⟩⟩ := outside_vertex_classification hconn ht5 hIind hImax
      (m := 4) (by omega) (fun w hw => (hMbounds w hw).2)
      ⟨z₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz1I, (hS4_spec z₁ hz1S).1⟩⟩
      hU_cov hSm_sub hvI hv_notU
    · exact ⟨b, hbL, Or.inl hS1⟩
    · refine ⟨b, hbL, Or.inr (mem_mcB.mpr ⟨hvI, ?_⟩)⟩
      have her2 : ((indepNbhd G I v).erase b).card = 2 := by rw [Finset.card_erase_of_mem hbM, hv3]
      have her_eq_T : (indepNbhd G I v).erase b = T := by
        apply Finset.eq_of_subset_of_card_le _ (by omega)
        intro x hx
        refine Finset.mem_sdiff.mpr ⟨herU hx, fun hxD => ?_⟩
        -- `x ∈ D`, pick `z ∈ {z₁, z₂, z₃}` with `M z = U.erase x`!
        have hpick : ∃ z : α, z ∉ I ∧ (indepNbhd G I z).card = 4 ∧ indepNbhd G I z = U.erase x := by
          simp only [D, Finset.mem_insert, Finset.mem_singleton] at hxD
          rcases hxD with rfl | rfl | rfl
          · exact ⟨z₁, hz1I, (hS4_spec z₁ hz1S).1, hMz1⟩
          · exact ⟨z₂, hz2I, (hS4_spec z₂ hz2S).1, hMz2⟩
          · exact ⟨z₃, hz3I, (hS4_spec z₃ hz3S).1, hMz3⟩
        obtain ⟨z, hzI, hz4, hMz⟩ := hpick
        obtain ⟨x', hx', hxx'⟩ := Finset.exists_mem_ne (by omega : 1 < ((indepNbhd G I v).erase b).card) x
        have hx'Mz : x' ∈ indepNbhd G I z := by
          rw [hMz]; exact Finset.mem_erase.mpr ⟨hxx', herU hx'⟩
        have hb_notMz : b ∉ indepNbhd G I z := fun h => (Finset.mem_sdiff.mp hbL).2 (hSm_sub z hzI hz4 h)
        have hx_notMz : x ∉ indepNbhd G I z := by rw [hMz]; exact Finset.notMem_erase x U
        have hxb : x ≠ b := Finset.ne_of_mem_erase hx
        have h2diff : 2 ≤ (indepNbhd G I v \ indepNbhd G I z).card := by
          have hsub : ({x, b} : Finset α) ⊆ indepNbhd G I v \ indepNbhd G I z := by
            intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hx, hx_notMz⟩
            · exact Finset.mem_sdiff.mpr ⟨hbM, hb_notMz⟩
          calc 2 = ({x, b} : Finset α).card := (Finset.card_pair hxb).symm
            _ ≤ _ := Finset.card_le_card hsub
        exact k3_no_hitA_and_twoL ht5 hIind (m := 4) (by omega) (fun w hw => (hMbounds w hw).2)
          hvI hzI hz4 ⟨x', Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hx', hx'Mz⟩⟩ h2diff
      rw [← her_eq_T, Finset.insert_erase hbM]
  -- Every `y ∈ mcB G I T b` (`b ∈ I \ U`) is adjacent to ALL `z ∈ S₄`!
  have hB_adj_S4 : ∀ b ∈ I \ U, ∀ y ∈ mcB G I T b, ∀ z : α, z ∉ I → (indepNbhd G I z).card = 4 → G.Adj y z := by
    intro b hbL y hy z hzI hz4
    obtain ⟨hyI, hMy⟩ := mem_mcB.mp hy
    have hbMz : b ∉ indepNbhd G I z := fun h => (Finset.mem_sdiff.mp hbL).2 (hSm_sub z hzI hz4 h)
    have hTMz : T ⊆ indepNbhd G I z := by
      rcases hS4_cases z hzI hz4 with h | h | h <;> rw [h]
      · exact hTsub_er (by simp [D])
      · exact hTsub_er (by simp [D])
      · exact hTsub_er (by simp [D])
    have hdiff2 : (indepNbhd G I z \ T).card = 2 := by
      have := Finset.card_sdiff_add_card_eq_card hTMz; omega
    have hsd := mc_symmDiff_insert_sub hTMz hbMz hdiff2
    rw [← hMy] at hsd
    obtain ⟨t₀, ht₀⟩ := hTne
    exact mc_adj_of_symmDiff_three ht5 hIind hyI hzI
      ⟨t₀, Finset.mem_inter.mpr ⟨hMy.symm ▸ Finset.mem_insert_of_mem ht₀, hTMz ht₀⟩⟩ (by omega)
  have hS1_no_z : ∀ b ∈ I \ U, ∀ u ∈ mcS1 G I b, ∀ z : α, z ∉ I → (indepNbhd G I z).card = 4 → ¬G.Adj u z := by
    intro b hbL u hu z hzI hz4
    obtain ⟨huI, hMu⟩ := mem_mcS1.mp hu
    have hbMz : b ∉ indepNbhd G I z := fun h => (Finset.mem_sdiff.mp hbL).2 (hSm_sub z hzI hz4 h)
    have hdisj : Disjoint (indepNbhd G I u) (indepNbhd G I z) := by rw [hMu]; simp [hbMz]
    exact mc_not_adj_of_symmDiff_ge4 ht5 hIind huI hzI (by
      rw [Finset.sdiff_eq_self_of_disjoint hdisj, Finset.sdiff_eq_self_of_disjoint hdisj.symm, hMu,
        Finset.card_singleton, hz4]; omega)
  have hS1_no_SA : ∀ b ∈ I \ U, ∀ u ∈ mcS1 G I b, ∀ q : α, q ∉ I → indepNbhd G I q ⊆ U → ¬G.Adj u q := by
    intro b hbL u hu q hqI hMqU huq
    obtain ⟨huI, hMu⟩ := mem_mcS1.mp hu
    have hbMq : b ∉ indepNbhd G I q := fun h => (Finset.mem_sdiff.mp hbL).2 (hMqU h)
    have hdisj : Disjoint (indepNbhd G I u) (indepNbhd G I q) := by rw [hMu]; simp [hbMq]
    have hsd := mc_ut2_adj ht5 hIind huI hqI huq.ne huq
    rw [Finset.sdiff_eq_self_of_disjoint hdisj, Finset.sdiff_eq_self_of_disjoint hdisj.symm, hMu,
      Finset.card_singleton] at hsd
    have hq_le2 : (indepNbhd G I q).card ≤ 2 := by omega
    have hq_ne : (indepNbhd G I q).Nonempty := Finset.card_pos.mp (by have := (hMbounds q hqI).1; omega)
    have hmissD : ∃ d ∈ D, d ∉ indepNbhd G I q := by
      by_contra hall; push Not at hall
      have := Finset.card_le_card hall; omega
    obtain ⟨d, hdD, hdMq⟩ := hmissD
    have hpick : ∃ z : α, z ∉ I ∧ (indepNbhd G I z).card = 4 ∧ indepNbhd G I z = U.erase d := by
      simp only [D, Finset.mem_insert, Finset.mem_singleton] at hdD
      rcases hdD with rfl | rfl | rfl
      · exact ⟨z₁, hz1I, (hS4_spec z₁ hz1S).1, hMz1⟩
      · exact ⟨z₂, hz2I, (hS4_spec z₂ hz2S).1, hMz2⟩
      · exact ⟨z₃, hz3I, (hS4_spec z₃ hz3S).1, hMz3⟩
    obtain ⟨z, hzI, hz4, hMz⟩ := hpick
    have hMq_sub : indepNbhd G I q ⊆ indepNbhd G I z := fun x hx => by
      rw [hMz]; exact Finset.mem_erase.mpr ⟨fun h => hdMq (h ▸ hx), hMqU hx⟩
    have hdiff_ge2 : 2 ≤ (indepNbhd G I z \ indepNbhd G I q).card := by
      have := Finset.card_sdiff_add_card_eq_card hMq_sub; omega
    obtain ⟨a₁, ha1, a₂, ha2, ha12⟩ := exists_two_of_card_ge2 hdiff_ge2
    exact mc_s1_no_q_of_diff2 ht5 hIind (Finset.mem_sdiff.mp hbL).1 hu hqI hzI
      (fun h => (Finset.mem_sdiff.mp hbL).2 (hSm_sub z hzI hz4 h))
      hMq_sub hq_ne ha1 ha2 ha12 (hS1_no_z b hbL u hu z hzI hz4) huq
  have hd2_diff1 : d₂ ∈ indepNbhd G I z₁ \ T := hMz1_diff.symm ▸ Finset.mem_insert_self d₂ {d₃}
  have hd3_diff1 : d₃ ∈ indepNbhd G I z₁ \ T := hMz1_diff.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d₃)
  have hS1_no_otherB : ∀ b ∈ I \ U, ∀ u ∈ mcS1 G I b, ∀ b' ∈ I \ U, b' ≠ b →
      ∀ y' ∈ mcB G I T b', ¬G.Adj u y' := by
    intro b hbL u hu b' hb'L hb'b y' hy'
    have hbMz1 : b ∉ indepNbhd G I z₁ := fun h => (Finset.mem_sdiff.mp hbL).2 (hSm_sub z₁ hz1I (hS4_spec z₁ hz1S).1 h)
    have hbMy' : b ∉ indepNbhd G I y' := by
      rw [(mem_mcB.mp hy').2, Finset.mem_insert]; rintro (rfl | h)
      · exact hb'b rfl
      · exact (Finset.mem_sdiff.mp hbL).2 (hTU h)
    have ha1 : d₂ ∈ indepNbhd G I z₁ \ indepNbhd G I y' := Finset.mem_sdiff.mpr
      ⟨(Finset.mem_sdiff.mp hd2_diff1).1, by
        rw [(mem_mcB.mp hy').2, Finset.mem_insert]; rintro (rfl | h)
        · exact (Finset.mem_sdiff.mp hb'L).2 hd2U
        · exact (Finset.mem_sdiff.mp hd2_diff1).2 h⟩
    have ha2 : d₃ ∈ indepNbhd G I z₁ \ indepNbhd G I y' := Finset.mem_sdiff.mpr
      ⟨(Finset.mem_sdiff.mp hd3_diff1).1, by
        rw [(mem_mcB.mp hy').2, Finset.mem_insert]; rintro (rfl | h)
        · exact (Finset.mem_sdiff.mp hb'L).2 hd3U
        · exact (Finset.mem_sdiff.mp hd3_diff1).2 h⟩
    exact mc_s1_no_other_B ht5 hIind (Finset.mem_sdiff.mp hbL).1 hu (mem_mcB.mp hy').1 hz1I
      hbMz1 hbMy' (hB_adj_S4 b' hb'L y' hy' z₁ hz1I (hS4_spec z₁ hz1S).1)
      (hS1_no_z b hbL u hu z₁ hz1I (hS4_spec z₁ hz1S).1) ha1 ha2 hd23
  have hS1_join_B : ∀ b ∈ I \ U, ∀ u ∈ mcS1 G I b, ∀ y ∈ mcB G I T b, G.Adj u y := by
    intro b hbL u hu y hy
    have hbT : b ∉ T := fun h => (Finset.mem_sdiff.mp hbL).2 (hTU h)
    have hMy2 : 2 ≤ (indepNbhd G I y).card := by
      rw [(mem_mcB.mp hy).2, Finset.card_insert_of_notMem hbT, hT2]; omega
    have ha1 : d₂ ∈ indepNbhd G I z₁ \ indepNbhd G I y := Finset.mem_sdiff.mpr
      ⟨(Finset.mem_sdiff.mp hd2_diff1).1, by
        rw [(mem_mcB.mp hy).2, Finset.mem_insert]; rintro (rfl | h)
        · exact (Finset.mem_sdiff.mp hbL).2 hd2U
        · exact (Finset.mem_sdiff.mp hd2_diff1).2 h⟩
    have ha2 : d₃ ∈ indepNbhd G I z₁ \ indepNbhd G I y := Finset.mem_sdiff.mpr
      ⟨(Finset.mem_sdiff.mp hd3_diff1).1, by
        rw [(mem_mcB.mp hy).2, Finset.mem_insert]; rintro (rfl | h)
        · exact (Finset.mem_sdiff.mp hbL).2 hd3U
        · exact (Finset.mem_sdiff.mp hd3_diff1).2 h⟩
    exact mc_s1_adj_same_B ht5 hIind (Finset.mem_sdiff.mp hbL).1 hu (mem_mcB.mp hy).1 hz1I
      (fun h => (Finset.mem_sdiff.mp hbL).2 (hSm_sub z₁ hz1I (hS4_spec z₁ hz1S).1 h))
      ((mem_mcB.mp hy).2 ▸ Finset.mem_insert_self b T) hMy2
      (hB_adj_S4 b hbL y hy z₁ hz1I (hS4_spec z₁ hz1S).1)
      (hS1_no_z b hbL u hu z₁ hz1I (hS4_spec z₁ hz1S).1) ha1 ha2 hd23
  have hS1_no_S1_if_B : ∀ b ∈ I \ U, ∀ b' ∈ I \ U, b ≠ b' → (mcB G I T b').Nonempty →
      ∀ u ∈ mcS1 G I b, ∀ u' ∈ mcS1 G I b', ¬G.Adj u u' := by
    intro b hbL b' hb'L hbb' ⟨y', hy'⟩ u hu u' hu'
    have ha1 : d₂ ∈ indepNbhd G I z₁ \ indepNbhd G I y' := Finset.mem_sdiff.mpr
      ⟨(Finset.mem_sdiff.mp hd2_diff1).1, by
        rw [(mem_mcB.mp hy').2, Finset.mem_insert]; rintro (rfl | h)
        · exact (Finset.mem_sdiff.mp hb'L).2 hd2U
        · exact (Finset.mem_sdiff.mp hd2_diff1).2 h⟩
    have hbMy' : b ∉ indepNbhd G I y' := by
      rw [(mem_mcB.mp hy').2, Finset.mem_insert]; rintro (rfl | h)
      · exact hbb' rfl
      · exact (Finset.mem_sdiff.mp hbL).2 (hTU h)
    exact mc_s1_no_S1_via_P6 ht5 hIind (Finset.mem_sdiff.mp hbL).1 hbb' hu hu'
      (mem_mcB.mp hy').1 hz1I
      (fun h => (Finset.mem_sdiff.mp hbL).2 (hSm_sub z₁ hz1I (hS4_spec z₁ hz1S).1 h))
      (fun h => (Finset.mem_sdiff.mp hb'L).2 (hSm_sub z₁ hz1I (hS4_spec z₁ hz1S).1 h))
      hbMy' ha1 (hS1_join_B b' hb'L u' hu' y' hy')
      (hB_adj_S4 b' hb'L y' hy' z₁ hz1I (hS4_spec z₁ hz1S).1)
      (hS1_no_otherB b hbL u hu b' hb'L hbb'.symm y' hy')
      (hS1_no_z b hbL u hu z₁ hz1I (hS4_spec z₁ hz1S).1)
      (hS1_no_z b' hb'L u' hu' z₁ hz1I (hS4_spec z₁ hz1S).1)
  have hB_spec : ∀ b ∈ I \ U, ∀ y ∈ mcB G I T b,
      y ∉ I ∧ b ∈ indepNbhd G I y ∧ (indepNbhd G I y).erase b ⊆ U := by
    intro b hbL y hy
    obtain ⟨hyI, hMy⟩ := mem_mcB.mp hy
    refine ⟨hyI, hMy ▸ Finset.mem_insert_self b T, fun x hx => ?_⟩
    have ⟨hxb, hxM⟩ := Finset.mem_erase.mp hx
    rw [hMy, Finset.mem_insert] at hxM
    rcases hxM with rfl | hxT
    · exact (hxb rfl).elim
    · exact hTU hxT
  rcases mc_no_pure_S1_of_isol G h3 ht5 hmin hIind hImax (by omega) hUI ⟨d₁, hd1U⟩
      (mcB G I T) hclass hB_spec hS1_no_SA hS1_no_otherB hS1_no_S1_if_B with hham | ⟨hH1_ne, hH2_isol⟩
  · exact hham
  -- Apply `k3_fan_kill_of_anchored_leaves` with `L_star := I \ U` and `T`!
  let L : Finset α := I \ U
  have hLsub : L ⊆ I := Finset.sdiff_subset
  have hLdisjT : Disjoint L T := Finset.disjoint_left.mpr fun b hbL hbT => (Finset.mem_sdiff.mp hbL).2 (hTU hbT)
  have hLne : L.Nonempty := Finset.card_pos.mp (by have := Finset.card_sdiff_add_card_eq_card hUI; dsimp only [L]; omega)
  have hH1_b_nbhd : ∀ b ∈ L, ∀ w : α, G.Adj b w → w ∈ mcB G I T b ∨ w ∈ mcS1 G I b := by
    intro b hbL w hbw
    have hbI := (Finset.mem_sdiff.mp hbL).1
    have hbU := (Finset.mem_sdiff.mp hbL).2
    have hwI : w ∉ I := fun h => hIind hbI h hbw.ne hbw
    have hbMw : b ∈ indepNbhd G I w := mem_indepNbhd.mpr ⟨hbI, hbw.symm⟩
    obtain ⟨b', hb'L, hwS | hwB⟩ := hclass w hwI (fun h => hbU (h hbMw))
    · have hbb' : b = b' := by simpa [(mem_mcS1.mp hwS).2] using hbMw
      exact Or.inr (hbb' ▸ hwS)
    · have hbb' : b = b' := by
        rw [(mem_mcB.mp hwB).2, Finset.mem_insert] at hbMw
        rcases hbMw with h | h
        · exact h
        · exact (hbU (hTU h)).elim
      exact Or.inl (hbb' ▸ hwB)
  have hH3_cross : ∀ b₁ ∈ L, ∀ b₂ ∈ L, b₁ ≠ b₂ →
      ∀ y₁ ∈ mcB G I T b₁, ∀ y₂ ∈ mcB G I T b₂, G.Adj y₁ y₂ := by
    intro b₁ hb1L b₂ hb2L hb12 y₁ hy1 y₂ hy2
    exact mc_cross_B_adj ht5 hIind (Finset.mem_sdiff.mp hb1L).1 (Finset.mem_sdiff.mp hb2L).1 hb12
      (fun h => (Finset.mem_sdiff.mp hb1L).2 (hTU h)) (fun h => (Finset.mem_sdiff.mp hb2L).2 (hTU h))
      hy1 hy2 hz1I
      (fun h => (Finset.mem_sdiff.mp hb1L).2 (hSm_sub z₁ hz1I (hS4_spec z₁ hz1S).1 h))
      (fun h => (Finset.mem_sdiff.mp hb2L).2 (hSm_sub z₁ hz1I (hS4_spec z₁ hz1S).1 h))
      (Finset.mem_sdiff.mp hd2_diff1).1 (Finset.mem_sdiff.mp hd2_diff1).2
      (hB_adj_S4 b₁ hb1L y₁ hy1 z₁ hz1I (hS4_spec z₁ hz1S).1)
      (hB_adj_S4 b₂ hb2L y₂ hy2 z₁ hz1I (hS4_spec z₁ hz1S).1)
  have hH3_alpha : ∀ b ∈ L, ∀ J : Finset α, J ⊆ mcB G I T b →
      G.IsIndepSet (J : Set α) → J.card ≤ 2 := by
    intro b hbL J hJB hJind
    exact mc_alpha_B_le2 ht5 hIind
      (fun h => (Finset.mem_sdiff.mp hbL).2 (hSm_sub z₁ hz1I (hS4_spec z₁ hz1S).1 h))
      (Finset.mem_sdiff.mp hd2_diff1).1 (Finset.mem_sdiff.mp hd3_diff1).1
      (Finset.mem_sdiff.mp hd2_diff1).2 (Finset.mem_sdiff.mp hd3_diff1).2 hd23
      (fun y hy => (hB_adj_S4 b hbL y hy z₁ hz1I (hS4_spec z₁ hz1S).1).symm) hJB hJind
  let F_all : Finset α := L.biUnion (fun b => mcB G I T b ∪ insert b (mcS1 G I b))
  let H_U : Finset α := Finset.univ \ F_all
  have hHU_mem : ∀ v : α, v ∈ H_U ↔ v ∈ U ∨ (v ∉ I ∧ indepNbhd G I v ⊆ U) := by
    intro v
    simp only [H_U, Finset.mem_sdiff, Finset.mem_univ, true_and, F_all, Finset.mem_biUnion,
      Finset.mem_union, Finset.mem_insert]
    constructor
    · intro hnot
      by_cases hvI : v ∈ I
      · left; by_contra hvU
        exact hnot ⟨v, Finset.mem_sdiff.mpr ⟨hvI, hvU⟩, Or.inr (Or.inl rfl)⟩
      · right; refine ⟨hvI, ?_⟩
        by_contra hnotU
        obtain ⟨b, hbL, hS | hB⟩ := hclass v hvI hnotU
        · exact hnot ⟨b, hbL, Or.inr (Or.inr hS)⟩
        · exact hnot ⟨b, hbL, Or.inl hB⟩
    · rintro (hvU | ⟨hvI, hvsub⟩) ⟨b, hbL, hB | hvb | hS⟩
      · exact (mem_mcB.mp hB).1 (hUI hvU)
      · exact (Finset.mem_sdiff.mp hbL).2 (hvb ▸ hvU)
      · exact (mem_mcS1.mp hS).1 (hUI hvU)
      · exact (Finset.mem_sdiff.mp hbL).2 (hvsub ((mem_mcB.mp hB).2 ▸ Finset.mem_insert_self b T))
      · exact hvI (hvb ▸ (Finset.mem_sdiff.mp hbL).1)
      · exact (Finset.mem_sdiff.mp hbL).2 (hvsub ((mem_mcS1.mp hS).2 ▸ Finset.mem_singleton_self b))
  have hH4_mod : ∀ v ∈ H_U,
      (∀ y ∈ L.biUnion (mcB G I T), G.Adj v y) ∨ (∀ y ∈ L.biUnion (mcB G I T), ¬G.Adj v y) := by
    intro v hvHU
    rcases (hHU_mem v).mp hvHU with hvU | ⟨hvI, hvsub⟩
    · by_cases hvT : v ∈ T
      · left; intro y hy
        obtain ⟨b, _, hyB⟩ := Finset.mem_biUnion.mp hy
        exact (mc_adj_of_mem_M ((mem_mcB.mp hyB).2 ▸ Finset.mem_insert_of_mem hvT)).symm
      · right; intro y hy hvy
        obtain ⟨b, hbL, hyB⟩ := Finset.mem_biUnion.mp hy
        have hmem : v ∈ indepNbhd G I y := mem_indepNbhd.mpr ⟨hUI hvU, hvy.symm⟩
        rw [(mem_mcB.mp hyB).2, Finset.mem_insert] at hmem
        rcases hmem with hvb | hvT'
        · exact (Finset.mem_sdiff.mp hbL).2 (hvb ▸ hvU)
        · exact hvT hvT'
    · by_cases hall : ∀ y ∈ L.biUnion (mcB G I T), G.Adj v y
      · exact Or.inl hall
      · by_cases hnone : ∀ y ∈ L.biUnion (mcB G I T), ¬G.Adj v y
        · exact Or.inr hnone
        · exfalso
          push Not at hall hnone
          obtain ⟨y₂, hy2F, hnv2⟩ := hall
          obtain ⟨y₁, hy1F, hv1⟩ := hnone
          obtain ⟨b₁, hb1L, hy1B⟩ := Finset.mem_biUnion.mp hy1F
          obtain ⟨b₂, hb2L, hy2B⟩ := Finset.mem_biUnion.mp hy2F
          have hv_le3 : (indepNbhd G I v).card ≤ 3 := by
            have h4 := (hMbounds v hvI).2
            by_contra hgt
            exact hnv2 (hB_adj_S4 b₂ hb2L y₂ hy2B v hvI (by omega)).symm
          have hb1Mv : b₁ ∉ indepNbhd G I v := fun h => (Finset.mem_sdiff.mp hb1L).2 (hvsub h)
          have hb2Mv : b₂ ∉ indepNbhd G I v := fun h => (Finset.mem_sdiff.mp hb2L).2 (hvsub h)
          rcases mc_split_forces_insert_T ht5 hIind hT2
              (fun h => (Finset.mem_sdiff.mp hb1L).2 (hTU h))
              (fun h => (Finset.mem_sdiff.mp hb2L).2 (hTU h))
              hy1B hy2B hvI hv_le3 hb1Mv hb2Mv hv1 hnv2 with hMvT | ⟨a, ha_sdiff, hMv_eq⟩
          · exact mc_no_split_of_Mq_sub_T ht5 hIind
              (Finset.mem_sdiff.mp hb1L).1 (Finset.mem_sdiff.mp hb2L).1
              (fun h => (Finset.mem_sdiff.mp hb1L).2 (hTU h))
              (fun h => (Finset.mem_sdiff.mp hb2L).2 (hTU h))
              hy1B hy2B hvI hMvT hz1I
              (fun h => (Finset.mem_sdiff.mp hb1L).2 (hSm_sub z₁ hz1I (hS4_spec z₁ hz1S).1 h))
              (fun h => (Finset.mem_sdiff.mp hb2L).2 (hSm_sub z₁ hz1I (hS4_spec z₁ hz1S).1 h))
              (Finset.mem_sdiff.mp hd2_diff1).1 (Finset.mem_sdiff.mp hd3_diff1).1
              (Finset.mem_sdiff.mp hd2_diff1).2 (Finset.mem_sdiff.mp hd3_diff1).2 hd23
              (hB_adj_S4 b₁ hb1L y₁ hy1B z₁ hz1I (hS4_spec z₁ hz1S).1)
              (hB_adj_S4 b₂ hb2L y₂ hy2B z₁ hz1I (hS4_spec z₁ hz1S).1) hv1 hnv2
          · have haMv := (Finset.mem_sdiff.mp ha_sdiff).1
            have haT := (Finset.mem_sdiff.mp ha_sdiff).2
            have haD : a ∈ D := by
              by_contra h; exact haT (Finset.mem_sdiff.mpr ⟨hvsub haMv, h⟩)
            have hpick : ∃ z' : α, z' ∉ I ∧ (indepNbhd G I z').card = 4 ∧ indepNbhd G I z' = U.erase a := by
              simp only [D, Finset.mem_insert, Finset.mem_singleton] at haD
              rcases haD with rfl | rfl | rfl
              · exact ⟨z₁, hz1I, (hS4_spec z₁ hz1S).1, hMz1⟩
              · exact ⟨z₂, hz2I, (hS4_spec z₂ hz2S).1, hMz2⟩
              · exact ⟨z₃, hz3I, (hS4_spec z₃ hz3S).1, hMz3⟩
            obtain ⟨z', hz'I, hz'4, hMz'⟩ := hpick
            have hTMz' : T ⊆ indepNbhd G I z' := by rw [hMz']; exact hTsub_er haD
            have haMz' : a ∉ indepNbhd G I z' := by rw [hMz']; exact Finset.notMem_erase a U
            have hdiff2 : (indepNbhd G I z' \ T).card = 2 := by
              have := Finset.card_sdiff_add_card_eq_card hTMz'; omega
            have hsd := mc_symmDiff_insert_sub hTMz' haMz' hdiff2
            rw [← hMv_eq] at hsd
            obtain ⟨t₀, ht₀⟩ := hTne
            have hvz' : G.Adj v z' := mc_adj_of_symmDiff_three ht5 hIind hvI hz'I
              ⟨t₀, Finset.mem_inter.mpr ⟨hMv_eq.symm ▸ Finset.mem_insert_of_mem ht₀, hTMz' ht₀⟩⟩ (by omega)
            obtain ⟨a', ha's⟩ := Finset.card_pos.mp (by omega : 0 < (indepNbhd G I z' \ T).card)
            have ha'Mz' := (Finset.mem_sdiff.mp ha's).1
            have ha'T := (Finset.mem_sdiff.mp ha's).2
            have ha'a : a' ≠ a := fun h => haMz' (h ▸ ha'Mz')
            have ha'Mv : a' ∉ indepNbhd G I v := by rw [hMv_eq, Finset.mem_insert]; simp [ha'a, ha'T]
            exact mc_no_split_via_third_z ht5 hIind (Finset.mem_sdiff.mp hb2L).1
              (fun h => (Finset.mem_sdiff.mp hb2L).2 (hTU h)) hy2B hvI hz'I
              (fun h => (Finset.mem_sdiff.mp hb2L).2 (hSm_sub z' hz'I hz'4 h))
              hb2Mv haMv haMz' haT ha'Mz' ha'Mv ha'T hvz'
              (hB_adj_S4 b₂ hb2L y₂ hy2B z' hz'I hz'4) hnv2
  have hUsubHU : U ⊆ H_U := fun a ha => (hHU_mem a).mpr (Or.inl ha)
  have hH5_card : 2 ≤ H_U.card := by have := Finset.card_le_card hUsubHU; omega
  have hH5_conn : (G.induce (H_U : Set α)).Connected := by
    obtain ⟨t₀, ht₀T⟩ := hTne
    have ht₀HU : t₀ ∈ H_U := hUsubHU (hTU ht₀T)
    have hz1HU : z₁ ∈ H_U := (hHU_mem z₁).mpr (Or.inr ⟨hz1I, (hS4_spec z₁ hz1S).2⟩)
    have hz2HU : z₂ ∈ H_U := (hHU_mem z₂).mpr (Or.inr ⟨hz2I, (hS4_spec z₂ hz2S).2⟩)
    have hz1_t0 : (G.induce (H_U : Set α)).Reachable ⟨z₁, hz1HU⟩ ⟨t₀, ht₀HU⟩ :=
      SimpleGraph.Adj.reachable (show G.Adj z₁ t₀ from mc_adj_of_mem_M (hMz1.symm ▸ hTsub_er (by simp [D]) ht₀T))
    have hz2_t0 : (G.induce (H_U : Set α)).Reachable ⟨z₂, hz2HU⟩ ⟨t₀, ht₀HU⟩ :=
      SimpleGraph.Adj.reachable (show G.Adj z₂ t₀ from mc_adj_of_mem_M (hMz2.symm ▸ hTsub_er (by simp [D]) ht₀T))
    have hU_reach : ∀ a (ha : a ∈ U), (G.induce (H_U : Set α)).Reachable ⟨a, hUsubHU ha⟩ ⟨t₀, ht₀HU⟩ := by
      intro a ha
      by_cases h1 : a = d₁
      · have hadj : G.Adj a z₂ := (mc_adj_of_mem_M (hMz2.symm ▸ Finset.mem_erase.mpr ⟨h1 ▸ hd12, ha⟩)).symm
        exact (SimpleGraph.Adj.reachable (show (G.induce (H_U : Set α)).Adj ⟨a, hUsubHU ha⟩ ⟨z₂, hz2HU⟩ from hadj)).trans hz2_t0
      · have hadj : G.Adj a z₁ := (mc_adj_of_mem_M (hMz1.symm ▸ Finset.mem_erase.mpr ⟨h1, ha⟩)).symm
        exact (SimpleGraph.Adj.reachable (show (G.induce (H_U : Set α)).Adj ⟨a, hUsubHU ha⟩ ⟨z₁, hz1HU⟩ from hadj)).trans hz1_t0
    refine mc_connected_of_reach G H_U t₀ ht₀HU fun v hv => ?_
    rcases (hHU_mem v).mp hv with hvU | ⟨hvI, hvsub⟩
    · exact hU_reach v hvU
    · obtain ⟨a, haM⟩ := Finset.card_pos.mp (by have := (hMbounds v hvI).1; omega : 0 < (indepNbhd G I v).card)
      have haU : a ∈ U := hvsub haM
      have hadj : G.Adj v a := mc_adj_of_mem_M haM
      exact (SimpleGraph.Adj.reachable (show (G.induce (H_U : Set α)).Adj ⟨v, hv⟩ ⟨a, hUsubHU haU⟩ from
        hadj)).trans (hU_reach a haU)
  exact k3_fan_kill_of_anchored_leaves G h3 hmin I T L hIind hImax hLsub hLdisjT hLne
    hH1_ne hH1_b_nbhd hS1_join_B hH2_isol hH3_cross hH3_alpha hH4_mod hH5_card hH5_conn

/-! ### Section 3: Corollary 2.2 — Case 6 (`m = 4`, `|ℱ₄| = 1`, 1-Fan & 2-Fan, `|I| ≥ 6`) -/

/-- **Case 6 (`m = 4`, `|ℱ₄| = 1`, unified 1-Fan & 2-Fan, `|I| ≥ 6`)**:
Closes BOTH the 1-Fan (`L₂ = ∅, |L₁| ≥ 2`) and 2-Fan (`L₂ ≠ ∅, |L₁| ≥ 1`) regimes simultaneously
via `k3_fan_kill_of_anchored_leaves` on `L_star := L₁`! -/
theorem k3_case6_hasHamiltonianPath
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α)
    (h3 : 3 ≤ vertexConnectivity G)
    (ht5 : largestInducedTreeSize G ≤ 5)
    (hmin : ∀ W : Finset α, W.card < Fintype.card α →
      3 ≤ vertexConnectivity (G.induce (W : Set α)) →
      HasHamiltonianPath (G.induce (W : Set α)))
    (I : Finset α) (hIind : G.IsIndepSet (I : Set α))
    (hImax : ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ I.card)
    (hI6 : 6 ≤ I.card)
    (hF4_eq1 : (((Finset.univ \ I).filter (fun x => (indepNbhd G I x).card = 4)).image (indepNbhd G I)).card = 1) :
    HasHamiltonianPath G := by
  classical
  have hconn : G.Connected := connected_of_one_le_vertexConnectivity (by omega)
  let S₄ : Finset α := (Finset.univ \ I).filter (fun x => (indepNbhd G I x).card = 4)
  have hMbounds : ∀ v : α, v ∉ I → 1 ≤ (indepNbhd G I v).card ∧ (indepNbhd G I v).card ≤ 4 :=
    fun v hv => indepNbhd_card_bounds ht5 hIind hImax hv
  obtain ⟨A, hF4_eq⟩ := Finset.card_eq_one.mp hF4_eq1
  have hA_in : A ∈ S₄.image (indepNbhd G I) := hF4_eq.symm ▸ Finset.mem_singleton_self A
  obtain ⟨z₀, hz₀S, hMz₀⟩ := Finset.mem_image.mp hA_in
  have hz₀I : z₀ ∉ I := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz₀S).1).2
  have hz₀4 : (indepNbhd G I z₀).card = 4 := (Finset.mem_filter.mp hz₀S).2
  have hA4 : A.card = 4 := hMz₀ ▸ hz₀4
  have hAI : A ⊆ I := fun a ha => (mem_indepNbhd.mp (hMz₀.symm ▸ ha)).1
  have hS4_eqA : ∀ z : α, z ∉ I → (indepNbhd G I z).card = 4 → indepNbhd G I z = A := by
    intro z hzI hz4
    have hmem : indepNbhd G I z ∈ S₄.image (indepNbhd G I) :=
      Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzI⟩, hz4⟩, rfl⟩
    rw [hF4_eq, Finset.mem_singleton] at hmem; exact hmem
  let L : Finset α := I \ A
  have hL_ge2 : 2 ≤ L.card := by have := Finset.card_sdiff_add_card_eq_card hAI; dsimp only [L]; omega
  let B3 (b : α) : Finset α := Finset.univ.filter
    (fun y => y ∉ I ∧ (indepNbhd G I y).card = 3 ∧ b ∈ indepNbhd G I y ∧ (indepNbhd G I y).erase b ⊆ A)
  have hA_cov : ∀ a ∈ A, ∃ z : α, z ∉ I ∧ (indepNbhd G I z).card = 4 ∧ a ∈ indepNbhd G I z :=
    fun a ha => ⟨z₀, hz₀I, hz₀4, hMz₀.symm ▸ ha⟩
  have hclass : ∀ v : α, v ∉ I → ¬indepNbhd G I v ⊆ A → ∃ b ∈ L, v ∈ mcS1 G I b ∨ v ∈ B3 b := by
    intro v hvI hv_notA
    obtain ⟨b, hbL, hS1 | hB⟩ := outside_vertex_classification hconn ht5 hIind hImax (m := 4)
      (by omega) (fun w hw => (hMbounds w hw).2)
      ⟨z₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz₀I, hz₀4⟩⟩
      hA_cov (fun z hzI hz4 => (hS4_eqA z hzI hz4).subset) hvI hv_notA
    · exact ⟨b, hbL, Or.inl hS1⟩
    · exact ⟨b, hbL, Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvI, hB⟩)⟩
  -- Every `y ∈ B3 b` (`b ∈ L`) is adjacent to every `z ∈ S₄`!
  have hB3_adj_S4 : ∀ b ∈ L, ∀ y ∈ B3 b, ∀ z : α, z ∉ I → (indepNbhd G I z).card = 4 → G.Adj y z := by
    intro b hbL y hy z hzI hz4
    have ⟨hyI, hy3, hbMy, herA⟩ := (Finset.mem_filter.mp hy).2
    have hMz : indepNbhd G I z = A := hS4_eqA z hzI hz4
    have her2 : ((indepNbhd G I y).erase b).card = 2 := by rw [Finset.card_erase_of_mem hbMy, hy3]
    have hsubMz : (indepNbhd G I y).erase b ⊆ indepNbhd G I z := hMz.symm ▸ herA
    have hbMz : b ∉ indepNbhd G I z := by rw [hMz]; exact (Finset.mem_sdiff.mp hbL).2
    have hdiff2 : (indepNbhd G I z \ (indepNbhd G I y).erase b).card = 2 := by
      have := Finset.card_sdiff_add_card_eq_card hsubMz; omega
    have hsd := mc_symmDiff_insert_sub hsubMz hbMz hdiff2
    rw [Finset.insert_erase hbMy] at hsd
    obtain ⟨t₀, ht₀⟩ := Finset.card_pos.mp (by omega : 0 < ((indepNbhd G I y).erase b).card)
    exact mc_adj_of_symmDiff_three ht5 hIind hyI hzI
      ⟨t₀, Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase ht₀, hsubMz ht₀⟩⟩ (by omega)
  have hS1_no_z0 : ∀ b ∈ L, ∀ u ∈ mcS1 G I b, ¬G.Adj u z₀ := by
    intro b hbL u hu
    obtain ⟨huI, hMu⟩ := mem_mcS1.mp hu
    have hbMz0 : b ∉ indepNbhd G I z₀ := by rw [hMz₀]; exact (Finset.mem_sdiff.mp hbL).2
    have hdisj : Disjoint (indepNbhd G I u) (indepNbhd G I z₀) := by rw [hMu]; simp [hbMz0]
    exact mc_not_adj_of_symmDiff_ge4 ht5 hIind huI hz₀I (by
      rw [Finset.sdiff_eq_self_of_disjoint hdisj, Finset.sdiff_eq_self_of_disjoint hdisj.symm, hMu,
        Finset.card_singleton, hz₀4]; omega)
  have hS1_no_SA : ∀ b ∈ L, ∀ u ∈ mcS1 G I b, ∀ q : α, q ∉ I → indepNbhd G I q ⊆ A → ¬G.Adj u q := by
    intro b hbL u hu q hqI hMqA huq
    obtain ⟨huI, hMu⟩ := mem_mcS1.mp hu
    have hbMq : b ∉ indepNbhd G I q := fun h => (Finset.mem_sdiff.mp hbL).2 (hMqA h)
    have hdisj : Disjoint (indepNbhd G I u) (indepNbhd G I q) := by rw [hMu]; simp [hbMq]
    have hsd := mc_ut2_adj ht5 hIind huI hqI huq.ne huq
    rw [Finset.sdiff_eq_self_of_disjoint hdisj, Finset.sdiff_eq_self_of_disjoint hdisj.symm, hMu,
      Finset.card_singleton] at hsd
    have hMq_sub : indepNbhd G I q ⊆ indepNbhd G I z₀ := hMz₀.symm ▸ hMqA
    have hdiff2 : 2 ≤ (indepNbhd G I z₀ \ indepNbhd G I q).card := by
      have := Finset.card_sdiff_add_card_eq_card hMq_sub; omega
    obtain ⟨a₁, ha1, a₂, ha2, ha12⟩ := exists_two_of_card_ge2 hdiff2
    have hq_ne : (indepNbhd G I q).Nonempty := Finset.card_pos.mp (by have := (hMbounds q hqI).1; omega)
    exact mc_s1_no_q_of_diff2 ht5 hIind (Finset.mem_sdiff.mp hbL).1 hu hqI hz₀I
      (by rw [hMz₀]; exact (Finset.mem_sdiff.mp hbL).2) hMq_sub hq_ne ha1 ha2 ha12
      (hS1_no_z0 b hbL u hu) huq
  have hB3_diff2 : ∀ b ∈ L, ∀ y ∈ B3 b, 2 ≤ (indepNbhd G I z₀ \ indepNbhd G I y).card := by
    intro b hbL y hy
    have ⟨_, hy3, hbMy, herA⟩ := (Finset.mem_filter.mp hy).2
    have hinter : indepNbhd G I z₀ ∩ indepNbhd G I y = (indepNbhd G I y).erase b := by
      ext x; simp only [Finset.mem_inter, Finset.mem_erase, hMz₀]
      constructor
      · rintro ⟨hxA, hxMy⟩
        exact ⟨fun h => (Finset.mem_sdiff.mp hbL).2 (h ▸ hxA), hxMy⟩
      · rintro ⟨hxb, hxMy⟩; exact ⟨herA (Finset.mem_erase.mpr ⟨hxb, hxMy⟩), hxMy⟩
    have h1 := Finset.card_sdiff_add_card_inter (indepNbhd G I z₀) (indepNbhd G I y)
    have her2 : ((indepNbhd G I y).erase b).card = 2 := by rw [Finset.card_erase_of_mem hbMy, hy3]
    rw [hinter, her2, hz₀4] at h1; omega
  have hS1_no_otherB : ∀ b ∈ L, ∀ u ∈ mcS1 G I b, ∀ b' ∈ L, b' ≠ b → ∀ y' ∈ B3 b', ¬G.Adj u y' := by
    intro b hbL u hu b' hb'L hb'b y' hy'
    have ⟨hy'I, _, _, her'A⟩ := (Finset.mem_filter.mp hy').2
    obtain ⟨a₁, ha1, a₂, ha2, ha12⟩ := exists_two_of_card_ge2 (hB3_diff2 b' hb'L y' hy')
    have hbMy' : b ∉ indepNbhd G I y' := fun h =>
      (Finset.mem_sdiff.mp hbL).2 (her'A (Finset.mem_erase.mpr ⟨hb'b.symm, h⟩))
    exact mc_s1_no_other_B ht5 hIind (Finset.mem_sdiff.mp hbL).1 hu hy'I hz₀I
      (by rw [hMz₀]; exact (Finset.mem_sdiff.mp hbL).2) hbMy'
      (hB3_adj_S4 b' hb'L y' hy' z₀ hz₀I hz₀4) (hS1_no_z0 b hbL u hu) ha1 ha2 ha12
  have hS1_join_B3 : ∀ b ∈ L, ∀ u ∈ mcS1 G I b, ∀ y ∈ B3 b, G.Adj u y := by
    intro b hbL u hu y hy
    have ⟨hyI, hy3, hbMy, _⟩ := (Finset.mem_filter.mp hy).2
    obtain ⟨a₁, ha1, a₂, ha2, ha12⟩ := exists_two_of_card_ge2 (hB3_diff2 b hbL y hy)
    exact mc_s1_adj_same_B ht5 hIind (Finset.mem_sdiff.mp hbL).1 hu hyI hz₀I
      (by rw [hMz₀]; exact (Finset.mem_sdiff.mp hbL).2) hbMy (by omega)
      (hB3_adj_S4 b hbL y hy z₀ hz₀I hz₀4) (hS1_no_z0 b hbL u hu) ha1 ha2 ha12
  have hS1_no_S1_if_B : ∀ b ∈ L, ∀ b' ∈ L, b ≠ b' → (B3 b').Nonempty →
      ∀ u ∈ mcS1 G I b, ∀ u' ∈ mcS1 G I b', ¬G.Adj u u' := by
    intro b hbL b' hb'L hbb' ⟨y', hy'⟩ u hu u' hu'
    have ⟨hy'I, _, _, her'A⟩ := (Finset.mem_filter.mp hy').2
    obtain ⟨a₁, ha1, _, _, _⟩ := exists_two_of_card_ge2 (hB3_diff2 b' hb'L y' hy')
    have hbMy' : b ∉ indepNbhd G I y' := fun h =>
      (Finset.mem_sdiff.mp hbL).2 (her'A (Finset.mem_erase.mpr ⟨hbb', h⟩))
    exact mc_s1_no_S1_via_P6 ht5 hIind (Finset.mem_sdiff.mp hbL).1 hbb' hu hu' hy'I hz₀I
      (by rw [hMz₀]; exact (Finset.mem_sdiff.mp hbL).2)
      (by rw [hMz₀]; exact (Finset.mem_sdiff.mp hb'L).2)
      hbMy' ha1 (hS1_join_B3 b' hb'L u' hu' y' hy')
      (hB3_adj_S4 b' hb'L y' hy' z₀ hz₀I hz₀4)
      (hS1_no_otherB b hbL u hu b' hb'L hbb'.symm y' hy')
      (hS1_no_z0 b hbL u hu) (hS1_no_z0 b' hb'L u' hu')
  have hB3_spec : ∀ b ∈ L, ∀ y ∈ B3 b, y ∉ I ∧ b ∈ indepNbhd G I y ∧ (indepNbhd G I y).erase b ⊆ A :=
    fun _ _ _ hy => let h := (Finset.mem_filter.mp hy).2; ⟨h.1, h.2.2.1, h.2.2.2⟩
  rcases mc_no_pure_S1_of_isol G h3 ht5 hmin hIind hImax (by omega) hAI
      (Finset.card_pos.mp (by omega : 0 < A.card)) B3 hclass hB3_spec
      hS1_no_SA hS1_no_otherB hS1_no_S1_if_B with hham | ⟨hB3_ne, hS1_isol⟩
  · exact hham
  -- Anchor Pairing Dichotomy (uses `|L| ≥ 2`): for any `b₁ ≠ b₂ ∈ L`, `y₁ ∈ B3 b₁`, `y₂ ∈ B3 b₂`,
  -- `T₁ := (M y₁).erase b₁` and `T₂ := (M y₂).erase b₂` satisfy `T₁ = T₂ ∨ T₂ = A \ T₁`!
  have hpair_dich : ∀ b₁ ∈ L, ∀ b₂ ∈ L, b₁ ≠ b₂ → ∀ y₁ ∈ B3 b₁, ∀ y₂ ∈ B3 b₂,
      (indepNbhd G I y₁).erase b₁ = (indepNbhd G I y₂).erase b₂ ∨
      (indepNbhd G I y₂).erase b₂ = A \ (indepNbhd G I y₁).erase b₁ := by
    intro b₁ hb1L b₂ hb2L hb12 y₁ hy1 y₂ hy2
    have ⟨hy1I, hy13, hb1M1, her1A⟩ := (Finset.mem_filter.mp hy1).2
    have ⟨hy2I, hy23, hb2M2, her2A⟩ := (Finset.mem_filter.mp hy2).2
    let T₁ := (indepNbhd G I y₁).erase b₁
    let T₂ := (indepNbhd G I y₂).erase b₂
    have hT1c : T₁.card = 2 := by rw [Finset.card_erase_of_mem hb1M1, hy13]
    have hT2c : T₂.card = 2 := by rw [Finset.card_erase_of_mem hb2M2, hy23]
    have hinter_eq : indepNbhd G I y₁ ∩ indepNbhd G I y₂ = T₁ ∩ T₂ := by
      ext x; simp only [Finset.mem_inter, T₁, T₂, Finset.mem_erase]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨⟨fun h => ?_, h1⟩, ⟨fun h => ?_, h2⟩⟩
        · subst x; exact (Finset.mem_sdiff.mp hb1L).2 (her2A (Finset.mem_erase.mpr ⟨hb12, h2⟩))
        · subst x; exact (Finset.mem_sdiff.mp hb2L).2 (her1A (Finset.mem_erase.mpr ⟨hb12.symm, h1⟩))
      · rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩; exact ⟨h1, h2⟩
    by_cases hne : (T₁ ∩ T₂).Nonempty
    · have hsd := mc_symmDiff_le3_of_inter ht5 hIind hy1I hy2I (hinter_eq.symm ▸ hne)
      have h1 := Finset.card_sdiff_add_card_inter (indepNbhd G I y₁) (indepNbhd G I y₂)
      have h2 : (indepNbhd G I y₂ \ indepNbhd G I y₁).card + (indepNbhd G I y₁ ∩ indepNbhd G I y₂).card =
          (indepNbhd G I y₂).card := by rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter _ _
      rw [hinter_eq] at h1 h2
      have hge2 : 2 ≤ (T₁ ∩ T₂).card := by omega
      have h1eq : T₁ ∩ T₂ = T₁ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have h2eq : T₁ ∩ T₂ = T₂ := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact Or.inl (h1eq.symm.trans h2eq)
    · right
      have hdisj : Disjoint T₁ T₂ := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
      have hsub : T₂ ⊆ A \ T₁ := fun x hx =>
        Finset.mem_sdiff.mpr ⟨her2A hx, fun h1 => Finset.disjoint_left.mp hdisj h1 hx⟩
      have hAc : (A \ T₁).card = 2 := by have := Finset.card_sdiff_add_card_eq_card her1A; dsimp only [T₁] at *; omega
      exact Finset.eq_of_subset_of_card_le hsub (by dsimp only [T₁, T₂] at *; omega)
  -- Fix a reference leaf `b₀ ∈ L` and `y₀ ∈ B3 b₀` with anchor `T₁ := (M y₀).erase b₀` and `T₂ := A \ T₁`!
  obtain ⟨b₀, hb₀L⟩ := Finset.card_pos.mp (by omega : 0 < L.card)
  obtain ⟨y₀, hy₀⟩ := hB3_ne b₀ hb₀L
  let T₁ : Finset α := (indepNbhd G I y₀).erase b₀
  let T₂ : Finset α := A \ T₁
  have hT1subA : T₁ ⊆ A := (Finset.mem_filter.mp hy₀).2.2.2.2
  have hT1c : T₁.card = 2 := by
    have h := (Finset.mem_filter.mp hy₀).2
    rw [Finset.card_erase_of_mem h.2.2.1, h.2.1]
  have hT2c : T₂.card = 2 := by have := Finset.card_sdiff_add_card_eq_card hT1subA; dsimp only [T₂]; omega
  have hT1ne : T₁.Nonempty := Finset.card_pos.mp (by omega)
  have hT2ne : T₂.Nonempty := Finset.card_pos.mp (by omega)
  -- Every `b ∈ L` and `y ∈ B3 b` has `(M y).erase b = T₁ ∨ (M y).erase b = T₂`!
  have hall_T1_or_T2 : ∀ b ∈ L, ∀ y ∈ B3 b,
      (indepNbhd G I y).erase b = T₁ ∨ (indepNbhd G I y).erase b = T₂ := by
    intro b hbL y hy
    by_cases hbb0 : b = b₀
    · subst b
      -- Pick another leaf `b₁ ∈ L \ {b₀}` (exists since `|L| ≥ 2`) and `y₁ ∈ B3 b₁`!
      obtain ⟨b₁, hb1L, hb10⟩ := Finset.exists_mem_ne (by omega : 1 < L.card) b₀
      obtain ⟨y₁, hy1⟩ := hB3_ne b₁ hb1L
      have h1 := hpair_dich b₀ hb₀L b₁ hb1L hb10.symm y₀ hy₀ y₁ hy1
      have h2 := hpair_dich b₁ hb1L b₀ hb₀L hb10 y₁ hy1 y hy
      rcases h1 with hT1y1 | hT2y1
      · rcases h2 with heq | hcompl
        · exact Or.inl (heq.symm.trans hT1y1.symm)
        · exact Or.inr (hcompl.trans (by rw [← hT1y1]))
      · rcases h2 with heq | hcompl
        · exact Or.inr (heq.symm.trans hT2y1)
        · left; rw [hcompl, hT2y1]
          ext x; simp only [Finset.mem_sdiff]
          constructor
          · rintro ⟨hxA, hnot⟩; by_contra h; exact hnot ⟨hxA, h⟩
          · intro hx1; exact ⟨hT1subA hx1, fun ⟨_, h⟩ => h hx1⟩
    · rcases hpair_dich b₀ hb₀L b hbL (Ne.symm hbb0) y₀ hy₀ y hy with h | h
      · exact Or.inl h.symm
      · exact Or.inr h
  -- Moreover NO leaf `b ∈ L` can simultaneously have BOTH a `T₁`-vertex and a `T₂`-vertex (`|∆| = 4`, shared `b`)!
  have hno_both_T : ∀ b ∈ L, ∀ y₁ ∈ B3 b, ∀ y₂ ∈ B3 b,
      (indepNbhd G I y₁).erase b = T₁ → (indepNbhd G I y₂).erase b = T₂ → False := by
    intro b hbL y₁ hy1 y₂ hy2 h1 h2
    have ⟨hy1I, hy13, hbM1, _⟩ := (Finset.mem_filter.mp hy1).2
    have ⟨hy2I, hy23, hbM2, _⟩ := (Finset.mem_filter.mp hy2).2
    have hinter : indepNbhd G I y₁ ∩ indepNbhd G I y₂ = {b} := by
      ext x; simp only [Finset.mem_inter, Finset.mem_singleton]
      constructor
      · rintro ⟨hx1, hx2⟩
        by_contra hxb
        have hxT1 : x ∈ T₁ := h1 ▸ Finset.mem_erase.mpr ⟨hxb, hx1⟩
        have hxT2 : x ∈ T₂ := h2 ▸ Finset.mem_erase.mpr ⟨hxb, hx2⟩
        exact (Finset.mem_sdiff.mp hxT2).2 hxT1
      · rintro rfl; exact ⟨hbM1, hbM2⟩
    have hsd := mc_symmDiff_le3_of_inter ht5 hIind hy1I hy2I ⟨b, hinter.symm ▸ Finset.mem_singleton_self b⟩
    have ha := Finset.card_sdiff_add_card_inter (indepNbhd G I y₁) (indepNbhd G I y₂)
    have hb : (indepNbhd G I y₂ \ indepNbhd G I y₁).card + (indepNbhd G I y₁ ∩ indepNbhd G I y₂).card =
        (indepNbhd G I y₂).card := by rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter _ _
    rw [hinter, Finset.card_singleton, hy13] at ha
    rw [hinter, Finset.card_singleton, hy23] at hb
    omega
  -- Partition `L = L₁ ⊔ L₂` where `L₁ := {b ∈ L | (mcB G I T₁ b).Nonempty}` (`b₀ ∈ L₁`!)!
  let L₁ : Finset α := L.filter (fun b => (mcB G I T₁ b).Nonempty)
  let L₂ : Finset α := L \ L₁
  have hB3_eq_mcB1 : ∀ b ∈ L₁, B3 b = mcB G I T₁ b := by
    intro b hbL1
    have hbL := (Finset.mem_filter.mp hbL1).1
    obtain ⟨y₁, hy1B⟩ := (Finset.mem_filter.mp hbL1).2
    have hy1_B3 : y₁ ∈ B3 b := by
      obtain ⟨hy1I, hMy1⟩ := mem_mcB.mp hy1B
      have hbT1 : b ∉ T₁ := fun h => (Finset.mem_sdiff.mp hbL).2 (hT1subA h)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy1I, ?_, hMy1 ▸ Finset.mem_insert_self b T₁, ?_⟩
      · rw [hMy1, Finset.card_insert_of_notMem hbT1, hT1c]
      · rw [hMy1, Finset.erase_insert hbT1]; exact hT1subA
    ext y; constructor
    · intro hy
      have ⟨hyI, _, hbMy, _⟩ := (Finset.mem_filter.mp hy).2
      rcases hall_T1_or_T2 b hbL y hy with h1 | h2
      · exact mem_mcB.mpr ⟨hyI, by rw [← h1, Finset.insert_erase hbMy]⟩
      · have h1_eq : (indepNbhd G I y₁).erase b = T₁ := by
          rw [(mem_mcB.mp hy1B).2, Finset.erase_insert (fun h => (Finset.mem_sdiff.mp hbL).2 (hT1subA h))]
        exact (hno_both_T b hbL y₁ hy1_B3 y hy h1_eq h2).elim
    · intro hy
      obtain ⟨hyI, hMy⟩ := mem_mcB.mp hy
      have hbT1 : b ∉ T₁ := fun h => (Finset.mem_sdiff.mp hbL).2 (hT1subA h)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyI, ?_, hMy ▸ Finset.mem_insert_self b T₁, ?_⟩
      · rw [hMy, Finset.card_insert_of_notMem hbT1, hT1c]
      · rw [hMy, Finset.erase_insert hbT1]; exact hT1subA
  have hB3_eq_mcB2 : ∀ b ∈ L₂, B3 b = mcB G I T₂ b := by
    intro b hbL2
    have hbL := (Finset.mem_sdiff.mp hbL2).1
    have hb_not1 : ¬(mcB G I T₁ b).Nonempty := fun h => (Finset.mem_sdiff.mp hbL2).2 (Finset.mem_filter.mpr ⟨hbL, h⟩)
    ext y; constructor
    · intro hy
      have ⟨hyI, _, hbMy, _⟩ := (Finset.mem_filter.mp hy).2
      rcases hall_T1_or_T2 b hbL y hy with h1 | h2
      · exact (hb_not1 ⟨y, mem_mcB.mpr ⟨hyI, by rw [← h1, Finset.insert_erase hbMy]⟩⟩).elim
      · exact mem_mcB.mpr ⟨hyI, by rw [← h2, Finset.insert_erase hbMy]⟩
    · intro hy
      obtain ⟨hyI, hMy⟩ := mem_mcB.mp hy
      have hbT2 : b ∉ T₂ := fun h => (Finset.mem_sdiff.mp hbL).2 (Finset.mem_sdiff.mp h).1
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyI, ?_, hMy ▸ Finset.mem_insert_self b T₂, ?_⟩
      · rw [hMy, Finset.card_insert_of_notMem hbT2, hT2c]
      · rw [hMy, Finset.erase_insert hbT2]; exact Finset.sdiff_subset
  have hb₀L1 : b₀ ∈ L₁ := Finset.mem_filter.mpr ⟨hb₀L, y₀, mem_mcB.mpr
    ⟨(Finset.mem_filter.mp hy₀).2.1, (Finset.insert_erase (Finset.mem_filter.mp hy₀).2.2.2.1).symm⟩⟩
  have hL1sub : L₁ ⊆ I := (Finset.filter_subset _ L).trans Finset.sdiff_subset
  have hL1disj : Disjoint L₁ T₁ := Finset.disjoint_left.mpr fun b hb1 hbT =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb1).1).2 (hT1subA hbT)
  -- Pick `a₂ ≠ a₃ ∈ T₂ = M z₀ \ T₁`!
  obtain ⟨a₂, ha2T2, a₃, ha3T2, ha23⟩ := exists_two_of_card_ge2 (by omega : 2 ≤ T₂.card)
  have ha2Mz0 : a₂ ∈ indepNbhd G I z₀ := hMz₀.symm ▸ (Finset.mem_sdiff.mp ha2T2).1
  have ha3Mz0 : a₃ ∈ indepNbhd G I z₀ := hMz₀.symm ▸ (Finset.mem_sdiff.mp ha3T2).1
  have ha2notT1 : a₂ ∉ T₁ := (Finset.mem_sdiff.mp ha2T2).2
  have ha3notT1 : a₃ ∉ T₁ := (Finset.mem_sdiff.mp ha3T2).2
  have hH1_ne : ∀ b ∈ L₁, (mcB G I T₁ b).Nonempty := fun b hb => (Finset.mem_filter.mp hb).2
  have hH1_b_nbhd : ∀ b ∈ L₁, ∀ w : α, G.Adj b w → w ∈ mcB G I T₁ b ∨ w ∈ mcS1 G I b := by
    intro b hbL1 w hbw
    have hbL := (Finset.mem_filter.mp hbL1).1
    have hbI := (Finset.mem_sdiff.mp hbL).1
    have hbA := (Finset.mem_sdiff.mp hbL).2
    have hwI : w ∉ I := fun h => hIind hbI h hbw.ne hbw
    have hbMw : b ∈ indepNbhd G I w := mem_indepNbhd.mpr ⟨hbI, hbw.symm⟩
    obtain ⟨b', hb'L, hwS | hwB⟩ := hclass w hwI (fun h => hbA (h hbMw))
    · have hbb' : b = b' := by simpa [(mem_mcS1.mp hwS).2] using hbMw
      exact Or.inr (hbb' ▸ hwS)
    · have hbb' : b = b' := by
        by_contra hne
        exact hbA ((Finset.mem_filter.mp hwB).2.2.2.2 (Finset.mem_erase.mpr ⟨hne, hbMw⟩))
      rw [← hbb', hB3_eq_mcB1 b hbL1] at hwB
      exact Or.inl hwB
  have hH2_join : ∀ b ∈ L₁, ∀ u ∈ mcS1 G I b, ∀ y ∈ mcB G I T₁ b, G.Adj u y := fun b hbL1 u hu y hy =>
    hS1_join_B3 b (Finset.mem_filter.mp hbL1).1 u hu y (hB3_eq_mcB1 b hbL1 ▸ hy)
  have hH2_isol : ∀ b ∈ L₁, ∀ u ∈ mcS1 G I b, ∀ w : α, G.Adj u w →
      w ∈ mcB G I T₁ b ∨ w ∈ insert b (mcS1 G I b) := fun b hbL1 u hu w huw => by
    rw [← hB3_eq_mcB1 b hbL1]; exact hS1_isol b (Finset.mem_filter.mp hbL1).1 u hu w huw
  have hH3_cross : ∀ b₁ ∈ L₁, ∀ b₂ ∈ L₁, b₁ ≠ b₂ →
      ∀ y₁ ∈ mcB G I T₁ b₁, ∀ y₂ ∈ mcB G I T₁ b₂, G.Adj y₁ y₂ := by
    intro b₁ hb1L1 b₂ hb2L1 hb12 y₁ hy1 y₂ hy2
    have hb1L := (Finset.mem_filter.mp hb1L1).1
    have hb2L := (Finset.mem_filter.mp hb2L1).1
    exact mc_cross_B_adj ht5 hIind (Finset.mem_sdiff.mp hb1L).1 (Finset.mem_sdiff.mp hb2L).1 hb12
      (fun h => (Finset.mem_sdiff.mp hb1L).2 (hT1subA h)) (fun h => (Finset.mem_sdiff.mp hb2L).2 (hT1subA h))
      hy1 hy2 hz₀I
      (by rw [hMz₀]; exact (Finset.mem_sdiff.mp hb1L).2)
      (by rw [hMz₀]; exact (Finset.mem_sdiff.mp hb2L).2)
      ha2Mz0 ha2notT1
      (hB3_adj_S4 b₁ hb1L y₁ (hB3_eq_mcB1 b₁ hb1L1 ▸ hy1) z₀ hz₀I hz₀4)
      (hB3_adj_S4 b₂ hb2L y₂ (hB3_eq_mcB1 b₂ hb2L1 ▸ hy2) z₀ hz₀I hz₀4)
  have hH3_alpha : ∀ b ∈ L₁, ∀ J : Finset α, J ⊆ mcB G I T₁ b →
      G.IsIndepSet (J : Set α) → J.card ≤ 2 := by
    intro b hbL1 J hJB hJind
    have hbL := (Finset.mem_filter.mp hbL1).1
    exact mc_alpha_B_le2 ht5 hIind (by rw [hMz₀]; exact (Finset.mem_sdiff.mp hbL).2)
      ha2Mz0 ha3Mz0 ha2notT1 ha3notT1 ha23
      (fun y hy => (hB3_adj_S4 b hbL y (hB3_eq_mcB1 b hbL1 ▸ hy) z₀ hz₀I hz₀4).symm) hJB hJind
  let F_all : Finset α := L₁.biUnion (fun b => mcB G I T₁ b ∪ insert b (mcS1 G I b))
  let H_A : Finset α := Finset.univ \ F_all
  have hHA_mem : ∀ v : α, v ∈ H_A ↔
      v ∈ A ∨ (v ∉ I ∧ indepNbhd G I v ⊆ A) ∨
      ∃ b ∈ L₂, v = b ∨ v ∈ mcS1 G I b ∨ v ∈ mcB G I T₂ b := by
    intro v
    simp only [H_A, Finset.mem_sdiff, Finset.mem_univ, true_and, F_all, Finset.mem_biUnion,
      Finset.mem_union, Finset.mem_insert]
    constructor
    · intro hnot
      by_cases hvI : v ∈ I
      · by_cases hvA : v ∈ A
        · exact Or.inl hvA
        · have hvL : v ∈ L := Finset.mem_sdiff.mpr ⟨hvI, hvA⟩
          have hvL2 : v ∈ L₂ := Finset.mem_sdiff.mpr ⟨hvL, fun hvL1 => hnot ⟨v, hvL1, Or.inr (Or.inl rfl)⟩⟩
          exact Or.inr (Or.inr ⟨v, hvL2, Or.inl rfl⟩)
      · by_cases hvA : indepNbhd G I v ⊆ A
        · exact Or.inr (Or.inl ⟨hvI, hvA⟩)
        · obtain ⟨b, hbL, hS | hB⟩ := hclass v hvI hvA
          · by_cases hbL1 : b ∈ L₁
            · exact (hnot ⟨b, hbL1, Or.inr (Or.inr hS)⟩).elim
            · exact Or.inr (Or.inr ⟨b, Finset.mem_sdiff.mpr ⟨hbL, hbL1⟩, Or.inr (Or.inl hS)⟩)
          · by_cases hbL1 : b ∈ L₁
            · rw [hB3_eq_mcB1 b hbL1] at hB
              exact (hnot ⟨b, hbL1, Or.inl hB⟩).elim
            · have hbL2 : b ∈ L₂ := Finset.mem_sdiff.mpr ⟨hbL, hbL1⟩
              rw [hB3_eq_mcB2 b hbL2] at hB
              exact Or.inr (Or.inr ⟨b, hbL2, Or.inr (Or.inr hB)⟩)
    · rintro (hvA | ⟨hvI, hvA⟩ | ⟨b₂, hb2L2, rfl | hvS2 | hvB2⟩) ⟨b₁, hb1L1, hB1 | hvb1 | hS1⟩
      · exact (mem_mcB.mp hB1).1 (hAI hvA)
      · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb1L1).1).2 (hvb1 ▸ hvA)
      · exact (mem_mcS1.mp hS1).1 (hAI hvA)
      · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb1L1).1).2
          (hvA ((mem_mcB.mp hB1).2 ▸ Finset.mem_insert_self b₁ T₁))
      · exact hvI (hvb1 ▸ hL1sub hb1L1)
      · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb1L1).1).2
          (hvA ((mem_mcS1.mp hS1).2 ▸ Finset.mem_singleton_self b₁))
      · exact (mem_mcB.mp hB1).1 (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hb2L2).1).1
      · exact (Finset.mem_sdiff.mp hb2L2).2 (hvb1 ▸ hb1L1)
      · exact (mem_mcS1.mp hS1).1 (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hb2L2).1).1
      · have hne : b₁ ≠ b₂ := fun h => (Finset.mem_sdiff.mp hb2L2).2 (h ▸ hb1L1)
        have : b₁ ∈ indepNbhd G I v := (mem_mcB.mp hB1).2 ▸ Finset.mem_insert_self b₁ T₁
        rw [(mem_mcS1.mp hvS2).2, Finset.mem_singleton] at this; exact hne this
      · exact (mem_mcS1.mp hvS2).1 (hvb1 ▸ hL1sub hb1L1)
      · have hne : b₁ ≠ b₂ := fun h => (Finset.mem_sdiff.mp hb2L2).2 (h ▸ hb1L1)
        have : b₁ ∈ indepNbhd G I v := (mem_mcS1.mp hS1).2 ▸ Finset.mem_singleton_self b₁
        rw [(mem_mcS1.mp hvS2).2, Finset.mem_singleton] at this; exact hne this
      · have hne : b₁ ≠ b₂ := fun h => (Finset.mem_sdiff.mp hb2L2).2 (h ▸ hb1L1)
        have : b₁ ∈ indepNbhd G I v := (mem_mcB.mp hB1).2 ▸ Finset.mem_insert_self b₁ T₁
        rw [(mem_mcB.mp hvB2).2, Finset.mem_insert] at this
        rcases this with h | h
        · exact hne h
        · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb1L1).1).2 (Finset.mem_sdiff.mp h).1
      · exact (mem_mcB.mp hvB2).1 (hvb1 ▸ hL1sub hb1L1)
      · have hne : b₁ ≠ b₂ := fun h => (Finset.mem_sdiff.mp hb2L2).2 (h ▸ hb1L1)
        have : b₁ ∈ indepNbhd G I v := (mem_mcS1.mp hS1).2 ▸ Finset.mem_singleton_self b₁
        rw [(mem_mcB.mp hvB2).2, Finset.mem_insert] at this
        rcases this with h | h
        · exact hne h
        · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb1L1).1).2 (Finset.mem_sdiff.mp h).1
  have hH4_mod : ∀ v ∈ H_A,
      (∀ y ∈ L₁.biUnion (mcB G I T₁), G.Adj v y) ∨ (∀ y ∈ L₁.biUnion (mcB G I T₁), ¬G.Adj v y) := by
    intro v hvHA
    rcases (hHA_mem v).mp hvHA with hvA | ⟨hvI, hvA⟩ | ⟨b₂, hb2L2, hvb2 | hvS2 | hvB2⟩
    · by_cases hvT1 : v ∈ T₁
      · left; intro y hy
        obtain ⟨b, _, hyB⟩ := Finset.mem_biUnion.mp hy
        exact (mc_adj_of_mem_M ((mem_mcB.mp hyB).2 ▸ Finset.mem_insert_of_mem hvT1)).symm
      · right; intro y hy hvy
        obtain ⟨b, hb1L1, hyB⟩ := Finset.mem_biUnion.mp hy
        have hmem : v ∈ indepNbhd G I y := mem_indepNbhd.mpr ⟨hAI hvA, hvy.symm⟩
        rw [(mem_mcB.mp hyB).2, Finset.mem_insert] at hmem
        rcases hmem with hvb | hvT1'
        · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb1L1).1).2 (hvb ▸ hvA)
        · exact hvT1 hvT1'
    · by_cases hall : ∀ y ∈ L₁.biUnion (mcB G I T₁), G.Adj v y
      · exact Or.inl hall
      · by_cases hnone : ∀ y ∈ L₁.biUnion (mcB G I T₁), ¬G.Adj v y
        · exact Or.inr hnone
        · exfalso
          push Not at hall hnone
          obtain ⟨y₂, hy2F, hnv2⟩ := hall
          obtain ⟨y₁, hy1F, hv1⟩ := hnone
          obtain ⟨b₁, hb1L1, hy1B⟩ := Finset.mem_biUnion.mp hy1F
          obtain ⟨b₂, hb2L1, hy2B⟩ := Finset.mem_biUnion.mp hy2F
          have hb1L := (Finset.mem_filter.mp hb1L1).1
          have hb2L := (Finset.mem_filter.mp hb2L1).1
          have hv_le3 : (indepNbhd G I v).card ≤ 3 := by
            have h4 := (hMbounds v hvI).2
            by_contra hgt
            exact hnv2 (hB3_adj_S4 b₂ hb2L y₂ (hB3_eq_mcB1 b₂ hb2L1 ▸ hy2B) v hvI (by omega)).symm
          have hb1Mv : b₁ ∉ indepNbhd G I v := fun h => (Finset.mem_sdiff.mp hb1L).2 (hvA h)
          have hb2Mv : b₂ ∉ indepNbhd G I v := fun h => (Finset.mem_sdiff.mp hb2L).2 (hvA h)
          rcases mc_split_forces_insert_T ht5 hIind hT1c
              (fun h => (Finset.mem_sdiff.mp hb1L).2 (hT1subA h))
              (fun h => (Finset.mem_sdiff.mp hb2L).2 (hT1subA h))
              hy1B hy2B hvI hv_le3 hb1Mv hb2Mv hv1 hnv2 with hMvT1 | ⟨a, ha_sdiff, hMv_eq⟩
          · exact mc_no_split_of_Mq_sub_T ht5 hIind
              (Finset.mem_sdiff.mp hb1L).1 (Finset.mem_sdiff.mp hb2L).1
              (fun h => (Finset.mem_sdiff.mp hb1L).2 (hT1subA h))
              (fun h => (Finset.mem_sdiff.mp hb2L).2 (hT1subA h))
              hy1B hy2B hvI hMvT1 hz₀I
              (by rw [hMz₀]; exact (Finset.mem_sdiff.mp hb1L).2)
              (by rw [hMz₀]; exact (Finset.mem_sdiff.mp hb2L).2)
              ha2Mz0 ha3Mz0 ha2notT1 ha3notT1 ha23
              (hB3_adj_S4 b₁ hb1L y₁ (hB3_eq_mcB1 b₁ hb1L1 ▸ hy1B) z₀ hz₀I hz₀4)
              (hB3_adj_S4 b₂ hb2L y₂ (hB3_eq_mcB1 b₂ hb2L1 ▸ hy2B) z₀ hz₀I hz₀4) hv1 hnv2
          · have haMv := (Finset.mem_sdiff.mp ha_sdiff).1
            have haT1 := (Finset.mem_sdiff.mp ha_sdiff).2
            have haT2 : a ∈ T₂ := Finset.mem_sdiff.mpr ⟨hvA haMv, haT1⟩
            by_cases hL2ne : L₂.Nonempty
            · -- 2-Fan: pick `b' ∈ L₂` and `w ∈ mcB G I T₂ b'`; `|M v ∆ M w| = 4` with `a ∈ M v ∩ M w`!
              obtain ⟨b', hb'L2⟩ := hL2ne
              have hb'L := (Finset.mem_sdiff.mp hb'L2).1
              obtain ⟨w, hwB3⟩ := hB3_ne b' hb'L
              have hwB2 : w ∈ mcB G I T₂ b' := hB3_eq_mcB2 b' hb'L2 ▸ hwB3
              obtain ⟨hwI, hMw⟩ := mem_mcB.mp hwB2
              have haMw : a ∈ indepNbhd G I w := hMw.symm ▸ Finset.mem_insert_of_mem haT2
              have hinter : indepNbhd G I v ∩ indepNbhd G I w = {a} := by
                ext x; simp only [Finset.mem_inter, hMv_eq, hMw, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨rfl | hxT1, rfl | hxT2⟩
                  · exact ((Finset.mem_sdiff.mp hb'L).2 (hvA haMv)).elim
                  · rfl
                  · exact ((Finset.mem_sdiff.mp hb'L).2 (hT1subA hxT1)).elim
                  · exact ((Finset.mem_sdiff.mp hxT2).2 hxT1).elim
                · rintro rfl; exact ⟨Or.inl rfl, Or.inr haT2⟩
              have hv3 : (indepNbhd G I v).card = 3 := by rw [hMv_eq, Finset.card_insert_of_notMem haT1, hT1c]
              have hw3 : (indepNbhd G I w).card = 3 := by
                rw [hMw, Finset.card_insert_of_notMem (fun h => (Finset.mem_sdiff.mp hb'L).2 (Finset.mem_sdiff.mp h).1), hT2c]
              have hsd := mc_symmDiff_le3_of_inter ht5 hIind hvI hwI ⟨a, hinter.symm ▸ Finset.mem_singleton_self a⟩
              have h1 := Finset.card_sdiff_add_card_inter (indepNbhd G I v) (indepNbhd G I w)
              have h2 : (indepNbhd G I w \ indepNbhd G I v).card + (indepNbhd G I v ∩ indepNbhd G I w).card =
                  (indepNbhd G I w).card := by rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter _ _
              rw [hinter, Finset.card_singleton, hv3] at h1
              rw [hinter, Finset.card_singleton, hw3] at h2; omega
            · -- 1-Fan (`L₂ = ∅`, so `L₁ = L`, `2 ≤ L₁.card`): kill by `mc_no_split_distinct_leaves`!
              have hL1eq : L₁ = L := by
                apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ L)
                have h2e : L₂ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hL2ne
                have hsum := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun b => (mcB G I T₁ b).Nonempty) L)
                change L₂.card + L₁.card = L.card at hsum
                rw [h2e, Finset.card_empty] at hsum; change L.card ≤ L₁.card; omega
              have hkill_ne : ∀ {p₁ p₂ : α} (hp1 : p₁ ∈ L₁) (hp2 : p₂ ∈ L₁), p₁ ≠ p₂ →
                  ∀ {w₁ w₂ : α}, w₁ ∈ mcB G I T₁ p₁ → w₂ ∈ mcB G I T₁ p₂ →
                  G.Adj v w₁ → ¬G.Adj v w₂ → False := fun {p₁ p₂} hp1 hp2 hp12 {w₁ w₂} hw1 hw2 hvw1 hnvw2 => by
                have hp1L := (Finset.mem_filter.mp hp1).1
                have hp2L := (Finset.mem_filter.mp hp2).1
                exact mc_no_split_distinct_leaves ht5 hIind
                  (Finset.mem_sdiff.mp hp1L).1 (Finset.mem_sdiff.mp hp2L).1 hp12
                  (fun h => (Finset.mem_sdiff.mp hp1L).2 (hT1subA h))
                  (fun h => (Finset.mem_sdiff.mp hp2L).2 (hT1subA h))
                  hw1 hw2 hvI
                  (fun h => (Finset.mem_sdiff.mp hp1L).2 (hvA h))
                  (fun h => (Finset.mem_sdiff.mp hp2L).2 (hvA h))
                  haMv haT1 (hH3_cross p₁ hp1 p₂ hp2 hp12 w₁ hw1 w₂ hw2) hvw1 hnvw2
              by_cases hb12 : b₁ = b₂
              · obtain ⟨b₃, hb3L1, hb31⟩ := Finset.exists_mem_ne (by rw [hL1eq]; omega : 1 < L₁.card) b₁
                obtain ⟨y₃, hy3B⟩ := hH1_ne b₃ hb3L1
                by_cases hv3 : G.Adj v y₃
                · exact hkill_ne hb3L1 hb2L1 (hb12 ▸ hb31) hy3B hy2B hv3 hnv2
                · exact hkill_ne hb1L1 hb3L1 hb31.symm hy1B hy3B hv1 hv3
              · exact hkill_ne hb1L1 hb2L1 hb12 hy1B hy2B hv1 hnv2
    · -- `v = b₂ ∈ L₂`: zero edges to `F`!
      subst v
      right; intro y hy hvy
      obtain ⟨b₁, hb1L1, hyB1⟩ := Finset.mem_biUnion.mp hy
      have hb2L := (Finset.mem_sdiff.mp hb2L2).1
      have hne : b₁ ≠ b₂ := fun h => (Finset.mem_sdiff.mp hb2L2).2 (h ▸ hb1L1)
      have hmem : b₂ ∈ indepNbhd G I y := mem_indepNbhd.mpr ⟨(Finset.mem_sdiff.mp hb2L).1, hvy.symm⟩
      rw [(mem_mcB.mp hyB1).2, Finset.mem_insert] at hmem
      rcases hmem with h | h
      · exact hne h.symm
      · exact (Finset.mem_sdiff.mp hb2L).2 (hT1subA h)
    · -- `v ∈ S₁(b₂)` (`b₂ ∈ L₂`): zero edges to `F` by `hS1_no_otherB`!
      right; intro y hy hvy
      obtain ⟨b₁, hb1L1, hyB1⟩ := Finset.mem_biUnion.mp hy
      have hne : b₁ ≠ b₂ := fun h => (Finset.mem_sdiff.mp hb2L2).2 (h ▸ hb1L1)
      exact hS1_no_otherB b₂ (Finset.mem_sdiff.mp hb2L2).1 v hvS2
        b₁ (Finset.mem_filter.mp hb1L1).1 hne y (hB3_eq_mcB1 b₁ hb1L1 ▸ hyB1) hvy
    · -- `v ∈ mcB G I T₂ b₂` (`b₂ ∈ L₂`): disjoint `M(v)` and `M(y)` (`∆ = 6 > 3`), zero edges to `F`!
      right; intro y hy hvy
      obtain ⟨b₁, hb1L1, hyB1⟩ := Finset.mem_biUnion.mp hy
      have hb1L := (Finset.mem_filter.mp hb1L1).1
      have hb2L := (Finset.mem_sdiff.mp hb2L2).1
      have hne : b₁ ≠ b₂ := fun h => (Finset.mem_sdiff.mp hb2L2).2 (h ▸ hb1L1)
      obtain ⟨hvI, hMv⟩ := mem_mcB.mp hvB2
      obtain ⟨hyI, hMy⟩ := mem_mcB.mp hyB1
      have hdisj : Disjoint (indepNbhd G I v) (indepNbhd G I y) := by
        rw [Finset.disjoint_left, hMv, hMy]
        intro x hx1 hx2; simp only [Finset.mem_insert] at hx1 hx2
        rcases hx1 with rfl | hxT2 <;> rcases hx2 with h | hxT1
        · exact hne h.symm
        · exact (Finset.mem_sdiff.mp hb2L).2 (hT1subA hxT1)
        · exact (Finset.mem_sdiff.mp hb1L).2 (h ▸ (Finset.mem_sdiff.mp hxT2).1)
        · exact (Finset.mem_sdiff.mp hxT2).2 hxT1
      have hv3 : (indepNbhd G I v).card = 3 := by
        rw [hMv, Finset.card_insert_of_notMem (fun h => (Finset.mem_sdiff.mp hb2L).2 (Finset.mem_sdiff.mp h).1), hT2c]
      have hy3 : (indepNbhd G I y).card = 3 := by
        rw [hMy, Finset.card_insert_of_notMem (fun h => (Finset.mem_sdiff.mp hb1L).2 (hT1subA h)), hT1c]
      exact mc_not_adj_of_symmDiff_ge4 ht5 hIind hvI hyI (by
        rw [Finset.sdiff_eq_self_of_disjoint hdisj, Finset.sdiff_eq_self_of_disjoint hdisj.symm, hv3, hy3]; omega) hvy
  have hAsubHA : A ⊆ H_A := fun a ha => (hHA_mem a).mpr (Or.inl ha)
  have hH5_card : 2 ≤ H_A.card := by have := Finset.card_le_card hAsubHA; omega
  have hH5_conn : (G.induce (H_A : Set α)).Connected := by
    have hz₀HA : z₀ ∈ H_A := (hHA_mem z₀).mpr (Or.inr (Or.inl ⟨hz₀I, hMz₀.subset⟩))
    have hA_reach : ∀ a (ha : a ∈ A), (G.induce (H_A : Set α)).Reachable ⟨a, hAsubHA ha⟩ ⟨z₀, hz₀HA⟩ :=
      fun a ha => SimpleGraph.Adj.reachable (show G.Adj a z₀ from (mc_adj_of_mem_M (hMz₀.symm ▸ ha)).symm)
    refine mc_connected_of_reach G H_A z₀ hz₀HA fun v hv => ?_
    rcases (hHA_mem v).mp hv with hvA | ⟨hvI, hvA⟩ | ⟨b₂, hb2L2, hvb2 | hvS2 | hvB2⟩
    · exact hA_reach v hvA
    · obtain ⟨a, haM⟩ := Finset.card_pos.mp (by have := (hMbounds v hvI).1; omega : 0 < (indepNbhd G I v).card)
      have hadj : G.Adj v a := mc_adj_of_mem_M haM
      exact (SimpleGraph.Adj.reachable (show (G.induce (H_A : Set α)).Adj ⟨v, hv⟩ ⟨a, hAsubHA (hvA haM)⟩ from
        hadj)).trans (hA_reach a (hvA haM))
    · subst v
      obtain ⟨w, hwB3⟩ := hB3_ne b₂ (Finset.mem_sdiff.mp hb2L2).1
      have hwB2 : w ∈ mcB G I T₂ b₂ := hB3_eq_mcB2 b₂ hb2L2 ▸ hwB3
      have hwHA : w ∈ H_A := (hHA_mem w).mpr (Or.inr (Or.inr ⟨b₂, hb2L2, Or.inr (Or.inr hwB2)⟩))
      have hb2w : G.Adj b₂ w := (mc_adj_of_mem_M ((mem_mcB.mp hwB2).2 ▸ Finset.mem_insert_self b₂ T₂)).symm
      have hwz0 : G.Adj w z₀ := hB3_adj_S4 b₂ (Finset.mem_sdiff.mp hb2L2).1 w hwB3 z₀ hz₀I hz₀4
      exact (SimpleGraph.Adj.reachable (show (G.induce (H_A : Set α)).Adj ⟨b₂, hv⟩ ⟨w, hwHA⟩ from hb2w)).trans
        (SimpleGraph.Adj.reachable (show (G.induce (H_A : Set α)).Adj ⟨w, hwHA⟩ ⟨z₀, hz₀HA⟩ from hwz0))
    · have hb2HA : b₂ ∈ H_A := (hHA_mem b₂).mpr (Or.inr (Or.inr ⟨b₂, hb2L2, Or.inl rfl⟩))
      obtain ⟨w, hwB3⟩ := hB3_ne b₂ (Finset.mem_sdiff.mp hb2L2).1
      have hwB2 : w ∈ mcB G I T₂ b₂ := hB3_eq_mcB2 b₂ hb2L2 ▸ hwB3
      have hwHA : w ∈ H_A := (hHA_mem w).mpr (Or.inr (Or.inr ⟨b₂, hb2L2, Or.inr (Or.inr hwB2)⟩))
      have hvb2 : G.Adj v b₂ := mc_adj_of_mem_M ((mem_mcS1.mp hvS2).2 ▸ Finset.mem_singleton_self b₂)
      have hb2w : G.Adj b₂ w := (mc_adj_of_mem_M ((mem_mcB.mp hwB2).2 ▸ Finset.mem_insert_self b₂ T₂)).symm
      have hwz0 : G.Adj w z₀ := hB3_adj_S4 b₂ (Finset.mem_sdiff.mp hb2L2).1 w hwB3 z₀ hz₀I hz₀4
      exact (SimpleGraph.Adj.reachable (show (G.induce (H_A : Set α)).Adj ⟨v, hv⟩ ⟨b₂, hb2HA⟩ from hvb2)).trans
        ((SimpleGraph.Adj.reachable (show (G.induce (H_A : Set α)).Adj ⟨b₂, hb2HA⟩ ⟨w, hwHA⟩ from hb2w)).trans
          (SimpleGraph.Adj.reachable (show (G.induce (H_A : Set α)).Adj ⟨w, hwHA⟩ ⟨z₀, hz₀HA⟩ from hwz0)))
    · have hwz0 : G.Adj v z₀ := hB3_adj_S4 b₂ (Finset.mem_sdiff.mp hb2L2).1 v (hB3_eq_mcB2 b₂ hb2L2 ▸ hvB2) z₀ hz₀I hz₀4
      exact SimpleGraph.Adj.reachable (show (G.induce (H_A : Set α)).Adj ⟨v, hv⟩ ⟨z₀, hz₀HA⟩ from hwz0)
  exact k3_fan_kill_of_anchored_leaves G h3 hmin I T₁ L₁ hIind hImax hL1sub hL1disj ⟨b₀, hb₀L1⟩
    hH1_ne hH1_b_nbhd hH2_join hH2_isol hH3_cross hH3_alpha hH4_mod hH5_card hH5_conn


/-! ### Section 4: Corollary 2.3 — Case 8 (`m = 3`, 4-Core, `|I| ≥ 6`) -/

/-- **Case 8 (`m = 3`, 4-Core, `|I| ≥ 6`)**:
Every 3-connected `tree(G) ≤ 5` minimal counterexample falling in the 4-Core branch
(`∀ x ∉ I, |M x| ≤ 3`, `|U| = 4`, `3 ≤ |ℱ₃| ≤ 4`, `∀ A ∈ ℱ₃, A ⊆ U`) has a Hamiltonian path
via `k3_fourCore_collapse` + `k3_fan_kill_of_anchored_leaves`! -/
theorem k3_case8_hasHamiltonianPath
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α)
    (h3 : 3 ≤ vertexConnectivity G)
    (ht5 : largestInducedTreeSize G ≤ 5)
    (hmin : ∀ W : Finset α, W.card < Fintype.card α →
      3 ≤ vertexConnectivity (G.induce (W : Set α)) →
      HasHamiltonianPath (G.induce (W : Set α)))
    (I : Finset α) (hIind : G.IsIndepSet (I : Set α))
    (hImax : ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ I.card)
    (hI6 : 6 ≤ I.card)
    (hle3 : ∀ x : α, x ∉ I → (indepNbhd G I x).card ≤ 3)
    (U : Finset α) (hUI : U ⊆ I) (hU4 : U.card = 4)
    (hF3_ge3 : 3 ≤ (((Finset.univ \ I).filter (fun x => (indepNbhd G I x).card = 3)).image (indepNbhd G I)).card)
    (hUall : ∀ A ∈ ((Finset.univ \ I).filter (fun x => (indepNbhd G I x).card = 3)).image (indepNbhd G I), A ⊆ U) :
    HasHamiltonianPath G := by
  classical
  have hconn : G.Connected := connected_of_one_le_vertexConnectivity (by omega)
  let S₃ : Finset α := (Finset.univ \ I).filter (fun x => (indepNbhd G I x).card = 3)
  have hMge1 : ∀ v : α, v ∉ I → 1 ≤ (indepNbhd G I v).card :=
    fun v hv => (indepNbhd_card_bounds ht5 hIind hImax hv).1
  have hS3_spec : ∀ z ∈ S₃, (indepNbhd G I z).card = 3 ∧ indepNbhd G I z ⊆ U := fun z hz =>
    ⟨(Finset.mem_filter.mp hz).2, hUall _ (Finset.mem_image.mpr ⟨z, hz, rfl⟩)⟩
  obtain ⟨d₁, hd1U, d₂, hd2U, d₃, hd3U, hd12, hd13, hd23,
      z₁, hz1S, z₂, hz2S, z₃, hz3S, hMz1, hMz2, hMz3⟩ :=
    mc_extract_three_erased G I U S₃ (r := 3) (by omega) hS3_spec hF3_ge3
  have hz1I : z₁ ∉ I := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz1S).1).2
  have hz2I : z₂ ∉ I := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz2S).1).2
  have hz3I : z₃ ∉ I := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz3S).1).2
  let D : Finset α := {d₁, d₂, d₃}
  have hDsubU : D ⊆ U := by
    intro x hx; simp only [D, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hD3 : D.card = 3 := by simp [D, hd12, hd13, hd23]
  have hUD1 : (U \ D).card = 1 := by have := Finset.card_sdiff_add_card_eq_card hDsubU; omega
  obtain ⟨d₀, hd₀_eq⟩ := Finset.card_eq_one.mp hUD1
  have hd₀_in : d₀ ∈ U \ D := hd₀_eq.symm ▸ Finset.mem_singleton_self d₀
  have hd₀U : d₀ ∈ U := (Finset.mem_sdiff.mp hd₀_in).1
  have hd₀notD : d₀ ∉ D := (Finset.mem_sdiff.mp hd₀_in).2
  have hU_cov : ∀ a ∈ U, ∃ z : α, z ∉ I ∧ (indepNbhd G I z).card = 3 ∧ indepNbhd G I z ⊆ U ∧ a ∈ indepNbhd G I z := by
    intro a haU
    by_cases h1 : a = d₁
    · exact ⟨z₂, hz2I, (hS3_spec z₂ hz2S).1, (hS3_spec z₂ hz2S).2, by rw [hMz2]; exact Finset.mem_erase.mpr ⟨h1 ▸ hd12, haU⟩⟩
    · exact ⟨z₁, hz1I, (hS3_spec z₁ hz1S).1, (hS3_spec z₁ hz1S).2, by rw [hMz1]; exact Finset.mem_erase.mpr ⟨h1, haU⟩⟩
  have hS3_subU : ∀ z : α, z ∉ I → (indepNbhd G I z).card = 3 → indepNbhd G I z ⊆ U := fun z hzI hz3 =>
    hUall _ (Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzI⟩, hz3⟩, rfl⟩)
  let L : Finset α := I \ U
  have hLne : L.Nonempty := Finset.card_pos.mp (by have := Finset.card_sdiff_add_card_eq_card hUI; dsimp only [L]; omega)
  let B2 (b : α) : Finset α := Finset.univ.filter
    (fun y => y ∉ I ∧ (indepNbhd G I y).card = 2 ∧ b ∈ indepNbhd G I y ∧ (indepNbhd G I y).erase b ⊆ U)
  have hclass : ∀ v : α, v ∉ I → ¬indepNbhd G I v ⊆ U → ∃ b ∈ L, v ∈ mcS1 G I b ∨ v ∈ B2 b := by
    intro v hvI hv_notU
    obtain ⟨b, hbL, hS1 | hB⟩ := outside_vertex_classification hconn ht5 hIind hImax (m := 3)
      (by omega) hle3
      ⟨z₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz1I, (hS3_spec z₁ hz1S).1⟩⟩
      (fun a ha => let ⟨z, hzI, hz3, _, haz⟩ := hU_cov a ha; ⟨z, hzI, hz3, haz⟩)
      hS3_subU hvI hv_notU
    · exact ⟨b, hbL, Or.inl hS1⟩
    · exact ⟨b, hbL, Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvI, hB⟩)⟩
  -- For `y ∈ B2 b` (`b ∈ L`), extract its unique anchor `a ∈ U` with `M y = {a, b}`!
  have hB2_pair : ∀ b ∈ L, ∀ y ∈ B2 b, ∃ a ∈ U, indepNbhd G I y = {a, b} := by
    intro b _ y hy
    have ⟨_, hy2, hbMy, herU⟩ := (Finset.mem_filter.mp hy).2
    have h1 : ((indepNbhd G I y).erase b).card = 1 := by rw [Finset.card_erase_of_mem hbMy, hy2]
    obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp h1
    have ha_in : a ∈ (indepNbhd G I y).erase b := ha_eq.symm ▸ Finset.mem_singleton_self a
    refine ⟨a, herU ha_in, ?_⟩
    rw [← Finset.insert_erase hbMy, ha_eq, Finset.pair_comm]
  -- Adjacency between `y` (`M y = {a, b}`, `a ∈ U, b ∈ L`) and `z ∈ S₃`: `G.Adj y z ↔ a ∈ M z`!
  have hB2_adj_S3 : ∀ {b y a z : α}, b ∈ L → y ∉ I → a ∈ U → indepNbhd G I y = {a, b} →
      z ∉ I → (indepNbhd G I z).card = 3 →
      (a ∈ indepNbhd G I z → G.Adj y z) ∧ (a ∉ indepNbhd G I z → ¬G.Adj y z) := by
    intro b y a z hbL hyI haU hMy hzI hz3
    have hMzU := hS3_subU z hzI hz3
    have hbMz : b ∉ indepNbhd G I z := fun h => (Finset.mem_sdiff.mp hbL).2 (hMzU h)
    have hab : a ≠ b := fun h => (Finset.mem_sdiff.mp hbL).2 (h ▸ haU)
    constructor
    · intro haMz
      have hdiff2 : (indepNbhd G I z \ {a}).card = 2 := by
        have := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr haMz)
        rw [Finset.card_singleton, hz3] at this; omega
      have hsd := mc_symmDiff_insert_sub (Finset.singleton_subset_iff.mpr haMz) hbMz hdiff2
      rw [show insert b ({a} : Finset α) = {a, b} from Finset.pair_comm b a, ← hMy] at hsd
      exact mc_adj_of_symmDiff_three ht5 hIind hyI hzI
        ⟨a, Finset.mem_inter.mpr ⟨hMy.symm ▸ Finset.mem_insert_self a {b}, haMz⟩⟩ (by omega)
    · intro haMz
      have hdisj : Disjoint (indepNbhd G I y) (indepNbhd G I z) := by
        rw [Finset.disjoint_left, hMy]; intro w hw hwz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact haMz hwz
        · exact hbMz hwz
      exact mc_not_adj_of_symmDiff_ge4 ht5 hIind hyI hzI (by
        rw [Finset.sdiff_eq_self_of_disjoint hdisj, Finset.sdiff_eq_self_of_disjoint hdisj.symm,
          hMy, Finset.card_pair hab, hz3]; omega)
  have hS1_no_S3 : ∀ b ∈ L, ∀ u ∈ mcS1 G I b, ∀ z : α, z ∉ I → (indepNbhd G I z).card = 3 → ¬G.Adj u z := by
    intro b hbL u hu z hzI hz3
    obtain ⟨huI, hMu⟩ := mem_mcS1.mp hu
    have hbMz : b ∉ indepNbhd G I z := fun h => (Finset.mem_sdiff.mp hbL).2 (hS3_subU z hzI hz3 h)
    have hdisj : Disjoint (indepNbhd G I u) (indepNbhd G I z) := by rw [hMu]; simp [hbMz]
    exact mc_not_adj_of_symmDiff_ge4 ht5 hIind huI hzI (by
      rw [Finset.sdiff_eq_self_of_disjoint hdisj, Finset.sdiff_eq_self_of_disjoint hdisj.symm,
        hMu, Finset.card_singleton, hz3])
  have hS1_no_SA : ∀ b ∈ L, ∀ u ∈ mcS1 G I b, ∀ q : α, q ∉ I → indepNbhd G I q ⊆ U → ¬G.Adj u q := by
    intro b hbL u hu q hqI hMqU huq
    obtain ⟨huI, hMu⟩ := mem_mcS1.mp hu
    have hbMq : b ∉ indepNbhd G I q := fun h => (Finset.mem_sdiff.mp hbL).2 (hMqU h)
    have hdisj : Disjoint (indepNbhd G I u) (indepNbhd G I q) := by rw [hMu]; simp [hbMq]
    have hsd := mc_ut2_adj ht5 hIind huI hqI huq.ne huq
    rw [Finset.sdiff_eq_self_of_disjoint hdisj, Finset.sdiff_eq_self_of_disjoint hdisj.symm,
      hMu, Finset.card_singleton] at hsd
    have hq_ge1 := hMge1 q hqI
    by_cases hq1 : (indepNbhd G I q).card = 1
    · obtain ⟨a, hMq_eq⟩ := Finset.card_eq_one.mp hq1
      have haU : a ∈ U := hMqU (hMq_eq.symm ▸ Finset.mem_singleton_self a)
      obtain ⟨z, hzI, hz3, hzU, haz⟩ := hU_cov a haU
      have hsub : indepNbhd G I q ⊆ indepNbhd G I z := by rw [hMq_eq]; exact Finset.singleton_subset_iff.mpr haz
      have hdiff2 : 2 ≤ (indepNbhd G I z \ indepNbhd G I q).card := by
        have := Finset.card_sdiff_add_card_eq_card hsub; omega
      obtain ⟨a₁, ha1, a₂, ha2, ha12⟩ := exists_two_of_card_ge2 hdiff2
      exact mc_s1_no_q_of_diff2 ht5 hIind (Finset.mem_sdiff.mp hbL).1 hu hqI hzI
        (fun h => (Finset.mem_sdiff.mp hbL).2 (hzU h)) hsub
        ⟨a, hMq_eq.symm ▸ Finset.mem_singleton_self a⟩ ha1 ha2 ha12
        (hS1_no_S3 b hbL u hu z hzI hz3) huq
    · have hq2 : (indepNbhd G I q).card = 2 := by omega
      -- `M q` (`card = 2`) hits `D` (`card = 3`, `|U \ D| = 1`): pick `d ∈ M q ∩ D` and `z` with `M z = U.erase d`!
      have hhitD : (indepNbhd G I q ∩ D).Nonempty := by
        by_contra hne
        have hsub : indepNbhd G I q ⊆ U \ D := fun x hx =>
          Finset.mem_sdiff.mpr ⟨hMqU hx, fun hxD => hne ⟨x, Finset.mem_inter.mpr ⟨hx, hxD⟩⟩⟩
        have := Finset.card_le_card hsub; omega
      obtain ⟨d, hd_in⟩ := hhitD
      have hdMq := (Finset.mem_inter.mp hd_in).1
      have hdD := (Finset.mem_inter.mp hd_in).2
      have hpick : ∃ z : α, z ∉ I ∧ (indepNbhd G I z).card = 3 ∧ indepNbhd G I z = U.erase d := by
        simp only [D, Finset.mem_insert, Finset.mem_singleton] at hdD
        rcases hdD with rfl | rfl | rfl
        · exact ⟨z₁, hz1I, (hS3_spec z₁ hz1S).1, hMz1⟩
        · exact ⟨z₂, hz2I, (hS3_spec z₂ hz2S).1, hMz2⟩
        · exact ⟨z₃, hz3I, (hS3_spec z₃ hz3S).1, hMz3⟩
      obtain ⟨z, hzI, hz3, hMz⟩ := hpick
      have hinter_eq : indepNbhd G I q ∩ indepNbhd G I z = (indepNbhd G I q).erase d := by
        ext x; simp only [Finset.mem_inter, hMz, Finset.mem_erase]
        constructor
        · rintro ⟨hxq, hxd, _⟩; exact ⟨hxd, hxq⟩
        · rintro ⟨hxd, hxq⟩; exact ⟨hxq, hxd, hMqU hxq⟩
      have her1 : ((indepNbhd G I q).erase d).card = 1 := by rw [Finset.card_erase_of_mem hdMq, hq2]
      have h1 := Finset.card_sdiff_add_card_inter (indepNbhd G I q) (indepNbhd G I z)
      have h2 : (indepNbhd G I z \ indepNbhd G I q).card + (indepNbhd G I q ∩ indepNbhd G I z).card =
          (indepNbhd G I z).card := by rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter _ _
      rw [hinter_eq, her1, hq2] at h1
      rw [hinter_eq, her1, hz3] at h2
      have hqz : G.Adj q z := mc_adj_of_symmDiff_three ht5 hIind hqI hzI
        (hinter_eq.symm ▸ Finset.card_pos.mp (by omega)) (by omega)
      obtain ⟨a₁, ha1, a₂, ha2, ha12⟩ := exists_two_of_card_ge2 (by omega : 2 ≤ (indepNbhd G I z \ indepNbhd G I q).card)
      exact mc_s1_no_other_B ht5 hIind (Finset.mem_sdiff.mp hbL).1 hu hqI hzI
        (fun h => (Finset.mem_sdiff.mp hbL).2 (hS3_subU z hzI hz3 h)) hbMq hqz
        (hS1_no_S3 b hbL u hu z hzI hz3) ha1 ha2 ha12 huq
  have hS1_no_otherB : ∀ b ∈ L, ∀ u ∈ mcS1 G I b, ∀ b' ∈ L, b' ≠ b → ∀ y' ∈ B2 b', ¬G.Adj u y' := by
    intro b hbL u hu b' hb'L hb'b y' hy'
    have hy'I := (Finset.mem_filter.mp hy').2.1
    obtain ⟨a', ha'U, hMy'⟩ := hB2_pair b' hb'L y' hy'
    obtain ⟨z, hzI, hz3, hzU, ha'z⟩ := hU_cov a' ha'U
    have hy'z : G.Adj y' z := (hB2_adj_S3 hb'L hy'I ha'U hMy' hzI hz3).1 ha'z
    have hdiff2 : 2 ≤ (indepNbhd G I z \ indepNbhd G I y').card := by
      have hsub : (indepNbhd G I z).erase a' ⊆ indepNbhd G I z \ indepNbhd G I y' := fun x hx => by
        have ⟨hxa', hxz⟩ := Finset.mem_erase.mp hx
        refine Finset.mem_sdiff.mpr ⟨hxz, ?_⟩
        rw [hMy']; simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h)
        · exact hxa' h
        · exact (Finset.mem_sdiff.mp hb'L).2 (h ▸ hzU hxz)
      have hc : ((indepNbhd G I z).erase a').card = 2 := by rw [Finset.card_erase_of_mem ha'z, hz3]
      exact hc ▸ Finset.card_le_card hsub
    obtain ⟨a₁, ha1, a₂, ha2, ha12⟩ := exists_two_of_card_ge2 hdiff2
    have hbMy' : b ∉ indepNbhd G I y' := by
      rw [hMy', Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h)
      · exact (Finset.mem_sdiff.mp hbL).2 (h ▸ ha'U)
      · exact hb'b h.symm
    exact mc_s1_no_other_B ht5 hIind (Finset.mem_sdiff.mp hbL).1 hu hy'I hzI
      (fun h => (Finset.mem_sdiff.mp hbL).2 (hzU h)) hbMy' hy'z
      (hS1_no_S3 b hbL u hu z hzI hz3) ha1 ha2 ha12
  have hS1_join_B2 : ∀ b ∈ L, ∀ u ∈ mcS1 G I b, ∀ y ∈ B2 b, G.Adj u y := by
    intro b hbL u hu y hy
    have hyI := (Finset.mem_filter.mp hy).2.1
    obtain ⟨a, haU, hMy⟩ := hB2_pair b hbL y hy
    obtain ⟨z, hzI, hz3, hzU, haz⟩ := hU_cov a haU
    have hyz : G.Adj y z := (hB2_adj_S3 hbL hyI haU hMy hzI hz3).1 haz
    have hdiff2 : 2 ≤ (indepNbhd G I z \ indepNbhd G I y).card := by
      have hsub : (indepNbhd G I z).erase a ⊆ indepNbhd G I z \ indepNbhd G I y := fun x hx => by
        have ⟨hxa, hxz⟩ := Finset.mem_erase.mp hx
        refine Finset.mem_sdiff.mpr ⟨hxz, ?_⟩
        rw [hMy]; simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h)
        · exact hxa h
        · exact (Finset.mem_sdiff.mp hbL).2 (h ▸ hzU hxz)
      have hc : ((indepNbhd G I z).erase a).card = 2 := by rw [Finset.card_erase_of_mem haz, hz3]
      exact hc ▸ Finset.card_le_card hsub
    obtain ⟨a₁, ha1, a₂, ha2, ha12⟩ := exists_two_of_card_ge2 hdiff2
    exact mc_s1_adj_same_B ht5 hIind (Finset.mem_sdiff.mp hbL).1 hu hyI hzI
      (fun h => (Finset.mem_sdiff.mp hbL).2 (hzU h))
      (hMy.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      (by rw [(Finset.mem_filter.mp hy).2.2.1]) hyz (hS1_no_S3 b hbL u hu z hzI hz3) ha1 ha2 ha12
  have hS1_no_S1_if_B : ∀ b ∈ L, ∀ b' ∈ L, b ≠ b' → (B2 b').Nonempty →
      ∀ u ∈ mcS1 G I b, ∀ u' ∈ mcS1 G I b', ¬G.Adj u u' := by
    intro b hbL b' hb'L hbb' ⟨y', hy'⟩ u hu u' hu'
    have hy'I := (Finset.mem_filter.mp hy').2.1
    obtain ⟨a', ha'U, hMy'⟩ := hB2_pair b' hb'L y' hy'
    obtain ⟨z, hzI, hz3, hzU, ha'z⟩ := hU_cov a' ha'U
    have hy'z : G.Adj y' z := (hB2_adj_S3 hb'L hy'I ha'U hMy' hzI hz3).1 ha'z
    have hdiff_pos : 0 < (indepNbhd G I z \ indepNbhd G I y').card := by
      have hsub : (indepNbhd G I z).erase a' ⊆ indepNbhd G I z \ indepNbhd G I y' := fun x hx => by
        have ⟨hxa', hxz⟩ := Finset.mem_erase.mp hx
        refine Finset.mem_sdiff.mpr ⟨hxz, ?_⟩
        rw [hMy']; simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h)
        · exact hxa' h
        · exact (Finset.mem_sdiff.mp hb'L).2 (h ▸ hzU hxz)
      have hc : ((indepNbhd G I z).erase a').card = 2 := by rw [Finset.card_erase_of_mem ha'z, hz3]
      have := Finset.card_le_card hsub; omega
    obtain ⟨a₁, ha1⟩ := Finset.card_pos.mp hdiff_pos
    have hbMy' : b ∉ indepNbhd G I y' := by
      rw [hMy', Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h)
      · exact (Finset.mem_sdiff.mp hbL).2 (h ▸ ha'U)
      · exact hbb' h
    exact mc_s1_no_S1_via_P6 ht5 hIind (Finset.mem_sdiff.mp hbL).1 hbb' hu hu' hy'I hzI
      (fun h => (Finset.mem_sdiff.mp hbL).2 (hzU h))
      (fun h => (Finset.mem_sdiff.mp hb'L).2 (hzU h)) hbMy' ha1
      (hS1_join_B2 b' hb'L u' hu' y' hy') hy'z
      (hS1_no_otherB b hbL u hu b' hb'L hbb'.symm y' hy')
      (hS1_no_S3 b hbL u hu z hzI hz3) (hS1_no_S3 b' hb'L u' hu' z hzI hz3)
  have hB2_spec : ∀ b ∈ L, ∀ y ∈ B2 b, y ∉ I ∧ b ∈ indepNbhd G I y ∧ (indepNbhd G I y).erase b ⊆ U :=
    fun _ _ _ hy => let h := (Finset.mem_filter.mp hy).2; ⟨h.1, h.2.2.1, h.2.2.2⟩
  rcases mc_no_pure_S1_of_isol G h3 ht5 hmin hIind hImax (by omega) hUI ⟨d₀, hd₀U⟩
      B2 hclass hB2_spec hS1_no_SA hS1_no_otherB hS1_no_S1_if_B with hham | ⟨hB2_ne, hS1_isol⟩
  · exact hham
  -- Unique anchor `a₀ ∈ U` via `k3_fourCore_collapse`!
  have ⟨b₀, hb₀L⟩ := hLne
  obtain ⟨y₀, hy₀⟩ := hB2_ne b₀ hb₀L
  obtain ⟨a₀, ha₀U, hMy₀⟩ := hB2_pair b₀ hb₀L y₀ hy₀
  have hF3_filter : 3 ≤ ((Finset.univ.filter (fun z => z ∉ I ∧ (indepNbhd G I z).card = 3 ∧ indepNbhd G I z ⊆ U)).image
      (indepNbhd G I)).card := by
    have hsub : S₃.image (indepNbhd G I) ⊆
        (Finset.univ.filter (fun z => z ∉ I ∧ (indepNbhd G I z).card = 3 ∧ indepNbhd G I z ⊆ U)).image
        (indepNbhd G I) := by
      intro A hA
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hA
      have hzI : z ∉ I := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).2
      have ⟨hz3, hzU⟩ := hS3_spec z hz
      exact Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzI, hz3, hzU⟩, rfl⟩
    exact hF3_ge3.trans (Finset.card_le_card hsub)
  have hB2_eq_mcB : ∀ b ∈ L, B2 b = mcB G I {a₀} b := by
    intro b hbL
    ext y; constructor
    · intro hy
      have hyI := (Finset.mem_filter.mp hy).2.1
      obtain ⟨a, haU, hMy⟩ := hB2_pair b hbL y hy
      have ha_eq : a = a₀ := k3_fourCore_collapse G ht5 I hIind U hUI hU4 hF3_filter
        hyI (Finset.mem_filter.mp hy₀).2.1 haU ha₀U
        (Finset.mem_sdiff.mp hbL).1 (Finset.mem_sdiff.mp hbL).2
        (Finset.mem_sdiff.mp hb₀L).1 (Finset.mem_sdiff.mp hb₀L).2 hMy hMy₀
      exact mem_mcB.mpr ⟨hyI, by rw [hMy, ha_eq, Finset.pair_comm]⟩
    · intro hy
      obtain ⟨hyI, hMy⟩ := mem_mcB.mp hy
      have hba0 : b ≠ a₀ := fun h => (Finset.mem_sdiff.mp hbL).2 (h ▸ ha₀U)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyI, ?_, hMy ▸ Finset.mem_insert_self b {a₀}, ?_⟩
      · rw [hMy, Finset.card_pair hba0]
      · rw [hMy, Finset.erase_insert (by simp [hba0])]; exact Finset.singleton_subset_iff.mpr ha₀U
  obtain ⟨zStar, hzStarI, hzStar3, hzStarU, ha0zStar⟩ := hU_cov a₀ ha₀U
  have hzStar_diff2 : 2 ≤ ((indepNbhd G I zStar).erase a₀).card := by
    rw [Finset.card_erase_of_mem ha0zStar, hzStar3]
  obtain ⟨u₁, hu1er, u₂, hu2er, hu12⟩ := exists_two_of_card_ge2 hzStar_diff2
  have hu1MzS := Finset.mem_of_mem_erase hu1er
  have hu2MzS := Finset.mem_of_mem_erase hu2er
  have hu1ne0 : u₁ ≠ a₀ := Finset.ne_of_mem_erase hu1er
  have hu2ne0 : u₂ ≠ a₀ := Finset.ne_of_mem_erase hu2er
  have hmcB_adj_z : ∀ {b y z : α}, b ∈ L → y ∈ mcB G I {a₀} b →
      z ∉ I → (indepNbhd G I z).card = 3 →
      (a₀ ∈ indepNbhd G I z → G.Adj y z) ∧ (a₀ ∉ indepNbhd G I z → ¬G.Adj y z) := by
    intro b y z hbL hy hzI hz3
    obtain ⟨hyI, hMy⟩ := mem_mcB.mp hy
    exact hB2_adj_S3 hbL hyI ha₀U (by rw [hMy, Finset.pair_comm]) hzI hz3
  -- Verify `(H1)–(H5)` for `L_star := L`, `T := {a₀}`!
  have hH1_ne : ∀ b ∈ L, (mcB G I {a₀} b).Nonempty := fun b hb => hB2_eq_mcB b hb ▸ hB2_ne b hb
  have hH1_b_nbhd : ∀ b ∈ L, ∀ w : α, G.Adj b w → w ∈ mcB G I {a₀} b ∨ w ∈ mcS1 G I b := by
    intro b hbL w hbw
    have hbI := (Finset.mem_sdiff.mp hbL).1
    have hbU := (Finset.mem_sdiff.mp hbL).2
    have hwI : w ∉ I := fun h => hIind hbI h hbw.ne hbw
    have hbMw : b ∈ indepNbhd G I w := mem_indepNbhd.mpr ⟨hbI, hbw.symm⟩
    obtain ⟨b', hb'L, hwS | hwB⟩ := hclass w hwI (fun h => hbU (h hbMw))
    · have hbb' : b = b' := by simpa [(mem_mcS1.mp hwS).2] using hbMw
      exact Or.inr (hbb' ▸ hwS)
    · rw [hB2_eq_mcB b' hb'L] at hwB
      have hbb' : b = b' := by
        rw [(mem_mcB.mp hwB).2, Finset.mem_insert, Finset.mem_singleton] at hbMw
        rcases hbMw with h | h
        · exact h
        · exact (hbU (h ▸ ha₀U)).elim
      exact Or.inl (hbb' ▸ hwB)
  have hH2_join : ∀ b ∈ L, ∀ u ∈ mcS1 G I b, ∀ y ∈ mcB G I {a₀} b, G.Adj u y := fun b hb u hu y hy =>
    hS1_join_B2 b hb u hu y (hB2_eq_mcB b hb ▸ hy)
  have hH2_isol : ∀ b ∈ L, ∀ u ∈ mcS1 G I b, ∀ w : α, G.Adj u w →
      w ∈ mcB G I {a₀} b ∨ w ∈ insert b (mcS1 G I b) := fun b hb u hu w huw => by
    rw [← hB2_eq_mcB b hb]; exact hS1_isol b hb u hu w huw
  have hH3_cross : ∀ b₁ ∈ L, ∀ b₂ ∈ L, b₁ ≠ b₂ →
      ∀ y₁ ∈ mcB G I {a₀} b₁, ∀ y₂ ∈ mcB G I {a₀} b₂, G.Adj y₁ y₂ := by
    intro b₁ hb1L b₂ hb2L hb12 y₁ hy1 y₂ hy2
    exact mc_cross_B_adj ht5 hIind (Finset.mem_sdiff.mp hb1L).1 (Finset.mem_sdiff.mp hb2L).1 hb12
      (Finset.notMem_singleton.mpr (fun h => (Finset.mem_sdiff.mp hb1L).2 (h ▸ ha₀U)))
      (Finset.notMem_singleton.mpr (fun h => (Finset.mem_sdiff.mp hb2L).2 (h ▸ ha₀U)))
      hy1 hy2 hzStarI
      (fun h => (Finset.mem_sdiff.mp hb1L).2 (hzStarU h))
      (fun h => (Finset.mem_sdiff.mp hb2L).2 (hzStarU h))
      hu1MzS (by simp [hu1ne0])
      ((hmcB_adj_z hb1L hy1 hzStarI hzStar3).1 ha0zStar)
      ((hmcB_adj_z hb2L hy2 hzStarI hzStar3).1 ha0zStar)
  have hH3_alpha : ∀ b ∈ L, ∀ J : Finset α, J ⊆ mcB G I {a₀} b →
      G.IsIndepSet (J : Set α) → J.card ≤ 2 := by
    intro b hbL J hJB hJind
    exact mc_alpha_B_le2 ht5 hIind (fun h => (Finset.mem_sdiff.mp hbL).2 (hzStarU h))
      hu1MzS hu2MzS (by simp [hu1ne0]) (by simp [hu2ne0]) hu12
      (fun y hy => ((hmcB_adj_z hbL hy hzStarI hzStar3).1 ha0zStar).symm) hJB hJind
  let F_all : Finset α := L.biUnion (fun b => mcB G I {a₀} b ∪ insert b (mcS1 G I b))
  let H_U : Finset α := Finset.univ \ F_all
  have hHU_mem : ∀ v : α, v ∈ H_U ↔ v ∈ U ∨ (v ∉ I ∧ indepNbhd G I v ⊆ U) := by
    intro v
    simp only [H_U, Finset.mem_sdiff, Finset.mem_univ, true_and, F_all, Finset.mem_biUnion,
      Finset.mem_union, Finset.mem_insert]
    constructor
    · intro hnot
      by_cases hvI : v ∈ I
      · left; by_contra hvU; exact hnot ⟨v, Finset.mem_sdiff.mpr ⟨hvI, hvU⟩, Or.inr (Or.inl rfl)⟩
      · right; refine ⟨hvI, ?_⟩
        by_contra hnotU
        obtain ⟨b, hbL, hS | hB⟩ := hclass v hvI hnotU
        · exact hnot ⟨b, hbL, Or.inr (Or.inr hS)⟩
        · exact hnot ⟨b, hbL, Or.inl (hB2_eq_mcB b hbL ▸ hB)⟩
    · rintro (hvU | ⟨hvI, hvsub⟩) ⟨b, hbL, hB | hvb | hS⟩
      · exact (mem_mcB.mp hB).1 (hUI hvU)
      · exact (Finset.mem_sdiff.mp hbL).2 (hvb ▸ hvU)
      · exact (mem_mcS1.mp hS).1 (hUI hvU)
      · exact (Finset.mem_sdiff.mp hbL).2 (hvsub ((mem_mcB.mp hB).2 ▸ Finset.mem_insert_self b {a₀}))
      · exact hvI (hvb ▸ (Finset.mem_sdiff.mp hbL).1)
      · exact (Finset.mem_sdiff.mp hbL).2 (hvsub ((mem_mcS1.mp hS).2 ▸ Finset.mem_singleton_self b))
  have hH4_mod : ∀ v ∈ H_U,
      (∀ y ∈ L.biUnion (mcB G I {a₀}), G.Adj v y) ∨ (∀ y ∈ L.biUnion (mcB G I {a₀}), ¬G.Adj v y) := by
    intro v hvHU
    rcases (hHU_mem v).mp hvHU with hvU | ⟨hvI, hvsub⟩
    · by_cases hv0 : v = a₀
      · subst v; left; intro y hy
        obtain ⟨b, _, hyB⟩ := Finset.mem_biUnion.mp hy
        exact (mc_adj_of_mem_M ((mem_mcB.mp hyB).2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a₀))).symm
      · right; intro y hy hvy
        obtain ⟨b, hbL, hyB⟩ := Finset.mem_biUnion.mp hy
        have hmem : v ∈ indepNbhd G I y := mem_indepNbhd.mpr ⟨hUI hvU, hvy.symm⟩
        rw [(mem_mcB.mp hyB).2, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with hvb | hv0'
        · exact (Finset.mem_sdiff.mp hbL).2 (hvb ▸ hvU)
        · exact hv0 hv0'
    · by_cases hv3 : (indepNbhd G I v).card = 3
      · by_cases ha0v : a₀ ∈ indepNbhd G I v
        · left; intro y hy
          obtain ⟨b, hbL, hyB⟩ := Finset.mem_biUnion.mp hy
          exact ((hmcB_adj_z hbL hyB hvI hv3).1 ha0v).symm
        · right; intro y hy hvy
          obtain ⟨b, hbL, hyB⟩ := Finset.mem_biUnion.mp hy
          exact (hmcB_adj_z hbL hyB hvI hv3).2 ha0v hvy.symm
      · by_cases hall : ∀ y ∈ L.biUnion (mcB G I {a₀}), G.Adj v y
        · exact Or.inl hall
        · by_cases hnone : ∀ y ∈ L.biUnion (mcB G I {a₀}), ¬G.Adj v y
          · exact Or.inr hnone
          · exfalso
            push Not at hall hnone
            obtain ⟨y₂, hy2F, hnv2⟩ := hall
            obtain ⟨y₁, hy1F, hv1⟩ := hnone
            obtain ⟨b₁, hb1L, hy1B⟩ := Finset.mem_biUnion.mp hy1F
            obtain ⟨b₂, hb2L, hy2B⟩ := Finset.mem_biUnion.mp hy2F
            have hv_le2 : (indepNbhd G I v).card ≤ 2 := by have := hle3 v hvI; omega
            have hb1I := (Finset.mem_sdiff.mp hb1L).1
            have hb2I := (Finset.mem_sdiff.mp hb2L).1
            have hb1a0 : b₁ ∉ ({a₀} : Finset α) := Finset.notMem_singleton.mpr (fun h => (Finset.mem_sdiff.mp hb1L).2 (h ▸ ha₀U))
            have hb2a0 : b₂ ∉ ({a₀} : Finset α) := Finset.notMem_singleton.mpr (fun h => (Finset.mem_sdiff.mp hb2L).2 (h ▸ ha₀U))
            have hb1Mv : b₁ ∉ indepNbhd G I v := fun h => (Finset.mem_sdiff.mp hb1L).2 (hvsub h)
            have hb2Mv : b₂ ∉ indepNbhd G I v := fun h => (Finset.mem_sdiff.mp hb2L).2 (hvsub h)
            by_cases hsub0 : indepNbhd G I v ⊆ {a₀}
            · exact mc_no_split_of_Mq_sub_T ht5 hIind hb1I hb2I hb1a0 hb2a0 hy1B hy2B hvI hsub0 hzStarI
                (fun h => (Finset.mem_sdiff.mp hb1L).2 (hzStarU h))
                (fun h => (Finset.mem_sdiff.mp hb2L).2 (hzStarU h))
                hu1MzS hu2MzS (by simp [hu1ne0]) (by simp [hu2ne0]) hu12
                ((hmcB_adj_z hb1L hy1B hzStarI hzStar3).1 ha0zStar)
                ((hmcB_adj_z hb2L hy2B hzStarI hzStar3).1 ha0zStar) hv1 hnv2
            · obtain ⟨c, hcMv, hcne0⟩ := Finset.not_subset.mp hsub0
              simp only [Finset.mem_singleton] at hcne0
              have hcU : c ∈ U := hvsub hcMv
              have hMv_cases : indepNbhd G I v = {c} ∨ indepNbhd G I v = {a₀, c} := by
                by_cases hv1c : (indepNbhd G I v).card = 1
                · obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hv1c
                  have hcw : c = w := by simpa [hw] using hcMv
                  exact Or.inl (hw.trans (by rw [hcw]))
                · have hv2c : (indepNbhd G I v).card = 2 := by have := hMge1 v hvI; omega
                  by_cases ha0Mv : a₀ ∈ indepNbhd G I v
                  · right; symm
                    exact Finset.eq_of_subset_of_card_le (Finset.insert_subset ha0Mv (Finset.singleton_subset_iff.mpr hcMv))
                      (by rw [Finset.card_pair (Ne.symm hcne0), hv2c])
                  · -- `|M v| = 2`, `a₀ ∉ M v`, so `M v ∩ M y₁ = ∅` and `∆ = 4`, contradicting `v ~ y₁`!
                    exfalso
                    obtain ⟨hy1I, hMy1⟩ := mem_mcB.mp hy1B
                    have hdisj : Disjoint (indepNbhd G I v) (indepNbhd G I y₁) := by
                      rw [Finset.disjoint_left, hMy1]; intro w hw1 hw2
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hw2
                      rcases hw2 with rfl | rfl
                      · exact hb1Mv hw1
                      · exact ha0Mv hw1
                    have hy1c : (indepNbhd G I y₁).card = 2 := by
                      rw [hMy1, Finset.card_pair (fun h => hb1a0 (by simp [h]))]
                    exact mc_not_adj_of_symmDiff_ge4 ht5 hIind hvI hy1I (by
                      rw [Finset.sdiff_eq_self_of_disjoint hdisj, Finset.sdiff_eq_self_of_disjoint hdisj.symm,
                        hv2c, hy1c]) hv1
              by_cases hcD : c ∈ D
              · -- Case (i): `c ∈ D`, pick `z' ∈ {z₁, z₂, z₃}` with `M z' = U.erase c` (`a₀ ∈ M z'`, `c ∉ M z'`)!
                have hpick : ∃ z' : α, z' ∉ I ∧ (indepNbhd G I z').card = 3 ∧ indepNbhd G I z' = U.erase c := by
                  simp only [D, Finset.mem_insert, Finset.mem_singleton] at hcD
                  rcases hcD with rfl | rfl | rfl
                  · exact ⟨z₁, hz1I, (hS3_spec z₁ hz1S).1, hMz1⟩
                  · exact ⟨z₂, hz2I, (hS3_spec z₂ hz2S).1, hMz2⟩
                  · exact ⟨z₃, hz3I, (hS3_spec z₃ hz3S).1, hMz3⟩
                obtain ⟨z', hz'I, hz'3, hMz'⟩ := hpick
                have ha0z' : a₀ ∈ indepNbhd G I z' := by rw [hMz']; exact Finset.mem_erase.mpr ⟨Ne.symm hcne0, ha₀U⟩
                have hcz' : c ∉ indepNbhd G I z' := by rw [hMz']; exact Finset.notMem_erase c U
                have hz'U : indepNbhd G I z' ⊆ U := hS3_subU z' hz'I hz'3
                have hy1z' : G.Adj y₁ z' := (hmcB_adj_z hb1L hy1B hz'I hz'3).1 ha0z'
                have hy2z' : G.Adj y₂ z' := (hmcB_adj_z hb2L hy2B hz'I hz'3).1 ha0z'
                have her2 : ((indepNbhd G I z').erase a₀).card = 2 := by rw [Finset.card_erase_of_mem ha0z', hz'3]
                obtain ⟨w₁, hw1er, w₂, hw2er, hw12⟩ := exists_two_of_card_ge2 (by omega : 2 ≤ ((indepNbhd G I z').erase a₀).card)
                have hw1Mz' := Finset.mem_of_mem_erase hw1er
                have hw2Mz' := Finset.mem_of_mem_erase hw2er
                have hw1ne0 : w₁ ≠ a₀ := Finset.ne_of_mem_erase hw1er
                have hw2ne0 : w₂ ≠ a₀ := Finset.ne_of_mem_erase hw2er
                have hw1nec : w₁ ≠ c := fun h => hcz' (h ▸ hw1Mz')
                have hw2nec : w₂ ≠ c := fun h => hcz' (h ▸ hw2Mz')
                rcases hMv_cases with hMvc | hMv0c
                · -- `M v = {c}`: `v ≁ z'` (`∆ = 4`), so `{y₁; b₁, v, z' - w₁, z' - w₂}` is `no_doubleStar6`!
                  have hdisj : Disjoint (indepNbhd G I v) (indepNbhd G I z') := by rw [hMvc]; simp [hcz']
                  have hnvz' : ¬G.Adj v z' := mc_not_adj_of_symmDiff_ge4 ht5 hIind hvI hz'I (by
                    rw [Finset.sdiff_eq_self_of_disjoint hdisj, Finset.sdiff_eq_self_of_disjoint hdisj.symm,
                      hMvc, Finset.card_singleton, hz'3])
                  obtain ⟨hy1I, hMy1⟩ := mem_mcB.mp hy1B
                  have hw1I : w₁ ∈ I := (mem_indepNbhd.mp hw1Mz').1
                  have hw2I : w₂ ∈ I := (mem_indepNbhd.mp hw2Mz').1
                  have hb1w1 : b₁ ≠ w₁ := fun h => (Finset.mem_sdiff.mp hb1L).2 (h ▸ hz'U hw1Mz')
                  have hb1w2 : b₁ ≠ w₂ := fun h => (Finset.mem_sdiff.mp hb1L).2 (h ▸ hz'U hw2Mz')
                  have hvz'_ne : v ≠ z' := fun h => hcz' (h ▸ hcMv)
                  exact no_doubleStar6 ht5 hy1z'
                    (mc_adj_of_mem_M (hMy1.symm ▸ Finset.mem_insert_self b₁ {a₀})) hv1.symm
                    (mc_adj_of_mem_M hw1Mz') (mc_adj_of_mem_M hw2Mz')
                    (fun h => mc_not_adj_of_not_mem_M hb1I hb1Mv h.symm)
                    (hIind hw1I hw2I hw12)
                    (fun h => mc_not_adj_of_not_mem_M hb1I (fun h' => (Finset.mem_sdiff.mp hb1L).2 (hz'U h')) h.symm)
                    hnvz'
                    (mc_not_adj_of_not_mem_M hw1I (by rw [hMy1]; simp [hb1w1.symm, hw1ne0]))
                    (mc_not_adj_of_not_mem_M hw2I (by rw [hMy1]; simp [hb1w2.symm, hw2ne0]))
                    (hIind hb1I hw1I hb1w1) (hIind hb1I hw2I hb1w2)
                    (mc_not_adj_of_not_mem_M hw1I (by rw [hMvc]; simp [hw1nec]))
                    (mc_not_adj_of_not_mem_M hw2I (by rw [hMvc]; simp [hw2nec]))
                    (fun h => hvI (h ▸ hb1I)) hw12
                    (fun h => hz'I (h ▸ hb1I)) hvz'_ne
                    (fun h => hy1I (h ▸ hw1I)) (fun h => hy1I (h ▸ hw2I))
                    hb1w1 hb1w2 (fun h => hvI (h ▸ hw1I)) (fun h => hvI (h ▸ hw2I))
                · -- `M v = {a₀, c}`: `v ~ z'` (shared `a₀, ∆ = 3`), killed by `mc_no_split_via_third_z`!
                  have hdiff2 : (indepNbhd G I z' \ {a₀}).card = 2 := by
                    have := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr ha0z')
                    rw [Finset.card_singleton, hz'3] at this; omega
                  have hsd := mc_symmDiff_insert_sub (Finset.singleton_subset_iff.mpr ha0z') hcz' hdiff2
                  rw [show insert c ({a₀} : Finset α) = {a₀, c} from Finset.pair_comm c a₀, ← hMv0c] at hsd
                  have hvz' : G.Adj v z' := mc_adj_of_symmDiff_three ht5 hIind hvI hz'I
                    ⟨a₀, Finset.mem_inter.mpr ⟨hMv0c.symm ▸ Finset.mem_insert_self a₀ {c}, ha0z'⟩⟩ (by omega)
                  exact mc_no_split_via_third_z ht5 hIind hb2I hb2a0 hy2B hvI hz'I
                    (fun h => (Finset.mem_sdiff.mp hb2L).2 (hz'U h)) hb2Mv
                    hcMv hcz' (by simp [hcne0]) hw1Mz'
                    (by rw [hMv0c]; simp [hw1ne0, hw1nec]) (by simp [hw1ne0]) hvz' hy2z' hnv2
              · -- Case (ii): `c ∉ D`, so `c = d₀`, hence `a₀ ∈ D`! Pick `z'` with `M z' = U.erase a₀` (`c ∈ M z'`, `y₁ ≁ z'`)!
                have hceqd0 : c = d₀ := by
                  have hmem : c ∈ U \ D := Finset.mem_sdiff.mpr ⟨hcU, hcD⟩
                  rw [hd₀_eq, Finset.mem_singleton] at hmem; exact hmem
                have ha0D : a₀ ∈ D := by
                  by_contra ha0notD
                  have hmem : a₀ ∈ U \ D := Finset.mem_sdiff.mpr ⟨ha₀U, ha0notD⟩
                  rw [hd₀_eq, Finset.mem_singleton] at hmem; exact hcne0 (hceqd0.trans hmem.symm)
                have hpick : ∃ z' : α, z' ∉ I ∧ (indepNbhd G I z').card = 3 ∧ indepNbhd G I z' = U.erase a₀ := by
                  simp only [D, Finset.mem_insert, Finset.mem_singleton] at ha0D
                  rcases ha0D with rfl | rfl | rfl
                  · exact ⟨z₁, hz1I, (hS3_spec z₁ hz1S).1, hMz1⟩
                  · exact ⟨z₂, hz2I, (hS3_spec z₂ hz2S).1, hMz2⟩
                  · exact ⟨z₃, hz3I, (hS3_spec z₃ hz3S).1, hMz3⟩
                obtain ⟨z', hz'I, hz'3, hMz'⟩ := hpick
                have ha0notz' : a₀ ∉ indepNbhd G I z' := by rw [hMz']; exact Finset.notMem_erase a₀ U
                have hcz' : c ∈ indepNbhd G I z' := by rw [hMz']; exact Finset.mem_erase.mpr ⟨hcne0, hcU⟩
                have hz'U : indepNbhd G I z' ⊆ U := hS3_subU z' hz'I hz'3
                have hny1z' : ¬G.Adj y₁ z' := (hmcB_adj_z hb1L hy1B hz'I hz'3).2 ha0notz'
                have her2 : ((indepNbhd G I z').erase c).card = 2 := by rw [Finset.card_erase_of_mem hcz', hz'3]
                obtain ⟨w₁, hw1er, w₂, hw2er, hw12⟩ := exists_two_of_card_ge2 (by omega : 2 ≤ ((indepNbhd G I z').erase c).card)
                have hw1Mz' := Finset.mem_of_mem_erase hw1er
                have hw2Mz' := Finset.mem_of_mem_erase hw2er
                have hw1nec : w₁ ≠ c := Finset.ne_of_mem_erase hw1er
                have hw2nec : w₂ ≠ c := Finset.ne_of_mem_erase hw2er
                have hw1ne0 : w₁ ≠ a₀ := fun h => ha0notz' (h ▸ hw1Mz')
                have hw2ne0 : w₂ ≠ a₀ := fun h => ha0notz' (h ▸ hw2Mz')
                have hw1I : w₁ ∈ I := (mem_indepNbhd.mp hw1Mz').1
                have hw2I : w₂ ∈ I := (mem_indepNbhd.mp hw2Mz').1
                have hcI : c ∈ I := hUI hcU
                obtain ⟨hy1I, hMy1⟩ := mem_mcB.mp hy1B
                have hb1w1 : b₁ ≠ w₁ := fun h => (Finset.mem_sdiff.mp hb1L).2 (h ▸ hz'U hw1Mz')
                have hb1w2 : b₁ ≠ w₂ := fun h => (Finset.mem_sdiff.mp hb1L).2 (h ▸ hz'U hw2Mz')
                have hw1notMv : w₁ ∉ indepNbhd G I v := by
                  rcases hMv_cases with h | h <;> rw [h] <;> simp [hw1nec, hw1ne0]
                have hw2notMv : w₂ ∉ indepNbhd G I v := by
                  rcases hMv_cases with h | h <;> rw [h] <;> simp [hw2nec, hw2ne0]
                have hkill_adj : G.Adj v z' → False := fun hvz' =>
                  no_broom6_of_tree_le_five ht5
                    (mc_adj_of_mem_M (hMy1.symm ▸ Finset.mem_insert_self b₁ {a₀})).symm hv1.symm hvz'
                    (mc_adj_of_mem_M hw1Mz') (mc_adj_of_mem_M hw2Mz')
                    (fun h => mc_not_adj_of_not_mem_M hb1I hb1Mv h.symm)
                    (fun h => mc_not_adj_of_not_mem_M hb1I (fun h' => (Finset.mem_sdiff.mp hb1L).2 (hz'U h')) h.symm)
                    (hIind hb1I hw1I hb1w1) (hIind hb1I hw2I hb1w2)
                    hny1z'
                    (mc_not_adj_of_not_mem_M hw1I (by rw [hMy1]; simp [hb1w1.symm, hw1ne0]))
                    (mc_not_adj_of_not_mem_M hw2I (by rw [hMy1]; simp [hb1w2.symm, hw2ne0]))
                    (mc_not_adj_of_not_mem_M hw1I hw1notMv) (mc_not_adj_of_not_mem_M hw2I hw2notMv)
                    (hIind hw1I hw2I hw12)
                    (fun h => hvI (h ▸ hb1I)) (fun h => hz'I (h ▸ hb1I)) hb1w1 hb1w2
                    (fun h => (Finset.mem_sdiff.mp hb1L).2 (hz'U (h ▸ (hMy1.symm ▸ Finset.mem_insert_self b₁ {a₀}))))
                    (fun h => hy1I (h ▸ hw1I)) (fun h => hy1I (h ▸ hw2I))
                    (fun h => hvI (h ▸ hw1I)) (fun h => hvI (h ▸ hw2I)) hw12
                rcases hMv_cases with hMvc | hMv0c
                · by_cases hvz' : G.Adj v z'
                  · exact hkill_adj hvz'
                  · have hy1z'_ne : y₁ ≠ z' := fun h =>
                      (Finset.mem_sdiff.mp hb1L).2 (hz'U (h ▸ (hMy1.symm ▸ Finset.mem_insert_self b₁ {a₀})))
                    have hvz'_ne : v ≠ z' := fun h => hw1notMv (h ▸ hw1Mz')
                    exact no_broom6_of_tree_le_five ht5
                      hv1.symm (mc_adj_of_mem_M hcMv) (mc_adj_of_mem_M hcz').symm
                      (mc_adj_of_mem_M hw1Mz') (mc_adj_of_mem_M hw2Mz')
                      (mc_not_adj_of_not_mem_M hcI (by
                        rw [hMy1, Finset.mem_insert, Finset.mem_singleton]
                        rintro (h | h)
                        · exact (Finset.mem_sdiff.mp hb1L).2 (h ▸ hcU)
                        · exact hcne0 h))
                      hny1z'
                      (mc_not_adj_of_not_mem_M hw1I (by rw [hMy1]; simp [hb1w1.symm, hw1ne0]))
                      (mc_not_adj_of_not_mem_M hw2I (by rw [hMy1]; simp [hb1w2.symm, hw2ne0]))
                      hvz'
                      (mc_not_adj_of_not_mem_M hw1I hw1notMv) (mc_not_adj_of_not_mem_M hw2I hw2notMv)
                      (hIind hcI hw1I hw1nec.symm) (hIind hcI hw2I hw2nec.symm) (hIind hw1I hw2I hw12)
                      (fun h => hy1I (h ▸ hcI)) hy1z'_ne
                      (fun h => hy1I (h ▸ hw1I)) (fun h => hy1I (h ▸ hw2I))
                      hvz'_ne (fun h => hvI (h ▸ hw1I)) (fun h => hvI (h ▸ hw2I))
                      hw1nec.symm hw2nec.symm hw12
                · have hdiff2 : (indepNbhd G I z' \ {c}).card = 2 := by
                    have := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hcz')
                    rw [Finset.card_singleton, hz'3] at this; omega
                  have hsd := mc_symmDiff_insert_sub (Finset.singleton_subset_iff.mpr hcz') ha0notz' hdiff2
                  rw [← hMv0c] at hsd
                  exact hkill_adj (mc_adj_of_symmDiff_three ht5 hIind hvI hz'I
                    ⟨c, Finset.mem_inter.mpr ⟨hcMv, hcz'⟩⟩ (by omega))
  have hUsubHU : U ⊆ H_U := fun a ha => (hHU_mem a).mpr (Or.inl ha)
  have hH5_card : 2 ≤ H_U.card := by have := Finset.card_le_card hUsubHU; omega
  have hH5_conn : (G.induce (H_U : Set α)).Connected := by
    have hd0HU : d₀ ∈ H_U := hUsubHU hd₀U
    have hz1HU : z₁ ∈ H_U := (hHU_mem z₁).mpr (Or.inr ⟨hz1I, (hS3_spec z₁ hz1S).2⟩)
    have hz2HU : z₂ ∈ H_U := (hHU_mem z₂).mpr (Or.inr ⟨hz2I, (hS3_spec z₂ hz2S).2⟩)
    have hd0z1 : d₀ ∈ indepNbhd G I z₁ := by
      rw [hMz1]; exact Finset.mem_erase.mpr ⟨fun h => hd₀notD (by simp [D, h]), hd₀U⟩
    have hd0z2 : d₀ ∈ indepNbhd G I z₂ := by
      rw [hMz2]; exact Finset.mem_erase.mpr ⟨fun h => hd₀notD (by simp [D, h]), hd₀U⟩
    have hz1_d0 : (G.induce (H_U : Set α)).Reachable ⟨z₁, hz1HU⟩ ⟨d₀, hd0HU⟩ :=
      SimpleGraph.Adj.reachable (show G.Adj z₁ d₀ from mc_adj_of_mem_M hd0z1)
    have hz2_d0 : (G.induce (H_U : Set α)).Reachable ⟨z₂, hz2HU⟩ ⟨d₀, hd0HU⟩ :=
      SimpleGraph.Adj.reachable (show G.Adj z₂ d₀ from mc_adj_of_mem_M hd0z2)
    have hU_reach : ∀ a (ha : a ∈ U), (G.induce (H_U : Set α)).Reachable ⟨a, hUsubHU ha⟩ ⟨d₀, hd0HU⟩ := by
      intro a ha
      by_cases h1 : a = d₁
      · have hadj : G.Adj a z₂ := (mc_adj_of_mem_M (hMz2.symm ▸ Finset.mem_erase.mpr ⟨h1 ▸ hd12, ha⟩)).symm
        exact (SimpleGraph.Adj.reachable (show (G.induce (H_U : Set α)).Adj ⟨a, hUsubHU ha⟩ ⟨z₂, hz2HU⟩ from hadj)).trans hz2_d0
      · have hadj : G.Adj a z₁ := (mc_adj_of_mem_M (hMz1.symm ▸ Finset.mem_erase.mpr ⟨h1, ha⟩)).symm
        exact (SimpleGraph.Adj.reachable (show (G.induce (H_U : Set α)).Adj ⟨a, hUsubHU ha⟩ ⟨z₁, hz1HU⟩ from hadj)).trans hz1_d0
    refine mc_connected_of_reach G H_U d₀ hd0HU fun v hv => ?_
    rcases (hHU_mem v).mp hv with hvU | ⟨hvI, hvsub⟩
    · exact hU_reach v hvU
    · obtain ⟨a, haM⟩ := Finset.card_pos.mp (by have := hMge1 v hvI; omega : 0 < (indepNbhd G I v).card)
      have hadj : G.Adj v a := mc_adj_of_mem_M haM
      exact (SimpleGraph.Adj.reachable (show (G.induce (H_U : Set α)).Adj ⟨v, hv⟩ ⟨a, hUsubHU (hvsub haM)⟩ from
        hadj)).trans (hU_reach a (hvsub haM))
  exact k3_fan_kill_of_anchored_leaves G h3 hmin I {a₀} L hIind hImax Finset.sdiff_subset
    (Finset.disjoint_left.mpr fun b hbL hba => (Finset.mem_sdiff.mp hbL).2 (Finset.mem_singleton.mp hba ▸ ha₀U))
    hLne hH1_ne hH1_b_nbhd hH2_join hH2_isol hH3_cross hH3_alpha hH4_mod hH5_card hH5_conn

/-! ### Section 5: Corollary 2.4 — Case 9 (`m = 3`, `|ℱ₃| = 1`, `|I| ≥ 6`) -/

/-- **Case 9 (`m = 3`, `|ℱ₃| = 1`, `|I| ≥ 6`)**:
Every 3-connected `tree(G) ≤ 5` minimal counterexample falling in the Single 3-set branch
(`∀ x ∉ I, |M x| ≤ 3`, `|ℱ₃| = 1`) has a Hamiltonian path via `k3_twoPureS1_reduction` or
`k3_fan_kill_of_anchored_leaves`! -/
theorem k3_case9_hasHamiltonianPath
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α)
    (h3 : 3 ≤ vertexConnectivity G)
    (ht5 : largestInducedTreeSize G ≤ 5)
    (hmin : ∀ W : Finset α, W.card < Fintype.card α →
      3 ≤ vertexConnectivity (G.induce (W : Set α)) →
      HasHamiltonianPath (G.induce (W : Set α)))
    (I : Finset α) (hIind : G.IsIndepSet (I : Set α))
    (hImax : ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ I.card)
    (hI6 : 6 ≤ I.card)
    (hle3 : ∀ x : α, x ∉ I → (indepNbhd G I x).card ≤ 3)
    (hF3_eq1 : (((Finset.univ \ I).filter (fun x => (indepNbhd G I x).card = 3)).image (indepNbhd G I)).card = 1) :
    HasHamiltonianPath G := by
  classical
  have hconn : G.Connected := connected_of_one_le_vertexConnectivity (by omega)
  let S₃ : Finset α := (Finset.univ \ I).filter (fun x => (indepNbhd G I x).card = 3)
  have hMge1 : ∀ v : α, v ∉ I → 1 ≤ (indepNbhd G I v).card :=
    fun v hv => (indepNbhd_card_bounds ht5 hIind hImax hv).1
  obtain ⟨A, hF3_eq⟩ := Finset.card_eq_one.mp hF3_eq1
  have hA_in : A ∈ S₃.image (indepNbhd G I) := hF3_eq.symm ▸ Finset.mem_singleton_self A
  obtain ⟨z₀, hz₀S, hMz₀⟩ := Finset.mem_image.mp hA_in
  have hz₀I : z₀ ∉ I := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz₀S).1).2
  have hz₀3 : (indepNbhd G I z₀).card = 3 := (Finset.mem_filter.mp hz₀S).2
  have hA3 : A.card = 3 := hMz₀ ▸ hz₀3
  have hAI : A ⊆ I := fun a ha => (mem_indepNbhd.mp (hMz₀.symm ▸ ha)).1
  have hS3_eqA : ∀ z : α, z ∉ I → (indepNbhd G I z).card = 3 → indepNbhd G I z = A := by
    intro z hzI hz3
    have hmem : indepNbhd G I z ∈ S₃.image (indepNbhd G I) :=
      Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzI⟩, hz3⟩, rfl⟩
    rw [hF3_eq, Finset.mem_singleton] at hmem; exact hmem
  let L : Finset α := I \ A
  have hL_ge2 : 2 ≤ L.card := by have := Finset.card_sdiff_add_card_eq_card hAI; dsimp only [L]; omega
  let B2 (b : α) : Finset α := Finset.univ.filter
    (fun y => y ∉ I ∧ (indepNbhd G I y).card = 2 ∧ b ∈ indepNbhd G I y ∧ (indepNbhd G I y).erase b ⊆ A)
  have hclass : ∀ v : α, v ∉ I → ¬indepNbhd G I v ⊆ A → ∃ b ∈ L, v ∈ mcS1 G I b ∨ v ∈ B2 b := by
    intro v hvI hv_notA
    obtain ⟨b, hbL, hS1 | hB⟩ := outside_vertex_classification hconn ht5 hIind hImax (m := 3)
      (by omega) hle3 ⟨z₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz₀I, hz₀3⟩⟩
      (fun a ha => ⟨z₀, hz₀I, hz₀3, hMz₀.symm ▸ ha⟩)
      (fun z hzI hz3 => (hS3_eqA z hzI hz3).subset) hvI hv_notA
    · exact ⟨b, hbL, Or.inl hS1⟩
    · exact ⟨b, hbL, Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvI, hB⟩)⟩
  have hB2_pair : ∀ b ∈ L, ∀ y ∈ B2 b, ∃ a ∈ A, indepNbhd G I y = {a, b} := by
    intro b _ y hy
    have ⟨_, hy2, hbMy, herA⟩ := (Finset.mem_filter.mp hy).2
    have h1 : ((indepNbhd G I y).erase b).card = 1 := by rw [Finset.card_erase_of_mem hbMy, hy2]
    obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp h1
    have ha_in : a ∈ (indepNbhd G I y).erase b := ha_eq.symm ▸ Finset.mem_singleton_self a
    refine ⟨a, herA ha_in, ?_⟩
    rw [← Finset.insert_erase hbMy, ha_eq, Finset.pair_comm]
  have hB2_adj_S3 : ∀ b ∈ L, ∀ y ∈ B2 b, ∀ z : α, z ∉ I → (indepNbhd G I z).card = 3 → G.Adj y z := by
    intro b hbL y hy z hzI hz3
    have hyI := (Finset.mem_filter.mp hy).2.1
    obtain ⟨a, haA, hMy⟩ := hB2_pair b hbL y hy
    have hMz := hS3_eqA z hzI hz3
    have haMz : a ∈ indepNbhd G I z := hMz.symm ▸ haA
    have hbMz : b ∉ indepNbhd G I z := by rw [hMz]; exact (Finset.mem_sdiff.mp hbL).2
    have hdiff2 : (indepNbhd G I z \ {a}).card = 2 := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr haMz)
      rw [Finset.card_singleton, hz3] at this; omega
    have hsd := mc_symmDiff_insert_sub (Finset.singleton_subset_iff.mpr haMz) hbMz hdiff2
    rw [show insert b ({a} : Finset α) = {a, b} from Finset.pair_comm b a, ← hMy] at hsd
    exact mc_adj_of_symmDiff_three ht5 hIind hyI hzI
      ⟨a, Finset.mem_inter.mpr ⟨hMy.symm ▸ Finset.mem_insert_self a {b}, haMz⟩⟩ (by omega)
  have hS1_no_z0 : ∀ b ∈ L, ∀ u ∈ mcS1 G I b, ¬G.Adj u z₀ := by
    intro b hbL u hu
    obtain ⟨huI, hMu⟩ := mem_mcS1.mp hu
    have hbMz0 : b ∉ indepNbhd G I z₀ := by rw [hMz₀]; exact (Finset.mem_sdiff.mp hbL).2
    have hdisj : Disjoint (indepNbhd G I u) (indepNbhd G I z₀) := by rw [hMu]; simp [hbMz0]
    exact mc_not_adj_of_symmDiff_ge4 ht5 hIind huI hz₀I (by
      rw [Finset.sdiff_eq_self_of_disjoint hdisj, Finset.sdiff_eq_self_of_disjoint hdisj.symm,
        hMu, Finset.card_singleton, hz₀3])
  have hS1_no_otherB : ∀ b ∈ L, ∀ u ∈ mcS1 G I b, ∀ b' ∈ L, b' ≠ b → ∀ y' ∈ B2 b', ¬G.Adj u y' := by
    intro b hbL u hu b' hb'L hb'b y' hy'
    have hy'I := (Finset.mem_filter.mp hy').2.1
    obtain ⟨a', ha'A, hMy'⟩ := hB2_pair b' hb'L y' hy'
    have hdiff2 : 2 ≤ (indepNbhd G I z₀ \ indepNbhd G I y').card := by
      have hsub : A.erase a' ⊆ indepNbhd G I z₀ \ indepNbhd G I y' := fun x hx => by
        have ⟨hxa', hxA⟩ := Finset.mem_erase.mp hx
        refine Finset.mem_sdiff.mpr ⟨hMz₀.symm ▸ hxA, ?_⟩
        rw [hMy']; simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h)
        · exact hxa' h
        · exact (Finset.mem_sdiff.mp hb'L).2 (h ▸ hxA)
      have hc : (A.erase a').card = 2 := by rw [Finset.card_erase_of_mem ha'A, hA3]
      exact hc ▸ Finset.card_le_card hsub
    obtain ⟨a₁, ha1, a₂, ha2, ha12⟩ := exists_two_of_card_ge2 hdiff2
    have hbMy' : b ∉ indepNbhd G I y' := by
      rw [hMy', Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h)
      · exact (Finset.mem_sdiff.mp hbL).2 (h ▸ ha'A)
      · exact hb'b h.symm
    exact mc_s1_no_other_B ht5 hIind (Finset.mem_sdiff.mp hbL).1 hu hy'I hz₀I
      (by rw [hMz₀]; exact (Finset.mem_sdiff.mp hbL).2) hbMy'
      (hB2_adj_S3 b' hb'L y' hy' z₀ hz₀I hz₀3) (hS1_no_z0 b hbL u hu) ha1 ha2 ha12
  have hS1_join_B2 : ∀ b ∈ L, ∀ u ∈ mcS1 G I b, ∀ y ∈ B2 b, G.Adj u y := by
    intro b hbL u hu y hy
    have hyI := (Finset.mem_filter.mp hy).2.1
    obtain ⟨a, haA, hMy⟩ := hB2_pair b hbL y hy
    have hdiff2 : 2 ≤ (indepNbhd G I z₀ \ indepNbhd G I y).card := by
      have hsub : A.erase a ⊆ indepNbhd G I z₀ \ indepNbhd G I y := fun x hx => by
        have ⟨hxa, hxA⟩ := Finset.mem_erase.mp hx
        refine Finset.mem_sdiff.mpr ⟨hMz₀.symm ▸ hxA, ?_⟩
        rw [hMy]; simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h)
        · exact hxa h
        · exact (Finset.mem_sdiff.mp hbL).2 (h ▸ hxA)
      have hc : (A.erase a).card = 2 := by rw [Finset.card_erase_of_mem haA, hA3]
      exact hc ▸ Finset.card_le_card hsub
    obtain ⟨a₁, ha1, a₂, ha2, ha12⟩ := exists_two_of_card_ge2 hdiff2
    exact mc_s1_adj_same_B ht5 hIind (Finset.mem_sdiff.mp hbL).1 hu hyI hz₀I
      (by rw [hMz₀]; exact (Finset.mem_sdiff.mp hbL).2)
      (hMy.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      (by rw [(Finset.mem_filter.mp hy).2.2.1])
      (hB2_adj_S3 b hbL y hy z₀ hz₀I hz₀3) (hS1_no_z0 b hbL u hu) ha1 ha2 ha12
  have hS1_no_S1_if_B : ∀ b ∈ L, ∀ b' ∈ L, b ≠ b' → (B2 b').Nonempty →
      ∀ u ∈ mcS1 G I b, ∀ u' ∈ mcS1 G I b', ¬G.Adj u u' := by
    intro b hbL b' hb'L hbb' ⟨y', hy'⟩ u hu u' hu'
    have hy'I := (Finset.mem_filter.mp hy').2.1
    obtain ⟨a', ha'A, hMy'⟩ := hB2_pair b' hb'L y' hy'
    obtain ⟨a₁, ha1er⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha'A, hA3]; omega : 0 < (A.erase a').card)
    have ha1 : a₁ ∈ indepNbhd G I z₀ \ indepNbhd G I y' := Finset.mem_sdiff.mpr
      ⟨hMz₀.symm ▸ Finset.mem_of_mem_erase ha1er, by
        rw [hMy', Finset.mem_insert, Finset.mem_singleton]; rintro (h | h)
        · exact Finset.ne_of_mem_erase ha1er h
        · exact (Finset.mem_sdiff.mp hb'L).2 (h ▸ Finset.mem_of_mem_erase ha1er)⟩
    have hbMy' : b ∉ indepNbhd G I y' := by
      rw [hMy', Finset.mem_insert, Finset.mem_singleton]; rintro (h | h)
      · exact (Finset.mem_sdiff.mp hbL).2 (h ▸ ha'A)
      · exact hbb' h
    exact mc_s1_no_S1_via_P6 ht5 hIind (Finset.mem_sdiff.mp hbL).1 hbb' hu hu' hy'I hz₀I
      (by rw [hMz₀]; exact (Finset.mem_sdiff.mp hbL).2)
      (by rw [hMz₀]; exact (Finset.mem_sdiff.mp hb'L).2) hbMy' ha1
      (hS1_join_B2 b' hb'L u' hu' y' hy') (hB2_adj_S3 b' hb'L y' hy' z₀ hz₀I hz₀3)
      (hS1_no_otherB b hbL u hu b' hb'L hbb'.symm y' hy')
      (hS1_no_z0 b hbL u hu) (hS1_no_z0 b' hb'L u' hu')
  -- Helper: whenever ANOTHER leaf `b₂ ≠ b₁` has `y₂ ∈ B2 b₂`, `S₁(b₁)` has ZERO edges to `S_A`!
  have hS1_no_SA_of_other_B : ∀ {b₁ b₂ : α}, b₁ ∈ L → b₂ ∈ L → b₁ ≠ b₂ → (B2 b₂).Nonempty →
      ∀ u ∈ mcS1 G I b₁, ∀ q : α, q ∉ I → indepNbhd G I q ⊆ A → ¬G.Adj u q := by
    intro b₁ b₂ hb1L hb2L hb12 ⟨y₂, hy2⟩ u hu q hqI hMqA huq
    obtain ⟨huI, hMu⟩ := mem_mcS1.mp hu
    have hb1I := (Finset.mem_sdiff.mp hb1L).1
    have hb2I := (Finset.mem_sdiff.mp hb2L).1
    have hb1A := (Finset.mem_sdiff.mp hb1L).2
    have hb2A := (Finset.mem_sdiff.mp hb2L).2
    have hb1Mq : b₁ ∉ indepNbhd G I q := fun h => hb1A (hMqA h)
    have hb2Mq : b₂ ∉ indepNbhd G I q := fun h => hb2A (hMqA h)
    have hdisj : Disjoint (indepNbhd G I u) (indepNbhd G I q) := by rw [hMu]; simp [hb1Mq]
    have hsd := mc_ut2_adj ht5 hIind huI hqI huq.ne huq
    rw [Finset.sdiff_eq_self_of_disjoint hdisj, Finset.sdiff_eq_self_of_disjoint hdisj.symm,
      hMu, Finset.card_singleton] at hsd
    have hq_ge1 := hMge1 q hqI
    by_cases hq1 : (indepNbhd G I q).card = 1
    · have hsub : indepNbhd G I q ⊆ indepNbhd G I z₀ := hMz₀.symm ▸ hMqA
      have hdiff2 : 2 ≤ (indepNbhd G I z₀ \ indepNbhd G I q).card := by
        have := Finset.card_sdiff_add_card_eq_card hsub; omega
      obtain ⟨a₁, ha1, a₂, ha2, ha12⟩ := exists_two_of_card_ge2 hdiff2
      exact mc_s1_no_q_of_diff2 ht5 hIind hb1I hu hqI hz₀I
        (by rw [hMz₀]; exact hb1A) hsub (Finset.card_pos.mp (by omega)) ha1 ha2 ha12
        (hS1_no_z0 b₁ hb1L u hu) huq
    · have hq2 : (indepNbhd G I q).card = 2 := by omega
      have hy2I := (Finset.mem_filter.mp hy2).2.1
      obtain ⟨a₀, ha0A, hMy2⟩ := hB2_pair b₂ hb2L y₂ hy2
      have hy2z0 : G.Adj y₂ z₀ := hB2_adj_S3 b₂ hb2L y₂ hy2 z₀ hz₀I hz₀3
      have hnuz0 : ¬G.Adj u z₀ := hS1_no_z0 b₁ hb1L u hu
      have hnuy2 : ¬G.Adj u y₂ := hS1_no_otherB b₁ hb1L u hu b₂ hb2L hb12.symm y₂ hy2
      have hb1u : G.Adj b₁ u := (mc_adj_of_mem_M (hMu.symm ▸ Finset.mem_singleton_self b₁)).symm
      have hy2b2 : G.Adj y₂ b₂ := mc_adj_of_mem_M (hMy2.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₂))
      have hnb1q : ¬G.Adj b₁ q := fun h => mc_not_adj_of_not_mem_M hb1I hb1Mq h.symm
      have hnb1z0 : ¬G.Adj b₁ z₀ := fun h => mc_not_adj_of_not_mem_M hb1I (by rw [hMz₀]; exact hb1A) h.symm
      have hnb1y2 : ¬G.Adj b₁ y₂ := fun h => mc_not_adj_of_not_mem_M hb1I (by
        rw [hMy2, Finset.mem_insert, Finset.mem_singleton]; rintro (h' | h')
        · exact hb1A (h' ▸ ha0A)
        · exact hb12 h') h.symm
      have hnqb2 : ¬G.Adj q b₂ := mc_not_adj_of_not_mem_M hb2I hb2Mq
      have hnz0b2 : ¬G.Adj z₀ b₂ := mc_not_adj_of_not_mem_M hb2I (by rw [hMz₀]; exact hb2A)
      have hnub2 : ¬G.Adj u b₂ := mc_not_adj_of_not_mem_M hb2I (by rw [hMu]; simp [hb12.symm])
      have huz0_ne : u ≠ z₀ := fun h => hb1A (hMz₀ ▸ (h ▸ (hMu.symm ▸ Finset.mem_singleton_self b₁)))
      have huy2_ne : u ≠ y₂ := fun h => hb12 (by
        have : b₁ ∈ indepNbhd G I y₂ := h ▸ (hMu.symm ▸ Finset.mem_singleton_self b₁)
        rw [hMy2, Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h' | h'
        · exact (hb1A (h' ▸ ha0A)).elim
        · exact h')
      have hqy2_ne : q ≠ y₂ := fun h => hb2Mq (h ▸ (hMy2.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₂)))
      by_cases ha0Mq : a₀ ∈ indepNbhd G I q
      · -- `a₀ ∈ M q`: let `c₁` be the other vertex of `M q` and `c₂` the remaining vertex of `A`!
        have her1 : ((indepNbhd G I q).erase a₀).card = 1 := by rw [Finset.card_erase_of_mem ha0Mq, hq2]
        obtain ⟨c₁, hc1_eq⟩ := Finset.card_eq_one.mp her1
        have hc1_er : c₁ ∈ (indepNbhd G I q).erase a₀ := hc1_eq.symm ▸ Finset.mem_singleton_self c₁
        have hc1Mq : c₁ ∈ indepNbhd G I q := Finset.mem_of_mem_erase hc1_er
        have hc1ne0 : c₁ ≠ a₀ := Finset.ne_of_mem_erase hc1_er
        have hc1A : c₁ ∈ A := hMqA hc1Mq
        have hc1I : c₁ ∈ I := hAI hc1A
        have hc1b1 : c₁ ≠ b₁ := fun h => hb1A (h ▸ hc1A)
        have hc1b2 : c₁ ≠ b₂ := fun h => hb2A (h ▸ hc1A)
        have hc1noty2 : c₁ ∉ indepNbhd G I y₂ := by rw [hMy2]; simp [hc1ne0, hc1b2]
        have hdiff1 : (A \ indepNbhd G I q).card = 1 := by
          have := Finset.card_sdiff_add_card_eq_card hMqA; omega
        obtain ⟨c₂, hc2_eq⟩ := Finset.card_eq_one.mp hdiff1
        have hc2_in : c₂ ∈ A \ indepNbhd G I q := hc2_eq.symm ▸ Finset.mem_singleton_self c₂
        have hc2A := (Finset.mem_sdiff.mp hc2_in).1
        have hc2Mq := (Finset.mem_sdiff.mp hc2_in).2
        have hc2I : c₂ ∈ I := hAI hc2A
        have hc2ne0 : c₂ ≠ a₀ := fun h => hc2Mq (h ▸ ha0Mq)
        have hc2b2 : c₂ ≠ b₂ := fun h => hb2A (h ▸ hc2A)
        have hc2b1 : c₂ ≠ b₁ := fun h => hb1A (h ▸ hc2A)
        have hc2noty2 : c₂ ∉ indepNbhd G I y₂ := by rw [hMy2]; simp [hc2ne0, hc2b2]
        by_cases hqy2 : G.Adj q y₂
        · exact no_subdividedClaw6_of_tree_le_five ht5
            (mc_adj_of_mem_M hc1Mq) huq.symm hqy2 hb1u.symm hy2b2
            hnuy2
            (fun h => mc_not_adj_of_not_mem_M hc1I (by rw [hMu]; simp [hc1b1]) h.symm)
            (fun h => mc_not_adj_of_not_mem_M hc1I hc1noty2 h.symm)
            (fun h => hnb1q h.symm) (hIind hc1I hb1I hc1b1)
            (fun h => hnb1y2 h.symm)
            hnqb2 (hIind hc1I hb2I hc1b2) hnub2 (hIind hb1I hb2I hb12)
            (fun h => huI (h ▸ hc1I)) (fun h => hy2I (h ▸ hc1I)) huy2_ne
            (fun h => hqI (h ▸ hb1I)) hc1b1 (fun h => hy2I (h ▸ hb1I))
            (fun h => hqI (h ▸ hb2I)) hc1b2 (fun h => huI (h ▸ hb2I)) hb12
        · by_cases hqz0 : G.Adj q z₀
          · exact no_subdividedClaw6_of_tree_le_five ht5
              (mc_adj_of_mem_M (hMz₀.symm ▸ hc2A)) hy2z0.symm hqz0.symm hy2b2 huq.symm
              (fun h => hqy2 h.symm)
              (fun h => mc_not_adj_of_not_mem_M hc2I hc2noty2 h.symm)
              (fun h => mc_not_adj_of_not_mem_M hc2I hc2Mq h.symm)
              hnz0b2 (hIind hc2I hb2I hc2b2) hnqb2
              (fun h => hnuz0 h.symm) (fun h => mc_not_adj_of_not_mem_M hc2I (by rw [hMu]; simp [hc2b1]) h.symm)
              (fun h => hnuy2 h.symm) (fun h => hnub2 h.symm)
              (fun h => hy2I (h ▸ hc2I)) (fun h => hqI (h ▸ hc2I)) hqy2_ne.symm
              (fun h => hz₀I (h ▸ hb2I)) hc2b2 (fun h => hqI (h ▸ hb2I))
              huz0_ne.symm (fun h => huI (h ▸ hc2I)) huy2_ne.symm
              (fun h => huI (h ▸ hb2I))
          · exact no_P6_of_tree_le_five ht5
              hb1u huq (mc_adj_of_mem_M hc1Mq) (mc_adj_of_mem_M (hMz₀.symm ▸ hc1A)).symm hy2z0.symm
              hnb1q (hIind hb1I hc1I hc1b1.symm) hnb1z0 hnb1y2
              (mc_not_adj_of_not_mem_M hc1I (by rw [hMu]; simp [hc1b1])) hnuz0 hnuy2
              hqz0 hqy2 (fun h => mc_not_adj_of_not_mem_M hc1I hc1noty2 h.symm)
              (fun h => hqI (h ▸ hb1I)) hc1b1.symm (fun h => hz₀I (h ▸ hb1I)) (fun h => hy2I (h ▸ hb1I))
              (fun h => huI (h ▸ hc1I)) huz0_ne huy2_ne
              (fun h => hc2Mq (h ▸ (hMz₀.symm ▸ hc2A))) hqy2_ne (fun h => hy2I (h ▸ hc1I))
      · -- `a₀ ∉ M q`: `M q` is disjoint from `M y₂`, so `q ≁ y₂` (`∆ = 4`), pick `c₁ ∈ M q`!
        have hdisj_qy2 : Disjoint (indepNbhd G I q) (indepNbhd G I y₂) := by
          rw [Finset.disjoint_left, hMy2]; intro w hw1 hw2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw2
          rcases hw2 with rfl | rfl
          · exact ha0Mq hw1
          · exact hb2Mq hw1
        have hnqy2 : ¬G.Adj q y₂ := mc_not_adj_of_symmDiff_ge4 ht5 hIind hqI hy2I (by
          rw [Finset.sdiff_eq_self_of_disjoint hdisj_qy2, Finset.sdiff_eq_self_of_disjoint hdisj_qy2.symm,
            hq2, (Finset.mem_filter.mp hy2).2.2.1])
        by_cases hqz0 : G.Adj q z₀
        · exact no_P6_of_tree_le_five ht5 hb1u huq hqz0 hy2z0.symm hy2b2
            hnb1q hnb1z0 hnb1y2 (hIind hb1I hb2I hb12)
            hnuz0 hnuy2 hnub2 hnqy2 hnqb2 hnz0b2
            (fun h => hqI (h ▸ hb1I)) (fun h => hz₀I (h ▸ hb1I)) (fun h => hy2I (h ▸ hb1I)) hb12
            huz0_ne huy2_ne (fun h => huI (h ▸ hb2I))
            hqy2_ne (fun h => hqI (h ▸ hb2I)) (fun h => hz₀I (h ▸ hb2I))
        · obtain ⟨c₁, hc1Mq⟩ := Finset.card_pos.mp (by omega : 0 < (indepNbhd G I q).card)
          have hc1A : c₁ ∈ A := hMqA hc1Mq
          have hc1I : c₁ ∈ I := hAI hc1A
          have hc1ne0 : c₁ ≠ a₀ := fun h => ha0Mq (h ▸ hc1Mq)
          have hc1b1 : c₁ ≠ b₁ := fun h => hb1A (h ▸ hc1A)
          have hc1b2 : c₁ ≠ b₂ := fun h => hb2A (h ▸ hc1A)
          have hc1noty2 : c₁ ∉ indepNbhd G I y₂ := by rw [hMy2]; simp [hc1ne0, hc1b2]
          exact no_P6_of_tree_le_five ht5
            hb1u huq (mc_adj_of_mem_M hc1Mq) (mc_adj_of_mem_M (hMz₀.symm ▸ hc1A)).symm hy2z0.symm
            hnb1q (hIind hb1I hc1I hc1b1.symm) hnb1z0 hnb1y2
            (mc_not_adj_of_not_mem_M hc1I (by rw [hMu]; simp [hc1b1])) hnuz0 hnuy2
            hqz0 hnqy2 (fun h => mc_not_adj_of_not_mem_M hc1I hc1noty2 h.symm)
            (fun h => hqI (h ▸ hb1I)) hc1b1.symm (fun h => hz₀I (h ▸ hb1I)) (fun h => hy2I (h ▸ hb1I))
            (fun h => huI (h ▸ hc1I)) huz0_ne huy2_ne
            (fun h => ha0Mq (h ▸ (hMz₀.symm ▸ ha0A))) hqy2_ne (fun h => hy2I (h ▸ hc1I))
  -- Split: either NO leaf has `B2` (two pure `S₁`-leaves → done!), or SOME `bStar ∈ L` has `(B2 bStar).Nonempty`!
  have hpure_of_empty : ∀ {b : α}, b ∈ L → B2 b = ∅ →
      ∀ x : α, x ∉ I → G.Adj x b → indepNbhd G I x = {b} := by
    intro b hbL hBe x hxI hxb
    have hbI := (Finset.mem_sdiff.mp hbL).1
    have hbA := (Finset.mem_sdiff.mp hbL).2
    have hbMx : b ∈ indepNbhd G I x := mem_indepNbhd.mpr ⟨hbI, hxb⟩
    obtain ⟨b', hb'L, hxS | hxB⟩ := hclass x hxI (fun h => hbA (h hbMx))
    · have hMx := (mem_mcS1.mp hxS).2
      have hbb' : b = b' := by simpa [hMx] using hbMx
      rw [hMx, hbb']
    · have hbb' : b = b' := by
        by_contra hne
        exact hbA ((Finset.mem_filter.mp hxB).2.2.2.2 (Finset.mem_erase.mpr ⟨hne, hbMx⟩))
      rw [← hbb', hBe] at hxB; exact (Finset.notMem_empty x hxB).elim
  by_cases hexB : ∃ bStar ∈ L, (B2 bStar).Nonempty
  · obtain ⟨bStar, hbStarL, hbStar_ne⟩ := hexB
    -- First rule out two empty leaves via `k3_twoPureS1_reduction`!
    by_cases htwo : ∃ b₁ ∈ L, ∃ b₂ ∈ L, b₁ ≠ b₂ ∧ B2 b₁ = ∅ ∧ B2 b₂ = ∅
    · obtain ⟨b₁, hb1L, b₂, hb2L, hb12, hB1, hB2⟩ := htwo
      exact k3_twoPureS1_reduction G h3 ht5 hmin I hIind hImax (by omega)
        (Finset.mem_sdiff.mp hb1L).1 (Finset.mem_sdiff.mp hb2L).1 hb12
        (hpure_of_empty hb1L hB1) (hpure_of_empty hb2L hB2)
    · push Not at htwo
      have hB2_ne : ∀ b ∈ L, (B2 b).Nonempty := by
        intro b₀ hb0L
        by_cases hbb : b₀ = bStar
        · exact hbb ▸ hbStar_ne
        · by_contra hB0_not
          have hB0 : B2 b₀ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB0_not
          have hother_ne : ∀ b' ∈ L, b' ≠ b₀ → (B2 b').Nonempty := fun b' hb'L hb'0 =>
            htwo b₀ hb0L b' hb'L hb'0.symm hB0
          let K : Finset α := insert b₀ (mcS1 G I b₀)
          obtain ⟨aA, haAA⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
          have haA_notK : aA ∉ K := by
            intro h; rcases Finset.mem_insert.mp h with h1 | h2
            · exact (Finset.mem_sdiff.mp hb0L).2 (h1 ▸ haAA)
            · exact (mem_mcS1.mp h2).1 (hAI haAA)
          have hisol : ∀ u ∈ K, ∀ w : α, G.Adj u w → w ∈ K ∨ w ∈ (∅ : Finset α) := by
            intro u huK w huw; left
            rcases Finset.mem_insert.mp huK with hu0 | huS
            · subst u
              have hwI : w ∉ I := fun hw => hIind (Finset.mem_sdiff.mp hb0L).1 hw huw.ne huw
              exact Finset.mem_insert_of_mem (mem_mcS1.mpr ⟨hwI, hpure_of_empty hb0L hB0 w hwI huw.symm⟩)
            · by_cases hwI : w ∈ I
              · have : w ∈ indepNbhd G I u := mem_indepNbhd.mpr ⟨hwI, huw⟩
                rw [(mem_mcS1.mp huS).2, Finset.mem_singleton] at this
                exact this ▸ Finset.mem_insert_self b₀ _
              · by_cases hwA : indepNbhd G I w ⊆ A
                · exact (hS1_no_SA_of_other_B hb0L hbStarL hbb hbStar_ne u huS w hwI hwA huw).elim
                · obtain ⟨b', hb'L, hwS | hwB⟩ := hclass w hwI hwA
                  · by_cases hb'0 : b' = b₀
                    · subst b'; exact Finset.mem_insert_of_mem hwS
                    · exact (hS1_no_S1_if_B b₀ hb0L b' hb'L (Ne.symm hb'0) (hother_ne b' hb'L hb'0)
                        u huS w hwS huw).elim
                  · by_cases hb'0 : b' = b₀
                    · subst b'; rw [hB0] at hwB; exact (Finset.notMem_empty w hwB).elim
                    · exact (hS1_no_otherB b₀ hb0L u huS b' hb'L hb'0 w hwB huw).elim
          have h3le := mc_card_ge3_of_isolated h3 ⟨b₀, Finset.mem_insert_self b₀ _⟩ haA_notK
            (Finset.notMem_empty aA) (Finset.disjoint_empty_right K) hisol
          simp at h3le
      -- Now EVERY `b ∈ L` has `(B2 b).Nonempty`, hence `S₁(b)` is isolated inside `B2 b ∪ {b} ∪ S₁(b)`!
      have hS1_isol : ∀ b ∈ L, ∀ u ∈ mcS1 G I b, ∀ w : α, G.Adj u w →
          w ∈ B2 b ∨ w ∈ insert b (mcS1 G I b) := by
        intro b hbL u huS w huw
        by_cases hwI : w ∈ I
        · have : w ∈ indepNbhd G I u := mem_indepNbhd.mpr ⟨hwI, huw⟩
          rw [(mem_mcS1.mp huS).2, Finset.mem_singleton] at this
          rw [this]; exact Or.inr (Finset.mem_insert_self b _)
        · by_cases hwA : indepNbhd G I w ⊆ A
          · obtain ⟨b₂, hb2L, hb2ne⟩ := Finset.exists_mem_ne (by omega : 1 < L.card) b
            exact (hS1_no_SA_of_other_B hbL hb2L hb2ne.symm (hB2_ne b₂ hb2L) u huS w hwI hwA huw).elim
          · obtain ⟨b', hb'L, hwS | hwB⟩ := hclass w hwI hwA
            · by_cases hb'b : b' = b
              · subst b'; exact Or.inr (Finset.mem_insert_of_mem hwS)
              · exact (hS1_no_S1_if_B b hbL b' hb'L (Ne.symm hb'b) (hB2_ne b' hb'L) u huS w hwS huw).elim
            · by_cases hb'b : b' = b
              · subst b'; exact Or.inl hwB
              · exact (hS1_no_otherB b hbL u huS b' hb'L hb'b w hwB huw).elim
      -- Unique anchor `a₀ ∈ A` across ALL `b ∈ L` (`|L| ≥ 2`)!
      have hsame_anchor_ne : ∀ b₁ ∈ L, ∀ b₂ ∈ L, b₁ ≠ b₂ →
          ∀ y₁ ∈ B2 b₁, ∀ y₂ ∈ B2 b₂, ∀ a₁ a₂ : α, a₁ ∈ A → a₂ ∈ A →
          indepNbhd G I y₁ = {a₁, b₁} → indepNbhd G I y₂ = {a₂, b₂} → a₁ = a₂ := by
        intro b₁ hb1L b₂ hb2L hb12 y₁ hy1 y₂ hy2 a₁ a₂ ha1A ha2A hMy1 hMy2
        by_contra ha12
        have hy1I := (Finset.mem_filter.mp hy1).2.1
        have hy2I := (Finset.mem_filter.mp hy2).2.1
        have hb1I := (Finset.mem_sdiff.mp hb1L).1
        have hb2I := (Finset.mem_sdiff.mp hb2L).1
        have hb1A := (Finset.mem_sdiff.mp hb1L).2
        have hb2A := (Finset.mem_sdiff.mp hb2L).2
        have hdisj : Disjoint (indepNbhd G I y₁) (indepNbhd G I y₂) := by
          rw [Finset.disjoint_left, hMy1, hMy2]; intro w hw1 hw2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
          rcases hw1 with rfl | rfl <;> rcases hw2 with h | h
          · exact ha12 h
          · exact hb2A (h ▸ ha1A)
          · exact hb1A (h ▸ ha2A)
          · exact hb12 h
        have hny12 : ¬G.Adj y₁ y₂ := mc_not_adj_of_symmDiff_ge4 ht5 hIind hy1I hy2I (by
          rw [Finset.sdiff_eq_self_of_disjoint hdisj, Finset.sdiff_eq_self_of_disjoint hdisj.symm,
            (Finset.mem_filter.mp hy1).2.2.1, (Finset.mem_filter.mp hy2).2.2.1])
        have hcard1 : ((A.erase a₁).erase a₂).card = 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm ha12, ha2A⟩),
            Finset.card_erase_of_mem ha1A, hA3]
        obtain ⟨a₃, ha3_in⟩ := Finset.card_pos.mp (by omega : 0 < ((A.erase a₁).erase a₂).card)
        have ha3ne2 : a₃ ≠ a₂ := Finset.ne_of_mem_erase ha3_in
        have ha3ne1 : a₃ ≠ a₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ha3_in)
        have ha3A : a₃ ∈ A := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha3_in)
        have ha3I : a₃ ∈ I := hAI ha3A
        have ha3b1 : a₃ ≠ b₁ := fun h => hb1A (h ▸ ha3A)
        have ha3b2 : a₃ ≠ b₂ := fun h => hb2A (h ▸ ha3A)
        have hy1y2 : y₁ ≠ y₂ := fun h => hb12 (by
          have : b₁ ∈ indepNbhd G I y₂ := h ▸ (hMy1.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₁))
          rw [hMy2, Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h' | h'
          · exact (hb1A (h' ▸ ha2A)).elim
          · exact h')
        exact no_subdividedClaw6_of_tree_le_five ht5
          (mc_adj_of_mem_M (hMz₀.symm ▸ ha3A))
          (hB2_adj_S3 b₁ hb1L y₁ hy1 z₀ hz₀I hz₀3).symm
          (hB2_adj_S3 b₂ hb2L y₂ hy2 z₀ hz₀I hz₀3).symm
          (mc_adj_of_mem_M (hMy1.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₁)))
          (mc_adj_of_mem_M (hMy2.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₂)))
          hny12
          (fun h => mc_not_adj_of_not_mem_M ha3I (by rw [hMy1]; simp [ha3ne1, ha3b1]) h.symm)
          (fun h => mc_not_adj_of_not_mem_M ha3I (by rw [hMy2]; simp [ha3ne2, ha3b2]) h.symm)
          (mc_not_adj_of_not_mem_M hb1I (by rw [hMz₀]; exact hb1A)) (hIind ha3I hb1I ha3b1)
          (mc_not_adj_of_not_mem_M hb1I (by
            rw [hMy2, Finset.mem_insert, Finset.mem_singleton]
            rintro (h | h); exact hb1A (h ▸ ha2A); exact hb12 h))
          (mc_not_adj_of_not_mem_M hb2I (by rw [hMz₀]; exact hb2A)) (hIind ha3I hb2I ha3b2)
          (mc_not_adj_of_not_mem_M hb2I (by
            rw [hMy1, Finset.mem_insert, Finset.mem_singleton]
            rintro (h | h); exact hb2A (h ▸ ha1A); exact hb12 h.symm))
          (hIind hb1I hb2I hb12)
          (fun h => hy1I (h ▸ ha3I)) (fun h => hy2I (h ▸ ha3I)) hy1y2
          (fun h => hz₀I (h ▸ hb1I)) ha3b1 (fun h => hy2I (h ▸ hb1I))
          (fun h => hz₀I (h ▸ hb2I)) ha3b2 (fun h => hy1I (h ▸ hb2I)) hb12
      obtain ⟨yStar, hyStar⟩ := hbStar_ne
      obtain ⟨a₀, ha₀A, hMyStar⟩ := hB2_pair bStar hbStarL yStar hyStar
      have hB2_eq_mcB : ∀ b ∈ L, B2 b = mcB G I {a₀} b := by
        intro b hbL
        ext y; constructor
        · intro hy
          have hyI := (Finset.mem_filter.mp hy).2.1
          obtain ⟨a, haA, hMy⟩ := hB2_pair b hbL y hy
          have ha_eq : a = a₀ := by
            by_cases hbb : b = bStar
            · subst b
              obtain ⟨b₁, hb1L, hb1ne⟩ := Finset.exists_mem_ne (by omega : 1 < L.card) bStar
              obtain ⟨y₁, hy1⟩ := hB2_ne b₁ hb1L
              obtain ⟨a₁, ha1A, hMy1⟩ := hB2_pair b₁ hb1L y₁ hy1
              exact (hsame_anchor_ne bStar hbStarL b₁ hb1L hb1ne.symm y hy y₁ hy1 a a₁ haA ha1A hMy hMy1).trans
                (hsame_anchor_ne b₁ hb1L bStar hbStarL hb1ne y₁ hy1 yStar hyStar a₁ a₀ ha1A ha₀A hMy1 hMyStar)
            · exact hsame_anchor_ne b hbL bStar hbStarL hbb y hy yStar hyStar a a₀ haA ha₀A hMy hMyStar
          exact mem_mcB.mpr ⟨hyI, by rw [hMy, ha_eq, Finset.pair_comm]⟩
        · intro hy
          obtain ⟨hyI, hMy⟩ := mem_mcB.mp hy
          have hba0 : b ≠ a₀ := fun h => (Finset.mem_sdiff.mp hbL).2 (h ▸ ha₀A)
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyI, ?_, hMy ▸ Finset.mem_insert_self b {a₀}, ?_⟩
          · rw [hMy, Finset.card_pair hba0]
          · rw [hMy, Finset.erase_insert (by simp [hba0])]; exact Finset.singleton_subset_iff.mpr ha₀A
      obtain ⟨u₁, hu1er, u₂, hu2er, hu12⟩ := exists_two_of_card_ge2 (by rw [Finset.card_erase_of_mem ha₀A, hA3] : 2 ≤ (A.erase a₀).card)
      have hu1A := Finset.mem_of_mem_erase hu1er
      have hu2A := Finset.mem_of_mem_erase hu2er
      have hu1ne0 : u₁ ≠ a₀ := Finset.ne_of_mem_erase hu1er
      have hu2ne0 : u₂ ≠ a₀ := Finset.ne_of_mem_erase hu2er
      have hH1_ne : ∀ b ∈ L, (mcB G I {a₀} b).Nonempty := fun b hb => hB2_eq_mcB b hb ▸ hB2_ne b hb
      have hH1_b_nbhd : ∀ b ∈ L, ∀ w : α, G.Adj b w → w ∈ mcB G I {a₀} b ∨ w ∈ mcS1 G I b := by
        intro b hbL w hbw
        have hbI := (Finset.mem_sdiff.mp hbL).1
        have hbA := (Finset.mem_sdiff.mp hbL).2
        have hwI : w ∉ I := fun h => hIind hbI h hbw.ne hbw
        have hbMw : b ∈ indepNbhd G I w := mem_indepNbhd.mpr ⟨hbI, hbw.symm⟩
        obtain ⟨b', hb'L, hwS | hwB⟩ := hclass w hwI (fun h => hbA (h hbMw))
        · have hbb' : b = b' := by simpa [(mem_mcS1.mp hwS).2] using hbMw
          exact Or.inr (hbb' ▸ hwS)
        · rw [hB2_eq_mcB b' hb'L] at hwB
          have hbb' : b = b' := by
            rw [(mem_mcB.mp hwB).2, Finset.mem_insert, Finset.mem_singleton] at hbMw
            rcases hbMw with h | h
            · exact h
            · exact (hbA (h ▸ ha₀A)).elim
          exact Or.inl (hbb' ▸ hwB)
      have hH2_join : ∀ b ∈ L, ∀ u ∈ mcS1 G I b, ∀ y ∈ mcB G I {a₀} b, G.Adj u y := fun b hb u hu y hy =>
        hS1_join_B2 b hb u hu y (hB2_eq_mcB b hb ▸ hy)
      have hH2_isol : ∀ b ∈ L, ∀ u ∈ mcS1 G I b, ∀ w : α, G.Adj u w →
          w ∈ mcB G I {a₀} b ∨ w ∈ insert b (mcS1 G I b) := fun b hb u hu w huw => by
        rw [← hB2_eq_mcB b hb]; exact hS1_isol b hb u hu w huw
      have hH3_cross : ∀ b₁ ∈ L, ∀ b₂ ∈ L, b₁ ≠ b₂ →
          ∀ y₁ ∈ mcB G I {a₀} b₁, ∀ y₂ ∈ mcB G I {a₀} b₂, G.Adj y₁ y₂ := by
        intro b₁ hb1L b₂ hb2L hb12 y₁ hy1 y₂ hy2
        exact mc_cross_B_adj ht5 hIind (Finset.mem_sdiff.mp hb1L).1 (Finset.mem_sdiff.mp hb2L).1 hb12
          (Finset.notMem_singleton.mpr (fun h => (Finset.mem_sdiff.mp hb1L).2 (h ▸ ha₀A)))
          (Finset.notMem_singleton.mpr (fun h => (Finset.mem_sdiff.mp hb2L).2 (h ▸ ha₀A)))
          hy1 hy2 hz₀I
          (by rw [hMz₀]; exact (Finset.mem_sdiff.mp hb1L).2)
          (by rw [hMz₀]; exact (Finset.mem_sdiff.mp hb2L).2)
          (hMz₀.symm ▸ hu1A) (by simp [hu1ne0])
          (hB2_adj_S3 b₁ hb1L y₁ (hB2_eq_mcB b₁ hb1L ▸ hy1) z₀ hz₀I hz₀3)
          (hB2_adj_S3 b₂ hb2L y₂ (hB2_eq_mcB b₂ hb2L ▸ hy2) z₀ hz₀I hz₀3)
      have hH3_alpha : ∀ b ∈ L, ∀ J : Finset α, J ⊆ mcB G I {a₀} b →
          G.IsIndepSet (J : Set α) → J.card ≤ 2 := by
        intro b hbL J hJB hJind
        exact mc_alpha_B_le2 ht5 hIind (by rw [hMz₀]; exact (Finset.mem_sdiff.mp hbL).2)
          (hMz₀.symm ▸ hu1A) (hMz₀.symm ▸ hu2A) (by simp [hu1ne0]) (by simp [hu2ne0]) hu12
          (fun y hy => (hB2_adj_S3 b hbL y (hB2_eq_mcB b hbL ▸ hy) z₀ hz₀I hz₀3).symm) hJB hJind
      let F_all : Finset α := L.biUnion (fun b => mcB G I {a₀} b ∪ insert b (mcS1 G I b))
      let H_A : Finset α := Finset.univ \ F_all
      have hHA_mem : ∀ v : α, v ∈ H_A ↔ v ∈ A ∨ (v ∉ I ∧ indepNbhd G I v ⊆ A) := by
        intro v
        simp only [H_A, Finset.mem_sdiff, Finset.mem_univ, true_and, F_all, Finset.mem_biUnion,
          Finset.mem_union, Finset.mem_insert]
        constructor
        · intro hnot
          by_cases hvI : v ∈ I
          · left; by_contra hvA; exact hnot ⟨v, Finset.mem_sdiff.mpr ⟨hvI, hvA⟩, Or.inr (Or.inl rfl)⟩
          · right; refine ⟨hvI, ?_⟩
            by_contra hnotA
            obtain ⟨b, hbL, hS | hB⟩ := hclass v hvI hnotA
            · exact hnot ⟨b, hbL, Or.inr (Or.inr hS)⟩
            · exact hnot ⟨b, hbL, Or.inl (hB2_eq_mcB b hbL ▸ hB)⟩
        · rintro (hvA | ⟨hvI, hvsub⟩) ⟨b, hbL, hB | hvb | hS⟩
          · exact (mem_mcB.mp hB).1 (hAI hvA)
          · exact (Finset.mem_sdiff.mp hbL).2 (hvb ▸ hvA)
          · exact (mem_mcS1.mp hS).1 (hAI hvA)
          · exact (Finset.mem_sdiff.mp hbL).2 (hvsub ((mem_mcB.mp hB).2 ▸ Finset.mem_insert_self b {a₀}))
          · exact hvI (hvb ▸ (Finset.mem_sdiff.mp hbL).1)
          · exact (Finset.mem_sdiff.mp hbL).2 (hvsub ((mem_mcS1.mp hS).2 ▸ Finset.mem_singleton_self b))
      have hH4_mod : ∀ v ∈ H_A,
          (∀ y ∈ L.biUnion (mcB G I {a₀}), G.Adj v y) ∨ (∀ y ∈ L.biUnion (mcB G I {a₀}), ¬G.Adj v y) := by
        intro v hvHA
        rcases (hHA_mem v).mp hvHA with hvA | ⟨hvI, hvsub⟩
        · by_cases hv0 : v = a₀
          · subst v; left; intro y hy
            obtain ⟨b, _, hyB⟩ := Finset.mem_biUnion.mp hy
            exact (mc_adj_of_mem_M ((mem_mcB.mp hyB).2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a₀))).symm
          · right; intro y hy hvy
            obtain ⟨b, hbL, hyB⟩ := Finset.mem_biUnion.mp hy
            have hmem : v ∈ indepNbhd G I y := mem_indepNbhd.mpr ⟨hAI hvA, hvy.symm⟩
            rw [(mem_mcB.mp hyB).2, Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with hvb | hv0'
            · exact (Finset.mem_sdiff.mp hbL).2 (hvb ▸ hvA)
            · exact hv0 hv0'
        · by_cases hv3 : (indepNbhd G I v).card = 3
          · left; intro y hy
            obtain ⟨b, hbL, hyB⟩ := Finset.mem_biUnion.mp hy
            exact (hB2_adj_S3 b hbL y (hB2_eq_mcB b hbL ▸ hyB) v hvI hv3).symm
          · by_cases hall : ∀ y ∈ L.biUnion (mcB G I {a₀}), G.Adj v y
            · exact Or.inl hall
            · by_cases hnone : ∀ y ∈ L.biUnion (mcB G I {a₀}), ¬G.Adj v y
              · exact Or.inr hnone
              · exfalso
                push Not at hall hnone
                obtain ⟨y₂, hy2F, hnv2⟩ := hall
                obtain ⟨y₁, hy1F, hv1⟩ := hnone
                obtain ⟨b₁, hb1L, hy1B⟩ := Finset.mem_biUnion.mp hy1F
                obtain ⟨b₂, hb2L, hy2B⟩ := Finset.mem_biUnion.mp hy2F
                by_cases hsub0 : indepNbhd G I v ⊆ {a₀}
                · exact mc_no_split_of_Mq_sub_T ht5 hIind
                    (Finset.mem_sdiff.mp hb1L).1 (Finset.mem_sdiff.mp hb2L).1
                    (Finset.notMem_singleton.mpr (fun h => (Finset.mem_sdiff.mp hb1L).2 (h ▸ ha₀A)))
                    (Finset.notMem_singleton.mpr (fun h => (Finset.mem_sdiff.mp hb2L).2 (h ▸ ha₀A)))
                    hy1B hy2B hvI hsub0 hz₀I
                    (by rw [hMz₀]; exact (Finset.mem_sdiff.mp hb1L).2)
                    (by rw [hMz₀]; exact (Finset.mem_sdiff.mp hb2L).2)
                    (hMz₀.symm ▸ hu1A) (hMz₀.symm ▸ hu2A) (by simp [hu1ne0]) (by simp [hu2ne0]) hu12
                    (hB2_adj_S3 b₁ hb1L y₁ (hB2_eq_mcB b₁ hb1L ▸ hy1B) z₀ hz₀I hz₀3)
                    (hB2_adj_S3 b₂ hb2L y₂ (hB2_eq_mcB b₂ hb2L ▸ hy2B) z₀ hz₀I hz₀3) hv1 hnv2
                · obtain ⟨c, hcMv, hcne0⟩ := Finset.not_subset.mp hsub0
                  have hkill_ne : ∀ {p₁ p₂ : α} (hp1 : p₁ ∈ L) (hp2 : p₂ ∈ L), p₁ ≠ p₂ →
                      ∀ {w₁ w₂ : α}, w₁ ∈ mcB G I {a₀} p₁ → w₂ ∈ mcB G I {a₀} p₂ →
                      G.Adj v w₁ → ¬G.Adj v w₂ → False :=
                    fun {p₁ p₂} hp1 hp2 hp12 {w₁ w₂} hw1 hw2 hvw1 hnvw2 =>
                      mc_no_split_distinct_leaves ht5 hIind
                        (Finset.mem_sdiff.mp hp1).1 (Finset.mem_sdiff.mp hp2).1 hp12
                        (Finset.notMem_singleton.mpr (fun h => (Finset.mem_sdiff.mp hp1).2 (h ▸ ha₀A)))
                        (Finset.notMem_singleton.mpr (fun h => (Finset.mem_sdiff.mp hp2).2 (h ▸ ha₀A)))
                        hw1 hw2 hvI
                        (fun h => (Finset.mem_sdiff.mp hp1).2 (hvsub h))
                        (fun h => (Finset.mem_sdiff.mp hp2).2 (hvsub h))
                        hcMv hcne0 (hH3_cross p₁ hp1 p₂ hp2 hp12 w₁ hw1 w₂ hw2) hvw1 hnvw2
                  by_cases hb12 : b₁ = b₂
                  · obtain ⟨b₃, hb3L, hb31⟩ := Finset.exists_mem_ne (by omega : 1 < L.card) b₁
                    obtain ⟨y₃, hy3B⟩ := hH1_ne b₃ hb3L
                    by_cases hv3' : G.Adj v y₃
                    · exact hkill_ne hb3L hb2L (hb12 ▸ hb31) hy3B hy2B hv3' hnv2
                    · exact hkill_ne hb1L hb3L hb31.symm hy1B hy3B hv1 hv3'
                  · exact hkill_ne hb1L hb2L hb12 hy1B hy2B hv1 hnv2
      have hAsubHA : A ⊆ H_A := fun a ha => (hHA_mem a).mpr (Or.inl ha)
      have hH5_card : 2 ≤ H_A.card := by have := Finset.card_le_card hAsubHA; omega
      have hH5_conn : (G.induce (H_A : Set α)).Connected := by
        have hz₀HA : z₀ ∈ H_A := (hHA_mem z₀).mpr (Or.inr ⟨hz₀I, hMz₀.subset⟩)
        have hA_reach : ∀ a (ha : a ∈ A), (G.induce (H_A : Set α)).Reachable ⟨a, hAsubHA ha⟩ ⟨z₀, hz₀HA⟩ :=
          fun a ha => SimpleGraph.Adj.reachable (show G.Adj a z₀ from (mc_adj_of_mem_M (hMz₀.symm ▸ ha)).symm)
        refine mc_connected_of_reach G H_A z₀ hz₀HA fun v hv => ?_
        rcases (hHA_mem v).mp hv with hvA | ⟨hvI, hvsub⟩
        · exact hA_reach v hvA
        · obtain ⟨a, haM⟩ := Finset.card_pos.mp (by have := hMge1 v hvI; omega : 0 < (indepNbhd G I v).card)
          have hadj : G.Adj v a := mc_adj_of_mem_M haM
          exact (SimpleGraph.Adj.reachable (show (G.induce (H_A : Set α)).Adj ⟨v, hv⟩ ⟨a, hAsubHA (hvsub haM)⟩ from
            hadj)).trans (hA_reach a (hvsub haM))
      exact k3_fan_kill_of_anchored_leaves G h3 hmin I {a₀} L hIind hImax Finset.sdiff_subset
        (Finset.disjoint_left.mpr fun b hbL hba => (Finset.mem_sdiff.mp hbL).2 (Finset.mem_singleton.mp hba ▸ ha₀A))
        ⟨bStar, hbStarL⟩ hH1_ne hH1_b_nbhd hH2_join hH2_isol hH3_cross hH3_alpha hH4_mod hH5_card hH5_conn
  · -- NO leaf `b ∈ L` has `B2 b` nonempty: pick two distinct pure `S₁`-leaves in `L` (`|L| ≥ 2`)!
    push Not at hexB
    obtain ⟨b₁, hb1L, b₂, hb2L, hb12⟩ := exists_two_of_card_ge2 hL_ge2
    exact k3_twoPureS1_reduction G h3 ht5 hmin I hIind hImax (by omega)
      (Finset.mem_sdiff.mp hb1L).1 (Finset.mem_sdiff.mp hb2L).1 hb12
      (hpure_of_empty hb1L (hexB b₁ hb1L))
      (hpure_of_empty hb2L (hexB b₂ hb2L))

/-! ### Section 6: Corollary 2.5 — Case 4 Exception (`m = 4`, `|ℱ₄| = 2`, `M(x) = {a₀, b₁, b₂}`, `|I| ≥ 6`) -/

/-- **Case 4 Exception (`m = 4`, `|ℱ₄| = 2` with `M(x) = {a₀, b₁, b₂}`, `|I| ≥ 6`)**:
Closes the unique multi-leaf exception returned by `k3_threeCore_propagation` via
`k3_fan_kill_of_anchored_leaves` on `A = insert b₁ (insert b₂ K)`, `T = K.erase a₀`, `L = I \ A`! -/
theorem k3_case4_exception_hasHamiltonianPath
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α)
    (h3 : 3 ≤ vertexConnectivity G)
    (ht5 : largestInducedTreeSize G ≤ 5)
    (hmin : ∀ W : Finset α, W.card < Fintype.card α →
      3 ≤ vertexConnectivity (G.induce (W : Set α)) →
      HasHamiltonianPath (G.induce (W : Set α)))
    (I : Finset α) (hIind : G.IsIndepSet (I : Set α))
    (hImax : ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ I.card)
    (hI6 : 6 ≤ I.card)
    (K : Finset α) (hKI : K ⊆ I) (hK3 : K.card = 3)
    {b₁ b₂ a₀ z₁ z₂ x : α}
    (hb₁L : b₁ ∈ I \ K) (hb₂L : b₂ ∈ I \ K) (hb12 : b₁ ≠ b₂) (ha₀K : a₀ ∈ K)
    (hz₁I : z₁ ∉ I) (hz₂I : z₂ ∉ I)
    (hMz₁ : indepNbhd G I z₁ = insert b₁ K) (hMz₂ : indepNbhd G I z₂ = insert b₂ K)
    (hS4_dich : ∀ z : α, z ∉ I → (indepNbhd G I z).card = 4 →
      indepNbhd G I z = insert b₁ K ∨ indepNbhd G I z = insert b₂ K)
    (hxI : x ∉ I) (hMx : indepNbhd G I x = {a₀, b₁, b₂}) :
    HasHamiltonianPath G := by
  classical
  have hconn : G.Connected := connected_of_one_le_vertexConnectivity (by omega)
  have hMbounds : ∀ v : α, v ∉ I → 1 ≤ (indepNbhd G I v).card ∧ (indepNbhd G I v).card ≤ 4 :=
    fun v hv => indepNbhd_card_bounds ht5 hIind hImax hv
  have hb₁I := (Finset.mem_sdiff.mp hb₁L).1
  have hb₁K := (Finset.mem_sdiff.mp hb₁L).2
  have hb₂I := (Finset.mem_sdiff.mp hb₂L).1
  have hb₂K := (Finset.mem_sdiff.mp hb₂L).2
  have ha0b1 : a₀ ≠ b₁ := fun h => hb₁K (h ▸ ha₀K)
  have ha0b2 : a₀ ≠ b₂ := fun h => hb₂K (h ▸ ha₀K)
  let A : Finset α := insert b₁ (insert b₂ K)
  let T : Finset α := K.erase a₀
  let L : Finset α := I \ A
  have hAI : A ⊆ I := Finset.insert_subset hb₁I (Finset.insert_subset hb₂I hKI)
  have hA5 : A.card = 5 := by
    rw [Finset.card_insert_of_notMem (by simp [hb12, hb₁K]), Finset.card_insert_of_notMem hb₂K, hK3]
  have hLne : L.Nonempty := Finset.card_pos.mp (by have := Finset.card_sdiff_add_card_eq_card hAI; dsimp only [L]; omega)
  have hT2 : T.card = 2 := by rw [Finset.card_erase_of_mem ha₀K, hK3]
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  have hTK : T ⊆ K := Finset.erase_subset a₀ K
  have hTA : T ⊆ A := hTK.trans (fun w hw => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw))
  have hz₁4 : (indepNbhd G I z₁).card = 4 := by rw [hMz₁, Finset.card_insert_of_notMem hb₁K, hK3]
  have hz₂4 : (indepNbhd G I z₂).card = 4 := by rw [hMz₂, Finset.card_insert_of_notMem hb₂K, hK3]
  have hS4_subA : ∀ z : α, z ∉ I → (indepNbhd G I z).card = 4 → indepNbhd G I z ⊆ A := by
    intro z hzI hz4
    rcases hS4_dich z hzI hz4 with h | h <;> rw [h]
    · intro w hw; rcases Finset.mem_insert.mp hw with h1 | hwK
      · rw [h1]; exact Finset.mem_insert_self b₁ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hwK)
    · exact Finset.subset_insert b₁ (insert b₂ K)
  have hA_cov : ∀ a ∈ A, ∃ z : α, z ∉ I ∧ (indepNbhd G I z).card = 4 ∧ a ∈ indepNbhd G I z := by
    intro a haA
    simp only [A, Finset.mem_insert] at haA
    rcases haA with h1 | h2 | haK
    · exact ⟨z₁, hz₁I, hz₁4, by rw [hMz₁, h1]; exact Finset.mem_insert_self b₁ K⟩
    · exact ⟨z₂, hz₂I, hz₂4, by rw [hMz₂, h2]; exact Finset.mem_insert_self b₂ K⟩
    · exact ⟨z₁, hz₁I, hz₁4, hMz₁.symm ▸ Finset.mem_insert_of_mem haK⟩
  -- Every outside vertex `v ∉ I` with `¬M v ⊆ A` lies in `mcS1 G I b` or `mcB G I T b` (`b ∈ L`)!
  have hclass : ∀ v : α, v ∉ I → ¬indepNbhd G I v ⊆ A → ∃ b ∈ L, v ∈ mcS1 G I b ∨ v ∈ mcB G I T b := by
    intro v hvI hv_notA
    obtain ⟨b, hbL, hS1 | ⟨hv3, hbM, herA⟩⟩ := outside_vertex_classification hconn ht5 hIind hImax
      (m := 4) (by omega) (fun w hw => (hMbounds w hw).2)
      ⟨z₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz₁I, hz₁4⟩⟩ hA_cov hS4_subA hvI hv_notA
    · exact ⟨b, hbL, Or.inl hS1⟩
    · refine ⟨b, hbL, Or.inr (mem_mcB.mpr ⟨hvI, ?_⟩)⟩
      have hbA := (Finset.mem_sdiff.mp hbL).2
      have her2 : ((indepNbhd G I v).erase b).card = 2 := by rw [Finset.card_erase_of_mem hbM, hv3]
      have hb1_notMv : b₁ ∉ indepNbhd G I v := by
        intro hb1Mv
        have hb1_er : b₁ ∈ (indepNbhd G I v).erase b :=
          Finset.mem_erase.mpr ⟨fun h => hbA (h ▸ Finset.mem_insert_self b₁ _), hb1Mv⟩
        obtain ⟨w, hw_er, hwb1⟩ := Finset.exists_mem_ne (by omega : 1 < ((indepNbhd G I v).erase b).card) b₁
        have hwMz2 : w ∈ indepNbhd G I z₂ := by
          have hwA := herA hw_er
          simp only [A, Finset.mem_insert] at hwA
          rcases hwA with h | h | h
          · exact (hwb1 h).elim
          · rw [hMz₂, h]; exact Finset.mem_insert_self b₂ K
          · rw [hMz₂]; exact Finset.mem_insert_of_mem h
        have hdiff2 : 2 ≤ (indepNbhd G I v \ indepNbhd G I z₂).card := by
          have hsub : ({b₁, b} : Finset α) ⊆ indepNbhd G I v \ indepNbhd G I z₂ := by
            intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl
            · exact Finset.mem_sdiff.mpr ⟨hb1Mv, by rw [hMz₂]; simp [hb12, hb₁K]⟩
            · exact Finset.mem_sdiff.mpr ⟨hbM, fun h => hbA (hS4_subA z₂ hz₂I hz₂4 h)⟩
          calc 2 = ({b₁, b} : Finset α).card := (Finset.card_pair (fun h : b₁ = b => hbA (h ▸ Finset.mem_insert_self b₁ _))).symm
            _ ≤ _ := Finset.card_le_card hsub
        exact k3_no_hitA_and_twoL ht5 hIind (m := 4) (by omega) (fun u hu => (hMbounds u hu).2)
          hvI hz₂I hz₂4 ⟨w, Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hw_er, hwMz2⟩⟩ hdiff2
      have hb2_notMv : b₂ ∉ indepNbhd G I v := by
        intro hb2Mv
        obtain ⟨w, hw_er, hwb2⟩ := Finset.exists_mem_ne (by omega : 1 < ((indepNbhd G I v).erase b).card) b₂
        have hwMz1 : w ∈ indepNbhd G I z₁ := by
          have hwA := herA hw_er
          simp only [A, Finset.mem_insert] at hwA
          rcases hwA with h | h | h
          · rw [hMz₁, h]; exact Finset.mem_insert_self b₁ K
          · exact (hwb2 h).elim
          · rw [hMz₁]; exact Finset.mem_insert_of_mem h
        have hdiff2 : 2 ≤ (indepNbhd G I v \ indepNbhd G I z₁).card := by
          have hsub : ({b₂, b} : Finset α) ⊆ indepNbhd G I v \ indepNbhd G I z₁ := by
            intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl
            · exact Finset.mem_sdiff.mpr ⟨hb2Mv, by rw [hMz₁]; simp [hb12.symm, hb₂K]⟩
            · exact Finset.mem_sdiff.mpr ⟨hbM, fun h => hbA (hS4_subA z₁ hz₁I hz₁4 h)⟩
          calc 2 = ({b₂, b} : Finset α).card := (Finset.card_pair (fun h : b₂ = b => hbA (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self b₂ K)))).symm
            _ ≤ _ := Finset.card_le_card hsub
        exact k3_no_hitA_and_twoL ht5 hIind (m := 4) (by omega) (fun u hu => (hMbounds u hu).2)
          hvI hz₁I hz₁4 ⟨w, Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hw_er, hwMz1⟩⟩ hdiff2
      have ha0_notMv : a₀ ∉ indepNbhd G I v := by
        intro ha0Mv
        have hinter : indepNbhd G I v ∩ indepNbhd G I x = {a₀} := by
          ext u; simp only [Finset.mem_inter, hMx, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hu1, rfl | rfl | rfl⟩
            · rfl
            · exact (hb1_notMv hu1).elim
            · exact (hb2_notMv hu1).elim
          · rintro rfl; exact ⟨ha0Mv, Or.inl rfl⟩
        have hx3 : (indepNbhd G I x).card = 3 := by rw [hMx]; simp [ha0b1, ha0b2, hb12]
        have hsd := mc_symmDiff_le3_of_inter ht5 hIind hvI hxI ⟨a₀, hinter.symm ▸ Finset.mem_singleton_self a₀⟩
        have h1 := Finset.card_sdiff_add_card_inter (indepNbhd G I v) (indepNbhd G I x)
        have h2 : (indepNbhd G I x \ indepNbhd G I v).card + (indepNbhd G I v ∩ indepNbhd G I x).card =
            (indepNbhd G I x).card := by rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter _ _
        rw [hinter, Finset.card_singleton, hv3] at h1
        rw [hinter, Finset.card_singleton, hx3] at h2; omega
      have her_eq_T : (indepNbhd G I v).erase b = T := by
        apply Finset.eq_of_subset_of_card_le _ (by omega)
        intro u hu
        have huA := herA hu
        have huMv := Finset.mem_of_mem_erase hu
        simp only [A, Finset.mem_insert] at huA
        rcases huA with rfl | rfl | huK
        · exact (hb1_notMv huMv).elim
        · exact (hb2_notMv huMv).elim
        · exact Finset.mem_erase.mpr ⟨fun h => ha0_notMv (h ▸ huMv), huK⟩
      rw [← her_eq_T, Finset.insert_erase hbM]
  -- Every `y ∈ mcB G I T b` (`b ∈ L`) sees ALL `z ∈ S₄`!
  have hB_adj_S4 : ∀ b ∈ L, ∀ y ∈ mcB G I T b, ∀ z : α, z ∉ I → (indepNbhd G I z).card = 4 → G.Adj y z := by
    intro b hbL y hy z hzI hz4
    obtain ⟨hyI, hMy⟩ := mem_mcB.mp hy
    have hTMz : T ⊆ indepNbhd G I z := by
      rcases hS4_dich z hzI hz4 with h | h <;> rw [h] <;> exact hTK.trans (Finset.subset_insert _ K)
    have hbMz : b ∉ indepNbhd G I z := fun h => (Finset.mem_sdiff.mp hbL).2 (hS4_subA z hzI hz4 h)
    have hdiff2 : (indepNbhd G I z \ T).card = 2 := by
      have := Finset.card_sdiff_add_card_eq_card hTMz; omega
    have hsd := mc_symmDiff_insert_sub hTMz hbMz hdiff2
    rw [← hMy] at hsd
    obtain ⟨t₀, ht₀⟩ := hTne
    exact mc_adj_of_symmDiff_three ht5 hIind hyI hzI
      ⟨t₀, Finset.mem_inter.mpr ⟨hMy.symm ▸ Finset.mem_insert_of_mem ht₀, hTMz ht₀⟩⟩ (by omega)
  have hS1_no_S4 : ∀ b ∈ L, ∀ u ∈ mcS1 G I b, ∀ z : α, z ∉ I → (indepNbhd G I z).card = 4 → ¬G.Adj u z := by
    intro b hbL u hu z hzI hz4
    obtain ⟨huI, hMu⟩ := mem_mcS1.mp hu
    have hbMz : b ∉ indepNbhd G I z := fun h => (Finset.mem_sdiff.mp hbL).2 (hS4_subA z hzI hz4 h)
    have hdisj : Disjoint (indepNbhd G I u) (indepNbhd G I z) := by rw [hMu]; simp [hbMz]
    exact mc_not_adj_of_symmDiff_ge4 ht5 hIind huI hzI (by
      rw [Finset.sdiff_eq_self_of_disjoint hdisj, Finset.sdiff_eq_self_of_disjoint hdisj.symm,
        hMu, Finset.card_singleton, hz4]; omega)
  have hS1_no_SA : ∀ b ∈ L, ∀ u ∈ mcS1 G I b, ∀ q : α, q ∉ I → indepNbhd G I q ⊆ A → ¬G.Adj u q := by
    intro b hbL u hu q hqI hMqA huq
    obtain ⟨huI, hMu⟩ := mem_mcS1.mp hu
    have hbMq : b ∉ indepNbhd G I q := fun h => (Finset.mem_sdiff.mp hbL).2 (hMqA h)
    have hdisj : Disjoint (indepNbhd G I u) (indepNbhd G I q) := by rw [hMu]; simp [hbMq]
    have hsd := mc_ut2_adj ht5 hIind huI hqI huq.ne huq
    rw [Finset.sdiff_eq_self_of_disjoint hdisj, Finset.sdiff_eq_self_of_disjoint hdisj.symm,
      hMu, Finset.card_singleton] at hsd
    have hq_le2 : (indepNbhd G I q).card ≤ 2 := by omega
    have hq_ne : (indepNbhd G I q).Nonempty := Finset.card_pos.mp (by have := (hMbounds q hqI).1; omega)
    by_cases hb1q : b₁ ∉ indepNbhd G I q
    · have hsub : indepNbhd G I q ⊆ indepNbhd G I z₂ := fun w hw => by
        have hwA := hMqA hw; simp only [A, Finset.mem_insert] at hwA
        rcases hwA with rfl | h | h
        · exact (hb1q hw).elim
        · rw [hMz₂, h]; exact Finset.mem_insert_self b₂ K
        · rw [hMz₂]; exact Finset.mem_insert_of_mem h
      have hdiff2 : 2 ≤ (indepNbhd G I z₂ \ indepNbhd G I q).card := by
        have := Finset.card_sdiff_add_card_eq_card hsub; omega
      obtain ⟨a₁, ha1, a₂, ha2, ha12⟩ := exists_two_of_card_ge2 hdiff2
      exact mc_s1_no_q_of_diff2 ht5 hIind (Finset.mem_sdiff.mp hbL).1 hu hqI hz₂I
        (fun h => (Finset.mem_sdiff.mp hbL).2 (hS4_subA z₂ hz₂I hz₂4 h))
        hsub hq_ne ha1 ha2 ha12 (hS1_no_S4 b hbL u hu z₂ hz₂I hz₂4) huq
    · push Not at hb1q
      by_cases hb2q : b₂ ∉ indepNbhd G I q
      · have hsub : indepNbhd G I q ⊆ indepNbhd G I z₁ := fun w hw => by
          have hwA := hMqA hw; simp only [A, Finset.mem_insert] at hwA
          rcases hwA with h | rfl | h
          · rw [hMz₁, h]; exact Finset.mem_insert_self b₁ K
          · exact (hb2q hw).elim
          · rw [hMz₁]; exact Finset.mem_insert_of_mem h
        have hdiff2 : 2 ≤ (indepNbhd G I z₁ \ indepNbhd G I q).card := by
          have := Finset.card_sdiff_add_card_eq_card hsub; omega
        obtain ⟨a₁, ha1, a₂, ha2, ha12⟩ := exists_two_of_card_ge2 hdiff2
        exact mc_s1_no_q_of_diff2 ht5 hIind (Finset.mem_sdiff.mp hbL).1 hu hqI hz₁I
          (fun h => (Finset.mem_sdiff.mp hbL).2 (hS4_subA z₁ hz₁I hz₁4 h))
          hsub hq_ne ha1 ha2 ha12 (hS1_no_S4 b hbL u hu z₁ hz₁I hz₁4) huq
      · push Not at hb2q
        -- `M q = {b₁, b₂}`, so `M q ∩ M z₁ = {b₁}` and `|M q ∆ M z₁| = 4 > 3`!
        have hMq_eq : indepNbhd G I q = {b₁, b₂} :=
          (Finset.eq_of_subset_of_card_le (Finset.insert_subset hb1q (Finset.singleton_subset_iff.mpr hb2q))
            (by rw [Finset.card_pair hb12]; omega)).symm
        have hinter : indepNbhd G I q ∩ indepNbhd G I z₁ = {b₁} := by
          ext w; simp only [Finset.mem_inter, hMq_eq, hMz₁, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨h1 | h2, h3 | hwK⟩
            · exact h1
            · exact h1
            · exact (hb12 (h3.symm.trans h2)).elim
            · exact (hb₂K (h2 ▸ hwK)).elim
          · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩
        have hsd' := mc_symmDiff_le3_of_inter ht5 hIind hqI hz₁I ⟨b₁, hinter.symm ▸ Finset.mem_singleton_self b₁⟩
        have hq2' : (indepNbhd G I q).card = 2 := by rw [hMq_eq, Finset.card_pair hb12]
        have h1 := Finset.card_sdiff_add_card_inter (indepNbhd G I q) (indepNbhd G I z₁)
        have h2 : (indepNbhd G I z₁ \ indepNbhd G I q).card + (indepNbhd G I q ∩ indepNbhd G I z₁).card =
            (indepNbhd G I z₁).card := by rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter _ _
        rw [hinter, Finset.card_singleton, hq2'] at h1
        rw [hinter, Finset.card_singleton, hz₁4] at h2; omega
  have ha0Mz1 : a₀ ∈ indepNbhd G I z₁ := hMz₁.symm ▸ Finset.mem_insert_of_mem ha₀K
  have hb1Mz1 : b₁ ∈ indepNbhd G I z₁ := hMz₁.symm ▸ Finset.mem_insert_self b₁ K
  have ha0notT : a₀ ∉ T := Finset.notMem_erase a₀ K
  have hb1notT : b₁ ∉ T := fun h => hb₁K (hTK h)
  have hS1_no_otherB : ∀ b ∈ L, ∀ u ∈ mcS1 G I b, ∀ b' ∈ L, b' ≠ b →
      ∀ y' ∈ mcB G I T b', ¬G.Adj u y' := by
    intro b hbL u hu b' hb'L hb'b y' hy'
    have hbMy' : b ∉ indepNbhd G I y' := by
      rw [(mem_mcB.mp hy').2, Finset.mem_insert]; rintro (rfl | h)
      · exact hb'b rfl
      · exact (Finset.mem_sdiff.mp hbL).2 (hTA h)
    have ha1 : a₀ ∈ indepNbhd G I z₁ \ indepNbhd G I y' := Finset.mem_sdiff.mpr ⟨ha0Mz1, by
      rw [(mem_mcB.mp hy').2, Finset.mem_insert]; rintro (h | h)
      · exact (Finset.mem_sdiff.mp hb'L).2 (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha₀K))
      · exact ha0notT h⟩
    have ha2 : b₁ ∈ indepNbhd G I z₁ \ indepNbhd G I y' := Finset.mem_sdiff.mpr ⟨hb1Mz1, by
      rw [(mem_mcB.mp hy').2, Finset.mem_insert]; rintro (h | h)
      · exact (Finset.mem_sdiff.mp hb'L).2 (h ▸ Finset.mem_insert_self b₁ _)
      · exact hb1notT h⟩
    exact mc_s1_no_other_B ht5 hIind (Finset.mem_sdiff.mp hbL).1 hu (mem_mcB.mp hy').1 hz₁I
      (fun h => (Finset.mem_sdiff.mp hbL).2 (hS4_subA z₁ hz₁I hz₁4 h)) hbMy'
      (hB_adj_S4 b' hb'L y' hy' z₁ hz₁I hz₁4) (hS1_no_S4 b hbL u hu z₁ hz₁I hz₁4) ha1 ha2 ha0b1
  have hS1_join_B : ∀ b ∈ L, ∀ u ∈ mcS1 G I b, ∀ y ∈ mcB G I T b, G.Adj u y := by
    intro b hbL u hu y hy
    have hbT : b ∉ T := fun h => (Finset.mem_sdiff.mp hbL).2 (hTA h)
    have hMy2 : 2 ≤ (indepNbhd G I y).card := by
      rw [(mem_mcB.mp hy).2, Finset.card_insert_of_notMem hbT, hT2]; omega
    have ha1 : a₀ ∈ indepNbhd G I z₁ \ indepNbhd G I y := Finset.mem_sdiff.mpr ⟨ha0Mz1, by
      rw [(mem_mcB.mp hy).2, Finset.mem_insert]; rintro (h | h)
      · exact (Finset.mem_sdiff.mp hbL).2 (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha₀K))
      · exact ha0notT h⟩
    have ha2 : b₁ ∈ indepNbhd G I z₁ \ indepNbhd G I y := Finset.mem_sdiff.mpr ⟨hb1Mz1, by
      rw [(mem_mcB.mp hy).2, Finset.mem_insert]; rintro (h | h)
      · exact (Finset.mem_sdiff.mp hbL).2 (h ▸ Finset.mem_insert_self b₁ _)
      · exact hb1notT h⟩
    exact mc_s1_adj_same_B ht5 hIind (Finset.mem_sdiff.mp hbL).1 hu (mem_mcB.mp hy).1 hz₁I
      (fun h => (Finset.mem_sdiff.mp hbL).2 (hS4_subA z₁ hz₁I hz₁4 h))
      ((mem_mcB.mp hy).2 ▸ Finset.mem_insert_self b T) hMy2
      (hB_adj_S4 b hbL y hy z₁ hz₁I hz₁4) (hS1_no_S4 b hbL u hu z₁ hz₁I hz₁4) ha1 ha2 ha0b1
  have hS1_no_S1_if_B : ∀ b ∈ L, ∀ b' ∈ L, b ≠ b' → (mcB G I T b').Nonempty →
      ∀ u ∈ mcS1 G I b, ∀ u' ∈ mcS1 G I b', ¬G.Adj u u' := by
    intro b hbL b' hb'L hbb' ⟨y', hy'⟩ u hu u' hu'
    have ha1 : a₀ ∈ indepNbhd G I z₁ \ indepNbhd G I y' := Finset.mem_sdiff.mpr ⟨ha0Mz1, by
      rw [(mem_mcB.mp hy').2, Finset.mem_insert]; rintro (h | h)
      · exact (Finset.mem_sdiff.mp hb'L).2 (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha₀K))
      · exact ha0notT h⟩
    have hbMy' : b ∉ indepNbhd G I y' := by
      rw [(mem_mcB.mp hy').2, Finset.mem_insert]; rintro (rfl | h)
      · exact hbb' rfl
      · exact (Finset.mem_sdiff.mp hbL).2 (hTA h)
    exact mc_s1_no_S1_via_P6 ht5 hIind (Finset.mem_sdiff.mp hbL).1 hbb' hu hu'
      (mem_mcB.mp hy').1 hz₁I
      (fun h => (Finset.mem_sdiff.mp hbL).2 (hS4_subA z₁ hz₁I hz₁4 h))
      (fun h => (Finset.mem_sdiff.mp hb'L).2 (hS4_subA z₁ hz₁I hz₁4 h)) hbMy' ha1
      (hS1_join_B b' hb'L u' hu' y' hy') (hB_adj_S4 b' hb'L y' hy' z₁ hz₁I hz₁4)
      (hS1_no_otherB b hbL u hu b' hb'L hbb'.symm y' hy')
      (hS1_no_S4 b hbL u hu z₁ hz₁I hz₁4) (hS1_no_S4 b' hb'L u' hu' z₁ hz₁I hz₁4)
  have hB_spec : ∀ b ∈ L, ∀ y ∈ mcB G I T b, y ∉ I ∧ b ∈ indepNbhd G I y ∧ (indepNbhd G I y).erase b ⊆ A := by
    intro b _ y hy
    obtain ⟨hyI, hMy⟩ := mem_mcB.mp hy
    refine ⟨hyI, hMy ▸ Finset.mem_insert_self b T, fun w hw => ?_⟩
    have ⟨hwb, hwM⟩ := Finset.mem_erase.mp hw
    rw [hMy, Finset.mem_insert] at hwM
    rcases hwM with rfl | hwT
    · exact (hwb rfl).elim
    · exact hTA hwT
  rcases mc_no_pure_S1_of_isol G h3 ht5 hmin hIind hImax (by omega) hAI ⟨b₁, Finset.mem_insert_self b₁ _⟩
      (mcB G I T) hclass hB_spec hS1_no_SA hS1_no_otherB hS1_no_S1_if_B with hham | ⟨hH1_ne, hH2_isol⟩
  · exact hham
  have hH1_b_nbhd : ∀ b ∈ L, ∀ w : α, G.Adj b w → w ∈ mcB G I T b ∨ w ∈ mcS1 G I b := by
    intro b hbL w hbw
    have hbI := (Finset.mem_sdiff.mp hbL).1
    have hbA := (Finset.mem_sdiff.mp hbL).2
    have hwI : w ∉ I := fun h => hIind hbI h hbw.ne hbw
    have hbMw : b ∈ indepNbhd G I w := mem_indepNbhd.mpr ⟨hbI, hbw.symm⟩
    obtain ⟨b', hb'L, hwS | hwB⟩ := hclass w hwI (fun h => hbA (h hbMw))
    · have hbb' : b = b' := by simpa [(mem_mcS1.mp hwS).2] using hbMw
      exact Or.inr (hbb' ▸ hwS)
    · have hbb' : b = b' := by
        rw [(mem_mcB.mp hwB).2, Finset.mem_insert] at hbMw
        rcases hbMw with h | h
        · exact h
        · exact (hbA (hTA h)).elim
      exact Or.inl (hbb' ▸ hwB)
  have hH3_cross : ∀ p₁ ∈ L, ∀ p₂ ∈ L, p₁ ≠ p₂ →
      ∀ y₁ ∈ mcB G I T p₁, ∀ y₂ ∈ mcB G I T p₂, G.Adj y₁ y₂ := by
    intro p₁ hp1L p₂ hp2L hp12 y₁ hy1 y₂ hy2
    exact mc_cross_B_adj ht5 hIind (Finset.mem_sdiff.mp hp1L).1 (Finset.mem_sdiff.mp hp2L).1 hp12
      (fun h => (Finset.mem_sdiff.mp hp1L).2 (hTA h)) (fun h => (Finset.mem_sdiff.mp hp2L).2 (hTA h))
      hy1 hy2 hz₁I
      (fun h => (Finset.mem_sdiff.mp hp1L).2 (hS4_subA z₁ hz₁I hz₁4 h))
      (fun h => (Finset.mem_sdiff.mp hp2L).2 (hS4_subA z₁ hz₁I hz₁4 h))
      ha0Mz1 ha0notT (hB_adj_S4 p₁ hp1L y₁ hy1 z₁ hz₁I hz₁4) (hB_adj_S4 p₂ hp2L y₂ hy2 z₁ hz₁I hz₁4)
  have hH3_alpha : ∀ b ∈ L, ∀ J : Finset α, J ⊆ mcB G I T b →
      G.IsIndepSet (J : Set α) → J.card ≤ 2 := by
    intro b hbL J hJB hJind
    exact mc_alpha_B_le2 ht5 hIind (fun h => (Finset.mem_sdiff.mp hbL).2 (hS4_subA z₁ hz₁I hz₁4 h))
      ha0Mz1 hb1Mz1 ha0notT hb1notT ha0b1
      (fun y hy => (hB_adj_S4 b hbL y hy z₁ hz₁I hz₁4).symm) hJB hJind
  let F_all : Finset α := L.biUnion (fun b => mcB G I T b ∪ insert b (mcS1 G I b))
  let H_A : Finset α := Finset.univ \ F_all
  have hHA_mem : ∀ v : α, v ∈ H_A ↔ v ∈ A ∨ (v ∉ I ∧ indepNbhd G I v ⊆ A) := by
    intro v
    simp only [H_A, Finset.mem_sdiff, Finset.mem_univ, true_and, F_all, Finset.mem_biUnion,
      Finset.mem_union, Finset.mem_insert]
    constructor
    · intro hnot
      by_cases hvI : v ∈ I
      · left; by_contra hvA; exact hnot ⟨v, Finset.mem_sdiff.mpr ⟨hvI, hvA⟩, Or.inr (Or.inl rfl)⟩
      · right; refine ⟨hvI, ?_⟩
        by_contra hnotA
        obtain ⟨b, hbL, hS | hB⟩ := hclass v hvI hnotA
        · exact hnot ⟨b, hbL, Or.inr (Or.inr hS)⟩
        · exact hnot ⟨b, hbL, Or.inl hB⟩
    · rintro (hvA | ⟨hvI, hvsub⟩) ⟨b, hbL, hB | hvb | hS⟩
      · exact (mem_mcB.mp hB).1 (hAI hvA)
      · exact (Finset.mem_sdiff.mp hbL).2 (hvb ▸ hvA)
      · exact (mem_mcS1.mp hS).1 (hAI hvA)
      · exact (Finset.mem_sdiff.mp hbL).2 (hvsub ((mem_mcB.mp hB).2 ▸ Finset.mem_insert_self b T))
      · exact hvI (hvb ▸ (Finset.mem_sdiff.mp hbL).1)
      · exact (Finset.mem_sdiff.mp hbL).2 (hvsub ((mem_mcS1.mp hS).2 ▸ Finset.mem_singleton_self b))
  have hH4_mod : ∀ v ∈ H_A,
      (∀ y ∈ L.biUnion (mcB G I T), G.Adj v y) ∨ (∀ y ∈ L.biUnion (mcB G I T), ¬G.Adj v y) := by
    intro v hvHA
    rcases (hHA_mem v).mp hvHA with hvA | ⟨hvI, hvsub⟩
    · by_cases hvT : v ∈ T
      · left; intro y hy
        obtain ⟨b, _, hyB⟩ := Finset.mem_biUnion.mp hy
        exact (mc_adj_of_mem_M ((mem_mcB.mp hyB).2 ▸ Finset.mem_insert_of_mem hvT)).symm
      · right; intro y hy hvy
        obtain ⟨b, hbL, hyB⟩ := Finset.mem_biUnion.mp hy
        have hmem : v ∈ indepNbhd G I y := mem_indepNbhd.mpr ⟨hAI hvA, hvy.symm⟩
        rw [(mem_mcB.mp hyB).2, Finset.mem_insert] at hmem
        rcases hmem with hvb | hvT'
        · exact (Finset.mem_sdiff.mp hbL).2 (hvb ▸ hvA)
        · exact hvT hvT'
    · by_cases hall : ∀ y ∈ L.biUnion (mcB G I T), G.Adj v y
      · exact Or.inl hall
      · by_cases hnone : ∀ y ∈ L.biUnion (mcB G I T), ¬G.Adj v y
        · exact Or.inr hnone
        · exfalso
          push Not at hall hnone
          obtain ⟨y₂, hy2F, hnv2⟩ := hall
          obtain ⟨y₁, hy1F, hv1⟩ := hnone
          obtain ⟨p₁, hp1L, hy1B⟩ := Finset.mem_biUnion.mp hy1F
          obtain ⟨p₂, hp2L, hy2B⟩ := Finset.mem_biUnion.mp hy2F
          have hv_le3 : (indepNbhd G I v).card ≤ 3 := by
            have h4 := (hMbounds v hvI).2
            by_contra hgt
            exact hnv2 (hB_adj_S4 p₂ hp2L y₂ hy2B v hvI (by omega)).symm
          have hp1Mv : p₁ ∉ indepNbhd G I v := fun h => (Finset.mem_sdiff.mp hp1L).2 (hvsub h)
          have hp2Mv : p₂ ∉ indepNbhd G I v := fun h => (Finset.mem_sdiff.mp hp2L).2 (hvsub h)
          rcases mc_split_forces_insert_T ht5 hIind hT2
              (fun h => (Finset.mem_sdiff.mp hp1L).2 (hTA h))
              (fun h => (Finset.mem_sdiff.mp hp2L).2 (hTA h))
              hy1B hy2B hvI hv_le3 hp1Mv hp2Mv hv1 hnv2 with hMvT | ⟨a, ha_sdiff, hMv_eq⟩
          · exact mc_no_split_of_Mq_sub_T ht5 hIind
              (Finset.mem_sdiff.mp hp1L).1 (Finset.mem_sdiff.mp hp2L).1
              (fun h => (Finset.mem_sdiff.mp hp1L).2 (hTA h))
              (fun h => (Finset.mem_sdiff.mp hp2L).2 (hTA h))
              hy1B hy2B hvI hMvT hz₁I
              (fun h => (Finset.mem_sdiff.mp hp1L).2 (hS4_subA z₁ hz₁I hz₁4 h))
              (fun h => (Finset.mem_sdiff.mp hp2L).2 (hS4_subA z₁ hz₁I hz₁4 h))
              ha0Mz1 hb1Mz1 ha0notT hb1notT ha0b1
              (hB_adj_S4 p₁ hp1L y₁ hy1B z₁ hz₁I hz₁4)
              (hB_adj_S4 p₂ hp2L y₂ hy2B z₁ hz₁I hz₁4) hv1 hnv2
          · have haMv := (Finset.mem_sdiff.mp ha_sdiff).1
            have haT := (Finset.mem_sdiff.mp ha_sdiff).2
            have haA := hvsub haMv
            simp only [A, Finset.mem_insert] at haA
            rcases haA with hab1 | hab2 | haK
            · -- `a = b₁`: `M v = insert b₁ T`, compare against `z₂` (`M z₂ = insert b₂ K`)!
              have hTMz2 : T ⊆ indepNbhd G I z₂ := hMz₂.symm ▸ hTK.trans (Finset.subset_insert b₂ K)
              have haMz2 : a ∉ indepNbhd G I z₂ := by rw [hab1, hMz₂]; simp [hb12, hb₁K]
              have hdiff2 : (indepNbhd G I z₂ \ T).card = 2 := by
                have := Finset.card_sdiff_add_card_eq_card hTMz2; omega
              have hsd := mc_symmDiff_insert_sub hTMz2 haMz2 hdiff2
              rw [← hMv_eq] at hsd
              obtain ⟨t₀, ht₀⟩ := hTne
              have hvz2 : G.Adj v z₂ := mc_adj_of_symmDiff_three ht5 hIind hvI hz₂I
                ⟨t₀, Finset.mem_inter.mpr ⟨hMv_eq.symm ▸ Finset.mem_insert_of_mem ht₀, hTMz2 ht₀⟩⟩ (by omega)
              have ha0Mz2 : a₀ ∈ indepNbhd G I z₂ := hMz₂.symm ▸ Finset.mem_insert_of_mem ha₀K
              have ha0Mv : a₀ ∉ indepNbhd G I v := by rw [hMv_eq, hab1]; simp [ha0b1, ha0notT]
              exact mc_no_split_via_third_z ht5 hIind (Finset.mem_sdiff.mp hp2L).1
                (fun h => (Finset.mem_sdiff.mp hp2L).2 (hTA h)) hy2B hvI hz₂I
                (fun h => (Finset.mem_sdiff.mp hp2L).2 (hS4_subA z₂ hz₂I hz₂4 h))
                hp2Mv haMv haMz2 haT ha0Mz2 ha0Mv ha0notT hvz2
                (hB_adj_S4 p₂ hp2L y₂ hy2B z₂ hz₂I hz₂4) hnv2
            · -- `a = b₂`: `M v = insert b₂ T`, compare against `z₁` (`M z₁ = insert b₁ K`)!
              have hTMz1 : T ⊆ indepNbhd G I z₁ := hMz₁.symm ▸ hTK.trans (Finset.subset_insert b₁ K)
              have haMz1 : a ∉ indepNbhd G I z₁ := by rw [hab2, hMz₁]; simp [hb12.symm, hb₂K]
              have hdiff2 : (indepNbhd G I z₁ \ T).card = 2 := by
                have := Finset.card_sdiff_add_card_eq_card hTMz1; omega
              have hsd := mc_symmDiff_insert_sub hTMz1 haMz1 hdiff2
              rw [← hMv_eq] at hsd
              obtain ⟨t₀, ht₀⟩ := hTne
              have hvz1 : G.Adj v z₁ := mc_adj_of_symmDiff_three ht5 hIind hvI hz₁I
                ⟨t₀, Finset.mem_inter.mpr ⟨hMv_eq.symm ▸ Finset.mem_insert_of_mem ht₀, hTMz1 ht₀⟩⟩ (by omega)
              have ha0Mv : a₀ ∉ indepNbhd G I v := by rw [hMv_eq, hab2]; simp [ha0b2, ha0notT]
              exact mc_no_split_via_third_z ht5 hIind (Finset.mem_sdiff.mp hp2L).1
                (fun h => (Finset.mem_sdiff.mp hp2L).2 (hTA h)) hy2B hvI hz₁I
                (fun h => (Finset.mem_sdiff.mp hp2L).2 (hS4_subA z₁ hz₁I hz₁4 h))
                hp2Mv haMv haMz1 haT ha0Mz1 ha0Mv ha0notT hvz1
                (hB_adj_S4 p₂ hp2L y₂ hy2B z₁ hz₁I hz₁4) hnv2
            · -- `a ∈ K \ T`, so `a = a₀` and `M v = K`: `M v ∩ M x = {a₀}` with `|M v ∆ M x| = 4 > 3`!
              have ha_eq : a = a₀ := by
                by_contra hne; exact haT (Finset.mem_erase.mpr ⟨hne, haK⟩)
              have hMvK : indepNbhd G I v = K := by rw [hMv_eq, ha_eq, Finset.insert_erase ha₀K]
              have hinter : indepNbhd G I v ∩ indepNbhd G I x = {a₀} := by
                ext w; simp only [Finset.mem_inter, hMvK, hMx, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨hwK, rfl | rfl | rfl⟩
                  · rfl
                  · exact (hb₁K hwK).elim
                  · exact (hb₂K hwK).elim
                · rintro rfl; exact ⟨ha₀K, Or.inl rfl⟩
              have hx3 : (indepNbhd G I x).card = 3 := by rw [hMx]; simp [ha0b1, ha0b2, hb12]
              have hsd := mc_symmDiff_le3_of_inter ht5 hIind hvI hxI ⟨a₀, hinter.symm ▸ Finset.mem_singleton_self a₀⟩
              have hv3 : (indepNbhd G I v).card = 3 := by rw [hMvK, hK3]
              have h1 := Finset.card_sdiff_add_card_inter (indepNbhd G I v) (indepNbhd G I x)
              have h2 : (indepNbhd G I x \ indepNbhd G I v).card + (indepNbhd G I v ∩ indepNbhd G I x).card =
                  (indepNbhd G I x).card := by rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter _ _
              rw [hinter, Finset.card_singleton, hv3] at h1
              rw [hinter, Finset.card_singleton, hx3] at h2; omega
  have hAsubHA : A ⊆ H_A := fun a ha => (hHA_mem a).mpr (Or.inl ha)
  have hH5_card : 2 ≤ H_A.card := by have := Finset.card_le_card hAsubHA; omega
  have hH5_conn : (G.induce (H_A : Set α)).Connected := by
    have ha0A : a₀ ∈ A := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha₀K)
    have ha0HA : a₀ ∈ H_A := hAsubHA ha0A
    have hz1HA : z₁ ∈ H_A := (hHA_mem z₁).mpr (Or.inr ⟨hz₁I, hS4_subA z₁ hz₁I hz₁4⟩)
    have hz2HA : z₂ ∈ H_A := (hHA_mem z₂).mpr (Or.inr ⟨hz₂I, hS4_subA z₂ hz₂I hz₂4⟩)
    have hz1_a0 : (G.induce (H_A : Set α)).Reachable ⟨z₁, hz1HA⟩ ⟨a₀, ha0HA⟩ :=
      SimpleGraph.Adj.reachable (show G.Adj z₁ a₀ from mc_adj_of_mem_M ha0Mz1)
    have hz2_a0 : (G.induce (H_A : Set α)).Reachable ⟨z₂, hz2HA⟩ ⟨a₀, ha0HA⟩ :=
      SimpleGraph.Adj.reachable (show G.Adj z₂ a₀ from mc_adj_of_mem_M (hMz₂.symm ▸ Finset.mem_insert_of_mem ha₀K))
    have hA_reach : ∀ a (ha : a ∈ A), (G.induce (H_A : Set α)).Reachable ⟨a, hAsubHA ha⟩ ⟨a₀, ha0HA⟩ := by
      intro a ha
      have ha' := ha
      simp only [A, Finset.mem_insert] at ha'
      rcases ha' with h1 | h2 | haK
      · have hadj : G.Adj a z₁ := (mc_adj_of_mem_M (h1 ▸ hb1Mz1)).symm
        exact (SimpleGraph.Adj.reachable (show (G.induce (H_A : Set α)).Adj ⟨a, hAsubHA ha⟩ ⟨z₁, hz1HA⟩ from hadj)).trans hz1_a0
      · have hadj : G.Adj a z₂ := (mc_adj_of_mem_M (h2 ▸ (hMz₂.symm ▸ Finset.mem_insert_self b₂ K))).symm
        exact (SimpleGraph.Adj.reachable (show (G.induce (H_A : Set α)).Adj ⟨a, hAsubHA ha⟩ ⟨z₂, hz2HA⟩ from hadj)).trans hz2_a0
      · have hadj : G.Adj a z₁ := (mc_adj_of_mem_M (hMz₁.symm ▸ Finset.mem_insert_of_mem haK)).symm
        exact (SimpleGraph.Adj.reachable (show (G.induce (H_A : Set α)).Adj ⟨a, hAsubHA ha⟩ ⟨z₁, hz1HA⟩ from hadj)).trans hz1_a0
    refine mc_connected_of_reach G H_A a₀ ha0HA fun v hv => ?_
    rcases (hHA_mem v).mp hv with hvA | ⟨hvI, hvsub⟩
    · exact hA_reach v hvA
    · obtain ⟨a, haM⟩ := Finset.card_pos.mp (by have := (hMbounds v hvI).1; omega : 0 < (indepNbhd G I v).card)
      have hadj : G.Adj v a := mc_adj_of_mem_M haM
      exact (SimpleGraph.Adj.reachable (show (G.induce (H_A : Set α)).Adj ⟨v, hv⟩ ⟨a, hAsubHA (hvsub haM)⟩ from
        hadj)).trans (hA_reach a (hvsub haM))
  exact k3_fan_kill_of_anchored_leaves G h3 hmin I T L hIind hImax Finset.sdiff_subset
    (Finset.disjoint_left.mpr fun b hbL hbT => (Finset.mem_sdiff.mp hbL).2 (hTA hbT))
    hLne hH1_ne hH1_b_nbhd hS1_join_B hH2_isol hH3_cross hH3_alpha hH4_mod hH5_card hH5_conn

end WOW199
