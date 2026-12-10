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
public import WOW199.K3PathCover
public import WOW199.K3CoreSplice

/-!
# Case 4 (`m = 4`, 3-Core at `|I| ≥ 6`) for `κ(G) = 3, tree(G) ≤ 5`

Implements §3.2 of the `κ = 3, α ≥ 6` closure blueprint:
1. Structural preliminaries (`B_b^{(2)} = ∅`, isolation of `S₁(b)` inside `U_b`, elimination of
   pure `S₁`-leaves via `k3_twoPureS1_reduction`, `3 ≤ |B_b^{hi}|` for every `b ∈ L = I \ K`).
2. Step 3.2A (2-Cluster 3-Core): `L₃ = ∅`, `k3_twoCluster_crossBlock`, pure block module
   reduction via `block_one_and_two_pathCover` + `k3_module_fan_reduction`.
3. Step 3.2B (1-Cluster 3-Core): `CoreBlocks` on `L`, minimum-cardinality good-endpoint path
   cover of `G[K ∪ S_K]` via `goodEndpoint_pathCover`, Facts 1–3, and exact closed-form splicing
   for `t ∈ {1, 2, 3}` via `K3CoreSplice`.
-/

@[expose] public section

namespace WOW199

open SimpleGraph

/-! ### Section 0: Shared 6-Tree Obstructions and `indepNbhd` Wrappers -/

private lemma ut2_adj {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I : Finset α} (hIind : G.IsIndepSet (I : Set α))
    {x z : α} (hx : x ∉ I) (hz : z ∉ I) (hxz : G.Adj x z) :
    (indepNbhd G I x \ indepNbhd G I z).card + (indepNbhd G I z \ indepNbhd G I x).card ≤ 3 := by
  have h := (indepNbhd_symmDiff_bounds ht5 hIind hx hz hxz.ne).1 hxz
  dsimp only at h
  exact h

private lemma ut2_nonadj {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I : Finset α} (hIind : G.IsIndepSet (I : Set α))
    {x z : α} (hx : x ∉ I) (hz : z ∉ I) (hne : x ≠ z)
    (hnadj : ¬G.Adj x z) (hinter : (indepNbhd G I x ∩ indepNbhd G I z).Nonempty) :
    (indepNbhd G I x \ indepNbhd G I z).card + (indepNbhd G I z \ indepNbhd G I x).card ≤ 2 := by
  have h := (indepNbhd_symmDiff_bounds ht5 hIind hx hz hne).2 hnadj hinter
  dsimp only at h
  exact h

/-- No induced 6-vertex tree `{c; x₁, x₂, x₃, y - w}` (a 4-star centered at `c` with one pendant
leaf `w` attached solely to `y`) when `largestInducedTreeSize G ≤ 5`. -/
private lemma no_star4_pendant_of_tree_le_five {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {c x₁ x₂ x₃ y w : α}
    (hcx1 : G.Adj c x₁) (hcx2 : G.Adj c x₂) (hcx3 : G.Adj c x₃) (hcy : G.Adj c y) (hyw : G.Adj y w)
    (hn12 : ¬G.Adj x₁ x₂) (hn13 : ¬G.Adj x₁ x₃) (hn1y : ¬G.Adj x₁ y)
    (hn23 : ¬G.Adj x₂ x₃) (hn2y : ¬G.Adj x₂ y) (hn3y : ¬G.Adj x₃ y)
    (hncw : ¬G.Adj c w) (hn1w : ¬G.Adj x₁ w) (hn2w : ¬G.Adj x₂ w) (hn3w : ¬G.Adj x₃ w)
    (hne12 : x₁ ≠ x₂) (hne13 : x₁ ≠ x₃) (hne1y : x₁ ≠ y)
    (hne23 : x₂ ≠ x₃) (hne2y : x₂ ≠ y) (hne3y : x₃ ≠ y)
    (hncw_ne : c ≠ w) (hn1w_ne : x₁ ≠ w) (hn2w_ne : x₂ ≠ w) (hn3w_ne : x₃ ≠ w) : False := by
  have hT5 : (G.induce ((insert c ({x₁, x₂, x₃, y} : Finset α) : Finset α) : Set α)).IsTree :=
    isTree_induce_star c {x₁, x₂, x₃, y} (by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> assumption) (by
      intro u hu v hv hne hadj
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
      all_goals first
        | exact hne rfl
        | exact hn12 hadj | exact hn12 hadj.symm
        | exact hn13 hadj | exact hn13 hadj.symm
        | exact hn1y hadj | exact hn1y hadj.symm
        | exact hn23 hadj | exact hn23 hadj.symm
        | exact hn2y hadj | exact hn2y hadj.symm
        | exact hn3y hadj | exact hn3y hadj.symm)
  have hw_not : w ∉ insert c ({x₁, x₂, x₃, y} : Finset α) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hncw_ne.symm, hn1w_ne.symm, hn2w_ne.symm, hn3w_ne.symm, hyw.ne.symm⟩
  have hT6 := isTree_induce_insert_of_unique_adj hT5 hw_not (by simp) hyw.symm (by
    intro u hu hwu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact (hncw hwu.symm).elim
    · exact (hn1w hwu.symm).elim
    · exact (hn2w hwu.symm).elim
    · exact (hn3w hwu.symm).elim
    · rfl)
  have hc_not : c ∉ ({x₁, x₂, x₃, y} : Finset α) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hcx1.ne, hcx2.ne, hcx3.ne, hcy.ne⟩
  have h4 : ({x₁, x₂, x₃, y} : Finset α).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hne12, hne13, hne1y]),
      Finset.card_insert_of_notMem (by simp [hne23, hne2y]),
      Finset.card_pair hne3y]
  have hcard : (insert w (insert c ({x₁, x₂, x₃, y} : Finset α))).card = 6 := by
    rw [Finset.card_insert_of_notMem hw_not, Finset.card_insert_of_notMem hc_not, h4]
  have hle := card_le_largestInducedTreeSize hT6
  omega

/-- No induced 6-vertex double-star `{a₁, a₂} - x - y - {b₁, b₂}` when
`largestInducedTreeSize G ≤ 5`. -/
private lemma no_doubleStar6_of_tree_le_five {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {x y a₁ a₂ b₁ b₂ : α}
    (hxy : G.Adj x y)
    (hxa1 : G.Adj x a₁) (hxa2 : G.Adj x a₂) (hyb1 : G.Adj y b₁) (hyb2 : G.Adj y b₂)
    (hnya1 : ¬G.Adj y a₁) (hnya2 : ¬G.Adj y a₂) (hnxb1 : ¬G.Adj x b₁) (hnxb2 : ¬G.Adj x b₂)
    (hna12 : ¬G.Adj a₁ a₂) (hnb12 : ¬G.Adj b₁ b₂)
    (hna1b1 : ¬G.Adj a₁ b₁) (hna1b2 : ¬G.Adj a₁ b₂)
    (hna2b1 : ¬G.Adj a₂ b₁) (hna2b2 : ¬G.Adj a₂ b₂)
    (hnea12 : a₁ ≠ a₂) (hneb12 : b₁ ≠ b₂)
    (hnea1b1 : a₁ ≠ b₁) (hnea1b2 : a₁ ≠ b₂) (hnea2b1 : a₂ ≠ b₁) (hnea2b2 : a₂ ≠ b₂)
    (hyna1 : y ≠ a₁) (hyna2 : y ≠ a₂) (hxnb1 : x ≠ b₁) (hxnb2 : x ≠ b₂) : False := by
  let A : Finset α := {a₁, a₂}
  let B : Finset α := {b₁, b₂}
  have hT := isTree_induce_doubleStar hxy A B
    (by simp [A, hxa1.ne, hxa2.ne])
    (by simp [A, hyna1, hyna2])
    (by simp [B, hxnb1, hxnb2])
    (by simp [B, hyb1.ne, hyb2.ne])
    (by
      intro u hu
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> assumption)
    (by
      intro u hu
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> assumption)
    (by
      intro u hu
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> assumption)
    (by
      intro u hu
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> assumption)
    (by
      intro u hu v hv hne hadj
      simp only [A, B, Finset.mem_coe, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with (rfl | rfl) | (rfl | rfl) <;> rcases hv with (rfl | rfl) | (rfl | rfl)
      all_goals first
        | exact hne rfl
        | exact hna12 hadj | exact hna12 hadj.symm
        | exact hnb12 hadj | exact hnb12 hadj.symm
        | exact hna1b1 hadj | exact hna1b1 hadj.symm
        | exact hna1b2 hadj | exact hna1b2 hadj.symm
        | exact hna2b1 hadj | exact hna2b1 hadj.symm
        | exact hna2b2 hadj | exact hna2b2 hadj.symm)
  have hle := card_le_largestInducedTreeSize hT
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    simp only [A, B, Finset.mem_insert, Finset.mem_singleton] at hu1 hu2
    rcases hu1 with rfl | rfl <;> rcases hu2 with h | h
    · exact hnea1b1 h
    · exact hnea1b2 h
    · exact hnea2b1 h
    · exact hnea2b2 h
  have hAcard : A.card = 2 := Finset.card_pair hnea12
  have hBcard : B.card = 2 := Finset.card_pair hneb12
  have hy_not : y ∉ A ∪ B := by simp [A, B, hyna1, hyna2, hyb1.ne, hyb2.ne]
  have hx_not : x ∉ insert y (A ∪ B) := by simp [A, B, hxy.ne, hxa1.ne, hxa2.ne, hxnb1, hxnb2]
  rw [Finset.card_insert_of_notMem hx_not, Finset.card_insert_of_notMem hy_not,
    Finset.card_union_of_disjoint hAB_disj, hAcard, hBcard] at hle
  omega

/-! ### Section 1: Case 4 Block Definitions and Basic Helpers -/

private noncomputable def c4B4 {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (I K : Finset α) (b : α) : Finset α :=
  open scoped Classical in
  Finset.univ.filter (fun z => z ∉ I ∧ indepNbhd G I z = insert b K)

private noncomputable def c4B3 {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (I K : Finset α) (b : α) : Finset α :=
  open scoped Classical in
  Finset.univ.filter (fun y => y ∉ I ∧ b ∈ indepNbhd G I y ∧
    (indepNbhd G I y).card = 3 ∧ indepNbhd G I y ⊆ insert b K)

private noncomputable def c4Bhi {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (I K : Finset α) (b : α) : Finset α :=
  c4B4 G I K b ∪ c4B3 G I K b

private noncomputable def c4S1 {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (I : Finset α) (b : α) : Finset α :=
  open scoped Classical in
  Finset.univ.filter (fun u => u ∉ I ∧ indepNbhd G I u = {b})

private noncomputable def c4U {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (I K : Finset α) (b : α) : Finset α :=
  c4Bhi G I K b ∪ insert b (c4S1 G I b)

private noncomputable def c4SK {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (I K : Finset α) : Finset α :=
  open scoped Classical in
  Finset.univ.filter (fun q => q ∉ I ∧ indepNbhd G I q ⊆ K)

private noncomputable def c4L4 {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (I K : Finset α) : Finset α :=
  open scoped Classical in
  (I \ K).filter (fun b => (c4B4 G I K b).Nonempty)

private lemma mem_c4B4 {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {I K : Finset α} {b z : α} :
    z ∈ c4B4 G I K b ↔ z ∉ I ∧ indepNbhd G I z = insert b K := by
  classical
  simp [c4B4]

private lemma mem_c4B3 {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {I K : Finset α} {b y : α} :
    y ∈ c4B3 G I K b ↔ y ∉ I ∧ b ∈ indepNbhd G I y ∧
      (indepNbhd G I y).card = 3 ∧ indepNbhd G I y ⊆ insert b K := by
  classical
  simp [c4B3]

private lemma mem_c4Bhi {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {I K : Finset α} {b y : α} :
    y ∈ c4Bhi G I K b ↔ y ∈ c4B4 G I K b ∨ y ∈ c4B3 G I K b := by
  simp [c4Bhi]

private lemma mem_c4S1 {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {I : Finset α} {b u : α} :
    u ∈ c4S1 G I b ↔ u ∉ I ∧ indepNbhd G I u = {b} := by
  classical
  simp [c4S1]

private lemma mem_c4SK {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {I K : Finset α} {q : α} :
    q ∈ c4SK G I K ↔ q ∉ I ∧ indepNbhd G I q ⊆ K := by
  classical
  simp [c4SK]

private lemma mem_c4L4 {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {I K : Finset α} {b : α} :
    b ∈ c4L4 G I K ↔ b ∈ I \ K ∧ (c4B4 G I K b).Nonempty := by
  classical
  simp [c4L4]

private lemma c4S1_insert_clique {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {I : Finset α} (hIind : G.IsIndepSet (I : Set α))
    (hImax : ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ I.card)
    {b : α} (hbI : b ∈ I) :
    ∀ x ∈ insert b (c4S1 G I b), ∀ y ∈ insert b (c4S1 G I b), x ≠ y → G.Adj x y := by
  intro x hx y hy hxy
  rcases Finset.mem_insert.mp hx with hxb | hxS
  · subst x
    rcases Finset.mem_insert.mp hy with hyb | hyS
    · subst y; exact (hxy rfl).elim
    · have hyM := (mem_c4S1.mp hyS).2
      exact (mem_indepNbhd.mp (hyM ▸ Finset.mem_singleton_self b)).2.symm
  · rcases Finset.mem_insert.mp hy with hyb | hyS
    · subst y
      have hxM := (mem_c4S1.mp hxS).2
      exact (mem_indepNbhd.mp (hxM ▸ Finset.mem_singleton_self b)).2
    · exact s1_adj_of_max_indep hIind hImax hbI
        (mem_c4S1.mp hxS).1 (mem_c4S1.mp hyS).1 (mem_c4S1.mp hxS).2 (mem_c4S1.mp hyS).2 hxy

private lemma c4Bhi_props {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {I K : Finset α} {b y : α}
    (hy : y ∈ c4Bhi G I K b) :
    y ∉ I ∧ b ∈ indepNbhd G I y ∧ indepNbhd G I y ⊆ insert b K := by
  rcases mem_c4Bhi.mp hy with h4 | h3
  · obtain ⟨hyI, hMy⟩ := mem_c4B4.mp h4
    exact ⟨hyI, by rw [hMy]; exact Finset.mem_insert_self b K, by rw [hMy]⟩
  · obtain ⟨hyI, hbM, _, hsub⟩ := mem_c4B3.mp h3
    exact ⟨hyI, hbM, hsub⟩

private lemma c4B3_miss_K {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {I K : Finset α} (hK3 : K.card = 3)
    {b y : α} (hbL : b ∈ I \ K) (hy : y ∈ c4B3 G I K b) :
    (indepNbhd G I y ∩ K).card = 2 ∧
    ∃ a_miss ∈ K, a_miss ∉ indepNbhd G I y ∧ indepNbhd G I y ∩ K = K.erase a_miss := by
  obtain ⟨_, hbM, hcard3, hsub⟩ := mem_c4B3.mp hy
  have hb_notK : b ∉ K := (Finset.mem_sdiff.mp hbL).2
  have hinter_eq : indepNbhd G I y ∩ K = (indepNbhd G I y).erase b := by
    ext a
    simp only [Finset.mem_inter, Finset.mem_erase]
    constructor
    · rintro ⟨haM, haK⟩
      exact ⟨fun h => hb_notK (h ▸ haK), haM⟩
    · rintro ⟨hab, haM⟩
      exact ⟨haM, (Finset.mem_insert.mp (hsub haM)).resolve_left hab⟩
  have hcard2 : (indepNbhd G I y ∩ K).card = 2 := by
    rw [hinter_eq, Finset.card_erase_of_mem hbM, hcard3]
  have hsdiff1 : (K \ (indepNbhd G I y ∩ K)).card = 1 := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_right (s₁ := indepNbhd G I y) (s₂ := K))
    omega
  obtain ⟨a_miss, ha_eq⟩ := Finset.card_eq_one.mp hsdiff1
  have ha_mem : a_miss ∈ K \ (indepNbhd G I y ∩ K) := ha_eq ▸ Finset.mem_singleton_self a_miss
  have haK : a_miss ∈ K := (Finset.mem_sdiff.mp ha_mem).1
  have ha_notM : a_miss ∉ indepNbhd G I y := fun hm =>
    (Finset.mem_sdiff.mp ha_mem).2 (Finset.mem_inter.mpr ⟨hm, haK⟩)
  refine ⟨hcard2, a_miss, haK, ha_notM, ?_⟩
  ext a
  simp only [Finset.mem_inter, Finset.mem_erase]
  constructor
  · rintro ⟨haM, haK'⟩
    exact ⟨fun h => ha_notM (h ▸ haM), haK'⟩
  · rintro ⟨hane, haK'⟩
    refine ⟨?_, haK'⟩
    by_contra hnot
    have hm : a ∈ K \ (indepNbhd G I y ∩ K) :=
      Finset.mem_sdiff.mpr ⟨haK', fun h => hnot (Finset.mem_inter.mp h).1⟩
    rw [ha_eq, Finset.mem_singleton] at hm
    exact hane hm

private lemma c4B4_adj_B3_other {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I K : Finset α} (hIind : G.IsIndepSet (I : Set α)) (hK3 : K.card = 3)
    {b₁ b₂ z y : α} (hb₁L : b₁ ∈ I \ K) (hb₂L : b₂ ∈ I \ K) (hb12 : b₁ ≠ b₂)
    (hz : z ∈ c4B4 G I K b₁) (hy : y ∈ c4B3 G I K b₂) :
    G.Adj z y := by
  obtain ⟨hzI, hMz⟩ := mem_c4B4.mp hz
  obtain ⟨hyI, hb2M, hMy3, hMysub⟩ := mem_c4B3.mp hy
  have ⟨hMyK2, _⟩ := c4B3_miss_K hK3 hb₂L hy
  have hb1_notK : b₁ ∉ K := (Finset.mem_sdiff.mp hb₁L).2
  have hMz4 : (indepNbhd G I z).card = 4 := by
    rw [hMz, Finset.card_insert_of_notMem hb1_notK, hK3]
  have hzy_ne : z ≠ y := by
    intro h
    rw [h] at hMz4
    omega
  have hinter_eq : indepNbhd G I z ∩ indepNbhd G I y = indepNbhd G I y ∩ K := by
    ext a
    simp only [Finset.mem_inter, hMz, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | haK, haMy⟩
      · exfalso
        rcases Finset.mem_insert.mp (hMysub haMy) with h12 | hb1K
        · exact hb12 h12
        · exact hb1_notK hb1K
      · exact ⟨haMy, haK⟩
    · rintro ⟨haMy, haK⟩
      exact ⟨Or.inr haK, haMy⟩
  have hinter_card : (indepNbhd G I z ∩ indepNbhd G I y).card = 2 := by
    rw [hinter_eq, hMyK2]
  by_contra hnadj
  have hbd := ut2_nonadj ht5 hIind hzI hyI hzy_ne hnadj (Finset.card_pos.mp (by omega))
  have h1 := Finset.card_sdiff_add_card_inter (indepNbhd G I z) (indepNbhd G I y)
  have h2 := Finset.card_sdiff_add_card_inter (indepNbhd G I y) (indepNbhd G I z)
  have hcomm : (indepNbhd G I y ∩ indepNbhd G I z).card = (indepNbhd G I z ∩ indepNbhd G I y).card := by
    rw [Finset.inter_comm]
  omega

private lemma c4B3_same_K_of_ne {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I K : Finset α} (hIind : G.IsIndepSet (I : Set α)) (hK3 : K.card = 3)
    {b₁ b₂ y₁ y₂ : α} (hb₁L : b₁ ∈ I \ K) (hb₂L : b₂ ∈ I \ K) (hb12 : b₁ ≠ b₂)
    (hy₁ : y₁ ∈ c4B3 G I K b₁) (hy₂ : y₂ ∈ c4B3 G I K b₂) :
    indepNbhd G I y₁ ∩ K = indepNbhd G I y₂ ∩ K := by
  obtain ⟨hy1I, hb1M, hM1_3, hM1sub⟩ := mem_c4B3.mp hy₁
  obtain ⟨hy2I, hb2M, hM2_3, hM2sub⟩ := mem_c4B3.mp hy₂
  have hb1_notK : b₁ ∉ K := (Finset.mem_sdiff.mp hb₁L).2
  have hb2_notK : b₂ ∉ K := (Finset.mem_sdiff.mp hb₂L).2
  have ⟨h1K2, _⟩ := c4B3_miss_K hK3 hb₁L hy₁
  have ⟨h2K2, _⟩ := c4B3_miss_K hK3 hb₂L hy₂
  have hy12_ne : y₁ ≠ y₂ := by
    intro h
    rw [h] at hb1M
    rcases Finset.mem_insert.mp (hM2sub hb1M) with h12 | hb1K
    · exact hb12 h12
    · exact hb1_notK hb1K
  have hinter_eq : indepNbhd G I y₁ ∩ indepNbhd G I y₂ = (indepNbhd G I y₁ ∩ K) ∩ (indepNbhd G I y₂ ∩ K) := by
    ext a
    simp only [Finset.mem_inter]
    constructor
    · rintro ⟨ha1, ha2⟩
      have haK : a ∈ K := by
        rcases Finset.mem_insert.mp (hM1sub ha1) with rfl | hK
        · rcases Finset.mem_insert.mp (hM2sub ha2) with h12 | hK'
          · exact (hb12 h12).elim
          · exact hK'
        · exact hK
      exact ⟨⟨ha1, haK⟩, ⟨ha2, haK⟩⟩
    · rintro ⟨⟨ha1, _⟩, ⟨ha2, _⟩⟩
      exact ⟨ha1, ha2⟩
  have hUle3 : ((indepNbhd G I y₁ ∩ K) ∪ (indepNbhd G I y₂ ∩ K)).card ≤ 3 := by
    have hsub : (indepNbhd G I y₁ ∩ K) ∪ (indepNbhd G I y₂ ∩ K) ⊆ K :=
      Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
    have := Finset.card_le_card hsub
    omega
  have hUI := Finset.card_union_add_card_inter (indepNbhd G I y₁ ∩ K) (indepNbhd G I y₂ ∩ K)
  have hcap_ge1 : 1 ≤ (indepNbhd G I y₁ ∩ indepNbhd G I y₂).card := by
    rw [hinter_eq]
    omega
  by_contra hneK
  have hcap_le1 : (indepNbhd G I y₁ ∩ indepNbhd G I y₂).card ≤ 1 := by
    by_contra hge2
    have hcap2 : ((indepNbhd G I y₁ ∩ K) ∩ (indepNbhd G I y₂ ∩ K)).card = 2 := by
      have hle := Finset.card_le_card (Finset.inter_subset_left
        (s₁ := indepNbhd G I y₁ ∩ K) (s₂ := indepNbhd G I y₂ ∩ K))
      rw [hinter_eq] at hge2
      omega
    have heq1 : (indepNbhd G I y₁ ∩ K) ∩ (indepNbhd G I y₂ ∩ K) = indepNbhd G I y₁ ∩ K :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have heq2 : (indepNbhd G I y₁ ∩ K) ∩ (indepNbhd G I y₂ ∩ K) = indepNbhd G I y₂ ∩ K :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact hneK (heq1.symm.trans heq2)
  have h1 := Finset.card_sdiff_add_card_inter (indepNbhd G I y₁) (indepNbhd G I y₂)
  have h2 := Finset.card_sdiff_add_card_inter (indepNbhd G I y₂) (indepNbhd G I y₁)
  have hcomm : (indepNbhd G I y₂ ∩ indepNbhd G I y₁).card = (indepNbhd G I y₁ ∩ indepNbhd G I y₂).card := by
    rw [Finset.inter_comm]
  by_cases hadj : G.Adj y₁ y₂
  · have hbd := ut2_adj ht5 hIind hy1I hy2I hadj
    omega
  · have hbd := ut2_nonadj ht5 hIind hy1I hy2I hy12_ne hadj (Finset.card_pos.mp (by omega))
    omega

private lemma c4L4_card_ge2 {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {I K : Finset α} (hK3 : K.card = 3)
    (hF4_ge2 : 2 ≤ (((Finset.univ \ I).filter (fun x => (indepNbhd G I x).card = 4)).image (indepNbhd G I)).card)
    (hKall : ∀ A ∈ ((Finset.univ \ I).filter (fun x => (indepNbhd G I x).card = 4)).image (indepNbhd G I), K ⊆ A) :
    (∀ z : α, z ∉ I → (indepNbhd G I z).card = 4 → K ⊆ indepNbhd G I z) ∧
    2 ≤ (c4L4 G I K).card := by
  have hS4_core : ∀ z : α, z ∉ I → (indepNbhd G I z).card = 4 → K ⊆ indepNbhd G I z := by
    intro z hz h4
    exact hKall (indepNbhd G I z) (Finset.mem_image.mpr
      ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz⟩, h4⟩, rfl⟩)
  refine ⟨hS4_core, ?_⟩
  have hsub : (((Finset.univ \ I).filter (fun x => (indepNbhd G I x).card = 4)).image (indepNbhd G I)) ⊆
      (c4L4 G I K).image (fun b => insert b K) := by
    intro A hA
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hA
    have hzI : z ∉ I := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).2
    have hz4 : (indepNbhd G I z).card = 4 := (Finset.mem_filter.mp hz).2
    have hKz : K ⊆ indepNbhd G I z := hS4_core z hzI hz4
    have hsd1 : (indepNbhd G I z \ K).card = 1 := by
      have h := Finset.card_sdiff_add_card_eq_card hKz
      omega
    obtain ⟨b, hbeq⟩ := Finset.card_eq_one.mp hsd1
    have hb_mem : b ∈ indepNbhd G I z \ K := hbeq ▸ Finset.mem_singleton_self b
    have hbMz : b ∈ indepNbhd G I z := (Finset.mem_sdiff.mp hb_mem).1
    have hb_notK : b ∉ K := (Finset.mem_sdiff.mp hb_mem).2
    have hbL : b ∈ I \ K := Finset.mem_sdiff.mpr ⟨(mem_indepNbhd.mp hbMz).1, hb_notK⟩
    have hMz_eq : indepNbhd G I z = insert b K := by
      ext a
      simp only [Finset.mem_insert]
      constructor
      · intro ha
        by_cases haK : a ∈ K
        · exact Or.inr haK
        · left
          exact Finset.mem_singleton.mp (hbeq ▸ Finset.mem_sdiff.mpr ⟨ha, haK⟩)
      · rintro (rfl | haK)
        · exact hbMz
        · exact hKz haK
    exact Finset.mem_image.mpr ⟨b, mem_c4L4.mpr ⟨hbL, z, mem_c4B4.mpr ⟨hzI, hMz_eq⟩⟩, hMz_eq.symm⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_image_le (s := c4L4 G I K) (f := fun b => insert b K)
  omega

/-! ### Section 2: Structural Preliminaries (`B₂ = ∅`, `S₁` Isolation, No Pure `S₁` Leaf) -/

/-- No vertex outside `I` can have `|M(x)| = 2` and `|M(x) ∩ (I \ K)| = 1`. -/
private lemma case4_no_B2 {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I K : Finset α} (hIind : G.IsIndepSet (I : Set α)) (hK3 : K.card = 3)
    (hL4_2 : 2 ≤ (c4L4 G I K).card)
    (hno_multiL : ∀ v : α, v ∉ I → (indepNbhd G I v ∩ (I \ K)).card ≤ 1)
    {x b : α} (hxI : x ∉ I) (hbL : b ∈ I \ K) (hbMx : b ∈ indepNbhd G I x)
    (hMx2 : (indepNbhd G I x).card = 2) : False := by
  have hsub : indepNbhd G I x ⊆ insert b K := by
    intro a ha
    rw [Finset.mem_insert]
    by_cases haK : a ∈ K
    · exact Or.inr haK
    · left
      have haL : a ∈ indepNbhd G I x ∩ (I \ K) :=
        Finset.mem_inter.mpr ⟨ha, Finset.mem_sdiff.mpr ⟨(mem_indepNbhd.mp ha).1, haK⟩⟩
      have hb_in : b ∈ indepNbhd G I x ∩ (I \ K) := Finset.mem_inter.mpr ⟨hbMx, hbL⟩
      by_contra hab
      have hpair : ({a, b} : Finset α) ⊆ indepNbhd G I x ∩ (I \ K) := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl <;> assumption
      have hle := Finset.card_le_card hpair
      rw [Finset.card_pair hab] at hle
      have := hno_multiL x hxI
      omega
  have her1 : ((indepNbhd G I x).erase b).card = 1 := by
    rw [Finset.card_erase_of_mem hbMx, hMx2]
  obtain ⟨a₀, ha0eq⟩ := Finset.card_eq_one.mp her1
  have ha0_mem : a₀ ∈ (indepNbhd G I x).erase b := ha0eq ▸ Finset.mem_singleton_self a₀
  have ha0b : a₀ ≠ b := (Finset.mem_erase.mp ha0_mem).1
  have ha0Mx : a₀ ∈ indepNbhd G I x := (Finset.mem_erase.mp ha0_mem).2
  have ha0K : a₀ ∈ K := (Finset.mem_insert.mp (hsub ha0Mx)).resolve_left ha0b
  obtain ⟨b', hb'L4, hb'ne⟩ := Finset.exists_mem_ne (by omega : 1 < (c4L4 G I K).card) b
  obtain ⟨hb'L, z, hzB4⟩ := mem_c4L4.mp hb'L4
  obtain ⟨hzI, hMz⟩ := mem_c4B4.mp hzB4
  have hb'_notK : b' ∉ K := (Finset.mem_sdiff.mp hb'L).2
  have hMz4 : (indepNbhd G I z).card = 4 := by
    rw [hMz, Finset.card_insert_of_notMem hb'_notK, hK3]
  have hxz_ne : x ≠ z := by
    intro h
    rw [h] at hMx2
    omega
  have hinter_eq : indepNbhd G I x ∩ indepNbhd G I z = {a₀} := by
    ext u
    simp only [Finset.mem_inter, Finset.mem_singleton, hMz, Finset.mem_insert]
    constructor
    · rintro ⟨huMx, rfl | huK⟩
      · exfalso
        rcases Finset.mem_insert.mp (hsub huMx) with hbb | hb'K
        · exact hb'ne hbb
        · exact hb'_notK hb'K
      · have hub : u ≠ b := fun h => (Finset.mem_sdiff.mp hbL).2 (h ▸ huK)
        exact Finset.mem_singleton.mp (ha0eq ▸ Finset.mem_erase.mpr ⟨hub, huMx⟩)
    · rintro rfl
      exact ⟨ha0Mx, Or.inr ha0K⟩
  have hinter1 : (indepNbhd G I x ∩ indepNbhd G I z).card = 1 := by
    rw [hinter_eq, Finset.card_singleton]
  have h1 := Finset.card_sdiff_add_card_inter (indepNbhd G I x) (indepNbhd G I z)
  have h2 := Finset.card_sdiff_add_card_inter (indepNbhd G I z) (indepNbhd G I x)
  have hcomm : (indepNbhd G I z ∩ indepNbhd G I x).card = (indepNbhd G I x ∩ indepNbhd G I z).card := by
    rw [Finset.inter_comm]
  by_cases hadj : G.Adj x z
  · have hbd := ut2_adj ht5 hIind hxI hzI hadj
    omega
  · have hbd := ut2_nonadj ht5 hIind hxI hzI hxz_ne hadj ⟨a₀, hinter_eq ▸ Finset.mem_singleton_self a₀⟩
    omega

/-- Every vertex of `G` belongs to `K`, `S_K`, or `U_b` for some `b ∈ I \ K`. -/
private lemma case4_vertex_cover {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I K : Finset α} (hIind : G.IsIndepSet (I : Set α))
    (hImax : ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ I.card)
    (hK3 : K.card = 3)
    (hS4_core : ∀ z : α, z ∉ I → (indepNbhd G I z).card = 4 → K ⊆ indepNbhd G I z)
    (hL4_2 : 2 ≤ (c4L4 G I K).card)
    (hno_multiL : ∀ v : α, v ∉ I → (indepNbhd G I v ∩ (I \ K)).card ≤ 1) :
    ∀ v : α, v ∈ K ∨ v ∈ c4SK G I K ∨ ∃ b ∈ I \ K, v ∈ c4U G I K b := by
  intro v
  by_cases hvI : v ∈ I
  · by_cases hvK : v ∈ K
    · exact Or.inl hvK
    · exact Or.inr (Or.inr ⟨v, Finset.mem_sdiff.mpr ⟨hvI, hvK⟩,
        Finset.mem_union_right _ (Finset.mem_insert_self v _)⟩)
  · have hbd := indepNbhd_card_bounds ht5 hIind hImax hvI
    have hLle := hno_multiL v hvI
    by_cases hL0 : (indepNbhd G I v ∩ (I \ K)).card = 0
    · right
      left
      refine mem_c4SK.mpr ⟨hvI, fun a ha => ?_⟩
      by_contra haK
      have ha_in : a ∈ indepNbhd G I v ∩ (I \ K) :=
        Finset.mem_inter.mpr ⟨ha, Finset.mem_sdiff.mpr ⟨(mem_indepNbhd.mp ha).1, haK⟩⟩
      have := Finset.card_pos.mpr ⟨a, ha_in⟩
      omega
    · right
      right
      obtain ⟨b, hb_in⟩ := Finset.card_pos.mp (by omega : 0 < (indepNbhd G I v ∩ (I \ K)).card)
      have hbMv : b ∈ indepNbhd G I v := (Finset.mem_inter.mp hb_in).1
      have hbL : b ∈ I \ K := (Finset.mem_inter.mp hb_in).2
      have hsub : indepNbhd G I v ⊆ insert b K := by
        intro a ha
        rw [Finset.mem_insert]
        by_cases haK : a ∈ K
        · exact Or.inr haK
        · left
          have ha_in : a ∈ indepNbhd G I v ∩ (I \ K) :=
            Finset.mem_inter.mpr ⟨ha, Finset.mem_sdiff.mpr ⟨(mem_indepNbhd.mp ha).1, haK⟩⟩
          by_contra hab
          have hpair : ({a, b} : Finset α) ⊆ indepNbhd G I v ∩ (I \ K) := by
            intro u hu
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl <;> assumption
          have hle := Finset.card_le_card hpair
          rw [Finset.card_pair hab] at hle
          omega
      refine ⟨b, hbL, ?_⟩
      have hcases : (indepNbhd G I v).card = 1 ∨ (indepNbhd G I v).card = 2 ∨
          (indepNbhd G I v).card = 3 ∨ (indepNbhd G I v).card = 4 := by omega
      rcases hcases with h1 | h2 | h3 | h4
      · have hMv_eq : indepNbhd G I v = {b} :=
          (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hbMv) (by simp [h1])).symm
        exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (mem_c4S1.mpr ⟨hvI, hMv_eq⟩))
      · exact (case4_no_B2 ht5 hIind hK3 hL4_2 hno_multiL hvI hbL hbMv h2).elim
      · exact Finset.mem_union_left _ (mem_c4Bhi.mpr (Or.inr (mem_c4B3.mpr ⟨hvI, hbMv, h3, hsub⟩)))
      · have hKv : K ⊆ indepNbhd G I v := hS4_core v hvI h4
        have hMv_eq : indepNbhd G I v = insert b K := by
          ext a
          simp only [Finset.mem_insert]
          constructor
          · intro ha
            exact Finset.mem_insert.mp (hsub ha)
          · rintro (rfl | haK)
            · exact hbMv
            · exact hKv haK
        exact Finset.mem_union_left _ (mem_c4Bhi.mpr (Or.inl (mem_c4B4.mpr ⟨hvI, hMv_eq⟩)))

/-- Complete vertex partition `Finset.univ = (K ∪ S_K) ⊔ ⨆_{b ∈ L} U_b` and pairwise disjointness. -/
private lemma case4_vertex_partition {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I K : Finset α} (hIind : G.IsIndepSet (I : Set α))
    (hImax : ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ I.card)
    (hKI : K ⊆ I) (hK3 : K.card = 3)
    (hS4_core : ∀ z : α, z ∉ I → (indepNbhd G I z).card = 4 → K ⊆ indepNbhd G I z)
    (hL4_2 : 2 ≤ (c4L4 G I K).card)
    (hno_multiL : ∀ v : α, v ∉ I → (indepNbhd G I v ∩ (I \ K)).card ≤ 1) :
    (∀ v : α, v ∈ K ∨ v ∈ c4SK G I K ∨ ∃ b ∈ I \ K, v ∈ c4U G I K b) ∧
    (∀ b ∈ I \ K, Disjoint (c4Bhi G I K b) (insert b (c4S1 G I b))) ∧
    (∀ b₁ ∈ I \ K, ∀ b₂ ∈ I \ K, b₁ ≠ b₂ → Disjoint (c4U G I K b₁) (c4U G I K b₂)) ∧
    Disjoint (K ∪ c4SK G I K) ((I \ K).biUnion (c4U G I K)) := by
  refine ⟨case4_vertex_cover ht5 hIind hImax hK3 hS4_core hL4_2 hno_multiL, ?_, ?_, ?_⟩
  · intro b hbL
    rw [Finset.disjoint_left]
    intro y hyB hyC
    have ⟨hyI, _, _⟩ := c4Bhi_props hyB
    rcases Finset.mem_insert.mp hyC with rfl | hyS1
    · exact hyI (Finset.mem_sdiff.mp hbL).1
    · have hMy1 : (indepNbhd G I y).card = 1 := by
        rw [(mem_c4S1.mp hyS1).2, Finset.card_singleton]
      rcases mem_c4Bhi.mp hyB with h4 | h3
      · have h4c : (indepNbhd G I y).card = 4 := by
          rw [(mem_c4B4.mp h4).2, Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hbL).2, hK3]
        omega
      · have h3c := (mem_c4B3.mp h3).2.2.1
        omega
  · intro b₁ hb₁L b₂ hb₂L hb12
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have h1 : v = b₁ ∨ (v ∉ I ∧ b₁ ∈ indepNbhd G I v ∧ indepNbhd G I v ⊆ insert b₁ K) := by
      rcases Finset.mem_union.mp hv1 with hB | hC
      · exact Or.inr (c4Bhi_props hB)
      · rcases Finset.mem_insert.mp hC with rfl | hS
        · exact Or.inl rfl
        · obtain ⟨hvI, hM⟩ := mem_c4S1.mp hS
          exact Or.inr ⟨hvI, hM ▸ Finset.mem_singleton_self b₁,
            hM ▸ Finset.singleton_subset_iff.mpr (Finset.mem_insert_self b₁ K)⟩
    have h2 : v = b₂ ∨ (v ∉ I ∧ b₂ ∈ indepNbhd G I v ∧ indepNbhd G I v ⊆ insert b₂ K) := by
      rcases Finset.mem_union.mp hv2 with hB | hC
      · exact Or.inr (c4Bhi_props hB)
      · rcases Finset.mem_insert.mp hC with rfl | hS
        · exact Or.inl rfl
        · obtain ⟨hvI, hM⟩ := mem_c4S1.mp hS
          exact Or.inr ⟨hvI, hM ▸ Finset.mem_singleton_self b₂,
            hM ▸ Finset.singleton_subset_iff.mpr (Finset.mem_insert_self b₂ K)⟩
    rcases h1 with rfl | ⟨hvI, hb1M, hsub1⟩
    · rcases h2 with h12 | ⟨hvI, _, _⟩
      · exact hb12 h12
      · exact hvI (Finset.mem_sdiff.mp hb₁L).1
    · rcases h2 with rfl | ⟨_, hb2M, _⟩
      · exact hvI (Finset.mem_sdiff.mp hb₂L).1
      · rcases Finset.mem_insert.mp (hsub1 hb2M) with h21 | hb2K
        · exact hb12 h21.symm
        · exact (Finset.mem_sdiff.mp hb₂L).2 hb2K
  · rw [Finset.disjoint_left]
    intro v hv1 hv2
    obtain ⟨b, hbL, hvU⟩ := Finset.mem_biUnion.mp hv2
    have hbI : b ∈ I := (Finset.mem_sdiff.mp hbL).1
    have hb_notK : b ∉ K := (Finset.mem_sdiff.mp hbL).2
    rcases Finset.mem_union.mp hv1 with hvK | hvSK
    · rcases Finset.mem_union.mp hvU with hB | hC
      · exact (c4Bhi_props hB).1 (hKI hvK)
      · rcases Finset.mem_insert.mp hC with rfl | hS
        · exact hb_notK hvK
        · exact (mem_c4S1.mp hS).1 (hKI hvK)
    · obtain ⟨hvI, hMvK⟩ := mem_c4SK.mp hvSK
      rcases Finset.mem_union.mp hvU with hB | hC
      · exact hb_notK (hMvK (c4Bhi_props hB).2.1)
      · rcases Finset.mem_insert.mp hC with rfl | hS
        · exact hvI hbI
        · exact hb_notK (hMvK ((mem_c4S1.mp hS).2 ▸ Finset.mem_singleton_self b))

/-- No edge between `S₁(b)` (`b ∈ L`) and `S_K`. -/
private lemma case4_s1_no_SK {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I K : Finset α} (hIind : G.IsIndepSet (I : Set α))
    (hImax : ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ I.card)
    (hKI : K ⊆ I) (hK3 : K.card = 3)
    (hL4_2 : 2 ≤ (c4L4 G I K).card)
    {b u q : α} (hbL : b ∈ I \ K) (hu : u ∈ c4S1 G I b) (hq : q ∈ c4SK G I K) :
    ¬G.Adj u q := by
  intro huq
  obtain ⟨huI, hMu⟩ := mem_c4S1.mp hu
  obtain ⟨hqI, hMqK⟩ := mem_c4SK.mp hq
  have hbI : b ∈ I := (Finset.mem_sdiff.mp hbL).1
  have hb_notK : b ∉ K := (Finset.mem_sdiff.mp hbL).2
  have hdisj_uq : Disjoint (indepNbhd G I u) (indepNbhd G I q) := by
    rw [hMu, Finset.disjoint_singleton_left]
    exact fun h => hb_notK (hMqK h)
  have hMq_le2 : (indepNbhd G I q).card ≤ 2 := by
    have hbd := ut2_adj ht5 hIind huI hqI huq
    rw [Finset.sdiff_eq_self_of_disjoint hdisj_uq,
      Finset.sdiff_eq_self_of_disjoint hdisj_uq.symm, hMu, Finset.card_singleton] at hbd
    omega
  have hMq_ge1 : 1 ≤ (indepNbhd G I q).card := (indepNbhd_card_bounds ht5 hIind hImax hqI).1
  obtain ⟨a₀, ha0Mq⟩ := Finset.card_pos.mp (by omega : 0 < (indepNbhd G I q).card)
  have ha0K : a₀ ∈ K := hMqK ha0Mq
  have ha0I : a₀ ∈ I := hKI ha0K
  have hKdiff_pos : 0 < (K \ indepNbhd G I q).card := by
    have h := Finset.card_sdiff_add_card_eq_card hMqK
    omega
  obtain ⟨a₁, ha1diff⟩ := Finset.card_pos.mp hKdiff_pos
  have ha1K : a₁ ∈ K := (Finset.mem_sdiff.mp ha1diff).1
  have ha1_notMq : a₁ ∉ indepNbhd G I q := (Finset.mem_sdiff.mp ha1diff).2
  have ha1I : a₁ ∈ I := hKI ha1K
  have ha01 : a₀ ≠ a₁ := fun h => ha1_notMq (h ▸ ha0Mq)
  obtain ⟨b', hb'L4, hb'ne⟩ := Finset.exists_mem_ne (by omega : 1 < (c4L4 G I K).card) b
  obtain ⟨hb'L, z, hzB4⟩ := mem_c4L4.mp hb'L4
  obtain ⟨hzI, hMz⟩ := mem_c4B4.mp hzB4
  have hb'I : b' ∈ I := (Finset.mem_sdiff.mp hb'L).1
  have hb'_notK : b' ∉ K := (Finset.mem_sdiff.mp hb'L).2
  have hMz4 : (indepNbhd G I z).card = 4 := by
    rw [hMz, Finset.card_insert_of_notMem hb'_notK, hK3]
  have hnuz : ¬G.Adj u z := by
    intro huz
    have hdisj : Disjoint (indepNbhd G I u) (indepNbhd G I z) := by
      rw [hMu, Finset.disjoint_singleton_left, hMz, Finset.mem_insert]
      exact not_or.mpr ⟨hb'ne.symm, hb_notK⟩
    have hbd := ut2_adj ht5 hIind huI hzI huz
    rw [Finset.sdiff_eq_self_of_disjoint hdisj,
      Finset.sdiff_eq_self_of_disjoint hdisj.symm, hMu, Finset.card_singleton, hMz4] at hbd
    omega
  have hbu : G.Adj b u := (mem_indepNbhd.mp (hMu ▸ Finset.mem_singleton_self b)).2.symm
  have hzb' : G.Adj z b' := (mem_indepNbhd.mp (hMz ▸ Finset.mem_insert_self b' K)).2
  have hza1 : G.Adj z a₁ := (mem_indepNbhd.mp (hMz ▸ Finset.mem_insert_of_mem ha1K)).2
  have hza0 : G.Adj z a₀ := (mem_indepNbhd.mp (hMz ▸ Finset.mem_insert_of_mem ha0K)).2
  have hqa0 : G.Adj q a₀ := (mem_indepNbhd.mp ha0Mq).2
  have hnu_I : ∀ c ∈ I, c ≠ b → ¬G.Adj u c := fun c hcI hcb hadj => by
    have hm : c ∈ indepNbhd G I u := mem_indepNbhd.mpr ⟨hcI, hadj⟩
    rw [hMu, Finset.mem_singleton] at hm
    exact hcb hm
  have hnq_notK : ∀ c ∈ I, c ∉ K → ¬G.Adj q c := fun c hcI hcK hadj =>
    hcK (hMqK (mem_indepNbhd.mpr ⟨hcI, hadj⟩))
  have hnz_b : ¬G.Adj z b := fun hadj => by
    have hm : b ∈ indepNbhd G I z := mem_indepNbhd.mpr ⟨hbI, hadj⟩
    rw [hMz, Finset.mem_insert] at hm
    rcases hm with h | h
    · exact hb'ne h.symm
    · exact hb_notK h
  have huz_ne : u ≠ z := fun h => by
    have : (indepNbhd G I u).card = 1 := by rw [hMu, Finset.card_singleton]
    rw [h, hMz4] at this
    omega
  have hqz_ne : q ≠ z := fun h => by
    rw [h, hMz4] at hMq_le2
    omega
  by_cases hqz : G.Adj q z
  · exact no_broom6_of_tree_le_five ht5 hbu huq hqz hzb' hza1
      (fun h => hnq_notK b hbI hb_notK h.symm)
      (fun h => hnz_b h.symm)
      (hIind hbI hb'I hb'ne.symm)
      (hIind hbI ha1I (fun h => hb_notK (h ▸ ha1K)))
      hnuz
      (hnu_I b' hb'I hb'ne)
      (hnu_I a₁ ha1I (fun h => hb_notK (h ▸ ha1K)))
      (hnq_notK b' hb'I hb'_notK)
      (fun h => ha1_notMq (mem_indepNbhd.mpr ⟨ha1I, h⟩))
      (hIind hb'I ha1I (fun h => hb'_notK (h ▸ ha1K)))
      (fun h => hqI (h ▸ hbI))
      (fun h => hzI (h ▸ hbI))
      hb'ne.symm
      (fun h => hb_notK (h ▸ ha1K))
      huz_ne
      (fun h => huI (h ▸ hb'I))
      (fun h => huI (h ▸ ha1I))
      (fun h => hqI (h ▸ hb'I))
      (fun h => hqI (h ▸ ha1I))
      (fun h => hb'_notK (h ▸ ha1K))
  · exact no_broom6_of_tree_le_five ht5 huq hqa0 hza0.symm hzb' hza1
      (hnu_I a₀ ha0I (fun h => hb_notK (h ▸ ha0K)))
      hnuz
      (hnu_I b' hb'I hb'ne)
      (hnu_I a₁ ha1I (fun h => hb_notK (h ▸ ha1K)))
      hqz
      (hnq_notK b' hb'I hb'_notK)
      (fun h => ha1_notMq (mem_indepNbhd.mpr ⟨ha1I, h⟩))
      (hIind ha0I hb'I (fun h => hb'_notK (h ▸ ha0K)))
      (hIind ha0I ha1I ha01)
      (hIind hb'I ha1I (fun h => hb'_notK (h ▸ ha1K)))
      (fun h => huI (h ▸ ha0I))
      huz_ne
      (fun h => huI (h ▸ hb'I))
      (fun h => huI (h ▸ ha1I))
      hqz_ne
      (fun h => hqI (h ▸ hb'I))
      (fun h => hqI (h ▸ ha1I))
      (fun h => hb'_notK (h ▸ ha0K))
      ha01
      (fun h => hb'_notK (h ▸ ha1K))

/-- No edge between `S₁(b)` and `B₄(b')` for `b ≠ b'`. -/
private lemma case4_s1_no_B4_other {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I K : Finset α} (hIind : G.IsIndepSet (I : Set α)) (hK3 : K.card = 3)
    {b b' u z : α} (hbL : b ∈ I \ K) (hb'L : b' ∈ I \ K) (hbb' : b ≠ b')
    (hu : u ∈ c4S1 G I b) (hz : z ∈ c4B4 G I K b') :
    ¬G.Adj u z := by
  intro huz
  obtain ⟨huI, hMu⟩ := mem_c4S1.mp hu
  obtain ⟨hzI, hMz⟩ := mem_c4B4.mp hz
  have hdisj : Disjoint (indepNbhd G I u) (indepNbhd G I z) := by
    rw [hMu, Finset.disjoint_singleton_left, hMz, Finset.mem_insert]
    exact not_or.mpr ⟨hbb', (Finset.mem_sdiff.mp hbL).2⟩
  have hbd := ut2_adj ht5 hIind huI hzI huz
  rw [Finset.sdiff_eq_self_of_disjoint hdisj,
    Finset.sdiff_eq_self_of_disjoint hdisj.symm, hMu, Finset.card_singleton,
    hMz, Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hb'L).2, hK3] at hbd
  omega

/-- Every `u ∈ S₁(b)` is adjacent to every `y ∈ B^{hi}(b)`. -/
private lemma case4_s1_adj_Bhi_same {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I K : Finset α} (hIind : G.IsIndepSet (I : Set α))
    (hKI : K ⊆ I) (hK3 : K.card = 3) (hL4_2 : 2 ≤ (c4L4 G I K).card)
    {b u y : α} (hbL : b ∈ I \ K) (hu : u ∈ c4S1 G I b) (hy : y ∈ c4Bhi G I K b) :
    G.Adj u y := by
  obtain ⟨huI, hMu⟩ := mem_c4S1.mp hu
  have hbI : b ∈ I := (Finset.mem_sdiff.mp hbL).1
  have hb_notK : b ∉ K := (Finset.mem_sdiff.mp hbL).2
  rcases mem_c4Bhi.mp hy with h4 | h3
  · obtain ⟨hyI, hMy⟩ := mem_c4B4.mp h4
    have hMy4 : (indepNbhd G I y).card = 4 := by
      rw [hMy, Finset.card_insert_of_notMem hb_notK, hK3]
    have huy_ne : u ≠ y := fun h => by
      have : (indepNbhd G I u).card = 1 := by rw [hMu, Finset.card_singleton]
      rw [h, hMy4] at this
      omega
    have hinter : indepNbhd G I u ∩ indepNbhd G I y = {b} := by
      ext a
      simp only [Finset.mem_inter, hMu, hMy, Finset.mem_singleton, Finset.mem_insert]
      constructor
      · rintro ⟨rfl, _⟩
        rfl
      · rintro rfl
        exact ⟨rfl, Or.inl rfl⟩
    by_contra hnadj
    have hbd := ut2_nonadj ht5 hIind huI hyI huy_ne hnadj ⟨b, hinter ▸ Finset.mem_singleton_self b⟩
    have h1 := Finset.card_sdiff_add_card_inter (indepNbhd G I y) (indepNbhd G I u)
    rw [Finset.inter_comm, hinter, Finset.card_singleton, hMy4] at h1
    omega
  · obtain ⟨hyI, hbMy, hMy3, hMysub⟩ := mem_c4B3.mp h3
    obtain ⟨_, a_miss, haK, ha_notMy, _⟩ := c4B3_miss_K hK3 hbL h3
    have haI : a_miss ∈ I := hKI haK
    obtain ⟨b', hb'L4, hb'ne⟩ := Finset.exists_mem_ne (by omega : 1 < (c4L4 G I K).card) b
    obtain ⟨hb'L, z', hz'B4⟩ := mem_c4L4.mp hb'L4
    obtain ⟨hz'I, hMz'⟩ := mem_c4B4.mp hz'B4
    have hb'I : b' ∈ I := (Finset.mem_sdiff.mp hb'L).1
    have hb'_notK : b' ∉ K := (Finset.mem_sdiff.mp hb'L).2
    have hzy' : G.Adj y z' := (c4B4_adj_B3_other ht5 hIind hK3 hb'L hbL hb'ne hz'B4 h3).symm
    have hnuz' : ¬G.Adj u z' := case4_s1_no_B4_other ht5 hIind hK3 hbL hb'L hb'ne.symm hu hz'B4
    by_contra hnuy
    have hub : G.Adj u b := (mem_indepNbhd.mp (hMu ▸ Finset.mem_singleton_self b)).2
    have hby : G.Adj b y := (mem_indepNbhd.mp hbMy).2.symm
    have hz'b' : G.Adj z' b' := (mem_indepNbhd.mp (hMz' ▸ Finset.mem_insert_self b' K)).2
    have hz'a : G.Adj z' a_miss := (mem_indepNbhd.mp (hMz' ▸ Finset.mem_insert_of_mem haK)).2
    have hnu_I : ∀ c ∈ I, c ≠ b → ¬G.Adj u c := fun c hcI hcb hadj => by
      have hm : c ∈ indepNbhd G I u := mem_indepNbhd.mpr ⟨hcI, hadj⟩
      rw [hMu, Finset.mem_singleton] at hm
      exact hcb hm
    have hny_b' : ¬G.Adj y b' := fun hadj => by
      rcases Finset.mem_insert.mp (hMysub (mem_indepNbhd.mpr ⟨hb'I, hadj⟩)) with h | h
      · exact hb'ne h
      · exact hb'_notK h
    have hnz'_b : ¬G.Adj z' b := fun hadj => by
      have hm : b ∈ indepNbhd G I z' := mem_indepNbhd.mpr ⟨hbI, hadj⟩
      rw [hMz', Finset.mem_insert] at hm
      rcases hm with h | h
      · exact hb'ne h.symm
      · exact hb_notK h
    have huy_ne : u ≠ y := fun h => by
      have : (indepNbhd G I u).card = 1 := by rw [hMu, Finset.card_singleton]
      rw [h, hMy3] at this
      omega
    have huz'_ne : u ≠ z' := fun h => by
      have h1 : (indepNbhd G I u).card = 1 := by rw [hMu, Finset.card_singleton]
      have h4 : (indepNbhd G I z').card = 4 := by rw [hMz', Finset.card_insert_of_notMem hb'_notK, hK3]
      rw [h, h4] at h1
      omega
    exact no_broom6_of_tree_le_five ht5 hub hby hzy' hz'b' hz'a
      hnuy hnuz'
      (hnu_I b' hb'I hb'ne)
      (hnu_I a_miss haI (fun h => hb_notK (h ▸ haK)))
      (fun h => hnz'_b h.symm)
      (hIind hbI hb'I hb'ne.symm)
      (hIind hbI haI (fun h => hb_notK (h ▸ haK)))
      hny_b'
      (fun h => ha_notMy (mem_indepNbhd.mpr ⟨haI, h⟩))
      (hIind hb'I haI (fun h => hb'_notK (h ▸ haK)))
      huy_ne huz'_ne
      (fun h => huI (h ▸ hb'I)) (fun h => huI (h ▸ haI))
      (fun h => hz'I (h ▸ hbI)) hb'ne.symm (fun h => hb_notK (h ▸ haK))
      (fun h => hyI (h ▸ hb'I)) (fun h => hyI (h ▸ haI)) (fun h => hb'_notK (h ▸ haK))

/-- If there exists a third `L₄`-block `b'' ∉ {b, b'}`, then `S₁(b)` has no edge to `B₃(b')`. -/
private lemma case4_s1_no_B3_of_third_L4 {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I K : Finset α} (hIind : G.IsIndepSet (I : Set α))
    (hKI : K ⊆ I) (hK3 : K.card = 3)
    {b b' b'' u y' z'' : α} (hbL : b ∈ I \ K) (hb'L : b' ∈ I \ K) (hb''L : b'' ∈ I \ K)
    (hbb' : b ≠ b') (hbb'' : b ≠ b'') (hb'b'' : b' ≠ b'')
    (hu : u ∈ c4S1 G I b) (hy' : y' ∈ c4B3 G I K b') (hz'' : z'' ∈ c4B4 G I K b'') :
    ¬G.Adj u y' := by
  intro huy'
  obtain ⟨huI, hMu⟩ := mem_c4S1.mp hu
  obtain ⟨hy'I, _, _, hMy'sub⟩ := mem_c4B3.mp hy'
  obtain ⟨hz''I, hMz''⟩ := mem_c4B4.mp hz''
  obtain ⟨_, a_miss, haK, ha_notMy', _⟩ := c4B3_miss_K hK3 hb'L hy'
  have hbI : b ∈ I := (Finset.mem_sdiff.mp hbL).1
  have hb_notK : b ∉ K := (Finset.mem_sdiff.mp hbL).2
  have hb''I : b'' ∈ I := (Finset.mem_sdiff.mp hb''L).1
  have hb''_notK : b'' ∉ K := (Finset.mem_sdiff.mp hb''L).2
  have haI : a_miss ∈ I := hKI haK
  have hy'z'' : G.Adj y' z'' := (c4B4_adj_B3_other ht5 hIind hK3 hb''L hb'L hb'b''.symm hz'' hy').symm
  have hnuz'' : ¬G.Adj u z'' := case4_s1_no_B4_other ht5 hIind hK3 hbL hb''L hbb'' hu hz''
  have hbu : G.Adj b u := (mem_indepNbhd.mp (hMu ▸ Finset.mem_singleton_self b)).2.symm
  have hz''b'' : G.Adj z'' b'' := (mem_indepNbhd.mp (hMz'' ▸ Finset.mem_insert_self b'' K)).2
  have hz''a : G.Adj z'' a_miss := (mem_indepNbhd.mp (hMz'' ▸ Finset.mem_insert_of_mem haK)).2
  have hnu_I : ∀ c ∈ I, c ≠ b → ¬G.Adj u c := fun c hcI hcb hadj => by
    have hm : c ∈ indepNbhd G I u := mem_indepNbhd.mpr ⟨hcI, hadj⟩
    rw [hMu, Finset.mem_singleton] at hm
    exact hcb hm
  have hny'_I : ∀ c ∈ I, c ≠ b' → c ∉ K → ¬G.Adj y' c := fun c hcI hcb' hcK hadj => by
    rcases Finset.mem_insert.mp (hMy'sub (mem_indepNbhd.mpr ⟨hcI, hadj⟩)) with h | h
    · exact hcb' h
    · exact hcK h
  have hnz''_b : ¬G.Adj z'' b := fun hadj => by
    have hm : b ∈ indepNbhd G I z'' := mem_indepNbhd.mpr ⟨hbI, hadj⟩
    rw [hMz'', Finset.mem_insert] at hm
    rcases hm with h | h
    · exact hbb'' h
    · exact hb_notK h
  have huz''_ne : u ≠ z'' := fun h => by
    have h1 : (indepNbhd G I u).card = 1 := by rw [hMu, Finset.card_singleton]
    have h4 : (indepNbhd G I z'').card = 4 := by rw [hMz'', Finset.card_insert_of_notMem hb''_notK, hK3]
    rw [h, h4] at h1
    omega
  exact no_broom6_of_tree_le_five ht5 hbu huy' hy'z'' hz''b'' hz''a
    (fun h => hny'_I b hbI hbb' hb_notK h.symm)
    (fun h => hnz''_b h.symm)
    (hIind hbI hb''I hbb'')
    (hIind hbI haI (fun h => hb_notK (h ▸ haK)))
    hnuz''
    (hnu_I b'' hb''I hbb''.symm)
    (hnu_I a_miss haI (fun h => hb_notK (h ▸ haK)))
    (hny'_I b'' hb''I hb'b''.symm hb''_notK)
    (fun h => ha_notMy' (mem_indepNbhd.mpr ⟨haI, h⟩))
    (hIind hb''I haI (fun h => hb''_notK (h ▸ haK)))
    (fun h => hy'I (h ▸ hbI)) (fun h => hz''I (h ▸ hbI)) hbb'' (fun h => hb_notK (h ▸ haK))
    huz''_ne (fun h => huI (h ▸ hb''I)) (fun h => huI (h ▸ haI))
    (fun h => hy'I (h ▸ hb''I)) (fun h => hy'I (h ▸ haI)) (fun h => hb''_notK (h ▸ haK))

/-- If `v ∈ S₁(c)` (`c ≠ b`) has a witness `y ∈ B^{hi}(c)` missed by `u ∈ S₁(b)`, then `u ≁ v`. -/
private lemma case4_s1_no_S1_of_Bhi {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I K : Finset α} (hIind : G.IsIndepSet (I : Set α))
    (hKI : K ⊆ I) (hK3 : K.card = 3) (hL4_2 : 2 ≤ (c4L4 G I K).card)
    {b c u v y : α} (hbL : b ∈ I \ K) (hcL : c ∈ I \ K) (hbc : b ≠ c)
    (hu : u ∈ c4S1 G I b) (hv : v ∈ c4S1 G I c) (hy : y ∈ c4Bhi G I K c)
    (hnuy : ¬G.Adj u y) :
    ¬G.Adj u v := by
  intro huv
  obtain ⟨huI, hMu⟩ := mem_c4S1.mp hu
  obtain ⟨hvI, hMv⟩ := mem_c4S1.mp hv
  obtain ⟨hyI, _, hMysub⟩ := c4Bhi_props hy
  have hbI : b ∈ I := (Finset.mem_sdiff.mp hbL).1
  have hb_notK : b ∉ K := (Finset.mem_sdiff.mp hbL).2
  have hc_notK : c ∉ K := (Finset.mem_sdiff.mp hcL).2
  have hvy : G.Adj v y := case4_s1_adj_Bhi_same ht5 hIind hKI hK3 hL4_2 hcL hv hy
  have h2K : 2 ≤ (indepNbhd G I y ∩ K).card := by
    rcases mem_c4Bhi.mp hy with h4 | h3
    · have hMy := (mem_c4B4.mp h4).2
      have hsub : K ⊆ indepNbhd G I y ∩ K := fun a ha =>
        Finset.mem_inter.mpr ⟨hMy ▸ Finset.mem_insert_of_mem ha, ha⟩
      have := Finset.card_le_card hsub
      omega
    · have ⟨h2, _⟩ := c4B3_miss_K hK3 hcL h3
      omega
  obtain ⟨a₁, ha1, a₂, ha2, ha12⟩ := Finset.one_lt_card.mp (by omega : 1 < (indepNbhd G I y ∩ K).card)
  have ha1My : a₁ ∈ indepNbhd G I y := (Finset.mem_inter.mp ha1).1
  have ha1K : a₁ ∈ K := (Finset.mem_inter.mp ha1).2
  have ha1I : a₁ ∈ I := hKI ha1K
  have ha2My : a₂ ∈ indepNbhd G I y := (Finset.mem_inter.mp ha2).1
  have ha2K : a₂ ∈ K := (Finset.mem_inter.mp ha2).2
  have ha2I : a₂ ∈ I := hKI ha2K
  have hbu : G.Adj b u := (mem_indepNbhd.mp (hMu ▸ Finset.mem_singleton_self b)).2.symm
  have hya1 : G.Adj y a₁ := (mem_indepNbhd.mp ha1My).2
  have hya2 : G.Adj y a₂ := (mem_indepNbhd.mp ha2My).2
  have hnu_I : ∀ w ∈ I, w ≠ b → ¬G.Adj u w := fun w hwI hwb hadj => by
    have hm : w ∈ indepNbhd G I u := mem_indepNbhd.mpr ⟨hwI, hadj⟩
    rw [hMu, Finset.mem_singleton] at hm
    exact hwb hm
  have hnv_I : ∀ w ∈ I, w ≠ c → ¬G.Adj v w := fun w hwI hwc hadj => by
    have hm : w ∈ indepNbhd G I v := mem_indepNbhd.mpr ⟨hwI, hadj⟩
    rw [hMv, Finset.mem_singleton] at hm
    exact hwc hm
  have hny_b : ¬G.Adj y b := fun hadj => by
    rcases Finset.mem_insert.mp (hMysub (mem_indepNbhd.mpr ⟨hbI, hadj⟩)) with h | h
    · exact hbc h
    · exact hb_notK h
  have huy_ne : u ≠ y := fun h => by
    have h1 : (indepNbhd G I u).card = 1 := by rw [hMu, Finset.card_singleton]
    have h2 : 2 ≤ (indepNbhd G I y).card := by
      have := Finset.card_le_card (Finset.inter_subset_left (s₁ := indepNbhd G I y) (s₂ := K))
      omega
    rw [h] at h1
    omega
  exact no_broom6_of_tree_le_five ht5 hbu huv hvy hya1 hya2
    (fun h => hnv_I b hbI hbc h.symm)
    (fun h => hny_b h.symm)
    (hIind hbI ha1I (fun h => hb_notK (h ▸ ha1K)))
    (hIind hbI ha2I (fun h => hb_notK (h ▸ ha2K)))
    hnuy
    (hnu_I a₁ ha1I (fun h => hb_notK (h ▸ ha1K)))
    (hnu_I a₂ ha2I (fun h => hb_notK (h ▸ ha2K)))
    (hnv_I a₁ ha1I (fun h => hc_notK (h ▸ ha1K)))
    (hnv_I a₂ ha2I (fun h => hc_notK (h ▸ ha2K)))
    (hIind ha1I ha2I ha12)
    (fun h => hvI (h ▸ hbI)) (fun h => hyI (h ▸ hbI))
    (fun h => hb_notK (h ▸ ha1K)) (fun h => hb_notK (h ▸ ha2K))
    huy_ne (fun h => huI (h ▸ ha1I)) (fun h => huI (h ▸ ha2I))
    (fun h => hvI (h ▸ ha1I)) (fun h => hvI (h ▸ ha2I)) ha12

/-- Either `G` already has a Hamiltonian path (via `k3_twoPureS1_reduction` when `≥ 2` pure `S₁`
leaves exist), OR every `b ∈ L = I \ K` satisfies `(B^{hi}(b)).Nonempty`. -/
private lemma case4_no_pure_S1_leaf {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α)
    (h3 : 3 ≤ vertexConnectivity G)
    (ht5 : largestInducedTreeSize G ≤ 5)
    (hmin : ∀ W : Finset α, W.card < Fintype.card α →
      3 ≤ vertexConnectivity (G.induce (W : Set α)) →
      HasHamiltonianPath (G.induce (W : Set α)))
    {I K : Finset α} (hIind : G.IsIndepSet (I : Set α))
    (hImax : ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ I.card)
    (hI6 : 6 ≤ I.card) (hKI : K ⊆ I) (hK3 : K.card = 3)
    (hS4_core : ∀ z : α, z ∉ I → (indepNbhd G I z).card = 4 → K ⊆ indepNbhd G I z)
    (hL4_2 : 2 ≤ (c4L4 G I K).card)
    (hno_multiL : ∀ v : α, v ∉ I → (indepNbhd G I v ∩ (I \ K)).card ≤ 1) :
    HasHamiltonianPath G ∨ ∀ b ∈ I \ K, (c4Bhi G I K b).Nonempty := by
  classical
  have ⟨hpart, _, _, _⟩ := case4_vertex_partition ht5 hIind hImax hKI hK3 hS4_core hL4_2 hno_multiL
  have hpure_of_emp : ∀ b ∈ I \ K, c4Bhi G I K b = ∅ →
      ∀ x : α, x ∉ I → G.Adj x b → indepNbhd G I x = {b} := by
    intro b hbL hemp x hxI hxb
    have hbI : b ∈ I := (Finset.mem_sdiff.mp hbL).1
    have hb_notK : b ∉ K := (Finset.mem_sdiff.mp hbL).2
    have hbMx : b ∈ indepNbhd G I x := mem_indepNbhd.mpr ⟨hbI, hxb⟩
    rcases hpart x with hxK | hxSK | ⟨c, hcL, hxU⟩
    · exact (hxI (hKI hxK)).elim
    · exact (hb_notK ((mem_c4SK.mp hxSK).2 hbMx)).elim
    · have hcb : c = b := by
        rcases Finset.mem_union.mp hxU with hB | hC
        · rcases Finset.mem_insert.mp ((c4Bhi_props hB).2.2 hbMx) with h | h
          · exact h.symm
          · exact (hb_notK h).elim
        · rcases Finset.mem_insert.mp hC with rfl | hS
          · exact (hxI (Finset.mem_sdiff.mp hcL).1).elim
          · exact (Finset.mem_singleton.mp ((mem_c4S1.mp hS).2 ▸ hbMx)).symm
      rw [hcb] at hxU
      rcases Finset.mem_union.mp hxU with hB | hC
      · rw [hemp] at hB
        exact (Finset.notMem_empty x hB).elim
      · rcases Finset.mem_insert.mp hC with rfl | hS
        · exact (hxI hbI).elim
        · exact (mem_c4S1.mp hS).2
  by_cases hall : ∀ b ∈ I \ K, (c4Bhi G I K b).Nonempty
  · exact Or.inr hall
  · push Not at hall
    obtain ⟨b₀, hb₀L, hemp₀⟩ := hall
    by_cases hex2 : ∃ b₁ ∈ I \ K, b₁ ≠ b₀ ∧ c4Bhi G I K b₁ = ∅
    · obtain ⟨b₁, hb₁L, hb10, hemp₁⟩ := hex2
      left
      exact k3_twoPureS1_reduction G h3 ht5 hmin I hIind hImax (by omega)
        (Finset.mem_sdiff.mp hb₀L).1 (Finset.mem_sdiff.mp hb₁L).1 hb10.symm
        (hpure_of_emp b₀ hb₀L hemp₀) (hpure_of_emp b₁ hb₁L hemp₁)
    · exfalso
      have hconn : G.Connected := connected_of_one_le_vertexConnectivity (by omega)
      have hb0I : b₀ ∈ I := (Finset.mem_sdiff.mp hb₀L).1
      have hb0_notK : b₀ ∉ K := (Finset.mem_sdiff.mp hb₀L).2
      have hb0_notL4 : b₀ ∉ c4L4 G I K := fun h => by
        obtain ⟨_, z, hz⟩ := mem_c4L4.mp h
        have hzB : z ∈ c4Bhi G I K b₀ := mem_c4Bhi.mpr (Or.inl hz)
        rw [hemp₀] at hzB
        exact Finset.notMem_empty z hzB
      let U₀ : Finset α := insert b₀ (c4S1 G I b₀)
      have hclosed : ∀ x ∈ U₀, ∀ w : α, G.Adj x w → w ∈ U₀ := by
        intro x hxU w hxw
        rcases Finset.mem_insert.mp hxU with hxb0 | hxS1
        · subst x
          have hwI : w ∉ I := fun h => hIind hb0I h hxw.ne hxw
          exact Finset.mem_insert_of_mem (mem_c4S1.mpr ⟨hwI, hpure_of_emp b₀ hb₀L hemp₀ w hwI hxw.symm⟩)
        · obtain ⟨hxI, hMx⟩ := mem_c4S1.mp hxS1
          rcases hpart w with hwK | hwSK | ⟨c, hcL, hwU⟩
          · exfalso
            have hm : w ∈ indepNbhd G I x := mem_indepNbhd.mpr ⟨hKI hwK, hxw⟩
            rw [hMx, Finset.mem_singleton] at hm
            exact hb0_notK (hm ▸ hwK)
          · exact (case4_s1_no_SK ht5 hIind hImax hKI hK3 hL4_2 hb₀L hxS1 hwSK hxw).elim
          · by_cases hcb : c = b₀
            · rw [hcb] at hwU
              rcases Finset.mem_union.mp hwU with hB | hC
              · rw [hemp₀] at hB
                exact (Finset.notMem_empty w hB).elim
              · exact hC
            · exfalso
              have hcI : c ∈ I := (Finset.mem_sdiff.mp hcL).1
              have hne_c : (c4Bhi G I K c).Nonempty :=
                Finset.nonempty_iff_ne_empty.mpr (fun hemp => hex2 ⟨c, hcL, hcb, hemp⟩)
              obtain ⟨b'', hb''L4, hb''ne_c⟩ := Finset.exists_mem_ne (by omega : 1 < (c4L4 G I K).card) c
              have hb''ne_b0 : b'' ≠ b₀ := fun h => hb0_notL4 (h ▸ hb''L4)
              obtain ⟨hb''L, z'', hz''B4⟩ := mem_c4L4.mp hb''L4
              rcases Finset.mem_union.mp hwU with hB | hC
              · rcases mem_c4Bhi.mp hB with h4 | h3'
                · exact case4_s1_no_B4_other ht5 hIind hK3 hb₀L hcL (Ne.symm hcb) hxS1 h4 hxw
                · exact case4_s1_no_B3_of_third_L4 ht5 hIind hKI hK3 hb₀L hcL hb''L
                    (Ne.symm hcb) hb''ne_b0.symm hb''ne_c.symm hxS1 h3' hz''B4 hxw
              · rcases Finset.mem_insert.mp hC with hwc | hwS1
                · subst w
                  have hm : c ∈ indepNbhd G I x := mem_indepNbhd.mpr ⟨hcI, hxw⟩
                  rw [hMx, Finset.mem_singleton] at hm
                  exact hcb hm
                · obtain ⟨yc, hyc⟩ := hne_c
                  have hnx_yc : ¬G.Adj x yc := by
                    rcases mem_c4Bhi.mp hyc with h4 | h3'
                    · exact case4_s1_no_B4_other ht5 hIind hK3 hb₀L hcL (Ne.symm hcb) hxS1 h4
                    · exact case4_s1_no_B3_of_third_L4 ht5 hIind hKI hK3 hb₀L hcL hb''L
                        (Ne.symm hcb) hb''ne_b0.symm hb''ne_c.symm hxS1 h3' hz''B4
                  exact case4_s1_no_S1_of_Bhi ht5 hIind hKI hK3 hL4_2 hb₀L hcL (Ne.symm hcb)
                    hxS1 hwS1 hyc hnx_yc hxw
      obtain ⟨a, haK⟩ := Finset.card_pos.mp (by omega : 0 < K.card)
      obtain ⟨p⟩ := hconn b₀ a
      have hstay : ∀ {x y : α}, G.Walk x y → x ∈ U₀ → y ∈ U₀ := by
        intro x y q
        induction q with
        | nil => intro h; exact h
        | @cons x₁ y₁ _ hxy _ ih => intro hx; exact ih (hclosed x₁ hx y₁ hxy)
      have haU : a ∈ U₀ := hstay p (Finset.mem_insert_self b₀ _)
      rcases Finset.mem_insert.mp haU with ha_eq | haS1
      · exact hb0_notK (ha_eq ▸ haK)
      · exact (mem_c4S1.mp haS1).1 (hKI haK)

/-- Helper for `case4_s1_no_B3_other`: rules out `u ~ y'` when `L₄ = {b, b'}` and `y' ~ z'`. -/
private lemma case4_s1_no_B3_other_adj {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I K : Finset α} (hIind : G.IsIndepSet (I : Set α))
    (hI6 : 6 ≤ I.card) (hKI : K ⊆ I) (hK3 : K.card = 3)
    (hBhi_ne : ∀ b ∈ I \ K, (c4Bhi G I K b).Nonempty)
    {b b' u y' z' a_miss : α} (hbL : b ∈ I \ K) (hb'L : b' ∈ I \ K) (hbb' : b ≠ b')
    (hL4_eq : c4L4 G I K = {b, b'})
    (hu : u ∈ c4S1 G I b) (hy' : y' ∈ c4B3 G I K b') (hz'B4 : z' ∈ c4B4 G I K b')
    (haK : a_miss ∈ K) (ha_notMy' : a_miss ∉ indepNbhd G I y')
    (huy' : G.Adj u y') (hy'z' : G.Adj y' z') : False := by
  obtain ⟨huI, hMu⟩ := mem_c4S1.mp hu
  obtain ⟨hy'I, hb'My', _, hMy'sub⟩ := mem_c4B3.mp hy'
  obtain ⟨hz'I, hMz'⟩ := mem_c4B4.mp hz'B4
  have hbI : b ∈ I := (Finset.mem_sdiff.mp hbL).1
  have hb_notK : b ∉ K := (Finset.mem_sdiff.mp hbL).2
  have hb'I : b' ∈ I := (Finset.mem_sdiff.mp hb'L).1
  have hb'_notK : b' ∉ K := (Finset.mem_sdiff.mp hb'L).2
  have haI : a_miss ∈ I := hKI haK
  have hbu : G.Adj b u := (mem_indepNbhd.mp (hMu ▸ Finset.mem_singleton_self b)).2.symm
  have hy'b' : G.Adj y' b' := (mem_indepNbhd.mp hb'My').2
  have hz'b' : G.Adj z' b' := (mem_indepNbhd.mp (hMz' ▸ Finset.mem_insert_self b' K)).2
  have hz'a : G.Adj z' a_miss := (mem_indepNbhd.mp (hMz' ▸ Finset.mem_insert_of_mem haK)).2
  have hnuz' : ¬G.Adj u z' := case4_s1_no_B4_other ht5 hIind hK3 hbL hb'L hbb' hu hz'B4
  have hnu_I : ∀ c ∈ I, c ≠ b → ¬G.Adj u c := fun c hcI hcb hadj => by
    have hm : c ∈ indepNbhd G I u := mem_indepNbhd.mpr ⟨hcI, hadj⟩
    rw [hMu, Finset.mem_singleton] at hm
    exact hcb hm
  have hny'_I : ∀ c ∈ I, c ≠ b' → c ∉ K → ¬G.Adj y' c := fun c hcI hcb' hcK hadj => by
    rcases Finset.mem_insert.mp (hMy'sub (mem_indepNbhd.mpr ⟨hcI, hadj⟩)) with h | h
    · exact hcb' h
    · exact hcK h
  have hnz'_I : ∀ c ∈ I, c ≠ b' → c ∉ K → ¬G.Adj z' c := fun c hcI hcb' hcK hadj => by
    have hm : c ∈ indepNbhd G I z' := mem_indepNbhd.mpr ⟨hcI, hadj⟩
    rw [hMz', Finset.mem_insert] at hm
    rcases hm with h | h
    · exact hcb' h
    · exact hcK h
  have huz'_ne : u ≠ z' := fun h => by
    have h1 : (indepNbhd G I u).card = 1 := by rw [hMu, Finset.card_singleton]
    have h4 : (indepNbhd G I z').card = 4 := by rw [hMz', Finset.card_insert_of_notMem hb'_notK, hK3]
    rw [h, h4] at h1
    omega
  have hL3 : 3 ≤ (I \ K).card := by
    have h := Finset.card_sdiff_add_card_eq_card hKI
    omega
  have hrem_pos : 0 < (((I \ K).erase b).erase b').card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hbb'.symm, hb'L⟩),
      Finset.card_erase_of_mem hbL]
    omega
  obtain ⟨b'', hb''_er⟩ := Finset.card_pos.mp hrem_pos
  have hb''ne_b' : b'' ≠ b' := (Finset.mem_erase.mp hb''_er).1
  have hb''ne_b : b'' ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hb''_er).2).1
  have hb''L : b'' ∈ I \ K := (Finset.mem_erase.mp (Finset.mem_erase.mp hb''_er).2).2
  have hb''I : b'' ∈ I := (Finset.mem_sdiff.mp hb''L).1
  have hb''_notK : b'' ∉ K := (Finset.mem_sdiff.mp hb''L).2
  have hb''_notL4 : b'' ∉ c4L4 G I K := fun h => by
    rw [hL4_eq, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h1 | h2
    · exact hb''ne_b h1
    · exact hb''ne_b' h2
  obtain ⟨y'', hy''Bhi⟩ := hBhi_ne b'' hb''L
  have hy''B3 : y'' ∈ c4B3 G I K b'' := by
    rcases mem_c4Bhi.mp hy''Bhi with h4 | h3'
    · exact (hb''_notL4 (mem_c4L4.mpr ⟨hb''L, y'', h4⟩)).elim
    · exact h3'
  obtain ⟨hy''I, hb''My'', hMy''3, hMy''sub⟩ := mem_c4B3.mp hy''B3
  have hsameK : indepNbhd G I y'' ∩ K = indepNbhd G I y' ∩ K :=
    c4B3_same_K_of_ne ht5 hIind hK3 hb''L hb'L hb''ne_b' hy''B3 hy'
  have ha_notMy'' : a_miss ∉ indepNbhd G I y'' := fun hm => by
    have hm' : a_miss ∈ indepNbhd G I y' ∩ K := hsameK ▸ Finset.mem_inter.mpr ⟨hm, haK⟩
    exact ha_notMy' (Finset.mem_inter.mp hm').1
  have hy''z' : G.Adj y'' z' :=
    (c4B4_adj_B3_other ht5 hIind hK3 hb'L hb''L hb''ne_b'.symm hz'B4 hy''B3).symm
  have hy''b'' : G.Adj y'' b'' := (mem_indepNbhd.mp hb''My'').2
  have hny''_I : ∀ c ∈ I, c ≠ b'' → c ∉ K → ¬G.Adj y'' c := fun c hcI hcb'' hcK hadj => by
    rcases Finset.mem_insert.mp (hMy''sub (mem_indepNbhd.mpr ⟨hcI, hadj⟩)) with h | h
    · exact hcb'' h
    · exact hcK h
  have huy''_ne : u ≠ y'' := fun h => by
    have h1 : (indepNbhd G I u).card = 1 := by rw [hMu, Finset.card_singleton]
    rw [h, hMy''3] at h1
    omega
  have hy'y''_ne : y' ≠ y'' := fun h =>
    hny''_I b' hb'I hb''ne_b'.symm hb'_notK (h ▸ hy'b')
  by_cases huy'' : G.Adj u y''
  · exact no_broom6_of_tree_le_five ht5 hbu huy'' hy''z' hz'b' hz'a
      (fun h => hny''_I b hbI hb''ne_b.symm hb_notK h.symm)
      (fun h => hnz'_I b hbI hbb' hb_notK h.symm)
      (hIind hbI hb'I hbb')
      (hIind hbI haI (fun h => hb_notK (h ▸ haK)))
      hnuz'
      (hnu_I b' hb'I hbb'.symm)
      (hnu_I a_miss haI (fun h => hb_notK (h ▸ haK)))
      (hny''_I b' hb'I hb''ne_b'.symm hb'_notK)
      (fun h => ha_notMy'' (mem_indepNbhd.mpr ⟨haI, h⟩))
      (hIind hb'I haI (fun h => hb'_notK (h ▸ haK)))
      (fun h => hy''I (h ▸ hbI)) (fun h => hz'I (h ▸ hbI)) hbb' (fun h => hb_notK (h ▸ haK))
      huz'_ne (fun h => huI (h ▸ hb'I)) (fun h => huI (h ▸ haI))
      (fun h => hy''I (h ▸ hb'I)) (fun h => hy''I (h ▸ haI)) (fun h => hb'_notK (h ▸ haK))
  · by_cases hy'y'' : G.Adj y' y''
    · exact no_subdividedClaw6_of_tree_le_five ht5 hy'b' hy'y'' huy'.symm hy''b'' hbu.symm
        (fun h => huy'' h.symm)
        (fun h => hny''_I b' hb'I hb''ne_b'.symm hb'_notK h.symm)
        (fun h => hnu_I b' hb'I hbb'.symm h.symm)
        (hny'_I b'' hb''I hb''ne_b' hb''_notK)
        (hIind hb'I hb''I hb''ne_b'.symm)
        (hnu_I b'' hb''I hb''ne_b)
        (hny'_I b hbI hbb' hb_notK)
        (hIind hb'I hbI hbb'.symm)
        (hny''_I b hbI hb''ne_b.symm hb_notK)
        (hIind hb''I hbI hb''ne_b)
        (fun h => hy''I (h ▸ hb'I)) (fun h => huI (h ▸ hb'I)) huy''_ne.symm
        (fun h => hy'I (h ▸ hb''I)) hb''ne_b'.symm (fun h => huI (h ▸ hb''I))
        (fun h => hy'I (h ▸ hbI)) hbb'.symm (fun h => hy''I (h ▸ hbI)) hb''ne_b
    · exact no_P6_of_tree_le_five ht5 hbu huy' hy'z' hy''z'.symm hy''b''
        (fun h => hny'_I b hbI hbb' hb_notK h.symm)
        (fun h => hnz'_I b hbI hbb' hb_notK h.symm)
        (fun h => hny''_I b hbI hb''ne_b.symm hb_notK h.symm)
        (hIind hbI hb''I hb''ne_b.symm)
        hnuz' huy'' (hnu_I b'' hb''I hb''ne_b)
        hy'y'' (hny'_I b'' hb''I hb''ne_b' hb''_notK)
        (hnz'_I b'' hb''I hb''ne_b' hb''_notK)
        (fun h => hy'I (h ▸ hbI)) (fun h => hz'I (h ▸ hbI)) (fun h => hy''I (h ▸ hbI)) hb''ne_b.symm
        huz'_ne huy''_ne (fun h => huI (h ▸ hb''I))
        hy'y''_ne (fun h => hy'I (h ▸ hb''I)) (fun h => hz'I (h ▸ hb''I))

/-- Once every `b ∈ L` has `(B^{hi}(b)).Nonempty`, NO vertex of `S₁(b)` is adjacent to any vertex
of `B₃(b')` (`b ≠ b'`). -/
private lemma case4_s1_no_B3_other {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I K : Finset α} (hIind : G.IsIndepSet (I : Set α))
    (hI6 : 6 ≤ I.card) (hKI : K ⊆ I) (hK3 : K.card = 3)
    (hL4_2 : 2 ≤ (c4L4 G I K).card)
    (hBhi_ne : ∀ b ∈ I \ K, (c4Bhi G I K b).Nonempty)
    {b b' u y' : α} (hbL : b ∈ I \ K) (hb'L : b' ∈ I \ K) (hbb' : b ≠ b')
    (hu : u ∈ c4S1 G I b) (hy' : y' ∈ c4B3 G I K b') :
    ¬G.Adj u y' := by
  by_cases hex : ∃ b'' ∈ c4L4 G I K, b'' ≠ b ∧ b'' ≠ b'
  · obtain ⟨b'', hb''L4, h1, h2⟩ := hex
    obtain ⟨hb''L, z'', hz''B4⟩ := mem_c4L4.mp hb''L4
    exact case4_s1_no_B3_of_third_L4 ht5 hIind hKI hK3 hbL hb'L hb''L hbb' h1.symm h2.symm hu hy' hz''B4
  · intro huy'
    have hL4_sub : c4L4 G I K ⊆ {b, b'} := by
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hcb : c = b
      · exact Or.inl hcb
      · right
        by_contra hcb'
        exact hex ⟨c, hc, hcb, hcb'⟩
    have hL4_eq : c4L4 G I K = {b, b'} :=
      Finset.eq_of_subset_of_card_le hL4_sub (by rw [Finset.card_pair hbb']; omega)
    have hb'L4 : b' ∈ c4L4 G I K := by
      rw [hL4_eq]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b')
    obtain ⟨_, z', hz'B4⟩ := mem_c4L4.mp hb'L4
    obtain ⟨_, a_miss, haK, ha_notMy', _⟩ := c4B3_miss_K hK3 hb'L hy'
    by_cases hy'z' : G.Adj y' z'
    · exact case4_s1_no_B3_other_adj ht5 hIind hI6 hKI hK3 hBhi_ne hbL hb'L hbb' hL4_eq
        hu hy' hz'B4 haK ha_notMy' huy' hy'z'
    · obtain ⟨huI, hMu⟩ := mem_c4S1.mp hu
      obtain ⟨hy'I, hb'My', hMy'3, hMy'sub⟩ := mem_c4B3.mp hy'
      obtain ⟨hz'I, hMz'⟩ := mem_c4B4.mp hz'B4
      have hbI : b ∈ I := (Finset.mem_sdiff.mp hbL).1
      have hb_notK : b ∉ K := (Finset.mem_sdiff.mp hbL).2
      have hb'I : b' ∈ I := (Finset.mem_sdiff.mp hb'L).1
      have hb'_notK : b' ∉ K := (Finset.mem_sdiff.mp hb'L).2
      have haI : a_miss ∈ I := hKI haK
      have hbu : G.Adj b u := (mem_indepNbhd.mp (hMu ▸ Finset.mem_singleton_self b)).2.symm
      have hy'b' : G.Adj y' b' := (mem_indepNbhd.mp hb'My').2
      have hz'b' : G.Adj z' b' := (mem_indepNbhd.mp (hMz' ▸ Finset.mem_insert_self b' K)).2
      have hz'a : G.Adj z' a_miss := (mem_indepNbhd.mp (hMz' ▸ Finset.mem_insert_of_mem haK)).2
      have hnuz' : ¬G.Adj u z' := case4_s1_no_B4_other ht5 hIind hK3 hbL hb'L hbb' hu hz'B4
      have hnu_I : ∀ c ∈ I, c ≠ b → ¬G.Adj u c := fun c hcI hcb hadj => by
        have hm : c ∈ indepNbhd G I u := mem_indepNbhd.mpr ⟨hcI, hadj⟩
        rw [hMu, Finset.mem_singleton] at hm
        exact hcb hm
      have hny'_I : ∀ c ∈ I, c ≠ b' → c ∉ K → ¬G.Adj y' c := fun c hcI hcb' hcK hadj => by
        rcases Finset.mem_insert.mp (hMy'sub (mem_indepNbhd.mpr ⟨hcI, hadj⟩)) with h | h
        · exact hcb' h
        · exact hcK h
      have hnz'_I : ∀ c ∈ I, c ≠ b' → c ∉ K → ¬G.Adj z' c := fun c hcI hcb' hcK hadj => by
        have hm : c ∈ indepNbhd G I z' := mem_indepNbhd.mpr ⟨hcI, hadj⟩
        rw [hMz', Finset.mem_insert] at hm
        rcases hm with h | h
        · exact hcb' h
        · exact hcK h
      have huz'_ne : u ≠ z' := fun h => by
        have h1 : (indepNbhd G I u).card = 1 := by rw [hMu, Finset.card_singleton]
        have h4 : (indepNbhd G I z').card = 4 := by rw [hMz', Finset.card_insert_of_notMem hb'_notK, hK3]
        rw [h, h4] at h1
        omega
      have hy'z'_ne : y' ≠ z' := fun h => by
        have h4 : (indepNbhd G I z').card = 4 := by rw [hMz', Finset.card_insert_of_notMem hb'_notK, hK3]
        rw [h, h4] at hMy'3
        omega
      exact no_P6_of_tree_le_five ht5 hbu huy' hy'b' hz'b'.symm hz'a
        (fun h => hny'_I b hbI hbb' hb_notK h.symm)
        (hIind hbI hb'I hbb')
        (fun h => hnz'_I b hbI hbb' hb_notK h.symm)
        (hIind hbI haI (fun h => hb_notK (h ▸ haK)))
        (hnu_I b' hb'I hbb'.symm) hnuz' (hnu_I a_miss haI (fun h => hb_notK (h ▸ haK)))
        hy'z' (fun h => ha_notMy' (mem_indepNbhd.mpr ⟨haI, h⟩))
        (hIind hb'I haI (fun h => hb'_notK (h ▸ haK)))
        (fun h => hy'I (h ▸ hbI)) hbb' (fun h => hz'I (h ▸ hbI)) (fun h => hb_notK (h ▸ haK))
        (fun h => huI (h ▸ hb'I)) huz'_ne (fun h => huI (h ▸ haI))
        hy'z'_ne (fun h => hy'I (h ▸ haI)) (fun h => hb'_notK (h ▸ haK))

/-- Every `x ∈ insert b (S₁(b))` (`b ∈ L`) has ALL its neighbors inside `U_b = B^{hi}(b) ∪ S₁(b) ∪ {b}`. -/
private lemma case4_s1_isolated {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I K : Finset α} (hIind : G.IsIndepSet (I : Set α))
    (hImax : ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ I.card)
    (hI6 : 6 ≤ I.card) (hKI : K ⊆ I) (hK3 : K.card = 3)
    (hS4_core : ∀ z : α, z ∉ I → (indepNbhd G I z).card = 4 → K ⊆ indepNbhd G I z)
    (hL4_2 : 2 ≤ (c4L4 G I K).card)
    (hno_multiL : ∀ v : α, v ∉ I → (indepNbhd G I v ∩ (I \ K)).card ≤ 1)
    (hBhi_ne : ∀ b ∈ I \ K, (c4Bhi G I K b).Nonempty)
    {b x w : α} (hbL : b ∈ I \ K) (hx : x ∈ insert b (c4S1 G I b)) (hxw : G.Adj x w) :
    w ∈ c4U G I K b := by
  have ⟨hpart, _, _, _⟩ := case4_vertex_partition ht5 hIind hImax hKI hK3 hS4_core hL4_2 hno_multiL
  have hbI : b ∈ I := (Finset.mem_sdiff.mp hbL).1
  have hb_notK : b ∉ K := (Finset.mem_sdiff.mp hbL).2
  rcases Finset.mem_insert.mp hx with hxb | hxS1
  · subst x
    have hwI : w ∉ I := fun h => hIind hbI h hxw.ne hxw
    have hbMw : b ∈ indepNbhd G I w := mem_indepNbhd.mpr ⟨hbI, hxw.symm⟩
    rcases hpart w with hwK | hwSK | ⟨c, hcL, hwU⟩
    · exact (hwI (hKI hwK)).elim
    · exact (hb_notK ((mem_c4SK.mp hwSK).2 hbMw)).elim
    · have hcb : c = b := by
        rcases Finset.mem_union.mp hwU with hB | hC
        · rcases Finset.mem_insert.mp ((c4Bhi_props hB).2.2 hbMw) with h | h
          · exact h.symm
          · exact (hb_notK h).elim
        · rcases Finset.mem_insert.mp hC with rfl | hS
          · exact (hwI (Finset.mem_sdiff.mp hcL).1).elim
          · exact (Finset.mem_singleton.mp ((mem_c4S1.mp hS).2 ▸ hbMw)).symm
      exact hcb ▸ hwU
  · obtain ⟨hxI, hMx⟩ := mem_c4S1.mp hxS1
    rcases hpart w with hwK | hwSK | ⟨c, hcL, hwU⟩
    · exfalso
      have hm : w ∈ indepNbhd G I x := mem_indepNbhd.mpr ⟨hKI hwK, hxw⟩
      rw [hMx, Finset.mem_singleton] at hm
      exact hb_notK (hm ▸ hwK)
    · exact (case4_s1_no_SK ht5 hIind hImax hKI hK3 hL4_2 hbL hxS1 hwSK hxw).elim
    · by_cases hcb : c = b
      · exact hcb ▸ hwU
      · exfalso
        have hcI : c ∈ I := (Finset.mem_sdiff.mp hcL).1
        rcases Finset.mem_union.mp hwU with hB | hC
        · rcases mem_c4Bhi.mp hB with h4 | h3'
          · exact case4_s1_no_B4_other ht5 hIind hK3 hbL hcL (Ne.symm hcb) hxS1 h4 hxw
          · exact case4_s1_no_B3_other ht5 hIind hI6 hKI hK3 hL4_2 hBhi_ne hbL hcL (Ne.symm hcb) hxS1 h3' hxw
        · rcases Finset.mem_insert.mp hC with hwc | hwS1
          · subst w
            have hm : c ∈ indepNbhd G I x := mem_indepNbhd.mpr ⟨hcI, hxw⟩
            rw [hMx, Finset.mem_singleton] at hm
            exact hcb hm
          · obtain ⟨yc, hyc⟩ := hBhi_ne c hcL
            have hnx_yc : ¬G.Adj x yc := by
              rcases mem_c4Bhi.mp hyc with h4 | h3'
              · exact case4_s1_no_B4_other ht5 hIind hK3 hbL hcL (Ne.symm hcb) hxS1 h4
              · exact case4_s1_no_B3_other ht5 hIind hI6 hKI hK3 hL4_2 hBhi_ne hbL hcL (Ne.symm hcb) hxS1 h3'
            exact case4_s1_no_S1_of_Bhi ht5 hIind hKI hK3 hL4_2 hbL hcL (Ne.symm hcb)
              hxS1 hwS1 hyc hnx_yc hxw

/-- Every `b ∈ L` has `3 ≤ (B^{hi}(b)).card` (since `B^{hi}(b)` separates `insert b (S₁(b))` from `K`). -/
private lemma case4_Bhi_card_ge3 {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (h3 : 3 ≤ vertexConnectivity G) (ht5 : largestInducedTreeSize G ≤ 5)
    {I K : Finset α} (hIind : G.IsIndepSet (I : Set α))
    (hImax : ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ I.card)
    (hI6 : 6 ≤ I.card) (hKI : K ⊆ I) (hK3 : K.card = 3)
    (hS4_core : ∀ z : α, z ∉ I → (indepNbhd G I z).card = 4 → K ⊆ indepNbhd G I z)
    (hL4_2 : 2 ≤ (c4L4 G I K).card)
    (hno_multiL : ∀ v : α, v ∉ I → (indepNbhd G I v ∩ (I \ K)).card ≤ 1)
    (hBhi_ne : ∀ b ∈ I \ K, (c4Bhi G I K b).Nonempty)
    {b : α} (hbL : b ∈ I \ K) :
    3 ≤ (c4Bhi G I K b).card := by
  by_contra hlt
  have hconn := connected_induce_compl_of_card_lt_vertexConnectivity
    (G := G) (S := c4Bhi G I K b) (by omega)
  have hbI : b ∈ I := (Finset.mem_sdiff.mp hbL).1
  have hb_notK : b ∉ K := (Finset.mem_sdiff.mp hbL).2
  have hb_notB : b ∉ c4Bhi G I K b := fun h => (c4Bhi_props h).1 hbI
  obtain ⟨a, haK⟩ := Finset.card_pos.mp (by omega : 0 < K.card)
  have ha_notB : a ∉ c4Bhi G I K b := fun h => (c4Bhi_props h).1 (hKI haK)
  obtain ⟨p⟩ := hconn ⟨b, by simpa using hb_notB⟩ ⟨a, by simpa using ha_notB⟩
  have hstay : ∀ {x y : ↥(((c4Bhi G I K b : Finset α) : Set α)ᶜ)},
      (G.induce (((c4Bhi G I K b : Finset α) : Set α)ᶜ)).Walk x y →
      x.1 ∈ insert b (c4S1 G I b) → y.1 ∈ insert b (c4S1 G I b) := by
    intro x y q
    induction q with
    | nil => intro h; exact h
    | @cons x₁ y₁ _ hxy _ ih =>
      intro hx
      have hyU := case4_s1_isolated ht5 hIind hImax hI6 hKI hK3 hS4_core hL4_2 hno_multiL hBhi_ne hbL hx hxy
      rcases Finset.mem_union.mp hyU with hyB | hyC
      · exact (y₁.2 hyB).elim
      · exact ih hyC
  have haC : a ∈ insert b (c4S1 G I b) := hstay p (Finset.mem_insert_self b _)
  rcases Finset.mem_insert.mp haC with ha_eq | haS1
  · exact hb_notK (ha_eq ▸ haK)
  · exact (mem_c4S1.mp haS1).1 (hKI haK)

/-! ### Section 3: Step 3.2A — 2-Cluster 3-Core (`case4_twoCluster_hasHamiltonianPath`) -/

/-- If `z₁ ∈ B₄(b₁)` and `z₂ ∈ B₄(b₂)` (`b₁ ≠ b₂`) are non-adjacent, then NO third block `b₃`
can contain a `B₃(b₃)` vertex. -/
private lemma case4_twoCluster_no_B3_third {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I K : Finset α} (hIind : G.IsIndepSet (I : Set α)) (hK3 : K.card = 3)
    {b₁ b₂ b₃ z₁ z₂ y : α}
    (hb₁L : b₁ ∈ I \ K) (hb₂L : b₂ ∈ I \ K) (hb₃L : b₃ ∈ I \ K)
    (hb12 : b₁ ≠ b₂) (hb13 : b₁ ≠ b₃) (hb23 : b₂ ≠ b₃)
    (hz₁ : z₁ ∈ c4B4 G I K b₁) (hz₂ : z₂ ∈ c4B4 G I K b₂) (hnz12 : ¬G.Adj z₁ z₂)
    (hy : y ∈ c4B3 G I K b₃) : False := by
  obtain ⟨hz1I, hMz1⟩ := mem_c4B4.mp hz₁
  obtain ⟨hz2I, hMz2⟩ := mem_c4B4.mp hz₂
  obtain ⟨hyI, hb3My, _, hMysub⟩ := mem_c4B3.mp hy
  have hb1I : b₁ ∈ I := (Finset.mem_sdiff.mp hb₁L).1
  have hb1_notK : b₁ ∉ K := (Finset.mem_sdiff.mp hb₁L).2
  have hb2I : b₂ ∈ I := (Finset.mem_sdiff.mp hb₂L).1
  have hb2_notK : b₂ ∉ K := (Finset.mem_sdiff.mp hb₂L).2
  have hb3I : b₃ ∈ I := (Finset.mem_sdiff.mp hb₃L).1
  have hb3_notK : b₃ ∉ K := (Finset.mem_sdiff.mp hb₃L).2
  have hyz1 : G.Adj y z₁ := (c4B4_adj_B3_other ht5 hIind hK3 hb₁L hb₃L hb13 hz₁ hy).symm
  have hyz2 : G.Adj y z₂ := (c4B4_adj_B3_other ht5 hIind hK3 hb₂L hb₃L hb23 hz₂ hy).symm
  have hyb3 : G.Adj y b₃ := (mem_indepNbhd.mp hb3My).2
  have hz1b1 : G.Adj z₁ b₁ := (mem_indepNbhd.mp (hMz1 ▸ Finset.mem_insert_self b₁ K)).2
  have hz2b2 : G.Adj z₂ b₂ := (mem_indepNbhd.mp (hMz2 ▸ Finset.mem_insert_self b₂ K)).2
  have hny_L : ∀ c ∈ I, c ≠ b₃ → c ∉ K → ¬G.Adj y c := fun c hcI hcb hcK hadj => by
    rcases Finset.mem_insert.mp (hMysub (mem_indepNbhd.mpr ⟨hcI, hadj⟩)) with h | h
    · exact hcb h
    · exact hcK h
  have hnz1_L : ∀ c ∈ I, c ≠ b₁ → c ∉ K → ¬G.Adj z₁ c := fun c hcI hcb hcK hadj => by
    have hm : c ∈ indepNbhd G I z₁ := mem_indepNbhd.mpr ⟨hcI, hadj⟩
    rw [hMz1, Finset.mem_insert] at hm
    rcases hm with h | h
    · exact hcb h
    · exact hcK h
  have hnz2_L : ∀ c ∈ I, c ≠ b₂ → c ∉ K → ¬G.Adj z₂ c := fun c hcI hcb hcK hadj => by
    have hm : c ∈ indepNbhd G I z₂ := mem_indepNbhd.mpr ⟨hcI, hadj⟩
    rw [hMz2, Finset.mem_insert] at hm
    rcases hm with h | h
    · exact hcb h
    · exact hcK h
  have hz12_ne : z₁ ≠ z₂ := fun h => hnz2_L b₁ hb1I hb12 hb1_notK (h ▸ hz1b1)
  exact no_subdividedClaw6_of_tree_le_five ht5 hyb3 hyz1 hyz2 hz1b1 hz2b2
    hnz12
    (fun h => hnz1_L b₃ hb3I hb13.symm hb3_notK h.symm)
    (fun h => hnz2_L b₃ hb3I hb23.symm hb3_notK h.symm)
    (hny_L b₁ hb1I hb13 hb1_notK)
    (hIind hb3I hb1I hb13.symm)
    (hnz2_L b₁ hb1I hb12 hb1_notK)
    (hny_L b₂ hb2I hb23 hb2_notK)
    (hIind hb3I hb2I hb23.symm)
    (hnz1_L b₂ hb2I hb12.symm hb2_notK)
    (hIind hb1I hb2I hb12)
    (fun h => hz1I (h ▸ hb3I)) (fun h => hz2I (h ▸ hb3I)) hz12_ne
    (fun h => hyI (h ▸ hb1I)) hb13.symm (fun h => hz2I (h ▸ hb1I))
    (fun h => hyI (h ▸ hb2I)) hb23.symm (fun h => hz1I (h ▸ hb2I)) hb12

/-- A split `B₄`-block `b_k` cannot coexist with opposite-color vertices in two other blocks
`b_i ≠ b_j`. -/
private lemma case4_twoCluster_no_split_triple {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I K : Finset α} (hIind : G.IsIndepSet (I : Set α))
    {b_k b_i b_j x₁ x₂ y₁ y₂ : α}
    (hbkL : b_k ∈ I \ K) (hbiL : b_i ∈ I \ K) (hbjL : b_j ∈ I \ K)
    (hki : b_k ≠ b_i) (hkj : b_k ≠ b_j) (hij : b_i ≠ b_j)
    (hx₁ : x₁ ∈ c4B4 G I K b_k) (hx₂ : x₂ ∈ c4B4 G I K b_k)
    (hy₁ : y₁ ∈ c4B4 G I K b_i) (hy₂ : y₂ ∈ c4B4 G I K b_j)
    (hx1y1 : G.Adj x₁ y₁) (hnx1y2 : ¬G.Adj x₁ y₂)
    (hx2y2 : G.Adj x₂ y₂) (hnx2y1 : ¬G.Adj x₂ y₁) (hny1y2 : ¬G.Adj y₁ y₂) : False := by
  obtain ⟨hx1I, hMx1⟩ := mem_c4B4.mp hx₁
  obtain ⟨hx2I, hMx2⟩ := mem_c4B4.mp hx₂
  obtain ⟨hy1I, hMy1⟩ := mem_c4B4.mp hy₁
  obtain ⟨hy2I, hMy2⟩ := mem_c4B4.mp hy₂
  have hbkI : b_k ∈ I := (Finset.mem_sdiff.mp hbkL).1
  have hbk_notK : b_k ∉ K := (Finset.mem_sdiff.mp hbkL).2
  have hbiI : b_i ∈ I := (Finset.mem_sdiff.mp hbiL).1
  have hbi_notK : b_i ∉ K := (Finset.mem_sdiff.mp hbiL).2
  have hbjI : b_j ∈ I := (Finset.mem_sdiff.mp hbjL).1
  have hbj_notK : b_j ∉ K := (Finset.mem_sdiff.mp hbjL).2
  have hbiy1 : G.Adj b_i y₁ := (mem_indepNbhd.mp (hMy1 ▸ Finset.mem_insert_self b_i K)).2.symm
  have hy2bj : G.Adj y₂ b_j := (mem_indepNbhd.mp (hMy2 ▸ Finset.mem_insert_self b_j K)).2
  have hx1bk : G.Adj x₁ b_k := (mem_indepNbhd.mp (hMx1 ▸ Finset.mem_insert_self b_k K)).2
  have hbkx2 : G.Adj b_k x₂ := (mem_indepNbhd.mp (hMx2 ▸ Finset.mem_insert_self b_k K)).2.symm
  have hnot_adj_B4 : ∀ {b z c : α}, z ∈ c4B4 G I K b → c ∈ I → c ≠ b → c ∉ K → ¬G.Adj z c := by
    intro b z c hz hcI hcb hcK hadj
    have hm : c ∈ indepNbhd G I z := mem_indepNbhd.mpr ⟨hcI, hadj⟩
    rw [(mem_c4B4.mp hz).2, Finset.mem_insert] at hm
    rcases hm with h | h
    · exact hcb h
    · exact hcK h
  have hx12_ne : x₁ ≠ x₂ := fun h => hnx2y1 (h ▸ hx1y1)
  have hx1y2_ne : x₁ ≠ y₂ := fun h => hnot_adj_B4 hx₁ hbjI hkj.symm hbj_notK (h ▸ hy2bj)
  have hx2y1_ne : x₂ ≠ y₁ := fun h => hnot_adj_B4 hx₂ hbiI hki.symm hbi_notK (h ▸ hbiy1.symm)
  have hy12_ne : y₁ ≠ y₂ := fun h => hnot_adj_B4 hy₁ hbjI hij.symm hbj_notK (h ▸ hy2bj)
  by_cases hx12 : G.Adj x₁ x₂
  · exact no_P6_of_tree_le_five ht5 hbiy1 hx1y1.symm hx12 hx2y2 hy2bj
      (fun h => hnot_adj_B4 hx₁ hbiI hki.symm hbi_notK h.symm)
      (fun h => hnot_adj_B4 hx₂ hbiI hki.symm hbi_notK h.symm)
      (fun h => hnot_adj_B4 hy₂ hbiI hij hbi_notK h.symm)
      (hIind hbiI hbjI hij)
      (fun h => hnx2y1 h.symm) hny1y2 (hnot_adj_B4 hy₁ hbjI hij.symm hbj_notK)
      hnx1y2 (hnot_adj_B4 hx₁ hbjI hkj.symm hbj_notK) (hnot_adj_B4 hx₂ hbjI hkj.symm hbj_notK)
      (fun h => hx1I (h ▸ hbiI)) (fun h => hx2I (h ▸ hbiI)) (fun h => hy2I (h ▸ hbiI)) hij
      hx2y1_ne.symm hy12_ne (fun h => hy1I (h ▸ hbjI))
      hx1y2_ne (fun h => hx1I (h ▸ hbjI)) (fun h => hx2I (h ▸ hbjI))
  · exact no_P6_of_tree_le_five ht5 hbiy1 hx1y1.symm hx1bk hbkx2 hx2y2
      (fun h => hnot_adj_B4 hx₁ hbiI hki.symm hbi_notK h.symm)
      (hIind hbiI hbkI hki.symm)
      (fun h => hnot_adj_B4 hx₂ hbiI hki.symm hbi_notK h.symm)
      (fun h => hnot_adj_B4 hy₂ hbiI hij hbi_notK h.symm)
      (hnot_adj_B4 hy₁ hbkI hki hbk_notK) (fun h => hnx2y1 h.symm) hny1y2
      hx12 hnx1y2 (fun h => hnot_adj_B4 hy₂ hbkI hkj hbk_notK h.symm)
      (fun h => hx1I (h ▸ hbiI)) hki.symm (fun h => hx2I (h ▸ hbiI)) (fun h => hy2I (h ▸ hbiI))
      (fun h => hy1I (h ▸ hbkI)) hx2y1_ne.symm hy12_ne
      hx12_ne hx1y2_ne (fun h => hy2I (h ▸ hbkI))

/-- Split-block subcase of `case4_twoCluster_find_pure_block`. -/
private lemma case4_twoCluster_find_pure_of_split {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I K : Finset α} (hIind : G.IsIndepSet (I : Set α))
    (hL3 : 3 ≤ (I \ K).card)
    (hB4_ne : ∀ b ∈ I \ K, (c4B4 G I K b).Nonempty)
    (col : α → Bool)
    (hcol : ∀ b₁ ∈ I \ K, ∀ b₂ ∈ I \ K, b₁ ≠ b₂ →
      ∀ x ∈ c4B4 G I K b₁, ∀ y ∈ c4B4 G I K b₂, (G.Adj x y ↔ col x = col y))
    {bk x₁ x₂ : α} (hbkL : bk ∈ I \ K)
    (hx₁ : x₁ ∈ c4B4 G I K bk) (hcx1 : col x₁ = true)
    (hx₂ : x₂ ∈ c4B4 G I K bk) (hcx2 : col x₂ = false) :
    ∃ (c1 : Bool) (b₁ b₂ b₃ z₂ z₃ : α),
      b₁ ∈ I \ K ∧ b₂ ∈ I \ K ∧ b₃ ∈ I \ K ∧
      b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₂ ≠ b₃ ∧
      (∀ x ∈ c4B4 G I K b₁, col x = c1) ∧
      z₃ ∈ c4B4 G I K b₃ ∧ col z₃ = c1 ∧
      z₂ ∈ c4B4 G I K b₂ ∧ col z₂ = !c1 := by
  have her2 : 2 ≤ ((I \ K).erase bk).card := by
    rw [Finset.card_erase_of_mem hbkL]
    omega
  obtain ⟨b₁, hb₁er, b₃, hb₃er, hb13⟩ := Finset.one_lt_card.mp (by omega : 1 < ((I \ K).erase bk).card)
  have hb1k : b₁ ≠ bk := (Finset.mem_erase.mp hb₁er).1
  have hb₁L : b₁ ∈ I \ K := (Finset.mem_erase.mp hb₁er).2
  have hb3k : b₃ ≠ bk := (Finset.mem_erase.mp hb₃er).1
  have hb₃L : b₃ ∈ I \ K := (Finset.mem_erase.mp hb₃er).2
  have hsame : ∀ u ∈ c4B4 G I K b₁, ∀ v ∈ c4B4 G I K b₃, col u = col v := by
    intro u hu v hv
    cases hcu : col u
    · cases hcv : col v
      · rfl
      · exfalso
        exact case4_twoCluster_no_split_triple ht5 hIind hbkL hb₃L hb₁L hb3k.symm hb1k.symm hb13.symm
          hx₁ hx₂ hv hu
          ((hcol bk hbkL b₃ hb₃L hb3k.symm x₁ hx₁ v hv).mpr (hcx1.trans hcv.symm))
          (fun h => by have hc := (hcol bk hbkL b₁ hb₁L hb1k.symm x₁ hx₁ u hu).mp h; rw [hcx1, hcu] at hc; cases hc)
          ((hcol bk hbkL b₁ hb₁L hb1k.symm x₂ hx₂ u hu).mpr (hcx2.trans hcu.symm))
          (fun h => by have hc := (hcol bk hbkL b₃ hb₃L hb3k.symm x₂ hx₂ v hv).mp h; rw [hcx2, hcv] at hc; cases hc)
          (fun h => by have hc := (hcol b₃ hb₃L b₁ hb₁L hb13.symm v hv u hu).mp h; rw [hcv, hcu] at hc; cases hc)
    · cases hcv : col v
      · exfalso
        exact case4_twoCluster_no_split_triple ht5 hIind hbkL hb₁L hb₃L hb1k.symm hb3k.symm hb13
          hx₁ hx₂ hu hv
          ((hcol bk hbkL b₁ hb₁L hb1k.symm x₁ hx₁ u hu).mpr (hcx1.trans hcu.symm))
          (fun h => by have hc := (hcol bk hbkL b₃ hb₃L hb3k.symm x₁ hx₁ v hv).mp h; rw [hcx1, hcv] at hc; cases hc)
          ((hcol bk hbkL b₃ hb₃L hb3k.symm x₂ hx₂ v hv).mpr (hcx2.trans hcv.symm))
          (fun h => by have hc := (hcol bk hbkL b₁ hb₁L hb1k.symm x₂ hx₂ u hu).mp h; rw [hcx2, hcu] at hc; cases hc)
          (fun h => by have hc := (hcol b₁ hb₁L b₃ hb₃L hb13 u hu v hv).mp h; rw [hcu, hcv] at hc; cases hc)
      · rfl
  obtain ⟨z₃, hz₃⟩ := hB4_ne b₃ hb₃L
  cases hc1 : col z₃
  · exact ⟨false, b₁, bk, b₃, x₁, z₃, hb₁L, hbkL, hb₃L, hb1k, hb13, hb3k.symm,
      fun x hx => (hsame x hx z₃ hz₃).trans hc1, hz₃, hc1, hx₁, hcx1⟩
  · exact ⟨true, b₁, bk, b₃, x₂, z₃, hb₁L, hbkL, hb₃L, hb1k, hb13, hb3k.symm,
      fun x hx => (hsame x hx z₃ hz₃).trans hc1, hz₃, hc1, hx₂, hcx2⟩

/-- From the 2-cluster coloring on `B₄(b)` (`b ∈ L`, `|L| ≥ 3`) with a non-adjacent cross-block pair,
extract a pure block `b₁` (all color `c1`), a second block `b₃` with `z₃` of color `c1`, and a
third block `b₂` with `z₂` of opposite color `!c1`. -/
private lemma case4_twoCluster_find_pure_block {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I K : Finset α} (hIind : G.IsIndepSet (I : Set α))
    (hL3 : 3 ≤ (I \ K).card)
    (hB4_ne : ∀ b ∈ I \ K, (c4B4 G I K b).Nonempty)
    (col : α → Bool)
    (hcol : ∀ b₁ ∈ I \ K, ∀ b₂ ∈ I \ K, b₁ ≠ b₂ →
      ∀ x ∈ c4B4 G I K b₁, ∀ y ∈ c4B4 G I K b₂, (G.Adj x y ↔ col x = col y))
    {ba bb za zb : α} (hbaL : ba ∈ I \ K) (hbbL : bb ∈ I \ K) (hab : ba ≠ bb)
    (hza : za ∈ c4B4 G I K ba) (hzb : zb ∈ c4B4 G I K bb) (hnadj : ¬G.Adj za zb) :
    ∃ (c1 : Bool) (b₁ b₂ b₃ z₂ z₃ : α),
      b₁ ∈ I \ K ∧ b₂ ∈ I \ K ∧ b₃ ∈ I \ K ∧
      b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₂ ≠ b₃ ∧
      (∀ x ∈ c4B4 G I K b₁, col x = c1) ∧
      z₃ ∈ c4B4 G I K b₃ ∧ col z₃ = c1 ∧
      z₂ ∈ c4B4 G I K b₂ ∧ col z₂ = !c1 := by
  classical
  have hcol_ne : col za ≠ col zb := fun h => hnadj ((hcol ba hbaL bb hbbL hab za hza zb hzb).mpr h)
  have hex_TF : (∃ bT ∈ I \ K, ∃ xT ∈ c4B4 G I K bT, col xT = true) ∧
      (∃ bF ∈ I \ K, ∃ xF ∈ c4B4 G I K bF, col xF = false) := by
    cases hca : col za
    · cases hcb : col zb
      · exact (hcol_ne (hca.trans hcb.symm)).elim
      · exact ⟨⟨bb, hbbL, zb, hzb, hcb⟩, ⟨ba, hbaL, za, hza, hca⟩⟩
    · cases hcb : col zb
      · exact ⟨⟨ba, hbaL, za, hza, hca⟩, ⟨bb, hbbL, zb, hzb, hcb⟩⟩
      · exact (hcol_ne (hca.trans hcb.symm)).elim
  by_cases hsplit : ∃ bk ∈ I \ K,
      (∃ x₁ ∈ c4B4 G I K bk, col x₁ = true) ∧ (∃ x₂ ∈ c4B4 G I K bk, col x₂ = false)
  · obtain ⟨bk, hbkL, ⟨x₁, hx₁, hcx1⟩, ⟨x₂, hx₂, hcx2⟩⟩ := hsplit
    exact case4_twoCluster_find_pure_of_split ht5 hIind hL3 hB4_ne col hcol hbkL hx₁ hcx1 hx₂ hcx2
  · let LT := (I \ K).filter (fun b => ∀ x ∈ c4B4 G I K b, col x = true)
    let LF := (I \ K).filter (fun b => ∀ x ∈ c4B4 G I K b, col x = false)
    have hdisj : Disjoint LT LF := by
      rw [Finset.disjoint_left]
      intro b hbT hbF
      obtain ⟨hbL, hT⟩ := Finset.mem_filter.mp hbT
      have hF := (Finset.mem_filter.mp hbF).2
      obtain ⟨x, hx⟩ := hB4_ne b hbL
      have ht := hT x hx
      have hf := hF x hx
      rw [ht] at hf
      cases hf
    have hunion : LT ∪ LF = I \ K := by
      ext b
      simp only [LT, LF, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hbL
        by_cases hT : ∀ x ∈ c4B4 G I K b, col x = true
        · exact Or.inl ⟨hbL, hT⟩
        · right
          refine ⟨hbL, fun x hx => ?_⟩
          push Not at hT
          obtain ⟨x₀, hx₀, hcx0⟩ := hT
          have hcx0F : col x₀ = false := by
            cases h0 : col x₀
            · rfl
            · exact (hcx0 h0).elim
          cases hcx : col x
          · rfl
          · exact (hsplit ⟨b, hbL, ⟨x, hx, hcx⟩, ⟨x₀, hx₀, hcx0F⟩⟩).elim
    have hsum : LT.card + LF.card = (I \ K).card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    obtain ⟨⟨bT, hbTL, xT, hxT, hcxT⟩, ⟨bF, hbFL, xF, hxF, hcxF⟩⟩ := hex_TF
    have hbT_in : bT ∈ LT := Finset.mem_filter.mpr ⟨hbTL, fun x hx => by
      cases hcx : col x
      · exact (hsplit ⟨bT, hbTL, ⟨xT, hxT, hcxT⟩, ⟨x, hx, hcx⟩⟩).elim
      · rfl⟩
    have hbF_in : bF ∈ LF := Finset.mem_filter.mpr ⟨hbFL, fun x hx => by
      cases hcx : col x
      · rfl
      · exact (hsplit ⟨bF, hbFL, ⟨x, hx, hcx⟩, ⟨xF, hxF, hcxF⟩⟩).elim⟩
    by_cases hLT2 : 2 ≤ LT.card
    · obtain ⟨b₁, hb₁T, b₃, hb₃T, hb13⟩ := Finset.one_lt_card.mp (by omega : 1 < LT.card)
      have hb₁L : b₁ ∈ I \ K := (Finset.mem_filter.mp hb₁T).1
      have hb₃L : b₃ ∈ I \ K := (Finset.mem_filter.mp hb₃T).1
      have hb1F : b₁ ≠ bF := fun h => Finset.disjoint_left.mp hdisj hb₁T (h ▸ hbF_in)
      have hb3F : b₃ ≠ bF := fun h => Finset.disjoint_left.mp hdisj hb₃T (h ▸ hbF_in)
      obtain ⟨z₃, hz₃⟩ := hB4_ne b₃ hb₃L
      exact ⟨true, b₁, bF, b₃, xF, z₃, hb₁L, hbFL, hb₃L, hb1F, hb13, hb3F.symm,
        (Finset.mem_filter.mp hb₁T).2, hz₃, (Finset.mem_filter.mp hb₃T).2 z₃ hz₃, hxF, hcxF⟩
    · have hLF2 : 2 ≤ LF.card := by omega
      obtain ⟨b₁, hb₁F, b₃, hb₃F, hb13⟩ := Finset.one_lt_card.mp (by omega : 1 < LF.card)
      have hb₁L : b₁ ∈ I \ K := (Finset.mem_filter.mp hb₁F).1
      have hb₃L : b₃ ∈ I \ K := (Finset.mem_filter.mp hb₃F).1
      have hb1T : b₁ ≠ bT := fun h => Finset.disjoint_left.mp hdisj (h ▸ hbT_in) hb₁F
      have hb3T : b₃ ≠ bT := fun h => Finset.disjoint_left.mp hdisj (h ▸ hbT_in) hb₃F
      obtain ⟨z₃, hz₃⟩ := hB4_ne b₃ hb₃L
      exact ⟨false, b₁, bT, b₃, xT, z₃, hb₁L, hbTL, hb₃L, hb1T, hb13, hb3T.symm,
        (Finset.mem_filter.mp hb₁F).2, hz₃, (Finset.mem_filter.mp hb₃F).2 z₃ hz₃, hxT, hcxT⟩

/-- In the 2-cluster setting with pure block `B₄(b₁)`, no vertex `q ∈ S_K` can split `B₄(b₁)`. -/
private lemma case4_twoCluster_SK_module {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I K : Finset α} (hIind : G.IsIndepSet (I : Set α))
    (hImax : ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ I.card)
    (hKI : K ⊆ I)
    {b₁ b₂ b₃ z₂ z₃ q x₁ x₂ : α}
    (hb₁L : b₁ ∈ I \ K) (hb₂L : b₂ ∈ I \ K) (hb₃L : b₃ ∈ I \ K)
    (hb12 : b₁ ≠ b₂) (hb13 : b₁ ≠ b₃) (hb23 : b₂ ≠ b₃)
    (hx₁ : x₁ ∈ c4B4 G I K b₁) (hx₂ : x₂ ∈ c4B4 G I K b₁)
    (hz₂ : z₂ ∈ c4B4 G I K b₂) (hz₃ : z₃ ∈ c4B4 G I K b₃)
    (hnx1z2 : ¬G.Adj x₁ z₂) (hnx2z2 : ¬G.Adj x₂ z₂) (hnz23 : ¬G.Adj z₂ z₃)
    (hx1z3 : G.Adj x₁ z₃) (hx2z3 : G.Adj x₂ z₃)
    (hq : q ∈ c4SK G I K) (hqx1 : G.Adj q x₁) (hnqx2 : ¬G.Adj q x₂) : False := by
  obtain ⟨hqI, hMqK⟩ := mem_c4SK.mp hq
  obtain ⟨hx1I, hMx1⟩ := mem_c4B4.mp hx₁
  obtain ⟨hx2I, hMx2⟩ := mem_c4B4.mp hx₂
  obtain ⟨hz2I, hMz2⟩ := mem_c4B4.mp hz₂
  obtain ⟨hz3I, hMz3⟩ := mem_c4B4.mp hz₃
  have hb1I : b₁ ∈ I := (Finset.mem_sdiff.mp hb₁L).1
  have hb1_notK : b₁ ∉ K := (Finset.mem_sdiff.mp hb₁L).2
  have hb2I : b₂ ∈ I := (Finset.mem_sdiff.mp hb₂L).1
  have hb2_notK : b₂ ∉ K := (Finset.mem_sdiff.mp hb₂L).2
  have hb3I : b₃ ∈ I := (Finset.mem_sdiff.mp hb₃L).1
  have hb3_notK : b₃ ∉ K := (Finset.mem_sdiff.mp hb₃L).2
  have hx1b1 : G.Adj x₁ b₁ := (mem_indepNbhd.mp (hMx1 ▸ Finset.mem_insert_self b₁ K)).2
  have hx2b1 : G.Adj x₂ b₁ := (mem_indepNbhd.mp (hMx2 ▸ Finset.mem_insert_self b₁ K)).2
  have hz2b2 : G.Adj z₂ b₂ := (mem_indepNbhd.mp (hMz2 ▸ Finset.mem_insert_self b₂ K)).2
  have hz3b3 : G.Adj z₃ b₃ := (mem_indepNbhd.mp (hMz3 ▸ Finset.mem_insert_self b₃ K)).2
  have hnq_notK : ∀ c ∈ I, c ∉ K → ¬G.Adj q c := fun c hcI hcK hadj =>
    hcK (hMqK (mem_indepNbhd.mpr ⟨hcI, hadj⟩))
  have hnot_B4 : ∀ {b z c : α}, z ∈ c4B4 G I K b → c ∈ I → c ≠ b → c ∉ K → ¬G.Adj z c := by
    intro b z c hz hcI hcb hcK hadj
    have hm : c ∈ indepNbhd G I z := mem_indepNbhd.mpr ⟨hcI, hadj⟩
    rw [(mem_c4B4.mp hz).2, Finset.mem_insert] at hm
    rcases hm with h | h
    · exact hcb h
    · exact hcK h
  have hx12_ne : x₁ ≠ x₂ := fun h => hnqx2 (h ▸ hqx1)
  have hqx2_ne : q ≠ x₂ := fun h => hnq_notK b₁ hb1I hb1_notK (h ▸ hx2b1)
  have hqz2_ne : q ≠ z₂ := fun h => hnq_notK b₂ hb2I hb2_notK (h ▸ hz2b2)
  have hqz3_ne : q ≠ z₃ := fun h => hnq_notK b₃ hb3I hb3_notK (h ▸ hz3b3)
  have hx1z2_ne : x₁ ≠ z₂ := fun h => hnot_B4 hx₁ hb2I hb12.symm hb2_notK (h ▸ hz2b2)
  have hx2z2_ne : x₂ ≠ z₂ := fun h => hnot_B4 hx₂ hb2I hb12.symm hb2_notK (h ▸ hz2b2)
  have hz23_ne : z₂ ≠ z₃ := fun h => hnot_B4 hz₂ hb3I hb23.symm hb3_notK (h ▸ hz3b3)
  by_cases hqz2 : G.Adj q z₂
  · by_cases hx12 : G.Adj x₁ x₂
    · by_cases hqz3 : G.Adj q z₃
      · -- Subdivided 6-claw `{z₃; b₃, q - z₂, x₂ - b₁}`!
        exact no_subdividedClaw6_of_tree_le_five ht5 hz3b3 hqz3.symm hx2z3.symm hqz2 hx2b1
          hnqx2
          (fun h => hnq_notK b₃ hb3I hb3_notK h.symm)
          (fun h => hnot_B4 hx₂ hb3I hb13.symm hb3_notK h.symm)
          (fun h => hnz23 h.symm)
          (fun h => hnot_B4 hz₂ hb3I hb23.symm hb3_notK h.symm)
          hnx2z2
          (hnot_B4 hz₃ hb1I hb13 hb1_notK)
          (hIind hb3I hb1I hb13.symm)
          (hnq_notK b₁ hb1I hb1_notK)
          (hnot_B4 hz₂ hb1I hb12 hb1_notK)
          (fun h => hqI (h ▸ hb3I)) (fun h => hx2I (h ▸ hb3I)) hqx2_ne
          hz23_ne.symm (fun h => hz2I (h ▸ hb3I)) hx2z2_ne
          (fun h => hz3I (h ▸ hb1I)) hb13.symm (fun h => hqI (h ▸ hb1I)) (fun h => hz2I (h ▸ hb1I))
      · -- Subdivided 6-claw `{x₁; b₁, q - z₂, z₃ - b₃}`!
        exact no_subdividedClaw6_of_tree_le_five ht5 hx1b1 hqx1.symm hx1z3 hqz2 hz3b3
          hqz3
          (fun h => hnq_notK b₁ hb1I hb1_notK h.symm)
          (fun h => hnot_B4 hz₃ hb1I hb13 hb1_notK h.symm)
          hnx1z2
          (fun h => hnot_B4 hz₂ hb1I hb12 hb1_notK h.symm)
          (fun h => hnz23 h.symm)
          (hnot_B4 hx₁ hb3I hb13.symm hb3_notK)
          (hIind hb1I hb3I hb13)
          (hnq_notK b₃ hb3I hb3_notK)
          (hnot_B4 hz₂ hb3I hb23.symm hb3_notK)
          (fun h => hqI (h ▸ hb1I)) (fun h => hz3I (h ▸ hb1I)) hqz3_ne
          hx1z2_ne (fun h => hz2I (h ▸ hb1I)) hz23_ne.symm
          (fun h => hx1I (h ▸ hb3I)) hb13 (fun h => hqI (h ▸ hb3I)) (fun h => hz2I (h ▸ hb3I))
    · -- Induced `P₆` `(b₂, z₂, q, x₁, b₁, x₂)`!
      exact no_P6_of_tree_le_five ht5 hz2b2.symm hqz2.symm hqx1 hx1b1 hx2b1.symm
        (fun h => hnq_notK b₂ hb2I hb2_notK h.symm)
        (fun h => hnot_B4 hx₁ hb2I hb12.symm hb2_notK h.symm)
        (hIind hb2I hb1I hb12.symm)
        (fun h => hnot_B4 hx₂ hb2I hb12.symm hb2_notK h.symm)
        (fun h => hnx1z2 h.symm)
        (hnot_B4 hz₂ hb1I hb12 hb1_notK)
        (fun h => hnx2z2 h.symm)
        (hnq_notK b₁ hb1I hb1_notK) hnqx2 hx12
        (fun h => hqI (h ▸ hb2I)) (fun h => hx1I (h ▸ hb2I)) hb12.symm (fun h => hx2I (h ▸ hb2I))
        hx1z2_ne.symm (fun h => hz2I (h ▸ hb1I)) hx2z2_ne.symm
        (fun h => hqI (h ▸ hb1I)) hqx2_ne hx12_ne
  · -- Subdivided 6-claw `{a; q, x₂ - b₁, z₂ - b₂}` for any `a ∈ M(q) ⊆ K`!
    have hMq1 : 1 ≤ (indepNbhd G I q).card := (indepNbhd_card_bounds ht5 hIind hImax hqI).1
    obtain ⟨a, haMq⟩ := Finset.card_pos.mp (by omega : 0 < (indepNbhd G I q).card)
    have haK : a ∈ K := hMqK haMq
    have haI : a ∈ I := hKI haK
    have haq : G.Adj a q := (mem_indepNbhd.mp haMq).2.symm
    have hax2 : G.Adj a x₂ := (mem_indepNbhd.mp (hMx2 ▸ Finset.mem_insert_of_mem haK)).2.symm
    have haz2 : G.Adj a z₂ := (mem_indepNbhd.mp (hMz2 ▸ Finset.mem_insert_of_mem haK)).2.symm
    exact no_subdividedClaw6_of_tree_le_five ht5 haq hax2 haz2 hx2b1 hz2b2
      hnx2z2 hnqx2 hqz2
      (hIind haI hb1I (fun h => hb1_notK (h ▸ haK)))
      (hnq_notK b₁ hb1I hb1_notK)
      (hnot_B4 hz₂ hb1I hb12 hb1_notK)
      (hIind haI hb2I (fun h => hb2_notK (h ▸ haK)))
      (hnq_notK b₂ hb2I hb2_notK)
      (hnot_B4 hx₂ hb2I hb12.symm hb2_notK)
      (hIind hb1I hb2I hb12)
      hqx2_ne hqz2_ne hx2z2_ne
      (fun h => hb1_notK (h ▸ haK)) (fun h => hqI (h ▸ hb1I)) (fun h => hz2I (h ▸ hb1I))
      (fun h => hb2_notK (h ▸ haK)) (fun h => hqI (h ▸ hb2I)) (fun h => hx2I (h ▸ hb2I)) hb12

/-- In the 2-cluster setting, `H_A = V(G) \ U(b₁)` induces a connected subgraph. -/
private lemma case4_twoCluster_HA_connected {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I K : Finset α} (hIind : G.IsIndepSet (I : Set α))
    (hImax : ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ I.card)
    (hKI : K ⊆ I) (hK3 : K.card = 3)
    (hS4_core : ∀ z : α, z ∉ I → (indepNbhd G I z).card = 4 → K ⊆ indepNbhd G I z)
    (hL4_2 : 2 ≤ (c4L4 G I K).card)
    (hno_multiL : ∀ v : α, v ∉ I → (indepNbhd G I v ∩ (I \ K)).card ≤ 1)
    (hB4_ne : ∀ b ∈ I \ K, (c4B4 G I K b).Nonempty)
    {b₁ b₃ z₃ : α} (hb₁L : b₁ ∈ I \ K) (hb₃L : b₃ ∈ I \ K) (hb13 : b₁ ≠ b₃)
    (hz₃ : z₃ ∈ c4B4 G I K b₃) :
    (G.induce ((Finset.univ \ c4U G I K b₁ : Finset α) : Set α)).Connected := by
  have ⟨hpart, _, hUdisj, hVHdisj⟩ :=
    case4_vertex_partition ht5 hIind hImax hKI hK3 hS4_core hL4_2 hno_multiL
  let H_A : Finset α := Finset.univ \ c4U G I K b₁
  have hnot_U1_of_K : ∀ a ∈ K, a ∈ H_A := fun a haK =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, fun h =>
      Finset.disjoint_left.mp hVHdisj (Finset.mem_union_left _ haK) (Finset.mem_biUnion.mpr ⟨b₁, hb₁L, h⟩)⟩
  have hnot_U1_of_other : ∀ b ∈ I \ K, b ≠ b₁ → ∀ v ∈ c4U G I K b, v ∈ H_A := fun b hbL hne v hv =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun h =>
      Finset.disjoint_left.mp (hUdisj b hbL b₁ hb₁L hne) hv h⟩
  have hz3HA : z₃ ∈ H_A := hnot_U1_of_other b₃ hb₃L hb13.symm z₃ (Finset.mem_union_left _ (mem_c4Bhi.mpr (Or.inl hz₃)))
  have : Nonempty ↥(H_A : Set α) := ⟨⟨z₃, hz3HA⟩⟩
  have hreach_K : ∀ a : α, (haK : a ∈ K) →
      (G.induce (H_A : Set α)).Reachable ⟨a, hnot_U1_of_K a haK⟩ ⟨z₃, hz3HA⟩ := by
    intro a haK
    have haz3 : G.Adj a z₃ := (mem_indepNbhd.mp ((mem_c4B4.mp hz₃).2 ▸ Finset.mem_insert_of_mem haK)).2.symm
    exact SimpleGraph.Adj.reachable (show (G.induce (H_A : Set α)).Adj ⟨a, hnot_U1_of_K a haK⟩ ⟨z₃, hz3HA⟩ from haz3)
  have hreach_z3 : ∀ v : ↥(H_A : Set α), (G.induce (H_A : Set α)).Reachable v ⟨z₃, hz3HA⟩ := by
    intro ⟨v, hvHA⟩
    have hv_notU1 : v ∉ c4U G I K b₁ := (Finset.mem_sdiff.mp hvHA).2
    rcases hpart v with hvK | hvSK | ⟨b, hbL, hvU⟩
    · exact hreach_K v hvK
    · obtain ⟨hvI, hMvK⟩ := mem_c4SK.mp hvSK
      have h1 : 1 ≤ (indepNbhd G I v).card := (indepNbhd_card_bounds ht5 hIind hImax hvI).1
      obtain ⟨a, haMv⟩ := Finset.card_pos.mp (by omega : 0 < (indepNbhd G I v).card)
      have haK : a ∈ K := hMvK haMv
      have hva : (G.induce (H_A : Set α)).Adj ⟨v, hvHA⟩ ⟨a, hnot_U1_of_K a haK⟩ :=
        (mem_indepNbhd.mp haMv).2
      exact hva.reachable.trans (hreach_K a haK)
    · have hbb1 : b ≠ b₁ := fun h => hv_notU1 (h ▸ hvU)
      obtain ⟨a0, ha0K⟩ := Finset.card_pos.mp (by omega : 0 < K.card)
      obtain ⟨zb, hzbB4⟩ := hB4_ne b hbL
      have hzbHA : zb ∈ H_A := hnot_U1_of_other b hbL hbb1 zb (Finset.mem_union_left _ (mem_c4Bhi.mpr (Or.inl hzbB4)))
      have hzba0 : (G.induce (H_A : Set α)).Adj ⟨zb, hzbHA⟩ ⟨a0, hnot_U1_of_K a0 ha0K⟩ :=
        show G.Adj zb a0 from (mem_indepNbhd.mp ((mem_c4B4.mp hzbB4).2 ▸ Finset.mem_insert_of_mem ha0K)).2
      have hreach_zb : (G.induce (H_A : Set α)).Reachable ⟨zb, hzbHA⟩ ⟨z₃, hz3HA⟩ :=
        hzba0.reachable.trans (hreach_K a0 ha0K)
      have hbHA : b ∈ H_A := hnot_U1_of_other b hbL hbb1 b (Finset.mem_union_right _ (Finset.mem_insert_self b _))
      have hbz : (G.induce (H_A : Set α)).Adj ⟨b, hbHA⟩ ⟨zb, hzbHA⟩ :=
        show G.Adj b zb from (mem_indepNbhd.mp ((mem_c4B4.mp hzbB4).2 ▸ Finset.mem_insert_self b K)).2.symm
      rcases Finset.mem_union.mp hvU with hvBhi | hvC
      · rcases mem_c4Bhi.mp hvBhi with hvB4 | hvB3
        · have hva0 : (G.induce (H_A : Set α)).Adj ⟨v, hvHA⟩ ⟨a0, hnot_U1_of_K a0 ha0K⟩ :=
            show G.Adj v a0 from (mem_indepNbhd.mp ((mem_c4B4.mp hvB4).2 ▸ Finset.mem_insert_of_mem ha0K)).2
          exact hva0.reachable.trans (hreach_K a0 ha0K)
        · have ⟨h2, _⟩ := c4B3_miss_K hK3 hbL hvB3
          obtain ⟨a, ha_in⟩ := Finset.card_pos.mp (by omega : 0 < (indepNbhd G I v ∩ K).card)
          have haK : a ∈ K := (Finset.mem_inter.mp ha_in).2
          have hva : (G.induce (H_A : Set α)).Adj ⟨v, hvHA⟩ ⟨a, hnot_U1_of_K a haK⟩ :=
            show G.Adj v a from (mem_indepNbhd.mp (Finset.mem_inter.mp ha_in).1).2
          exact hva.reachable.trans (hreach_K a haK)
      · rcases Finset.mem_insert.mp hvC with rfl | hvS1
        · exact hbz.reachable.trans hreach_zb
        · have hvb : (G.induce (H_A : Set α)).Adj ⟨v, hvHA⟩ ⟨b, hbHA⟩ :=
            show G.Adj v b from (mem_indepNbhd.mp ((mem_c4S1.mp hvS1).2 ▸ Finset.mem_singleton_self b)).2
          exact hvb.reachable.trans (hbz.reachable.trans hreach_zb)
  exact ⟨fun u v => (hreach_z3 u).trans (hreach_z3 v).symm⟩

/-- In the 2-cluster setting with pure block `b₁` (color `c1`) and opposite-color vertex `z₂ ∈ B₄(b₂)`,
every independent set inside `B₄(b₁)` has size `≤ 2`. -/
private lemma case4_twoCluster_alpha_le2 {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I K : Finset α} (hIind : G.IsIndepSet (I : Set α)) (hKI : K ⊆ I)
    {a₀ b₁ b₂ z₂ : α} (ha0K : a₀ ∈ K) (_hb₁L : b₁ ∈ I \ K) (hb₂L : b₂ ∈ I \ K) (hb12 : b₁ ≠ b₂)
    (hz₂ : z₂ ∈ c4B4 G I K b₂)
    (hnx_z2 : ∀ x ∈ c4B4 G I K b₁, ¬G.Adj x z₂)
    {J : Finset α} (hJF : J ⊆ c4B4 G I K b₁) (hJind : G.IsIndepSet (J : Set α)) :
    J.card ≤ 2 := by
  by_contra hgt
  obtain ⟨x₁, hx1J, x₂, hx2J, hx12⟩ := Finset.one_lt_card.mp (by omega : 1 < J.card)
  have hrem : 0 < ((J.erase x₁).erase x₂).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hx12.symm, hx2J⟩),
      Finset.card_erase_of_mem hx1J]
    omega
  obtain ⟨x₃, hx3er⟩ := Finset.card_pos.mp hrem
  have hx32 : x₃ ≠ x₂ := (Finset.mem_erase.mp hx3er).1
  have hx31 : x₃ ≠ x₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx3er).2).1
  have hx3J : x₃ ∈ J := (Finset.mem_erase.mp (Finset.mem_erase.mp hx3er).2).2
  have hx1F : x₁ ∈ c4B4 G I K b₁ := hJF hx1J
  have hx2F : x₂ ∈ c4B4 G I K b₁ := hJF hx2J
  have hx3F : x₃ ∈ c4B4 G I K b₁ := hJF hx3J
  have ha0I : a₀ ∈ I := hKI ha0K
  have hb2I : b₂ ∈ I := (Finset.mem_sdiff.mp hb₂L).1
  have hb2_notK : b₂ ∉ K := (Finset.mem_sdiff.mp hb₂L).2
  have hnx_b2 : ∀ x ∈ c4B4 G I K b₁, ¬G.Adj x b₂ := fun x hx hadj => by
    have hm : b₂ ∈ indepNbhd G I x := mem_indepNbhd.mpr ⟨hb2I, hadj⟩
    rw [(mem_c4B4.mp hx).2, Finset.mem_insert] at hm
    rcases hm with h | h
    · exact hb12 h.symm
    · exact hb2_notK h
  have hax : ∀ x ∈ c4B4 G I K b₁, G.Adj a₀ x := fun x hx =>
    (mem_indepNbhd.mp ((mem_c4B4.mp hx).2 ▸ Finset.mem_insert_of_mem ha0K)).2.symm
  have haz2 : G.Adj a₀ z₂ :=
    (mem_indepNbhd.mp ((mem_c4B4.mp hz₂).2 ▸ Finset.mem_insert_of_mem ha0K)).2.symm
  have hz2b2 : G.Adj z₂ b₂ :=
    (mem_indepNbhd.mp ((mem_c4B4.mp hz₂).2 ▸ Finset.mem_insert_self b₂ K)).2
  have hxz2_ne : ∀ x ∈ c4B4 G I K b₁, x ≠ z₂ := fun x hx h => hnx_b2 x hx (h ▸ hz2b2)
  exact no_star4_pendant_of_tree_le_five ht5
    (hax x₁ hx1F) (hax x₂ hx2F) (hax x₃ hx3F) haz2 hz2b2
    (hJind hx1J hx2J hx12) (hJind hx1J hx3J hx31.symm) (hnx_z2 x₁ hx1F)
    (hJind hx2J hx3J hx32.symm) (hnx_z2 x₂ hx2F) (hnx_z2 x₃ hx3F)
    (hIind ha0I hb2I (fun h => hb2_notK (h ▸ ha0K)))
    (hnx_b2 x₁ hx1F) (hnx_b2 x₂ hx2F) (hnx_b2 x₃ hx3F)
    hx12 hx31.symm (hxz2_ne x₁ hx1F) hx32.symm (hxz2_ne x₂ hx2F) (hxz2_ne x₃ hx3F)
    (fun h => hb2_notK (h ▸ ha0K))
    (fun h => (mem_c4B4.mp hx1F).1 (h ▸ hb2I))
    (fun h => (mem_c4B4.mp hx2F).1 (h ▸ hb2I))
    (fun h => (mem_c4B4.mp hx3F).1 (h ▸ hb2I))

/-- In the 2-cluster setting with pure block `b₁` (`B₃(b₁) = ∅`), `B₄(b₁) ⊆ U(b₁)` is an exact
module with respect to `H_A = Finset.univ \ U(b₁)`. -/
private lemma case4_twoCluster_module {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I K : Finset α} (hIind : G.IsIndepSet (I : Set α))
    (hImax : ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ I.card)
    (hI6 : 6 ≤ I.card) (hKI : K ⊆ I) (hK3 : K.card = 3)
    (hS4_core : ∀ z : α, z ∉ I → (indepNbhd G I z).card = 4 → K ⊆ indepNbhd G I z)
    (hL4_2 : 2 ≤ (c4L4 G I K).card)
    (hno_multiL : ∀ v : α, v ∉ I → (indepNbhd G I v ∩ (I \ K)).card ≤ 1)
    (hBhi_ne : ∀ b ∈ I \ K, (c4Bhi G I K b).Nonempty)
    (col : α → Bool)
    (hcol : ∀ ba ∈ I \ K, ∀ bb ∈ I \ K, ba ≠ bb →
      ∀ x ∈ c4B4 G I K ba, ∀ y ∈ c4B4 G I K bb, (G.Adj x y ↔ col x = col y))
    {c1 : Bool} {b₁ b₂ b₃ z₂ z₃ : α}
    (hb₁L : b₁ ∈ I \ K) (hb₂L : b₂ ∈ I \ K) (hb₃L : b₃ ∈ I \ K)
    (hb12 : b₁ ≠ b₂) (hb13 : b₁ ≠ b₃) (hb23 : b₂ ≠ b₃)
    (hpure1 : ∀ x ∈ c4B4 G I K b₁, col x = c1)
    (hz₃ : z₃ ∈ c4B4 G I K b₃) (hcz3 : col z₃ = c1)
    (hz₂ : z₂ ∈ c4B4 G I K b₂) (hcz2 : col z₂ = !c1)
    (hnz23 : ¬G.Adj z₂ z₃)
    (hU1_eq : c4U G I K b₁ = c4B4 G I K b₁ ∪ insert b₁ (c4S1 G I b₁)) :
    ∀ v ∈ Finset.univ \ c4U G I K b₁,
      (∀ y ∈ c4B4 G I K b₁, G.Adj v y) ∨ (∀ y ∈ c4U G I K b₁, ¬G.Adj v y) := by
  have ⟨hpart, _, hUdisj, _⟩ :=
    case4_vertex_partition ht5 hIind hImax hKI hK3 hS4_core hL4_2 hno_multiL
  intro v hvHA
  have hv_notU1 : v ∉ c4U G I K b₁ := (Finset.mem_sdiff.mp hvHA).2
  have hmiss_Kb : ∀ u ∈ insert b₁ (c4S1 G I b₁), ¬G.Adj v u := fun u hu hvu =>
    hv_notU1 (case4_s1_isolated ht5 hIind hImax hI6 hKI hK3 hS4_core hL4_2 hno_multiL hBhi_ne hb₁L hu hvu.symm)
  rcases hpart v with hvK | hvSK | ⟨b, hbL, hvU⟩
  · left
    intro y hyF
    exact (mem_indepNbhd.mp ((mem_c4B4.mp hyF).2 ▸ Finset.mem_insert_of_mem hvK)).2.symm
  · by_cases hex : ∃ x₁ ∈ c4B4 G I K b₁, G.Adj v x₁
    · obtain ⟨x₁, hx₁F, hvx1⟩ := hex
      left
      intro x₂ hx₂F
      by_contra hnvx2
      have hnx_z2 : ∀ x ∈ c4B4 G I K b₁, ¬G.Adj x z₂ := fun x hx hadj => by
        have heq := (hcol b₁ hb₁L b₂ hb₂L hb12 x hx z₂ hz₂).mp hadj
        rw [hpure1 x hx, hcz2] at heq
        cases c1 <;> simp at heq
      have hx_z3 : ∀ x ∈ c4B4 G I K b₁, G.Adj x z₃ := fun x hx =>
        (hcol b₁ hb₁L b₃ hb₃L hb13 x hx z₃ hz₃).mpr ((hpure1 x hx).trans hcz3.symm)
      exact case4_twoCluster_SK_module ht5 hIind hImax hKI hb₁L hb₂L hb₃L hb12 hb13 hb23
        hx₁F hx₂F hz₂ hz₃ (hnx_z2 x₁ hx₁F) (hnx_z2 x₂ hx₂F) hnz23 (hx_z3 x₁ hx₁F) (hx_z3 x₂ hx₂F)
        hvSK hvx1 hnvx2
    · right
      intro y hyFall
      rw [hU1_eq, Finset.mem_union] at hyFall
      rcases hyFall with hyF | hyK
      · exact fun hvy => hex ⟨y, hyF, hvy⟩
      · exact hmiss_Kb y hyK
  · have hbb1 : b ≠ b₁ := fun h => hv_notU1 (h ▸ hvU)
    rcases Finset.mem_union.mp hvU with hvBhi | hvC
    · rcases mem_c4Bhi.mp hvBhi with hvB4 | hvB3
      · by_cases hcv : col v = c1
        · left
          intro y hyF
          exact (hcol b hbL b₁ hb₁L hbb1 v hvB4 y hyF).mpr (hcv.trans (hpure1 y hyF).symm)
        · right
          intro y hyFall
          rw [hU1_eq, Finset.mem_union] at hyFall
          rcases hyFall with hyF | hyK
          · intro hvy
            have heq := (hcol b hbL b₁ hb₁L hbb1 v hvB4 y hyF).mp hvy
            exact hcv (heq.trans (hpure1 y hyF))
          · exact hmiss_Kb y hyK
      · left
        intro y hyF
        exact (c4B4_adj_B3_other ht5 hIind hK3 hb₁L hbL hbb1.symm hyF hvB3).symm
    · right
      intro y hyFall hyadj
      exact Finset.disjoint_left.mp (hUdisj b hbL b₁ hb₁L hbb1)
        (case4_s1_isolated ht5 hIind hImax hI6 hKI hK3 hS4_core hL4_2 hno_multiL hBhi_ne hbL hvC hyadj)
        hyFall

/-- **Step 3.2A (2-Cluster 3-Core)**: If some cross-block pair in `S₄` is non-adjacent, then
`k3_module_fan_reduction` + `hmin` yields `HasHamiltonianPath G`. -/
private theorem case4_twoCluster_hasHamiltonianPath
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α)
    (h3 : 3 ≤ vertexConnectivity G)
    (ht5 : largestInducedTreeSize G ≤ 5)
    (hmin : ∀ W : Finset α, W.card < Fintype.card α →
      3 ≤ vertexConnectivity (G.induce (W : Set α)) →
      HasHamiltonianPath (G.induce (W : Set α)))
    {I K : Finset α} (hIind : G.IsIndepSet (I : Set α))
    (hImax : ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ I.card)
    (hI6 : 6 ≤ I.card) (hKI : K ⊆ I) (hK3 : K.card = 3)
    (hS4_core : ∀ z : α, z ∉ I → (indepNbhd G I z).card = 4 → K ⊆ indepNbhd G I z)
    (hL4_2 : 2 ≤ (c4L4 G I K).card)
    (hno_multiL : ∀ v : α, v ∉ I → (indepNbhd G I v ∩ (I \ K)).card ≤ 1)
    (hBhi_ne : ∀ b ∈ I \ K, (c4Bhi G I K b).Nonempty)
    {ba bb za zb : α} (hbaL : ba ∈ I \ K) (hbbL : bb ∈ I \ K) (hab : ba ≠ bb)
    (hza : za ∈ c4B4 G I K ba) (hzb : zb ∈ c4B4 G I K bb) (hnadj : ¬G.Adj za zb) :
    HasHamiltonianPath G := by
  classical
  have hcard3 : 3 ≤ Fintype.card α := card_ge_three_of_two_le_vertexConnectivity (G := G) (by omega)
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hL3 : 3 ≤ (I \ K).card := by
    have h := Finset.card_sdiff_add_card_eq_card hKI
    omega
  have hB4_ne : ∀ b ∈ I \ K, (c4B4 G I K b).Nonempty := by
    intro b hbL
    by_cases h1 : b = ba
    · exact h1 ▸ ⟨za, hza⟩
    · by_cases h2 : b = bb
      · exact h2 ▸ ⟨zb, hzb⟩
      · obtain ⟨y, hyBhi⟩ := hBhi_ne b hbL
        rcases mem_c4Bhi.mp hyBhi with h4 | h3'
        · exact ⟨y, h4⟩
        · exact (case4_twoCluster_no_B3_third ht5 hIind hK3 hbaL hbbL hbL hab (Ne.symm h1) (Ne.symm h2) hza hzb hnadj h3').elim
  obtain ⟨a₀, ha0K⟩ := Finset.card_pos.mp (by omega : 0 < K.card)
  have ha0I : a₀ ∈ I := hKI ha0K
  have hLsub : I \ K ⊆ I.erase a₀ := fun b hb =>
    Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hb).2 (h ▸ ha0K), (Finset.mem_sdiff.mp hb).1⟩
  obtain ⟨col, hcol⟩ := k3_twoCluster_crossBlock G ht5 I hIind a₀ ha0I (I \ K) hLsub hL3
    (c4B4 G I K) hB4_ne
    (fun b _ x hx => (mem_c4B4.mp hx).1)
    (fun b _ x hx => (mem_indepNbhd.mp ((mem_c4B4.mp hx).2 ▸ Finset.mem_insert_of_mem ha0K)).2)
    (fun b _ x hx => (mem_indepNbhd.mp ((mem_c4B4.mp hx).2 ▸ Finset.mem_insert_self b K)).2)
    (fun b _ x hx b' hb'L hne hadj => by
      have hm : b' ∈ indepNbhd G I x := mem_indepNbhd.mpr ⟨(Finset.mem_sdiff.mp hb'L).1, hadj⟩
      rw [(mem_c4B4.mp hx).2, Finset.mem_insert] at hm
      rcases hm with h | h
      · exact hne h
      · exact (Finset.mem_sdiff.mp hb'L).2 h)
  obtain ⟨c1, b₁, b₂, b₃, z₂, z₃, hb₁L, hb₂L, hb₃L, hb12, hb13, hb23,
      hpure1, hz₃, hcz3, hz₂, hcz2⟩ :=
    case4_twoCluster_find_pure_block ht5 hIind hL3 hB4_ne col hcol hbaL hbbL hab hza hzb hnadj
  have hnz23 : ¬G.Adj z₂ z₃ := fun h => by
    have heq := (hcol b₂ hb₂L b₃ hb₃L hb23 z₂ hz₂ z₃ hz₃).mp h
    rw [hcz2, hcz3] at heq
    cases c1 <;> simp at heq
  have hB3_1_emp : c4B3 G I K b₁ = ∅ := by
    ext y
    simp only [Finset.notMem_empty, iff_false]
    intro hy
    exact case4_twoCluster_no_B3_third ht5 hIind hK3 hb₂L hb₃L hb₁L hb23 hb12.symm hb13.symm hz₂ hz₃ hnz23 hy
  have hBhi1_eq : c4Bhi G I K b₁ = c4B4 G I K b₁ := by
    simp [c4Bhi, hB3_1_emp]
  have hU1_eq : c4U G I K b₁ = c4B4 G I K b₁ ∪ insert b₁ (c4S1 G I b₁) := by
    simp [c4U, hBhi1_eq]
  have ⟨_, hBCdisj, _, hVHdisj⟩ :=
    case4_vertex_partition ht5 hIind hImax hKI hK3 hS4_core hL4_2 hno_multiL
  have hdisjFK : Disjoint (c4B4 G I K b₁) (insert b₁ (c4S1 G I b₁)) := by
    rw [← hBhi1_eq]
    exact hBCdisj b₁ hb₁L
  have hF3 : 3 ≤ (c4B4 G I K b₁).card := by
    rw [← hBhi1_eq]
    exact case4_Bhi_card_ge3 h3 ht5 hIind hImax hI6 hKI hK3 hS4_core hL4_2 hno_multiL hBhi_ne hb₁L
  have hnx_z2 : ∀ x ∈ c4B4 G I K b₁, ¬G.Adj x z₂ := fun x hx hadj => by
    have heq := (hcol b₁ hb₁L b₂ hb₂L hb12 x hx z₂ hz₂).mp hadj
    rw [hpure1 x hx, hcz2] at heq
    cases c1 <;> simp at heq
  have hαF : ∀ J : Finset α, J ⊆ c4B4 G I K b₁ → G.IsIndepSet (J : Set α) → J.card ≤ 2 :=
    fun _ hJF hJind => case4_twoCluster_alpha_le2 ht5 hIind hKI ha0K hb₁L hb₂L hb12 hz₂ hnx_z2 hJF hJind
  have hKcl : ∀ u ∈ insert b₁ (c4S1 G I b₁), ∀ v ∈ insert b₁ (c4S1 G I b₁), u ≠ v → G.Adj u v :=
    c4S1_insert_clique hIind hImax (Finset.mem_sdiff.mp hb₁L).1
  have hjoin : ∀ u ∈ insert b₁ (c4S1 G I b₁), ∀ y ∈ c4B4 G I K b₁, G.Adj u y := by
    intro u hu y hy
    rcases Finset.mem_insert.mp hu with hub1 | huS1
    · subst u
      exact (mem_indepNbhd.mp ((mem_c4B4.mp hy).2 ▸ Finset.mem_insert_self b₁ K)).2.symm
    · exact case4_s1_adj_Bhi_same ht5 hIind hKI hK3 hL4_2 hb₁L huS1 (mem_c4Bhi.mpr (Or.inl hy))
  obtain ⟨⟨y₁, hy₁F, y₂, hy₂F, hy12⟩,
      ⟨P_F, hPFne, hPFnd, hPFch, hPFmem, hPFh, hPFl⟩,
      ⟨P_F1, P_F2, hPF1ne, hPF2ne, hPF12nd, hPF1ch, hPF2ch, hPF12mem, hPF1h, hPF1l, hPF2h, hPF2l⟩⟩ :=
    block_one_and_two_pathCover G hdisjFK ⟨b₁, Finset.mem_insert_self b₁ _⟩ hF3 hαF hKcl hjoin
  have ⟨hPF1nd, hPF2nd, hPF12dj⟩ := List.nodup_append.mp hPF12nd
  have hmod := case4_twoCluster_module ht5 hIind hImax hI6 hKI hK3 hS4_core hL4_2 hno_multiL hBhi_ne
    col hcol hb₁L hb₂L hb₃L hb12 hb13 hb23 hpure1 hz₃ hcz3 hz₂ hcz2 hnz23 hU1_eq
  have hFsub : c4B4 G I K b₁ ⊆ c4U G I K b₁ := by
    rw [hU1_eq]
    exact Finset.subset_union_left
  have hHA2 : 2 ≤ (Finset.univ \ c4U G I K b₁).card := by
    have hKsub : K ⊆ Finset.univ \ c4U G I K b₁ := fun a haK => Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, fun h =>
      Finset.disjoint_left.mp hVHdisj (Finset.mem_union_left _ haK) (Finset.mem_biUnion.mpr ⟨b₁, hb₁L, h⟩)⟩
    have := Finset.card_le_card hKsub
    omega
  have hFall3 : 3 ≤ (c4U G I K b₁).card := by
    have := Finset.card_le_card hFsub
    omega
  have hHA_conn : (G.induce ((Finset.univ \ c4U G I K b₁ : Finset α) : Set α)).Connected :=
    case4_twoCluster_HA_connected ht5 hIind hImax hKI hK3 hS4_core hL4_2 hno_multiL hB4_ne hb₁L hb₃L hb13 hz₃
  have hred := k3_module_fan_reduction G h3 (Finset.univ \ c4U G I K b₁) (c4U G I K b₁) (c4B4 G I K b₁)
    Finset.disjoint_sdiff.symm
    (by rw [Finset.union_comm]; exact Finset.union_sdiff_of_subset (Finset.subset_univ _))
    hFsub hHA2 hFall3 hHA_conn hmod hy₁F hy₂F hy12
    P_F hPFne hPFnd hPFch (fun z => by rw [hU1_eq]; exact hPFmem z) hPFh hPFl
    P_F1 P_F2 hPF1ne hPF2ne hPF1nd hPF2nd (fun x hx1 hx2 => hPF12dj x hx1 x hx2 rfl)
    hPF1ch hPF2ch (fun z => by rw [← List.mem_append, hU1_eq]; exact hPF12mem z)
    hPF1h hPF1l hPF2h hPF2l
  dsimp only at hred
  have hVlt : ((Finset.univ \ c4U G I K b₁) ∪ {y₁, y₂}).card < Fintype.card α := by
    simpa only [Finset.coe_sort_coe, Fintype.card_coe] using hred.2.2.1
  exact hred.2.2.2 (hmin ((Finset.univ \ c4U G I K b₁) ∪ {y₁, y₂}) hVlt hred.2.1)

/-! ### Section 4: Step 3.2B — 1-Cluster 3-Core (`CoreBlocks`, Good-Endpoint Cover, Facts 1–3) -/

/-- Helper for `case4_oneCluster_B3_adj_B3`: if a third block `bz` has a `B₄`-vertex `z`, then
`ya ∈ B₃(ba)` and `yb ∈ B₃(bb)` are adjacent. -/
private lemma case4_B3_adj_via_B4 {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I K : Finset α} (hIind : G.IsIndepSet (I : Set α))
    (hKI : K ⊆ I) (hK3 : K.card = 3)
    {ba bb bz ya yb z : α}
    (hbaL : ba ∈ I \ K) (hbbL : bb ∈ I \ K) (hbzL : bz ∈ I \ K)
    (hab : ba ≠ bb) (haz : ba ≠ bz) (hbz : bb ≠ bz)
    (hya : ya ∈ c4B3 G I K ba) (hyb : yb ∈ c4B3 G I K bb) (hz : z ∈ c4B4 G I K bz) :
    G.Adj ya yb := by
  by_contra hnyab
  obtain ⟨hyaI, hbaMa, _, hMasub⟩ := mem_c4B3.mp hya
  obtain ⟨hybI, hbbMb, _, hMbsub⟩ := mem_c4B3.mp hyb
  obtain ⟨hzI, hMz⟩ := mem_c4B4.mp hz
  obtain ⟨_, a_miss, haK, ha_notMa, _⟩ := c4B3_miss_K hK3 hbaL hya
  have hsameK := c4B3_same_K_of_ne ht5 hIind hK3 hbaL hbbL hab hya hyb
  have ha_notMb : a_miss ∉ indepNbhd G I yb := fun hm =>
    ha_notMa (Finset.mem_inter.mp (hsameK.symm ▸ Finset.mem_inter.mpr ⟨hm, haK⟩)).1
  have haI : a_miss ∈ I := hKI haK
  have hbaI : ba ∈ I := (Finset.mem_sdiff.mp hbaL).1
  have hba_notK : ba ∉ K := (Finset.mem_sdiff.mp hbaL).2
  have hbbI : bb ∈ I := (Finset.mem_sdiff.mp hbbL).1
  have hbb_notK : bb ∉ K := (Finset.mem_sdiff.mp hbbL).2
  have hza : G.Adj z a_miss := (mem_indepNbhd.mp (hMz ▸ Finset.mem_insert_of_mem haK)).2
  have hzya : G.Adj z ya := c4B4_adj_B3_other ht5 hIind hK3 hbzL hbaL haz.symm hz hya
  have hzyb : G.Adj z yb := c4B4_adj_B3_other ht5 hIind hK3 hbzL hbbL hbz.symm hz hyb
  have hyaba : G.Adj ya ba := (mem_indepNbhd.mp hbaMa).2
  have hybbb : G.Adj yb bb := (mem_indepNbhd.mp hbbMb).2
  have hnz_L : ∀ c ∈ I, c ≠ bz → c ∉ K → ¬G.Adj z c := fun c hcI hcb hcK hadj => by
    have hm : c ∈ indepNbhd G I z := mem_indepNbhd.mpr ⟨hcI, hadj⟩
    rw [hMz, Finset.mem_insert] at hm
    rcases hm with h | h
    · exact hcb h
    · exact hcK h
  have hnya_bb : ¬G.Adj ya bb := fun hadj => by
    rcases Finset.mem_insert.mp (hMasub (mem_indepNbhd.mpr ⟨hbbI, hadj⟩)) with h | h
    · exact hab h.symm
    · exact hbb_notK h
  have hnyb_ba : ¬G.Adj yb ba := fun hadj => by
    rcases Finset.mem_insert.mp (hMbsub (mem_indepNbhd.mpr ⟨hbaI, hadj⟩)) with h | h
    · exact hab h
    · exact hba_notK h
  have hyab_ne : ya ≠ yb := fun h => hnyb_ba (h ▸ hyaba)
  exact no_subdividedClaw6_of_tree_le_five ht5 hza hzya hzyb hyaba hybbb
    hnyab
    (fun h => ha_notMa (mem_indepNbhd.mpr ⟨haI, h.symm⟩))
    (fun h => ha_notMb (mem_indepNbhd.mpr ⟨haI, h.symm⟩))
    (hnz_L ba hbaI haz hba_notK)
    (hIind haI hbaI (fun h => hba_notK (h ▸ haK)))
    hnyb_ba
    (hnz_L bb hbbI hbz hbb_notK)
    (hIind haI hbbI (fun h => hbb_notK (h ▸ haK)))
    hnya_bb
    (hIind hbaI hbbI hab)
    (fun h => hyaI (h ▸ haI)) (fun h => hybI (h ▸ haI)) hyab_ne
    (fun h => hzI (h ▸ hbaI)) (fun h => hba_notK (h ▸ haK)) (fun h => hybI (h ▸ hbaI))
    (fun h => hzI (h ▸ hbbI)) (fun h => hbb_notK (h ▸ haK)) (fun h => hyaI (h ▸ hbbI)) hab

/-- In the 1-cluster setting (`hcross4`), any two `B₃` vertices from distinct blocks are adjacent. -/
private lemma case4_oneCluster_B3_adj_B3 {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I K : Finset α} (hIind : G.IsIndepSet (I : Set α))
    (hI6 : 6 ≤ I.card) (hKI : K ⊆ I) (hK3 : K.card = 3)
    (hL4_2 : 2 ≤ (c4L4 G I K).card)
    (hBhi_ne : ∀ b ∈ I \ K, (c4Bhi G I K b).Nonempty)
    {b₁ b₂ y₁ y₂ : α} (hb₁L : b₁ ∈ I \ K) (hb₂L : b₂ ∈ I \ K) (hb12 : b₁ ≠ b₂)
    (hy₁ : y₁ ∈ c4B3 G I K b₁) (hy₂ : y₂ ∈ c4B3 G I K b₂) :
    G.Adj y₁ y₂ := by
  by_cases hex : ∃ b₃ ∈ c4L4 G I K, b₃ ≠ b₁ ∧ b₃ ≠ b₂
  · obtain ⟨b₃, hb₃L4, hb31, hb32⟩ := hex
    obtain ⟨hb₃L, z₃, hz₃⟩ := mem_c4L4.mp hb₃L4
    exact case4_B3_adj_via_B4 ht5 hIind hKI hK3 hb₁L hb₂L hb₃L hb12 hb31.symm hb32.symm hy₁ hy₂ hz₃
  · have hL4_sub : c4L4 G I K ⊆ {b₁, b₂} := by
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases h1 : c = b₁
      · exact Or.inl h1
      · right
        by_contra h2
        exact hex ⟨c, hc, h1, h2⟩
    have hL4_eq : c4L4 G I K = {b₁, b₂} :=
      Finset.eq_of_subset_of_card_le hL4_sub (by rw [Finset.card_pair hb12]; omega)
    have hb₁L4 : b₁ ∈ c4L4 G I K := by
      rw [hL4_eq]
      exact Finset.mem_insert_self b₁ {b₂}
    have hb₂L4 : b₂ ∈ c4L4 G I K := by
      rw [hL4_eq]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b₂)
    obtain ⟨_, z₁, hz₁⟩ := mem_c4L4.mp hb₁L4
    obtain ⟨_, z₂, hz₂⟩ := mem_c4L4.mp hb₂L4
    have hL3 : 3 ≤ (I \ K).card := by
      have h := Finset.card_sdiff_add_card_eq_card hKI
      omega
    have hrem : 0 < (((I \ K).erase b₁).erase b₂).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hb12.symm, hb₂L⟩),
        Finset.card_erase_of_mem hb₁L]
      omega
    obtain ⟨b₃, hb₃er⟩ := Finset.card_pos.mp hrem
    have hb32 : b₃ ≠ b₂ := (Finset.mem_erase.mp hb₃er).1
    have hb31 : b₃ ≠ b₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hb₃er).2).1
    have hb₃L : b₃ ∈ I \ K := (Finset.mem_erase.mp (Finset.mem_erase.mp hb₃er).2).2
    have hb₃_notL4 : b₃ ∉ c4L4 G I K := fun h => by
      rw [hL4_eq, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h1 | h2
      · exact hb31 h1
      · exact hb32 h2
    obtain ⟨y₃, hy₃Bhi⟩ := hBhi_ne b₃ hb₃L
    have hy₃ : y₃ ∈ c4B3 G I K b₃ := by
      rcases mem_c4Bhi.mp hy₃Bhi with h4 | h3'
      · exact (hb₃_notL4 (mem_c4L4.mpr ⟨hb₃L, y₃, h4⟩)).elim
      · exact h3'
    have hy23 : G.Adj y₂ y₃ := case4_B3_adj_via_B4 ht5 hIind hKI hK3 hb₂L hb₃L hb₁L hb32.symm hb12.symm hb31 hy₂ hy₃ hz₁
    have hy13 : G.Adj y₁ y₃ := case4_B3_adj_via_B4 ht5 hIind hKI hK3 hb₁L hb₃L hb₂L hb31.symm hb12 hb32 hy₁ hy₃ hz₂
    by_contra hny12
    obtain ⟨hy1I, hb1M1, _, _⟩ := mem_c4B3.mp hy₁
    obtain ⟨hy2I, hb2M2, _, _⟩ := mem_c4B3.mp hy₂
    obtain ⟨hy3I, hb3M3, _, _⟩ := mem_c4B3.mp hy₃
    have hb1I : b₁ ∈ I := (Finset.mem_sdiff.mp hb₁L).1
    have hb1_notK : b₁ ∉ K := (Finset.mem_sdiff.mp hb₁L).2
    have hb2I : b₂ ∈ I := (Finset.mem_sdiff.mp hb₂L).1
    have hb2_notK : b₂ ∉ K := (Finset.mem_sdiff.mp hb₂L).2
    have hb3I : b₃ ∈ I := (Finset.mem_sdiff.mp hb₃L).1
    have hb3_notK : b₃ ∉ K := (Finset.mem_sdiff.mp hb₃L).2
    have hnot_B3 : ∀ {b y c : α}, y ∈ c4B3 G I K b → c ∈ I → c ≠ b → c ∉ K → ¬G.Adj y c := by
      intro b y c hy hcI hcb hcK hadj
      rcases Finset.mem_insert.mp ((mem_c4B3.mp hy).2.2.2 (mem_indepNbhd.mpr ⟨hcI, hadj⟩)) with h | h
      · exact hcb h
      · exact hcK h
    have hy12_ne : y₁ ≠ y₂ := fun h =>
      hnot_B3 hy₂ hb1I hb12 hb1_notK (h ▸ (mem_indepNbhd.mp hb1M1).2)
    exact no_subdividedClaw6_of_tree_le_five ht5
      (mem_indepNbhd.mp hb3M3).2 hy13.symm hy23.symm
      (mem_indepNbhd.mp hb1M1).2 (mem_indepNbhd.mp hb2M2).2
      hny12
      (fun h => hnot_B3 hy₁ hb3I hb31 hb3_notK h.symm)
      (fun h => hnot_B3 hy₂ hb3I hb32 hb3_notK h.symm)
      (hnot_B3 hy₃ hb1I hb31.symm hb1_notK)
      (hIind hb3I hb1I hb31)
      (hnot_B3 hy₂ hb1I hb12 hb1_notK)
      (hnot_B3 hy₃ hb2I hb32.symm hb2_notK)
      (hIind hb3I hb2I hb32)
      (hnot_B3 hy₁ hb2I hb12.symm hb2_notK)
      (hIind hb1I hb2I hb12)
      (fun h => hy1I (h ▸ hb3I)) (fun h => hy2I (h ▸ hb3I)) hy12_ne
      (fun h => hy3I (h ▸ hb1I)) hb31 (fun h => hy2I (h ▸ hb1I))
      (fun h => hy3I (h ▸ hb2I)) hb32 (fun h => hy1I (h ▸ hb2I)) hb12

/-- Build the `CoreBlocks` structure on `L = I \ K` in the 1-cluster setting. -/
private noncomputable def case4_oneCluster_coreBlocks {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (h3 : 3 ≤ vertexConnectivity G) (ht5 : largestInducedTreeSize G ≤ 5)
    {I K : Finset α} (hIind : G.IsIndepSet (I : Set α))
    (hImax : ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ I.card)
    (hI6 : 6 ≤ I.card) (hKI : K ⊆ I) (hK3 : K.card = 3)
    (hS4_core : ∀ z : α, z ∉ I → (indepNbhd G I z).card = 4 → K ⊆ indepNbhd G I z)
    (hL4_2 : 2 ≤ (c4L4 G I K).card)
    (hno_multiL : ∀ v : α, v ∉ I → (indepNbhd G I v ∩ (I \ K)).card ≤ 1)
    (hBhi_ne : ∀ b ∈ I \ K, (c4Bhi G I K b).Nonempty)
    (hcross4 : ∀ b₁ ∈ I \ K, ∀ b₂ ∈ I \ K, b₁ ≠ b₂ →
      ∀ z₁ ∈ c4B4 G I K b₁, ∀ z₂ ∈ c4B4 G I K b₂, G.Adj z₁ z₂) :
    CoreBlocks (β := α) G where
  L := I \ K
  hL3 := by
    have h := Finset.card_sdiff_add_card_eq_card hKI
    omega
  B := c4Bhi G I K
  C := fun b => insert b (c4S1 G I b)
  hBC_disj := (case4_vertex_partition ht5 hIind hImax hKI hK3 hS4_core hL4_2 hno_multiL).2.1
  hU_disj := (case4_vertex_partition ht5 hIind hImax hKI hK3 hS4_core hL4_2 hno_multiL).2.2.1
  hC_ne := fun b _ => ⟨b, Finset.mem_insert_self b _⟩
  hC_clq := fun b hbL => c4S1_insert_clique hIind hImax (Finset.mem_sdiff.mp hbL).1
  hC_join := fun b hbL u hu y hy => by
    rcases Finset.mem_insert.mp hu with rfl | huS1
    · exact (mem_indepNbhd.mp (c4Bhi_props hy).2.1).2.symm
    · exact case4_s1_adj_Bhi_same ht5 hIind hKI hK3 hL4_2 hbL huS1 hy
  hB_card3 := fun b hbL =>
    case4_Bhi_card_ge3 h3 ht5 hIind hImax hI6 hKI hK3 hS4_core hL4_2 hno_multiL hBhi_ne hbL
  hB_alpha3 := fun b hbL J hJB hJind => by
    obtain ⟨b', hb'L4, hb'ne⟩ := Finset.exists_mem_ne (by omega : 1 < (c4L4 G I K).card) b
    obtain ⟨hb'L, z', hz'B4⟩ := mem_c4L4.mp hb'L4
    have hb'I : b' ∈ I := (Finset.mem_sdiff.mp hb'L).1
    have hb'_notK : b' ∉ K := (Finset.mem_sdiff.mp hb'L).2
    have hz'b' : G.Adj z' b' := (mem_indepNbhd.mp ((mem_c4B4.mp hz'B4).2 ▸ Finset.mem_insert_self b' K)).2
    have hz'J : ∀ y ∈ J, G.Adj z' y := fun y hy => by
      rcases mem_c4Bhi.mp (hJB hy) with h4 | h3'
      · exact hcross4 b' hb'L b hbL hb'ne z' hz'B4 y h4
      · exact c4B4_adj_B3_other ht5 hIind hK3 hb'L hbL hb'ne hz'B4 h3'
    have hnb'_J : ∀ y ∈ J, ¬G.Adj y b' := fun y hy hadj => by
      rcases Finset.mem_insert.mp ((c4Bhi_props (hJB hy)).2.2 (mem_indepNbhd.mpr ⟨hb'I, hadj⟩)) with h | h
      · exact hb'ne h
      · exact hb'_notK h
    have hb'_notJ : b' ∉ J := fun h => (c4Bhi_props (hJB h)).1 hb'I
    have hind : G.IsIndepSet ((insert b' J : Finset α) : Set α) := by
      intro u hu v hv huv hadj
      simp only [Finset.mem_coe, Finset.mem_insert] at hu hv
      rcases hu with rfl | huJ <;> rcases hv with rfl | hvJ
      · exact huv rfl
      · exact hnb'_J v hvJ hadj.symm
      · exact hnb'_J u huJ hadj
      · exact hJind huJ hvJ huv hadj
    have hadj_all : ∀ x ∈ insert b' J, G.Adj z' x := fun x hx => by
      rcases Finset.mem_insert.mp hx with rfl | hxJ
      · exact hz'b'
      · exact hz'J x hxJ
    have hstar := card_add_one_le_largestInducedTreeSize_of_star z' (insert b' J) hadj_all hind
    rw [Finset.card_insert_of_notMem hb'_notJ] at hstar
    omega
  hB_cross := fun b₁ hb₁L b₂ hb₂L hb12 y₁ hy₁ y₂ hy₂ => by
    rcases mem_c4Bhi.mp hy₁ with h14 | h13 <;> rcases mem_c4Bhi.mp hy₂ with h24 | h23
    · exact hcross4 b₁ hb₁L b₂ hb₂L hb12 y₁ h14 y₂ h24
    · exact c4B4_adj_B3_other ht5 hIind hK3 hb₁L hb₂L hb12 h14 h23
    · exact (c4B4_adj_B3_other ht5 hIind hK3 hb₂L hb₁L hb12.symm h24 h13).symm
    · exact case4_oneCluster_B3_adj_B3 ht5 hIind hI6 hKI hK3 hL4_2 hBhi_ne hb₁L hb₂L hb12 h13 h23

/-- For any `z ∈ B₄(b)`, every independent set `J ⊆ S_K` missing `z` has size `≤ 2`. -/
private lemma case4_alpha_SK_miss_B4 {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I K : Finset α} (hIind : G.IsIndepSet (I : Set α))
    (hImax : ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ I.card)
    (hKI : K ⊆ I)
    {b z : α} (hbL : b ∈ I \ K) (hz : z ∈ c4B4 G I K b)
    {J : Finset α} (hJSK : J ⊆ c4SK G I K) (hJind : G.IsIndepSet (J : Set α))
    (hJmiss : ∀ q ∈ J, ¬G.Adj q z) :
    J.card ≤ 2 := by
  obtain ⟨_, hMz⟩ := mem_c4B4.mp hz
  have hbI : b ∈ I := (Finset.mem_sdiff.mp hbL).1
  have hb_notK : b ∉ K := (Finset.mem_sdiff.mp hbL).2
  have hzb : G.Adj z b := (mem_indepNbhd.mp (hMz ▸ Finset.mem_insert_self b K)).2
  have hnq_b : ∀ q ∈ J, ¬G.Adj q b := fun q hq hadj =>
    hb_notK ((mem_c4SK.mp (hJSK hq)).2 (mem_indepNbhd.mpr ⟨hbI, hadj⟩))
  -- Linear ordering of `indepNbhd G I q` on `J`:
  have hlin : ∀ q₁ ∈ J, ∀ q₂ ∈ J, q₁ ≠ q₂ →
      indepNbhd G I q₁ ⊆ indepNbhd G I q₂ ∨ indepNbhd G I q₂ ⊆ indepNbhd G I q₁ := by
    intro q₁ hq1 q₂ hq2 hq12
    by_contra hnot
    obtain ⟨hnot1, hnot2⟩ := not_or.mp hnot
    obtain ⟨a₁, ha1_1, ha1_not2⟩ := Finset.not_subset.mp hnot1
    obtain ⟨a₂, ha2_2, ha2_not1⟩ := Finset.not_subset.mp hnot2
    have ha1K : a₁ ∈ K := (mem_c4SK.mp (hJSK hq1)).2 ha1_1
    have ha2K : a₂ ∈ K := (mem_c4SK.mp (hJSK hq2)).2 ha2_2
    have ha1I : a₁ ∈ I := hKI ha1K
    have ha2I : a₂ ∈ I := hKI ha2K
    have ha12 : a₁ ≠ a₂ := fun h => ha1_not2 (h ▸ ha2_2)
    have hq1I : q₁ ∉ I := (mem_c4SK.mp (hJSK hq1)).1
    have hq2I : q₂ ∉ I := (mem_c4SK.mp (hJSK hq2)).1
    have hza1 : G.Adj z a₁ := (mem_indepNbhd.mp (hMz ▸ Finset.mem_insert_of_mem ha1K)).2
    have hza2 : G.Adj z a₂ := (mem_indepNbhd.mp (hMz ▸ Finset.mem_insert_of_mem ha2K)).2
    have hq1z_ne : z ≠ q₁ := fun h => hnq_b q₁ hq1 (h ▸ hzb)
    have hq2z_ne : z ≠ q₂ := fun h => hnq_b q₂ hq2 (h ▸ hzb)
    exact no_subdividedClaw6_of_tree_le_five ht5
      hzb hza1 hza2 (mem_indepNbhd.mp ha1_1).2.symm (mem_indepNbhd.mp ha2_2).2.symm
      (hIind ha1I ha2I ha12)
      (hIind hbI ha1I (fun h => hb_notK (h ▸ ha1K)))
      (hIind hbI ha2I (fun h => hb_notK (h ▸ ha2K)))
      (fun h => hJmiss q₁ hq1 h.symm)
      (fun h => hnq_b q₁ hq1 h.symm)
      (fun h => ha2_not1 (mem_indepNbhd.mpr ⟨ha2I, h.symm⟩))
      (fun h => hJmiss q₂ hq2 h.symm)
      (fun h => hnq_b q₂ hq2 h.symm)
      (fun h => ha1_not2 (mem_indepNbhd.mpr ⟨ha1I, h.symm⟩))
      (hJind hq1 hq2 hq12)
      (fun h => hb_notK (h ▸ ha1K)) (fun h => hb_notK (h ▸ ha2K)) ha12
      hq1z_ne (fun h => hq1I (h ▸ hbI)) (fun h => hq1I (h ▸ ha2I))
      hq2z_ne (fun h => hq2I (h ▸ hbI)) (fun h => hq2I (h ▸ ha1I)) hq12
  by_contra hgt
  obtain ⟨q₁, hq1J, q₂, hq2J, hq12⟩ := Finset.one_lt_card.mp (by omega : 1 < J.card)
  have hrem : 0 < ((J.erase q₁).erase q₂).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hq12.symm, hq2J⟩),
      Finset.card_erase_of_mem hq1J]
    omega
  obtain ⟨q₃, hq3er⟩ := Finset.card_pos.mp hrem
  have hq32 : q₃ ≠ q₂ := (Finset.mem_erase.mp hq3er).1
  have hq31 : q₃ ≠ q₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hq3er).2).1
  have hq3J : q₃ ∈ J := (Finset.mem_erase.mp (Finset.mem_erase.mp hq3er).2).2
  have hex_min : ∃ q₀ ∈ J,
      indepNbhd G I q₀ ⊆ indepNbhd G I q₁ ∧
      indepNbhd G I q₀ ⊆ indepNbhd G I q₂ ∧
      indepNbhd G I q₀ ⊆ indepNbhd G I q₃ := by
    rcases hlin q₁ hq1J q₂ hq2J hq12 with h12 | h21
    · rcases hlin q₁ hq1J q₃ hq3J hq31.symm with h13 | h31
      · exact ⟨q₁, hq1J, Finset.Subset.refl _, h12, h13⟩
      · exact ⟨q₃, hq3J, h31, h31.trans h12, Finset.Subset.refl _⟩
    · rcases hlin q₂ hq2J q₃ hq3J hq32.symm with h23 | h32
      · exact ⟨q₂, hq2J, h21, Finset.Subset.refl _, h23⟩
      · exact ⟨q₃, hq3J, h32.trans h21, h32, Finset.Subset.refl _⟩
  obtain ⟨q₀, hq0J, hsub1, hsub2, hsub3⟩ := hex_min
  have hq0I : q₀ ∉ I := (mem_c4SK.mp (hJSK hq0J)).1
  have h1 : 1 ≤ (indepNbhd G I q₀).card := (indepNbhd_card_bounds ht5 hIind hImax hq0I).1
  obtain ⟨a₀, ha0_0⟩ := Finset.card_pos.mp (by omega : 0 < (indepNbhd G I q₀).card)
  have ha0K : a₀ ∈ K := (mem_c4SK.mp (hJSK hq0J)).2 ha0_0
  have ha0I : a₀ ∈ I := hKI ha0K
  have ha0z : G.Adj a₀ z := (mem_indepNbhd.mp (hMz ▸ Finset.mem_insert_of_mem ha0K)).2.symm
  have hqz_ne : ∀ q ∈ J, q ≠ z := fun q hq h => hnq_b q hq (h ▸ hzb)
  exact no_star4_pendant_of_tree_le_five ht5
    (mem_indepNbhd.mp (hsub1 ha0_0)).2.symm
    (mem_indepNbhd.mp (hsub2 ha0_0)).2.symm
    (mem_indepNbhd.mp (hsub3 ha0_0)).2.symm
    ha0z hzb
    (hJind hq1J hq2J hq12) (hJind hq1J hq3J hq31.symm) (hJmiss q₁ hq1J)
    (hJind hq2J hq3J hq32.symm) (hJmiss q₂ hq2J) (hJmiss q₃ hq3J)
    (hIind ha0I hbI (fun h => hb_notK (h ▸ ha0K)))
    (hnq_b q₁ hq1J) (hnq_b q₂ hq2J) (hnq_b q₃ hq3J)
    hq12 hq31.symm (hqz_ne q₁ hq1J) hq32.symm (hqz_ne q₂ hq2J) (hqz_ne q₃ hq3J)
    (fun h => hb_notK (h ▸ ha0K))
    (fun h => (mem_c4SK.mp (hJSK hq1J)).1 (h ▸ hbI))
    (fun h => (mem_c4SK.mp (hJSK hq2J)).1 (h ▸ hbI))
    (fun h => (mem_c4SK.mp (hJSK hq3J)).1 (h ▸ hbI))

/-- Predicate for a valid good-endpoint path cover of `VH = K ∪ S_K` (all endpoints see `B^{hi}`). -/
private def Case4GoodCover {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (I K : Finset α) (Ps : List (List α)) : Prop :=
  Ps.flatten.Nodup ∧
  (∀ z, z ∈ Ps.flatten ↔ z ∈ K ∪ c4SK G I K) ∧
  (∀ P ∈ Ps, ∃ hP : P ≠ [], P.IsChain G.Adj ∧
    (∃ y ∈ (I \ K).biUnion (c4Bhi G I K), G.Adj (P.head hP) y) ∧
    (∃ y ∈ (I \ K).biUnion (c4Bhi G I K), G.Adj (P.getLast hP) y))

/-- Independence number of `H = G[K ∪ S_K]` is at most `3`. -/
private lemma case4_VH_alpha3 {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {I K : Finset α}
    (hIind : G.IsIndepSet (I : Set α))
    (hImax : ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ I.card)
    (hKI : K ⊆ I) (hK3 : K.card = 3)
    (J : Finset ↥((K ∪ c4SK G I K : Finset α) : Set α))
    (hJind : (G.induce ((K ∪ c4SK G I K : Finset α) : Set α)).IsIndepSet (J : Set _)) :
    J.card ≤ 3 := by
  let J' : Finset α := J.image Subtype.val
  have hJ'sub : J' ⊆ K ∪ c4SK G I K := fun a ha => by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
    exact x.2
  have hJ'disj : Disjoint J' (I \ K) := by
    rw [Finset.disjoint_left]
    intro a haJ haL
    have haI := (Finset.mem_sdiff.mp haL).1
    have ha_notK := (Finset.mem_sdiff.mp haL).2
    rcases Finset.mem_union.mp (hJ'sub haJ) with haK | haSK
    · exact ha_notK haK
    · exact (mem_c4SK.mp haSK).1 haI
  have hJ'ind : G.IsIndepSet ((J' ∪ (I \ K) : Finset α) : Set α) := by
    intro u hu v hv huv hadj
    have hno_JL : ∀ x ∈ J', ∀ b ∈ I \ K, ¬G.Adj x b := fun x hx b hb hadj' => by
      have hbI := (Finset.mem_sdiff.mp hb).1
      have hb_notK := (Finset.mem_sdiff.mp hb).2
      rcases Finset.mem_union.mp (hJ'sub hx) with hxK | hxSK
      · exact hIind (hKI hxK) hbI (fun h => hb_notK (h ▸ hxK)) hadj'
      · exact hb_notK ((mem_c4SK.mp hxSK).2 (mem_indepNbhd.mpr ⟨hbI, hadj'⟩))
    simp only [Finset.mem_coe, Finset.mem_union] at hu hv
    rcases hu with huJ | huL <;> rcases hv with hvJ | hvL
    · obtain ⟨x, hxJ, rfl⟩ := Finset.mem_image.mp huJ
      obtain ⟨y, hyJ, rfl⟩ := Finset.mem_image.mp hvJ
      exact hJind hxJ hyJ (fun h => huv (congrArg Subtype.val h)) hadj
    · exact hno_JL u huJ v hvL hadj
    · exact hno_JL v hvJ u huL hadj.symm
    · exact hIind (Finset.mem_sdiff.mp huL).1 (Finset.mem_sdiff.mp hvL).1 huv hadj
  have hle := hImax (J' ∪ (I \ K)) hJ'ind
  rw [Finset.card_union_of_disjoint hJ'disj] at hle
  have hcardJ' : J'.card = J.card := Finset.card_image_of_injective J Subtype.val_injective
  have hLcard := Finset.card_sdiff_add_card_eq_card hKI
  omega

/-- No `≤ 2`-vertex cut of `H = G[K ∪ S_K]` separates `Q₀` from `A_good = univ \ Q₀`. -/
private lemma case4_VH_noSep {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (h3 : 3 ≤ vertexConnectivity G) (ht5 : largestInducedTreeSize G ≤ 5)
    {I K : Finset α} (hIind : G.IsIndepSet (I : Set α))
    (hImax : ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ I.card)
    (hI6 : 6 ≤ I.card) (hKI : K ⊆ I) (hK3 : K.card = 3)
    (hS4_core : ∀ z : α, z ∉ I → (indepNbhd G I z).card = 4 → K ⊆ indepNbhd G I z)
    (hL4_2 : 2 ≤ (c4L4 G I K).card)
    (hno_multiL : ∀ v : α, v ∉ I → (indepNbhd G I v ∩ (I \ K)).card ≤ 1)
    {Q₀ : Finset ↥((K ∪ c4SK G I K : Finset α) : Set α)}
    (hQ₀_def : ∀ v : ↥((K ∪ c4SK G I K : Finset α) : Set α),
      v ∈ Q₀ ↔ v.1 ∈ c4SK G I K ∧ ∀ y ∈ (I \ K).biUnion (c4Bhi G I K), ¬G.Adj v.1 y)
    (X : Finset ↥((K ∪ c4SK G I K : Finset α) : Set α)) (hX2 : X.card ≤ 2)
    (q : ↥((K ∪ c4SK G I K : Finset α) : Set α)) (_hqQ : q ∈ Q₀) (hqX : q ∉ X) :
    ∃ a ∈ Finset.univ \ Q₀, ∃ haX : a ∉ X,
      ((G.induce ((K ∪ c4SK G I K : Finset α) : Set α)).induce ((X : Set _)ᶜ)).Reachable
        ⟨q, by simpa using hqX⟩ ⟨a, by simpa using haX⟩ := by
  have ⟨hpartG, _, _, hVHdisj⟩ :=
    case4_vertex_partition ht5 hIind hImax hKI hK3 hS4_core hL4_2 hno_multiL
  let VH : Finset α := K ∪ c4SK G I K
  let XG : Finset α := X.image Subtype.val
  have hXG_lt : XG.card < vertexConnectivity G := by
    rw [Finset.card_image_of_injective X Subtype.val_injective]
    omega
  have hconnG := connected_induce_compl_of_card_lt_vertexConnectivity (G := G) (S := XG) hXG_lt
  have hL3 : 3 ≤ (I \ K).card := by
    have h := Finset.card_sdiff_add_card_eq_card hKI
    omega
  obtain ⟨b0, hb0L⟩ := Finset.card_pos.mp (by omega : 0 < (I \ K).card)
  have hb0_notVH : b0 ∉ VH := fun hm =>
    Finset.disjoint_left.mp hVHdisj hm
      (Finset.mem_biUnion.mpr ⟨b0, hb0L, Finset.mem_union_right _ (Finset.mem_insert_self b0 _)⟩)
  have hb0_notXG : b0 ∉ XG := fun hm => by
    obtain ⟨x, _, hxb⟩ := Finset.mem_image.mp hm
    exact hb0_notVH (hxb ▸ x.2)
  have hq_notXG : q.1 ∉ XG := fun hm => by
    obtain ⟨x, hxX, hxq⟩ := Finset.mem_image.mp hm
    exact hqX (Subtype.ext hxq ▸ hxX)
  obtain ⟨p⟩ := hconnG ⟨q.1, by simpa using hq_notXG⟩ ⟨b0, by simpa using hb0_notXG⟩
  have hwalk : ∀ {x y : ↥((XG : Set α)ᶜ)} (w : (G.induce ((XG : Set α)ᶜ)).Walk x y)
      (hxVH : x.1 ∈ VH), y.1 ∉ VH →
      ∃ a ∈ Finset.univ \ Q₀, ∃ haX : a ∉ X,
        ((G.induce (VH : Set α)).induce ((X : Set ↥(VH : Set α))ᶜ)).Reachable
          ⟨⟨x.1, hxVH⟩, fun hxX => x.2 (Finset.mem_image.mpr ⟨_, hxX, rfl⟩)⟩
          ⟨a, by simpa using haX⟩ := by
    intro x y w
    induction w with
    | nil => intro hxVH hxnot; exact (hxnot hxVH).elim
    | @cons x₁ y₁ z₁ hxy _ ih =>
      intro hx₁VH hz₁not
      have hx₁_notX : (⟨x₁.1, hx₁VH⟩ : ↥(VH : Set α)) ∉ X :=
        fun hxX => x₁.2 (Finset.mem_image.mpr ⟨_, hxX, rfl⟩)
      by_cases hx₁A : (⟨x₁.1, hx₁VH⟩ : ↥(VH : Set α)) ∈ Finset.univ \ Q₀
      · exact ⟨⟨x₁.1, hx₁VH⟩, hx₁A, hx₁_notX, SimpleGraph.Reachable.refl _⟩
      · have hx₁Q : (⟨x₁.1, hx₁VH⟩ : ↥(VH : Set α)) ∈ Q₀ := by
          by_contra hnot
          exact hx₁A (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)
        obtain ⟨hx₁SK, hx₁missB⟩ := (hQ₀_def ⟨x₁.1, hx₁VH⟩).mp hx₁Q
        have hxyG : G.Adj x₁.1 y₁.1 := hxy
        have hy₁VH : y₁.1 ∈ VH := by
          rcases hpartG y₁.1 with hyK | hySK | ⟨c, hcL, hyU⟩
          · exact Finset.mem_union_left _ hyK
          · exact Finset.mem_union_right _ hySK
          · exfalso
            rcases Finset.mem_union.mp hyU with hyBhi | hyC
            · exact hx₁missB y₁.1 (Finset.mem_biUnion.mpr ⟨c, hcL, hyBhi⟩) hxyG
            · rcases Finset.mem_insert.mp hyC with h_eq | hyS1
              · have hcI := (Finset.mem_sdiff.mp hcL).1
                have hc_notK := (Finset.mem_sdiff.mp hcL).2
                exact hc_notK ((mem_c4SK.mp hx₁SK).2 (mem_indepNbhd.mpr ⟨hcI, by rw [← h_eq]; exact hxyG⟩))
              · exact case4_s1_no_SK ht5 hIind hImax hKI hK3 hL4_2 hcL hyS1 hx₁SK hxyG.symm
        obtain ⟨a, haA, haX, hr⟩ := ih hy₁VH hz₁not
        have hstep : ((G.induce (VH : Set α)).induce ((X : Set ↥(VH : Set α))ᶜ)).Adj
            ⟨⟨x₁.1, hx₁VH⟩, fun hxX => x₁.2 (Finset.mem_image.mpr ⟨_, hxX, rfl⟩)⟩
            ⟨⟨y₁.1, hy₁VH⟩, fun hyX => y₁.2 (Finset.mem_image.mpr ⟨_, hyX, rfl⟩)⟩ := hxyG
        exact ⟨a, haA, haX, hstep.reachable.trans hr⟩
  exact hwalk p q.2 hb0_notVH

/-- Existence of a MINIMUM-cardinality good-endpoint path cover `Ps` of `K ∪ S_K` with
`1 ≤ Ps.length ≤ 3`. -/
private lemma case4_min_goodEndpoint_cover {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (h3 : 3 ≤ vertexConnectivity G) (ht5 : largestInducedTreeSize G ≤ 5)
    {I K : Finset α} (hIind : G.IsIndepSet (I : Set α))
    (hImax : ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ I.card)
    (hI6 : 6 ≤ I.card) (hKI : K ⊆ I) (hK3 : K.card = 3)
    (hS4_core : ∀ z : α, z ∉ I → (indepNbhd G I z).card = 4 → K ⊆ indepNbhd G I z)
    (hL4_2 : 2 ≤ (c4L4 G I K).card)
    (hno_multiL : ∀ v : α, v ∉ I → (indepNbhd G I v ∩ (I \ K)).card ≤ 1) :
    ∃ Ps : List (List α),
      1 ≤ Ps.length ∧ Ps.length ≤ 3 ∧
      Case4GoodCover G I K Ps ∧
      (∀ Q : List (List α), Case4GoodCover G I K Q → Ps.length ≤ Q.length) := by
  classical
  let VH : Finset α := K ∪ c4SK G I K
  let Bhi_all : Finset α := (I \ K).biUnion (c4Bhi G I K)
  let H : SimpleGraph ↥(VH : Set α) := G.induce (VH : Set α)
  let Q₀ : Finset ↥(VH : Set α) := Finset.univ.filter (fun v => v.1 ∈ c4SK G I K ∧ ∀ y ∈ Bhi_all, ¬G.Adj v.1 y)
  let A_good : Finset ↥(VH : Set α) := Finset.univ \ Q₀
  have hpart_H : A_good ∪ Q₀ = Finset.univ := by
    rw [Finset.union_comm]
    exact Finset.union_sdiff_of_subset (Finset.subset_univ Q₀)
  have hQ₀_def : ∀ v : ↥(VH : Set α), v ∈ Q₀ ↔ v.1 ∈ c4SK G I K ∧ ∀ y ∈ Bhi_all, ¬G.Adj v.1 y := by
    intro v
    simp [Q₀]
  have hαH : ∀ J : Finset ↥(VH : Set α), H.IsIndepSet (J : Set ↥(VH : Set α)) → J.card ≤ 3 :=
    fun J hJind => case4_VH_alpha3 hIind hImax hKI hK3 J hJind
  have hαQ : ∀ J : Finset ↥(VH : Set α), J ⊆ Q₀ → H.IsIndepSet (J : Set ↥(VH : Set α)) → J.card ≤ min 2 3 := by
    intro J hJQ hJind
    obtain ⟨b0, hb0L4⟩ := Finset.card_pos.mp (by omega : 0 < (c4L4 G I K).card)
    obtain ⟨hb0L, z0, hz0B4⟩ := mem_c4L4.mp hb0L4
    let J' : Finset α := J.image Subtype.val
    have hJ'SK : J' ⊆ c4SK G I K := fun a ha => by
      obtain ⟨x, hxJ, rfl⟩ := Finset.mem_image.mp ha
      exact ((hQ₀_def x).mp (hJQ hxJ)).1
    have hJ'ind : G.IsIndepSet (J' : Set α) := by
      intro u hu v hv huv hadj
      obtain ⟨x, hxJ, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
      obtain ⟨y, hyJ, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
      exact hJind hxJ hyJ (fun h => huv (congrArg Subtype.val h)) hadj
    have hJ'miss : ∀ q ∈ J', ¬G.Adj q z0 := fun q hq => by
      obtain ⟨x, hxJ, rfl⟩ := Finset.mem_image.mp hq
      exact ((hQ₀_def x).mp (hJQ hxJ)).2 z0
        (Finset.mem_biUnion.mpr ⟨b0, hb0L, mem_c4Bhi.mpr (Or.inl hz0B4)⟩)
    have hle := case4_alpha_SK_miss_B4 ht5 hIind hImax hKI hb0L hz0B4 hJ'SK hJ'ind hJ'miss
    rw [Finset.card_image_of_injective J Subtype.val_injective] at hle
    omega
  have hnoSep := case4_VH_noSep G h3 ht5 hIind hImax hI6 hKI hK3 hS4_core hL4_2 hno_multiL hQ₀_def
  obtain ⟨PsSub, hPsLen, hPsNd, hPsCov, hPsPr⟩ :=
    goodEndpoint_pathCover H hpart_H (k := 3) le_rfl hαH hαQ hnoSep
  let Ps0 : List (List α) := PsSub.map (List.map Subtype.val)
  have hflat0 : Ps0.flatten = PsSub.flatten.map Subtype.val := by
    have haux : ∀ L : List (List ↥(VH : Set α)),
        (L.map (List.map Subtype.val)).flatten = L.flatten.map Subtype.val := by
      intro L
      induction L with
      | nil => rfl
      | cons a t ih => simp only [List.map_cons, List.flatten_cons, List.map_append, ih]
    exact haux PsSub
  have hgood0 : Case4GoodCover G I K Ps0 := by
    refine ⟨by rw [hflat0]; exact hPsNd.map Subtype.val_injective, fun z => ?_, fun P hP => ?_⟩
    · rw [hflat0]
      constructor
      · intro hm
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hm
        exact u.2
      · intro hzVH
        exact List.mem_map.mpr ⟨⟨z, hzVH⟩, hPsCov ⟨z, hzVH⟩, rfl⟩
    · obtain ⟨Psub, hPsub, rfl⟩ := List.mem_map.mp hP
      obtain ⟨hPsub_ne, hPsub_ch, hPsub_h, hPsub_l⟩ := hPsPr Psub hPsub
      have hPne : Psub.map Subtype.val ≠ [] := fun h => hPsub_ne (List.map_eq_nil_iff.mp h)
      have hPch : (Psub.map Subtype.val).IsChain G.Adj := by
        have haux : ∀ (M : List ↥(VH : Set α)), M.IsChain H.Adj → (M.map Subtype.val).IsChain G.Adj := by
          intro M
          induction M with
          | nil => intro _; exact List.isChain_nil
          | cons a t ih =>
            intro hM
            cases t with
            | nil => exact List.isChain_singleton _
            | cons b s =>
              have ⟨hab, hrest⟩ := List.isChain_cons_cons.mp hM
              exact List.isChain_cons_cons.mpr ⟨hab, ih hrest⟩
        exact haux Psub hPsub_ch
      have hgood_end : ∀ u : ↥(VH : Set α), u ∈ A_good → ∃ y ∈ Bhi_all, G.Adj u.1 y := by
        intro u huA
        have hu_notQ : u ∉ Q₀ := (Finset.mem_sdiff.mp huA).2
        rcases Finset.mem_union.mp u.2 with huK | huSK
        · obtain ⟨b0, hb0L4⟩ := Finset.card_pos.mp (by omega : 0 < (c4L4 G I K).card)
          obtain ⟨hb0L, z0, hz0B4⟩ := mem_c4L4.mp hb0L4
          exact ⟨z0, Finset.mem_biUnion.mpr ⟨b0, hb0L, mem_c4Bhi.mpr (Or.inl hz0B4)⟩,
            (mem_indepNbhd.mp ((mem_c4B4.mp hz0B4).2 ▸ Finset.mem_insert_of_mem huK)).2.symm⟩
        · by_contra hnone
          exact hu_notQ ((hQ₀_def u).mpr ⟨huSK, fun y hy hadj => hnone ⟨y, hy, hadj⟩⟩)
      refine ⟨hPne, hPch, ?_, ?_⟩
      · rw [List.head_map]
        exact hgood_end _ hPsub_h
      · rw [List.getLast_map]
        exact hgood_end _ hPsub_l
  have hEx : ∃ n, ∃ Ps : List (List α), Ps.length = n ∧ Case4GoodCover G I K Ps :=
    ⟨Ps0.length, Ps0, rfl, hgood0⟩
  obtain ⟨Ps, hPsLenEq, hPsGood⟩ := Nat.find_spec hEx
  have hPs_le3 : Ps.length ≤ 3 := by
    have hle : Nat.find hEx ≤ Ps0.length := Nat.find_min' hEx ⟨Ps0, rfl, hgood0⟩
    have h0 : Ps0.length ≤ 3 := by simpa [Ps0] using hPsLen
    omega
  have hPs_ge1 : 1 ≤ Ps.length := by
    by_contra h0
    have hnil : Ps = [] := List.eq_nil_of_length_eq_zero (by omega)
    obtain ⟨a, haK⟩ := Finset.card_pos.mp (by omega : 0 < K.card)
    have hm : a ∈ Ps.flatten := (hPsGood.2.1 a).mpr (Finset.mem_union_left _ haK)
    rw [hnil] at hm
    exact List.not_mem_nil hm
  refine ⟨Ps, hPs_ge1, hPs_le3, hPsGood, fun Q hQ => ?_⟩
  have hle : Nat.find hEx ≤ Q.length := Nat.find_min' hEx ⟨Q, rfl, hQ⟩
  omega

/-- **Fact 1 (No Common-See + Common-Miss Across Blocks)**: Two non-adjacent vertices `e₁ ≠ e₂ ∈ S_K`
cannot both see `y₁ ∈ B^{hi}(b₁)` and both miss `y₂ ∈ B^{hi}(b₂)` (`b₁ ≠ b₂`, `y₁ ~ y₂`). -/
private lemma case4_fact1 {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I K : Finset α} (hIind : G.IsIndepSet (I : Set α))
    {e₁ e₂ b₁ b₂ y₁ y₂ : α}
    (he₁ : e₁ ∈ c4SK G I K) (he₂ : e₂ ∈ c4SK G I K) (he12 : e₁ ≠ e₂) (hne12 : ¬G.Adj e₁ e₂)
    (hb₁L : b₁ ∈ I \ K) (hb₂L : b₂ ∈ I \ K) (hb12 : b₁ ≠ b₂)
    (hy₁ : y₁ ∈ c4Bhi G I K b₁) (hy₂ : y₂ ∈ c4Bhi G I K b₂) (hy12 : G.Adj y₁ y₂)
    (he1y1 : G.Adj e₁ y₁) (he2y1 : G.Adj e₂ y₁)
    (hne1y2 : ¬G.Adj e₁ y₂) (hne2y2 : ¬G.Adj e₂ y₂) : False := by
  obtain ⟨he1I, hMe1K⟩ := mem_c4SK.mp he₁
  obtain ⟨he2I, hMe2K⟩ := mem_c4SK.mp he₂
  obtain ⟨hy1I, hb1M1, hM1sub⟩ := c4Bhi_props hy₁
  obtain ⟨hy2I, hb2M2, hM2sub⟩ := c4Bhi_props hy₂
  have hb1I : b₁ ∈ I := (Finset.mem_sdiff.mp hb₁L).1
  have hb1_notK : b₁ ∉ K := (Finset.mem_sdiff.mp hb₁L).2
  have hb2I : b₂ ∈ I := (Finset.mem_sdiff.mp hb₂L).1
  have hb2_notK : b₂ ∉ K := (Finset.mem_sdiff.mp hb₂L).2
  have hne1_L : ∀ c ∈ I, c ∉ K → ¬G.Adj e₁ c := fun c hcI hcK hadj =>
    hcK (hMe1K (mem_indepNbhd.mpr ⟨hcI, hadj⟩))
  have hne2_L : ∀ c ∈ I, c ∉ K → ¬G.Adj e₂ c := fun c hcI hcK hadj =>
    hcK (hMe2K (mem_indepNbhd.mpr ⟨hcI, hadj⟩))
  have hny1_b2 : ¬G.Adj y₁ b₂ := fun hadj => by
    rcases Finset.mem_insert.mp (hM1sub (mem_indepNbhd.mpr ⟨hb2I, hadj⟩)) with h | h
    · exact hb12 h.symm
    · exact hb2_notK h
  have hny2_b1 : ¬G.Adj y₂ b₁ := fun hadj => by
    rcases Finset.mem_insert.mp (hM2sub (mem_indepNbhd.mpr ⟨hb1I, hadj⟩)) with h | h
    · exact hb12 h
    · exact hb1_notK h
  have hy2b2 : G.Adj y₂ b₂ := (mem_indepNbhd.mp hb2M2).2
  exact no_star4_pendant_of_tree_le_five ht5
    (mem_indepNbhd.mp hb1M1).2 he1y1.symm he2y1.symm hy12 hy2b2
    (fun h => hne1_L b₁ hb1I hb1_notK h.symm)
    (fun h => hne2_L b₁ hb1I hb1_notK h.symm)
    (fun h => hny2_b1 h.symm)
    hne12 hne1y2 hne2y2
    hny1_b2
    (hIind hb1I hb2I hb12)
    (hne1_L b₂ hb2I hb2_notK)
    (hne2_L b₂ hb2I hb2_notK)
    (fun h => he1I (h ▸ hb1I)) (fun h => he2I (h ▸ hb1I)) (fun h => hy2I (h ▸ hb1I))
    he12 (fun h => hne1_L b₂ hb2I hb2_notK (h ▸ hy2b2)) (fun h => hne2_L b₂ hb2I hb2_notK (h ▸ hy2b2))
    (fun h => hy1I (h ▸ hb2I)) hb12 (fun h => he1I (h ▸ hb2I)) (fun h => he2I (h ▸ hb2I))

/-- **Fact 2 (No Cross-See Across Blocks)**: Two non-adjacent vertices `e₁ ≠ e₂ ∈ S_K` cannot
satisfy `e₁ ~ y₁, e₁ ≁ y₂` and `e₂ ~ y₂, e₂ ≁ y₁` for `y₁ ∈ B^{hi}(b₁), y₂ ∈ B^{hi}(b₂)` (`b₁ ≠ b₂`, `y₁ ~ y₂`). -/
private lemma case4_fact2 {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I K : Finset α} (hIind : G.IsIndepSet (I : Set α))
    {e₁ e₂ b₁ b₂ y₁ y₂ : α}
    (he₁ : e₁ ∈ c4SK G I K) (he₂ : e₂ ∈ c4SK G I K) (he12 : e₁ ≠ e₂) (hne12 : ¬G.Adj e₁ e₂)
    (hb₁L : b₁ ∈ I \ K) (hb₂L : b₂ ∈ I \ K) (hb12 : b₁ ≠ b₂)
    (hy₁ : y₁ ∈ c4Bhi G I K b₁) (hy₂ : y₂ ∈ c4Bhi G I K b₂) (hy12 : G.Adj y₁ y₂)
    (he1y1 : G.Adj e₁ y₁) (hne1y2 : ¬G.Adj e₁ y₂)
    (he2y2 : G.Adj e₂ y₂) (hne2y1 : ¬G.Adj e₂ y₁) : False := by
  obtain ⟨he1I, hMe1K⟩ := mem_c4SK.mp he₁
  obtain ⟨he2I, hMe2K⟩ := mem_c4SK.mp he₂
  obtain ⟨hy1I, hb1M1, hM1sub⟩ := c4Bhi_props hy₁
  obtain ⟨hy2I, hb2M2, hM2sub⟩ := c4Bhi_props hy₂
  have hb1I : b₁ ∈ I := (Finset.mem_sdiff.mp hb₁L).1
  have hb1_notK : b₁ ∉ K := (Finset.mem_sdiff.mp hb₁L).2
  have hb2I : b₂ ∈ I := (Finset.mem_sdiff.mp hb₂L).1
  have hb2_notK : b₂ ∉ K := (Finset.mem_sdiff.mp hb₂L).2
  have hne1_L : ∀ c ∈ I, c ∉ K → ¬G.Adj e₁ c := fun c hcI hcK hadj =>
    hcK (hMe1K (mem_indepNbhd.mpr ⟨hcI, hadj⟩))
  have hne2_L : ∀ c ∈ I, c ∉ K → ¬G.Adj e₂ c := fun c hcI hcK hadj =>
    hcK (hMe2K (mem_indepNbhd.mpr ⟨hcI, hadj⟩))
  have hny1_b2 : ¬G.Adj y₁ b₂ := fun hadj => by
    rcases Finset.mem_insert.mp (hM1sub (mem_indepNbhd.mpr ⟨hb2I, hadj⟩)) with h | h
    · exact hb12 h.symm
    · exact hb2_notK h
  have hny2_b1 : ¬G.Adj y₂ b₁ := fun hadj => by
    rcases Finset.mem_insert.mp (hM2sub (mem_indepNbhd.mpr ⟨hb1I, hadj⟩)) with h | h
    · exact hb12 h
    · exact hb1_notK h
  have hy1b1 : G.Adj y₁ b₁ := (mem_indepNbhd.mp hb1M1).2
  have hy2b2 : G.Adj y₂ b₂ := (mem_indepNbhd.mp hb2M2).2
  exact no_doubleStar6_of_tree_le_five ht5 hy12
    he1y1.symm hy1b1 he2y2.symm hy2b2
    (fun h => hne1y2 h.symm) hny2_b1 (fun h => hne2y1 h.symm) hny1_b2
    (hne1_L b₁ hb1I hb1_notK) (hne2_L b₂ hb2I hb2_notK)
    hne12 (hne1_L b₂ hb2I hb2_notK) (fun h => hne2_L b₁ hb1I hb1_notK h.symm) (hIind hb1I hb2I hb12)
    (fun h => he1I (h ▸ hb1I)) (fun h => he2I (h ▸ hb2I))
    he12 (fun h => he1I (h ▸ hb2I)) (fun h => he2I (h ▸ hb1I)) hb12
    (fun h => hne1_L b₂ hb2I hb2_notK (h ▸ hy2b2)) (fun h => hy2I (h ▸ hb1I))
    (fun h => hne2_L b₁ hb1I hb1_notK (h ▸ hy1b1)) (fun h => hy1I (h ▸ hb2I))

/-- **Fact 3 (Part A / Corollary (b))**: If `b₁ ∈ L₃` (`B₄(b₁) = ∅`), `y ∈ B₃(b₁)` misses
`a_miss ∈ K`, and `e ∈ S_K` misses `y` while seeing some `w ∈ B^{hi}(b_w)` with `b_w ≠ b₁`,
then `a_miss ∈ M(e)` (so `G.Adj e a_miss`). -/
private lemma case4_fact3_amiss {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I K : Finset α} (hIind : G.IsIndepSet (I : Set α))
    (hKI : K ⊆ I) (hK3 : K.card = 3) (hL4_2 : 2 ≤ (c4L4 G I K).card)
    {b₁ y a_miss e b_w w : α}
    (hb₁L : b₁ ∈ I \ K) (hB4_emp : c4B4 G I K b₁ = ∅)
    (hy : y ∈ c4B3 G I K b₁) (haK : a_miss ∈ K) (ha_notMy : a_miss ∉ indepNbhd G I y)
    (he : e ∈ c4SK G I K) (hney : ¬G.Adj e y)
    (hbwL : b_w ∈ I \ K) (hbw1 : b_w ≠ b₁) (hw : w ∈ c4Bhi G I K b_w) (hew : G.Adj e w) :
    a_miss ∈ indepNbhd G I e := by
  by_contra ha_notMe
  obtain ⟨heI, hMeK⟩ := mem_c4SK.mp he
  obtain ⟨hyI, hb1My, _, hMysub⟩ := mem_c4B3.mp hy
  have haI : a_miss ∈ I := hKI haK
  have hb1I : b₁ ∈ I := (Finset.mem_sdiff.mp hb₁L).1
  have hb1_notK : b₁ ∉ K := (Finset.mem_sdiff.mp hb₁L).2
  have hne_L : ∀ c ∈ I, c ∉ K → ¬G.Adj e c := fun c hcI hcK hadj =>
    hcK (hMeK (mem_indepNbhd.mpr ⟨hcI, hadj⟩))
  have hne_a : ¬G.Adj e a_miss := fun h => ha_notMe (mem_indepNbhd.mpr ⟨haI, h⟩)
  have hny_a : ¬G.Adj y a_miss := fun h => ha_notMy (mem_indepNbhd.mpr ⟨haI, h⟩)
  have hyb1 : G.Adj y b₁ := (mem_indepNbhd.mp hb1My).2
  by_cases hex4 : ∃ b' ∈ c4L4 G I K, ∃ z' ∈ c4B4 G I K b', G.Adj e z'
  · obtain ⟨b', hb'L4, z', hz'B4, hez'⟩ := hex4
    have hb'L : b' ∈ I \ K := (mem_c4L4.mp hb'L4).1
    have hb'I : b' ∈ I := (Finset.mem_sdiff.mp hb'L).1
    have hb'_notK : b' ∉ K := (Finset.mem_sdiff.mp hb'L).2
    have hb'1 : b' ≠ b₁ := fun h => by
      have hm : z' ∈ c4B4 G I K b₁ := h ▸ hz'B4
      rw [hB4_emp] at hm
      exact Finset.notMem_empty z' hm
    obtain ⟨hz'I, hMz'⟩ := mem_c4B4.mp hz'B4
    have hz'y : G.Adj z' y := c4B4_adj_B3_other ht5 hIind hK3 hb'L hb₁L hb'1 hz'B4 hy
    have hz'a : G.Adj z' a_miss := (mem_indepNbhd.mp (hMz' ▸ Finset.mem_insert_of_mem haK)).2
    have hz'b' : G.Adj z' b' := (mem_indepNbhd.mp (hMz' ▸ Finset.mem_insert_self b' K)).2
    have hny_b' : ¬G.Adj y b' := fun hadj => by
      rcases Finset.mem_insert.mp (hMysub (mem_indepNbhd.mpr ⟨hb'I, hadj⟩)) with h | h
      · exact hb'1 h
      · exact hb'_notK h
    have hnz'_b1 : ¬G.Adj z' b₁ := fun hadj => by
      have hm : b₁ ∈ indepNbhd G I z' := mem_indepNbhd.mpr ⟨hb1I, hadj⟩
      rw [hMz', Finset.mem_insert] at hm
      rcases hm with h | h
      · exact hb'1 h.symm
      · exact hb1_notK h
    exact no_star4_pendant_of_tree_le_five ht5
      hz'a hz'b' hez'.symm hz'y hyb1
      (hIind haI hb'I (fun h => hb'_notK (h ▸ haK)))
      (fun h => hne_a h.symm)
      (fun h => hny_a h.symm)
      (fun h => hne_L b' hb'I hb'_notK h.symm)
      (fun h => hny_b' h.symm)
      hney
      hnz'_b1
      (hIind haI hb1I (fun h => hb1_notK (h ▸ haK)))
      (hIind hb'I hb1I hb'1)
      (hne_L b₁ hb1I hb1_notK)
      (fun h => hb'_notK (h ▸ haK)) (fun h => heI (h ▸ haI)) (fun h => hyI (h ▸ haI))
      (fun h => heI (h ▸ hb'I)) (fun h => hyI (h ▸ hb'I))
      (fun h => hne_L b₁ hb1I hb1_notK (h ▸ hyb1))
      (fun h => hz'I (h ▸ hb1I)) (fun h => hb1_notK (h ▸ haK)) hb'1 (fun h => heI (h ▸ hb1I))
  · -- `e` misses ALL of `S₄`, so `w ∈ c4B3 G I K b_w`!
    have hwB3 : w ∈ c4B3 G I K b_w := by
      rcases mem_c4Bhi.mp hw with h4 | h3'
      · exact (hex4 ⟨b_w, mem_c4L4.mpr ⟨hbwL, w, h4⟩, w, h4, hew⟩).elim
      · exact h3'
    obtain ⟨hwI, hbwMw, _, hMwsub⟩ := mem_c4B3.mp hwB3
    have hsameK : indepNbhd G I w ∩ K = indepNbhd G I y ∩ K :=
      c4B3_same_K_of_ne ht5 hIind hK3 hbwL hb₁L hbw1 hwB3 hy
    have ha_notMw : a_miss ∉ indepNbhd G I w := fun hm =>
      ha_notMy (Finset.mem_inter.mp (hsameK ▸ Finset.mem_inter.mpr ⟨hm, haK⟩)).1
    obtain ⟨b', hb'L4, hb'ne⟩ := Finset.exists_mem_ne (by omega : 1 < (c4L4 G I K).card) b_w
    obtain ⟨hb'L, z', hz'B4⟩ := mem_c4L4.mp hb'L4
    obtain ⟨hz'I, hMz'⟩ := mem_c4B4.mp hz'B4
    have hnez' : ¬G.Adj e z' := fun h => hex4 ⟨b', hb'L4, z', hz'B4, h⟩
    have hz'w : G.Adj z' w := c4B4_adj_B3_other ht5 hIind hK3 hb'L hbwL hb'ne hz'B4 hwB3
    have hbwI : b_w ∈ I := (Finset.mem_sdiff.mp hbwL).1
    have hbw_notK : b_w ∉ K := (Finset.mem_sdiff.mp hbwL).2
    have hb'I : b' ∈ I := (Finset.mem_sdiff.mp hb'L).1
    have hb'_notK : b' ∉ K := (Finset.mem_sdiff.mp hb'L).2
    have hz'a : G.Adj z' a_miss := (mem_indepNbhd.mp (hMz' ▸ Finset.mem_insert_of_mem haK)).2
    have hz'b' : G.Adj z' b' := (mem_indepNbhd.mp (hMz' ▸ Finset.mem_insert_self b' K)).2
    have hwbw : G.Adj w b_w := (mem_indepNbhd.mp hbwMw).2
    have hnw_b' : ¬G.Adj w b' := fun hadj => by
      rcases Finset.mem_insert.mp (hMwsub (mem_indepNbhd.mpr ⟨hb'I, hadj⟩)) with h | h
      · exact hb'ne h
      · exact hb'_notK h
    have hnz'_bw : ¬G.Adj z' b_w := fun hadj => by
      have hm : b_w ∈ indepNbhd G I z' := mem_indepNbhd.mpr ⟨hbwI, hadj⟩
      rw [hMz', Finset.mem_insert] at hm
      rcases hm with h | h
      · exact hb'ne h.symm
      · exact hbw_notK h
    exact no_doubleStar6_of_tree_le_five ht5 hz'w
      hz'a hz'b' hwbw hew.symm
      (fun h => ha_notMw (mem_indepNbhd.mpr ⟨haI, h⟩)) hnw_b'
      hnz'_bw (fun h => hnez' h.symm)
      (hIind haI hb'I (fun h => hb'_notK (h ▸ haK)))
      (fun h => hne_L b_w hbwI hbw_notK h.symm)
      (hIind haI hbwI (fun h => hbw_notK (h ▸ haK)))
      (fun h => hne_a h.symm)
      (hIind hb'I hbwI hb'ne)
      (fun h => hne_L b' hb'I hb'_notK h.symm)
      (fun h => hb'_notK (h ▸ haK)) (fun h => heI (h ▸ hbwI))
      (fun h => hbw_notK (h ▸ haK)) (fun h => heI (h ▸ haI))
      hb'ne (fun h => heI (h ▸ hb'I))
      (fun h => hwI (h ▸ haI)) (fun h => hwI (h ▸ hb'I))
      (fun h => hz'I (h ▸ hbwI)) (fun h => hne_L b' hb'I hb'_notK (h ▸ hz'b'))

/-- **Fact 3 (Part B / No `L₃` + `S₄` Double-Miss)**: If `b₁ ∈ L₃` (`B₄(b₁) = ∅`), `y ∈ B₃(b₁)`,
`e ∈ S_K` misses `y` while seeing some `w ∈ B^{hi}(b_w)` (`b_w ≠ b₁`), then `e` sees EVERY
`z ∈ B₄(b₂)` (`b₂ ∈ L`). -/
private lemma case4_fact3_no_doubleMiss {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I K : Finset α} (hIind : G.IsIndepSet (I : Set α))
    (hKI : K ⊆ I) (hK3 : K.card = 3) (hL4_2 : 2 ≤ (c4L4 G I K).card)
    {b₁ y e b_w w b₂ z : α}
    (hb₁L : b₁ ∈ I \ K) (hB4_emp : c4B4 G I K b₁ = ∅) (hy : y ∈ c4B3 G I K b₁)
    (he : e ∈ c4SK G I K) (hney : ¬G.Adj e y)
    (hbwL : b_w ∈ I \ K) (hbw1 : b_w ≠ b₁) (hw : w ∈ c4Bhi G I K b_w) (hew : G.Adj e w)
    (hb₂L : b₂ ∈ I \ K) (hz : z ∈ c4B4 G I K b₂) :
    G.Adj e z := by
  by_contra hnez
  obtain ⟨_, a_miss, haK, ha_notMy, _⟩ := c4B3_miss_K hK3 hb₁L hy
  have haMe : a_miss ∈ indepNbhd G I e :=
    case4_fact3_amiss ht5 hIind hKI hK3 hL4_2 hb₁L hB4_emp hy haK ha_notMy he hney hbwL hbw1 hw hew
  obtain ⟨heI, hMeK⟩ := mem_c4SK.mp he
  obtain ⟨hyI, hb1My, _, hMysub⟩ := mem_c4B3.mp hy
  obtain ⟨hzI, hMz⟩ := mem_c4B4.mp hz
  have hb1I : b₁ ∈ I := (Finset.mem_sdiff.mp hb₁L).1
  have hb1_notK : b₁ ∉ K := (Finset.mem_sdiff.mp hb₁L).2
  have hb2I : b₂ ∈ I := (Finset.mem_sdiff.mp hb₂L).1
  have hb2_notK : b₂ ∉ K := (Finset.mem_sdiff.mp hb₂L).2
  have haI : a_miss ∈ I := hKI haK
  have hb21 : b₂ ≠ b₁ := fun h => by
    have hm : z ∈ c4B4 G I K b₁ := h ▸ hz
    rw [hB4_emp] at hm
    exact Finset.notMem_empty z hm
  have hez_ne : e ≠ z := fun h => hb2_notK (hMeK (by rw [h, hMz]; exact Finset.mem_insert_self b₂ K))
  have hzy : G.Adj z y := c4B4_adj_B3_other ht5 hIind hK3 hb₂L hb₁L hb21 hz hy
  have hzb2 : G.Adj z b₂ := (mem_indepNbhd.mp (hMz ▸ Finset.mem_insert_self b₂ K)).2
  have hza : G.Adj z a_miss := (mem_indepNbhd.mp (hMz ▸ Finset.mem_insert_of_mem haK)).2
  have hyb1 : G.Adj y b₁ := (mem_indepNbhd.mp hb1My).2
  have hae : G.Adj a_miss e := (mem_indepNbhd.mp haMe).2.symm
  have hne_L : ∀ c ∈ I, c ∉ K → ¬G.Adj e c := fun c hcI hcK hadj =>
    hcK (hMeK (mem_indepNbhd.mpr ⟨hcI, hadj⟩))
  have hny_b2 : ¬G.Adj y b₂ := fun hadj => by
    rcases Finset.mem_insert.mp (hMysub (mem_indepNbhd.mpr ⟨hb2I, hadj⟩)) with h | h
    · exact hb21 h
    · exact hb2_notK h
  have hnz_b1 : ¬G.Adj z b₁ := fun hadj => by
    have hm : b₁ ∈ indepNbhd G I z := mem_indepNbhd.mpr ⟨hb1I, hadj⟩
    rw [hMz, Finset.mem_insert] at hm
    rcases hm with h | h
    · exact hb21 h.symm
    · exact hb1_notK h
  exact no_subdividedClaw6_of_tree_le_five ht5 hzb2 hzy hza hyb1 hae
    (fun h => ha_notMy (mem_indepNbhd.mpr ⟨haI, h⟩))
    (fun h => hny_b2 h.symm)
    (hIind hb2I haI (fun h => hb2_notK (h ▸ haK)))
    hnz_b1
    (hIind hb2I hb1I hb21)
    (hIind haI hb1I (fun h => hb1_notK (h ▸ haK)))
    (fun h => hnez h.symm)
    (fun h => hne_L b₂ hb2I hb2_notK h.symm)
    (fun h => hney h.symm)
    (fun h => hne_L b₁ hb1I hb1_notK h.symm)
    (fun h => hyI (h ▸ hb2I)) (fun h => hb2_notK (h ▸ haK)) (fun h => hyI (h ▸ haI))
    (fun h => hzI (h ▸ hb1I)) hb21 (fun h => hb1_notK (h ▸ haK))
    hez_ne.symm (fun h => heI (h ▸ hb2I)) (fun h => hne_L b₁ hb1I hb1_notK (h ▸ hyb1)) (fun h => heI (h ▸ hb1I))

/-- **Corollary (c)**: If `e ∈ S_K` misses ALL of `S₄` and sees `y ∈ B₃(b)` missing `a_miss ∈ K`,
then `a_miss ∈ M(e)` (so `G.Adj e a_miss`). -/
private lemma case4_cor_c {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I K : Finset α} (hIind : G.IsIndepSet (I : Set α))
    (hKI : K ⊆ I) (hK3 : K.card = 3) (hL4_2 : 2 ≤ (c4L4 G I K).card)
    {b y a_miss e : α}
    (hbL : b ∈ I \ K) (hy : y ∈ c4B3 G I K b) (haK : a_miss ∈ K) (ha_notMy : a_miss ∉ indepNbhd G I y)
    (he : e ∈ c4SK G I K) (hey : G.Adj e y)
    (hmiss4 : ∀ b' ∈ I \ K, ∀ z' ∈ c4B4 G I K b', ¬G.Adj e z') :
    a_miss ∈ indepNbhd G I e := by
  by_contra ha_notMe
  obtain ⟨heI, hMeK⟩ := mem_c4SK.mp he
  obtain ⟨hyI, hbMy, _, hMysub⟩ := mem_c4B3.mp hy
  obtain ⟨b', hb'L4, hb'ne⟩ := Finset.exists_mem_ne (by omega : 1 < (c4L4 G I K).card) b
  obtain ⟨hb'L, z', hz'B4⟩ := mem_c4L4.mp hb'L4
  obtain ⟨hz'I, hMz'⟩ := mem_c4B4.mp hz'B4
  have haI : a_miss ∈ I := hKI haK
  have hbI : b ∈ I := (Finset.mem_sdiff.mp hbL).1
  have hb_notK : b ∉ K := (Finset.mem_sdiff.mp hbL).2
  have hb'I : b' ∈ I := (Finset.mem_sdiff.mp hb'L).1
  have hb'_notK : b' ∉ K := (Finset.mem_sdiff.mp hb'L).2
  have hnez' : ¬G.Adj e z' := hmiss4 b' hb'L z' hz'B4
  have hz'y : G.Adj z' y := c4B4_adj_B3_other ht5 hIind hK3 hb'L hbL hb'ne hz'B4 hy
  have hz'a : G.Adj z' a_miss := (mem_indepNbhd.mp (hMz' ▸ Finset.mem_insert_of_mem haK)).2
  have hz'b' : G.Adj z' b' := (mem_indepNbhd.mp (hMz' ▸ Finset.mem_insert_self b' K)).2
  have hyb : G.Adj y b := (mem_indepNbhd.mp hbMy).2
  have hne_L : ∀ c ∈ I, c ∉ K → ¬G.Adj e c := fun c hcI hcK hadj =>
    hcK (hMeK (mem_indepNbhd.mpr ⟨hcI, hadj⟩))
  have hne_a : ¬G.Adj e a_miss := fun h => ha_notMe (mem_indepNbhd.mpr ⟨haI, h⟩)
  have hny_b' : ¬G.Adj y b' := fun hadj => by
    rcases Finset.mem_insert.mp (hMysub (mem_indepNbhd.mpr ⟨hb'I, hadj⟩)) with h | h
    · exact hb'ne h
    · exact hb'_notK h
  have hnz'_b : ¬G.Adj z' b := fun hadj => by
    have hm : b ∈ indepNbhd G I z' := mem_indepNbhd.mpr ⟨hbI, hadj⟩
    rw [hMz', Finset.mem_insert] at hm
    rcases hm with h | h
    · exact hb'ne h.symm
    · exact hb_notK h
  exact no_doubleStar6_of_tree_le_five ht5 hz'y
    hz'a hz'b' hyb hey.symm
    (fun h => ha_notMy (mem_indepNbhd.mpr ⟨haI, h⟩)) hny_b'
    hnz'_b (fun h => hnez' h.symm)
    (hIind haI hb'I (fun h => hb'_notK (h ▸ haK)))
    (fun h => hne_L b hbI hb_notK h.symm)
    (hIind haI hbI (fun h => hb_notK (h ▸ haK)))
    (fun h => hne_a h.symm)
    (hIind hb'I hbI hb'ne)
    (fun h => hne_L b' hb'I hb'_notK h.symm)
    (fun h => hb'_notK (h ▸ haK)) (fun h => heI (h ▸ hbI))
    (fun h => hb_notK (h ▸ haK)) (fun h => heI (h ▸ haI))
    hb'ne (fun h => heI (h ▸ hb'I))
    (fun h => hyI (h ▸ haI)) (fun h => hyI (h ▸ hb'I))
    (fun h => hz'I (h ▸ hbI)) (fun h => hne_L b' hb'I hb'_notK (h ▸ hz'b'))

/-! ### Section 5: 1-Cluster Exact Splicing (`t = 1, 2, 3`) -/

private noncomputable def c4NB {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (I K : Finset α) (v : α) : Finset α :=
  open scoped Classical in
  ((I \ K).biUnion (c4Bhi G I K)).filter (G.Adj v)

private lemma mem_c4NB {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {I K : Finset α} {v y : α} :
    y ∈ c4NB G I K v ↔ y ∈ (I \ K).biUnion (c4Bhi G I K) ∧ G.Adj v y := by
  classical
  simp [c4NB]

private lemma c4NB_ge2_of_mem_K {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {I K : Finset α}
    (hL4_2 : 2 ≤ (c4L4 G I K).card) {a : α} (haK : a ∈ K) :
    2 ≤ (c4NB G I K a).card := by
  obtain ⟨b₁, hb₁L4, b₂, hb₂L4, hb12⟩ := Finset.one_lt_card.mp (by omega : 1 < (c4L4 G I K).card)
  obtain ⟨hb₁L, z₁, hz₁B4⟩ := mem_c4L4.mp hb₁L4
  obtain ⟨hb₂L, z₂, hz₂B4⟩ := mem_c4L4.mp hb₂L4
  have hz12 : z₁ ≠ z₂ := fun h => by
    have hb1M2 : b₁ ∈ indepNbhd G I z₂ := h ▸ ((mem_c4B4.mp hz₁B4).2 ▸ Finset.mem_insert_self b₁ K)
    rw [(mem_c4B4.mp hz₂B4).2, Finset.mem_insert] at hb1M2
    rcases hb1M2 with h12 | hb1K
    · exact hb12 h12
    · exact (Finset.mem_sdiff.mp hb₁L).2 hb1K
  have hz1_in : z₁ ∈ c4NB G I K a := mem_c4NB.mpr
    ⟨Finset.mem_biUnion.mpr ⟨b₁, hb₁L, mem_c4Bhi.mpr (Or.inl hz₁B4)⟩,
      (mem_indepNbhd.mp ((mem_c4B4.mp hz₁B4).2 ▸ Finset.mem_insert_of_mem haK)).2.symm⟩
  have hz2_in : z₂ ∈ c4NB G I K a := mem_c4NB.mpr
    ⟨Finset.mem_biUnion.mpr ⟨b₂, hb₂L, mem_c4Bhi.mpr (Or.inl hz₂B4)⟩,
      (mem_indepNbhd.mp ((mem_c4B4.mp hz₂B4).2 ▸ Finset.mem_insert_of_mem haK)).2.symm⟩
  have hsub : ({z₁, z₂} : Finset α) ⊆ c4NB G I K a := fun u hu => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> assumption
  have hle := Finset.card_le_card hsub
  rwa [Finset.card_pair hz12] at hle

/-- Oriented triple of paths covering `K ∪ S_K` with all 6 endpoints good and all cross-path
endpoint pairs non-adjacent. -/
private def Case4GoodTriple {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (I K : Finset α) (R₁ R₂ R₃ : List α) : Prop :=
  ∃ (h1 : R₁ ≠ []) (h2 : R₂ ≠ []) (h3 : R₃ ≠ []),
    (R₁ ++ R₂ ++ R₃).Nodup ∧
    R₁.IsChain G.Adj ∧ R₂.IsChain G.Adj ∧ R₃.IsChain G.Adj ∧
    (∀ z, z ∈ R₁ ++ R₂ ++ R₃ ↔ z ∈ K ∪ c4SK G I K) ∧
    (c4NB G I K (R₁.head h1)).Nonempty ∧ (c4NB G I K (R₁.getLast h1)).Nonempty ∧
    (c4NB G I K (R₂.head h2)).Nonempty ∧ (c4NB G I K (R₂.getLast h2)).Nonempty ∧
    (c4NB G I K (R₃.head h3)).Nonempty ∧ (c4NB G I K (R₃.getLast h3)).Nonempty ∧
    (∀ a, (a = R₁.head h1 ∨ a = R₁.getLast h1) → ∀ b, (b = R₂.head h2 ∨ b = R₂.getLast h2) → ¬G.Adj a b) ∧
    (∀ a, (a = R₁.head h1 ∨ a = R₁.getLast h1) → ∀ b, (b = R₃.head h3 ∨ b = R₃.getLast h3) → ¬G.Adj a b) ∧
    (∀ a, (a = R₂.head h2 ∨ a = R₂.getLast h2) → ∀ b, (b = R₃.head h3 ∨ b = R₃.getLast h3) → ¬G.Adj a b)

private lemma case4GoodTriple_rev1 {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {I K : Finset α} {R₁ R₂ R₃ : List α}
    (h : Case4GoodTriple G I K R₁ R₂ R₃) :
    Case4GoodTriple G I K R₁.reverse R₂ R₃ := by
  obtain ⟨h1, h2, h3, hnd, hc1, hc2, hc3, hcov, g1h, g1l, g2h, g2l, g3h, g3l, n12, n13, n23⟩ := h
  have h1' : R₁.reverse ≠ [] := List.reverse_ne_nil_iff.mpr h1
  have hperm : List.Perm (R₁ ++ R₂ ++ R₃) (R₁.reverse ++ R₂ ++ R₃) :=
    ((List.reverse_perm R₁).symm.append_right R₂).append_right R₃
  refine ⟨h1', h2, h3, hperm.nodup hnd, isChain_reverse_of hc1, hc2, hc3,
    fun z => by rw [← hperm.mem_iff]; exact hcov z,
    by rw [List.head_reverse]; exact g1l, by rw [List.getLast_reverse]; exact g1h,
    g2h, g2l, g3h, g3l, ?_, ?_, n23⟩
  · intro a ha b hb
    rw [List.head_reverse, List.getLast_reverse] at ha
    exact n12 a ha.symm b hb
  · intro a ha b hb
    rw [List.head_reverse, List.getLast_reverse] at ha
    exact n13 a ha.symm b hb

private lemma case4GoodTriple_rev2 {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {I K : Finset α} {R₁ R₂ R₃ : List α}
    (h : Case4GoodTriple G I K R₁ R₂ R₃) :
    Case4GoodTriple G I K R₁ R₂.reverse R₃ := by
  obtain ⟨h1, h2, h3, hnd, hc1, hc2, hc3, hcov, g1h, g1l, g2h, g2l, g3h, g3l, n12, n13, n23⟩ := h
  have h2' : R₂.reverse ≠ [] := List.reverse_ne_nil_iff.mpr h2
  have hperm : List.Perm (R₁ ++ R₂ ++ R₃) (R₁ ++ R₂.reverse ++ R₃) :=
    (List.Perm.append_left R₁ (List.reverse_perm R₂).symm).append_right R₃
  refine ⟨h1, h2', h3, hperm.nodup hnd, hc1, isChain_reverse_of hc2, hc3,
    fun z => by rw [← hperm.mem_iff]; exact hcov z,
    g1h, g1l, by rw [List.head_reverse]; exact g2l, by rw [List.getLast_reverse]; exact g2h,
    g3h, g3l, ?_, n13, ?_⟩
  · intro a ha b hb
    rw [List.head_reverse, List.getLast_reverse] at hb
    exact n12 a ha b hb.symm
  · intro a ha b hb
    rw [List.head_reverse, List.getLast_reverse] at ha
    exact n23 a ha.symm b hb

private lemma case4GoodTriple_rev3 {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {I K : Finset α} {R₁ R₂ R₃ : List α}
    (h : Case4GoodTriple G I K R₁ R₂ R₃) :
    Case4GoodTriple G I K R₁ R₂ R₃.reverse := by
  obtain ⟨h1, h2, h3, hnd, hc1, hc2, hc3, hcov, g1h, g1l, g2h, g2l, g3h, g3l, n12, n13, n23⟩ := h
  have h3' : R₃.reverse ≠ [] := List.reverse_ne_nil_iff.mpr h3
  have hperm : List.Perm (R₁ ++ R₂ ++ R₃) (R₁ ++ R₂ ++ R₃.reverse) :=
    List.Perm.append_left (R₁ ++ R₂) (List.reverse_perm R₃).symm
  refine ⟨h1, h2, h3', hperm.nodup hnd, hc1, hc2, isChain_reverse_of hc3,
    fun z => by rw [← hperm.mem_iff]; exact hcov z,
    g1h, g1l, g2h, g2l, by rw [List.head_reverse]; exact g3l, by rw [List.getLast_reverse]; exact g3h,
    n12, ?_, ?_⟩
  · intro a ha b hb
    rw [List.head_reverse, List.getLast_reverse] at hb
    exact n13 a ha b hb.symm
  · intro a ha b hb
    rw [List.head_reverse, List.getLast_reverse] at hb
    exact n23 a ha b hb.symm

private lemma case4GoodTriple_swap12 {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {I K : Finset α} {R₁ R₂ R₃ : List α}
    (h : Case4GoodTriple G I K R₁ R₂ R₃) :
    Case4GoodTriple G I K R₂ R₁ R₃ := by
  obtain ⟨h1, h2, h3, hnd, hc1, hc2, hc3, hcov, g1h, g1l, g2h, g2l, g3h, g3l, n12, n13, n23⟩ := h
  have hperm : List.Perm (R₁ ++ R₂ ++ R₃) (R₂ ++ R₁ ++ R₃) :=
    List.perm_append_comm.append_right R₃
  exact ⟨h2, h1, h3, hperm.nodup hnd, hc2, hc1, hc3,
    fun z => by rw [← hperm.mem_iff]; exact hcov z,
    g2h, g2l, g1h, g1l, g3h, g3l,
    fun a ha b hb hadj => n12 b hb a ha hadj.symm, n23, n13⟩

private lemma case4GoodTriple_swap23 {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {I K : Finset α} {R₁ R₂ R₃ : List α}
    (h : Case4GoodTriple G I K R₁ R₂ R₃) :
    Case4GoodTriple G I K R₁ R₃ R₂ := by
  obtain ⟨h1, h2, h3, hnd, hc1, hc2, hc3, hcov, g1h, g1l, g2h, g2l, g3h, g3l, n12, n13, n23⟩ := h
  have hperm : List.Perm (R₁ ++ R₂ ++ R₃) (R₁ ++ R₃ ++ R₂) := by
    have hp : List.Perm (R₁ ++ (R₂ ++ R₃)) (R₁ ++ (R₃ ++ R₂)) :=
      List.Perm.append_left R₁ List.perm_append_comm
    simpa [List.append_assoc] using hp
  exact ⟨h1, h3, h2, hperm.nodup hnd, hc1, hc3, hc2,
    fun z => by rw [← hperm.mem_iff]; exact hcov z,
    g1h, g1l, g3h, g3l, g2h, g2l,
    n13, n12, fun a ha b hb hadj => n23 b hb a ha hadj.symm⟩

private lemma case4GoodTriple_of_minCover {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {I K : Finset α} {R₁ R₂ R₃ : List α}
    (hgood : Case4GoodCover G I K [R₁, R₂, R₃])
    (hmin : ∀ Q : List (List α), Case4GoodCover G I K Q → 3 ≤ Q.length) :
    Case4GoodTriple G I K R₁ R₂ R₃ := by
  have hmerge : ∀ (A B C : List α), Case4GoodCover G I K [A, B, C] →
      ∀ (hA : A ≠ []) (hB : B ≠ []), ¬G.Adj (A.getLast hA) (B.head hB) := by
    intro A B C ⟨hnd, hcov, hpr⟩ hA hB hadj
    obtain ⟨_, hAch, hAh, _⟩ := hpr A List.mem_cons_self
    obtain ⟨_, hBch, _, hBl⟩ := hpr B (List.mem_cons_of_mem _ List.mem_cons_self)
    obtain ⟨hC, hCch, hCh, hCl⟩ := hpr C (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hAB_ne : A ++ B ≠ [] := List.append_ne_nil_of_left_ne_nil hA B
    have hflat : [A ++ B, C].flatten = [A, B, C].flatten := by simp [List.append_assoc]
    have hgood2 : Case4GoodCover G I K [A ++ B, C] := by
      refine ⟨by rw [hflat]; exact hnd, fun z => by rw [hflat]; exact hcov z, fun P hP => ?_⟩
      rcases List.mem_cons.mp hP with rfl | hP'
      · refine ⟨hAB_ne, isChain_append_adj_of hAch hBch (fun _ _ => hadj), ?_, ?_⟩
        · rw [List.head_append_of_ne_nil hA]; exact hAh
        · rw [List.getLast_append_of_ne_nil _ hB]; exact hBl
      · rw [List.mem_singleton.mp hP']
        exact ⟨hC, hCch, hCh, hCl⟩
    have hle := hmin [A ++ B, C] hgood2
    simp only [List.length_cons, List.length_nil] at hle
    omega
  have hrevA : ∀ A B C, Case4GoodCover G I K [A, B, C] → Case4GoodCover G I K [A.reverse, B, C] := by
    intro A B C ⟨hnd, hcov, hpr⟩
    have hperm : List.Perm [A, B, C].flatten [A.reverse, B, C].flatten := by
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
      exact (List.reverse_perm A).symm.append_right (B ++ C)
    refine ⟨hperm.nodup hnd, fun z => by rw [← hperm.mem_iff]; exact hcov z, fun P hP => ?_⟩
    rcases List.mem_cons.mp hP with rfl | hP'
    · obtain ⟨hA, hAch, hAh, hAl⟩ := hpr A List.mem_cons_self
      exact ⟨List.reverse_ne_nil_iff.mpr hA, isChain_reverse_of hAch,
        by rw [List.head_reverse]; exact hAl, by rw [List.getLast_reverse]; exact hAh⟩
    · exact hpr P (List.mem_cons_of_mem A hP')
  have hrevB : ∀ A B C, Case4GoodCover G I K [A, B, C] → Case4GoodCover G I K [A, B.reverse, C] := by
    intro A B C ⟨hnd, hcov, hpr⟩
    have hperm : List.Perm [A, B, C].flatten [A, B.reverse, C].flatten := by
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
      exact List.Perm.append_left A ((List.reverse_perm B).symm.append_right C)
    refine ⟨hperm.nodup hnd, fun z => by rw [← hperm.mem_iff]; exact hcov z, fun P hP => ?_⟩
    rcases List.mem_cons.mp hP with hPA | hP'
    · rw [hPA]; exact hpr A List.mem_cons_self
    · rcases List.mem_cons.mp hP' with hPB | hP''
      · rw [hPB]
        obtain ⟨hB, hBch, hBh, hBl⟩ := hpr B (List.mem_cons_of_mem _ List.mem_cons_self)
        exact ⟨List.reverse_ne_nil_iff.mpr hB, isChain_reverse_of hBch,
          by rw [List.head_reverse]; exact hBl, by rw [List.getLast_reverse]; exact hBh⟩
      · exact hpr P (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hP''))
  have hno4 : ∀ A B C, Case4GoodCover G I K [A, B, C] →
      ∀ (hA : A ≠ []) (hB : B ≠ []) (a b : α),
        (a = A.head hA ∨ a = A.getLast hA) → (b = B.head hB ∨ b = B.getLast hB) → ¬G.Adj a b := by
    intro A B C hAB hA hB a b ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · have h := hmerge A.reverse B C (hrevA A B C hAB) (List.reverse_ne_nil_iff.mpr hA) hB
      rwa [List.getLast_reverse] at h
    · have h := hmerge A.reverse B.reverse C (hrevB A.reverse B C (hrevA A B C hAB))
        (List.reverse_ne_nil_iff.mpr hA) (List.reverse_ne_nil_iff.mpr hB)
      rwa [List.getLast_reverse, List.head_reverse] at h
    · exact hmerge A B C hAB hA hB
    · have h := hmerge A B.reverse C (hrevB A B C hAB) hA (List.reverse_ne_nil_iff.mpr hB)
      rwa [List.head_reverse] at h
  have hswap23_cov : Case4GoodCover G I K [R₁, R₃, R₂] := by
    obtain ⟨hnd, hcov, hpr⟩ := hgood
    have hperm : List.Perm [R₁, R₂, R₃].flatten [R₁, R₃, R₂].flatten := by
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
      exact List.Perm.append_left R₁ List.perm_append_comm
    refine ⟨hperm.nodup hnd, fun z => by rw [← hperm.mem_iff]; exact hcov z, fun P hP => ?_⟩
    rcases List.mem_cons.mp hP with hP1' | hP1
    · rw [hP1']; exact hpr R₁ List.mem_cons_self
    · rcases List.mem_cons.mp hP1 with hP3' | hP2
      · rw [hP3']; exact hpr R₃ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      · rw [List.mem_singleton.mp hP2]
        exact hpr R₂ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hrot_cov : Case4GoodCover G I K [R₂, R₃, R₁] := by
    obtain ⟨hnd, hcov, hpr⟩ := hgood
    have hperm : List.Perm [R₁, R₂, R₃].flatten [R₂, R₃, R₁].flatten := by
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
      simpa [List.append_assoc] using List.perm_append_comm (l₁ := R₁) (l₂ := R₂ ++ R₃)
    refine ⟨hperm.nodup hnd, fun z => by rw [← hperm.mem_iff]; exact hcov z, fun P hP => ?_⟩
    rcases List.mem_cons.mp hP with hP2' | hP1
    · rw [hP2']; exact hpr R₂ (List.mem_cons_of_mem _ List.mem_cons_self)
    · rcases List.mem_cons.mp hP1 with hP3' | hP2
      · rw [hP3']; exact hpr R₃ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      · rw [List.mem_singleton.mp hP2]
        exact hpr R₁ List.mem_cons_self
  have ⟨hnd, hcov, hpr⟩ := hgood
  obtain ⟨h1, hc1, ⟨y1h, hy1h, ha1h⟩, ⟨y1l, hy1l, ha1l⟩⟩ := hpr R₁ List.mem_cons_self
  obtain ⟨h2, hc2, ⟨y2h, hy2h, ha2h⟩, ⟨y2l, hy2l, ha2l⟩⟩ := hpr R₂ (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨h3, hc3, ⟨y3h, hy3h, ha3h⟩, ⟨y3l, hy3l, ha3l⟩⟩ := hpr R₃ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  refine ⟨h1, h2, h3, by simpa [List.append_assoc] using hnd, hc1, hc2, hc3,
    fun z => by simpa [List.append_assoc] using hcov z,
    ⟨y1h, mem_c4NB.mpr ⟨hy1h, ha1h⟩⟩, ⟨y1l, mem_c4NB.mpr ⟨hy1l, ha1l⟩⟩,
    ⟨y2h, mem_c4NB.mpr ⟨hy2h, ha2h⟩⟩, ⟨y2l, mem_c4NB.mpr ⟨hy2l, ha2l⟩⟩,
    ⟨y3h, mem_c4NB.mpr ⟨hy3h, ha3h⟩⟩, ⟨y3l, mem_c4NB.mpr ⟨hy3l, ha3l⟩⟩,
    fun a ha b hb => hno4 R₁ R₂ R₃ hgood h1 h2 a b ha hb,
    fun a ha b hb => hno4 R₁ R₃ R₂ hswap23_cov h1 h3 a b ha hb,
    fun a ha b hb => hno4 R₂ R₃ R₁ hrot_cov h2 h3 a b ha hb⟩

/-- Vertices in distinct `B^{hi}` blocks of `CB` are distinct. -/
private lemma c4Bhi_ne_of_ne_block {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {I K : Finset α}
    (CB : CoreBlocks (β := α) G) (hCB_L : CB.L = I \ K) (hCB_B : CB.B = c4Bhi G I K)
    {b₁ b₂ x₁ x₂ : α} (hb₁L : b₁ ∈ I \ K) (hb₂L : b₂ ∈ I \ K) (hb12 : b₁ ≠ b₂)
    (hx₁ : x₁ ∈ c4Bhi G I K b₁) (hx₂ : x₂ ∈ c4Bhi G I K b₂) : x₁ ≠ x₂ := by
  intro h
  have hdisj := CB.hU_disj b₁ (by rw [hCB_L]; exact hb₁L) b₂ (by rw [hCB_L]; exact hb₂L) hb12
  exact Finset.disjoint_left.mp hdisj
    (Finset.mem_union_left _ (by rw [hCB_B]; exact hx₁))
    (Finset.mem_union_left _ (by rw [hCB_B, h]; exact hx₂))

/-- Vertices in distinct `B^{hi}` blocks of `CB` are adjacent. -/
private lemma c4Bhi_adj_of_ne_block {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {I K : Finset α}
    (CB : CoreBlocks (β := α) G) (hCB_L : CB.L = I \ K) (hCB_B : CB.B = c4Bhi G I K)
    {b₁ b₂ x₁ x₂ : α} (hb₁L : b₁ ∈ I \ K) (hb₂L : b₂ ∈ I \ K) (hb12 : b₁ ≠ b₂)
    (hx₁ : x₁ ∈ c4Bhi G I K b₁) (hx₂ : x₂ ∈ c4Bhi G I K b₂) : G.Adj x₁ x₂ :=
  CB.hB_cross b₁ (by rw [hCB_L]; exact hb₁L) b₂ (by rw [hCB_L]; exact hb₂L) hb12
    x₁ (by rw [hCB_B]; exact hx₁) x₂ (by rw [hCB_B]; exact hx₂)

/-- Shared splicing closure for Case IIa and Case IIb (`t = 3`): builds
`R₁ ++ (y :: R₂) ++ P_minus1 ++ R₃` using `CB.ham_path_B_minus1`. -/
private lemma case4_t3_splice_minus1 {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {G : SimpleGraph α} {I K : Finset α}
    (CB : CoreBlocks (β := α) G)
    (hCB_L : CB.L = I \ K) (hCB_B : CB.B = c4Bhi G I K)
    (hpart_all : ∀ z : α, z ∈ K ∪ c4SK G I K ∨ z ∈ CB.B_all)
    (hdisj_all : Disjoint (K ∪ c4SK G I K) CB.B_all)
    {R₁ R₂ R₃ : List α} (h1 : R₁ ≠ []) (h2 : R₂ ≠ []) (h3 : R₃ ≠ [])
    (hnd : (R₁ ++ R₂ ++ R₃).Nodup)
    (hc1 : R₁.IsChain G.Adj) (hc2 : R₂.IsChain G.Adj) (hc3 : R₃.IsChain G.Adj)
    (hcov : ∀ z, z ∈ R₁ ++ R₂ ++ R₃ ↔ z ∈ K ∪ c4SK G I K)
    {b₀ b_w b_x y w₂ x₄ : α}
    (hb₀ : b₀ ∈ I \ K) (hb_w : b_w ∈ I \ K) (hb_x : b_x ∈ I \ K)
    (hy : y ∈ c4Bhi G I K b₀) (hw₂ : w₂ ∈ c4Bhi G I K b_w) (hx₄ : x₄ ∈ c4Bhi G I K b_x)
    (hwy : w₂ ≠ y) (hxy : x₄ ≠ y) (hwx : w₂ ≠ x₄) (hnot_both : ¬(b_w = b₀ ∧ b_x = b₀))
    (hv1y : G.Adj (R₁.getLast h1) y) (hyu2 : G.Adj y (R₂.head h2))
    (hv2w2 : G.Adj (R₂.getLast h2) w₂) (hx4u3 : G.Adj x₄ (R₃.head h3)) :
    HasHamiltonianPath G := by
  have hb₀' : b₀ ∈ CB.L := by rw [hCB_L]; exact hb₀
  have hb_w' : b_w ∈ CB.L := by rw [hCB_L]; exact hb_w
  have hb_x' : b_x ∈ CB.L := by rw [hCB_L]; exact hb_x
  have hy' : y ∈ CB.B b₀ := by rw [hCB_B]; exact hy
  have hw₂' : w₂ ∈ CB.B b_w := by rw [hCB_B]; exact hw₂
  have hx₄' : x₄ ∈ CB.B b_x := by rw [hCB_B]; exact hx₄
  obtain ⟨Pm, hPm, hPmnd, hPmch, hPmmem, hPmh, hPml⟩ :=
    CB.ham_path_B_minus1 hb₀' hb_w' hb_x' hy' hw₂' hx₄' hwy hxy hwx hnot_both
  have hy_all : y ∈ CB.B_all :=
    Finset.mem_biUnion.mpr ⟨b₀, hb₀', Finset.mem_union_left _ hy'⟩
  have ⟨h12nd, h3nd, hd12_3⟩ := List.nodup_append.mp hnd
  have ⟨h1nd, h2nd, hd1_2⟩ := List.nodup_append.mp h12nd
  have hR_VH : ∀ z, z ∈ R₁ ∨ z ∈ R₂ ∨ z ∈ R₃ → z ∈ K ∪ c4SK G I K := fun z hz =>
    (hcov z).mp (by simp only [List.mem_append]; tauto)
  have hy_notR : ∀ z, z ∈ R₁ ∨ z ∈ R₂ ∨ z ∈ R₃ → z ≠ y := fun z hz heq =>
    Finset.disjoint_left.mp hdisj_all (hR_VH z hz) (heq ▸ hy_all)
  have hPm_notR : ∀ z ∈ Pm, z ∉ R₁ ∧ z ∉ R₂ ∧ z ∉ R₃ := fun z hz => by
    have hzB : z ∈ CB.B_all := Finset.mem_of_mem_erase ((hPmmem z).mp hz)
    exact ⟨fun h => Finset.disjoint_left.mp hdisj_all (hR_VH z (Or.inl h)) hzB,
      fun h => Finset.disjoint_left.mp hdisj_all (hR_VH z (Or.inr (Or.inl h))) hzB,
      fun h => Finset.disjoint_left.mp hdisj_all (hR_VH z (Or.inr (Or.inr h))) hzB⟩
  let Q := (R₁ ++ (y :: R₂)) ++ (Pm ++ R₃)
  have hQnd : Q.Nodup := by
    have hyR2 : (y :: R₂).Nodup := List.nodup_cons.mpr ⟨fun h => hy_notR y (Or.inr (Or.inl h)) rfl, h2nd⟩
    have hL : (R₁ ++ (y :: R₂)).Nodup := List.nodup_append.mpr ⟨h1nd, hyR2, fun a ha b hb hab => by
      rw [← hab] at hb
      rcases List.mem_cons.mp hb with rfl | hb2
      · exact hy_notR a (Or.inl ha) rfl
      · exact hd1_2 a ha a hb2 rfl⟩
    have hR : (Pm ++ R₃).Nodup := List.nodup_append.mpr ⟨hPmnd, h3nd, fun a ha b hb hab => by
      rw [← hab] at hb
      exact (hPm_notR a ha).2.2 hb⟩
    refine List.nodup_append.mpr ⟨hL, hR, fun a ha b hb hab => ?_⟩
    rw [← hab] at hb
    rcases List.mem_append.mp ha with ha1 | hay2
    · rcases List.mem_append.mp hb with haP | ha3
      · exact (hPm_notR a haP).1 ha1
      · exact hd12_3 a (List.mem_append_left _ ha1) a ha3 rfl
    · rcases List.mem_cons.mp hay2 with rfl | ha2
      · rcases List.mem_append.mp hb with haP | ha3
        · exact (Finset.notMem_erase a _) ((hPmmem a).mp haP)
        · exact hy_notR a (Or.inr (Or.inr ha3)) rfl
      · rcases List.mem_append.mp hb with haP | ha3
        · exact (hPm_notR a haP).2.1 ha2
        · exact hd12_3 a (List.mem_append_right _ ha2) a ha3 rfl
  have hQch : Q.IsChain G.Adj := by
    have hyR2ch : (y :: R₂).IsChain G.Adj :=
      List.isChain_cons.mpr ⟨fun u hu => by
        rw [List.head?_eq_some_head h2, Option.mem_some_iff] at hu
        exact hu ▸ hyu2, hc2⟩
    have hLch : (R₁ ++ (y :: R₂)).IsChain G.Adj :=
      isChain_append_adj_of hc1 hyR2ch (fun _ _ => by rw [List.head_cons]; exact hv1y)
    have hRch : (Pm ++ R₃).IsChain G.Adj :=
      isChain_append_adj_of hPmch hc3 (fun _ _ => by rw [hPml]; exact hx4u3)
    refine isChain_append_adj_of hLch hRch (fun _ _ => ?_)
    rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil y R₂), List.getLast_cons h2,
      List.head_append_of_ne_nil hPm, hPmh]
    exact hv2w2
  have hQcov : ∀ z : α, z ∈ Q := by
    intro z
    rcases hpart_all z with hzVH | hzB
    · have hz123 := (hcov z).mpr hzVH
      rcases List.mem_append.mp hz123 with hz12 | hz3
      · rcases List.mem_append.mp hz12 with hz1 | hz2
        · exact List.mem_append_left _ (List.mem_append_left _ hz1)
        · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem y hz2))
      · exact List.mem_append_right _ (List.mem_append_right _ hz3)
    · by_cases hzy : z = y
      · rw [hzy]
        exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
      · exact List.mem_append_right _ (List.mem_append_left _ ((hPmmem z).mpr (Finset.mem_erase.mpr ⟨hzy, hzB⟩)))
  exact hasHamiltonianPath_of_chain Q hQnd hQch hQcov

/-- Helper for `case4_t3_caseI`: if two non-adjacent vertices `a, b ∈ K ∪ S_K` have disjoint
neighborhoods in `B^{hi}` with `b` good, then `a ∈ S_K` (by Corollary (c)). -/
private lemma case4_t3_notK_of_disj {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I K : Finset α} (hIind : G.IsIndepSet (I : Set α))
    (hKI : K ⊆ I) (hK3 : K.card = 3) (hL4_2 : 2 ≤ (c4L4 G I K).card)
    {a b : α} (haVH : a ∈ K ∪ c4SK G I K) (hbVH : b ∈ K ∪ c4SK G I K)
    (hnab : ¬G.Adj a b) (hbne : (c4NB G I K b).Nonempty)
    (hdj : Disjoint (c4NB G I K a) (c4NB G I K b)) :
    a ∈ c4SK G I K := by
  rcases Finset.mem_union.mp haVH with haK | haSK
  · exfalso
    have hmiss4 : ∀ c ∈ I \ K, ∀ z ∈ c4B4 G I K c, ¬G.Adj b z := fun c hcL z hz hbz => by
      have hz_in_a : z ∈ c4NB G I K a := mem_c4NB.mpr
        ⟨Finset.mem_biUnion.mpr ⟨c, hcL, mem_c4Bhi.mpr (Or.inl hz)⟩,
          (mem_indepNbhd.mp ((mem_c4B4.mp hz).2 ▸ Finset.mem_insert_of_mem haK)).2.symm⟩
      have hz_in_b : z ∈ c4NB G I K b := mem_c4NB.mpr
        ⟨Finset.mem_biUnion.mpr ⟨c, hcL, mem_c4Bhi.mpr (Or.inl hz)⟩, hbz⟩
      exact Finset.disjoint_left.mp hdj hz_in_a hz_in_b
    have hbSK : b ∈ c4SK G I K := by
      rcases Finset.mem_union.mp hbVH with hbK | hbSK
      · exfalso
        obtain ⟨c, hcL4⟩ := Finset.card_pos.mp (by omega : 0 < (c4L4 G I K).card)
        obtain ⟨hcL, z, hzB4⟩ := mem_c4L4.mp hcL4
        exact hmiss4 c hcL z hzB4
          (mem_indepNbhd.mp ((mem_c4B4.mp hzB4).2 ▸ Finset.mem_insert_of_mem hbK)).2.symm
      · exact hbSK
    obtain ⟨y, hyNB⟩ := hbne
    obtain ⟨hyU, hby⟩ := mem_c4NB.mp hyNB
    obtain ⟨c, hcL, hyBhi⟩ := Finset.mem_biUnion.mp hyU
    have hyB3 : y ∈ c4B3 G I K c := by
      rcases mem_c4Bhi.mp hyBhi with h4 | h3'
      · exact (hmiss4 c hcL y h4 hby).elim
      · exact h3'
    have ha_notMy : a ∉ indepNbhd G I y := fun haMy =>
      Finset.disjoint_left.mp hdj
        (mem_c4NB.mpr ⟨hyU, (mem_indepNbhd.mp haMy).2.symm⟩) hyNB
    have haMb := case4_cor_c ht5 hIind hKI hK3 hL4_2 hcL hyB3 haK ha_notMy hbSK hby hmiss4
    exact hnab (mem_indepNbhd.mp haMb).2.symm
  · exact haSK

/-- Splicing closure for `t = 3`, Case I: builds `(R₁ ++ A) ++ (R₃ ++ (B ++ R₂))` from
`CB.ham_path_B_all_caseI_t3`. -/
private lemma case4_t3_caseI_splice {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {G : SimpleGraph α} {I K : Finset α}
    (CB : CoreBlocks (β := α) G)
    (hCB_L : CB.L = I \ K) (hCB_B : CB.B = c4Bhi G I K)
    (hpart_all : ∀ z : α, z ∈ K ∪ c4SK G I K ∨ z ∈ CB.B_all)
    (hdisj_all : Disjoint (K ∪ c4SK G I K) CB.B_all)
    {R₁ R₂ R₃ : List α} (h1 : R₁ ≠ []) (h2 : R₂ ≠ []) (h3 : R₃ ≠ [])
    (hnd : (R₁ ++ R₂ ++ R₃).Nodup)
    (hc1 : R₁.IsChain G.Adj) (hc2 : R₂.IsChain G.Adj) (hc3 : R₃.IsChain G.Adj)
    (hcov : ∀ z, z ∈ R₁ ++ R₂ ++ R₃ ↔ z ∈ K ∪ c4SK G I K)
    {b₀ b₂ b₃ x₁ w₁ y_a y_b : α}
    (hb₀L : b₀ ∈ I \ K) (hb₂L : b₂ ∈ I \ K) (hb₃L : b₃ ∈ I \ K)
    (hb02 : b₀ ≠ b₂) (hb03 : b₀ ≠ b₃) (hb23 : b₂ ≠ b₃)
    (hx1B : x₁ ∈ c4Bhi G I K b₀) (hw1B : w₁ ∈ c4Bhi G I K b₀) (hxw_ne : x₁ ≠ w₁)
    (hyaB : y_a ∈ c4Bhi G I K b₂) (hybB : y_b ∈ c4Bhi G I K b₃)
    (hv1x1 : G.Adj (R₁.getLast h1) x₁) (hu2w1 : G.Adj (R₂.head h2) w₁)
    (hu3ya : G.Adj (R₃.head h3) y_a) (hv3yb : G.Adj (R₃.getLast h3) y_b) :
    HasHamiltonianPath G := by
  obtain ⟨A, B, hAne, hBne, hABnd, hAch, hBch, hABmem, hAh, hAl, hBh, hBl⟩ :=
    CB.ham_path_B_all_caseI_t3 (by rw [hCB_L]; exact hb₀L) (by rw [hCB_L]; exact hb₂L)
      (by rw [hCB_L]; exact hb₃L) hb02 hb03 hb23
      (by rw [hCB_B]; exact hx1B) (by rw [hCB_B]; exact hw1B) hxw_ne
      (by rw [hCB_B]; exact hyaB) (by rw [hCB_B]; exact hybB)
  have ⟨h12nd, h3nd, hd12_3⟩ := List.nodup_append.mp hnd
  have ⟨h1nd, h2nd, hd1_2⟩ := List.nodup_append.mp h12nd
  have ⟨hAnd, hBnd, hdAB⟩ := List.nodup_append.mp hABnd
  have hR_VH : ∀ z, z ∈ R₁ ∨ z ∈ R₂ ∨ z ∈ R₃ → z ∈ K ∪ c4SK G I K := fun z hz =>
    (hcov z).mp (by simp only [List.mem_append]; tauto)
  have hAB_notR : ∀ z, (z ∈ A ∨ z ∈ B) → z ∉ R₁ ∧ z ∉ R₂ ∧ z ∉ R₃ := fun z hz => by
    have hzB : z ∈ CB.B_all := (hABmem z).mp (List.mem_append.mpr hz)
    exact ⟨fun h => Finset.disjoint_left.mp hdisj_all (hR_VH z (Or.inl h)) hzB,
      fun h => Finset.disjoint_left.mp hdisj_all (hR_VH z (Or.inr (Or.inl h))) hzB,
      fun h => Finset.disjoint_left.mp hdisj_all (hR_VH z (Or.inr (Or.inr h))) hzB⟩
  let Q := (R₁ ++ A) ++ (R₃ ++ (B ++ R₂))
  have hQnd : Q.Nodup := by
    have hL : (R₁ ++ A).Nodup := List.nodup_append.mpr ⟨h1nd, hAnd, fun a ha b hb hab => by
      rw [← hab] at hb; exact (hAB_notR a (Or.inl hb)).1 ha⟩
    have hBR2 : (B ++ R₂).Nodup := List.nodup_append.mpr ⟨hBnd, h2nd, fun a ha b hb hab => by
      rw [← hab] at hb; exact (hAB_notR a (Or.inr ha)).2.1 hb⟩
    have hR : (R₃ ++ (B ++ R₂)).Nodup := List.nodup_append.mpr ⟨h3nd, hBR2, fun a ha b hb hab => by
      rw [← hab] at hb
      rcases List.mem_append.mp hb with haB | ha2
      · exact (hAB_notR a (Or.inr haB)).2.2 ha
      · exact hd12_3 a (List.mem_append_right _ ha2) a ha rfl⟩
    refine List.nodup_append.mpr ⟨hL, hR, fun a ha b hb hab => ?_⟩
    rw [← hab] at hb
    rcases List.mem_append.mp ha with ha1 | haA
    · rcases List.mem_append.mp hb with ha3 | haBR2
      · exact hd12_3 a (List.mem_append_left _ ha1) a ha3 rfl
      · rcases List.mem_append.mp haBR2 with haB | ha2
        · exact (hAB_notR a (Or.inr haB)).1 ha1
        · exact hd1_2 a ha1 a ha2 rfl
    · rcases List.mem_append.mp hb with ha3 | haBR2
      · exact (hAB_notR a (Or.inl haA)).2.2 ha3
      · rcases List.mem_append.mp haBR2 with haB | ha2
        · exact hdAB a haA a haB rfl
        · exact (hAB_notR a (Or.inl haA)).2.1 ha2
  have hQch : Q.IsChain G.Adj := by
    have hLch : (R₁ ++ A).IsChain G.Adj :=
      isChain_append_adj_of hc1 hAch (fun _ _ => by rw [hAh]; exact hv1x1)
    have hBR2ch : (B ++ R₂).IsChain G.Adj :=
      isChain_append_adj_of hBch hc2 (fun _ _ => by rw [hBl]; exact hu2w1.symm)
    have hRch : (R₃ ++ (B ++ R₂)).IsChain G.Adj :=
      isChain_append_adj_of hc3 hBR2ch (fun _ _ => by
        rw [List.head_append_of_ne_nil hBne, hBh]; exact hv3yb)
    refine isChain_append_adj_of hLch hRch (fun _ _ => ?_)
    rw [List.getLast_append_of_ne_nil _ hAne, hAl, List.head_append_of_ne_nil h3]
    exact hu3ya.symm
  have hQcov : ∀ z : α, z ∈ Q := by
    intro z
    rcases hpart_all z with hzVH | hzB
    · rcases List.mem_append.mp ((hcov z).mpr hzVH) with hz12 | hz3
      · rcases List.mem_append.mp hz12 with hz1 | hz2
        · exact List.mem_append_left _ (List.mem_append_left _ hz1)
        · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hz2))
      · exact List.mem_append_right _ (List.mem_append_left _ hz3)
    · rcases List.mem_append.mp ((hABmem z).mpr hzB) with hzA | hzB'
      · exact List.mem_append_left _ (List.mem_append_right _ hzA)
      · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hzB'))
  exact hasHamiltonianPath_of_chain Q hQnd hQch hQcov

/-- **`t = 3`, Case I**: `R₁.getLast` and `R₂.head` have disjoint neighborhoods in `B^{hi}`. -/
private lemma case4_t3_caseI {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I K : Finset α} (hIind : G.IsIndepSet (I : Set α))
    (hImax : ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ I.card)
    (hI6 : 6 ≤ I.card) (hKI : K ⊆ I) (hK3 : K.card = 3)
    (hL4_2 : 2 ≤ (c4L4 G I K).card)
    (hBhi_ne : ∀ b ∈ I \ K, (c4Bhi G I K b).Nonempty)
    (CB : CoreBlocks (β := α) G)
    (hCB_L : CB.L = I \ K) (hCB_B : CB.B = c4Bhi G I K)
    (hpart_all : ∀ z : α, z ∈ K ∪ c4SK G I K ∨ z ∈ CB.B_all)
    (hdisj_all : Disjoint (K ∪ c4SK G I K) CB.B_all)
    {R₁ R₂ R₃ : List α} (htrip : Case4GoodTriple G I K R₁ R₂ R₃)
    (hdisj_ends : ∀ (h1 : R₁ ≠ []) (h2 : R₂ ≠ []),
      Disjoint (c4NB G I K (R₁.getLast h1)) (c4NB G I K (R₂.head h2))) :
    HasHamiltonianPath G := by
  obtain ⟨h1, h2, h3, hnd, hc1, hc2, hc3, hcov, _, g1l, g2h, _, _, _, n12, n13, n23⟩ := htrip
  let v₁ := R₁.getLast h1
  let u₂ := R₂.head h2
  let u₃ := R₃.head h3
  let v₃ := R₃.getLast h3
  have hdj_NB : Disjoint (c4NB G I K v₁) (c4NB G I K u₂) := hdisj_ends h1 h2
  have ⟨h12nd, _, hd12_3⟩ := List.nodup_append.mp hnd
  have ⟨_, _, hd1_2⟩ := List.nodup_append.mp h12nd
  have hv1_VH : v₁ ∈ K ∪ c4SK G I K := (hcov v₁).mp (List.mem_append_left _ (List.mem_append_left _ (List.getLast_mem h1)))
  have hu2_VH : u₂ ∈ K ∪ c4SK G I K := (hcov u₂).mp (List.mem_append_left _ (List.mem_append_right _ (List.head_mem h2)))
  have hu3_VH : u₃ ∈ K ∪ c4SK G I K := (hcov u₃).mp (List.mem_append_right _ (List.head_mem h3))
  have hv3_VH : v₃ ∈ K ∪ c4SK G I K := (hcov v₃).mp (List.mem_append_right _ (List.getLast_mem h3))
  have hv1u2_ne : v₁ ≠ u₂ := fun h => hd1_2 v₁ (List.getLast_mem h1) u₂ (List.head_mem h2) h
  have hnv1u2 : ¬G.Adj v₁ u₂ := n12 v₁ (Or.inr rfl) u₂ (Or.inl rfl)
  have hv1SK : v₁ ∈ c4SK G I K := case4_t3_notK_of_disj ht5 hIind hKI hK3 hL4_2 hv1_VH hu2_VH hnv1u2 g2h hdj_NB
  have hu2SK : u₂ ∈ c4SK G I K :=
    case4_t3_notK_of_disj ht5 hIind hKI hK3 hL4_2 hu2_VH hv1_VH (fun h => hnv1u2 h.symm) g1l hdj_NB.symm
  obtain ⟨x₁, hx1NB⟩ := g1l
  obtain ⟨w₁, hw1NB⟩ := g2h
  obtain ⟨hx1U, hv1x1⟩ := mem_c4NB.mp hx1NB
  obtain ⟨hw1U, hu2w1⟩ := mem_c4NB.mp hw1NB
  obtain ⟨b₀, hb₀L, hx1B⟩ := Finset.mem_biUnion.mp hx1U
  obtain ⟨b_w, hbwL, hw1B⟩ := Finset.mem_biUnion.mp hw1U
  have hxw_ne : x₁ ≠ w₁ := fun h => Finset.disjoint_left.mp hdj_NB hx1NB (h ▸ hw1NB)
  have hbw_eq : b_w = b₀ := by
    by_contra hne
    have hnv1w1 : ¬G.Adj v₁ w₁ := fun h => Finset.disjoint_left.mp hdj_NB (mem_c4NB.mpr ⟨hw1U, h⟩) hw1NB
    have hnu2x1 : ¬G.Adj u₂ x₁ := fun h => Finset.disjoint_left.mp hdj_NB hx1NB (mem_c4NB.mpr ⟨hx1U, h⟩)
    have hx1w1 : G.Adj x₁ w₁ := c4Bhi_adj_of_ne_block CB hCB_L hCB_B hb₀L hbwL (Ne.symm hne) hx1B hw1B
    exact case4_fact2 ht5 hIind hv1SK hu2SK hv1u2_ne hnv1u2 hb₀L hbwL (Ne.symm hne)
      hx1B hw1B hx1w1 hv1x1 hnv1w1 hu2w1 hnu2x1
  have hw1B0 : w₁ ∈ c4Bhi G I K b₀ := by rw [← hbw_eq]; exact hw1B
  have hmiss_other : ∀ b ∈ I \ K, b ≠ b₀ → ∀ z ∈ c4Bhi G I K b, ¬G.Adj v₁ z ∧ ¬G.Adj u₂ z := by
    intro b hbL hbb0 z hzB
    have hzU : z ∈ (I \ K).biUnion (c4Bhi G I K) := Finset.mem_biUnion.mpr ⟨b, hbL, hzB⟩
    have hzx1 : G.Adj z x₁ := c4Bhi_adj_of_ne_block CB hCB_L hCB_B hbL hb₀L hbb0 hzB hx1B
    have hzw1 : G.Adj z w₁ := c4Bhi_adj_of_ne_block CB hCB_L hCB_B hbL hb₀L hbb0 hzB hw1B0
    constructor
    · intro hv1z
      have hnu2z : ¬G.Adj u₂ z := fun h => Finset.disjoint_left.mp hdj_NB (mem_c4NB.mpr ⟨hzU, hv1z⟩) (mem_c4NB.mpr ⟨hzU, h⟩)
      have hnv1w1 : ¬G.Adj v₁ w₁ := fun h => Finset.disjoint_left.mp hdj_NB (mem_c4NB.mpr ⟨hw1U, h⟩) hw1NB
      exact case4_fact2 ht5 hIind hv1SK hu2SK hv1u2_ne hnv1u2 hbL hb₀L hbb0 hzB hw1B0 hzw1 hv1z hnv1w1 hu2w1 hnu2z
    · intro hu2z
      have hnv1z : ¬G.Adj v₁ z := fun h => Finset.disjoint_left.mp hdj_NB (mem_c4NB.mpr ⟨hzU, h⟩) (mem_c4NB.mpr ⟨hzU, hu2z⟩)
      have hnu2x1 : ¬G.Adj u₂ x₁ := fun h => Finset.disjoint_left.mp hdj_NB hx1NB (mem_c4NB.mpr ⟨hx1U, h⟩)
      exact case4_fact2 ht5 hIind hv1SK hu2SK hv1u2_ne hnv1u2 hb₀L hbL hbb0.symm hx1B hzB hzx1.symm hv1x1 hnv1z hu2z hnu2x1
  have hother_L4 : ∀ b ∈ I \ K, b ≠ b₀ → (c4B4 G I K b).Nonempty := by
    intro b hbL hbb0
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    obtain ⟨y, hyBhi⟩ := hBhi_ne b hbL
    have hyB3 : y ∈ c4B3 G I K b := by
      rcases mem_c4Bhi.mp hyBhi with h4 | h3'
      · rw [hemp] at h4
        exact (Finset.notMem_empty y h4).elim
      · exact h3'
    obtain ⟨b', hb'L4, hb'0⟩ := Finset.exists_mem_ne (by omega : 1 < (c4L4 G I K).card) b₀
    obtain ⟨hb'L, z', hz'B4⟩ := mem_c4L4.mp hb'L4
    have hnv1y : ¬G.Adj v₁ y := (hmiss_other b hbL hbb0 y hyBhi).1
    have hnv1z' : ¬G.Adj v₁ z' := (hmiss_other b' hb'L hb'0 z' (mem_c4Bhi.mpr (Or.inl hz'B4))).1
    exact hnv1z' (case4_fact3_no_doubleMiss ht5 hIind hKI hK3 hL4_2 hbL hemp hyB3 hv1SK hnv1y
      hb₀L hbb0.symm hx1B hv1x1 hb'L hz'B4)
  have hL3 : 3 ≤ (I \ K).card := by
    have h := Finset.card_sdiff_add_card_eq_card hKI
    omega
  have her2 : 2 ≤ ((I \ K).erase b₀).card := by
    rw [Finset.card_erase_of_mem hb₀L]
    omega
  obtain ⟨b₂, hb₂er, b₃, hb₃er, hb23⟩ := Finset.one_lt_card.mp (by omega : 1 < ((I \ K).erase b₀).card)
  have hb20 : b₂ ≠ b₀ := (Finset.mem_erase.mp hb₂er).1
  have hb₂L : b₂ ∈ I \ K := (Finset.mem_erase.mp hb₂er).2
  have hb30 : b₃ ≠ b₀ := (Finset.mem_erase.mp hb₃er).1
  have hb₃L : b₃ ∈ I \ K := (Finset.mem_erase.mp hb₃er).2
  obtain ⟨y_a, hyaB4⟩ := hother_L4 b₂ hb₂L hb20
  obtain ⟨y_b, hybB4⟩ := hother_L4 b₃ hb₃L hb30
  have hR3_sees : ∀ {e b z : α}, (e = u₃ ∨ e = v₃) → e ∈ K ∪ c4SK G I K →
      b ∈ I \ K → b ≠ b₀ → z ∈ c4B4 G I K b → G.Adj e z := by
    intro e b z he3 heVH hbL hbb0 hzB4
    rcases Finset.mem_union.mp heVH with heK | heSK
    · exact (mem_indepNbhd.mp ((mem_c4B4.mp hzB4).2 ▸ Finset.mem_insert_of_mem heK)).2.symm
    · by_contra hnez
      have he_mem3 : e ∈ R₃ := by
        rcases he3 with rfl | rfl
        · exact List.head_mem h3
        · exact List.getLast_mem h3
      have he_nev1 : e ≠ v₁ := fun h => hd12_3 v₁ (List.mem_append_left _ (List.getLast_mem h1)) e he_mem3 h.symm
      have he_neu2 : e ≠ u₂ := fun h => hd12_3 u₂ (List.mem_append_right _ (List.head_mem h2)) e he_mem3 h.symm
      have hnev1 : ¬G.Adj v₁ e := n13 v₁ (Or.inr rfl) e he3
      have hneu2 : ¬G.Adj u₂ e := n23 u₂ (Or.inl rfl) e he3
      let J : Finset α := {v₁, u₂, e}
      have hJsub : J ⊆ c4SK G I K := fun x hx => by
        simp only [J, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hJind : G.IsIndepSet (J : Set α) := by
        intro x hx y hy hne hadj
        simp only [J, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        all_goals first
          | exact hne rfl
          | exact hnv1u2 hadj | exact hnv1u2 hadj.symm
          | exact hnev1 hadj | exact hnev1 hadj.symm
          | exact hneu2 hadj | exact hneu2 hadj.symm
      have hJmiss : ∀ q ∈ J, ¬G.Adj q z := fun q hq => by
        simp only [J, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl
        · exact (hmiss_other b hbL hbb0 z (mem_c4Bhi.mpr (Or.inl hzB4))).1
        · exact (hmiss_other b hbL hbb0 z (mem_c4Bhi.mpr (Or.inl hzB4))).2
        · exact hnez
      have hle := case4_alpha_SK_miss_B4 ht5 hIind hImax hKI hbL hzB4 hJsub hJind hJmiss
      have hJ3 : J.card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hv1u2_ne, he_nev1.symm]), Finset.card_pair he_neu2.symm]
      omega
  exact case4_t3_caseI_splice CB hCB_L hCB_B hpart_all hdisj_all h1 h2 h3 hnd hc1 hc2 hc3 hcov
    hb₀L hb₂L hb₃L hb20.symm hb30.symm hb23 hx1B hw1B0 hxw_ne
    (mem_c4Bhi.mpr (Or.inl hyaB4)) (mem_c4Bhi.mpr (Or.inl hybB4))
    hv1x1 hu2w1 (hR3_sees (Or.inl rfl) hu3_VH hb₂L hb20 hyaB4) (hR3_sees (Or.inr rfl) hv3_VH hb₃L hb30 hybB4)

/-- **`t = 3`, Subcase IIa**: `R₃.head` has `|N_B(R₃.head)| = 1` and shares that neighbor with
every endpoint of `R₁` and `R₂`. -/
private lemma case4_t3_caseIIa {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I K : Finset α} (hIind : G.IsIndepSet (I : Set α))
    (hI6 : 6 ≤ I.card) (hKI : K ⊆ I) (hK3 : K.card = 3)
    (hL4_2 : 2 ≤ (c4L4 G I K).card)
    (hBhi_ne : ∀ b ∈ I \ K, (c4Bhi G I K b).Nonempty)
    (CB : CoreBlocks (β := α) G)
    (hCB_L : CB.L = I \ K) (hCB_B : CB.B = c4Bhi G I K)
    (hpart_all : ∀ z : α, z ∈ K ∪ c4SK G I K ∨ z ∈ CB.B_all)
    (hdisj_all : Disjoint (K ∪ c4SK G I K) CB.B_all)
    {R₁ R₂ R₃ : List α} (htrip : Case4GoodTriple G I K R₁ R₂ R₃)
    (hu3_one : ∀ h3 : R₃ ≠ [], (c4NB G I K (R₃.head h3)).card = 1)
    (hinter_v1 : ∀ (h1 : R₁ ≠ []) (h3 : R₃ ≠ []),
      (c4NB G I K (R₁.getLast h1) ∩ c4NB G I K (R₃.head h3)).Nonempty)
    (hinter_u2 : ∀ (h2 : R₂ ≠ []) (h3 : R₃ ≠ []),
      (c4NB G I K (R₂.head h2) ∩ c4NB G I K (R₃.head h3)).Nonempty)
    (hinter_v2 : ∀ (h2 : R₂ ≠ []) (h3 : R₃ ≠ []),
      (c4NB G I K (R₂.getLast h2) ∩ c4NB G I K (R₃.head h3)).Nonempty) :
    HasHamiltonianPath G := by
  obtain ⟨h1, h2, h3, hnd, hc1, hc2, hc3, hcov, _, _, _, _, _, _, _, n13, n23⟩ := htrip
  let v₁ := R₁.getLast h1
  let u₂ := R₂.head h2
  let v₂ := R₂.getLast h2
  let u₃ := R₃.head h3
  have ⟨_, _, hd12_3⟩ := List.nodup_append.mp hnd
  have hu3_VH : u₃ ∈ K ∪ c4SK G I K := (hcov u₃).mp (List.mem_append_right _ (List.head_mem h3))
  have hu3_card1 : (c4NB G I K u₃).card = 1 := hu3_one h3
  obtain ⟨x₄, hx4_eq⟩ := Finset.card_eq_one.mp hu3_card1
  have hx4_in : x₄ ∈ c4NB G I K u₃ := by rw [hx4_eq]; exact Finset.mem_singleton_self x₄
  obtain ⟨hx4U, hu3x4⟩ := mem_c4NB.mp hx4_in
  obtain ⟨b_avoid, hbavL, hx4B⟩ := Finset.mem_biUnion.mp hx4U
  have hu3SK : u₃ ∈ c4SK G I K := by
    rcases Finset.mem_union.mp hu3_VH with hu3K | hu3SK
    · have := c4NB_ge2_of_mem_K hL4_2 hu3K
      omega
    · exact hu3SK
  have hu3_miss_other : ∀ b ∈ I \ K, b ≠ b_avoid → ∀ z ∈ c4Bhi G I K b, ¬G.Adj u₃ z := by
    intro b hbL hne z hzB hu3z
    have hz_in : z ∈ c4NB G I K u₃ := mem_c4NB.mpr ⟨Finset.mem_biUnion.mpr ⟨b, hbL, hzB⟩, hu3z⟩
    rw [hx4_eq] at hz_in
    exact c4Bhi_ne_of_ne_block CB hCB_L hCB_B hbL hbavL hne hzB hx4B (Finset.mem_singleton.mp hz_in)
  -- Every `b ∈ L \ {b_avoid}` has `(c4B4 G I K b).Nonempty` (by Fact 3!).
  have hother_L4 : ∀ b ∈ I \ K, b ≠ b_avoid → (c4B4 G I K b).Nonempty := by
    intro b hbL hne
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    obtain ⟨y, hyBhi⟩ := hBhi_ne b hbL
    have hyB3 : y ∈ c4B3 G I K b := by
      rcases mem_c4Bhi.mp hyBhi with h4 | h3'
      · rw [hemp] at h4
        exact (Finset.notMem_empty y h4).elim
      · exact h3'
    obtain ⟨b', hb'L4, hb'ne⟩ := Finset.exists_mem_ne (by omega : 1 < (c4L4 G I K).card) b_avoid
    obtain ⟨hb'L, z', hz'B4⟩ := mem_c4L4.mp hb'L4
    have hnu3y := hu3_miss_other b hbL hne y hyBhi
    have hnu3z' := hu3_miss_other b' hb'L hb'ne z' (mem_c4Bhi.mpr (Or.inl hz'B4))
    exact hnu3z' (case4_fact3_no_doubleMiss ht5 hIind hKI hK3 hL4_2 hbL hemp hyB3 hu3SK hnu3y
      hbavL hne.symm hx4B hu3x4 hb'L hz'B4)
  have hL3 : 3 ≤ (I \ K).card := by
    have h := Finset.card_sdiff_add_card_eq_card hKI
    omega
  have her2 : 2 ≤ ((I \ K).erase b_avoid).card := by
    rw [Finset.card_erase_of_mem hbavL]
    omega
  obtain ⟨b₁, hb₁er, b₂, hb₂er, hb12⟩ := Finset.one_lt_card.mp (by omega : 1 < ((I \ K).erase b_avoid).card)
  have hb1av : b₁ ≠ b_avoid := (Finset.mem_erase.mp hb₁er).1
  have hb₁L : b₁ ∈ I \ K := (Finset.mem_erase.mp hb₁er).2
  have hb2av : b₂ ≠ b_avoid := (Finset.mem_erase.mp hb₂er).1
  have hb₂L : b₂ ∈ I \ K := (Finset.mem_erase.mp hb₂er).2
  obtain ⟨y, hyB4⟩ := hother_L4 b₁ hb₁L hb1av
  obtain ⟨w₂, hw2B4⟩ := hother_L4 b₂ hb₂L hb2av
  have hsees : ∀ {e b z : α}, e ∈ K ∪ c4SK G I K → e ≠ u₃ → ¬G.Adj e u₃ →
      (c4NB G I K e ∩ c4NB G I K u₃).Nonempty →
      b ∈ I \ K → b ≠ b_avoid → z ∈ c4B4 G I K b → G.Adj e z := by
    intro e b z heVH hene hne3 hinter hbL hne hzB4
    rcases Finset.mem_union.mp heVH with heK | heSK
    · exact (mem_indepNbhd.mp ((mem_c4B4.mp hzB4).2 ▸ Finset.mem_insert_of_mem heK)).2.symm
    · by_contra hnez
      obtain ⟨w, hw⟩ := hinter
      have hw_in : w ∈ c4NB G I K u₃ := (Finset.mem_inter.mp hw).2
      rw [hx4_eq] at hw_in
      have hwx4 : w = x₄ := Finset.mem_singleton.mp hw_in
      have hex4 : G.Adj e x₄ := (mem_c4NB.mp (hwx4 ▸ (Finset.mem_inter.mp hw).1)).2
      have hx4z : G.Adj x₄ z :=
        c4Bhi_adj_of_ne_block CB hCB_L hCB_B hbavL hbL hne.symm hx4B (mem_c4Bhi.mpr (Or.inl hzB4))
      exact case4_fact1 ht5 hIind heSK hu3SK hene hne3 hbavL hbL hne.symm
        hx4B (mem_c4Bhi.mpr (Or.inl hzB4)) hx4z hex4 hu3x4 hnez
        (hu3_miss_other b hbL hne z (mem_c4Bhi.mpr (Or.inl hzB4)))
  have hv1y : G.Adj v₁ y := hsees
    ((hcov v₁).mp (List.mem_append_left _ (List.mem_append_left _ (List.getLast_mem h1))))
    (fun h => hd12_3 v₁ (List.mem_append_left _ (List.getLast_mem h1)) u₃ (List.head_mem h3) h)
    (n13 v₁ (Or.inr rfl) u₃ (Or.inl rfl)) (hinter_v1 h1 h3) hb₁L hb1av hyB4
  have hu2y : G.Adj u₂ y := hsees
    ((hcov u₂).mp (List.mem_append_left _ (List.mem_append_right _ (List.head_mem h2))))
    (fun h => hd12_3 u₂ (List.mem_append_right _ (List.head_mem h2)) u₃ (List.head_mem h3) h)
    (n23 u₂ (Or.inl rfl) u₃ (Or.inl rfl)) (hinter_u2 h2 h3) hb₁L hb1av hyB4
  have hv2w2 : G.Adj v₂ w₂ := hsees
    ((hcov v₂).mp (List.mem_append_left _ (List.mem_append_right _ (List.getLast_mem h2))))
    (fun h => hd12_3 v₂ (List.mem_append_right _ (List.getLast_mem h2)) u₃ (List.head_mem h3) h)
    (n23 v₂ (Or.inr rfl) u₃ (Or.inl rfl)) (hinter_v2 h2 h3) hb₂L hb2av hw2B4
  have hwy : w₂ ≠ y := c4Bhi_ne_of_ne_block CB hCB_L hCB_B hb₂L hb₁L hb12.symm
    (mem_c4Bhi.mpr (Or.inl hw2B4)) (mem_c4Bhi.mpr (Or.inl hyB4))
  have hxy : x₄ ≠ y := c4Bhi_ne_of_ne_block CB hCB_L hCB_B hbavL hb₁L hb1av.symm
    hx4B (mem_c4Bhi.mpr (Or.inl hyB4))
  have hwx : w₂ ≠ x₄ := c4Bhi_ne_of_ne_block CB hCB_L hCB_B hb₂L hbavL hb2av
    (mem_c4Bhi.mpr (Or.inl hw2B4)) hx4B
  exact case4_t3_splice_minus1 CB hCB_L hCB_B hpart_all hdisj_all h1 h2 h3 hnd hc1 hc2 hc3 hcov
    hb₁L hb₂L hbavL (mem_c4Bhi.mpr (Or.inl hyB4)) (mem_c4Bhi.mpr (Or.inl hw2B4)) hx4B
    hwy hxy hwx (fun h => hb12 h.1.symm) hv1y hu2y.symm hv2w2 hu3x4.symm

/-- Helper 1 for `case4_t3_caseIIb`: `N_B(v₂)` and `N_B(u₃)` cannot both be contained in a single
block `B^{hi}(b₀)` while sharing a neighbor `z₀`. -/
private lemma case4_t3_caseIIb_not_both_in_b0 {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I K : Finset α} (hIind : G.IsIndepSet (I : Set α))
    (hI6 : 6 ≤ I.card) (hKI : K ⊆ I) (hK3 : K.card = 3)
    (hL4_2 : 2 ≤ (c4L4 G I K).card)
    (hBhi_ne : ∀ b ∈ I \ K, (c4Bhi G I K b).Nonempty)
    (CB : CoreBlocks (β := α) G) (hCB_L : CB.L = I \ K) (hCB_B : CB.B = c4Bhi G I K)
    {b₀ v₂ u₃ : α} (hb₀L : b₀ ∈ I \ K)
    (hv2_VH : v₂ ∈ K ∪ c4SK G I K) (hu3_VH : u₃ ∈ K ∪ c4SK G I K)
    (hv2u3_ne : v₂ ≠ u₃) (hnv2u3 : ¬G.Adj v₂ u₃)
    (hv2_sub : c4NB G I K v₂ ⊆ c4Bhi G I K b₀) (hu3_sub : c4NB G I K u₃ ⊆ c4Bhi G I K b₀)
    (hinter23 : (c4NB G I K v₂ ∩ c4NB G I K u₃).Nonempty) : False := by
  have hL3 : 3 ≤ (I \ K).card := by
    have h := Finset.card_sdiff_add_card_eq_card hKI
    omega
  have hnotK_sub : ∀ {e : α}, e ∈ K ∪ c4SK G I K → c4NB G I K e ⊆ c4Bhi G I K b₀ → e ∈ c4SK G I K := by
    intro e heVH hesub
    rcases Finset.mem_union.mp heVH with heK | heSK
    · exfalso
      obtain ⟨b', hb'L4, hb'0⟩ := Finset.exists_mem_ne (by omega : 1 < (c4L4 G I K).card) b₀
      obtain ⟨hb'L, z', hz'B4⟩ := mem_c4L4.mp hb'L4
      have hz'_in : z' ∈ c4NB G I K e := mem_c4NB.mpr
        ⟨Finset.mem_biUnion.mpr ⟨b', hb'L, mem_c4Bhi.mpr (Or.inl hz'B4)⟩,
          (mem_indepNbhd.mp ((mem_c4B4.mp hz'B4).2 ▸ Finset.mem_insert_of_mem heK)).2.symm⟩
      exact c4Bhi_ne_of_ne_block CB hCB_L hCB_B hb'L hb₀L hb'0 (mem_c4Bhi.mpr (Or.inl hz'B4)) (hesub hz'_in) rfl
    · exact heSK
  have hv2SK := hnotK_sub hv2_VH hv2_sub
  have hu3SK := hnotK_sub hu3_VH hu3_sub
  obtain ⟨z₀, hz₀⟩ := hinter23
  have hz0_v2 := (Finset.mem_inter.mp hz₀).1
  have hz0_u3 := (Finset.mem_inter.mp hz₀).2
  have hz0B0 : z₀ ∈ c4Bhi G I K b₀ := hv2_sub hz0_v2
  obtain ⟨b', hb'L, hb'0⟩ := Finset.exists_mem_ne (by omega : 1 < (I \ K).card) b₀
  obtain ⟨z', hz'B⟩ := hBhi_ne b' hb'L
  have hz'_not0 : z' ∉ c4Bhi G I K b₀ := fun h =>
    c4Bhi_ne_of_ne_block CB hCB_L hCB_B hb'L hb₀L hb'0 hz'B h rfl
  have hz'U : z' ∈ (I \ K).biUnion (c4Bhi G I K) := Finset.mem_biUnion.mpr ⟨b', hb'L, hz'B⟩
  have hnv2z' : ¬G.Adj v₂ z' := fun h => hz'_not0 (hv2_sub (mem_c4NB.mpr ⟨hz'U, h⟩))
  have hnu3z' : ¬G.Adj u₃ z' := fun h => hz'_not0 (hu3_sub (mem_c4NB.mpr ⟨hz'U, h⟩))
  have hz0z' : G.Adj z₀ z' := c4Bhi_adj_of_ne_block CB hCB_L hCB_B hb₀L hb'L hb'0.symm hz0B0 hz'B
  exact case4_fact1 ht5 hIind hv2SK hu3SK hv2u3_ne hnv2u3 hb₀L hb'L hb'0.symm hz0B0 hz'B hz0z'
    (mem_c4NB.mp hz0_v2).2 (mem_c4NB.mp hz0_u3).2 hnv2z' hnu3z'

/-- Helper 2 for `case4_t3_caseIIb`: `(N_B(v₂)).erase y` and `(N_B(u₃)).erase y` cannot both collapse
to the same singleton `{w}` with `w ∉ B^{hi}(b₀)`. -/
private lemma case4_t3_caseIIb_not_single_w {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I K : Finset α} (hIind : G.IsIndepSet (I : Set α))
    (hI6 : 6 ≤ I.card) (hKI : K ⊆ I) (hK3 : K.card = 3)
    (hL4_2 : 2 ≤ (c4L4 G I K).card)
    (hBhi_ne : ∀ b ∈ I \ K, (c4Bhi G I K b).Nonempty)
    (CB : CoreBlocks (β := α) G) (hCB_L : CB.L = I \ K) (hCB_B : CB.B = c4Bhi G I K)
    {b₀ y w v₂ u₃ : α} (hb₀L : b₀ ∈ I \ K) (hyB0 : y ∈ c4Bhi G I K b₀)
    (hv2_VH : v₂ ∈ K ∪ c4SK G I K) (hu3_VH : u₃ ∈ K ∪ c4SK G I K)
    (hv2u3_ne : v₂ ≠ u₃) (hnv2u3 : ¬G.Adj v₂ u₃)
    (hw2 : w ∈ (c4NB G I K v₂).erase y) (hw3 : w ∈ (c4NB G I K u₃).erase y)
    (hwnot0 : w ∉ c4Bhi G I K b₀)
    (hM2_sub : (c4NB G I K v₂).erase y ⊆ {w}) (hM3_sub : (c4NB G I K u₃).erase y ⊆ {w}) : False := by
  have hL3 : 3 ≤ (I \ K).card := by
    have h := Finset.card_sdiff_add_card_eq_card hKI
    omega
  have hw_NB2 : w ∈ c4NB G I K v₂ := Finset.mem_of_mem_erase hw2
  have hw_NB3 : w ∈ c4NB G I K u₃ := Finset.mem_of_mem_erase hw3
  obtain ⟨b₁, hb₁L, hwB1⟩ := Finset.mem_biUnion.mp (mem_c4NB.mp hw_NB2).1
  have hb10 : b₁ ≠ b₀ := fun h => hwnot0 (h ▸ hwB1)
  have hrem : 0 < (((I \ K).erase b₀).erase b₁).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hb10, hb₁L⟩),
      Finset.card_erase_of_mem hb₀L]
    omega
  obtain ⟨b₂, hb₂er⟩ := Finset.card_pos.mp hrem
  have hb21 : b₂ ≠ b₁ := (Finset.mem_erase.mp hb₂er).1
  have hb20 : b₂ ≠ b₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hb₂er).2).1
  have hb₂L : b₂ ∈ I \ K := (Finset.mem_erase.mp (Finset.mem_erase.mp hb₂er).2).2
  obtain ⟨z₂, hz2B⟩ := hBhi_ne b₂ hb₂L
  have hz2_ney : z₂ ≠ y := c4Bhi_ne_of_ne_block CB hCB_L hCB_B hb₂L hb₀L hb20 hz2B hyB0
  have hz2_new : z₂ ≠ w := c4Bhi_ne_of_ne_block CB hCB_L hCB_B hb₂L hb₁L hb21 hz2B hwB1
  have hz2U : z₂ ∈ (I \ K).biUnion (c4Bhi G I K) := Finset.mem_biUnion.mpr ⟨b₂, hb₂L, hz2B⟩
  have hnv2z2 : ¬G.Adj v₂ z₂ := fun h =>
    hz2_new (Finset.mem_singleton.mp (hM2_sub (Finset.mem_erase.mpr ⟨hz2_ney, mem_c4NB.mpr ⟨hz2U, h⟩⟩)))
  have hnu3z2 : ¬G.Adj u₃ z₂ := fun h =>
    hz2_new (Finset.mem_singleton.mp (hM3_sub (Finset.mem_erase.mpr ⟨hz2_ney, mem_c4NB.mpr ⟨hz2U, h⟩⟩)))
  have hB4_2_emp_of_K : ∀ {a : α}, a ∈ K → (c4NB G I K a).erase y ⊆ {w} → c4B4 G I K b₂ = ∅ := by
    intro a haK haSub
    ext z
    simp only [Finset.notMem_empty, iff_false]
    intro hz4
    have hz_ney : z ≠ y := c4Bhi_ne_of_ne_block CB hCB_L hCB_B hb₂L hb₀L hb20 (mem_c4Bhi.mpr (Or.inl hz4)) hyB0
    have hz_new : z ≠ w := c4Bhi_ne_of_ne_block CB hCB_L hCB_B hb₂L hb₁L hb21 (mem_c4Bhi.mpr (Or.inl hz4)) hwB1
    have haz : G.Adj a z := (mem_indepNbhd.mp ((mem_c4B4.mp hz4).2 ▸ Finset.mem_insert_of_mem haK)).2.symm
    have hzNB : z ∈ c4NB G I K a :=
      mem_c4NB.mpr ⟨Finset.mem_biUnion.mpr ⟨b₂, hb₂L, mem_c4Bhi.mpr (Or.inl hz4)⟩, haz⟩
    exact hz_new (Finset.mem_singleton.mp (haSub (Finset.mem_erase.mpr ⟨hz_ney, hzNB⟩)))
  rcases Finset.mem_union.mp hv2_VH with hv2K | hv2SK <;> rcases Finset.mem_union.mp hu3_VH with hu3K | hu3SK
  · have hB4_emp := hB4_2_emp_of_K hv2K hM2_sub
    have hz2B3 : z₂ ∈ c4B3 G I K b₂ := by
      rcases mem_c4Bhi.mp hz2B with h4 | h3'
      · rw [hB4_emp] at h4; exact (Finset.notMem_empty z₂ h4).elim
      · exact h3'
    obtain ⟨_, a_miss, _, _, hMyK_eq⟩ := c4B3_miss_K hK3 hb₂L hz2B3
    have hv2_eq : v₂ = a_miss := by
      by_contra hne
      have hm : v₂ ∈ indepNbhd G I z₂ ∩ K := by rw [hMyK_eq]; exact Finset.mem_erase.mpr ⟨hne, hv2K⟩
      exact hnv2z2 (mem_indepNbhd.mp (Finset.mem_inter.mp hm).1).2.symm
    have hu3_eq : u₃ = a_miss := by
      by_contra hne
      have hm : u₃ ∈ indepNbhd G I z₂ ∩ K := by rw [hMyK_eq]; exact Finset.mem_erase.mpr ⟨hne, hu3K⟩
      exact hnu3z2 (mem_indepNbhd.mp (Finset.mem_inter.mp hm).1).2.symm
    exact hv2u3_ne (hv2_eq.trans hu3_eq.symm)
  · have hB4_emp := hB4_2_emp_of_K hv2K hM2_sub
    have hz2B3 : z₂ ∈ c4B3 G I K b₂ := by
      rcases mem_c4Bhi.mp hz2B with h4 | h3'
      · rw [hB4_emp] at h4; exact (Finset.notMem_empty z₂ h4).elim
      · exact h3'
    have hv2_notM : v₂ ∉ indepNbhd G I z₂ := fun hm => hnv2z2 (mem_indepNbhd.mp hm).2.symm
    have hm := case4_fact3_amiss ht5 hIind hKI hK3 hL4_2 hb₂L hB4_emp hz2B3 hv2K hv2_notM
      hu3SK hnu3z2 hb₁L hb21.symm hwB1 (mem_c4NB.mp hw_NB3).2
    exact hnv2u3 (mem_indepNbhd.mp hm).2.symm
  · have hB4_emp := hB4_2_emp_of_K hu3K hM3_sub
    have hz2B3 : z₂ ∈ c4B3 G I K b₂ := by
      rcases mem_c4Bhi.mp hz2B with h4 | h3'
      · rw [hB4_emp] at h4; exact (Finset.notMem_empty z₂ h4).elim
      · exact h3'
    have hu3_notM : u₃ ∉ indepNbhd G I z₂ := fun hm => hnu3z2 (mem_indepNbhd.mp hm).2.symm
    have hm := case4_fact3_amiss ht5 hIind hKI hK3 hL4_2 hb₂L hB4_emp hz2B3 hu3K hu3_notM
      hv2SK hnv2z2 hb₁L hb21.symm hwB1 (mem_c4NB.mp hw_NB2).2
    exact hnv2u3 (mem_indepNbhd.mp hm).2
  · have hwz2 : G.Adj w z₂ := c4Bhi_adj_of_ne_block CB hCB_L hCB_B hb₁L hb₂L hb21.symm hwB1 hz2B
    exact case4_fact1 ht5 hIind hv2SK hu3SK hv2u3_ne hnv2u3 hb₁L hb₂L hb21.symm hwB1 hz2B hwz2
      (mem_c4NB.mp hw_NB2).2 (mem_c4NB.mp hw_NB3).2 hnv2z2 hnu3z2

/-- **`t = 3`, Subcase IIb**: Every endpoint of `R₁, R₂, R₃` has `2 ≤ |N_B(e)|`, and cross-path
endpoints share common neighbors in `B^{hi}`. -/
private lemma case4_t3_caseIIb {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I K : Finset α} (hIind : G.IsIndepSet (I : Set α))
    (hI6 : 6 ≤ I.card) (hKI : K ⊆ I) (hK3 : K.card = 3)
    (hL4_2 : 2 ≤ (c4L4 G I K).card)
    (hBhi_ne : ∀ b ∈ I \ K, (c4Bhi G I K b).Nonempty)
    (CB : CoreBlocks (β := α) G)
    (hCB_L : CB.L = I \ K) (hCB_B : CB.B = c4Bhi G I K)
    (hpart_all : ∀ z : α, z ∈ K ∪ c4SK G I K ∨ z ∈ CB.B_all)
    (hdisj_all : Disjoint (K ∪ c4SK G I K) CB.B_all)
    {R₁ R₂ R₃ : List α} (htrip : Case4GoodTriple G I K R₁ R₂ R₃)
    (hinter12 : ∀ (h1 : R₁ ≠ []) (h2 : R₂ ≠ []),
      (c4NB G I K (R₁.getLast h1) ∩ c4NB G I K (R₂.head h2)).Nonempty)
    (hinter23 : ∀ (h2 : R₂ ≠ []) (h3 : R₃ ≠ []),
      (c4NB G I K (R₂.getLast h2) ∩ c4NB G I K (R₃.head h3)).Nonempty)
    (hge2_v2 : ∀ h2 : R₂ ≠ [], 2 ≤ (c4NB G I K (R₂.getLast h2)).card)
    (hge2_u3 : ∀ h3 : R₃ ≠ [], 2 ≤ (c4NB G I K (R₃.head h3)).card) :
    HasHamiltonianPath G := by
  obtain ⟨h1, h2, h3, hnd, hc1, hc2, hc3, hcov, _, _, _, _, _, _, _, _, n23⟩ := htrip
  let v₁ := R₁.getLast h1
  let u₂ := R₂.head h2
  let v₂ := R₂.getLast h2
  let u₃ := R₃.head h3
  have ⟨_, _, hd12_3⟩ := List.nodup_append.mp hnd
  have hv2_VH : v₂ ∈ K ∪ c4SK G I K := (hcov v₂).mp (List.mem_append_left _ (List.mem_append_right _ (List.getLast_mem h2)))
  have hu3_VH : u₃ ∈ K ∪ c4SK G I K := (hcov u₃).mp (List.mem_append_right _ (List.head_mem h3))
  have hv2u3_ne : v₂ ≠ u₃ := fun h => hd12_3 v₂ (List.mem_append_right _ (List.getLast_mem h2)) u₃ (List.head_mem h3) h
  have hnv2u3 : ¬G.Adj v₂ u₃ := n23 v₂ (Or.inr rfl) u₃ (Or.inl rfl)
  obtain ⟨y, hy12⟩ := hinter12 h1 h2
  have hy_v1 : y ∈ c4NB G I K v₁ := (Finset.mem_inter.mp hy12).1
  have hy_u2 : y ∈ c4NB G I K u₂ := (Finset.mem_inter.mp hy12).2
  obtain ⟨b₀, hb₀L, hyB0⟩ := Finset.mem_biUnion.mp (mem_c4NB.mp hy_v1).1
  let M₂ : Finset α := (c4NB G I K v₂).erase y
  let M₃ : Finset α := (c4NB G I K u₃).erase y
  have hM2ne : M₂.Nonempty := Finset.card_pos.mp (by
    have hsub : c4NB G I K v₂ ⊆ insert y M₂ := fun z hz => by
      by_cases hzy : z = y
      · rw [hzy]; exact Finset.mem_insert_self y M₂
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzy, hz⟩)
    have h1' := Finset.card_le_card hsub
    have h2' := Finset.card_insert_le y M₂
    have h3' := hge2_v2 h2
    dsimp only [v₂] at h1'; omega)
  have hM3ne : M₃.Nonempty := Finset.card_pos.mp (by
    have hsub : c4NB G I K u₃ ⊆ insert y M₃ := fun z hz => by
      by_cases hzy : z = y
      · rw [hzy]; exact Finset.mem_insert_self y M₃
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzy, hz⟩)
    have h1' := Finset.card_le_card hsub
    have h2' := Finset.card_insert_le y M₃
    have h3' := hge2_u3 h3
    dsimp only [u₃] at h1'; omega)
  have hex_pair : ∃ w₂ ∈ M₂, ∃ x₄ ∈ M₃, w₂ ≠ x₄ ∧ ¬(w₂ ∈ c4Bhi G I K b₀ ∧ x₄ ∈ c4Bhi G I K b₀) := by
    by_contra hnone
    have hsame_b0 : ∀ w₂ ∈ M₂, ∀ x₄ ∈ M₃, w₂ ≠ x₄ → w₂ ∈ c4Bhi G I K b₀ ∧ x₄ ∈ c4Bhi G I K b₀ :=
      fun w₂ hw2 x₄ hx4 hne => by
        by_contra hnot
        exact hnone ⟨w₂, hw2, x₄, hx4, hne, hnot⟩
    by_cases hsub0 : M₂ ⊆ c4Bhi G I K b₀ ∧ M₃ ⊆ c4Bhi G I K b₀
    · have hNB_sub : ∀ {e : α}, (c4NB G I K e).erase y ⊆ c4Bhi G I K b₀ → c4NB G I K e ⊆ c4Bhi G I K b₀ := by
        intro e hsub z hz
        by_cases hzy : z = y
        · rw [hzy]; exact hyB0
        · exact hsub (Finset.mem_erase.mpr ⟨hzy, hz⟩)
      exact case4_t3_caseIIb_not_both_in_b0 ht5 hIind hI6 hKI hK3 hL4_2 hBhi_ne CB hCB_L hCB_B
        hb₀L hv2_VH hu3_VH hv2u3_ne hnv2u3 (hNB_sub hsub0.1) (hNB_sub hsub0.2) (hinter23 h2 h3)
    · have hex_w : ∃ w, w ∈ M₂ ∧ w ∈ M₃ ∧ w ∉ c4Bhi G I K b₀ ∧ M₂ ⊆ {w} ∧ M₃ ⊆ {w} := by
        by_cases h2sub : M₂ ⊆ c4Bhi G I K b₀
        · have h3not : ¬M₃ ⊆ c4Bhi G I K b₀ := fun h3sub => hsub0 ⟨h2sub, h3sub⟩
          obtain ⟨w, hw3, hwnot0⟩ := Finset.not_subset.mp h3not
          have hM2_sub : M₂ ⊆ {w} := fun a ha => by
            rw [Finset.mem_singleton]
            by_contra haw
            exact hwnot0 (hsame_b0 a ha w hw3 haw).2
          obtain ⟨a₀, ha₀2⟩ := hM2ne
          have ha0w : a₀ = w := Finset.mem_singleton.mp (hM2_sub ha₀2)
          have hw2 : w ∈ M₂ := by rw [← ha0w]; exact ha₀2
          have hM3_sub : M₃ ⊆ {w} := fun b hb => by
            rw [Finset.mem_singleton]
            by_contra hbw
            exact hwnot0 (hsame_b0 w hw2 b hb (Ne.symm hbw)).1
          exact ⟨w, hw2, hw3, hwnot0, hM2_sub, hM3_sub⟩
        · obtain ⟨w, hw2, hwnot0⟩ := Finset.not_subset.mp h2sub
          have hM3_sub : M₃ ⊆ {w} := fun b hb => by
            rw [Finset.mem_singleton]
            by_contra hbw
            exact hwnot0 (hsame_b0 w hw2 b hb (Ne.symm hbw)).1
          obtain ⟨b_0, hb_03⟩ := hM3ne
          have hb0w : b_0 = w := Finset.mem_singleton.mp (hM3_sub hb_03)
          have hw3 : w ∈ M₃ := by rw [← hb0w]; exact hb_03
          have hM2_sub : M₂ ⊆ {w} := fun a ha => by
            rw [Finset.mem_singleton]
            by_contra haw
            exact hwnot0 (hsame_b0 a ha w hw3 haw).2
          exact ⟨w, hw2, hw3, hwnot0, hM2_sub, hM3_sub⟩
      obtain ⟨w, hw2, hw3, hwnot0, hM2_sub, hM3_sub⟩ := hex_w
      exact case4_t3_caseIIb_not_single_w ht5 hIind hI6 hKI hK3 hL4_2 hBhi_ne CB hCB_L hCB_B
        hb₀L hyB0 hv2_VH hu3_VH hv2u3_ne hnv2u3 hw2 hw3 hwnot0 hM2_sub hM3_sub
  obtain ⟨w₂, hw2M2, x₄, hx4M3, hwx, hnot_both0⟩ := hex_pair
  have hwy : w₂ ≠ y := (Finset.mem_erase.mp hw2M2).1
  have hw2NB : w₂ ∈ c4NB G I K v₂ := (Finset.mem_erase.mp hw2M2).2
  have hxy : x₄ ≠ y := (Finset.mem_erase.mp hx4M3).1
  have hx4NB : x₄ ∈ c4NB G I K u₃ := (Finset.mem_erase.mp hx4M3).2
  obtain ⟨b_w, hbwL, hw2B⟩ := Finset.mem_biUnion.mp (mem_c4NB.mp hw2NB).1
  obtain ⟨b_x, hbxL, hx4B⟩ := Finset.mem_biUnion.mp (mem_c4NB.mp hx4NB).1
  have hnot_both : ¬(b_w = b₀ ∧ b_x = b₀) := fun ⟨h1', h2'⟩ => hnot_both0 ⟨h1' ▸ hw2B, h2' ▸ hx4B⟩
  exact case4_t3_splice_minus1 CB hCB_L hCB_B hpart_all hdisj_all h1 h2 h3 hnd hc1 hc2 hc3 hcov
    hb₀L hbwL hbxL hyB0 hw2B hx4B hwy hxy hwx hnot_both
    (mem_c4NB.mp hy_v1).2 (mem_c4NB.mp hy_u2).2.symm (mem_c4NB.mp hw2NB).2 (mem_c4NB.mp hx4NB).2.symm

private lemma inter_nonempty_of_not_disjoint {α : Type*} [DecidableEq α] {S T : Finset α}
    (h : ¬Disjoint S T) : (S ∩ T).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  exact h (Finset.disjoint_iff_inter_eq_empty.mpr hemp)

/-- Complete `t = 3` dispatcher: exhaustively splits into Case I, Subcase IIa, and Subcase IIb. -/
private lemma case4_t3_dispatch {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I K : Finset α} (hIind : G.IsIndepSet (I : Set α))
    (hImax : ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ I.card)
    (hI6 : 6 ≤ I.card) (hKI : K ⊆ I) (hK3 : K.card = 3)
    (hL4_2 : 2 ≤ (c4L4 G I K).card)
    (hBhi_ne : ∀ b ∈ I \ K, (c4Bhi G I K b).Nonempty)
    (CB : CoreBlocks (β := α) G)
    (hCB_L : CB.L = I \ K) (hCB_B : CB.B = c4Bhi G I K)
    (hpart_all : ∀ z : α, z ∈ K ∪ c4SK G I K ∨ z ∈ CB.B_all)
    (hdisj_all : Disjoint (K ∪ c4SK G I K) CB.B_all)
    {R₁ R₂ R₃ : List α} (htrip : Case4GoodTriple G I K R₁ R₂ R₃) :
    HasHamiltonianPath G := by
  have htry_pair : ∀ {A B C : List α}, Case4GoodTriple G I K A B C →
      (∀ (hA : A ≠ []) (hB : B ≠ []),
        (c4NB G I K (A.head hA) ∩ c4NB G I K (B.head hB)).Nonempty ∧
        (c4NB G I K (A.head hA) ∩ c4NB G I K (B.getLast hB)).Nonempty ∧
        (c4NB G I K (A.getLast hA) ∩ c4NB G I K (B.head hB)).Nonempty ∧
        (c4NB G I K (A.getLast hA) ∩ c4NB G I K (B.getLast hB)).Nonempty) ∨
      HasHamiltonianPath G := by
    intro A B C htr
    have ⟨hA0, hB0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := htr
    by_cases h1 : Disjoint (c4NB G I K (A.getLast hA0)) (c4NB G I K (B.head hB0))
    · exact Or.inr (case4_t3_caseI ht5 hIind hImax hI6 hKI hK3 hL4_2 hBhi_ne
        CB hCB_L hCB_B hpart_all hdisj_all htr (fun _ _ => h1))
    · by_cases h2 : Disjoint (c4NB G I K (A.head hA0)) (c4NB G I K (B.head hB0))
      · exact Or.inr (case4_t3_caseI ht5 hIind hImax hI6 hKI hK3 hL4_2 hBhi_ne
          CB hCB_L hCB_B hpart_all hdisj_all (case4GoodTriple_rev1 htr)
          (fun _ _ => by rw [List.getLast_reverse]; exact h2))
      · by_cases h3 : Disjoint (c4NB G I K (A.getLast hA0)) (c4NB G I K (B.getLast hB0))
        · exact Or.inr (case4_t3_caseI ht5 hIind hImax hI6 hKI hK3 hL4_2 hBhi_ne
            CB hCB_L hCB_B hpart_all hdisj_all (case4GoodTriple_rev2 htr)
            (fun _ _ => by rw [List.head_reverse]; exact h3))
        · by_cases h4 : Disjoint (c4NB G I K (A.head hA0)) (c4NB G I K (B.getLast hB0))
          · exact Or.inr (case4_t3_caseI ht5 hIind hImax hI6 hKI hK3 hL4_2 hBhi_ne
              CB hCB_L hCB_B hpart_all hdisj_all (case4GoodTriple_rev2 (case4GoodTriple_rev1 htr))
              (fun _ _ => by rw [List.getLast_reverse, List.head_reverse]; exact h4))
          · exact Or.inl (fun _ _ => ⟨inter_nonempty_of_not_disjoint h2,
              inter_nonempty_of_not_disjoint h4, inter_nonempty_of_not_disjoint h1,
              inter_nonempty_of_not_disjoint h3⟩)
  rcases htry_pair htrip with h12 | hp
  · rcases htry_pair (case4GoodTriple_swap23 htrip) with h13 | hp
    · rcases htry_pair (case4GoodTriple_swap23 (case4GoodTriple_swap12 htrip)) with h23 | hp
      · have ⟨h1, h2, h3, _, _, _, _, _, _, _, _, g2l, g3h, _, _, _, _⟩ := htrip
        by_cases hc3h : (c4NB G I K (R₃.head h3)).card = 1
        · exact case4_t3_caseIIa ht5 hIind hI6 hKI hK3 hL4_2 hBhi_ne
            CB hCB_L hCB_B hpart_all hdisj_all htrip (fun _ => hc3h)
            (fun _ _ => (h13 h1 h3).2.2.1) (fun _ _ => (h23 h2 h3).1) (fun _ _ => (h23 h2 h3).2.2.1)
        · by_cases hc3l : (c4NB G I K (R₃.getLast h3)).card = 1
          · exact case4_t3_caseIIa ht5 hIind hI6 hKI hK3 hL4_2 hBhi_ne
              CB hCB_L hCB_B hpart_all hdisj_all (case4GoodTriple_rev3 htrip)
              (fun _ => by rw [List.head_reverse]; exact hc3l)
              (fun _ _ => by rw [List.head_reverse]; exact (h13 h1 h3).2.2.2)
              (fun _ _ => by rw [List.head_reverse]; exact (h23 h2 h3).2.1)
              (fun _ _ => by rw [List.head_reverse]; exact (h23 h2 h3).2.2.2)
          · by_cases hc2h : (c4NB G I K (R₂.head h2)).card = 1
            · exact case4_t3_caseIIa ht5 hIind hI6 hKI hK3 hL4_2 hBhi_ne
                CB hCB_L hCB_B hpart_all hdisj_all (case4GoodTriple_swap23 htrip)
                (fun _ => hc2h)
                (fun _ _ => (h12 h1 h2).2.2.1)
                (fun _ _ => by rw [Finset.inter_comm]; exact (h23 h2 h3).1)
                (fun _ _ => by rw [Finset.inter_comm]; exact (h23 h2 h3).2.1)
            · by_cases hc2l : (c4NB G I K (R₂.getLast h2)).card = 1
              · exact case4_t3_caseIIa ht5 hIind hI6 hKI hK3 hL4_2 hBhi_ne
                  CB hCB_L hCB_B hpart_all hdisj_all (case4GoodTriple_rev3 (case4GoodTriple_swap23 htrip))
                  (fun _ => by rw [List.head_reverse]; exact hc2l)
                  (fun _ _ => by rw [List.head_reverse]; exact (h12 h1 h2).2.2.2)
                  (fun _ _ => by rw [List.head_reverse, Finset.inter_comm]; exact (h23 h2 h3).2.2.1)
                  (fun _ _ => by rw [List.head_reverse, Finset.inter_comm]; exact (h23 h2 h3).2.2.2)
              · by_cases hc1h : (c4NB G I K (R₁.head h1)).card = 1
                · exact case4_t3_caseIIa ht5 hIind hI6 hKI hK3 hL4_2 hBhi_ne
                    CB hCB_L hCB_B hpart_all hdisj_all (case4GoodTriple_swap23 (case4GoodTriple_swap12 htrip))
                    (fun _ => hc1h)
                    (fun _ _ => by rw [Finset.inter_comm]; exact (h12 h1 h2).2.1)
                    (fun _ _ => by rw [Finset.inter_comm]; exact (h13 h1 h3).1)
                    (fun _ _ => by rw [Finset.inter_comm]; exact (h13 h1 h3).2.1)
                · by_cases hc1l : (c4NB G I K (R₁.getLast h1)).card = 1
                  · exact case4_t3_caseIIa ht5 hIind hI6 hKI hK3 hL4_2 hBhi_ne
                      CB hCB_L hCB_B hpart_all hdisj_all
                      (case4GoodTriple_rev3 (case4GoodTriple_swap23 (case4GoodTriple_swap12 htrip)))
                      (fun _ => by rw [List.head_reverse]; exact hc1l)
                      (fun _ _ => by rw [List.head_reverse, Finset.inter_comm]; exact (h12 h1 h2).2.2.2)
                      (fun _ _ => by rw [List.head_reverse, Finset.inter_comm]; exact (h13 h1 h3).2.2.1)
                      (fun _ _ => by rw [List.head_reverse, Finset.inter_comm]; exact (h13 h1 h3).2.2.2)
                  · have h2l_pos : 0 < (c4NB G I K (R₂.getLast h2)).card := Finset.card_pos.mpr g2l
                    have h3h_pos : 0 < (c4NB G I K (R₃.head h3)).card := Finset.card_pos.mpr g3h
                    exact case4_t3_caseIIb ht5 hIind hI6 hKI hK3 hL4_2 hBhi_ne
                      CB hCB_L hCB_B hpart_all hdisj_all htrip
                      (fun _ _ => (h12 h1 h2).2.2.1) (fun _ _ => (h23 h2 h3).2.2.1)
                      (fun _ => by omega) (fun _ => by omega)
      · exact hp
    · exact hp
  · exact hp

/-- Splicing closure for the `t = 2` case of `case4_oneCluster_hasHamiltonianPath`. -/
private lemma case4_oneCluster_t2 {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I K : Finset α} (hIind : G.IsIndepSet (I : Set α))
    (hI6 : 6 ≤ I.card) (hKI : K ⊆ I) (hK3 : K.card = 3)
    (hL4_2 : 2 ≤ (c4L4 G I K).card)
    (hBhi_ne : ∀ b ∈ I \ K, (c4Bhi G I K b).Nonempty)
    (CB : CoreBlocks (β := α) G)
    (hCB_L : CB.L = I \ K) (hCB_B : CB.B = c4Bhi G I K)
    (hpart_all : ∀ z : α, z ∈ K ∪ c4SK G I K ∨ z ∈ CB.B_all)
    (hdisj_all : Disjoint (K ∪ c4SK G I K) CB.B_all)
    {R₁ R₂ : List α} (hPsGood : Case4GoodCover G I K [R₁, R₂])
    (hPsMin : ∀ Q : List (List α), Case4GoodCover G I K Q → 2 ≤ Q.length) :
    HasHamiltonianPath G := by
  obtain ⟨hnd, hcov, hpr⟩ := hPsGood
  obtain ⟨h1, hc1, hR1h, ⟨x₁_0, hx1_0U, hv1x1_0⟩⟩ := hpr R₁ List.mem_cons_self
  obtain ⟨h2, hc2, ⟨x₂_0, hx2_0U, hu2x2_0⟩, hR2l⟩ := hpr R₂ (List.mem_cons_of_mem _ List.mem_cons_self)
  have h12nd : (R₁ ++ R₂).Nodup := by simpa using hnd
  have ⟨h1nd, h2nd, hd12⟩ := List.nodup_append.mp h12nd
  have h12cov : ∀ z, z ∈ R₁ ++ R₂ ↔ z ∈ K ∪ c4SK G I K := fun z => by simpa using hcov z
  let v₁ := R₁.getLast h1
  let u₂ := R₂.head h2
  have hv1u2_ne : v₁ ≠ u₂ := fun h => hd12 v₁ (List.getLast_mem h1) u₂ (List.head_mem h2) h
  have hnv1u2 : ¬G.Adj v₁ u₂ := by
    intro hadj
    have hflat : [R₁ ++ R₂].flatten = [R₁, R₂].flatten := by simp
    have hgood1 : Case4GoodCover G I K [R₁ ++ R₂] := by
      refine ⟨by rw [hflat]; exact hnd, fun z => by rw [hflat]; exact hcov z, fun P hP => ?_⟩
      rw [List.mem_singleton.mp hP]
      refine ⟨List.append_ne_nil_of_left_ne_nil h1 R₂,
        isChain_append_adj_of hc1 hc2 (fun _ _ => hadj), ?_, ?_⟩
      · rw [List.head_append_of_ne_nil h1]; exact hR1h
      · rw [List.getLast_append_of_ne_nil _ h2]; exact hR2l
    have hle := hPsMin [R₁ ++ R₂] hgood1
    simp only [List.length_cons, List.length_nil] at hle
    omega
  have hex_diff : ∃ x₁ ∈ c4NB G I K v₁, ∃ x₂ ∈ c4NB G I K u₂, x₁ ≠ x₂ := by
    by_contra hnone
    have hsame : ∀ x₁ ∈ c4NB G I K v₁, ∀ x₂ ∈ c4NB G I K u₂, x₁ = x₂ := fun x₁ h1' x₂ h2' => by
      by_contra hne
      exact hnone ⟨x₁, h1', x₂, h2', hne⟩
    have hx1_in : x₁_0 ∈ c4NB G I K v₁ := mem_c4NB.mpr ⟨hx1_0U, hv1x1_0⟩
    have hx2_in : x₂_0 ∈ c4NB G I K u₂ := mem_c4NB.mpr ⟨hx2_0U, hu2x2_0⟩
    have hx12eq : x₁_0 = x₂_0 := hsame x₁_0 hx1_in x₂_0 hx2_in
    have hv1_sub : c4NB G I K v₁ ⊆ {x₁_0} := fun w hw =>
      Finset.mem_singleton.mpr ((hsame w hw x₂_0 hx2_in).trans hx12eq.symm)
    have hu2_sub : c4NB G I K u₂ ⊆ {x₁_0} := fun w hw =>
      Finset.mem_singleton.mpr (hsame x₁_0 hx1_in w hw).symm
    have hv1_le1 : (c4NB G I K v₁).card ≤ 1 := by
      have := Finset.card_le_card hv1_sub
      simpa using this
    have hu2_le1 : (c4NB G I K u₂).card ≤ 1 := by
      have := Finset.card_le_card hu2_sub
      simpa using this
    have hv1SK : v₁ ∈ c4SK G I K := by
      rcases Finset.mem_union.mp ((h12cov v₁).mp (List.mem_append_left _ (List.getLast_mem h1))) with hK | hSK
      · have := c4NB_ge2_of_mem_K hL4_2 hK
        omega
      · exact hSK
    have hu2SK : u₂ ∈ c4SK G I K := by
      rcases Finset.mem_union.mp ((h12cov u₂).mp (List.mem_append_right _ (List.head_mem h2))) with hK | hSK
      · have := c4NB_ge2_of_mem_K hL4_2 hK
        omega
      · exact hSK
    obtain ⟨b₀, hb₀L, hx1B⟩ := Finset.mem_biUnion.mp hx1_0U
    have hL3 : 3 ≤ (I \ K).card := by
      have h := Finset.card_sdiff_add_card_eq_card hKI
      omega
    obtain ⟨b', hb'L, hb'0⟩ := Finset.exists_mem_ne (by omega : 1 < (I \ K).card) b₀
    obtain ⟨z', hz'B⟩ := hBhi_ne b' hb'L
    have hz'_ne : z' ≠ x₁_0 := c4Bhi_ne_of_ne_block CB hCB_L hCB_B hb'L hb₀L hb'0 hz'B hx1B
    have hz'U : z' ∈ (I \ K).biUnion (c4Bhi G I K) := Finset.mem_biUnion.mpr ⟨b', hb'L, hz'B⟩
    have hnv1z' : ¬G.Adj v₁ z' := fun h => hz'_ne (Finset.mem_singleton.mp (hv1_sub (mem_c4NB.mpr ⟨hz'U, h⟩)))
    have hnu2z' : ¬G.Adj u₂ z' := fun h => hz'_ne (Finset.mem_singleton.mp (hu2_sub (mem_c4NB.mpr ⟨hz'U, h⟩)))
    have hx1z' : G.Adj x₁_0 z' := c4Bhi_adj_of_ne_block CB hCB_L hCB_B hb₀L hb'L hb'0.symm hx1B hz'B
    have hu2x1_0 : G.Adj u₂ x₁_0 := by rw [hx12eq]; exact hu2x2_0
    exact case4_fact1 ht5 hIind hv1SK hu2SK hv1u2_ne hnv1u2 hb₀L hb'L hb'0.symm hx1B hz'B hx1z'
      hv1x1_0 hu2x1_0 hnv1z' hnu2z'
  obtain ⟨x₁, hx1NB, x₂, hx2NB, hx12⟩ := hex_diff
  obtain ⟨b₁, hb₁L, hx1B⟩ := Finset.mem_biUnion.mp (mem_c4NB.mp hx1NB).1
  obtain ⟨b₂, hb₂L, hx2B⟩ := Finset.mem_biUnion.mp (mem_c4NB.mp hx2NB).1
  obtain ⟨PB, hPB, hPBnd, hPBch, hPBmem, hPBh, hPBl⟩ :=
    CB.ham_path_B_all_pin2 (by rw [hCB_L]; exact hb₁L) (by rw [hCB_L]; exact hb₂L)
      (by rw [hCB_B]; exact hx1B) (by rw [hCB_B]; exact hx2B) hx12
  let Q := (R₁ ++ PB) ++ R₂
  have hQnd : Q.Nodup := by
    have hL : (R₁ ++ PB).Nodup := List.nodup_append.mpr ⟨h1nd, hPBnd, fun a ha b hb hab => by
      rw [← hab] at hb
      exact Finset.disjoint_left.mp hdisj_all ((h12cov a).mp (List.mem_append_left _ ha)) ((hPBmem a).mp hb)⟩
    refine List.nodup_append.mpr ⟨hL, h2nd, fun a ha b hb hab => ?_⟩
    rw [← hab] at hb
    rcases List.mem_append.mp ha with ha1 | haP
    · exact hd12 a ha1 a hb rfl
    · exact Finset.disjoint_left.mp hdisj_all ((h12cov a).mp (List.mem_append_right _ hb)) ((hPBmem a).mp haP)
  have hQch : Q.IsChain G.Adj := by
    have hLch : (R₁ ++ PB).IsChain G.Adj :=
      isChain_append_adj_of hc1 hPBch (fun _ _ => by rw [hPBh]; exact (mem_c4NB.mp hx1NB).2)
    refine isChain_append_adj_of hLch hc2 (fun _ _ => ?_)
    rw [List.getLast_append_of_ne_nil _ hPB, hPBl]
    exact (mem_c4NB.mp hx2NB).2.symm
  have hQcov : ∀ z : α, z ∈ Q := fun z => by
    rcases hpart_all z with hzVH | hzB
    · rcases List.mem_append.mp ((h12cov z).mpr hzVH) with hz1 | hz2
      · exact List.mem_append_left _ (List.mem_append_left _ hz1)
      · exact List.mem_append_right _ hz2
    · exact List.mem_append_left _ (List.mem_append_right _ ((hPBmem z).mpr hzB))
  exact hasHamiltonianPath_of_chain Q hQnd hQch hQcov

/-- **Step 3.2B (1-Cluster 3-Core)**: When all cross-block pairs in `S₄` are adjacent, direct
splicing of a minimum good-endpoint path cover of `K ∪ S_K` with `CoreBlocks` on `L` yields
`HasHamiltonianPath G`. -/
private theorem case4_oneCluster_hasHamiltonianPath
    {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α)
    (h3 : 3 ≤ vertexConnectivity G)
    (ht5 : largestInducedTreeSize G ≤ 5)
    {I K : Finset α} (hIind : G.IsIndepSet (I : Set α))
    (hImax : ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ I.card)
    (hI6 : 6 ≤ I.card) (hKI : K ⊆ I) (hK3 : K.card = 3)
    (hS4_core : ∀ z : α, z ∉ I → (indepNbhd G I z).card = 4 → K ⊆ indepNbhd G I z)
    (hL4_2 : 2 ≤ (c4L4 G I K).card)
    (hno_multiL : ∀ v : α, v ∉ I → (indepNbhd G I v ∩ (I \ K)).card ≤ 1)
    (hBhi_ne : ∀ b ∈ I \ K, (c4Bhi G I K b).Nonempty)
    (hcross4 : ∀ b₁ ∈ I \ K, ∀ b₂ ∈ I \ K, b₁ ≠ b₂ →
      ∀ z₁ ∈ c4B4 G I K b₁, ∀ z₂ ∈ c4B4 G I K b₂, G.Adj z₁ z₂) :
    HasHamiltonianPath G := by
  have : Nonempty α := by
    obtain ⟨a, _⟩ := Finset.card_pos.mp (by omega : 0 < K.card)
    exact ⟨a⟩
  let CB : CoreBlocks (β := α) G :=
    case4_oneCluster_coreBlocks G h3 ht5 hIind hImax hI6 hKI hK3 hS4_core hL4_2 hno_multiL hBhi_ne hcross4
  have hCB_L : CB.L = I \ K := rfl
  have hCB_B : CB.B = c4Bhi G I K := rfl
  have hCB_C : CB.C = fun b => insert b (c4S1 G I b) := rfl
  have hCB_Ball : CB.B_all = (I \ K).biUnion (c4U G I K) := by
    ext z
    simp only [CoreBlocks.B_all, CoreBlocks.U, hCB_L, hCB_B, hCB_C, c4U, Finset.mem_biUnion]
  have ⟨hpartG, _, _, hVHdisj⟩ :=
    case4_vertex_partition ht5 hIind hImax hKI hK3 hS4_core hL4_2 hno_multiL
  have hpart_all : ∀ z : α, z ∈ K ∪ c4SK G I K ∨ z ∈ CB.B_all := fun z => by
    rw [hCB_Ball]
    rcases hpartG z with hzK | hzSK | ⟨b, hbL, hzU⟩
    · exact Or.inl (Finset.mem_union_left _ hzK)
    · exact Or.inl (Finset.mem_union_right _ hzSK)
    · exact Or.inr (Finset.mem_biUnion.mpr ⟨b, hbL, hzU⟩)
  have hdisj_all : Disjoint (K ∪ c4SK G I K) CB.B_all := by
    rw [hCB_Ball]
    exact hVHdisj
  obtain ⟨Ps, hPs1, hPs3, hPsGood, hPsMin⟩ :=
    case4_min_goodEndpoint_cover G h3 ht5 hIind hImax hI6 hKI hK3 hS4_core hL4_2 hno_multiL
  rcases Ps with _ | ⟨R₁, _ | ⟨R₂, _ | ⟨R₃, _ | ⟨R₄, rest⟩⟩⟩⟩
  · simp only [List.length_nil] at hPs1
    omega
  · obtain ⟨hnd, hcov, hpr⟩ := hPsGood
    obtain ⟨h1, hc1, _, ⟨x₁, hx1U, hR1x1⟩⟩ := hpr R₁ List.mem_cons_self
    obtain ⟨b₁, hb₁L, hx1B⟩ := Finset.mem_biUnion.mp hx1U
    obtain ⟨PB, hPB, hPBnd, hPBch, hPBmem, hPBh⟩ :=
      CB.ham_path_B_all_pin1 (by rw [hCB_L]; exact hb₁L) (by rw [hCB_B]; exact hx1B)
    have hR1nd : R₁.Nodup := by simpa using hnd
    have hR1cov : ∀ z, z ∈ R₁ ↔ z ∈ K ∪ c4SK G I K := fun z => by simpa using hcov z
    let Q := R₁ ++ PB
    have hQnd : Q.Nodup := List.nodup_append.mpr ⟨hR1nd, hPBnd, fun a ha b hb hab => by
      rw [← hab] at hb
      exact Finset.disjoint_left.mp hdisj_all ((hR1cov a).mp ha) ((hPBmem a).mp hb)⟩
    have hQch : Q.IsChain G.Adj :=
      isChain_append_adj_of hc1 hPBch (fun _ _ => by rw [hPBh]; exact hR1x1)
    have hQcov : ∀ z : α, z ∈ Q := fun z => by
      rcases hpart_all z with hzVH | hzB
      · exact List.mem_append_left _ ((hR1cov z).mpr hzVH)
      · exact List.mem_append_right _ ((hPBmem z).mpr hzB)
    exact hasHamiltonianPath_of_chain Q hQnd hQch hQcov
  · exact case4_oneCluster_t2 ht5 hIind hI6 hKI hK3 hL4_2 hBhi_ne CB hCB_L hCB_B hpart_all hdisj_all hPsGood
      (fun Q hQ => by have h := hPsMin Q hQ; simp only [List.length_cons, List.length_nil] at h; exact h)
  · have htrip : Case4GoodTriple G I K R₁ R₂ R₃ := case4GoodTriple_of_minCover hPsGood
      (fun Q hQ => by have h := hPsMin Q hQ; simp only [List.length_cons, List.length_nil] at h; exact h)
    exact case4_t3_dispatch ht5 hIind hImax hI6 hKI hK3 hL4_2 hBhi_ne CB hCB_L hCB_B hpart_all hdisj_all htrip
  · simp only [List.length_cons] at hPs3
    omega

/-! ### Section 6: Public Headline Theorem (`Case 4`, `m = 4`, 3-Core at `|I| ≥ 6`) -/

/-- **Case 4 (`m = 4`, 3-Core at `|I| ≥ 6`, No Multi-Leaf Exception)**:
Every `3`-connected vertex-minimal graph with `largestInducedTreeSize G ≤ 5` and a maximum
independent set `I` (`|I| ≥ 6`) having a 3-Core `K ⊆ I` (`|K| = 3`, `|ℱ₄| ≥ 2`, `∀ A ∈ ℱ₄, K ⊆ A`)
and no vertex `v ∉ I` seeing `≥ 2` leaves of `I \ K` has a Hamiltonian path. -/
theorem k3_case4_noException_hasHamiltonianPath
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
    (hF4_ge2 : 2 ≤ (((Finset.univ \ I).filter (fun x => (indepNbhd G I x).card = 4)).image (indepNbhd G I)).card)
    (hKall : ∀ A ∈ ((Finset.univ \ I).filter (fun x => (indepNbhd G I x).card = 4)).image (indepNbhd G I), K ⊆ A)
    (hno_multiL : ∀ v : α, v ∉ I → (indepNbhd G I v ∩ (I \ K)).card ≤ 1) :
    HasHamiltonianPath G := by
  obtain ⟨hS4_core, hL4_2⟩ := c4L4_card_ge2 hK3 hF4_ge2 hKall
  rcases case4_no_pure_S1_leaf G h3 ht5 hmin hIind hImax hI6 hKI hK3 hS4_core hL4_2 hno_multiL with
      hham | hBhi_ne
  · exact hham
  · by_cases htwo : ∃ b₁ ∈ I \ K, ∃ b₂ ∈ I \ K, b₁ ≠ b₂ ∧
        ∃ z₁ ∈ c4B4 G I K b₁, ∃ z₂ ∈ c4B4 G I K b₂, ¬G.Adj z₁ z₂
    · obtain ⟨b₁, hb₁L, b₂, hb₂L, hb12, z₁, hz₁, z₂, hz₂, hnz12⟩ := htwo
      exact case4_twoCluster_hasHamiltonianPath G h3 ht5 hmin hIind hImax hI6 hKI hK3
        hS4_core hL4_2 hno_multiL hBhi_ne hb₁L hb₂L hb12 hz₁ hz₂ hnz12
    · have hcross4 : ∀ b₁ ∈ I \ K, ∀ b₂ ∈ I \ K, b₁ ≠ b₂ →
          ∀ z₁ ∈ c4B4 G I K b₁, ∀ z₂ ∈ c4B4 G I K b₂, G.Adj z₁ z₂ :=
        fun b₁ hb₁ b₂ hb₂ hb12 z₁ hz₁ z₂ hz₂ => by
          by_contra hn
          exact htwo ⟨b₁, hb₁, b₂, hb₂, hb12, z₁, hz₁, z₂, hz₂, hn⟩
      exact case4_oneCluster_hasHamiltonianPath G h3 ht5 hIind hImax hI6 hKI hK3
        hS4_core hL4_2 hno_multiL hBhi_ne hcross4

end WOW199
