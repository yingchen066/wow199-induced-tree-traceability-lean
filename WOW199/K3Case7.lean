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
# Case 7 (`m = 3`, 2-Core at `|I| ≥ 6`) for WOWII Conjecture 199 (`κ = 3`)

Formalizes §3.3 (Case 7) of the `κ = 3, α ≥ 6` closure architecture:
given a vertex-minimal `3`-connected graph `G` with `largestInducedTreeSize G ≤ 5` and a maximum
independent set `I` (`|I| ≥ 6`) with `∀ x ∉ I, |M(x)| ≤ 3`, a `2`-core `K ⊆ I` (`|K| = 2`),
`2 ≤ |ℱ₃|`, and `∀ A ∈ ℱ₃, K ⊆ A`, `G` has a Hamiltonian path (`k3_case7_hasHamiltonianPath`).
-/

@[expose] public section

namespace WOW199

open SimpleGraph

/-! ### Section 1: Shared 6-Tree Wrappers, UT(2), and Fan-Reduction Helpers -/

/-- No induced 6-vertex fork (center `c`, 4 pairwise non-adjacent neighbors `w₁, w₂, w₃, x`,
plus leaf `a` attached solely to `x`) when `largestInducedTreeSize G ≤ 5`. -/
private lemma no_fork6_of_tree_le_five {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht : largestInducedTreeSize G ≤ 5)
    {c w₁ w₂ w₃ x a : α}
    (hcw1 : G.Adj c w₁) (hcw2 : G.Adj c w₂) (hcw3 : G.Adj c w₃)
    (hcx : G.Adj c x) (hxa : G.Adj x a)
    (hn12 : ¬G.Adj w₁ w₂) (hn13 : ¬G.Adj w₁ w₃) (hn23 : ¬G.Adj w₂ w₃)
    (hn1x : ¬G.Adj w₁ x) (hn2x : ¬G.Adj w₂ x) (hn3x : ¬G.Adj w₃ x)
    (hnca : ¬G.Adj c a) (hn1a : ¬G.Adj w₁ a) (hn2a : ¬G.Adj w₂ a) (hn3a : ¬G.Adj w₃ a)
    (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h23 : w₂ ≠ w₃)
    (h1x : w₁ ≠ x) (h2x : w₂ ≠ x) (h3x : w₃ ≠ x)
    (hca : c ≠ a) (h1a : w₁ ≠ a) (h2a : w₂ ≠ a) (h3a : w₃ ≠ a) : False := by
  have hT5 : (G.induce ((insert c ({w₁, w₂, w₃, x} : Finset α) : Finset α) : Set α)).IsTree :=
    isTree_induce_star c {w₁, w₂, w₃, x} (by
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
        | exact hn23 hadj | exact hn23 hadj.symm
        | exact hn1x hadj | exact hn1x hadj.symm
        | exact hn2x hadj | exact hn2x hadj.symm
        | exact hn3x hadj | exact hn3x hadj.symm)
  have ha_not : a ∉ insert c ({w₁, w₂, w₃, x} : Finset α) := by
    simp [hca.symm, h1a.symm, h2a.symm, h3a.symm, hxa.ne.symm]
  have hT6 := isTree_induce_insert_of_unique_adj hT5 ha_not (by simp) hxa.symm (by
    intro u hu hau
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact (hnca hau.symm).elim
    · exact (hn1a hau.symm).elim
    · exact (hn2a hau.symm).elim
    · exact (hn3a hau.symm).elim
    · rfl)
  have hcard : (insert a (insert c ({w₁, w₂, w₃, x} : Finset α))).card = 6 := by
    rw [Finset.card_insert_of_notMem ha_not]
    simp [hcw1.ne, hcw2.ne, hcw3.ne, hcx.ne, h12, h13, h23, h1x, h2x, h3x]
  have hle := card_le_largestInducedTreeSize hT6
  omega

/-- Compact `P₆` obstruction: all 10 vertex inequalities follow automatically from edges & non-edges. -/
private lemma no_P6 {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht : largestInducedTreeSize G ≤ 5)
    {v₀ v₁ v₂ v₃ v₄ v₅ : α}
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃)
    (h34 : G.Adj v₃ v₄) (h45 : G.Adj v₄ v₅)
    (hn02 : ¬G.Adj v₀ v₂) (hn03 : ¬G.Adj v₀ v₃) (hn04 : ¬G.Adj v₀ v₄) (hn05 : ¬G.Adj v₀ v₅)
    (hn13 : ¬G.Adj v₁ v₃) (hn14 : ¬G.Adj v₁ v₄) (hn15 : ¬G.Adj v₁ v₅)
    (hn24 : ¬G.Adj v₂ v₄) (hn25 : ¬G.Adj v₂ v₅)
    (hn35 : ¬G.Adj v₃ v₅) : False :=
  no_P6_of_tree_le_five ht h01 h12 h23 h34 h45
    hn02 hn03 hn04 hn05 hn13 hn14 hn15 hn24 hn25 hn35
    (fun h => hn03 (h ▸ h23)) (fun h => hn13 (h ▸ h01).symm)
    (fun h => hn14 (h ▸ h01).symm) (fun h => hn15 (h ▸ h01).symm)
    (fun h => hn03 (h ▸ h01)) (fun h => hn04 (h ▸ h01)) (fun h => hn05 (h ▸ h01))
    (fun h => hn14 (h ▸ h12)) (fun h => hn15 (h ▸ h12)) (fun h => hn25 (h ▸ h23))

/-- Compact subdivided-claw obstruction: all 10 vertex inequalities follow automatically. -/
private lemma no_claw6 {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht : largestInducedTreeSize G ≤ 5)
    {u b x a y c : α}
    (hub : G.Adj u b) (hux : G.Adj u x) (huy : G.Adj u y) (hxa : G.Adj x a) (hyc : G.Adj y c)
    (hnxy : ¬G.Adj x y) (hnbx : ¬G.Adj b x) (hnby : ¬G.Adj b y)
    (hnua : ¬G.Adj u a) (hnba : ¬G.Adj b a) (hnya : ¬G.Adj y a)
    (hnuc : ¬G.Adj u c) (hnbc : ¬G.Adj b c) (hnxc : ¬G.Adj x c) (hnac : ¬G.Adj a c) : False :=
  no_subdividedClaw6_of_tree_le_five ht hub hux huy hxa hyc
    hnxy hnbx hnby hnua hnba hnya hnuc hnbc hnxc hnac
    (fun h => hnba (h ▸ hxa)) (fun h => hnbc (h ▸ hyc)) (fun h => hnya (h ▸ hxa))
    (fun h => hnba (h ▸ hub).symm) (fun h => hnua (h ▸ hub)) (fun h => hnua (h ▸ huy))
    (fun h => hnbc (h ▸ hub).symm) (fun h => hnuc (h ▸ hub)) (fun h => hnuc (h ▸ hux))
    (fun h => hnxc (h ▸ hxa))

/-- Compact 6-broom obstruction: only `u₁ ≠ u₂` is needed beyond edges & non-edges. -/
private lemma no_broom6 {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht : largestInducedTreeSize G ≤ 5)
    {b x p z u₁ u₂ : α}
    (hbx : G.Adj b x) (hxp : G.Adj x p) (hpz : G.Adj p z) (hzu1 : G.Adj z u₁) (hzu2 : G.Adj z u₂)
    (hnbp : ¬G.Adj b p) (hnbz : ¬G.Adj b z) (hnbu1 : ¬G.Adj b u₁) (hnbu2 : ¬G.Adj b u₂)
    (hnxz : ¬G.Adj x z) (hnxu1 : ¬G.Adj x u₁) (hnxu2 : ¬G.Adj x u₂)
    (hnpu1 : ¬G.Adj p u₁) (hnpu2 : ¬G.Adj p u₂) (hnu12 : ¬G.Adj u₁ u₂)
    (hu12 : u₁ ≠ u₂) : False :=
  no_broom6_of_tree_le_five ht hbx hxp hpz hzu1 hzu2
    hnbp hnbz hnbu1 hnbu2 hnxz hnxu1 hnxu2 hnpu1 hnpu2 hnu12
    (fun h => hnbz (h ▸ hpz)) (fun h => hnxz (h ▸ hbx).symm)
    (fun h => hnxu1 (h ▸ hbx).symm) (fun h => hnxu2 (h ▸ hbx).symm)
    (fun h => hnbz (h ▸ hbx)) (fun h => hnbu1 (h ▸ hbx)) (fun h => hnbu2 (h ▸ hbx))
    (fun h => hnxu1 (h ▸ hxp)) (fun h => hnxu2 (h ▸ hxp)) hu12

/-- Compact 6-fork obstruction: only pairwise distinctness of `w₁, w₂, w₃` is needed. -/
private lemma no_fork6 {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht : largestInducedTreeSize G ≤ 5)
    {c w₁ w₂ w₃ x a : α}
    (hcw1 : G.Adj c w₁) (hcw2 : G.Adj c w₂) (hcw3 : G.Adj c w₃)
    (hcx : G.Adj c x) (hxa : G.Adj x a)
    (hn12 : ¬G.Adj w₁ w₂) (hn13 : ¬G.Adj w₁ w₃) (hn23 : ¬G.Adj w₂ w₃)
    (hn1x : ¬G.Adj w₁ x) (hn2x : ¬G.Adj w₂ x) (hn3x : ¬G.Adj w₃ x)
    (hnca : ¬G.Adj c a) (hn1a : ¬G.Adj w₁ a) (hn2a : ¬G.Adj w₂ a) (hn3a : ¬G.Adj w₃ a)
    (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h23 : w₂ ≠ w₃) : False :=
  no_fork6_of_tree_le_five ht hcw1 hcw2 hcw3 hcx hxa
    hn12 hn13 hn23 hn1x hn2x hn3x hnca hn1a hn2a hn3a
    h12 h13 h23
    (fun h => hn1a (h ▸ hxa)) (fun h => hn2a (h ▸ hxa)) (fun h => hn3a (h ▸ hxa))
    (fun h => hn1a (h ▸ hcw1).symm) (fun h => hnca (h ▸ hcw1))
    (fun h => hnca (h ▸ hcw2)) (fun h => hnca (h ▸ hcw3))

/-- UT(2) non-adjacency: disjoint `I`-neighborhoods with total size `≥ 4` forbid an edge. -/
private lemma ut2_not_adj_of_disjoint {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I : Finset α} (hIind : G.IsIndepSet (I : Set α))
    {x z : α} (hx : x ∉ I) (hz : z ∉ I)
    (hdisj : Disjoint (indepNbhd G I x) (indepNbhd G I z))
    (hsum : 4 ≤ (indepNbhd G I x).card + (indepNbhd G I z).card) : ¬G.Adj x z := by
  intro hxz
  have hsd := (indepNbhd_symmDiff_bounds ht5 hIind hx hz hxz.ne).1 hxz
  dsimp only at hsd
  rw [Finset.sdiff_eq_self_of_disjoint hdisj, Finset.sdiff_eq_self_of_disjoint hdisj.symm] at hsd
  omega

/-- UT(2) forced adjacency: `I`-neighborhoods meeting in `1` element with total size `≥ 5` force an edge. -/
private lemma ut2_adj_of_inter_one {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} (ht5 : largestInducedTreeSize G ≤ 5)
    {I : Finset α} (hIind : G.IsIndepSet (I : Set α))
    {x z : α} (hx : x ∉ I) (hz : z ∉ I)
    (hinter : (indepNbhd G I x ∩ indepNbhd G I z).card = 1)
    (hsum : 5 ≤ (indepNbhd G I x).card + (indepNbhd G I z).card) : G.Adj x z := by
  by_contra hn
  have hxz_ne : x ≠ z := by
    intro heq
    subst heq
    rw [Finset.inter_self] at hinter
    omega
  have hne : (indepNbhd G I x ∩ indepNbhd G I z).Nonempty := Finset.card_pos.mp (by omega)
  have hsd := (indepNbhd_symmDiff_bounds ht5 hIind hx hz hxz_ne).2 hn hne
  dsimp only at hsd
  have h1 := Finset.card_sdiff_add_card_inter (indepNbhd G I x) (indepNbhd G I z)
  have h2 := Finset.card_sdiff_add_card_inter (indepNbhd G I z) (indepNbhd G I x)
  rw [Finset.inter_comm] at h2
  omega

/-- Unified inductive module-fan killswitch: given a disjoint pair `(F, K_b)` with `K_b` a nonempty
clique completely joined to `F`, `α(G[F]) ≤ 2`, `K_b` isolated from `H_A = univ \ (F ∪ K_b)`,
`F` an exact module w.r.t. `H_A`, and `H_A` connected of size `≥ 2`, derives `HasHamiltonianPath G`. -/
private lemma case7_fan_kill {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α)
    (h3 : 3 ≤ vertexConnectivity G)
    (hmin : ∀ W : Finset α, W.card < Fintype.card α →
      3 ≤ vertexConnectivity (G.induce (W : Set α)) →
      HasHamiltonianPath (G.induce (W : Set α)))
    (F K_b : Finset α)
    (hdisjFK : Disjoint F K_b)
    (hKb_ne : K_b.Nonempty)
    (hαF : ∀ J : Finset α, J ⊆ F → G.IsIndepSet (J : Set α) → J.card ≤ 2)
    (hKcl : ∀ u ∈ K_b, ∀ v ∈ K_b, u ≠ v → G.Adj u v)
    (hjoin : ∀ u ∈ K_b, ∀ y ∈ F, G.Adj u y)
    (hHA2 : 2 ≤ (Finset.univ \ (F ∪ K_b)).card)
    (hHA_conn : (G.induce ((Finset.univ \ (F ∪ K_b) : Finset α) : Set α)).Connected)
    (hK_isol : ∀ u ∈ K_b, ∀ v ∈ Finset.univ \ (F ∪ K_b), ¬G.Adj u v)
    (hF_mod : ∀ v ∈ Finset.univ \ (F ∪ K_b), ∀ y₁ ∈ F, G.Adj v y₁ → ∀ y₂ ∈ F, G.Adj v y₂) :
    HasHamiltonianPath G := by
  classical
  have hcard3 : 3 ≤ Fintype.card α := card_ge_three_of_two_le_vertexConnectivity (G := G) (by omega)
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let F_all : Finset α := F ∪ K_b
  let H_A : Finset α := Finset.univ \ F_all
  have hF3 : 3 ≤ F.card := by
    by_contra hlt
    have hconnF := connected_induce_compl_of_card_lt_vertexConnectivity (G := G) (S := F) (by omega)
    obtain ⟨u₀, hu₀⟩ := hKb_ne
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by dsimp only [H_A, F_all]; omega : 0 < H_A.card)
    have hu₀_notF : u₀ ∉ F := Finset.disjoint_right.mp hdisjFK hu₀
    have hv₀_notF : v₀ ∉ F := fun h => (Finset.mem_sdiff.mp hv₀).2 (Finset.mem_union_left K_b h)
    obtain ⟨p⟩ := hconnF ⟨u₀, by simpa using hu₀_notF⟩ ⟨v₀, by simpa using hv₀_notF⟩
    have hstay : ∀ {x y : ↥((F : Set α)ᶜ)} (q : (G.induce ((F : Set α)ᶜ)).Walk x y),
        x.1 ∈ K_b → y.1 ∈ K_b := by
      intro x y q
      induction q with
      | nil => intro hx; exact hx
      | @cons a b _ hab _ ih =>
        intro haK
        apply ih
        have hbFall : b.1 ∈ F_all := by
          by_contra hnot
          exact hK_isol a.1 haK b.1 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩) hab
        rcases Finset.mem_union.mp hbFall with hbF | hbK
        · exact (b.2 hbF).elim
        · exact hbK
    exact (Finset.mem_sdiff.mp hv₀).2 (Finset.mem_union_right F (hstay p hu₀))
  have hFall3 : 3 ≤ F_all.card := hF3.trans (Finset.card_le_card Finset.subset_union_left)
  have hmod : ∀ v ∈ H_A, (∀ y ∈ F, G.Adj v y) ∨ (∀ y ∈ F_all, ¬G.Adj v y) := by
    intro v hv
    by_cases htouch : ∃ y₁ ∈ F, G.Adj v y₁
    · obtain ⟨y₁, hy₁, hvy₁⟩ := htouch
      exact Or.inl (hF_mod v hv y₁ hy₁ hvy₁)
    · push Not at htouch
      right
      intro y hy
      rcases Finset.mem_union.mp hy with hyF | hyK
      · exact htouch y hyF
      · exact fun h => hK_isol y hyK v hv h.symm
  obtain ⟨⟨y₁, hy₁F, y₂, hy₂F, hy12⟩, ⟨P_F, hPFne, hPFnd, hPFch, hPFcov, hPFh, hPFl⟩,
      ⟨P_F1, P_F2, hPF1ne, hPF2ne, hPF12nd, hPF1ch, hPF2ch, hPF12cov, hPF1h, hPF1l, hPF2h, hPF2l⟩⟩ :=
    block_one_and_two_pathCover G hdisjFK hKb_ne hF3 hαF hKcl hjoin
  have ⟨hPF1nd, hPF2nd, hdisj12⟩ := List.nodup_append.mp hPF12nd
  have hred := k3_module_fan_reduction G h3 H_A F_all F Finset.sdiff_disjoint
    (Finset.sdiff_union_of_subset (Finset.subset_univ F_all)) Finset.subset_union_left
    hHA2 hFall3 hHA_conn hmod hy₁F hy₂F hy12
    P_F hPFne hPFnd hPFch hPFcov hPFh hPFl
    P_F1 P_F2 hPF1ne hPF2ne hPF1nd hPF2nd (fun x hx1 hx2 => hdisj12 x hx1 x hx2 rfl)
    hPF1ch hPF2ch (fun x => by simpa only [List.mem_append] using hPF12cov x)
    hPF1h hPF1l hPF2h hPF2l
  have hVcard_lt : (H_A ∪ {y₁, y₂}).card < Fintype.card α := by
    have hlt := hred.2.2.1
    simp only [Finset.coe_sort_coe, Fintype.card_coe] at hlt
    exact hlt
  exact hred.2.2.2 (hmin (H_A ∪ {y₁, y₂}) hVcard_lt hred.2.1)

/-- Induced connectivity helper: `G[H_A]` is connected if every `a ∈ I ∩ H_A` reaches `k₀ ∈ H_A`
inside `H_A` and every `v ∈ H_A \ I` has a neighbor in `I ∩ H_A`. -/
private lemma connected_induce_of_reach_I {α : Type*} [DecidableEq α]
    {G : SimpleGraph α} {I H_A : Finset α} {k₀ : α} (hk₀ : k₀ ∈ H_A)
    (hI_reach : ∀ a ∈ I, ∀ ha : a ∈ H_A, (G.induce (H_A : Set α)).Reachable ⟨a, ha⟩ ⟨k₀, hk₀⟩)
    (hS_adj : ∀ v ∈ H_A, v ∉ I → ∃ a ∈ I, a ∈ H_A ∧ G.Adj v a) :
    (G.induce (H_A : Set α)).Connected := by
  have : Nonempty ↥(H_A : Set α) := ⟨⟨k₀, hk₀⟩⟩
  have hreach : ∀ u : ↥(H_A : Set α), (G.induce (H_A : Set α)).Reachable u ⟨k₀, hk₀⟩ := by
    intro u
    by_cases huI : u.1 ∈ I
    · exact hI_reach u.1 huI u.2
    · obtain ⟨a, haI, haHA, hua⟩ := hS_adj u.1 u.2 huI
      exact (SimpleGraph.Adj.reachable (show (G.induce (H_A : Set α)).Adj u ⟨a, haHA⟩ from hua)).trans
        (hI_reach a haI haHA)
  exact ⟨fun u v => (hreach u).trans (hreach v).symm⟩

/-- Independent-triple extraction helper for proving `α(G[F]) ≤ 2` via `no_fork6`. -/
private lemma alpha_le_two_of_no_indep3 {α : Type*} [DecidableEq α]
    {G : SimpleGraph α} {F : Finset α}
    (hno3 : ∀ w₁ ∈ F, ∀ w₂ ∈ F, ∀ w₃ ∈ F,
      w₁ ≠ w₂ → w₁ ≠ w₃ → w₂ ≠ w₃ →
      ¬G.Adj w₁ w₂ → ¬G.Adj w₁ w₃ → ¬G.Adj w₂ w₃ → False) :
    ∀ J : Finset α, J ⊆ F → G.IsIndepSet (J : Set α) → J.card ≤ 2 := by
  intro J hJF hJind
  by_contra hgt
  obtain ⟨w₁, hw₁, w₂, hw₂, hw12⟩ := Finset.one_lt_card.mp (by omega : 1 < J.card)
  obtain ⟨w₃, hw₃_er⟩ := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hw12.symm, hw₂⟩),
      Finset.card_erase_of_mem hw₁]
    omega : 0 < ((J.erase w₁).erase w₂).card)
  have hw32 : w₃ ≠ w₂ := (Finset.mem_erase.mp hw₃_er).1
  have hw31 : w₃ ≠ w₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hw₃_er).2).1
  have hw₃ : w₃ ∈ J := (Finset.mem_erase.mp (Finset.mem_erase.mp hw₃_er).2).2
  exact hno3 w₁ (hJF hw₁) w₂ (hJF hw₂) w₃ (hJF hw₃) hw12 hw31.symm hw32.symm
    (hJind hw₁ hw₂ hw12) (hJind hw₁ hw₃ hw31.symm) (hJind hw₂ hw₃ hw32.symm)

/-! ### Section 2: Case 7 Context Structure & Basic Properties -/

private structure C7Ctx (α : Type*) [Fintype α] [DecidableEq α] where
  G : SimpleGraph α
  h3 : 3 ≤ vertexConnectivity G
  ht5 : largestInducedTreeSize G ≤ 5
  hmin : ∀ W : Finset α, W.card < Fintype.card α →
    3 ≤ vertexConnectivity (G.induce (W : Set α)) →
    HasHamiltonianPath (G.induce (W : Set α))
  I : Finset α
  hIind : G.IsIndepSet (I : Set α)
  hImax : ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ I.card
  hI6 : 6 ≤ I.card
  hle3 : ∀ x : α, x ∉ I → (indepNbhd G I x).card ≤ 3
  K : Finset α
  hKI : K ⊆ I
  hK2 : K.card = 2
  hF3_ge2 : 2 ≤ (((Finset.univ \ I).filter (fun x => (indepNbhd G I x).card = 3)).image
    (indepNbhd G I)).card
  hKall : ∀ A ∈ ((Finset.univ \ I).filter (fun x => (indepNbhd G I x).card = 3)).image
    (indepNbhd G I), K ⊆ A

namespace C7Ctx

variable {α : Type*} [Fintype α] [DecidableEq α]

private noncomputable def M (C : C7Ctx α) (v : α) : Finset α := indepNbhd C.G C.I v

private def L (C : C7Ctx α) : Finset α := C.I \ C.K

private noncomputable def B3 (C : C7Ctx α) (b : α) : Finset α :=
  open scoped Classical in
  Finset.univ.filter (fun z => z ∉ C.I ∧ C.M z = insert b C.K)

private noncomputable def B2 (C : C7Ctx α) (b : α) : Finset α :=
  open scoped Classical in
  Finset.univ.filter (fun y => y ∉ C.I ∧ (C.M y).card = 2 ∧ b ∈ C.M y ∧ (C.M y ∩ C.K).Nonempty)

private noncomputable def S1 (C : C7Ctx α) (a : α) : Finset α :=
  open scoped Classical in
  Finset.univ.filter (fun u => u ∉ C.I ∧ C.M u = {a})

private noncomputable def S2L (C : C7Ctx α) (b₁ b₂ : α) : Finset α :=
  open scoped Classical in
  Finset.univ.filter (fun y => y ∉ C.I ∧ C.M y = {b₁, b₂})

private noncomputable def SK (C : C7Ctx α) : Finset α :=
  open scoped Classical in
  Finset.univ.filter (fun q => q ∉ C.I ∧ C.M q ⊆ C.K)

private noncomputable def S2K (C : C7Ctx α) : Finset α :=
  open scoped Classical in
  Finset.univ.filter (fun q => q ∉ C.I ∧ C.M q = C.K)

private noncomputable def L3 (C : C7Ctx α) : Finset α :=
  open scoped Classical in
  C.L.filter (fun b => (C.B3 b).Nonempty)

private noncomputable def Bhi (C : C7Ctx α) (b : α) : Finset α := C.B3 b ∪ C.B2 b

private lemma mem_B3 (C : C7Ctx α) {b z : α} :
    z ∈ C.B3 b ↔ z ∉ C.I ∧ C.M z = insert b C.K := by
  classical simp [B3]

private lemma mem_B2 (C : C7Ctx α) {b y : α} :
    y ∈ C.B2 b ↔ y ∉ C.I ∧ (C.M y).card = 2 ∧ b ∈ C.M y ∧ (C.M y ∩ C.K).Nonempty := by
  classical simp [B2]

private lemma mem_S1 (C : C7Ctx α) {a u : α} :
    u ∈ C.S1 a ↔ u ∉ C.I ∧ C.M u = {a} := by
  classical simp [S1]

private lemma mem_S2L (C : C7Ctx α) {b₁ b₂ y : α} :
    y ∈ C.S2L b₁ b₂ ↔ y ∉ C.I ∧ C.M y = {b₁, b₂} := by
  classical simp [S2L]

private lemma mem_SK (C : C7Ctx α) {q : α} :
    q ∈ C.SK ↔ q ∉ C.I ∧ C.M q ⊆ C.K := by
  classical simp [SK]

private lemma mem_S2K (C : C7Ctx α) {q : α} :
    q ∈ C.S2K ↔ q ∉ C.I ∧ C.M q = C.K := by
  classical simp [S2K]

private lemma mem_L3 (C : C7Ctx α) {b : α} :
    b ∈ C.L3 ↔ b ∈ C.L ∧ (C.B3 b).Nonempty := by
  classical simp [L3]

private lemma hB3_empty_of_Bhi_empty (C : C7Ctx α) {c : α} (hce : C.Bhi c = ∅) : C.B3 c = ∅ :=
  Finset.subset_empty.mp (by change C.B3 c ∪ C.B2 c = ∅ at hce; rw [← hce]; exact Finset.subset_union_left)

private lemma hB2_empty_of_Bhi_empty (C : C7Ctx α) {c : α} (hce : C.Bhi c = ∅) : C.B2 c = ∅ :=
  Finset.subset_empty.mp (by change C.B3 c ∪ C.B2 c = ∅ at hce; rw [← hce]; exact Finset.subset_union_right)

private lemma hconn (C : C7Ctx α) : C.G.Connected :=
  connected_of_one_le_vertexConnectivity (by have := C.h3; omega)

private lemma hcard3 (C : C7Ctx α) : 3 ≤ Fintype.card α :=
  card_ge_three_of_two_le_vertexConnectivity (G := C.G) (by have := C.h3; omega)

private lemma hI_not_adj (C : C7Ctx α) {a b : α} (ha : a ∈ C.I) (hb : b ∈ C.I) : ¬C.G.Adj a b :=
  fun hadj => C.hIind ha hb hadj.ne hadj

private lemma hL_sub (C : C7Ctx α) : C.L ⊆ C.I := Finset.sdiff_subset

private lemma hL_notK (C : C7Ctx α) {b : α} (hb : b ∈ C.L) : b ∉ C.K := (Finset.mem_sdiff.mp hb).2

private lemma hL_card (C : C7Ctx α) : 4 ≤ C.L.card := by
  have h := Finset.card_sdiff_add_card_eq_card C.hKI
  have hI := C.hI6
  have hK := C.hK2
  dsimp only [L]
  omega

private lemma hM_sub (C : C7Ctx α) (v : α) : C.M v ⊆ C.I := fun _ ha => (mem_indepNbhd.mp ha).1

private lemma hM_pos (C : C7Ctx α) {v : α} (hv : v ∉ C.I) : 1 ≤ (C.M v).card :=
  (indepNbhd_card_bounds C.ht5 C.hIind C.hImax hv).1

private lemma hK_other (C : C7Ctx α) {a : α} (ha : a ∈ C.K) :
    ∃ a' ∈ C.K, a' ≠ a ∧ C.K = {a, a'} := by
  obtain ⟨a', ha', hne⟩ := Finset.exists_mem_ne (by have := C.hK2; omega : 1 < C.K.card) a
  refine ⟨a', ha', hne, ?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ha
    · exact ha'
  · rw [Finset.card_pair hne.symm, C.hK2]

private lemma hK_pair (C : C7Ctx α) : ∃ k₀ ∈ C.K, ∃ k₁ ∈ C.K, k₀ ≠ k₁ ∧ C.K = {k₀, k₁} := by
  obtain ⟨k₀, hk₀⟩ := Finset.card_pos.mp (by have := C.hK2; omega : 0 < C.K.card)
  obtain ⟨k₁, hk₁, hne, heq⟩ := C.hK_other hk₀
  exact ⟨k₀, hk₀, k₁, hk₁, hne.symm, heq⟩

private lemma hB3_iff (C : C7Ctx α) {b z : α} (hb : b ∈ C.L) :
    z ∈ C.B3 b ↔ z ∉ C.I ∧ (C.M z).card = 3 ∧ b ∈ C.M z := by
  rw [C.mem_B3]
  constructor
  · rintro ⟨hzI, hzM⟩
    have hc : (C.M z).card = 3 := by
      rw [hzM, Finset.card_insert_of_notMem (C.hL_notK hb), C.hK2]
    exact ⟨hzI, hc, hzM ▸ Finset.mem_insert_self b C.K⟩
  · rintro ⟨hzI, hc3, hbz⟩
    refine ⟨hzI, ?_⟩
    have hKsub : C.K ⊆ C.M z := C.hKall (C.M z) (Finset.mem_image.mpr
      ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzI⟩, hc3⟩, rfl⟩)
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.insert_subset hbz hKsub)
    rw [Finset.card_insert_of_notMem (C.hL_notK hb), C.hK2, hc3]

private lemma hB3_card (C : C7Ctx α) {b z : α} (hb : b ∈ C.L) (hz : z ∈ C.B3 b) :
    (C.M z).card = 3 := ((C.hB3_iff hb).mp hz).2.1

private lemma hB3_adj_K (C : C7Ctx α) {b z a : α} (hz : z ∈ C.B3 b) (ha : a ∈ C.K) :
    C.G.Adj z a :=
  (mem_indepNbhd.mp ((C.mem_B3.mp hz).2.symm ▸ Finset.mem_insert_of_mem ha)).2

private lemma hB3_adj_b (C : C7Ctx α) {b z : α} (hz : z ∈ C.B3 b) : C.G.Adj z b :=
  (mem_indepNbhd.mp ((C.mem_B3.mp hz).2.symm ▸ Finset.mem_insert_self b C.K)).2

private lemma hB3_not_adj_L (C : C7Ctx α) {b b' z : α} (hz : z ∈ C.B3 b)
    (hb' : b' ∈ C.L) (hne : b' ≠ b) : ¬C.G.Adj z b' := by
  intro hadj
  have hmem : b' ∈ C.M z := mem_indepNbhd.mpr ⟨C.hL_sub hb', hadj⟩
  rw [(C.mem_B3.mp hz).2, Finset.mem_insert] at hmem
  rcases hmem with rfl | hK
  · exact hne rfl
  · exact C.hL_notK hb' hK

private lemma hB2_pair (C : C7Ctx α) {b y : α} (hb : b ∈ C.L) (hy : y ∈ C.B2 b) :
    ∃ a ∈ C.K, C.M y = {a, b} := by
  obtain ⟨_, hc2, hby, ⟨a, ha_int⟩⟩ := C.mem_B2.mp hy
  have haM := (Finset.mem_inter.mp ha_int).1
  have haK := (Finset.mem_inter.mp ha_int).2
  have hab : a ≠ b := fun h => C.hL_notK hb (h ▸ haK)
  refine ⟨a, haK, ?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact haM
    · exact hby
  · rw [Finset.card_pair hab, hc2]

private lemma hB2_adj_b (C : C7Ctx α) {b y : α} (hy : y ∈ C.B2 b) : C.G.Adj y b :=
  (mem_indepNbhd.mp (C.mem_B2.mp hy).2.2.1).2

private lemma hB2_not_adj_L (C : C7Ctx α) {b b' y : α} (hb : b ∈ C.L) (hy : y ∈ C.B2 b)
    (hb' : b' ∈ C.L) (hne : b' ≠ b) : ¬C.G.Adj y b' := by
  obtain ⟨a, haK, hyM⟩ := C.hB2_pair hb hy
  intro hadj
  have hmem : b' ∈ C.M y := mem_indepNbhd.mpr ⟨C.hL_sub hb', hadj⟩
  rw [hyM, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl
  · exact C.hL_notK hb' haK
  · exact hne rfl

private lemma hB2_not_adj_otherK (C : C7Ctx α) {b a a' y : α} (hb : b ∈ C.L)
    (hM : C.M y = {a, b}) (ha'K : a' ∈ C.K) (ha'a : a' ≠ a) : ¬C.G.Adj y a' := by
  intro hadj
  have hm : a' ∈ C.M y := mem_indepNbhd.mpr ⟨C.hKI ha'K, hadj⟩
  rw [hM, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl
  · exact ha'a rfl
  · exact C.hL_notK hb ha'K

private lemma hS2L_adj_l (C : C7Ctx α) {b₁ b₂ x : α} (hx : x ∈ C.S2L b₁ b₂) : C.G.Adj x b₁ :=
  (mem_indepNbhd.mp ((C.mem_S2L.mp hx).2.symm ▸ Finset.mem_insert_self b₁ {b₂})).2

private lemma hS2L_adj_r (C : C7Ctx α) {b₁ b₂ x : α} (hx : x ∈ C.S2L b₁ b₂) : C.G.Adj x b₂ :=
  (mem_indepNbhd.mp ((C.mem_S2L.mp hx).2.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₂))).2

private lemma hS2L_not_adj_I (C : C7Ctx α) {b₁ b₂ x a : α} (hx : x ∈ C.S2L b₁ b₂)
    (haI : a ∈ C.I) (h1 : a ≠ b₁) (h2 : a ≠ b₂) : ¬C.G.Adj x a := by
  intro hadj
  have hm : a ∈ C.M x := mem_indepNbhd.mpr ⟨haI, hadj⟩
  rw [(C.mem_S2L.mp hx).2, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl
  · exact h1 rfl
  · exact h2 rfl

private lemma hS2L_not_adj_K (C : C7Ctx α) {b₁ b₂ x a : α} (hb₁ : b₁ ∈ C.L) (hb₂ : b₂ ∈ C.L)
    (hx : x ∈ C.S2L b₁ b₂) (haK : a ∈ C.K) : ¬C.G.Adj x a :=
  C.hS2L_not_adj_I hx (C.hKI haK) (fun h => C.hL_notK hb₁ (h ▸ haK)) (fun h => C.hL_notK hb₂ (h ▸ haK))

private lemma hS1_adj (C : C7Ctx α) {a u : α} (hu : u ∈ C.S1 a) : C.G.Adj u a :=
  (mem_indepNbhd.mp ((C.mem_S1.mp hu).2.symm ▸ Finset.mem_singleton_self a)).2

private lemma hS1_not_adj_I (C : C7Ctx α) {a a' u : α} (hu : u ∈ C.S1 a)
    (ha' : a' ∈ C.I) (hne : a' ≠ a) : ¬C.G.Adj u a' := by
  intro hadj
  have hmem : a' ∈ C.M u := mem_indepNbhd.mpr ⟨ha', hadj⟩
  rw [(C.mem_S1.mp hu).2, Finset.mem_singleton] at hmem
  exact hne hmem

private lemma hS1_L_not_adj_K (C : C7Ctx α) {b a u : α} (hb : b ∈ C.L) (hu : u ∈ C.S1 b)
    (haK : a ∈ C.K) : ¬C.G.Adj u a :=
  C.hS1_not_adj_I hu (C.hKI haK) (fun h => C.hL_notK hb (h ▸ haK))

private lemma hSK_not_adj_L (C : C7Ctx α) {q b : α} (hq : q ∈ C.SK) (hb : b ∈ C.L) :
    ¬C.G.Adj q b := fun hadj =>
  C.hL_notK hb ((C.mem_SK.mp hq).2 (mem_indepNbhd.mpr ⟨C.hL_sub hb, hadj⟩))

private lemma hS2K_adj_K (C : C7Ctx α) {q a : α} (hq : q ∈ C.S2K) (ha : a ∈ C.K) :
    C.G.Adj q a :=
  (mem_indepNbhd.mp ((C.mem_S2K.mp hq).2.symm ▸ ha)).2

private lemma hS2K_sub_SK (C : C7Ctx α) {q : α} (hq : q ∈ C.S2K) : q ∈ C.SK :=
  C.mem_SK.mpr ⟨(C.mem_S2K.mp hq).1, (C.mem_S2K.mp hq).2.subset⟩

private lemma hS1_insert_clique (C : C7Ctx α) {a : α} (haI : a ∈ C.I) :
    ∀ u ∈ insert a (C.S1 a), ∀ v ∈ insert a (C.S1 a), u ≠ v → C.G.Adj u v := by
  intro u hu v hv huv
  rcases Finset.mem_insert.mp hu with rfl | huS
  · rcases Finset.mem_insert.mp hv with rfl | hvS
    · exact (huv rfl).elim
    · exact (C.hS1_adj hvS).symm
  · rcases Finset.mem_insert.mp hv with rfl | hvS
    · exact C.hS1_adj huS
    · exact s1_adj_of_max_indep C.hIind C.hImax haI
        (C.mem_S1.mp huS).1 (C.mem_S1.mp hvS).1 (C.mem_S1.mp huS).2 (C.mem_S1.mp hvS).2 huv

private lemma hL3_sub (C : C7Ctx α) : C.L3 ⊆ C.L := fun _ hb => (C.mem_L3.mp hb).1

private lemma hL3_card (C : C7Ctx α) : 2 ≤ C.L3.card := by
  have hsub : ((Finset.univ \ C.I).filter (fun x => (indepNbhd C.G C.I x).card = 3)).image
      (indepNbhd C.G C.I) ⊆ C.L3.image (fun b => insert b C.K) := by
    intro A hA
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hA
    have hzI : z ∉ C.I := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).2
    have hzc3 : (C.M z).card = 3 := (Finset.mem_filter.mp hz).2
    have hKsub : C.K ⊆ C.M z := C.hKall (C.M z) (Finset.mem_image.mpr ⟨z, hz, rfl⟩)
    have hs1 : (C.M z \ C.K).card = 1 := by
      have := Finset.card_sdiff_add_card_eq_card hKsub
      have hK2 := C.hK2
      omega
    obtain ⟨b, hb_mem⟩ := Finset.card_pos.mp (by omega : 0 < (C.M z \ C.K).card)
    have hbM : b ∈ C.M z := (Finset.mem_sdiff.mp hb_mem).1
    have hbnotK : b ∉ C.K := (Finset.mem_sdiff.mp hb_mem).2
    have hbL : b ∈ C.L := Finset.mem_sdiff.mpr ⟨C.hM_sub z hbM, hbnotK⟩
    have hzB3 : z ∈ C.B3 b := (C.hB3_iff hbL).mpr ⟨hzI, hzc3, hbM⟩
    exact Finset.mem_image.mpr ⟨b, C.mem_L3.mpr ⟨hbL, ⟨z, hzB3⟩⟩, (C.mem_B3.mp hzB3).2.symm⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_image_le (s := C.L3) (f := fun b => insert b C.K)
  have h3 := C.hF3_ge2
  omega

private lemma hL3_other (C : C7Ctx α) (x : α) : ∃ b ∈ C.L3, b ≠ x :=
  Finset.exists_mem_ne (by have := C.hL3_card; omega : 1 < C.L3.card) x

private lemma hBhi_notI (C : C7Ctx α) {b x : α} (hx : x ∈ C.Bhi b) : x ∉ C.I := by
  rcases Finset.mem_union.mp hx with h3 | h2
  · exact (C.mem_B3.mp h3).1
  · exact (C.mem_B2.mp h2).1

private lemma hBhi_adj_b (C : C7Ctx α) {b x : α} (hx : x ∈ C.Bhi b) : C.G.Adj x b := by
  rcases Finset.mem_union.mp hx with h3 | h2
  · exact C.hB3_adj_b h3
  · exact C.hB2_adj_b h2

private lemma hBhi_not_adj_L (C : C7Ctx α) {b b' x : α} (hb : b ∈ C.L) (hx : x ∈ C.Bhi b)
    (hb' : b' ∈ C.L) (hne : b' ≠ b) : ¬C.G.Adj x b' := by
  rcases Finset.mem_union.mp hx with h3 | h2
  · exact C.hB3_not_adj_L h3 hb' hne
  · exact C.hB2_not_adj_L hb h2 hb' hne

private lemma hBhi_adj_some_K (C : C7Ctx α) {b x : α} (hx : x ∈ C.Bhi b) :
    ∃ a ∈ C.K, C.G.Adj x a := by
  rcases Finset.mem_union.mp hx with h3 | h2
  · obtain ⟨k₀, hk₀, _, _, _, _⟩ := C.hK_pair
    exact ⟨k₀, hk₀, C.hB3_adj_K h3 hk₀⟩
  · obtain ⟨a, ha⟩ := (C.mem_B2.mp h2).2.2.2
    exact ⟨a, (Finset.mem_inter.mp ha).2, (mem_indepNbhd.mp (Finset.mem_inter.mp ha).1).2⟩

private lemma adj_s2L_B3 (C : C7Ctx α) {b₁ b₂ x z : α}
    (hb₁ : b₁ ∈ C.L) (hb₂ : b₂ ∈ C.L) (h12 : b₁ ≠ b₂)
    (hx : x ∈ C.S2L b₁ b₂) (hz : z ∈ C.B3 b₁) : C.G.Adj x z := by
  have hxI := (C.mem_S2L.mp hx).1
  have hxM := (C.mem_S2L.mp hx).2
  have hzI := (C.mem_B3.mp hz).1
  have hzM := (C.mem_B3.mp hz).2
  have hinter : indepNbhd C.G C.I x ∩ indepNbhd C.G C.I z = {b₁} := by
    change C.M x ∩ C.M z = {b₁}
    rw [hxM, hzM]
    ext w
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1 | h2, h3 | hwK⟩
      · exact h1
      · exact h1
      · exact (h12 (h3.symm.trans h2)).elim
      · exact (C.hL_notK hb₂ (h2 ▸ hwK)).elim
    · rintro rfl
      exact ⟨Or.inl rfl, Or.inl rfl⟩
  have hcx : (indepNbhd C.G C.I x).card = 2 := by
    change (C.M x).card = 2; rw [hxM, Finset.card_pair h12]
  have hcz : (indepNbhd C.G C.I z).card = 3 := C.hB3_card hb₁ hz
  exact ut2_adj_of_inter_one C.ht5 C.hIind hxI hzI (by rw [hinter, Finset.card_singleton]) (by omega)

private lemma not_adj_s2L_B3 (C : C7Ctx α) {b₁ b₂ b₃ x z : α}
    (hb₁ : b₁ ∈ C.L) (hb₂ : b₂ ∈ C.L) (hb₃ : b₃ ∈ C.L)
    (h12 : b₁ ≠ b₂) (h13 : b₁ ≠ b₃) (h23 : b₂ ≠ b₃)
    (hx : x ∈ C.S2L b₁ b₂) (hz : z ∈ C.B3 b₃) : ¬C.G.Adj x z := by
  have hxI := (C.mem_S2L.mp hx).1
  have hxM := (C.mem_S2L.mp hx).2
  have hzI := (C.mem_B3.mp hz).1
  have hzM := (C.mem_B3.mp hz).2
  have hdisj : Disjoint (indepNbhd C.G C.I x) (indepNbhd C.G C.I z) := by
    rw [Finset.disjoint_left]
    intro w hwx hwz
    change w ∈ C.M x at hwx
    change w ∈ C.M z at hwz
    rw [hxM, Finset.mem_insert, Finset.mem_singleton] at hwx
    rw [hzM, Finset.mem_insert] at hwz
    rcases hwx with rfl | rfl <;> rcases hwz with h | hK
    · exact h13 h
    · exact C.hL_notK hb₁ hK
    · exact h23 h
    · exact C.hL_notK hb₂ hK
  have hcx : (indepNbhd C.G C.I x).card = 2 := by
    change (C.M x).card = 2; rw [hxM, Finset.card_pair h12]
  have hcz : (indepNbhd C.G C.I z).card = 3 := C.hB3_card hb₃ hz
  exact ut2_not_adj_of_disjoint C.ht5 C.hIind hxI hzI hdisj (by omega)

private lemma adj_B2_B3 (C : C7Ctx α) {b₁ b₂ y z : α}
    (hb₁ : b₁ ∈ C.L) (hb₂ : b₂ ∈ C.L) (h12 : b₁ ≠ b₂)
    (hy : y ∈ C.B2 b₁) (hz : z ∈ C.B3 b₂) : C.G.Adj y z := by
  have hyI := (C.mem_B2.mp hy).1
  have hzI := (C.mem_B3.mp hz).1
  have hzM := (C.mem_B3.mp hz).2
  obtain ⟨a, haK, hyM⟩ := C.hB2_pair hb₁ hy
  have hinter : indepNbhd C.G C.I y ∩ indepNbhd C.G C.I z = {a} := by
    change C.M y ∩ C.M z = {a}
    rw [hyM, hzM]
    ext w
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, rfl | hwK⟩
      · rfl
      · rfl
      · exact (h12 rfl).elim
      · exact (C.hL_notK hb₁ hwK).elim
    · rintro rfl
      exact ⟨Or.inl rfl, Or.inr haK⟩
  have hcy : (indepNbhd C.G C.I y).card = 2 := (C.mem_B2.mp hy).2.1
  have hcz : (indepNbhd C.G C.I z).card = 3 := C.hB3_card hb₂ hz
  exact ut2_adj_of_inter_one C.ht5 C.hIind hyI hzI (by rw [hinter, Finset.card_singleton]) (by omega)

private lemma not_adj_S1_B3 (C : C7Ctx α) {b₁ b₂ u z : α}
    (hb₁ : b₁ ∈ C.L) (hb₂ : b₂ ∈ C.L) (h12 : b₁ ≠ b₂)
    (hu : u ∈ C.S1 b₁) (hz : z ∈ C.B3 b₂) : ¬C.G.Adj u z := by
  have huI := (C.mem_S1.mp hu).1
  have huM := (C.mem_S1.mp hu).2
  have hzI := (C.mem_B3.mp hz).1
  have hzM := (C.mem_B3.mp hz).2
  have hdisj : Disjoint (indepNbhd C.G C.I u) (indepNbhd C.G C.I z) := by
    rw [Finset.disjoint_left]
    intro w hwu hwz
    change w ∈ C.M u at hwu
    change w ∈ C.M z at hwz
    rw [huM, Finset.mem_singleton] at hwu
    rw [hwu, hzM, Finset.mem_insert] at hwz
    rcases hwz with h | hK
    · exact h12 h
    · exact C.hL_notK hb₁ hK
  have hcu : (indepNbhd C.G C.I u).card = 1 := by
    change (C.M u).card = 1; rw [huM, Finset.card_singleton]
  have hcz : (indepNbhd C.G C.I z).card = 3 := C.hB3_card hb₂ hz
  exact ut2_not_adj_of_disjoint C.ht5 C.hIind huI hzI hdisj (by omega)

private lemma not_adj_s2L_S2K (C : C7Ctx α) {b₁ b₂ x q : α}
    (hb₁ : b₁ ∈ C.L) (hb₂ : b₂ ∈ C.L) (h12 : b₁ ≠ b₂)
    (hx : x ∈ C.S2L b₁ b₂) (hq : q ∈ C.S2K) : ¬C.G.Adj x q := by
  have hxI := (C.mem_S2L.mp hx).1
  have hxM := (C.mem_S2L.mp hx).2
  have hqI := (C.mem_S2K.mp hq).1
  have hqM := (C.mem_S2K.mp hq).2
  have hdisj : Disjoint (indepNbhd C.G C.I x) (indepNbhd C.G C.I q) := by
    rw [Finset.disjoint_left]
    intro w hwx hwq
    change w ∈ C.M x at hwx
    change w ∈ C.M q at hwq
    rw [hxM, Finset.mem_insert, Finset.mem_singleton] at hwx
    rw [hqM] at hwq
    rcases hwx with rfl | rfl
    · exact C.hL_notK hb₁ hwq
    · exact C.hL_notK hb₂ hwq
  have hcx : (indepNbhd C.G C.I x).card = 2 := by
    change (C.M x).card = 2; rw [hxM, Finset.card_pair h12]
  have hcq : (indepNbhd C.G C.I q).card = 2 := by
    change (C.M q).card = 2; rw [hqM, C.hK2]
  exact ut2_not_adj_of_disjoint C.ht5 C.hIind hxI hqI hdisj (by omega)

private lemma not_adj_s2L_B2_disj (C : C7Ctx α) {b₁ b₂ b₃ x y : α}
    (hb₁ : b₁ ∈ C.L) (hb₂ : b₂ ∈ C.L) (hb₃ : b₃ ∈ C.L)
    (h12 : b₁ ≠ b₂) (h13 : b₁ ≠ b₃) (h23 : b₂ ≠ b₃)
    (hx : x ∈ C.S2L b₁ b₂) (hy : y ∈ C.B2 b₃) : ¬C.G.Adj x y := by
  have hxI := (C.mem_S2L.mp hx).1
  have hxM := (C.mem_S2L.mp hx).2
  have hyI := (C.mem_B2.mp hy).1
  obtain ⟨a, haK, hyM⟩ := C.hB2_pair hb₃ hy
  have hdisj : Disjoint (indepNbhd C.G C.I x) (indepNbhd C.G C.I y) := by
    rw [Finset.disjoint_left]
    intro w hwx hwy
    change w ∈ C.M x at hwx
    change w ∈ C.M y at hwy
    rw [hxM, Finset.mem_insert, Finset.mem_singleton] at hwx
    rw [hyM, Finset.mem_insert, Finset.mem_singleton] at hwy
    rcases hwx with rfl | rfl <;> rcases hwy with rfl | rfl
    · exact C.hL_notK hb₁ haK
    · exact h13 rfl
    · exact C.hL_notK hb₂ haK
    · exact h23 rfl
  have hcx : (indepNbhd C.G C.I x).card = 2 := by
    change (C.M x).card = 2; rw [hxM, Finset.card_pair h12]
  have hcy : (indepNbhd C.G C.I y).card = 2 := (C.mem_B2.mp hy).2.1
  exact ut2_not_adj_of_disjoint C.ht5 C.hIind hxI hyI hdisj (by omega)

private lemma not_adj_s2L_s2L_disj (C : C7Ctx α) {b₁ b₂ c₁ c₂ x y : α}
    (h12 : b₁ ≠ b₂) (hc12 : c₁ ≠ c₂)
    (h1c1 : b₁ ≠ c₁) (h1c2 : b₁ ≠ c₂) (h2c1 : b₂ ≠ c₁) (h2c2 : b₂ ≠ c₂)
    (hx : x ∈ C.S2L b₁ b₂) (hy : y ∈ C.S2L c₁ c₂) : ¬C.G.Adj x y := by
  have hxI := (C.mem_S2L.mp hx).1
  have hxM := (C.mem_S2L.mp hx).2
  have hyI := (C.mem_S2L.mp hy).1
  have hyM := (C.mem_S2L.mp hy).2
  have hdisj : Disjoint (indepNbhd C.G C.I x) (indepNbhd C.G C.I y) := by
    rw [Finset.disjoint_left]
    intro w hwx hwy
    change w ∈ C.M x at hwx
    change w ∈ C.M y at hwy
    rw [hxM, Finset.mem_insert, Finset.mem_singleton] at hwx
    rw [hyM, Finset.mem_insert, Finset.mem_singleton] at hwy
    rcases hwx with rfl | rfl <;> rcases hwy with rfl | rfl
    · exact h1c1 rfl
    · exact h1c2 rfl
    · exact h2c1 rfl
    · exact h2c2 rfl
  have hcx : (indepNbhd C.G C.I x).card = 2 := by
    change (C.M x).card = 2; rw [hxM, Finset.card_pair h12]
  have hcy : (indepNbhd C.G C.I y).card = 2 := by
    change (C.M y).card = 2; rw [hyM, Finset.card_pair hc12]
  exact ut2_not_adj_of_disjoint C.ht5 C.hIind hxI hyI hdisj (by omega)

private lemma not_adj_B2_B2_diffK (C : C7Ctx α) {a₁ a₂ b₁ b₂ y₁ y₂ : α}
    (ha₁ : a₁ ∈ C.K) (ha₂ : a₂ ∈ C.K) (ha12 : a₁ ≠ a₂)
    (hb₁ : b₁ ∈ C.L) (hb₂ : b₂ ∈ C.L) (hb12 : b₁ ≠ b₂)
    (hy₁I : y₁ ∉ C.I) (hy₂I : y₂ ∉ C.I)
    (hM1 : C.M y₁ = {a₁, b₁}) (hM2 : C.M y₂ = {a₂, b₂}) : ¬C.G.Adj y₁ y₂ := by
  have hdisj : Disjoint (indepNbhd C.G C.I y₁) (indepNbhd C.G C.I y₂) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    change w ∈ C.M y₁ at hw1
    change w ∈ C.M y₂ at hw2
    rw [hM1, Finset.mem_insert, Finset.mem_singleton] at hw1
    rw [hM2, Finset.mem_insert, Finset.mem_singleton] at hw2
    rcases hw1 with rfl | rfl <;> rcases hw2 with rfl | rfl
    · exact ha12 rfl
    · exact C.hL_notK hb₂ ha₁
    · exact C.hL_notK hb₁ ha₂
    · exact hb12 rfl
  have hc1 : (indepNbhd C.G C.I y₁).card = 2 := by
    change (C.M y₁).card = 2
    rw [hM1, Finset.card_pair (fun h : a₁ = b₁ => C.hL_notK hb₁ (h ▸ ha₁))]
  have hc2 : (indepNbhd C.G C.I y₂).card = 2 := by
    change (C.M y₂).card = 2
    rw [hM2, Finset.card_pair (fun h : a₂ = b₂ => C.hL_notK hb₂ (h ▸ ha₂))]
  exact ut2_not_adj_of_disjoint C.ht5 C.hIind hy₁I hy₂I hdisj (by omega)

private lemma classify_out_I (C : C7Ctx α) {v : α} (hv : v ∉ C.I) :
    v ∈ C.SK ∨ 2 ≤ (C.M v ∩ C.L).card ∨ ∃ b ∈ C.L, v ∈ C.B3 b ∨ v ∈ C.B2 b ∨ v ∈ C.S1 b := by
  by_cases h0 : (C.M v ∩ C.L).card = 0
  · left
    refine C.mem_SK.mpr ⟨hv, fun a ha => ?_⟩
    by_contra haK
    have haL : a ∈ C.M v ∩ C.L := Finset.mem_inter.mpr ⟨ha, Finset.mem_sdiff.mpr ⟨C.hM_sub v ha, haK⟩⟩
    have := Finset.card_pos.mpr ⟨a, haL⟩
    omega
  · by_cases h2 : 2 ≤ (C.M v ∩ C.L).card
    · exact Or.inr (Or.inl h2)
    · right
      right
      have h1 : (C.M v ∩ C.L).card = 1 := by omega
      obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp h1
      have hb_int : b ∈ C.M v ∩ C.L := hb_eq.symm ▸ Finset.mem_singleton_self b
      have hbM : b ∈ C.M v := (Finset.mem_inter.mp hb_int).1
      have hbL : b ∈ C.L := (Finset.mem_inter.mp hb_int).2
      have hpos := C.hM_pos hv
      have hle := C.hle3 v hv
      change (C.M v).card ≤ 3 at hle
      by_cases hc3 : (C.M v).card = 3
      · exact ⟨b, hbL, Or.inl ((C.hB3_iff hbL).mpr ⟨hv, hc3, hbM⟩)⟩
      · by_cases hc2 : (C.M v).card = 2
        · have hneK : (C.M v ∩ C.K).Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty] at hemp
            have hsub : C.M v ⊆ C.M v ∩ C.L := fun a ha => by
              refine Finset.mem_inter.mpr ⟨ha, Finset.mem_sdiff.mpr ⟨C.hM_sub v ha, fun haK => ?_⟩⟩
              have : a ∈ C.M v ∩ C.K := Finset.mem_inter.mpr ⟨ha, haK⟩
              rw [hemp] at this
              exact Finset.notMem_empty a this
            have := Finset.card_le_card hsub
            omega
          exact ⟨b, hbL, Or.inr (Or.inl (C.mem_B2.mpr ⟨hv, hc2, hbM, hneK⟩))⟩
        · have hc1 : (C.M v).card = 1 := by omega
          have hMeq : C.M v = {b} := Finset.eq_singleton_iff_unique_mem.mpr
            ⟨hbM, fun x hx => Finset.card_le_one.mp (by omega : (C.M v).card ≤ 1) x hx b hbM⟩
          exact ⟨b, hbL, Or.inr (Or.inr (C.mem_S1.mpr ⟨hv, hMeq⟩))⟩

private lemma classify_SK (C : C7Ctx α) {q : α} (hq : q ∈ C.SK) :
    q ∈ C.S2K ∨ ∃ a ∈ C.K, q ∈ C.S1 a := by
  obtain ⟨hqI, hqK⟩ := C.mem_SK.mp hq
  have hpos := C.hM_pos hqI
  have hle : (C.M q).card ≤ 2 := (Finset.card_le_card hqK).trans (le_of_eq C.hK2)
  by_cases hc2 : (C.M q).card = 2
  · left
    exact C.mem_S2K.mpr ⟨hqI, Finset.eq_of_subset_of_card_le hqK (by rw [C.hK2, hc2])⟩
  · right
    have hc1 : (C.M q).card = 1 := by omega
    obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hc1
    have haK : a ∈ C.K := hqK (ha_eq.symm ▸ Finset.mem_singleton_self a)
    exact ⟨a, haK, C.mem_S1.mpr ⟨hqI, ha_eq⟩⟩

/-! ### Section 3: Step 3.3A — Arbitrary-Distance 2-Core Propagation -/

/-- **Step 3.3A (`k3_twoCore_propagation`)**: Every `y ∉ I` seeing `≥ 2` leaves of `L` has
`M(y) ⊆ L`, `|M(y)| = 2`, and `M(y) = {b₁, b₂}` with `b₁ ∈ L₃` and `b₂ ∈ L \ {b₁}`. -/
private lemma k3_twoCore_propagation (C : C7Ctx α)
    {y : α} (hy : y ∉ C.I) (h2 : 2 ≤ (C.M y ∩ C.L).card) :
    C.M y ⊆ C.L ∧ (C.M y).card = 2 ∧ ∃ b₁ ∈ C.L3, ∃ b₂ ∈ C.L, b₁ ≠ b₂ ∧ C.M y = {b₁, b₂} := by
  have hdisjK : Disjoint (C.M y) C.K := by
    rw [Finset.disjoint_left]
    intro a haM haK
    have hdisjKL : Disjoint (C.M y ∩ C.K) (C.M y ∩ C.L) :=
      Finset.disjoint_left.mpr fun w hwK hwL => C.hL_notK (Finset.mem_inter.mp hwL).2 (Finset.mem_inter.mp hwK).2
    have hsubU : (C.M y ∩ C.K) ∪ (C.M y ∩ C.L) ⊆ C.M y :=
      Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
    have hcardK1 : 1 ≤ (C.M y ∩ C.K).card := Finset.card_pos.mpr ⟨a, Finset.mem_inter.mpr ⟨haM, haK⟩⟩
    have hcardU := Finset.card_le_card hsubU
    rw [Finset.card_union_of_disjoint hdisjKL] at hcardU
    have hle3 : (C.M y).card ≤ 3 := C.hle3 y hy
    have hc3 : (C.M y).card = 3 := by omega
    have hKsub : C.K ⊆ C.M y := C.hKall (C.M y) (Finset.mem_image.mpr
      ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩, hc3⟩, rfl⟩)
    have hcardK2 : 2 ≤ (C.M y ∩ C.K).card := C.hK2 ▸ Finset.card_le_card (Finset.subset_inter hKsub Finset.Subset.rfl)
    omega
  have hsubL : C.M y ⊆ C.L := fun a ha =>
    Finset.mem_sdiff.mpr ⟨C.hM_sub y ha, Finset.disjoint_left.mp hdisjK ha⟩
  have hMy_ne3 : (C.M y).card ≠ 3 := by
    intro hc3
    have hKsub : C.K ⊆ C.M y := C.hKall (C.M y) (Finset.mem_image.mpr
      ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩, hc3⟩, rfl⟩)
    obtain ⟨k₀, hk₀, _, _, _, _⟩ := C.hK_pair
    exact Finset.disjoint_left.mp hdisjK (hKsub hk₀) hk₀
  have hle3 : (C.M y).card ≤ 3 := C.hle3 y hy
  have hge2 : 2 ≤ (C.M y).card := h2.trans (Finset.card_le_card Finset.inter_subset_left)
  have hc2 : (C.M y).card = 2 := by omega
  have hhitL3 : ∃ b₁ ∈ C.M y, b₁ ∈ C.L3 := by
    by_contra hnone
    push Not at hnone
    have hSm_ne : (Finset.univ.filter (fun z : α => z ∉ C.I ∧ (indepNbhd C.G C.I z).card = 3)).Nonempty := by
      obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (by have := C.hL3_card; omega : 0 < C.L3.card)
      obtain ⟨z₀, hz₀⟩ := (C.mem_L3.mp hb₀).2
      have hspec := (C.hB3_iff (C.hL3_sub hb₀)).mp hz₀
      exact ⟨z₀, Finset.mem_filter.mpr ⟨Finset.mem_univ z₀, hspec.1, hspec.2.1⟩⟩
    have htool := k3_no_disjoint_multiLeaf C.G C.hconn C.ht5 C.hIind (m := 3) (by omega) C.hle3 hSm_ne
    dsimp only at htool
    have hsub_out : indepNbhd C.G C.I y ⊆
        C.I \ (Finset.univ.filter (fun z : α => z ∉ C.I ∧ (indepNbhd C.G C.I z).card = 3)).biUnion
          (indepNbhd C.G C.I) := by
      intro a ha
      refine Finset.mem_sdiff.mpr ⟨C.hM_sub y ha, fun haA => ?_⟩
      obtain ⟨z, hzSm, haz⟩ := Finset.mem_biUnion.mp haA
      have hzI := (Finset.mem_filter.mp hzSm).2.1
      have hzc3 := (Finset.mem_filter.mp hzSm).2.2
      have haL : a ∈ C.L := hsubL ha
      exact hnone a ha (C.mem_L3.mpr ⟨haL, ⟨z, (C.hB3_iff haL).mpr ⟨hzI, hzc3, haz⟩⟩⟩)
    have hle1 := htool y hy hsub_out
    change (C.M y).card ≤ 1 at hle1
    omega
  obtain ⟨b₁, hb₁M, hb₁L3⟩ := hhitL3
  have her1 : ((C.M y).erase b₁).card = 1 := by rw [Finset.card_erase_of_mem hb₁M, hc2]
  obtain ⟨b₂, hb₂_eq⟩ := Finset.card_eq_one.mp her1
  have hb₂_er : b₂ ∈ (C.M y).erase b₁ := hb₂_eq.symm ▸ Finset.mem_singleton_self b₂
  have hb12 : b₁ ≠ b₂ := (Finset.mem_erase.mp hb₂_er).1.symm
  have hb₂M : b₂ ∈ C.M y := (Finset.mem_erase.mp hb₂_er).2
  have hMeq : C.M y = {b₁, b₂} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact hb₁M
      · exact hb₂M
    · rw [Finset.card_pair hb12, hc2]
  exact ⟨hsubL, hc2, b₁, hb₁L3, b₂, hsubL hb₂M, hb12, hMeq⟩

/-! ### Section 4: Killswitch 1 — 2-Core-Leaf Vertex `x = {b₁, b₂}` (`b₁, b₂ ∈ L₃`) -/

private lemma kill1_B3_adj (C : C7Ctx α)
    {ba bb x za b₃ z₃ : α} (hbaL : ba ∈ C.L) (hbbL : bb ∈ C.L) (hab : ba ≠ bb)
    (hx : x ∈ C.S2L ba bb) (hza : za ∈ C.B3 ba)
    (hb₃ : b₃ ∈ C.L) (h3a : b₃ ≠ ba) (h3b : b₃ ≠ bb) (hz₃ : z₃ ∈ C.B3 b₃) :
    C.G.Adj z₃ za := by
  by_contra hnadj
  obtain ⟨k₀, hk₀, _, _, _, _⟩ := C.hK_pair
  exact no_P6 C.ht5 (C.hB3_adj_b hz₃).symm (C.hB3_adj_K hz₃ hk₀) (C.hB3_adj_K hza hk₀).symm
    (C.adj_s2L_B3 hbaL hbbL hab hx hza).symm (C.hS2L_adj_r hx)
    (C.hI_not_adj (C.hL_sub hb₃) (C.hKI hk₀)) (fun h => C.hB3_not_adj_L hza hb₃ h3a h.symm)
    (fun h => C.hS2L_not_adj_I hx (C.hL_sub hb₃) h3a h3b h.symm) (C.hI_not_adj (C.hL_sub hb₃) (C.hL_sub hbbL))
    hnadj (fun h => C.not_adj_s2L_B3 hbaL hbbL hb₃ hab h3a.symm h3b.symm hx hz₃ h.symm)
    (C.hB3_not_adj_L hz₃ hbbL h3b.symm)
    (fun h => C.hS2L_not_adj_K hbaL hbbL hx hk₀ h.symm) (C.hI_not_adj (C.hKI hk₀) (C.hL_sub hbbL))
    (C.hB3_not_adj_L hza hbbL hab.symm)

private lemma kill1_B2_empty (C : C7Ctx α)
    {b₁ b₂ x z₁ b₃ : α} (hb₁L : b₁ ∈ C.L) (hb₂L : b₂ ∈ C.L) (h12 : b₁ ≠ b₂)
    (hx : x ∈ C.S2L b₁ b₂) (hz₁ : z₁ ∈ C.B3 b₁)
    (hb₃ : b₃ ∈ C.L) (h31 : b₃ ≠ b₁) (h32 : b₃ ≠ b₂) : C.B2 b₃ = ∅ := by
  ext y
  simp only [Finset.notMem_empty, iff_false]
  intro hy
  obtain ⟨a, haK, hyM⟩ := C.hB2_pair hb₃ hy
  obtain ⟨a', ha'K, ha'a, _⟩ := C.hK_other haK
  exact no_claw6 C.ht5 (C.hB3_adj_K hz₁ ha'K) (C.adj_s2L_B3 hb₁L hb₂L h12 hx hz₁).symm
    (C.adj_B2_B3 hb₃ hb₁L h31 hy hz₁).symm (C.hS2L_adj_r hx) (C.hB2_adj_b hy)
    (C.not_adj_s2L_B2_disj hb₁L hb₂L hb₃ h12 h31.symm h32.symm hx hy)
    (fun h => C.hS2L_not_adj_K hb₁L hb₂L hx ha'K h.symm) (fun h => C.hB2_not_adj_otherK hb₃ hyM ha'K ha'a h.symm)
    (C.hB3_not_adj_L hz₁ hb₂L h12.symm) (C.hI_not_adj (C.hKI ha'K) (C.hL_sub hb₂L))
    (C.hB2_not_adj_L hb₃ hy hb₂L h32.symm) (C.hB3_not_adj_L hz₁ hb₃ h31)
    (C.hI_not_adj (C.hKI ha'K) (C.hL_sub hb₃)) (C.hS2L_not_adj_I hx (C.hL_sub hb₃) h31 h32)
    (C.hI_not_adj (C.hL_sub hb₂L) (C.hL_sub hb₃))

private lemma kill1_no_multiLeaf_hit (C : C7Ctx α)
    {b₁ b₂ x z₁ z₂ : α} (hb₁L : b₁ ∈ C.L) (hb₂L : b₂ ∈ C.L) (h12 : b₁ ≠ b₂)
    (hx : x ∈ C.S2L b₁ b₂) (hz₁ : z₁ ∈ C.B3 b₁) (hz₂ : z₂ ∈ C.B3 b₂)
    {b₃ y : α} (hb₃ : b₃ ∈ C.L) (h31 : b₃ ≠ b₁) (h32 : b₃ ≠ b₂)
    (hyI : y ∉ C.I) (h2L : 2 ≤ (C.M y ∩ C.L).card) : b₃ ∉ C.M y := by
  intro hb3M
  obtain ⟨_, _, c₁, hc₁L3, c₂, hc₂L, hc12, hyM⟩ := C.k3_twoCore_propagation hyI h2L
  obtain ⟨k₀, hk₀, k₁, hk₁, hk01, _⟩ := C.hK_pair
  have hx' : x ∈ C.S2L b₂ b₁ := C.mem_S2L.mpr ⟨(C.mem_S2L.mp hx).1, by rw [(C.mem_S2L.mp hx).2, Finset.pair_comm]⟩
  have hshare : ∀ {ba bb za zb : α}, ba ∈ C.L → bb ∈ C.L → ba ≠ bb → b₃ ≠ ba → b₃ ≠ bb →
      x ∈ C.S2L ba bb → za ∈ C.B3 ba → zb ∈ C.B3 bb → y ∈ C.S2L ba b₃ → False := by
    intro ba bb za zb hbaL hbbL hab h3a h3b hxab hza hzb hyab
    by_cases hxy : C.G.Adj x y
    · exact no_broom6 C.ht5 (C.hS2L_adj_r hyab).symm hxy.symm (C.adj_s2L_B3 hbbL hbaL hab.symm
          (C.mem_S2L.mpr ⟨(C.mem_S2L.mp hxab).1, by rw [(C.mem_S2L.mp hxab).2, Finset.pair_comm]⟩) hzb)
        (C.hB3_adj_K hzb hk₀) (C.hB3_adj_K hzb hk₁)
        (fun h => C.hS2L_not_adj_I hxab (C.hL_sub hb₃) h3a h3b h.symm)
        (fun h => C.hB3_not_adj_L hzb hb₃ h3b h.symm)
        (C.hI_not_adj (C.hL_sub hb₃) (C.hKI hk₀)) (C.hI_not_adj (C.hL_sub hb₃) (C.hKI hk₁))
        (C.not_adj_s2L_B3 hbaL hb₃ hbbL h3a.symm hab h3b hyab hzb)
        (C.hS2L_not_adj_K hbaL hb₃ hyab hk₀) (C.hS2L_not_adj_K hbaL hb₃ hyab hk₁)
        (C.hS2L_not_adj_K hbaL hbbL hxab hk₀) (C.hS2L_not_adj_K hbaL hbbL hxab hk₁)
        (C.hI_not_adj (C.hKI hk₀) (C.hKI hk₁)) hk01
    · exact no_claw6 C.ht5 (C.hB3_adj_K hza hk₀) (C.adj_s2L_B3 hbaL hbbL hab hxab hza).symm
        (C.adj_s2L_B3 hbaL hb₃ h3a.symm hyab hza).symm (C.hS2L_adj_r hxab) (C.hS2L_adj_r hyab)
        hxy (fun h => C.hS2L_not_adj_K hbaL hbbL hxab hk₀ h.symm)
        (fun h => C.hS2L_not_adj_K hbaL hb₃ hyab hk₀ h.symm)
        (C.hB3_not_adj_L hza hbbL hab.symm) (C.hI_not_adj (C.hKI hk₀) (C.hL_sub hbbL))
        (C.hS2L_not_adj_I hyab (C.hL_sub hbbL) hab.symm h3b.symm)
        (C.hB3_not_adj_L hza hb₃ h3a) (C.hI_not_adj (C.hKI hk₀) (C.hL_sub hb₃))
        (C.hS2L_not_adj_I hxab (C.hL_sub hb₃) h3a h3b) (C.hI_not_adj (C.hL_sub hbbL) (C.hL_sub hb₃))
  have hdisj : c₁ ≠ b₁ → c₁ ≠ b₂ → c₂ ≠ b₁ → c₂ ≠ b₂ → False := by
    intro h11 h12' h21 h22
    obtain ⟨zc₁, hzc₁⟩ := (C.mem_L3.mp hc₁L3).2
    have hc₁L := C.hL3_sub hc₁L3
    have hyS : y ∈ C.S2L c₁ c₂ := C.mem_S2L.mpr ⟨hyI, hyM⟩
    exact no_P6 C.ht5 (C.hS2L_adj_r hyS).symm (C.adj_s2L_B3 hc₁L hc₂L hc12 hyS hzc₁)
      (C.kill1_B3_adj hb₁L hb₂L h12 hx hz₁ hc₁L h11 h12' hzc₁) (C.adj_s2L_B3 hb₁L hb₂L h12 hx hz₁).symm
      (C.hS2L_adj_r hx)
      (fun h => C.hB3_not_adj_L hzc₁ hc₂L hc12.symm h.symm)
      (fun h => C.hB3_not_adj_L hz₁ hc₂L h21 h.symm)
      (fun h => C.hS2L_not_adj_I hx (C.hL_sub hc₂L) h21 h22 h.symm) (C.hI_not_adj (C.hL_sub hc₂L) (C.hL_sub hb₂L))
      (C.not_adj_s2L_B3 hc₁L hc₂L hb₁L hc12 h11 h21 hyS hz₁)
      (C.not_adj_s2L_s2L_disj hc12 h12 h11 h12' h21 h22 hyS hx)
      (C.hS2L_not_adj_I hyS (C.hL_sub hb₂L) h12'.symm h22.symm)
      (fun h => C.not_adj_s2L_B3 hb₁L hb₂L hc₁L h12 h11.symm h12'.symm hx hzc₁ h.symm)
      (C.hB3_not_adj_L hzc₁ hb₂L h12'.symm) (C.hB3_not_adj_L hz₁ hb₂L h12.symm)
  rw [hyM, Finset.mem_insert, Finset.mem_singleton] at hb3M
  rcases hb3M with rfl | rfl
  · by_cases h21 : c₂ = b₁
    · exact hshare hb₁L hb₂L h12 h31 h32 hx hz₁ hz₂ (C.mem_S2L.mpr ⟨hyI, by rw [hyM, h21, Finset.pair_comm]⟩)
    · by_cases h22 : c₂ = b₂
      · exact hshare hb₂L hb₁L h12.symm h32 h31 hx' hz₂ hz₁ (C.mem_S2L.mpr ⟨hyI, by rw [hyM, h22, Finset.pair_comm]⟩)
      · exact hdisj h31 h32 h21 h22
  · by_cases h11 : c₁ = b₁
    · exact hshare hb₁L hb₂L h12 h31 h32 hx hz₁ hz₂ (C.mem_S2L.mpr ⟨hyI, by rw [hyM, h11]⟩)
    · by_cases h12' : c₁ = b₂
      · exact hshare hb₂L hb₁L h12.symm h32 h31 hx' hz₂ hz₁ (C.mem_S2L.mpr ⟨hyI, by rw [hyM, h12']⟩)
      · exact hdisj h11 h12' h31 h32

private lemma kill1_S1_not_s2L (C : C7Ctx α)
    {b₁ b₂ z₁ b u y : α} (hb₁L : b₁ ∈ C.L) (hb₂L : b₂ ∈ C.L) (h12 : b₁ ≠ b₂) (hz₁ : z₁ ∈ C.B3 b₁)
    (hbL : b ∈ C.L) (hb1 : b ≠ b₁) (hb2 : b ≠ b₂) (hu : u ∈ C.S1 b) (hy : y ∈ C.S2L b₁ b₂) :
    ¬C.G.Adj u y := by
  intro huy
  obtain ⟨k₀, hk₀, k₁, hk₁, hk01, _⟩ := C.hK_pair
  exact no_broom6 C.ht5 (C.hS1_adj hu).symm huy (C.adj_s2L_B3 hb₁L hb₂L h12 hy hz₁)
    (C.hB3_adj_K hz₁ hk₀) (C.hB3_adj_K hz₁ hk₁)
    (fun h => C.hS2L_not_adj_I hy (C.hL_sub hbL) hb1 hb2 h.symm)
    (fun h => C.hB3_not_adj_L hz₁ hbL hb1 h.symm)
    (C.hI_not_adj (C.hL_sub hbL) (C.hKI hk₀)) (C.hI_not_adj (C.hL_sub hbL) (C.hKI hk₁))
    (C.not_adj_S1_B3 hbL hb₁L hb1 hu hz₁)
    (C.hS1_L_not_adj_K hbL hu hk₀) (C.hS1_L_not_adj_K hbL hu hk₁)
    (C.hS2L_not_adj_K hb₁L hb₂L hy hk₀) (C.hS2L_not_adj_K hb₁L hb₂L hy hk₁)
    (C.hI_not_adj (C.hKI hk₀) (C.hKI hk₁)) hk01

private lemma kill1_S1_not_SK (C : C7Ctx α)
    {b₁ b₂ x z₁ b₃ u w : α} (hb₁L : b₁ ∈ C.L) (hb₂L : b₂ ∈ C.L) (h12 : b₁ ≠ b₂)
    (hx : x ∈ C.S2L b₁ b₂) (hz₁ : z₁ ∈ C.B3 b₁)
    (hb₃ : b₃ ∈ C.L) (h31 : b₃ ≠ b₁) (h32 : b₃ ≠ b₂) (hu : u ∈ C.S1 b₃) (hwSK : w ∈ C.SK) :
    ¬C.G.Adj u w := by
  intro huw
  have hu_nx : ¬C.G.Adj u x := C.kill1_S1_not_s2L hb₁L hb₂L h12 hz₁ hb₃ h31 h32 hu hx
  have hw_nx : ¬C.G.Adj w x := fun hwx =>
    no_broom6 C.ht5 (C.hS1_adj hu).symm huw hwx (C.hS2L_adj_l hx) (C.hS2L_adj_r hx)
      (fun h => C.hSK_not_adj_L hwSK hb₃ h.symm) (fun h => C.hS2L_not_adj_I hx (C.hL_sub hb₃) h31 h32 h.symm)
      (C.hI_not_adj (C.hL_sub hb₃) (C.hL_sub hb₁L)) (C.hI_not_adj (C.hL_sub hb₃) (C.hL_sub hb₂L))
      hu_nx (C.hS1_not_adj_I hu (C.hL_sub hb₁L) h31.symm) (C.hS1_not_adj_I hu (C.hL_sub hb₂L) h32.symm)
      (C.hSK_not_adj_L hwSK hb₁L) (C.hSK_not_adj_L hwSK hb₂L) (C.hI_not_adj (C.hL_sub hb₁L) (C.hL_sub hb₂L)) h12
  obtain ⟨a, haM⟩ := Finset.card_pos.mp (by have := C.hM_pos (C.mem_SK.mp hwSK).1; omega : 0 < (C.M w).card)
  have haK : a ∈ C.K := (C.mem_SK.mp hwSK).2 haM
  have hwa : C.G.Adj w a := (mem_indepNbhd.mp haM).2
  have hunz1 : ¬C.G.Adj u z₁ := C.not_adj_S1_B3 hb₃ hb₁L h31 hu hz₁
  by_cases hwz1 : C.G.Adj w z₁
  · exact no_P6 C.ht5 (C.hS2L_adj_r hx).symm (C.adj_s2L_B3 hb₁L hb₂L h12 hx hz₁) hwz1.symm huw.symm (C.hS1_adj hu)
      (fun h => C.hB3_not_adj_L hz₁ hb₂L h12.symm h.symm) (fun h => C.hSK_not_adj_L hwSK hb₂L h.symm)
      (fun h => C.hS1_not_adj_I hu (C.hL_sub hb₂L) h32.symm h.symm) (C.hI_not_adj (C.hL_sub hb₂L) (C.hL_sub hb₃))
      (fun h => hw_nx h.symm) (fun h => hu_nx h.symm) (C.hS2L_not_adj_I hx (C.hL_sub hb₃) h31 h32)
      (fun h => hunz1 h.symm) (C.hB3_not_adj_L hz₁ hb₃ h31) (C.hSK_not_adj_L hwSK hb₃)
  · exact no_P6 C.ht5 (C.hS2L_adj_r hx).symm (C.adj_s2L_B3 hb₁L hb₂L h12 hx hz₁) (C.hB3_adj_K hz₁ haK)
      hwa.symm huw.symm
      (fun h => C.hB3_not_adj_L hz₁ hb₂L h12.symm h.symm) (C.hI_not_adj (C.hL_sub hb₂L) (C.hKI haK))
      (fun h => C.hSK_not_adj_L hwSK hb₂L h.symm) (fun h => C.hS1_not_adj_I hu (C.hL_sub hb₂L) h32.symm h.symm)
      (C.hS2L_not_adj_K hb₁L hb₂L hx haK) (fun h => hw_nx h.symm) (fun h => hu_nx h.symm)
      (fun h => hwz1 h.symm) (fun h => hunz1 h.symm) (fun h => C.hS1_L_not_adj_K hb₃ hu haK h.symm)

private lemma kill1_S1_isolated (C : C7Ctx α)
    {b₁ b₂ x z₁ z₂ : α} (hb₁ : b₁ ∈ C.L3) (hb₂ : b₂ ∈ C.L3) (h12 : b₁ ≠ b₂)
    (hx : x ∈ C.S2L b₁ b₂) (hz₁ : z₁ ∈ C.B3 b₁) (hz₂ : z₂ ∈ C.B3 b₂)
    {b₃ u w : α} (hb₃ : b₃ ∈ C.L) (h31 : b₃ ≠ b₁) (h32 : b₃ ≠ b₂)
    (hu : u ∈ C.S1 b₃) (hw_out : w ∉ C.B3 b₃ ∪ insert b₃ (C.S1 b₃)) (huw : C.G.Adj u w) :
    b₃ ∉ C.L3 ∧ ∃ b₄ ∈ C.L, b₄ ∉ C.L3 ∧ b₄ ≠ b₃ ∧ w ∈ C.S1 b₄ := by
  have hb₁L := C.hL3_sub hb₁; have hb₂L := C.hL3_sub hb₂
  have hx' : x ∈ C.S2L b₂ b₁ := C.mem_S2L.mpr ⟨(C.mem_S2L.mp hx).1, by rw [(C.mem_S2L.mp hx).2, Finset.pair_comm]⟩
  obtain ⟨k₀, hk₀, _, _, _, _⟩ := C.hK_pair
  by_cases hwI : w ∈ C.I
  · exfalso
    exact C.hS1_not_adj_I hu hwI (fun h => hw_out (Finset.mem_union_right _ (by rw [h]; exact Finset.mem_insert_self b₃ _))) huw
  · rcases C.classify_out_I hwI with hwSK | hw2L | ⟨b, hbL, hwB3 | hwB2 | hwS1⟩
    · exact (C.kill1_S1_not_SK hb₁L hb₂L h12 hx hz₁ hb₃ h31 h32 hu hwSK huw).elim
    · exfalso
      obtain ⟨hsubL, hc2, _, _, _, _, _, _⟩ := C.k3_twoCore_propagation hwI hw2L
      have hsub12 : C.M w ⊆ {b₁, b₂} := fun a ha => by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra hnot; push Not at hnot
        exact C.kill1_no_multiLeaf_hit hb₁L hb₂L h12 hx hz₁ hz₂ (hsubL ha) hnot.1 hnot.2 hwI hw2L ha
      exact C.kill1_S1_not_s2L hb₁L hb₂L h12 hz₁ hb₃ h31 h32 hu
        (C.mem_S2L.mpr ⟨hwI, Finset.eq_of_subset_of_card_le hsub12 (by rw [Finset.card_pair h12, hc2])⟩) huw
    · exact (C.not_adj_S1_B3 hb₃ hbL (fun h => hw_out (Finset.mem_union_left _ (h.symm ▸ hwB3))) hu hwB3 huw).elim
    · exfalso
      have hb12 : b = b₁ ∨ b = b₂ := by
        by_contra hnot; push Not at hnot
        have hemp := C.kill1_B2_empty hb₁L hb₂L h12 hx hz₁ hbL hnot.1 hnot.2
        rw [hemp] at hwB2; exact Finset.notMem_empty w hwB2
      obtain ⟨a, haK, hwM⟩ := C.hB2_pair hbL hwB2
      obtain ⟨a', ha'K, ha'a, _⟩ := C.hK_other haK
      have hkillB2 : ∀ {bo zo : α}, bo ∈ C.L → b ≠ bo → b ≠ b₃ → bo ≠ b₃ → zo ∈ C.B3 bo → False :=
        fun hboL hbo hbb3 hbo3 hzo => no_broom6 C.ht5 (C.hS1_adj hu).symm huw
          (C.adj_B2_B3 hbL hboL hbo hwB2 hzo) (C.hB3_adj_K hzo ha'K) (C.hB3_adj_b hzo)
          (fun h => C.hB2_not_adj_L hbL hwB2 hb₃ hbb3.symm h.symm)
          (fun h => C.hB3_not_adj_L hzo hb₃ hbo3.symm h.symm)
          (C.hI_not_adj (C.hL_sub hb₃) (C.hKI ha'K)) (C.hI_not_adj (C.hL_sub hb₃) (C.hL_sub hboL))
          (C.not_adj_S1_B3 hb₃ hboL hbo3.symm hu hzo) (C.hS1_L_not_adj_K hb₃ hu ha'K)
          (C.hS1_not_adj_I hu (C.hL_sub hboL) hbo3)
          (C.hB2_not_adj_otherK hbL hwM ha'K ha'a) (C.hB2_not_adj_L hbL hwB2 hboL hbo.symm)
          (C.hI_not_adj (C.hKI ha'K) (C.hL_sub hboL)) (fun h => C.hL_notK hboL (h ▸ ha'K))
      rcases hb12 with rfl | rfl
      · exact hkillB2 hb₂L h12 h31.symm h32.symm hz₂
      · exact hkillB2 hb₁L h12.symm h32.symm h31.symm hz₁
    · have hbb3 : b ≠ b₃ := fun h => hw_out (Finset.mem_union_right _ (Finset.mem_insert_of_mem (h ▸ hwS1)))
      have hkill12 : ∀ {ba bb zb : α}, ba ∈ C.L → bb ∈ C.L → ba ≠ bb → b₃ ≠ ba → b₃ ≠ bb →
          b = ba → x ∈ C.S2L ba bb → zb ∈ C.B3 bb → False := by
        intro ba bb zb hbaL hbbL hab h3a h3b hbeq hxab hzb
        subst hbeq
        have hxzb := C.adj_s2L_B3 hbbL hbaL hab.symm
          (C.mem_S2L.mpr ⟨(C.mem_S2L.mp hxab).1, by rw [(C.mem_S2L.mp hxab).2, Finset.pair_comm]⟩) hzb
        have hu_nx := C.kill1_S1_not_s2L hb₁L hb₂L h12 hz₁ hb₃ h31 h32 hu hx
        by_cases hwx : C.G.Adj w x
        · exact no_P6 C.ht5 (C.hS1_adj hu).symm huw hwx hxzb (C.hB3_adj_K hzb hk₀)
            (fun h => C.hS1_not_adj_I hwS1 (C.hL_sub hb₃) h3a h.symm)
            (fun h => C.hS2L_not_adj_I hxab (C.hL_sub hb₃) h3a h3b h.symm)
            (fun h => C.hB3_not_adj_L hzb hb₃ h3b h.symm) (C.hI_not_adj (C.hL_sub hb₃) (C.hKI hk₀))
            hu_nx (C.not_adj_S1_B3 hb₃ hbbL h3b hu hzb) (C.hS1_L_not_adj_K hb₃ hu hk₀)
            (C.not_adj_S1_B3 hbaL hbbL hab hwS1 hzb) (C.hS1_L_not_adj_K hbaL hwS1 hk₀)
            (C.hS2L_not_adj_K hbaL hbbL hxab hk₀)
        · exact no_P6 C.ht5 (C.hS1_adj hu).symm huw (C.hS1_adj hwS1) (C.hS2L_adj_l hxab).symm (C.hS2L_adj_r hxab)
            (fun h => C.hS1_not_adj_I hwS1 (C.hL_sub hb₃) h3a h.symm)
            (C.hI_not_adj (C.hL_sub hb₃) (C.hL_sub hbaL))
            (fun h => C.hS2L_not_adj_I hxab (C.hL_sub hb₃) h3a h3b h.symm)
            (C.hI_not_adj (C.hL_sub hb₃) (C.hL_sub hbbL))
            (C.hS1_not_adj_I hu (C.hL_sub hbaL) h3a.symm) hu_nx (C.hS1_not_adj_I hu (C.hL_sub hbbL) h3b.symm)
            hwx (C.hS1_not_adj_I hwS1 (C.hL_sub hbbL) hab.symm) (C.hI_not_adj (C.hL_sub hbaL) (C.hL_sub hbbL))
      have hkillL3 : ∀ {ba bb va vb : α}, ba ∈ C.L → ba ≠ b₁ → ba ≠ b₂ →
          bb ∈ C.L3 → bb ≠ b₁ → bb ≠ b₂ → ba ≠ bb → va ∈ C.S1 ba → vb ∈ C.S1 bb → C.G.Adj va vb → False := by
        intro ba bb va vb hbaL hba1 hba2 hbbL3 hbb1 hbb2 hab hva hvb hvab
        have hbbL := C.hL3_sub hbbL3
        obtain ⟨zb, hzb⟩ := (C.mem_L3.mp hbbL3).2
        have hzbz1 := C.kill1_B3_adj hb₁L hb₂L h12 hx hz₁ hbbL hbb1 hbb2 hzb
        have hxz1 := C.adj_s2L_B3 hb₁L hb₂L h12 hx hz₁
        have hzb_nx : ¬C.G.Adj zb x := fun h => C.not_adj_s2L_B3 hb₁L hb₂L hbbL h12 hbb1.symm hbb2.symm hx hzb h.symm
        by_cases hvbzb : C.G.Adj vb zb
        · exact no_P6 C.ht5 (C.hS1_adj hva).symm hvab hvbzb hzbz1 hxz1.symm
            (fun h => C.hS1_not_adj_I hvb (C.hL_sub hbaL) hab h.symm)
            (fun h => C.hB3_not_adj_L hzb hbaL hab h.symm) (fun h => C.hB3_not_adj_L hz₁ hbaL hba1 h.symm)
            (fun h => C.hS2L_not_adj_I hx (C.hL_sub hbaL) hba1 hba2 h.symm)
            (C.not_adj_S1_B3 hbaL hbbL hab hva hzb) (C.not_adj_S1_B3 hbaL hb₁L hba1 hva hz₁)
            (C.kill1_S1_not_s2L hb₁L hb₂L h12 hz₁ hbaL hba1 hba2 hva hx)
            (C.not_adj_S1_B3 hbbL hb₁L hbb1 hvb hz₁)
            (C.kill1_S1_not_s2L hb₁L hb₂L h12 hz₁ hbbL hbb1 hbb2 hvb hx) hzb_nx
        · exact no_P6 C.ht5 hvab (C.hS1_adj hvb) (C.hB3_adj_b hzb).symm hzbz1 hxz1.symm
            (C.hS1_not_adj_I hva (C.hL_sub hbbL) hab.symm)
            (C.not_adj_S1_B3 hbaL hbbL hab hva hzb) (C.not_adj_S1_B3 hbaL hb₁L hba1 hva hz₁)
            (C.kill1_S1_not_s2L hb₁L hb₂L h12 hz₁ hbaL hba1 hba2 hva hx)
            hvbzb (C.not_adj_S1_B3 hbbL hb₁L hbb1 hvb hz₁)
            (C.kill1_S1_not_s2L hb₁L hb₂L h12 hz₁ hbbL hbb1 hbb2 hvb hx)
            (fun h => C.hB3_not_adj_L hz₁ hbbL hbb1 h.symm)
            (fun h => C.hS2L_not_adj_I hx (C.hL_sub hbbL) hbb1 hbb2 h.symm) hzb_nx
      by_cases hb1 : b = b₁
      · exact (hkill12 hb₁L hb₂L h12 h31 h32 hb1 hx hz₂).elim
      · by_cases hb2 : b = b₂
        · exact (hkill12 hb₂L hb₁L h12.symm h32 h31 hb2 hx' hz₁).elim
        · by_cases hbL3 : b ∈ C.L3
          · exact (hkillL3 hb₃ h31 h32 hbL3 hb1 hb2 hbb3.symm hu hwS1 huw).elim
          · by_cases hb3L3 : b₃ ∈ C.L3
            · exact (hkillL3 hbL hb1 hb2 hb3L3 h31 h32 hbb3 hwS1 hu huw.symm).elim
            · exact ⟨hb3L3, b, hbL, hbL3, hbb3, hwS1⟩

private lemma kill1_F_module (C : C7Ctx α)
    {b₁ b₂ x z₁ z₂ b₃ : α} (hb₁ : b₁ ∈ C.L3) (hb₂ : b₂ ∈ C.L3) (h12 : b₁ ≠ b₂)
    (hx : x ∈ C.S2L b₁ b₂) (hz₁ : z₁ ∈ C.B3 b₁) (hz₂ : z₂ ∈ C.B3 b₂)
    (hb₃ : b₃ ∈ C.L) (h31 : b₃ ≠ b₁) (h32 : b₃ ≠ b₂) :
    ∀ v ∈ Finset.univ \ (C.B3 b₃ ∪ insert b₃ (C.S1 b₃)),
      ∀ w₁ ∈ C.B3 b₃, C.G.Adj v w₁ → ∀ w₂ ∈ C.B3 b₃, C.G.Adj v w₂ := by
  have hb₁L := C.hL3_sub hb₁; have hb₂L := C.hL3_sub hb₂
  have hx' : x ∈ C.S2L b₂ b₁ := C.mem_S2L.mpr ⟨(C.mem_S2L.mp hx).1, by rw [(C.mem_S2L.mp hx).2, Finset.pair_comm]⟩
  have hxz1 := C.adj_s2L_B3 hb₁L hb₂L h12 hx hz₁
  intro v hvHA w₁ hw₁ hvw₁ w₂ hw₂
  have hv_out := (Finset.mem_sdiff.mp hvHA).2
  by_cases hvI : v ∈ C.I
  · by_cases hvK : v ∈ C.K
    · exact (C.hB3_adj_K hw₂ hvK).symm
    · have hvL : v ∈ C.L := Finset.mem_sdiff.mpr ⟨hvI, hvK⟩
      exact (C.hB3_not_adj_L hw₁ hvL
        (fun h => hv_out (Finset.mem_union_right _ (by rw [h]; exact Finset.mem_insert_self b₃ _))) hvw₁.symm).elim
  · rcases C.classify_out_I hvI with hvSK | hv2L | ⟨b, hbL, hvB3 | hvB2 | hvS1⟩
    · by_contra hnvw2
      have hvnx : ¬C.G.Adj v x := by
        intro hvx
        rcases C.classify_SK hvSK with hvS2K | ⟨a, haK, hvS1⟩
        · exact C.not_adj_s2L_S2K hb₁L hb₂L h12 hx hvS2K hvx.symm
        · obtain ⟨a', ha'K, ha'a, _⟩ := C.hK_other haK
          exact no_broom6 C.ht5 (C.hS2L_adj_r hx).symm hvx.symm hvw₁
            (C.hB3_adj_K hw₁ ha'K) (C.hB3_adj_b hw₁)
            (fun h => C.hSK_not_adj_L hvSK hb₂L h.symm) (fun h => C.hB3_not_adj_L hw₁ hb₂L h32.symm h.symm)
            (C.hI_not_adj (C.hL_sub hb₂L) (C.hKI ha'K)) (C.hI_not_adj (C.hL_sub hb₂L) (C.hL_sub hb₃))
            (C.not_adj_s2L_B3 hb₁L hb₂L hb₃ h12 h31.symm h32.symm hx hw₁)
            (C.hS2L_not_adj_K hb₁L hb₂L hx ha'K) (C.hS2L_not_adj_I hx (C.hL_sub hb₃) h31 h32)
            (C.hS1_not_adj_I hvS1 (C.hKI ha'K) ha'a) (C.hSK_not_adj_L hvSK hb₃)
            (C.hI_not_adj (C.hKI ha'K) (C.hL_sub hb₃)) (fun h => C.hL_notK hb₃ (h ▸ ha'K))
      have hw1z1 := C.kill1_B3_adj hb₁L hb₂L h12 hx hz₁ hb₃ h31 h32 hw₁
      have hw2z1 := C.kill1_B3_adj hb₁L hb₂L h12 hx hz₁ hb₃ h31 h32 hw₂
      by_cases hvz1 : C.G.Adj v z₁
      · exact no_claw6 C.ht5 hvz1.symm hxz1.symm hw2z1.symm (C.hS2L_adj_r hx) (C.hB3_adj_b hw₂)
          (C.not_adj_s2L_B3 hb₁L hb₂L hb₃ h12 h31.symm h32.symm hx hw₂) hvnx hnvw2
          (C.hB3_not_adj_L hz₁ hb₂L h12.symm) (C.hSK_not_adj_L hvSK hb₂L) (C.hB3_not_adj_L hw₂ hb₂L h32.symm)
          (C.hB3_not_adj_L hz₁ hb₃ h31) (C.hSK_not_adj_L hvSK hb₃)
          (C.hS2L_not_adj_I hx (C.hL_sub hb₃) h31 h32) (C.hI_not_adj (C.hL_sub hb₂L) (C.hL_sub hb₃))
      · exact no_broom6 C.ht5 (C.hS2L_adj_r hx).symm hxz1 hw1z1.symm (C.hB3_adj_b hw₁) hvw₁.symm
          (fun h => C.hB3_not_adj_L hz₁ hb₂L h12.symm h.symm) (fun h => C.hB3_not_adj_L hw₁ hb₂L h32.symm h.symm)
          (C.hI_not_adj (C.hL_sub hb₂L) (C.hL_sub hb₃)) (fun h => C.hSK_not_adj_L hvSK hb₂L h.symm)
          (C.not_adj_s2L_B3 hb₁L hb₂L hb₃ h12 h31.symm h32.symm hx hw₁)
          (C.hS2L_not_adj_I hx (C.hL_sub hb₃) h31 h32) (fun h => hvnx h.symm)
          (C.hB3_not_adj_L hz₁ hb₃ h31) (fun h => hvz1 h.symm) (fun h => C.hSK_not_adj_L hvSK hb₃ h.symm)
          (fun h => hvI (h ▸ C.hL_sub hb₃))
    · obtain ⟨hsubL, hc2, _, _, _, _, _, _⟩ := C.k3_twoCore_propagation hvI hv2L
      have hsub12 : C.M v ⊆ {b₁, b₂} := fun a ha => by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra hnot; push Not at hnot
        exact C.kill1_no_multiLeaf_hit hb₁L hb₂L h12 hx hz₁ hz₂ (hsubL ha) hnot.1 hnot.2 hvI hv2L ha
      have hvS := C.mem_S2L.mpr ⟨hvI, Finset.eq_of_subset_of_card_le hsub12 (by rw [Finset.card_pair h12, hc2])⟩
      exact (C.not_adj_s2L_B3 hb₁L hb₂L hb₃ h12 h31.symm h32.symm hvS hw₁ hvw₁).elim
    · have hbb3 : b ≠ b₃ := fun h => hv_out (Finset.mem_union_left _ (h ▸ hvB3))
      by_cases hb1' : b = b₁
      · subst hb1'; exact (C.kill1_B3_adj hb₁L hb₂L h12 hx hvB3 hb₃ h31 h32 hw₂).symm
      · by_cases hb2' : b = b₂
        · subst hb2'; exact (C.kill1_B3_adj hb₂L hb₁L h12.symm hx' hvB3 hb₃ h32 h31 hw₂).symm
        · by_contra hnvw2
          exact no_claw6 C.ht5 (C.kill1_B3_adj hb₁L hb₂L h12 hx hz₁ hbL hb1' hb2' hvB3).symm
            (C.kill1_B3_adj hb₁L hb₂L h12 hx hz₁ hb₃ h31 h32 hw₂).symm hxz1.symm
            (C.hB3_adj_b hw₂) (C.hS2L_adj_r hx)
            (fun h => C.not_adj_s2L_B3 hb₁L hb₂L hb₃ h12 h31.symm h32.symm hx hw₂ h.symm)
            hnvw2 (fun h => C.not_adj_s2L_B3 hb₁L hb₂L hbL h12 (Ne.symm hb1') (Ne.symm hb2') hx hvB3 h.symm)
            (C.hB3_not_adj_L hz₁ hb₃ h31) (C.hB3_not_adj_L hvB3 hb₃ hbb3.symm)
            (C.hS2L_not_adj_I hx (C.hL_sub hb₃) h31 h32)
            (C.hB3_not_adj_L hz₁ hb₂L h12.symm) (C.hB3_not_adj_L hvB3 hb₂L (Ne.symm hb2'))
            (C.hB3_not_adj_L hw₂ hb₂L h32.symm) (C.hI_not_adj (C.hL_sub hb₃) (C.hL_sub hb₂L))
    · have hbb3 : b ≠ b₃ := by
        intro h; have hv2 : v ∈ C.B2 b₃ := h ▸ hvB2
        rw [C.kill1_B2_empty hb₁L hb₂L h12 hx hz₁ hb₃ h31 h32] at hv2; exact Finset.notMem_empty v hv2
      exact C.adj_B2_B3 hbL hb₃ hbb3 hvB2 hw₂
    · exact (C.not_adj_S1_B3 hbL hb₃
        (fun h => hv_out (Finset.mem_union_right _ (Finset.mem_insert_of_mem (h ▸ hvS1)))) hvS1 hw₁ hvw₁).elim

/-- **Killswitch 1 (`case7_kill1_twoCoreLeaf`)**: If some `x ∉ I` has `M(x) = {b₁, b₂} ⊆ L₃`
(`b₁ ≠ b₂`), then `G` has a Hamiltonian path. -/
private lemma case7_kill1_twoCoreLeaf (C : C7Ctx α)
    {b₁ b₂ x : α} (hb₁ : b₁ ∈ C.L3) (hb₂ : b₂ ∈ C.L3) (h12 : b₁ ≠ b₂) (hx : x ∈ C.S2L b₁ b₂) :
    HasHamiltonianPath C.G := by
  classical
  have hb₁L := C.hL3_sub hb₁; have hb₂L := C.hL3_sub hb₂
  obtain ⟨z₁, hz₁⟩ := (C.mem_L3.mp hb₁).2
  obtain ⟨z₂, hz₂⟩ := (C.mem_L3.mp hb₂).2
  have hpure_out : ∀ c ∈ C.L \ C.L3, ∀ v, v ∉ C.I → C.G.Adj v c → indepNbhd C.G C.I v = {c} := by
    intro c hc v hvI hvc
    have hcL := (Finset.mem_sdiff.mp hc).1; have hcnotL3 := (Finset.mem_sdiff.mp hc).2
    have hc1 : c ≠ b₁ := fun h => hcnotL3 (h ▸ hb₁); have hc2 : c ≠ b₂ := fun h => hcnotL3 (h ▸ hb₂)
    rcases C.classify_out_I hvI with hvSK | hv2L | ⟨b, hbL, hvB3 | hvB2 | hvS1⟩
    · exact (C.hSK_not_adj_L hvSK hcL hvc).elim
    · exact (C.kill1_no_multiLeaf_hit hb₁L hb₂L h12 hx hz₁ hz₂ hcL hc1 hc2 hvI hv2L
        (mem_indepNbhd.mpr ⟨C.hL_sub hcL, hvc⟩)).elim
    · have hbc : b = c := by by_contra h; exact C.hB3_not_adj_L hvB3 hcL (Ne.symm h) hvc
      exact (hcnotL3 (C.mem_L3.mpr ⟨hcL, ⟨v, hbc ▸ hvB3⟩⟩)).elim
    · have hbc : b = c := by by_contra h; exact C.hB2_not_adj_L hbL hvB2 hcL (Ne.symm h) hvc
      have hv2 : v ∈ C.B2 c := hbc ▸ hvB2
      rw [C.kill1_B2_empty hb₁L hb₂L h12 hx hz₁ hcL hc1 hc2] at hv2
      exact (Finset.notMem_empty v hv2).elim
    · have hbc : b = c := by by_contra h; exact C.hS1_not_adj_I hvS1 (C.hL_sub hcL) (Ne.symm h) hvc
      exact hbc ▸ (C.mem_S1.mp hvS1).2
  by_cases htwo : 2 ≤ (C.L \ C.L3).card
  · obtain ⟨c₁, hc₁, c₂, hc₂, hc12⟩ := Finset.one_lt_card.mp (by omega : 1 < (C.L \ C.L3).card)
    exact k3_twoPureS1_reduction C.G C.h3 C.ht5 C.hmin C.I C.hIind C.hImax (by have := C.hI6; omega)
      (C.hL_sub (Finset.mem_sdiff.mp hc₁).1) (C.hL_sub (Finset.mem_sdiff.mp hc₂).1) hc12
      (hpure_out c₁ hc₁) (hpure_out c₂ hc₂)
  have hL_sub_L3 : C.L ⊆ C.L3 := by
    intro c hcL; by_contra hcnotL3
    have hc_mem : c ∈ C.L \ C.L3 := Finset.mem_sdiff.mpr ⟨hcL, hcnotL3⟩
    have hc1 : c ≠ b₁ := fun h => hcnotL3 (h ▸ hb₁); have hc2 : c ≠ b₂ := fun h => hcnotL3 (h ▸ hb₂)
    have hB3e : C.B3 c = ∅ := by
      ext z; simp only [Finset.notMem_empty, iff_false]
      exact fun hz => hcnotL3 (C.mem_L3.mpr ⟨hcL, ⟨z, hz⟩⟩)
    obtain ⟨p⟩ := C.hconn c b₁
    have hstay : ∀ {p₁ p₂ : α} (q : C.G.Walk p₁ p₂), p₁ ∈ insert c (C.S1 c) → p₂ ∈ insert c (C.S1 c) := by
      intro p₁ p₂ q; induction q with
      | nil => intro h; exact h
      | @cons a d _ had _ ih =>
        intro ha; apply ih
        rcases Finset.mem_insert.mp ha with hac | haS
        · subst a
          have hdI : d ∉ C.I := fun hd => C.hI_not_adj (C.hL_sub hcL) hd had
          exact Finset.mem_insert_of_mem (C.mem_S1.mpr ⟨hdI, hpure_out c hc_mem d hdI had.symm⟩)
        · by_contra hd_not
          obtain ⟨_, b₄, hb₄L, hb₄notL3, hb4c, _⟩ :=
            C.kill1_S1_isolated hb₁ hb₂ h12 hx hz₁ hz₂ hcL hc1 hc2 haS (by simp [hB3e, hd_not]) had
          have hsub : ({c, b₄} : Finset α) ⊆ C.L \ C.L3 := fun w hw => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact hc_mem
            · exact Finset.mem_sdiff.mpr ⟨hb₄L, hb₄notL3⟩
          have := Finset.card_le_card hsub; rw [Finset.card_pair hb4c.symm] at this; exact htwo this
    rcases Finset.mem_insert.mp (hstay p (Finset.mem_insert_self c _)) with h1 | h2
    · exact hc1 h1.symm
    · exact (C.mem_S1.mp h2).1 (C.hL_sub hb₁L)
  obtain ⟨b₃, hb₃_er⟩ := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h12.symm, hb₂L⟩), Finset.card_erase_of_mem hb₁L]
    have := C.hL_card; omega : 0 < ((C.L.erase b₁).erase b₂).card)
  have h32 : b₃ ≠ b₂ := (Finset.mem_erase.mp hb₃_er).1
  have h31 : b₃ ≠ b₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hb₃_er).2).1
  have hb₃L : b₃ ∈ C.L := (Finset.mem_erase.mp (Finset.mem_erase.mp hb₃_er).2).2
  let F : Finset α := C.B3 b₃
  let K_b : Finset α := insert b₃ (C.S1 b₃)
  let H_A : Finset α := Finset.univ \ (F ∪ K_b)
  have hdisjFK : Disjoint F K_b := Finset.disjoint_left.mpr fun w hwF hwK => by
    rcases Finset.mem_insert.mp hwK with rfl | hwS
    · exact (C.mem_B3.mp hwF).1 (C.hL_sub hb₃L)
    · have h3 := C.hB3_card hb₃L hwF; rw [(C.mem_S1.mp hwS).2, Finset.card_singleton] at h3; omega
  have hK_isol : ∀ u ∈ K_b, ∀ v ∈ H_A, ¬C.G.Adj u v := by
    intro u huK v hvHA huv
    have hv_out := (Finset.mem_sdiff.mp hvHA).2
    rcases Finset.mem_insert.mp huK with hu3 | huS
    · subst u
      have hvI : v ∉ C.I := fun h => C.hI_not_adj (C.hL_sub hb₃L) h huv
      rcases C.classify_out_I hvI with hvSK | hv2L | ⟨b, hbL, hvB3 | hvB2 | hvS1⟩
      · exact C.hSK_not_adj_L hvSK hb₃L huv.symm
      · exact C.kill1_no_multiLeaf_hit hb₁L hb₂L h12 hx hz₁ hz₂ hb₃L h31 h32 hvI hv2L
          (mem_indepNbhd.mpr ⟨C.hL_sub hb₃L, huv.symm⟩)
      · have hbe : b = b₃ := by by_contra h; exact C.hB3_not_adj_L hvB3 hb₃L (Ne.symm h) huv.symm
        exact hv_out (Finset.mem_union_left _ (show v ∈ C.B3 b₃ from hbe ▸ hvB3))
      · have hbe : b = b₃ := by by_contra h; exact C.hB2_not_adj_L hbL hvB2 hb₃L (Ne.symm h) huv.symm
        have hv2 : v ∈ C.B2 b₃ := hbe ▸ hvB2
        rw [C.kill1_B2_empty hb₁L hb₂L h12 hx hz₁ hb₃L h31 h32] at hv2; exact Finset.notMem_empty v hv2
      · have hbe : b = b₃ := by by_contra h; exact C.hS1_not_adj_I hvS1 (C.hL_sub hb₃L) (Ne.symm h) huv.symm
        exact hv_out (Finset.mem_union_right _ (Finset.mem_insert_of_mem (hbe ▸ hvS1)))
    · exact (C.kill1_S1_isolated hb₁ hb₂ h12 hx hz₁ hz₂ hb₃L h31 h32 huS hv_out huv).1 (hL_sub_L3 hb₃L)
  have hαF : ∀ J : Finset α, J ⊆ F → C.G.IsIndepSet (J : Set α) → J.card ≤ 2 :=
    alpha_le_two_of_no_indep3 fun w₁ hw1 w₂ hw2 w₃ hw3 h12' h13' h23' hn12 hn13 hn23 =>
      no_fork6 C.ht5 (C.kill1_B3_adj hb₁L hb₂L h12 hx hz₁ hb₃L h31 h32 hw1).symm
        (C.kill1_B3_adj hb₁L hb₂L h12 hx hz₁ hb₃L h31 h32 hw2).symm
        (C.kill1_B3_adj hb₁L hb₂L h12 hx hz₁ hb₃L h31 h32 hw3).symm
        (C.adj_s2L_B3 hb₁L hb₂L h12 hx hz₁).symm (C.hS2L_adj_r hx)
        hn12 hn13 hn23
        (fun h => C.not_adj_s2L_B3 hb₁L hb₂L hb₃L h12 h31.symm h32.symm hx hw1 h.symm)
        (fun h => C.not_adj_s2L_B3 hb₁L hb₂L hb₃L h12 h31.symm h32.symm hx hw2 h.symm)
        (fun h => C.not_adj_s2L_B3 hb₁L hb₂L hb₃L h12 h31.symm h32.symm hx hw3 h.symm)
        (C.hB3_not_adj_L hz₁ hb₂L h12.symm) (C.hB3_not_adj_L hw1 hb₂L h32.symm)
        (C.hB3_not_adj_L hw2 hb₂L h32.symm) (C.hB3_not_adj_L hw3 hb₂L h32.symm) h12' h13' h23'
  have hjoin : ∀ u ∈ K_b, ∀ w ∈ F, C.G.Adj u w := fun u huK w hwF => by
    rcases Finset.mem_insert.mp huK with rfl | huS
    · exact (C.hB3_adj_b hwF).symm
    · by_contra hnuw
      exact no_P6 C.ht5 (C.hS1_adj huS) (C.hB3_adj_b hwF).symm
        (C.kill1_B3_adj hb₁L hb₂L h12 hx hz₁ hb₃L h31 h32 hwF)
        (C.adj_s2L_B3 hb₁L hb₂L h12 hx hz₁).symm (C.hS2L_adj_r hx)
        hnuw (C.not_adj_S1_B3 hb₃L hb₁L h31 huS hz₁)
        (C.kill1_S1_not_s2L hb₁L hb₂L h12 hz₁ hb₃L h31 h32 huS hx)
        (C.hS1_not_adj_I huS (C.hL_sub hb₂L) h32.symm)
        (fun h => C.hB3_not_adj_L hz₁ hb₃L h31 h.symm)
        (fun h => C.hS2L_not_adj_I hx (C.hL_sub hb₃L) h31 h32 h.symm)
        (C.hI_not_adj (C.hL_sub hb₃L) (C.hL_sub hb₂L))
        (fun h => C.not_adj_s2L_B3 hb₁L hb₂L hb₃L h12 h31.symm h32.symm hx hwF h.symm)
        (C.hB3_not_adj_L hwF hb₂L h32.symm) (C.hB3_not_adj_L hz₁ hb₂L h12.symm)
  obtain ⟨k₀, hk₀, _, _, _, _⟩ := C.hK_pair
  have hmemHA_I : ∀ a ∈ C.I, a ≠ b₃ → a ∈ H_A := fun a haI hab3 =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
      rcases Finset.mem_union.mp h with h1 | h2
      · exact (C.mem_B3.mp h1).1 haI
      · rcases Finset.mem_insert.mp h2 with h3 | h4
        · exact hab3 h3
        · exact (C.mem_S1.mp h4).1 haI⟩
  have hmemHA_B3 : ∀ {b z}, b ∈ C.L → b ≠ b₃ → z ∈ C.B3 b → z ∈ H_A := fun hbL hbb3 hz =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
      rcases Finset.mem_union.mp h with h1 | h2
      · exact C.hB3_not_adj_L hz hb₃L hbb3.symm (C.hB3_adj_b h1)
      · rcases Finset.mem_insert.mp h2 with h3 | h4
        · exact (C.mem_B3.mp hz).1 (h3 ▸ C.hL_sub hb₃L)
        · have hc := C.hB3_card hbL hz; rw [(C.mem_S1.mp h4).2, Finset.card_singleton] at hc; omega⟩
  have hk₀_HA : k₀ ∈ H_A := hmemHA_I k₀ (C.hKI hk₀) (fun h => C.hL_notK hb₃L (h ▸ hk₀))
  have hb₁_HA : b₁ ∈ H_A := hmemHA_I b₁ (C.hL_sub hb₁L) h31.symm
  have hHA2 : 2 ≤ H_A.card := by
    have hsub : ({k₀, b₁} : Finset α) ⊆ H_A := fun w hw => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact hk₀_HA
      · exact hb₁_HA
    have := Finset.card_le_card hsub; rw [Finset.card_pair (fun h : k₀ = b₁ => C.hL_notK hb₁L (h ▸ hk₀))] at this; exact this
  have hHA_conn : (C.G.induce (H_A : Set α)).Connected := by
    refine connected_induce_of_reach_I (I := C.I) hk₀_HA (fun a haI haHA => ?_) (fun v hvHA hvI => ?_)
    · by_cases haK : a ∈ C.K
      · have hz1HA := hmemHA_B3 hb₁L h31.symm hz₁
        exact (SimpleGraph.Adj.reachable (show (C.G.induce (H_A : Set α)).Adj ⟨a, haHA⟩ ⟨z₁, hz1HA⟩ from
          (C.hB3_adj_K hz₁ haK).symm)).trans
          (SimpleGraph.Adj.reachable (show (C.G.induce (H_A : Set α)).Adj ⟨z₁, hz1HA⟩ ⟨k₀, hk₀_HA⟩ from
            C.hB3_adj_K hz₁ hk₀))
      · have haL : a ∈ C.L := Finset.mem_sdiff.mpr ⟨haI, haK⟩
        have hab3 : a ≠ b₃ := fun h => (Finset.mem_sdiff.mp haHA).2 (Finset.mem_union_right _ (h ▸ Finset.mem_insert_self b₃ _))
        obtain ⟨za, hza⟩ := (C.mem_L3.mp (hL_sub_L3 haL)).2
        have hzaHA := hmemHA_B3 haL hab3 hza
        exact (SimpleGraph.Adj.reachable (show (C.G.induce (H_A : Set α)).Adj ⟨a, haHA⟩ ⟨za, hzaHA⟩ from
          (C.hB3_adj_b hza).symm)).trans
          (SimpleGraph.Adj.reachable (show (C.G.induce (H_A : Set α)).Adj ⟨za, hzaHA⟩ ⟨k₀, hk₀_HA⟩ from
            C.hB3_adj_K hza hk₀))
    · obtain ⟨a, haM⟩ := Finset.card_pos.mp (by have := C.hM_pos hvI; omega : 0 < (C.M v).card)
      have haI := (mem_indepNbhd.mp haM).1; have hva := (mem_indepNbhd.mp haM).2
      have hab3 : a ≠ b₃ := fun h => hK_isol b₃ (Finset.mem_insert_self b₃ _) v hvHA (h ▸ hva.symm)
      exact ⟨a, haI, hmemHA_I a haI hab3, hva⟩
  exact case7_fan_kill C.G C.h3 C.hmin F K_b hdisjFK ⟨b₃, Finset.mem_insert_self b₃ _⟩
    hαF (C.hS1_insert_clique (C.hL_sub hb₃L)) hjoin hHA2 hHA_conn hK_isol
    (C.kill1_F_module hb₁ hb₂ h12 hx hz₁ hz₂ hb₃L h31 h32)


/-! ### Section 5: Killswitch 2 — Extra `S₂`-Fan `{b*, c}` (`b* ∈ L₃`, `c ∈ L \ L₃`) -/

private lemma kill2_B3_adj (C : C7Ctx α)
    {bStar c y b₂ z₁ z₂ : α}
    (hbStarL : bStar ∈ C.L) (hcL : c ∈ C.L) (hb₂L : b₂ ∈ C.L)
    (hbc : bStar ≠ c) (h12 : bStar ≠ b₂) (h2c : b₂ ≠ c)
    (hy : y ∈ C.S2L bStar c) (hz₁ : z₁ ∈ C.B3 bStar) (hz₂ : z₂ ∈ C.B3 b₂) :
    C.G.Adj z₁ z₂ := by
  by_contra hn12
  obtain ⟨k₀, hk₀, _, _, _, _⟩ := C.hK_pair
  exact no_P6 C.ht5 (C.hB3_adj_b hz₂).symm (C.hB3_adj_K hz₂ hk₀) (C.hB3_adj_K hz₁ hk₀).symm
    (C.adj_s2L_B3 hbStarL hcL hbc hy hz₁).symm (C.hS2L_adj_r hy)
    (C.hI_not_adj (C.hL_sub hb₂L) (C.hKI hk₀)) (fun h => C.hB3_not_adj_L hz₁ hb₂L h12.symm h.symm)
    (fun h => C.hS2L_not_adj_I hy (C.hL_sub hb₂L) h12.symm h2c h.symm)
    (C.hI_not_adj (C.hL_sub hb₂L) (C.hL_sub hcL))
    (fun h => hn12 h.symm) (fun h => C.not_adj_s2L_B3 hbStarL hcL hb₂L hbc h12 h2c.symm hy hz₂ h.symm)
    (C.hB3_not_adj_L hz₂ hcL h2c.symm)
    (fun h => C.hS2L_not_adj_K hbStarL hcL hy hk₀ h.symm) (C.hI_not_adj (C.hKI hk₀) (C.hL_sub hcL))
    (C.hB3_not_adj_L hz₁ hcL hbc.symm)

private lemma kill2_multiLeaf_must_hit_bStar (C : C7Ctx α)
    (hnoK1 : ∀ b₁ ∈ C.L3, ∀ b₂ ∈ C.L3, b₁ ≠ b₂ → C.S2L b₁ b₂ = ∅)
    {bStar c y₀ : α} (hbStar : bStar ∈ C.L3) (hcL : c ∈ C.L) (hcnotL3 : c ∉ C.L3)
    (hy₀ : y₀ ∈ C.S2L bStar c)
    {y' : α} (hy'I : y' ∉ C.I) (h2L : 2 ≤ (C.M y' ∩ C.L).card) :
    ∃ c' ∈ C.L, c' ∉ C.L3 ∧ y' ∈ C.S2L bStar c' := by
  have hbStarL := C.hL3_sub hbStar
  have hbc : bStar ≠ c := fun h => hcnotL3 (h ▸ hbStar)
  obtain ⟨_, _, b', hb'L3, c', hc'L, hbc', hy'M⟩ := C.k3_twoCore_propagation hy'I h2L
  have hb'L := C.hL3_sub hb'L3
  have hy'S : y' ∈ C.S2L b' c' := C.mem_S2L.mpr ⟨hy'I, hy'M⟩
  have hc'notL3 : c' ∉ C.L3 := fun hc'L3 => by
    have hem := hnoK1 b' hb'L3 c' hc'L3 hbc'
    rw [hem] at hy'S
    exact Finset.notMem_empty y' hy'S
  by_cases hbeq : b' = bStar
  · subst hbeq
    exact ⟨c', hc'L, hc'notL3, hy'S⟩
  · exfalso
    obtain ⟨z₁, hz₁⟩ := (C.mem_L3.mp hbStar).2
    obtain ⟨z', hz'⟩ := (C.mem_L3.mp hb'L3).2
    have h2c : b' ≠ c := fun h => hcnotL3 (h ▸ hb'L3)
    have h1c' : bStar ≠ c' := fun h => hc'notL3 (h ▸ hbStar)
    have hz1z' := C.kill2_B3_adj hbStarL hcL hb'L hbc (Ne.symm hbeq) h2c hy₀ hz₁ hz'
    have hy0z1 := C.adj_s2L_B3 hbStarL hcL hbc hy₀ hz₁
    have hy'z' := C.adj_s2L_B3 hb'L hc'L hbc' hy'S hz'
    have hy0nz' := C.not_adj_s2L_B3 hbStarL hcL hb'L hbc (Ne.symm hbeq) h2c.symm hy₀ hz'
    have hy'nz1 := C.not_adj_s2L_B3 hb'L hc'L hbStarL hbc' hbeq h1c'.symm hy'S hz₁
    by_cases hcc' : c' = c
    · subst hcc'
      obtain ⟨k₀, hk₀, k₁, hk₁, hk01, _⟩ := C.hK_pair
      by_cases hy0y' : C.G.Adj y₀ y'
      · exact no_broom6 C.ht5 (C.hS2L_adj_l hy₀).symm hy0y' hy'z'
          (C.hB3_adj_K hz' hk₀) (C.hB3_adj_K hz' hk₁)
          (fun h => C.hS2L_not_adj_I hy'S (C.hL_sub hbStarL) (Ne.symm hbeq) hbc h.symm)
          (fun h => C.hB3_not_adj_L hz' hbStarL (Ne.symm hbeq) h.symm)
          (C.hI_not_adj (C.hL_sub hbStarL) (C.hKI hk₀))
          (C.hI_not_adj (C.hL_sub hbStarL) (C.hKI hk₁))
          hy0nz' (C.hS2L_not_adj_K hbStarL hcL hy₀ hk₀) (C.hS2L_not_adj_K hbStarL hcL hy₀ hk₁)
          (C.hS2L_not_adj_K hb'L hcL hy'S hk₀) (C.hS2L_not_adj_K hb'L hcL hy'S hk₁)
          (C.hI_not_adj (C.hKI hk₀) (C.hKI hk₁)) hk01
      · exact no_P6 C.ht5 (C.hB3_adj_K hz' hk₀).symm hy'z'.symm (C.hS2L_adj_r hy'S)
          (C.hS2L_adj_r hy₀).symm (C.hS2L_adj_l hy₀)
          (fun h => C.hS2L_not_adj_K hb'L hcL hy'S hk₀ h.symm)
          (C.hI_not_adj (C.hKI hk₀) (C.hL_sub hcL))
          (fun h => C.hS2L_not_adj_K hbStarL hcL hy₀ hk₀ h.symm)
          (C.hI_not_adj (C.hKI hk₀) (C.hL_sub hbStarL))
          (C.hB3_not_adj_L hz' hcL h2c.symm) (fun h => hy0nz' h.symm)
          (C.hB3_not_adj_L hz' hbStarL (Ne.symm hbeq))
          (fun h => hy0y' h.symm) (C.hS2L_not_adj_I hy'S (C.hL_sub hbStarL) (Ne.symm hbeq) hbc)
          (C.hI_not_adj (C.hL_sub hcL) (C.hL_sub hbStarL))
    · exact no_P6 C.ht5 (C.hS2L_adj_r hy₀).symm hy0z1 hz1z' hy'z'.symm (C.hS2L_adj_r hy'S)
        (fun h => C.hB3_not_adj_L hz₁ hcL hbc.symm h.symm)
        (fun h => C.hB3_not_adj_L hz' hcL h2c.symm h.symm)
        (fun h => C.hS2L_not_adj_I hy'S (C.hL_sub hcL) h2c.symm (Ne.symm hcc') h.symm)
        (C.hI_not_adj (C.hL_sub hcL) (C.hL_sub hc'L))
        hy0nz' (C.not_adj_s2L_s2L_disj hbc hbc' (Ne.symm hbeq) h1c' h2c.symm (Ne.symm hcc') hy₀ hy'S)
        (C.hS2L_not_adj_I hy₀ (C.hL_sub hc'L) h1c'.symm hcc')
        (fun h => hy'nz1 h.symm) (C.hB3_not_adj_L hz₁ hc'L h1c'.symm)
        (C.hB3_not_adj_L hz' hc'L hbc'.symm)

private lemma kill2_B2_empty (C : C7Ctx α)
    {bStar c y₀ b₂ z₂ : α} (hbStarL : bStar ∈ C.L) (hcL : c ∈ C.L) (hb₂L : b₂ ∈ C.L)
    (hbc : bStar ≠ c) (h12 : bStar ≠ b₂) (h2c : b₂ ≠ c)
    (hy₀ : y₀ ∈ C.S2L bStar c) (hz₂ : z₂ ∈ C.B3 b₂) : C.B2 c = ∅ := by
  ext w
  simp only [Finset.notMem_empty, iff_false]
  intro hw
  obtain ⟨a, haK, hwM⟩ := C.hB2_pair hcL hw
  obtain ⟨a', ha'K, ha'a, _⟩ := C.hK_other haK
  have hwz2 := C.adj_B2_B3 hcL hb₂L h2c.symm hw hz₂
  have hy0nz2 := C.not_adj_s2L_B3 hbStarL hcL hb₂L hbc h12 h2c.symm hy₀ hz₂
  have ha'b2 : a' ≠ b₂ := fun h => C.hL_notK hb₂L (h ▸ ha'K)
  by_cases hwy : C.G.Adj w y₀
  · exact no_broom6 C.ht5 (C.hS2L_adj_l hy₀).symm hwy.symm hwz2
      (C.hB3_adj_K hz₂ ha'K) (C.hB3_adj_b hz₂)
      (fun h => C.hB2_not_adj_L hcL hw hbStarL hbc h.symm)
      (fun h => C.hB3_not_adj_L hz₂ hbStarL h12 h.symm)
      (C.hI_not_adj (C.hL_sub hbStarL) (C.hKI ha'K))
      (C.hI_not_adj (C.hL_sub hbStarL) (C.hL_sub hb₂L))
      hy0nz2 (C.hS2L_not_adj_K hbStarL hcL hy₀ ha'K)
      (C.hS2L_not_adj_I hy₀ (C.hL_sub hb₂L) h12.symm h2c)
      (C.hB2_not_adj_otherK hcL hwM ha'K ha'a) (C.hB2_not_adj_L hcL hw hb₂L h2c)
      (C.hI_not_adj (C.hKI ha'K) (C.hL_sub hb₂L)) ha'b2
  · exact no_broom6 C.ht5 (C.hS2L_adj_r hy₀) (C.hB2_adj_b hw).symm hwz2
      (C.hB3_adj_K hz₂ ha'K) (C.hB3_adj_b hz₂)
      (fun h => hwy h.symm) hy0nz2
      (C.hS2L_not_adj_K hbStarL hcL hy₀ ha'K)
      (C.hS2L_not_adj_I hy₀ (C.hL_sub hb₂L) h12.symm h2c)
      (fun h => C.hB3_not_adj_L hz₂ hcL h2c.symm h.symm)
      (C.hI_not_adj (C.hL_sub hcL) (C.hKI ha'K))
      (C.hI_not_adj (C.hL_sub hcL) (C.hL_sub hb₂L))
      (C.hB2_not_adj_otherK hcL hwM ha'K ha'a) (C.hB2_not_adj_L hcL hw hb₂L h2c)
      (C.hI_not_adj (C.hKI ha'K) (C.hL_sub hb₂L)) ha'b2

private lemma kill2_S1_join (C : C7Ctx α)
    {bStar c b₂ z₁ z₂ u y : α} (hbStarL : bStar ∈ C.L) (hcL : c ∈ C.L) (hb₂L : b₂ ∈ C.L)
    (hbc : bStar ≠ c) (h12 : bStar ≠ b₂) (h2c : b₂ ≠ c)
    (hz₁ : z₁ ∈ C.B3 bStar) (hz₂ : z₂ ∈ C.B3 b₂)
    (hu : u ∈ C.S1 c) (hy : y ∈ C.S2L bStar c) : C.G.Adj u y := by
  by_contra hnuy
  exact no_P6 C.ht5 (C.hS1_adj hu) (C.hS2L_adj_r hy).symm
    (C.adj_s2L_B3 hbStarL hcL hbc hy hz₁) (C.kill2_B3_adj hbStarL hcL hb₂L hbc h12 h2c hy hz₁ hz₂)
    (C.hB3_adj_b hz₂)
    hnuy (C.not_adj_S1_B3 hcL hbStarL hbc.symm hu hz₁) (C.not_adj_S1_B3 hcL hb₂L h2c.symm hu hz₂)
    (C.hS1_not_adj_I hu (C.hL_sub hb₂L) h2c)
    (fun h => C.hB3_not_adj_L hz₁ hcL hbc.symm h.symm)
    (fun h => C.hB3_not_adj_L hz₂ hcL h2c.symm h.symm)
    (C.hI_not_adj (C.hL_sub hcL) (C.hL_sub hb₂L))
    (C.not_adj_s2L_B3 hbStarL hcL hb₂L hbc h12 h2c.symm hy hz₂)
    (C.hS2L_not_adj_I hy (C.hL_sub hb₂L) h12.symm h2c) (C.hB3_not_adj_L hz₁ hb₂L h12.symm)

private lemma kill2_S1_not_SK (C : C7Ctx α)
    {bStar c y₀ b₂ z₁ z₂ u q : α} (hbStarL : bStar ∈ C.L) (hcL : c ∈ C.L) (hb₂L : b₂ ∈ C.L)
    (hbc : bStar ≠ c) (h12 : bStar ≠ b₂) (h2c : b₂ ≠ c)
    (hy₀ : y₀ ∈ C.S2L bStar c) (hz₁ : z₁ ∈ C.B3 bStar) (hz₂ : z₂ ∈ C.B3 b₂)
    (hu : u ∈ C.S1 c) (hq : q ∈ C.SK) : ¬C.G.Adj u q := by
  intro huq
  have huy0 := C.kill2_S1_join hbStarL hcL hb₂L hbc h12 h2c hz₁ hz₂ hu hy₀
  have hunz2 := C.not_adj_S1_B3 hcL hb₂L h2c.symm hu hz₂
  rcases C.classify_SK hq with hq2 | ⟨a, haK, hq1⟩
  · by_cases hqz2 : C.G.Adj q z₂
    · exact no_P6 C.ht5 (C.hB3_adj_b hz₂).symm hqz2.symm huq.symm huy0 (C.hS2L_adj_l hy₀)
        (fun h => C.hSK_not_adj_L hq hb₂L h.symm)
        (fun h => C.hS1_not_adj_I hu (C.hL_sub hb₂L) h2c h.symm)
        (fun h => C.hS2L_not_adj_I hy₀ (C.hL_sub hb₂L) h12.symm h2c h.symm)
        (C.hI_not_adj (C.hL_sub hb₂L) (C.hL_sub hbStarL))
        (fun h => hunz2 h.symm) (fun h => C.not_adj_s2L_B3 hbStarL hcL hb₂L hbc h12 h2c.symm hy₀ hz₂ h.symm)
        (C.hB3_not_adj_L hz₂ hbStarL h12)
        (fun h => C.not_adj_s2L_S2K hbStarL hcL hbc hy₀ hq2 h.symm)
        (C.hSK_not_adj_L hq hbStarL) (C.hS1_not_adj_I hu (C.hL_sub hbStarL) hbc)
    · obtain ⟨k₀, hk₀, _, _, _, _⟩ := C.hK_pair
      exact no_P6 C.ht5 (C.hB3_adj_b hz₂).symm (C.hB3_adj_K hz₂ hk₀) (C.hS2K_adj_K hq2 hk₀).symm
        huq.symm (C.hS1_adj hu)
        (C.hI_not_adj (C.hL_sub hb₂L) (C.hKI hk₀)) (fun h => C.hSK_not_adj_L hq hb₂L h.symm)
        (fun h => C.hS1_not_adj_I hu (C.hL_sub hb₂L) h2c h.symm)
        (C.hI_not_adj (C.hL_sub hb₂L) (C.hL_sub hcL))
        (fun h => hqz2 h.symm) (fun h => hunz2 h.symm) (C.hB3_not_adj_L hz₂ hcL h2c.symm)
        (fun h => C.hS1_L_not_adj_K hcL hu hk₀ h.symm) (C.hI_not_adj (C.hKI hk₀) (C.hL_sub hcL))
        (C.hSK_not_adj_L hq hcL)
  · obtain ⟨a', ha'K, ha'a, _⟩ := C.hK_other haK
    have ha'b2 : a' ≠ b₂ := fun h => C.hL_notK hb₂L (h ▸ ha'K)
    by_cases hqz2 : C.G.Adj q z₂
    · exact no_broom6 C.ht5 (C.hS1_adj hu).symm huq hqz2 (C.hB3_adj_K hz₂ ha'K) (C.hB3_adj_b hz₂)
        (fun h => C.hSK_not_adj_L hq hcL h.symm) (fun h => C.hB3_not_adj_L hz₂ hcL h2c.symm h.symm)
        (C.hI_not_adj (C.hL_sub hcL) (C.hKI ha'K)) (C.hI_not_adj (C.hL_sub hcL) (C.hL_sub hb₂L))
        hunz2 (C.hS1_L_not_adj_K hcL hu ha'K) (C.hS1_not_adj_I hu (C.hL_sub hb₂L) h2c)
        (C.hS1_not_adj_I hq1 (C.hKI ha'K) ha'a) (C.hSK_not_adj_L hq hb₂L)
        (C.hI_not_adj (C.hKI ha'K) (C.hL_sub hb₂L)) ha'b2
    · exact no_broom6 C.ht5 huq (C.hS1_adj hq1) (C.hB3_adj_K hz₂ haK).symm
        (C.hB3_adj_K hz₂ ha'K) (C.hB3_adj_b hz₂)
        (C.hS1_L_not_adj_K hcL hu haK) hunz2 (C.hS1_L_not_adj_K hcL hu ha'K)
        (C.hS1_not_adj_I hu (C.hL_sub hb₂L) h2c)
        hqz2 (C.hS1_not_adj_I hq1 (C.hKI ha'K) ha'a) (C.hSK_not_adj_L hq hb₂L)
        (C.hI_not_adj (C.hKI haK) (C.hKI ha'K)) (C.hI_not_adj (C.hKI haK) (C.hL_sub hb₂L))
        (C.hI_not_adj (C.hKI ha'K) (C.hL_sub hb₂L)) ha'b2

private lemma kill2_S1_not_S1 (C : C7Ctx α)
    {bStar c y₀ b₂ z₁ z₂ u w v : α} (hbStarL : bStar ∈ C.L) (hcL : c ∈ C.L) (hb₂L : b₂ ∈ C.L)
    (hbc : bStar ≠ c) (h12 : bStar ≠ b₂) (h2c : b₂ ≠ c)
    (hy₀ : y₀ ∈ C.S2L bStar c) (hz₁ : z₁ ∈ C.B3 bStar) (hz₂ : z₂ ∈ C.B3 b₂)
    (hu : u ∈ C.S1 c) (hwL : w ∈ C.L) (hwc : w ≠ c) (hv : v ∈ C.S1 w) : ¬C.G.Adj u v := by
  intro huv
  have hz1z2 := C.kill2_B3_adj hbStarL hcL hb₂L hbc h12 h2c hy₀ hz₁ hz₂
  have hy0z1 := C.adj_s2L_B3 hbStarL hcL hbc hy₀ hz₁
  have hy0nz2 := C.not_adj_s2L_B3 hbStarL hcL hb₂L hbc h12 h2c.symm hy₀ hz₂
  have huy0 := C.kill2_S1_join hbStarL hcL hb₂L hbc h12 h2c hz₁ hz₂ hu hy₀
  have hunz1 := C.not_adj_S1_B3 hcL hbStarL hbc.symm hu hz₁
  have hunz2 := C.not_adj_S1_B3 hcL hb₂L h2c.symm hu hz₂
  by_cases hwb : w = bStar
  · subst hwb
    have hvnz2 := C.not_adj_S1_B3 hbStarL hb₂L h12 hv hz₂
    by_cases hvz1 : C.G.Adj v z₁
    · exact no_P6 C.ht5 (C.hS1_adj hu).symm huv hvz1 hz1z2 (C.hB3_adj_b hz₂)
        (fun h => C.hS1_not_adj_I hv (C.hL_sub hcL) hbc.symm h.symm)
        (fun h => C.hB3_not_adj_L hz₁ hcL hbc.symm h.symm)
        (fun h => C.hB3_not_adj_L hz₂ hcL h2c.symm h.symm) (C.hI_not_adj (C.hL_sub hcL) (C.hL_sub hb₂L))
        hunz1 hunz2 (C.hS1_not_adj_I hu (C.hL_sub hb₂L) h2c)
        hvnz2 (C.hS1_not_adj_I hv (C.hL_sub hb₂L) h12.symm) (C.hB3_not_adj_L hz₁ hb₂L h12.symm)
    · exact no_P6 C.ht5 huv (C.hS1_adj hv) (C.hB3_adj_b hz₁).symm hz1z2 (C.hB3_adj_b hz₂)
        (C.hS1_not_adj_I hu (C.hL_sub hbStarL) hbc) hunz1 hunz2 (C.hS1_not_adj_I hu (C.hL_sub hb₂L) h2c)
        hvz1 hvnz2 (C.hS1_not_adj_I hv (C.hL_sub hb₂L) h12.symm)
        (fun h => C.hB3_not_adj_L hz₂ hbStarL h12 h.symm)
        (C.hI_not_adj (C.hL_sub hbStarL) (C.hL_sub hb₂L)) (C.hB3_not_adj_L hz₁ hb₂L h12.symm)
  · have hvnz1 := C.not_adj_S1_B3 hwL hbStarL hwb hv hz₁
    have hvny0 : ¬C.G.Adj v y₀ := fun hvy0 => by
      obtain ⟨k₀, hk₀, k₁, hk₁, hk01, _⟩ := C.hK_pair
      exact no_broom6 C.ht5 (C.hS1_adj hv).symm hvy0 hy0z1
        (C.hB3_adj_K hz₁ hk₀) (C.hB3_adj_K hz₁ hk₁)
        (fun h => C.hS2L_not_adj_I hy₀ (C.hL_sub hwL) hwb hwc h.symm)
        (fun h => C.hB3_not_adj_L hz₁ hwL hwb h.symm)
        (C.hI_not_adj (C.hL_sub hwL) (C.hKI hk₀)) (C.hI_not_adj (C.hL_sub hwL) (C.hKI hk₁))
        hvnz1 (C.hS1_L_not_adj_K hwL hv hk₀) (C.hS1_L_not_adj_K hwL hv hk₁)
        (C.hS2L_not_adj_K hbStarL hcL hy₀ hk₀) (C.hS2L_not_adj_K hbStarL hcL hy₀ hk₁)
        (C.hI_not_adj (C.hKI hk₀) (C.hKI hk₁)) hk01
    by_cases hw2 : w = b₂
    · subst hw2
      obtain ⟨k₀, hk₀, _, _, _, _⟩ := C.hK_pair
      by_cases hvz2 : C.G.Adj v z₂
      · exact no_P6 C.ht5 (C.hS2L_adj_l hy₀).symm huy0.symm huv hvz2 (C.hB3_adj_K hz₂ hk₀)
          (fun h => C.hS1_not_adj_I hu (C.hL_sub hbStarL) hbc h.symm)
          (fun h => C.hS1_not_adj_I hv (C.hL_sub hbStarL) h12 h.symm)
          (fun h => C.hB3_not_adj_L hz₂ hbStarL h12 h.symm)
          (C.hI_not_adj (C.hL_sub hbStarL) (C.hKI hk₀))
          (fun h => hvny0 h.symm) hy0nz2 (C.hS2L_not_adj_K hbStarL hcL hy₀ hk₀)
          hunz2 (C.hS1_L_not_adj_K hcL hu hk₀) (C.hS1_L_not_adj_K hb₂L hv hk₀)
      · exact no_P6 C.ht5 huy0.symm huv (C.hS1_adj hv) (C.hB3_adj_b hz₂).symm (C.hB3_adj_K hz₂ hk₀)
          (fun h => hvny0 h.symm) (C.hS2L_not_adj_I hy₀ (C.hL_sub hb₂L) h12.symm h2c)
          hy0nz2 (C.hS2L_not_adj_K hbStarL hcL hy₀ hk₀)
          (C.hS1_not_adj_I hu (C.hL_sub hb₂L) h2c) hunz2 (C.hS1_L_not_adj_K hcL hu hk₀)
          hvz2 (C.hS1_L_not_adj_K hb₂L hv hk₀) (C.hI_not_adj (C.hL_sub hb₂L) (C.hKI hk₀))
    · exact no_P6 C.ht5 (C.hS1_adj hv).symm huv.symm huy0 hy0z1 hz1z2
        (fun h => C.hS1_not_adj_I hu (C.hL_sub hwL) hwc h.symm)
        (fun h => C.hS2L_not_adj_I hy₀ (C.hL_sub hwL) hwb hwc h.symm)
        (fun h => C.hB3_not_adj_L hz₁ hwL hwb h.symm) (fun h => C.hB3_not_adj_L hz₂ hwL hw2 h.symm)
        hvny0 hvnz1 (C.not_adj_S1_B3 hwL hb₂L hw2 hv hz₂)
        hunz1 hunz2 hy0nz2

private lemma kill2_S1_isolated (C : C7Ctx α)
    (hnoK1 : ∀ b₁ ∈ C.L3, ∀ b₂ ∈ C.L3, b₁ ≠ b₂ → C.S2L b₁ b₂ = ∅)
    {bStar c y₀ b₂ z₁ z₂ : α} (hbStar : bStar ∈ C.L3) (hb₂ : b₂ ∈ C.L3) (h12 : bStar ≠ b₂)
    (hcL : c ∈ C.L) (hcnotL3 : c ∉ C.L3)
    (hy₀ : y₀ ∈ C.S2L bStar c) (hz₁ : z₁ ∈ C.B3 bStar) (hz₂ : z₂ ∈ C.B3 b₂) :
    ∀ u ∈ insert c (C.S1 c), ∀ v ∈ Finset.univ \ (C.S2L bStar c ∪ insert c (C.S1 c)),
      ¬C.G.Adj u v := by
  have hbStarL := C.hL3_sub hbStar; have hb₂L := C.hL3_sub hb₂
  have hbc : bStar ≠ c := fun h => hcnotL3 (h ▸ hbStar)
  have h2c : b₂ ≠ c := fun h => hcnotL3 (h ▸ hb₂)
  intro u huK v hvHA huv
  have hv_out := (Finset.mem_sdiff.mp hvHA).2
  rcases Finset.mem_insert.mp huK with huc | huS
  · subst u
    have hvI : v ∉ C.I := fun h => C.hI_not_adj (C.hL_sub hcL) h huv
    rcases C.classify_out_I hvI with hvSK | hv2L | ⟨b, hbL, hvB3 | hvB2 | hvS1⟩
    · exact C.hSK_not_adj_L hvSK hcL huv.symm
    · obtain ⟨c', hc'L, _, hvS⟩ := C.kill2_multiLeaf_must_hit_bStar hnoK1 hbStar hcL hcnotL3 hy₀ hvI hv2L
      have hcc' : c = c' := by by_contra h; exact C.hS2L_not_adj_I hvS (C.hL_sub hcL) hbc.symm h huv.symm
      exact hv_out (Finset.mem_union_left _ (hcc'.symm ▸ hvS))
    · have hbc' : b = c := by by_contra h; exact C.hB3_not_adj_L hvB3 hcL (Ne.symm h) huv.symm
      exact hcnotL3 (C.mem_L3.mpr ⟨hcL, ⟨v, hbc' ▸ hvB3⟩⟩)
    · have hbc' : b = c := by by_contra h; exact C.hB2_not_adj_L hbL hvB2 hcL (Ne.symm h) huv.symm
      have hv2 : v ∈ C.B2 c := hbc' ▸ hvB2
      rw [C.kill2_B2_empty hbStarL hcL hb₂L hbc h12 h2c hy₀ hz₂] at hv2
      exact Finset.notMem_empty v hv2
    · have hbc' : b = c := by by_contra h; exact C.hS1_not_adj_I hvS1 (C.hL_sub hcL) (Ne.symm h) huv.symm
      exact hv_out (Finset.mem_union_right _ (Finset.mem_insert_of_mem (hbc' ▸ hvS1)))
  · by_cases hvI : v ∈ C.I
    · exact C.hS1_not_adj_I huS hvI
        (fun h => hv_out (Finset.mem_union_right _ (by rw [h]; exact Finset.mem_insert_self c _))) huv
    · rcases C.classify_out_I hvI with hvSK | hv2L | ⟨b, hbL, hvB3 | hvB2 | hvS1⟩
      · exact C.kill2_S1_not_SK hbStarL hcL hb₂L hbc h12 h2c hy₀ hz₁ hz₂ huS hvSK huv
      · obtain ⟨c', hc'L, hc'notL3, hvS⟩ := C.kill2_multiLeaf_must_hit_bStar hnoK1 hbStar hcL hcnotL3 hy₀ hvI hv2L
        have hcc' : c' ≠ c := fun h => hv_out (Finset.mem_union_left _ (h ▸ hvS))
        have hbc' : bStar ≠ c' := fun h => hc'notL3 (h ▸ hbStar)
        have h2c' : b₂ ≠ c' := fun h => hc'notL3 (h ▸ hb₂)
        exact no_P6 C.ht5 (C.hB3_adj_b hz₂).symm
          (C.kill2_B3_adj hbStarL hcL hb₂L hbc h12 h2c hy₀ hz₁ hz₂).symm
          (C.adj_s2L_B3 hbStarL hc'L hbc' hvS hz₁).symm huv.symm (C.hS1_adj huS)
          (fun h => C.hB3_not_adj_L hz₁ hb₂L h12.symm h.symm)
          (fun h => C.hS2L_not_adj_I hvS (C.hL_sub hb₂L) h12.symm h2c' h.symm)
          (fun h => C.hS1_not_adj_I huS (C.hL_sub hb₂L) h2c h.symm)
          (C.hI_not_adj (C.hL_sub hb₂L) (C.hL_sub hcL))
          (fun h => C.not_adj_s2L_B3 hbStarL hc'L hb₂L hbc' h12 h2c'.symm hvS hz₂ h.symm)
          (fun h => C.not_adj_S1_B3 hcL hb₂L h2c.symm huS hz₂ h.symm) (C.hB3_not_adj_L hz₂ hcL h2c.symm)
          (fun h => C.not_adj_S1_B3 hcL hbStarL hbc.symm huS hz₁ h.symm) (C.hB3_not_adj_L hz₁ hcL hbc.symm)
          (C.hS2L_not_adj_I hvS (C.hL_sub hcL) hbc.symm hcc'.symm)
      · have hbc' : b ≠ c := fun h => hcnotL3 (C.mem_L3.mpr ⟨hcL, ⟨v, h ▸ hvB3⟩⟩)
        exact C.not_adj_S1_B3 hcL hbL hbc'.symm huS hvB3 huv
      · have hbc' : b ≠ c := by
          intro h; have hv2 : v ∈ C.B2 c := h ▸ hvB2
          rw [C.kill2_B2_empty hbStarL hcL hb₂L hbc h12 h2c hy₀ hz₂] at hv2; exact Finset.notMem_empty v hv2
        obtain ⟨a, haK, hvM⟩ := C.hB2_pair hbL hvB2
        obtain ⟨a', ha'K, ha'a, _⟩ := C.hK_other haK
        have hkillB2 : ∀ {bi zi : α}, bi ∈ C.L → b ≠ bi → bi ≠ c → zi ∈ C.B3 bi → False :=
          fun hbiL hbbi hbic hzi => no_broom6 C.ht5 (C.hS1_adj huS).symm huv
            (C.adj_B2_B3 hbL hbiL hbbi hvB2 hzi) (C.hB3_adj_K hzi ha'K) (C.hB3_adj_b hzi)
            (fun h => C.hB2_not_adj_L hbL hvB2 hcL hbc'.symm h.symm)
            (fun h => C.hB3_not_adj_L hzi hcL hbic.symm h.symm)
            (C.hI_not_adj (C.hL_sub hcL) (C.hKI ha'K)) (C.hI_not_adj (C.hL_sub hcL) (C.hL_sub hbiL))
            (C.not_adj_S1_B3 hcL hbiL hbic.symm huS hzi) (C.hS1_L_not_adj_K hcL huS ha'K)
            (C.hS1_not_adj_I huS (C.hL_sub hbiL) hbic)
            (C.hB2_not_adj_otherK hbL hvM ha'K ha'a) (C.hB2_not_adj_L hbL hvB2 hbiL hbbi.symm)
            (C.hI_not_adj (C.hKI ha'K) (C.hL_sub hbiL)) (fun h => C.hL_notK hbiL (h ▸ ha'K))
        by_cases hbb : b = bStar
        · exact hkillB2 hb₂L (by rw [hbb]; exact h12) h2c hz₂
        · exact hkillB2 hbStarL hbb hbc hz₁
      · have hbc' : b ≠ c := fun h => hv_out (Finset.mem_union_right _ (Finset.mem_insert_of_mem (h ▸ hvS1)))
        exact C.kill2_S1_not_S1 hbStarL hcL hb₂L hbc h12 h2c hy₀ hz₁ hz₂ huS hbL hbc' hvS1 huv

private lemma kill2_F_touch_and_mod (C : C7Ctx α)
    (hnoK1 : ∀ b₁ ∈ C.L3, ∀ b₂ ∈ C.L3, b₁ ≠ b₂ → C.S2L b₁ b₂ = ∅)
    {bStar c y₀ b₂ z₁ z₂ : α} (hbStar : bStar ∈ C.L3) (hb₂ : b₂ ∈ C.L3) (h12 : bStar ≠ b₂)
    (hcL : c ∈ C.L) (hcnotL3 : c ∉ C.L3)
    (hy₀ : y₀ ∈ C.S2L bStar c) (hz₁ : z₁ ∈ C.B3 bStar) (hz₂ : z₂ ∈ C.B3 b₂)
    {v y₁ : α} (hvHA : v ∈ Finset.univ \ (C.S2L bStar c ∪ insert c (C.S1 c)))
    (hy₁ : y₁ ∈ C.S2L bStar c) (hvy₁ : C.G.Adj v y₁) :
    (∀ y₂ ∈ C.S2L bStar c, C.G.Adj v y₂) ∧
    (v = bStar ∨ v ∈ C.B3 bStar ∨ v ∈ C.S1 bStar ∨
      ∃ c' ∈ C.L, c' ≠ c ∧ c' ∉ C.L3 ∧ v ∈ C.S2L bStar c') := by
  have hbStarL := C.hL3_sub hbStar; have hb₂L := C.hL3_sub hb₂
  have hbc : bStar ≠ c := fun h => hcnotL3 (h ▸ hbStar)
  have h2c : b₂ ≠ c := fun h => hcnotL3 (h ▸ hb₂)
  have hv_out := (Finset.mem_sdiff.mp hvHA).2
  have hz1z2 := C.kill2_B3_adj hbStarL hcL hb₂L hbc h12 h2c hy₀ hz₁ hz₂
  have hy1z1 := C.adj_s2L_B3 hbStarL hcL hbc hy₁ hz₁
  have hy1nz2 := C.not_adj_s2L_B3 hbStarL hcL hb₂L hbc h12 h2c.symm hy₁ hz₂
  by_cases hvI : v ∈ C.I
  · have hvb : v = bStar := by
      by_contra hnb
      have hvc : v ≠ c := fun h => hv_out (Finset.mem_union_right _ (by rw [h]; exact Finset.mem_insert_self c _))
      exact C.hS2L_not_adj_I hy₁ hvI hnb hvc hvy₁.symm
    subst hvb
    exact ⟨fun y₂ hy₂ => (C.hS2L_adj_l hy₂).symm, Or.inl rfl⟩
  · rcases C.classify_out_I hvI with hvSK | hv2L | ⟨b, hbL, hvB3 | hvB2 | hvS1⟩
    · exfalso
      rcases C.classify_SK hvSK with hv2 | ⟨a, haK, hv1⟩
      · exact C.not_adj_s2L_S2K hbStarL hcL hbc hy₁ hv2 hvy₁.symm
      · obtain ⟨a', ha'K, ha'a, _⟩ := C.hK_other haK
        have ha'b2 : a' ≠ b₂ := fun h => C.hL_notK hb₂L (h ▸ ha'K)
        by_cases hvz2 : C.G.Adj v z₂
        · exact no_broom6 C.ht5 (C.hS2L_adj_r hy₁).symm hvy₁.symm hvz2
            (C.hB3_adj_K hz₂ ha'K) (C.hB3_adj_b hz₂)
            (fun h => C.hSK_not_adj_L hvSK hcL h.symm) (fun h => C.hB3_not_adj_L hz₂ hcL h2c.symm h.symm)
            (C.hI_not_adj (C.hL_sub hcL) (C.hKI ha'K)) (C.hI_not_adj (C.hL_sub hcL) (C.hL_sub hb₂L))
            hy1nz2 (C.hS2L_not_adj_K hbStarL hcL hy₁ ha'K)
            (C.hS2L_not_adj_I hy₁ (C.hL_sub hb₂L) h12.symm h2c)
            (C.hS1_not_adj_I hv1 (C.hKI ha'K) ha'a) (C.hSK_not_adj_L hvSK hb₂L)
            (C.hI_not_adj (C.hKI ha'K) (C.hL_sub hb₂L)) ha'b2
        · exact no_P6 C.ht5 (C.hS2L_adj_r hy₁).symm hvy₁.symm (C.hS1_adj hv1)
            (C.hB3_adj_K hz₂ haK).symm (C.hB3_adj_b hz₂)
            (fun h => C.hSK_not_adj_L hvSK hcL h.symm) (C.hI_not_adj (C.hL_sub hcL) (C.hKI haK))
            (fun h => C.hB3_not_adj_L hz₂ hcL h2c.symm h.symm) (C.hI_not_adj (C.hL_sub hcL) (C.hL_sub hb₂L))
            (C.hS2L_not_adj_K hbStarL hcL hy₁ haK) hy1nz2
            (C.hS2L_not_adj_I hy₁ (C.hL_sub hb₂L) h12.symm h2c)
            hvz2 (C.hSK_not_adj_L hvSK hb₂L) (C.hI_not_adj (C.hKI haK) (C.hL_sub hb₂L))
    · obtain ⟨c', hc'L, hc'notL3, hvS⟩ := C.kill2_multiLeaf_must_hit_bStar hnoK1 hbStar hcL hcnotL3 hy₀ hvI hv2L
      have hcc' : c' ≠ c := fun h => hv_out (Finset.mem_union_left _ (h ▸ hvS))
      have hbc' : bStar ≠ c' := fun h => hc'notL3 (h ▸ hbStar)
      have h2c' : b₂ ≠ c' := fun h => hc'notL3 (h ▸ hb₂)
      refine ⟨fun y₂ hy₂ => ?_, Or.inr (Or.inr (Or.inr ⟨c', hc'L, hcc', hc'notL3, hvS⟩))⟩
      by_contra hnvy2
      exact no_claw6 C.ht5 hz1z2 (C.adj_s2L_B3 hbStarL hcL hbc hy₂ hz₁).symm
        (C.adj_s2L_B3 hbStarL hc'L hbc' hvS hz₁).symm (C.hS2L_adj_r hy₂) (C.hS2L_adj_r hvS)
        (fun h => hnvy2 h.symm)
        (fun h => C.not_adj_s2L_B3 hbStarL hcL hb₂L hbc h12 h2c.symm hy₂ hz₂ h.symm)
        (fun h => C.not_adj_s2L_B3 hbStarL hc'L hb₂L hbc' h12 h2c'.symm hvS hz₂ h.symm)
        (C.hB3_not_adj_L hz₁ hcL hbc.symm) (C.hB3_not_adj_L hz₂ hcL h2c.symm)
        (C.hS2L_not_adj_I hvS (C.hL_sub hcL) hbc.symm hcc'.symm)
        (C.hB3_not_adj_L hz₁ hc'L hbc'.symm) (C.hB3_not_adj_L hz₂ hc'L h2c'.symm)
        (C.hS2L_not_adj_I hy₂ (C.hL_sub hc'L) hbc'.symm hcc') (C.hI_not_adj (C.hL_sub hcL) (C.hL_sub hc'L))
    · by_cases hbb : b = bStar
      · subst hbb
        exact ⟨fun y₂ hy₂ => (C.adj_s2L_B3 hbStarL hcL hbc hy₂ hvB3).symm, Or.inr (Or.inl hvB3)⟩
      · have hbc' : b ≠ c := fun h => hcnotL3 (C.mem_L3.mpr ⟨hcL, ⟨v, h ▸ hvB3⟩⟩)
        exact (C.not_adj_s2L_B3 hbStarL hcL hbL hbc (Ne.symm hbb) hbc'.symm hy₁ hvB3 hvy₁.symm).elim
    · exfalso
      have hbc' : b ≠ c := by
        intro h; have hv2 : v ∈ C.B2 c := h ▸ hvB2
        rw [C.kill2_B2_empty hbStarL hcL hb₂L hbc h12 h2c hy₀ hz₂] at hv2; exact Finset.notMem_empty v hv2
      by_cases hbb : b = bStar
      · subst hbb
        obtain ⟨a, haK, hvM⟩ := C.hB2_pair hbStarL hvB2
        obtain ⟨a', ha'K, ha'a, _⟩ := C.hK_other haK
        exact no_broom6 C.ht5 (C.hS2L_adj_r hy₁).symm hvy₁.symm
          (C.adj_B2_B3 hbStarL hb₂L h12 hvB2 hz₂) (C.hB3_adj_K hz₂ ha'K) (C.hB3_adj_b hz₂)
          (fun h => C.hB2_not_adj_L hbStarL hvB2 hcL hbc.symm h.symm)
          (fun h => C.hB3_not_adj_L hz₂ hcL h2c.symm h.symm)
          (C.hI_not_adj (C.hL_sub hcL) (C.hKI ha'K)) (C.hI_not_adj (C.hL_sub hcL) (C.hL_sub hb₂L))
          hy1nz2 (C.hS2L_not_adj_K hbStarL hcL hy₁ ha'K)
          (C.hS2L_not_adj_I hy₁ (C.hL_sub hb₂L) h12.symm h2c)
          (C.hB2_not_adj_otherK hbStarL hvM ha'K ha'a) (C.hB2_not_adj_L hbStarL hvB2 hb₂L h12.symm)
          (C.hI_not_adj (C.hKI ha'K) (C.hL_sub hb₂L)) (fun h => C.hL_notK hb₂L (h ▸ ha'K))
      · exact C.not_adj_s2L_B2_disj hbStarL hcL hbL hbc (Ne.symm hbb) hbc'.symm hy₁ hvB2 hvy₁.symm
    · have hbc' : b ≠ c := fun h => hv_out (Finset.mem_union_right _ (Finset.mem_insert_of_mem (h ▸ hvS1)))
      by_cases hbb : b = bStar
      · subst hbb
        refine ⟨fun y₂ hy₂ => ?_, Or.inr (Or.inr (Or.inl hvS1))⟩
        by_contra hnvy2
        have hvnz2 := C.not_adj_S1_B3 hbStarL hb₂L h12 hvS1 hz₂
        by_cases hvz1 : C.G.Adj v z₁
        · exact no_claw6 C.ht5 hvz1.symm hz1z2 (C.adj_s2L_B3 hbStarL hcL hbc hy₂ hz₁).symm
            (C.hB3_adj_b hz₂) (C.hS2L_adj_r hy₂)
            (fun h => C.not_adj_s2L_B3 hbStarL hcL hb₂L hbc h12 h2c.symm hy₂ hz₂ h.symm) hvnz2 hnvy2
            (C.hB3_not_adj_L hz₁ hb₂L h12.symm) (C.hS1_not_adj_I hvS1 (C.hL_sub hb₂L) h12.symm)
            (C.hS2L_not_adj_I hy₂ (C.hL_sub hb₂L) h12.symm h2c)
            (C.hB3_not_adj_L hz₁ hcL hbc.symm) (C.hS1_not_adj_I hvS1 (C.hL_sub hcL) hbc.symm)
            (C.hB3_not_adj_L hz₂ hcL h2c.symm) (C.hI_not_adj (C.hL_sub hb₂L) (C.hL_sub hcL))
        · exact no_broom6 C.ht5 (C.hB3_adj_b hz₂).symm hz1z2.symm hy1z1.symm
            (C.hS2L_adj_r hy₁) hvy₁.symm
            (fun h => C.hB3_not_adj_L hz₁ hb₂L h12.symm h.symm)
            (fun h => C.hS2L_not_adj_I hy₁ (C.hL_sub hb₂L) h12.symm h2c h.symm)
            (C.hI_not_adj (C.hL_sub hb₂L) (C.hL_sub hcL))
            (fun h => C.hS1_not_adj_I hvS1 (C.hL_sub hb₂L) h12.symm h.symm)
            (fun h => hy1nz2 h.symm) (C.hB3_not_adj_L hz₂ hcL h2c.symm) (fun h => hvnz2 h.symm)
            (C.hB3_not_adj_L hz₁ hcL hbc.symm) (fun h => hvz1 h.symm)
            (fun h => C.hS1_not_adj_I hvS1 (C.hL_sub hcL) hbc.symm h.symm)
            (fun h => hvI (h ▸ C.hL_sub hcL))
      · exfalso
        obtain ⟨k₀, hk₀, k₁, hk₁, hk01, _⟩ := C.hK_pair
        exact no_broom6 C.ht5 (C.hS1_adj hvS1).symm hvy₁ hy1z1
          (C.hB3_adj_K hz₁ hk₀) (C.hB3_adj_K hz₁ hk₁)
          (fun h => C.hS2L_not_adj_I hy₁ (C.hL_sub hbL) hbb hbc' h.symm)
          (fun h => C.hB3_not_adj_L hz₁ hbL hbb h.symm)
          (C.hI_not_adj (C.hL_sub hbL) (C.hKI hk₀)) (C.hI_not_adj (C.hL_sub hbL) (C.hKI hk₁))
          (C.not_adj_S1_B3 hbL hbStarL hbb hvS1 hz₁)
          (C.hS1_L_not_adj_K hbL hvS1 hk₀) (C.hS1_L_not_adj_K hbL hvS1 hk₁)
          (C.hS2L_not_adj_K hbStarL hcL hy₁ hk₀) (C.hS2L_not_adj_K hbStarL hcL hy₁ hk₁)
          (C.hI_not_adj (C.hKI hk₀) (C.hKI hk₁)) hk01

/-- **Killswitch 2 (`case7_kill2_extraS2Fan`)**: Assuming no 2-core-leaf `S2L b₁ b₂` (`b₁, b₂ ∈ L₃`),
if some `y₀ ∈ S2L bStar c` (`bStar ∈ L₃`, `c ∈ L \ L₃`) exists, then `G` has a Hamiltonian path. -/
private lemma case7_kill2_extraS2Fan (C : C7Ctx α)
    (hnoK1 : ∀ b₁ ∈ C.L3, ∀ b₂ ∈ C.L3, b₁ ≠ b₂ → C.S2L b₁ b₂ = ∅)
    {bStar c y₀ : α} (hbStar : bStar ∈ C.L3) (hcL : c ∈ C.L) (hcnotL3 : c ∉ C.L3)
    (hy₀ : y₀ ∈ C.S2L bStar c) : HasHamiltonianPath C.G := by
  classical
  have hbStarL := C.hL3_sub hbStar
  have hbc : bStar ≠ c := fun h => hcnotL3 (h ▸ hbStar)
  obtain ⟨b₂, hb₂, hb21⟩ := C.hL3_other bStar
  have hb₂L := C.hL3_sub hb₂
  have h2c : b₂ ≠ c := fun h => hcnotL3 (h ▸ hb₂)
  obtain ⟨z₁, hz₁⟩ := (C.mem_L3.mp hbStar).2
  obtain ⟨z₂, hz₂⟩ := (C.mem_L3.mp hb₂).2
  obtain ⟨k₀, hk₀, _, _, _, _⟩ := C.hK_pair
  let F : Finset α := C.S2L bStar c
  let K_b : Finset α := insert c (C.S1 c)
  let H_A : Finset α := Finset.univ \ (F ∪ K_b)
  have hdisjFK : Disjoint F K_b := Finset.disjoint_left.mpr fun w hwF hwK => by
    rcases Finset.mem_insert.mp hwK with rfl | hwS
    · exact (C.mem_S2L.mp hwF).1 (C.hL_sub hcL)
    · have h2 : (C.M w).card = 2 := by rw [(C.mem_S2L.mp hwF).2, Finset.card_pair hbc]
      rw [(C.mem_S1.mp hwS).2, Finset.card_singleton] at h2; omega
  have hK_isol := C.kill2_S1_isolated hnoK1 hbStar hb₂ hb21.symm hcL hcnotL3 hy₀ hz₁ hz₂
  have hαF : ∀ J : Finset α, J ⊆ F → C.G.IsIndepSet (J : Set α) → J.card ≤ 2 :=
    alpha_le_two_of_no_indep3 fun y₁ hy1 y₂ hy2 y₃ hy3 h12' h13' h23' hn12 hn13 hn23 =>
      no_fork6 C.ht5 (C.adj_s2L_B3 hbStarL hcL hbc hy1 hz₁).symm
        (C.adj_s2L_B3 hbStarL hcL hbc hy2 hz₁).symm (C.adj_s2L_B3 hbStarL hcL hbc hy3 hz₁).symm
        (C.kill2_B3_adj hbStarL hcL hb₂L hbc hb21.symm h2c hy₀ hz₁ hz₂) (C.hB3_adj_b hz₂)
        hn12 hn13 hn23
        (C.not_adj_s2L_B3 hbStarL hcL hb₂L hbc hb21.symm h2c.symm hy1 hz₂)
        (C.not_adj_s2L_B3 hbStarL hcL hb₂L hbc hb21.symm h2c.symm hy2 hz₂)
        (C.not_adj_s2L_B3 hbStarL hcL hb₂L hbc hb21.symm h2c.symm hy3 hz₂)
        (C.hB3_not_adj_L hz₁ hb₂L hb21)
        (C.hS2L_not_adj_I hy1 (C.hL_sub hb₂L) hb21 h2c)
        (C.hS2L_not_adj_I hy2 (C.hL_sub hb₂L) hb21 h2c)
        (C.hS2L_not_adj_I hy3 (C.hL_sub hb₂L) hb21 h2c) h12' h13' h23'
  have hjoin : ∀ u ∈ K_b, ∀ y ∈ F, C.G.Adj u y := fun u huK y hyF => by
    rcases Finset.mem_insert.mp huK with rfl | huS
    · exact (C.hS2L_adj_r hyF).symm
    · exact C.kill2_S1_join hbStarL hcL hb₂L hbc hb21.symm h2c hz₁ hz₂ huS hyF
  have hmemHA_I : ∀ a ∈ C.I, a ≠ c → a ∈ H_A := fun a haI hac =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
      rcases Finset.mem_union.mp h with h1 | h2
      · exact (C.mem_S2L.mp h1).1 haI
      · rcases Finset.mem_insert.mp h2 with h3 | h4
        · exact hac h3
        · exact (C.mem_S1.mp h4).1 haI⟩
  have hmemHA_B3 : ∀ z ∈ C.B3 bStar, z ∈ H_A := fun z hz =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
      rcases Finset.mem_union.mp h with h1 | h2
      · have h3 := C.hB3_card hbStarL hz
        rw [(C.mem_S2L.mp h1).2, Finset.card_pair hbc] at h3; omega
      · rcases Finset.mem_insert.mp h2 with rfl | h4
        · exact (C.mem_B3.mp hz).1 (C.hL_sub hcL)
        · have h3 := C.hB3_card hbStarL hz
          rw [(C.mem_S1.mp h4).2, Finset.card_singleton] at h3; omega⟩
  have hk₀_HA : k₀ ∈ H_A := hmemHA_I k₀ (C.hKI hk₀) (fun h => C.hL_notK hcL (h ▸ hk₀))
  have hbStar_HA : bStar ∈ H_A := hmemHA_I bStar (C.hL_sub hbStarL) hbc
  have hz₁_HA : z₁ ∈ H_A := hmemHA_B3 z₁ hz₁
  have hHA2 : 2 ≤ H_A.card := by
    have hsub : ({k₀, bStar} : Finset α) ⊆ H_A := fun w hw => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact hk₀_HA
      · exact hbStar_HA
    have := Finset.card_le_card hsub
    rw [Finset.card_pair (fun h : k₀ = bStar => C.hL_notK hbStarL (h ▸ hk₀))] at this
    exact this
  have hHA_conn : (C.G.induce (H_A : Set α)).Connected := by
    have : Nonempty ↥(H_A : Set α) := ⟨⟨k₀, hk₀_HA⟩⟩
    have hz1_reach : (C.G.induce (H_A : Set α)).Reachable ⟨z₁, hz₁_HA⟩ ⟨k₀, hk₀_HA⟩ :=
      SimpleGraph.Adj.reachable (show (C.G.induce (H_A : Set α)).Adj ⟨z₁, hz₁_HA⟩ ⟨k₀, hk₀_HA⟩ from
        C.hB3_adj_K hz₁ hk₀)
    have hbStar_reach : (C.G.induce (H_A : Set α)).Reachable ⟨bStar, hbStar_HA⟩ ⟨k₀, hk₀_HA⟩ :=
      (SimpleGraph.Adj.reachable (show (C.G.induce (H_A : Set α)).Adj ⟨bStar, hbStar_HA⟩ ⟨z₁, hz₁_HA⟩ from
        (C.hB3_adj_b hz₁).symm)).trans hz1_reach
    have hreach_walk : ∀ {x y : α} (p : C.G.Walk x y) (hx : x ∈ H_A), y = k₀ →
        (C.G.induce (H_A : Set α)).Reachable ⟨x, hx⟩ ⟨k₀, hk₀_HA⟩ := by
      intro x y p
      induction p with
      | nil =>
        intro hx hxk
        subst hxk
        exact SimpleGraph.Reachable.refl _
      | @cons a d _ had _ ih =>
        intro ha hyl
        by_cases hd : d ∈ H_A
        · exact (SimpleGraph.Adj.reachable (show (C.G.induce (H_A : Set α)).Adj ⟨a, ha⟩ ⟨d, hd⟩ from had)).trans
            (ih hd hyl)
        · have hdF : d ∈ F := by
            have hdU : d ∈ F ∪ K_b := by
              by_contra hnot
              exact hd (Finset.mem_sdiff.mpr ⟨Finset.mem_univ d, hnot⟩)
            rcases Finset.mem_union.mp hdU with h1 | h2
            · exact h1
            · exact (hK_isol d h2 a ha had.symm).elim
          rcases (C.kill2_F_touch_and_mod hnoK1 hbStar hb₂ hb21.symm hcL hcnotL3 hy₀ hz₁ hz₂ ha hdF had).2 with
              rfl | haB3 | haS1 | ⟨c', hc'L, _, hc'notL3, haS2⟩
          · exact hbStar_reach
          · exact SimpleGraph.Adj.reachable (show (C.G.induce (H_A : Set α)).Adj ⟨a, ha⟩ ⟨k₀, hk₀_HA⟩ from
              C.hB3_adj_K haB3 hk₀)
          · exact (SimpleGraph.Adj.reachable (show (C.G.induce (H_A : Set α)).Adj ⟨a, ha⟩ ⟨bStar, hbStar_HA⟩ from
              C.hS1_adj haS1)).trans hbStar_reach
          · have hbc' : bStar ≠ c' := fun h => hc'notL3 (h ▸ hbStar)
            exact (SimpleGraph.Adj.reachable (show (C.G.induce (H_A : Set α)).Adj ⟨a, ha⟩ ⟨z₁, hz₁_HA⟩ from
              C.adj_s2L_B3 hbStarL hc'L hbc' haS2 hz₁)).trans hz1_reach
    refine ⟨fun u v => ?_⟩
    obtain ⟨pu⟩ := C.hconn u.1 k₀
    obtain ⟨pv⟩ := C.hconn v.1 k₀
    exact (hreach_walk pu u.2 rfl).trans (hreach_walk pv v.2 rfl).symm
  exact case7_fan_kill C.G C.h3 C.hmin F K_b hdisjFK ⟨c, Finset.mem_insert_self c _⟩
    hαF (C.hS1_insert_clique (C.hL_sub hcL)) hjoin hHA2 hHA_conn hK_isol
    (fun v hv y₁ hy₁ hvy₁ =>
      (C.kill2_F_touch_and_mod hnoK1 hbStar hb₂ hb21.symm hcL hcnotL3 hy₀ hz₁ hz₂ hv hy₁ hvy₁).1)


/-! ### Section 6: Killswitch 3 — Pure `S₁`-Leaves (`B_c^{(3)} = B_c^{(2)} = ∅`) -/

private lemma classify_no2L (C : C7Ctx α)
    (hno2L : ∀ v : α, v ∉ C.I → (C.M v ∩ C.L).card ≤ 1) {v : α} (hv : v ∉ C.I) :
    v ∈ C.SK ∨ ∃ b ∈ C.L, v ∈ C.B3 b ∨ v ∈ C.B2 b ∨ v ∈ C.S1 b := by
  rcases C.classify_out_I hv with h1 | h2 | h3
  · exact Or.inl h1
  · have := hno2L v hv; omega
  · exact Or.inr h3

private lemma pure_of_Bhi_empty (C : C7Ctx α)
    (hno2L : ∀ v : α, v ∉ C.I → (C.M v ∩ C.L).card ≤ 1)
    {c : α} (hcL : c ∈ C.L) (hce : C.Bhi c = ∅) :
    ∀ x : α, x ∉ C.I → C.G.Adj x c → indepNbhd C.G C.I x = {c} := by
  intro x hxI hxc
  have hB3e : C.B3 c = ∅ := C.hB3_empty_of_Bhi_empty hce
  have hB2e : C.B2 c = ∅ := C.hB2_empty_of_Bhi_empty hce
  rcases C.classify_no2L hno2L hxI with hxSK | ⟨b, hbL, hxB3 | hxB2 | hxS1⟩
  · exact (C.hSK_not_adj_L hxSK hcL hxc).elim
  · have hbc : b = c := by by_contra h; exact C.hB3_not_adj_L hxB3 hcL (Ne.symm h) hxc
    have hx3 : x ∈ C.B3 c := hbc ▸ hxB3
    rw [hB3e] at hx3; exact (Finset.notMem_empty x hx3).elim
  · have hbc : b = c := by by_contra h; exact C.hB2_not_adj_L hbL hxB2 hcL (Ne.symm h) hxc
    have hx2 : x ∈ C.B2 c := hbc ▸ hxB2
    rw [hB2e] at hx2; exact (Finset.notMem_empty x hx2).elim
  · have hbc : b = c := by by_contra h; exact C.hS1_not_adj_I hxS1 (C.hL_sub hcL) (Ne.symm h) hxc
    exact hbc ▸ (C.mem_S1.mp hxS1).2

private lemma kill3_not_adj_S1_B2 (C : C7Ctx α)
    {c u b w : α} (hcL : c ∈ C.L) (hce : C.Bhi c = ∅)
    (hu : u ∈ C.S1 c) (hbL : b ∈ C.L) (hw : w ∈ C.B2 b) : ¬C.G.Adj u w := by
  intro huw
  have hB2e : C.B2 c = ∅ := C.hB2_empty_of_Bhi_empty hce
  have hB3e : C.B3 c = ∅ := C.hB3_empty_of_Bhi_empty hce
  have hbc : b ≠ c := fun h => by have h2 : w ∈ C.B2 c := h ▸ hw; rw [hB2e] at h2; exact Finset.notMem_empty w h2
  obtain ⟨a, haK, hwM⟩ := C.hB2_pair hbL hw
  obtain ⟨a', ha'K, ha'a, _⟩ := C.hK_other haK
  obtain ⟨b₂, hb₂, hb2b⟩ := C.hL3_other b
  have hb₂L := C.hL3_sub hb₂
  obtain ⟨z₂, hz₂⟩ := (C.mem_L3.mp hb₂).2
  have hb2c : b₂ ≠ c := fun h => by have h3 : z₂ ∈ C.B3 c := h ▸ hz₂; rw [hB3e] at h3; exact Finset.notMem_empty z₂ h3
  exact no_broom6 C.ht5 (C.hS1_adj hu).symm huw (C.adj_B2_B3 hbL hb₂L hb2b.symm hw hz₂)
    (C.hB3_adj_K hz₂ ha'K) (C.hB3_adj_b hz₂)
    (fun h => C.hB2_not_adj_L hbL hw hcL hbc.symm h.symm)
    (fun h => C.hB3_not_adj_L hz₂ hcL hb2c.symm h.symm)
    (C.hI_not_adj (C.hL_sub hcL) (C.hKI ha'K)) (C.hI_not_adj (C.hL_sub hcL) (C.hL_sub hb₂L))
    (C.not_adj_S1_B3 hcL hb₂L hb2c.symm hu hz₂) (C.hS1_L_not_adj_K hcL hu ha'K)
    (C.hS1_not_adj_I hu (C.hL_sub hb₂L) hb2c)
    (C.hB2_not_adj_otherK hbL hwM ha'K ha'a) (C.hB2_not_adj_L hbL hw hb₂L hb2b)
    (C.hI_not_adj (C.hKI ha'K) (C.hL_sub hb₂L)) (fun h => C.hL_notK hb₂L (h ▸ ha'K))

private lemma kill3_ext_must_be_S2K (C : C7Ctx α)
    (hno2L : ∀ v : α, v ∉ C.I → (C.M v ∩ C.L).card ≤ 1)
    {c u w : α} (hcL : c ∈ C.L) (hce : C.Bhi c = ∅)
    (hother_ne : ∀ b ∈ C.L, b ≠ c → (C.Bhi b).Nonempty)
    (hu : u ∈ C.S1 c) (hw_out : w ∉ insert c (C.S1 c)) (huw : C.G.Adj u w) : w ∈ C.S2K := by
  have hB3e : C.B3 c = ∅ := C.hB3_empty_of_Bhi_empty hce
  have hwI : w ∉ C.I := fun h =>
    C.hS1_not_adj_I hu h (fun heq => hw_out (by rw [heq]; exact Finset.mem_insert_self c _)) huw
  rcases C.classify_no2L hno2L hwI with hwSK | ⟨b, hbL, hwB3 | hwB2 | hwS1⟩
  · rcases C.classify_SK hwSK with hw2 | ⟨a, haK, hw1⟩
    · exact hw2
    · exfalso
      obtain ⟨a', ha'K, ha'a, _⟩ := C.hK_other haK
      obtain ⟨b₁, hb₁, _⟩ := C.hL3_other c
      have hb₁L := C.hL3_sub hb₁
      obtain ⟨z₁, hz₁⟩ := (C.mem_L3.mp hb₁).2
      have hb1c : b₁ ≠ c := fun h => by have h3 : z₁ ∈ C.B3 c := h ▸ hz₁; rw [hB3e] at h3; exact Finset.notMem_empty z₁ h3
      have hunz1 := C.not_adj_S1_B3 hcL hb₁L hb1c.symm hu hz₁
      have ha'b1 : a' ≠ b₁ := fun h => C.hL_notK hb₁L (h ▸ ha'K)
      by_cases hwz1 : C.G.Adj w z₁
      · exact no_broom6 C.ht5 (C.hS1_adj hu).symm huw hwz1 (C.hB3_adj_K hz₁ ha'K) (C.hB3_adj_b hz₁)
          (fun h => C.hSK_not_adj_L hwSK hcL h.symm) (fun h => C.hB3_not_adj_L hz₁ hcL hb1c.symm h.symm)
          (C.hI_not_adj (C.hL_sub hcL) (C.hKI ha'K)) (C.hI_not_adj (C.hL_sub hcL) (C.hL_sub hb₁L))
          hunz1 (C.hS1_L_not_adj_K hcL hu ha'K) (C.hS1_not_adj_I hu (C.hL_sub hb₁L) hb1c)
          (C.hS1_not_adj_I hw1 (C.hKI ha'K) ha'a) (C.hSK_not_adj_L hwSK hb₁L)
          (C.hI_not_adj (C.hKI ha'K) (C.hL_sub hb₁L)) ha'b1
      · exact no_broom6 C.ht5 huw (C.hS1_adj hw1) (C.hB3_adj_K hz₁ haK).symm
          (C.hB3_adj_K hz₁ ha'K) (C.hB3_adj_b hz₁)
          (C.hS1_L_not_adj_K hcL hu haK) hunz1 (C.hS1_L_not_adj_K hcL hu ha'K)
          (C.hS1_not_adj_I hu (C.hL_sub hb₁L) hb1c)
          hwz1 (C.hS1_not_adj_I hw1 (C.hKI ha'K) ha'a) (C.hSK_not_adj_L hwSK hb₁L)
          (C.hI_not_adj (C.hKI haK) (C.hKI ha'K)) (C.hI_not_adj (C.hKI haK) (C.hL_sub hb₁L))
          (C.hI_not_adj (C.hKI ha'K) (C.hL_sub hb₁L)) ha'b1
  · exfalso
    have hbc : b ≠ c := fun h => by have h3 : w ∈ C.B3 c := h ▸ hwB3; rw [hB3e] at h3; exact Finset.notMem_empty w h3
    exact C.not_adj_S1_B3 hcL hbL hbc.symm hu hwB3 huw
  · exact (C.kill3_not_adj_S1_B2 hcL hce hu hbL hwB2 huw).elim
  · exfalso
    have hbc : b ≠ c := fun h => hw_out (Finset.mem_insert_of_mem (h ▸ hwS1))
    obtain ⟨w', hw'hi⟩ := hother_ne b hbL hbc
    rcases Finset.mem_union.mp hw'hi with hw'3 | hw'2
    · obtain ⟨k₀, hk₀, k₁, hk₁, hk01, _⟩ := C.hK_pair
      have hunw' := C.not_adj_S1_B3 hcL hbL hbc.symm hu hw'3
      by_cases hww' : C.G.Adj w w'
      · exact no_broom6 C.ht5 (C.hS1_adj hu).symm huw hww' (C.hB3_adj_K hw'3 hk₀) (C.hB3_adj_K hw'3 hk₁)
          (fun h => C.hS1_not_adj_I hwS1 (C.hL_sub hcL) hbc.symm h.symm)
          (fun h => C.hB3_not_adj_L hw'3 hcL hbc.symm h.symm)
          (C.hI_not_adj (C.hL_sub hcL) (C.hKI hk₀)) (C.hI_not_adj (C.hL_sub hcL) (C.hKI hk₁))
          hunw' (C.hS1_L_not_adj_K hcL hu hk₀) (C.hS1_L_not_adj_K hcL hu hk₁)
          (C.hS1_L_not_adj_K hbL hwS1 hk₀) (C.hS1_L_not_adj_K hbL hwS1 hk₁)
          (C.hI_not_adj (C.hKI hk₀) (C.hKI hk₁)) hk01
      · exact no_broom6 C.ht5 huw (C.hS1_adj hwS1) (C.hB3_adj_b hw'3).symm
          (C.hB3_adj_K hw'3 hk₀) (C.hB3_adj_K hw'3 hk₁)
          (C.hS1_not_adj_I hu (C.hL_sub hbL) hbc) hunw'
          (C.hS1_L_not_adj_K hcL hu hk₀) (C.hS1_L_not_adj_K hcL hu hk₁)
          hww' (C.hS1_L_not_adj_K hbL hwS1 hk₀) (C.hS1_L_not_adj_K hbL hwS1 hk₁)
          (C.hI_not_adj (C.hL_sub hbL) (C.hKI hk₀)) (C.hI_not_adj (C.hL_sub hbL) (C.hKI hk₁))
          (C.hI_not_adj (C.hKI hk₀) (C.hKI hk₁)) hk01
    · obtain ⟨b₂, hb₂, hb2b⟩ := C.hL3_other b
      have hb₂L := C.hL3_sub hb₂
      obtain ⟨z₂, hz₂⟩ := (C.mem_L3.mp hb₂).2
      have hb2c : b₂ ≠ c := fun h => by have h3 : z₂ ∈ C.B3 c := h ▸ hz₂; rw [hB3e] at h3; exact Finset.notMem_empty z₂ h3
      have hw'z2 := C.adj_B2_B3 hbL hb₂L hb2b.symm hw'2 hz₂
      have hunw' := C.kill3_not_adj_S1_B2 hcL hce hu hbL hw'2
      have hunz2 := C.not_adj_S1_B3 hcL hb₂L hb2c.symm hu hz₂
      have hwnz2 := C.not_adj_S1_B3 hbL hb₂L hb2b.symm hwS1 hz₂
      by_cases hww' : C.G.Adj w w'
      · exact no_P6 C.ht5 (C.hS1_adj hu).symm huw hww' hw'z2 (C.hB3_adj_b hz₂)
          (fun h => C.hS1_not_adj_I hwS1 (C.hL_sub hcL) hbc.symm h.symm)
          (fun h => C.hB2_not_adj_L hbL hw'2 hcL hbc.symm h.symm)
          (fun h => C.hB3_not_adj_L hz₂ hcL hb2c.symm h.symm) (C.hI_not_adj (C.hL_sub hcL) (C.hL_sub hb₂L))
          hunw' hunz2 (C.hS1_not_adj_I hu (C.hL_sub hb₂L) hb2c)
          hwnz2 (C.hS1_not_adj_I hwS1 (C.hL_sub hb₂L) hb2b) (C.hB2_not_adj_L hbL hw'2 hb₂L hb2b)
      · exact no_P6 C.ht5 huw (C.hS1_adj hwS1) (C.hB2_adj_b hw'2).symm hw'z2 (C.hB3_adj_b hz₂)
          (C.hS1_not_adj_I hu (C.hL_sub hbL) hbc) hunw' hunz2 (C.hS1_not_adj_I hu (C.hL_sub hb₂L) hb2c)
          hww' hwnz2 (C.hS1_not_adj_I hwS1 (C.hL_sub hb₂L) hb2b)
          (fun h => C.hB3_not_adj_L hz₂ hbL hb2b.symm h.symm)
          (C.hI_not_adj (C.hL_sub hbL) (C.hL_sub hb₂L)) (C.hB2_not_adj_L hbL hw'2 hb₂L hb2b)

private lemma kill3_q_struct (C : C7Ctx α)
    {c u q : α} (hcL : c ∈ C.L) (hce : C.Bhi c = ∅)
    (hu : u ∈ C.S1 c) (hq : q ∈ C.S2K) (huq : C.G.Adj u q) :
    (∀ b ∈ C.L, ∀ z ∈ C.B3 b, C.G.Adj q z) ∧
    (∀ b₁ ∈ C.L, ∀ b₂ ∈ C.L, b₁ ≠ b₂ → ∀ z₁ ∈ C.B3 b₁, ∀ z₂ ∈ C.B3 b₂, C.G.Adj z₁ z₂) ∧
    (∀ b ∈ C.L, C.B2 b = ∅) := by
  have hB3e : C.B3 c = ∅ := C.hB3_empty_of_Bhi_empty hce
  have hB2e : C.B2 c = ∅ := C.hB2_empty_of_Bhi_empty hce
  have hqSK := C.hS2K_sub_SK hq
  have hqz : ∀ b ∈ C.L, ∀ z ∈ C.B3 b, C.G.Adj q z := by
    intro b hbL z hz
    have hbc : b ≠ c := fun h => by have h3 : z ∈ C.B3 c := h ▸ hz; rw [hB3e] at h3; exact Finset.notMem_empty z h3
    by_contra hnqz
    obtain ⟨k₀, hk₀, _, _, _, _⟩ := C.hK_pair
    exact no_P6 C.ht5 (C.hS1_adj hu).symm huq (C.hS2K_adj_K hq hk₀) (C.hB3_adj_K hz hk₀).symm (C.hB3_adj_b hz)
      (fun h => C.hSK_not_adj_L hqSK hcL h.symm) (C.hI_not_adj (C.hL_sub hcL) (C.hKI hk₀))
      (fun h => C.hB3_not_adj_L hz hcL hbc.symm h.symm) (C.hI_not_adj (C.hL_sub hcL) (C.hL_sub hbL))
      (C.hS1_L_not_adj_K hcL hu hk₀) (C.not_adj_S1_B3 hcL hbL hbc.symm hu hz)
      (C.hS1_not_adj_I hu (C.hL_sub hbL) hbc)
      hnqz (C.hSK_not_adj_L hqSK hbL) (C.hI_not_adj (C.hKI hk₀) (C.hL_sub hbL))
  have hz12 : ∀ b₁ ∈ C.L, ∀ b₂ ∈ C.L, b₁ ≠ b₂ → ∀ z₁ ∈ C.B3 b₁, ∀ z₂ ∈ C.B3 b₂, C.G.Adj z₁ z₂ := by
    intro b₁ hb₁L b₂ hb₂L h12 z₁ hz₁ z₂ hz₂
    have hb1c : b₁ ≠ c := fun h => by have h3 : z₁ ∈ C.B3 c := h ▸ hz₁; rw [hB3e] at h3; exact Finset.notMem_empty z₁ h3
    have hb2c : b₂ ≠ c := fun h => by have h3 : z₂ ∈ C.B3 c := h ▸ hz₂; rw [hB3e] at h3; exact Finset.notMem_empty z₂ h3
    by_contra hn12
    exact no_claw6 C.ht5 huq.symm (hqz b₁ hb₁L z₁ hz₁) (hqz b₂ hb₂L z₂ hz₂)
      (C.hB3_adj_b hz₁) (C.hB3_adj_b hz₂)
      hn12 (C.not_adj_S1_B3 hcL hb₁L hb1c.symm hu hz₁) (C.not_adj_S1_B3 hcL hb₂L hb2c.symm hu hz₂)
      (C.hSK_not_adj_L hqSK hb₁L) (C.hS1_not_adj_I hu (C.hL_sub hb₁L) hb1c)
      (C.hB3_not_adj_L hz₂ hb₁L h12)
      (C.hSK_not_adj_L hqSK hb₂L) (C.hS1_not_adj_I hu (C.hL_sub hb₂L) hb2c)
      (C.hB3_not_adj_L hz₁ hb₂L h12.symm) (C.hI_not_adj (C.hL_sub hb₁L) (C.hL_sub hb₂L))
  have hB2all : ∀ b ∈ C.L, C.B2 b = ∅ := by
    intro b hbL
    ext y
    simp only [Finset.notMem_empty, iff_false]
    intro hy
    have hbc : b ≠ c := fun h => by have h2 : y ∈ C.B2 c := h ▸ hy; rw [hB2e] at h2; exact Finset.notMem_empty y h2
    obtain ⟨a, haK, hyM⟩ := C.hB2_pair hbL hy
    obtain ⟨a', ha'K, ha'a, _⟩ := C.hK_other haK
    obtain ⟨b₂, hb₂, hb2b⟩ := C.hL3_other b
    have hb₂L := C.hL3_sub hb₂
    obtain ⟨z₂, hz₂⟩ := (C.mem_L3.mp hb₂).2
    have hb2c : b₂ ≠ c := fun h => by have h3 : z₂ ∈ C.B3 c := h ▸ hz₂; rw [hB3e] at h3; exact Finset.notMem_empty z₂ h3
    have huny := C.kill3_not_adj_S1_B2 hcL hce hu hbL hy
    by_cases hqy : C.G.Adj q y
    · exact no_claw6 C.ht5 (C.hS2K_adj_K hq ha'K) huq.symm hqy (C.hS1_adj hu) (C.hB2_adj_b hy)
        huny (fun h => C.hS1_L_not_adj_K hcL hu ha'K h.symm)
        (fun h => C.hB2_not_adj_otherK hbL hyM ha'K ha'a h.symm)
        (C.hSK_not_adj_L hqSK hcL) (C.hI_not_adj (C.hKI ha'K) (C.hL_sub hcL))
        (C.hB2_not_adj_L hbL hy hcL hbc.symm)
        (C.hSK_not_adj_L hqSK hbL) (C.hI_not_adj (C.hKI ha'K) (C.hL_sub hbL))
        (C.hS1_not_adj_I hu (C.hL_sub hbL) hbc) (C.hI_not_adj (C.hL_sub hcL) (C.hL_sub hbL))
    · exact no_claw6 C.ht5 (C.hB3_adj_b hz₂) (C.adj_B2_B3 hbL hb₂L hb2b.symm hy hz₂).symm
        (hqz b₂ hb₂L z₂ hz₂).symm (C.hB2_adj_b hy) huq.symm
        (fun h => hqy h.symm) (fun h => C.hB2_not_adj_L hbL hy hb₂L hb2b h.symm)
        (fun h => C.hSK_not_adj_L hqSK hb₂L h.symm)
        (C.hB3_not_adj_L hz₂ hbL hb2b.symm) (C.hI_not_adj (C.hL_sub hb₂L) (C.hL_sub hbL))
        (C.hSK_not_adj_L hqSK hbL)
        (fun h => C.not_adj_S1_B3 hcL hb₂L hb2c.symm hu hz₂ h.symm)
        (fun h => C.hS1_not_adj_I hu (C.hL_sub hb₂L) hb2c h.symm)
        (fun h => huny h.symm) (fun h => C.hS1_not_adj_I hu (C.hL_sub hbL) hbc h.symm)
  exact ⟨hqz, hz12, hB2all⟩

private lemma kill3_S1_isolated (C : C7Ctx α)
    (hno2L : ∀ v : α, v ∉ C.I → (C.M v ∩ C.L).card ≤ 1)
    {c u q b₁ b₂ z₂ : α} (hcL : c ∈ C.L) (hce : C.Bhi c = ∅)
    (hother_ne : ∀ b ∈ C.L, b ≠ c → (C.Bhi b).Nonempty)
    (hu : u ∈ C.S1 c) (hq : q ∈ C.S2K) (huq : C.G.Adj u q)
    (hb₁ : b₁ ∈ C.L3) (hb₂ : b₂ ∈ C.L3) (h12 : b₁ ≠ b₂) (hz₂ : z₂ ∈ C.B3 b₂) :
    ∀ u' ∈ insert b₁ (C.S1 b₁), ∀ v ∈ Finset.univ \ (C.B3 b₁ ∪ insert b₁ (C.S1 b₁)),
      ¬C.G.Adj u' v := by
  have hb₁L := C.hL3_sub hb₁; have hb₂L := C.hL3_sub hb₂
  have hB3e : C.B3 c = ∅ := C.hB3_empty_of_Bhi_empty hce
  obtain ⟨z₁, hz₁⟩ := (C.mem_L3.mp hb₁).2
  have hb1c : b₁ ≠ c := fun h => by have h3 : z₁ ∈ C.B3 c := h ▸ hz₁; rw [hB3e] at h3; exact Finset.notMem_empty z₁ h3
  have hb2c : b₂ ≠ c := fun h => by have h3 : z₂ ∈ C.B3 c := h ▸ hz₂; rw [hB3e] at h3; exact Finset.notMem_empty z₂ h3
  obtain ⟨hqz, _, hB2all⟩ := C.kill3_q_struct hcL hce hu hq huq
  have hqSK := C.hS2K_sub_SK hq
  intro u' hu'K v hvHA hu'v
  have hv_out := (Finset.mem_sdiff.mp hvHA).2
  rcases Finset.mem_insert.mp hu'K with hu'1 | hu'S
  · subst u'
    have hvI : v ∉ C.I := fun h => C.hI_not_adj (C.hL_sub hb₁L) h hu'v
    rcases C.classify_no2L hno2L hvI with hvSK | ⟨b, hbL, hvB3 | hvB2 | hvS1⟩
    · exact C.hSK_not_adj_L hvSK hb₁L hu'v.symm
    · have hbb1 : b = b₁ := by by_contra h; exact C.hB3_not_adj_L hvB3 hb₁L (Ne.symm h) hu'v.symm
      exact hv_out (Finset.mem_union_left _ (hbb1 ▸ hvB3))
    · rw [hB2all b hbL] at hvB2; exact Finset.notMem_empty v hvB2
    · have hbb1 : b = b₁ := by by_contra h; exact C.hS1_not_adj_I hvS1 (C.hL_sub hb₁L) (Ne.symm h) hu'v.symm
      exact hv_out (Finset.mem_union_right _ (Finset.mem_insert_of_mem (hbb1 ▸ hvS1)))
  · by_cases hvI : v ∈ C.I
    · exact C.hS1_not_adj_I hu'S hvI
        (fun h => hv_out (Finset.mem_union_right _ (by rw [h]; exact Finset.mem_insert_self b₁ _))) hu'v
    · rcases C.classify_no2L hno2L hvI with hvSK | ⟨b, hbL, hvB3 | hvB2 | hvS1⟩
      · have hu'nu : ¬C.G.Adj u' u := fun h => by
          have hu'_not : u' ∉ insert c (C.S1 c) := fun hm => by
            rcases Finset.mem_insert.mp hm with rfl | hmS
            · exact (C.mem_S1.mp hu'S).1 (C.hL_sub hcL)
            · have heq := (C.mem_S1.mp hu'S).2.symm.trans (C.mem_S1.mp hmS).2
              exact hb1c (Finset.singleton_injective heq)
          have hu'2K := C.kill3_ext_must_be_S2K hno2L hcL hce hother_ne hu hu'_not h.symm
          have hc1 : (C.M u').card = 1 := by rw [(C.mem_S1.mp hu'S).2, Finset.card_singleton]
          rw [(C.mem_S2K.mp hu'2K).2, C.hK2] at hc1; omega
        have hnot_u_S2K : ∀ q' ∈ C.S2K, C.G.Adj u q' → ¬C.G.Adj u' q' := fun q' hq' huq' hu'q' => by
          have hq'z2 := (C.kill3_q_struct hcL hce hu hq' huq').1 b₂ hb₂L z₂ hz₂
          exact no_claw6 C.ht5 hq'z2 huq'.symm hu'q'.symm (C.hS1_adj hu) (C.hS1_adj hu'S)
            (fun h => hu'nu h.symm)
            (fun h => C.not_adj_S1_B3 hcL hb₂L hb2c.symm hu hz₂ h.symm)
            (fun h => C.not_adj_S1_B3 hb₁L hb₂L h12 hu'S hz₂ h.symm)
            (C.hSK_not_adj_L (C.hS2K_sub_SK hq') hcL) (C.hB3_not_adj_L hz₂ hcL hb2c.symm)
            (C.hS1_not_adj_I hu'S (C.hL_sub hcL) hb1c.symm)
            (C.hSK_not_adj_L (C.hS2K_sub_SK hq') hb₁L) (C.hB3_not_adj_L hz₂ hb₁L h12)
            (C.hS1_not_adj_I hu (C.hL_sub hb₁L) hb1c) (C.hI_not_adj (C.hL_sub hcL) (C.hL_sub hb₁L))
        rcases C.classify_SK hvSK with hv2 | ⟨a, haK, hv1⟩
        · have hvnu : ¬C.G.Adj u v := fun huv => hnot_u_S2K v hv2 huv hu'v
          have hu'nq : ¬C.G.Adj u' q := hnot_u_S2K q hq huq
          have hvz2 : C.G.Adj v z₂ := by
            by_contra hnvz2
            obtain ⟨k₀, hk₀, _, _, _, _⟩ := C.hK_pair
            exact no_P6 C.ht5 (C.hS1_adj hu'S).symm hu'v (C.hS2K_adj_K hv2 hk₀)
              (C.hB3_adj_K hz₂ hk₀).symm (C.hB3_adj_b hz₂)
              (fun h => C.hSK_not_adj_L hvSK hb₁L h.symm) (C.hI_not_adj (C.hL_sub hb₁L) (C.hKI hk₀))
              (fun h => C.hB3_not_adj_L hz₂ hb₁L h12 h.symm) (C.hI_not_adj (C.hL_sub hb₁L) (C.hL_sub hb₂L))
              (C.hS1_L_not_adj_K hb₁L hu'S hk₀) (C.not_adj_S1_B3 hb₁L hb₂L h12 hu'S hz₂)
              (C.hS1_not_adj_I hu'S (C.hL_sub hb₂L) h12.symm)
              hnvz2 (C.hSK_not_adj_L hvSK hb₂L) (C.hI_not_adj (C.hKI hk₀) (C.hL_sub hb₂L))
          by_cases hqv : C.G.Adj q v
          · exact no_P6 C.ht5 (C.hS1_adj hu).symm huq hqv hu'v.symm (C.hS1_adj hu'S)
              (fun h => C.hSK_not_adj_L hqSK hcL h.symm) (fun h => C.hSK_not_adj_L hvSK hcL h.symm)
              (fun h => C.hS1_not_adj_I hu'S (C.hL_sub hcL) hb1c.symm h.symm)
              (C.hI_not_adj (C.hL_sub hcL) (C.hL_sub hb₁L))
              hvnu (fun h => hu'nu h.symm) (C.hS1_not_adj_I hu (C.hL_sub hb₁L) hb1c)
              (fun h => hu'nq h.symm) (C.hSK_not_adj_L hqSK hb₁L) (C.hSK_not_adj_L hvSK hb₁L)
          · exact no_P6 C.ht5 (C.hS1_adj hu).symm huq (hqz b₂ hb₂L z₂ hz₂) hvz2.symm hu'v.symm
              (fun h => C.hSK_not_adj_L hqSK hcL h.symm) (fun h => C.hB3_not_adj_L hz₂ hcL hb2c.symm h.symm)
              (fun h => C.hSK_not_adj_L hvSK hcL h.symm)
              (fun h => C.hS1_not_adj_I hu'S (C.hL_sub hcL) hb1c.symm h.symm)
              (C.not_adj_S1_B3 hcL hb₂L hb2c.symm hu hz₂) hvnu (fun h => hu'nu h.symm)
              hqv (fun h => hu'nq h.symm) (fun h => C.not_adj_S1_B3 hb₁L hb₂L h12 hu'S hz₂ h.symm)
        · obtain ⟨a', ha'K, ha'a, _⟩ := C.hK_other haK
          have ha'b2 : a' ≠ b₂ := fun h => C.hL_notK hb₂L (h ▸ ha'K)
          have hu'nz2 := C.not_adj_S1_B3 hb₁L hb₂L h12 hu'S hz₂
          by_cases hvz2 : C.G.Adj v z₂
          · exact no_broom6 C.ht5 (C.hS1_adj hu'S).symm hu'v hvz2 (C.hB3_adj_K hz₂ ha'K) (C.hB3_adj_b hz₂)
              (fun h => C.hSK_not_adj_L hvSK hb₁L h.symm) (fun h => C.hB3_not_adj_L hz₂ hb₁L h12 h.symm)
              (C.hI_not_adj (C.hL_sub hb₁L) (C.hKI ha'K)) (C.hI_not_adj (C.hL_sub hb₁L) (C.hL_sub hb₂L))
              hu'nz2 (C.hS1_L_not_adj_K hb₁L hu'S ha'K) (C.hS1_not_adj_I hu'S (C.hL_sub hb₂L) h12.symm)
              (C.hS1_not_adj_I hv1 (C.hKI ha'K) ha'a) (C.hSK_not_adj_L hvSK hb₂L)
              (C.hI_not_adj (C.hKI ha'K) (C.hL_sub hb₂L)) ha'b2
          · exact no_broom6 C.ht5 hu'v (C.hS1_adj hv1) (C.hB3_adj_K hz₂ haK).symm
              (C.hB3_adj_K hz₂ ha'K) (C.hB3_adj_b hz₂)
              (C.hS1_L_not_adj_K hb₁L hu'S haK) hu'nz2 (C.hS1_L_not_adj_K hb₁L hu'S ha'K)
              (C.hS1_not_adj_I hu'S (C.hL_sub hb₂L) h12.symm)
              hvz2 (C.hS1_not_adj_I hv1 (C.hKI ha'K) ha'a) (C.hSK_not_adj_L hvSK hb₂L)
              (C.hI_not_adj (C.hKI haK) (C.hKI ha'K)) (C.hI_not_adj (C.hKI haK) (C.hL_sub hb₂L))
              (C.hI_not_adj (C.hKI ha'K) (C.hL_sub hb₂L)) ha'b2
      · exact C.not_adj_S1_B3 hb₁L hbL (fun h => hv_out (Finset.mem_union_left _ (h.symm ▸ hvB3))) hu'S hvB3 hu'v
      · rw [hB2all b hbL] at hvB2; exact Finset.notMem_empty v hvB2
      · have hbb1 : b ≠ b₁ := fun h => hv_out (Finset.mem_union_right _ (Finset.mem_insert_of_mem (h ▸ hvS1)))
        by_cases hbc : b = c
        · subst b
          have hu'_not : u' ∉ insert c (C.S1 c) := fun hm => by
            rcases Finset.mem_insert.mp hm with rfl | hmS
            · exact (C.mem_S1.mp hu'S).1 (C.hL_sub hcL)
            · exact hb1c (Finset.singleton_injective ((C.mem_S1.mp hu'S).2.symm.trans (C.mem_S1.mp hmS).2))
          have hu'2K := C.kill3_ext_must_be_S2K hno2L hcL hce hother_ne hvS1 hu'_not hu'v.symm
          have hc1 : (C.M u').card = 1 := by rw [(C.mem_S1.mp hu'S).2, Finset.card_singleton]
          rw [(C.mem_S2K.mp hu'2K).2, C.hK2] at hc1; omega
        · obtain ⟨zb, hzb_hi⟩ := hother_ne b hbL hbc
          have hzb : zb ∈ C.B3 b := by
            rcases Finset.mem_union.mp hzb_hi with h3 | h2
            · exact h3
            · rw [hB2all b hbL] at h2; exact (Finset.notMem_empty zb h2).elim
          obtain ⟨k₀, hk₀, k₁, hk₁, hk01, _⟩ := C.hK_pair
          have hu'nzb := C.not_adj_S1_B3 hb₁L hbL hbb1.symm hu'S hzb
          by_cases hvzb : C.G.Adj v zb
          · exact no_broom6 C.ht5 (C.hS1_adj hu'S).symm hu'v hvzb (C.hB3_adj_K hzb hk₀) (C.hB3_adj_K hzb hk₁)
              (fun h => C.hS1_not_adj_I hvS1 (C.hL_sub hb₁L) hbb1.symm h.symm)
              (fun h => C.hB3_not_adj_L hzb hb₁L hbb1.symm h.symm)
              (C.hI_not_adj (C.hL_sub hb₁L) (C.hKI hk₀)) (C.hI_not_adj (C.hL_sub hb₁L) (C.hKI hk₁))
              hu'nzb (C.hS1_L_not_adj_K hb₁L hu'S hk₀) (C.hS1_L_not_adj_K hb₁L hu'S hk₁)
              (C.hS1_L_not_adj_K hbL hvS1 hk₀) (C.hS1_L_not_adj_K hbL hvS1 hk₁)
              (C.hI_not_adj (C.hKI hk₀) (C.hKI hk₁)) hk01
          · exact no_broom6 C.ht5 hu'v (C.hS1_adj hvS1) (C.hB3_adj_b hzb).symm
              (C.hB3_adj_K hzb hk₀) (C.hB3_adj_K hzb hk₁)
              (C.hS1_not_adj_I hu'S (C.hL_sub hbL) hbb1) hu'nzb
              (C.hS1_L_not_adj_K hb₁L hu'S hk₀) (C.hS1_L_not_adj_K hb₁L hu'S hk₁)
              hvzb (C.hS1_L_not_adj_K hbL hvS1 hk₀) (C.hS1_L_not_adj_K hbL hvS1 hk₁)
              (C.hI_not_adj (C.hL_sub hbL) (C.hKI hk₀)) (C.hI_not_adj (C.hL_sub hbL) (C.hKI hk₁))
              (C.hI_not_adj (C.hKI hk₀) (C.hKI hk₁)) hk01

/-- **Killswitch 3 (`case7_kill3_pureS1`)**: Assuming no vertex outside `I` sees `≥ 2` leaves of `L`,
if some leaf `c ∈ L` has `B_c^{(3)} = B_c^{(2)} = ∅`, then `G` has a Hamiltonian path. -/
private lemma case7_kill3_pureS1 (C : C7Ctx α)
    (hno2L : ∀ v : α, v ∉ C.I → (C.M v ∩ C.L).card ≤ 1)
    {c : α} (hcL : c ∈ C.L) (hce : C.Bhi c = ∅) : HasHamiltonianPath C.G := by
  classical
  let L₁ : Finset α := C.L.filter (fun b => C.Bhi b = ∅)
  by_cases htwo : 2 ≤ L₁.card
  · obtain ⟨c₁, hc₁, c₂, hc₂, hc12⟩ := Finset.one_lt_card.mp (by omega : 1 < L₁.card)
    exact k3_twoPureS1_reduction C.G C.h3 C.ht5 C.hmin C.I C.hIind C.hImax (by have := C.hI6; omega)
      (C.hL_sub (Finset.mem_filter.mp hc₁).1) (C.hL_sub (Finset.mem_filter.mp hc₂).1) hc12
      (C.pure_of_Bhi_empty hno2L (Finset.mem_filter.mp hc₁).1 (Finset.mem_filter.mp hc₁).2)
      (C.pure_of_Bhi_empty hno2L (Finset.mem_filter.mp hc₂).1 (Finset.mem_filter.mp hc₂).2)
  have hother_ne : ∀ b ∈ C.L, b ≠ c → (C.Bhi b).Nonempty := by
    intro b hbL hbc
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hsub : ({c, b} : Finset α) ⊆ L₁ := fun w hw => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hcL, hce⟩
      · exact Finset.mem_filter.mpr ⟨hbL, hemp⟩
    have := Finset.card_le_card hsub; rw [Finset.card_pair hbc.symm] at this; exact htwo this
  obtain ⟨k₀, hk₀, _, _, _, _⟩ := C.hK_pair
  have hex_uw : ∃ u ∈ C.S1 c, ∃ w, w ∉ insert c (C.S1 c) ∧ C.G.Adj u w := by
    obtain ⟨p⟩ := C.hconn c k₀
    have hk₀_not : k₀ ∉ insert c (C.S1 c) := fun h => by
      rcases Finset.mem_insert.mp h with h1 | h2
      · exact C.hL_notK hcL (h1 ▸ hk₀)
      · exact (C.mem_S1.mp h2).1 (C.hKI hk₀)
    have hfind : ∀ {x y : α} (q : C.G.Walk x y), x ∈ insert c (C.S1 c) → y ∉ insert c (C.S1 c) →
        ∃ u ∈ C.S1 c, ∃ w, w ∉ insert c (C.S1 c) ∧ C.G.Adj u w := by
      intro x y q
      induction q with
      | nil => intro hx hy; exact (hy hx).elim
      | @cons a d _ had _ ih =>
        intro ha hy
        by_cases hd : d ∈ insert c (C.S1 c)
        · exact ih hd hy
        · rcases Finset.mem_insert.mp ha with rfl | haS
          · have hdI : d ∉ C.I := fun h => C.hI_not_adj (C.hL_sub hcL) h had
            exact (hd (Finset.mem_insert_of_mem (C.mem_S1.mpr ⟨hdI, C.pure_of_Bhi_empty hno2L hcL hce d hdI had.symm⟩))).elim
          · exact ⟨a, haS, d, hd, had⟩
    exact hfind p (Finset.mem_insert_self c _) hk₀_not
  obtain ⟨u, hu, q, hq_out, huq⟩ := hex_uw
  have hq : q ∈ C.S2K := C.kill3_ext_must_be_S2K hno2L hcL hce hother_ne hu hq_out huq
  have hqSK := C.hS2K_sub_SK hq
  obtain ⟨hqz, hz12, hB2all⟩ := C.kill3_q_struct hcL hce hu hq huq
  have hB3e : C.B3 c = ∅ := C.hB3_empty_of_Bhi_empty hce
  obtain ⟨b₁, hb₁, _⟩ := C.hL3_other c
  obtain ⟨b₂, hb₂, hb21⟩ := C.hL3_other b₁
  have hb₁L := C.hL3_sub hb₁; have hb₂L := C.hL3_sub hb₂
  obtain ⟨z₁, hz₁⟩ := (C.mem_L3.mp hb₁).2
  obtain ⟨z₂, hz₂⟩ := (C.mem_L3.mp hb₂).2
  have hb1c : b₁ ≠ c := fun h => by have h3 : z₁ ∈ C.B3 c := h ▸ hz₁; rw [hB3e] at h3; exact Finset.notMem_empty z₁ h3
  have hb2c : b₂ ≠ c := fun h => by have h3 : z₂ ∈ C.B3 c := h ▸ hz₂; rw [hB3e] at h3; exact Finset.notMem_empty z₂ h3
  let F : Finset α := C.B3 b₁
  let K_b : Finset α := insert b₁ (C.S1 b₁)
  let H_A : Finset α := Finset.univ \ (F ∪ K_b)
  have hdisjFK : Disjoint F K_b := Finset.disjoint_left.mpr fun w hwF hwK => by
    rcases Finset.mem_insert.mp hwK with rfl | hwS
    · exact (C.mem_B3.mp hwF).1 (C.hL_sub hb₁L)
    · have hc := C.hB3_card hb₁L hwF; rw [(C.mem_S1.mp hwS).2, Finset.card_singleton] at hc; omega
  have hK_isol := C.kill3_S1_isolated hno2L hcL hce hother_ne hu hq huq hb₁ hb₂ hb21.symm hz₂
  have hq_HA : q ∈ H_A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
    rcases Finset.mem_union.mp h with h1 | h2
    · have hc := C.hB3_card hb₁L h1; rw [(C.mem_S2K.mp hq).2, C.hK2] at hc; omega
    · rcases Finset.mem_insert.mp h2 with rfl | h4
      · exact (C.mem_S2K.mp hq).1 (C.hL_sub hb₁L)
      · have hc : (C.M q).card = 1 := by rw [(C.mem_S1.mp h4).2, Finset.card_singleton]
        rw [(C.mem_S2K.mp hq).2, C.hK2] at hc; omega⟩
  have hu_HA : u ∈ H_A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
    rcases Finset.mem_union.mp h with h1 | h2
    · have hc := C.hB3_card hb₁L h1; rw [(C.mem_S1.mp hu).2, Finset.card_singleton] at hc; omega
    · rcases Finset.mem_insert.mp h2 with rfl | h4
      · exact (C.mem_S1.mp hu).1 (C.hL_sub hb₁L)
      · exact hb1c (Finset.singleton_injective ((C.mem_S1.mp h4).2.symm.trans (C.mem_S1.mp hu).2))⟩
  have hαF : ∀ J : Finset α, J ⊆ F → C.G.IsIndepSet (J : Set α) → J.card ≤ 2 :=
    alpha_le_two_of_no_indep3 fun w₁ hw1 w₂ hw2 w₃ hw3 h12' h13' h23' hn12 hn13 hn23 =>
      no_fork6 C.ht5 (hqz b₁ hb₁L w₁ hw1) (hqz b₁ hb₁L w₂ hw2) (hqz b₁ hb₁L w₃ hw3)
        huq.symm (C.hS1_adj hu) hn12 hn13 hn23
        (fun h => C.not_adj_S1_B3 hcL hb₁L hb1c.symm hu hw1 h.symm)
        (fun h => C.not_adj_S1_B3 hcL hb₁L hb1c.symm hu hw2 h.symm)
        (fun h => C.not_adj_S1_B3 hcL hb₁L hb1c.symm hu hw3 h.symm)
        (C.hSK_not_adj_L hqSK hcL) (C.hB3_not_adj_L hw1 hcL hb1c.symm)
        (C.hB3_not_adj_L hw2 hcL hb1c.symm) (C.hB3_not_adj_L hw3 hcL hb1c.symm) h12' h13' h23'
  have hjoin : ∀ u' ∈ K_b, ∀ w ∈ F, C.G.Adj u' w := fun u' hu'K w hwF => by
    rcases Finset.mem_insert.mp hu'K with rfl | hu'S
    · exact (C.hB3_adj_b hwF).symm
    · by_contra hnu'w
      exact no_P6 C.ht5 (C.hS1_adj hu'S) (C.hB3_adj_b hwF).symm (hqz b₁ hb₁L w hwF).symm huq.symm (C.hS1_adj hu)
        hnu'w (hK_isol u' hu'K q hq_HA) (hK_isol u' hu'K u hu_HA)
        (C.hS1_not_adj_I hu'S (C.hL_sub hcL) hb1c.symm)
        (fun h => C.hSK_not_adj_L hqSK hb₁L h.symm)
        (fun h => C.hS1_not_adj_I hu (C.hL_sub hb₁L) hb1c h.symm)
        (C.hI_not_adj (C.hL_sub hb₁L) (C.hL_sub hcL))
        (fun h => C.not_adj_S1_B3 hcL hb₁L hb1c.symm hu hwF h.symm)
        (C.hB3_not_adj_L hwF hcL hb1c.symm) (C.hSK_not_adj_L hqSK hcL)
  have hF_mod : ∀ v ∈ H_A, ∀ w₁ ∈ F, C.G.Adj v w₁ → ∀ w₂ ∈ F, C.G.Adj v w₂ := by
    intro v hvHA w₁ hw₁ hvw₁ w₂ hw₂
    have hv_out := (Finset.mem_sdiff.mp hvHA).2
    by_cases hvI : v ∈ C.I
    · by_cases hvK : v ∈ C.K
      · exact (C.hB3_adj_K hw₂ hvK).symm
      · exact (C.hB3_not_adj_L hw₁ (Finset.mem_sdiff.mpr ⟨hvI, hvK⟩)
          (fun h => hv_out (Finset.mem_union_right _ (h ▸ Finset.mem_insert_self b₁ _))) hvw₁.symm).elim
    · rcases C.classify_no2L hno2L hvI with hvSK | ⟨b, hbL, hvB3 | hvB2 | hvS1⟩
      · by_contra hnvw2
        have hvnu : ¬C.G.Adj v u := fun hvu => by
          have hv_notc : v ∉ insert c (C.S1 c) := fun h => by
            rcases Finset.mem_insert.mp h with rfl | hS
            · exact hvI (C.hL_sub hcL)
            · exact C.hL_notK hcL ((C.mem_SK.mp hvSK).2 ((C.mem_S1.mp hS).2.symm ▸ Finset.mem_singleton_self c))
          have hv2K := C.kill3_ext_must_be_S2K hno2L hcL hce hother_ne hu hv_notc hvu.symm
          exact hnvw2 ((C.kill3_q_struct hcL hce hu hv2K hvu.symm).1 b₁ hb₁L w₂ hw₂)
        by_cases hvq : C.G.Adj v q
        · exact no_claw6 C.ht5 hvq.symm huq.symm (hqz b₁ hb₁L w₂ hw₂) (C.hS1_adj hu) (C.hB3_adj_b hw₂)
            (C.not_adj_S1_B3 hcL hb₁L hb1c.symm hu hw₂) hvnu hnvw2
            (C.hSK_not_adj_L hqSK hcL) (C.hSK_not_adj_L hvSK hcL) (C.hB3_not_adj_L hw₂ hcL hb1c.symm)
            (C.hSK_not_adj_L hqSK hb₁L) (C.hSK_not_adj_L hvSK hb₁L)
            (C.hS1_not_adj_I hu (C.hL_sub hb₁L) hb1c) (C.hI_not_adj (C.hL_sub hcL) (C.hL_sub hb₁L))
        · exact no_broom6 C.ht5 (C.hS1_adj hu).symm huq (hqz b₁ hb₁L w₁ hw₁) (C.hB3_adj_b hw₁) hvw₁.symm
            (fun h => C.hSK_not_adj_L hqSK hcL h.symm) (fun h => C.hB3_not_adj_L hw₁ hcL hb1c.symm h.symm)
            (C.hI_not_adj (C.hL_sub hcL) (C.hL_sub hb₁L)) (fun h => C.hSK_not_adj_L hvSK hcL h.symm)
            (C.not_adj_S1_B3 hcL hb₁L hb1c.symm hu hw₁)
            (C.hS1_not_adj_I hu (C.hL_sub hb₁L) hb1c) (fun h => hvnu h.symm)
            (C.hSK_not_adj_L hqSK hb₁L) (fun h => hvq h.symm) (fun h => C.hSK_not_adj_L hvSK hb₁L h.symm)
            (fun h => hvI (h ▸ C.hL_sub hb₁L))
      · exact hz12 b hbL b₁ hb₁L (fun h => hv_out (Finset.mem_union_left _ (show v ∈ C.B3 b₁ from h ▸ hvB3))) v hvB3 w₂ hw₂
      · rw [hB2all b hbL] at hvB2; exact (Finset.notMem_empty v hvB2).elim
      · exact (C.not_adj_S1_B3 hbL hb₁L
          (fun h => hv_out (Finset.mem_union_right _ (Finset.mem_insert_of_mem (h ▸ hvS1)))) hvS1 hw₁ hvw₁).elim
  have hmemHA_I : ∀ a ∈ C.I, a ≠ b₁ → a ∈ H_A := fun a haI hab1 =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
      rcases Finset.mem_union.mp h with h1 | h2
      · exact (C.mem_B3.mp h1).1 haI
      · rcases Finset.mem_insert.mp h2 with h3 | h4
        · exact hab1 h3
        · exact (C.mem_S1.mp h4).1 haI⟩
  have hmemHA_B3 : ∀ {b z}, b ∈ C.L → b ≠ b₁ → z ∈ C.B3 b → z ∈ H_A := fun hbL hbb1 hz =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
      rcases Finset.mem_union.mp h with h1 | h2
      · exact C.hB3_not_adj_L hz hb₁L hbb1.symm (C.hB3_adj_b h1)
      · rcases Finset.mem_insert.mp h2 with h3 | h4
        · exact (C.mem_B3.mp hz).1 (h3 ▸ C.hL_sub hb₁L)
        · have hc := C.hB3_card hbL hz; rw [(C.mem_S1.mp h4).2, Finset.card_singleton] at hc; omega⟩
  have hk₀_HA : k₀ ∈ H_A := hmemHA_I k₀ (C.hKI hk₀) (fun h => C.hL_notK hb₁L (h ▸ hk₀))
  have hb₂_HA : b₂ ∈ H_A := hmemHA_I b₂ (C.hL_sub hb₂L) hb21
  have hHA2 : 2 ≤ H_A.card := by
    have hsub : ({k₀, b₂} : Finset α) ⊆ H_A := fun w hw => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact hk₀_HA
      · exact hb₂_HA
    have := Finset.card_le_card hsub
    rw [Finset.card_pair (fun h : k₀ = b₂ => C.hL_notK hb₂L (h ▸ hk₀))] at this; exact this
  have hHA_conn : (C.G.induce (H_A : Set α)).Connected := by
    refine connected_induce_of_reach_I (I := C.I) hk₀_HA (fun a haI haHA => ?_) (fun v hvHA hvI => ?_)
    · by_cases haK : a ∈ C.K
      · have hz2HA := hmemHA_B3 hb₂L hb21 hz₂
        exact (SimpleGraph.Adj.reachable (show (C.G.induce (H_A : Set α)).Adj ⟨a, haHA⟩ ⟨z₂, hz2HA⟩ from
          (C.hB3_adj_K hz₂ haK).symm)).trans
          (SimpleGraph.Adj.reachable (show (C.G.induce (H_A : Set α)).Adj ⟨z₂, hz2HA⟩ ⟨k₀, hk₀_HA⟩ from
            C.hB3_adj_K hz₂ hk₀))
      · have haL : a ∈ C.L := Finset.mem_sdiff.mpr ⟨haI, haK⟩
        by_cases hac : a = c
        · subst hac
          exact ((SimpleGraph.Adj.reachable (show (C.G.induce (H_A : Set α)).Adj ⟨a, haHA⟩ ⟨u, hu_HA⟩ from
            (C.hS1_adj hu).symm)).trans
            (SimpleGraph.Adj.reachable (show (C.G.induce (H_A : Set α)).Adj ⟨u, hu_HA⟩ ⟨q, hq_HA⟩ from huq))).trans
            (SimpleGraph.Adj.reachable (show (C.G.induce (H_A : Set α)).Adj ⟨q, hq_HA⟩ ⟨k₀, hk₀_HA⟩ from
              C.hS2K_adj_K hq hk₀))
        · have hab1 : a ≠ b₁ := fun h => (Finset.mem_sdiff.mp haHA).2 (Finset.mem_union_right _ (h ▸ Finset.mem_insert_self b₁ _))
          obtain ⟨za, hza_hi⟩ := hother_ne a haL hac
          have hza : za ∈ C.B3 a := by
            rcases Finset.mem_union.mp hza_hi with h3 | h2
            · exact h3
            · rw [hB2all a haL] at h2; exact (Finset.notMem_empty za h2).elim
          have hzaHA := hmemHA_B3 haL hab1 hza
          exact (SimpleGraph.Adj.reachable (show (C.G.induce (H_A : Set α)).Adj ⟨a, haHA⟩ ⟨za, hzaHA⟩ from
            (C.hB3_adj_b hza).symm)).trans
            (SimpleGraph.Adj.reachable (show (C.G.induce (H_A : Set α)).Adj ⟨za, hzaHA⟩ ⟨k₀, hk₀_HA⟩ from
              C.hB3_adj_K hza hk₀))
    · obtain ⟨a, haM⟩ := Finset.card_pos.mp (by have := C.hM_pos hvI; omega : 0 < (C.M v).card)
      have haI := (mem_indepNbhd.mp haM).1; have hva := (mem_indepNbhd.mp haM).2
      have hab1 : a ≠ b₁ := fun h => hK_isol b₁ (Finset.mem_insert_self b₁ _) v hvHA (h ▸ hva.symm)
      exact ⟨a, haI, hmemHA_I a haI hab1, hva⟩
  exact case7_fan_kill C.G C.h3 C.hmin F K_b hdisjFK ⟨b₁, Finset.mem_insert_self b₁ _⟩
    hαF (C.hS1_insert_clique (C.hL_sub hb₁L)) hjoin hHA2 hHA_conn hK_isol hF_mod


/-! ### Section 7: Killswitch 4 — 2-Cluster 2-Core (`∃ z₁ ∈ B3 b₁, z₂ ∈ B3 b₂, ¬G.Adj z₁ z₂`) -/

private lemma kill4_B2_empty_third (C : C7Ctx α)
    {b₁ b₂ b₃ z₁ z₂ : α} (hb₁ : b₁ ∈ C.L) (hb₂ : b₂ ∈ C.L) (hb₃ : b₃ ∈ C.L)
    (h12 : b₁ ≠ b₂) (h13 : b₁ ≠ b₃) (h23 : b₂ ≠ b₃)
    (hz₁ : z₁ ∈ C.B3 b₁) (hz₂ : z₂ ∈ C.B3 b₂) (hn12 : ¬C.G.Adj z₁ z₂) : C.B2 b₃ = ∅ := by
  ext y
  simp only [Finset.notMem_empty, iff_false]
  intro hy
  exact no_claw6 C.ht5 (C.hB2_adj_b hy) (C.adj_B2_B3 hb₃ hb₁ h13.symm hy hz₁)
    (C.adj_B2_B3 hb₃ hb₂ h23.symm hy hz₂) (C.hB3_adj_b hz₁) (C.hB3_adj_b hz₂)
    hn12 (fun h => C.hB3_not_adj_L hz₁ hb₃ h13.symm h.symm)
    (fun h => C.hB3_not_adj_L hz₂ hb₃ h23.symm h.symm)
    (C.hB2_not_adj_L hb₃ hy hb₁ h13) (C.hI_not_adj (C.hL_sub hb₃) (C.hL_sub hb₁))
    (C.hB3_not_adj_L hz₂ hb₁ h12)
    (C.hB2_not_adj_L hb₃ hy hb₂ h23) (C.hI_not_adj (C.hL_sub hb₃) (C.hL_sub hb₂))
    (C.hB3_not_adj_L hz₁ hb₂ h12.symm) (C.hI_not_adj (C.hL_sub hb₁) (C.hL_sub hb₂))

private lemma kill4_pick_pure_block (C : C7Ctx α)
    (hBhi_ne : ∀ b ∈ C.L, (C.Bhi b).Nonempty)
    {b₁ b₂ z₁ z₂ : α} (hb₁ : b₁ ∈ C.L) (hb₂ : b₂ ∈ C.L) (h12 : b₁ ≠ b₂)
    (hz₁ : z₁ ∈ C.B3 b₁) (hz₂ : z₂ ∈ C.B3 b₂) (hn12 : ¬C.G.Adj z₁ z₂) :
    (∀ b ∈ C.L, (C.B3 b).Nonempty) ∧
    ∃ bStar ∈ C.L, ∃ b_same ∈ C.L, ∃ b_opp ∈ C.L,
      bStar ≠ b_same ∧ bStar ≠ b_opp ∧ b_same ≠ b_opp ∧
      C.B2 bStar = ∅ ∧
      ∃ z_same ∈ C.B3 b_same, ∃ z_opp ∈ C.B3 b_opp, ¬C.G.Adj z_same z_opp ∧
      (∀ x ∈ C.B3 bStar, C.G.Adj x z_same ∧ ¬C.G.Adj x z_opp) ∧
      (∀ b ∈ C.L, b ≠ bStar → ∀ v ∈ C.B3 b, ∀ x₁ ∈ C.B3 bStar, ∀ x₂ ∈ C.B3 bStar,
        C.G.Adj v x₁ → C.G.Adj v x₂) := by
  have hB3_ne : ∀ b ∈ C.L, (C.B3 b).Nonempty := by
    intro b hbL
    by_cases h1 : b = b₁
    · subst h1; exact ⟨z₁, hz₁⟩
    · by_cases h2 : b = b₂
      · subst h2; exact ⟨z₂, hz₂⟩
      · obtain ⟨w, hwhi⟩ := hBhi_ne b hbL
        rcases Finset.mem_union.mp hwhi with h3 | h2'
        · exact ⟨w, h3⟩
        · rw [C.kill4_B2_empty_third hb₁ hb₂ hbL h12 (Ne.symm h1) (Ne.symm h2) hz₁ hz₂ hn12] at h2'
          exact (Finset.notMem_empty w h2').elim
  obtain ⟨k₀, hk₀, _, _, _, _⟩ := C.hK_pair
  have hLsub : C.L ⊆ C.I.erase k₀ := fun b hb =>
    Finset.mem_erase.mpr ⟨fun h => C.hL_notK hb (h ▸ hk₀), C.hL_sub hb⟩
  obtain ⟨col, hcol⟩ := k3_twoCluster_crossBlock C.G C.ht5 C.I C.hIind k₀ (C.hKI hk₀)
    C.L hLsub (by have := C.hL_card; omega) C.B3 hB3_ne
    (fun b _ x hx => (C.mem_B3.mp hx).1) (fun b _ x hx => C.hB3_adj_K hx hk₀)
    (fun b _ x hx => C.hB3_adj_b hx) (fun b _ x hx b' hb' hne => C.hB3_not_adj_L hx hb' hne)
  have hpure : ∀ {ba bb bc za zb : α}, ba ∈ C.L → bb ∈ C.L → bc ∈ C.L →
      ba ≠ bb → bc ≠ ba → bc ≠ bb → za ∈ C.B3 ba → zb ∈ C.B3 bb → col za ≠ col zb →
      ∀ w₁ ∈ C.B3 bc, ∀ w₂ ∈ C.B3 bc, col w₁ = col w₂ := by
    intro ba bb bc za zb hba hbb hbc hab hca hcb hza hzb hne_ab w₁ hw₁ w₂ hw₂
    by_contra hne_w
    have hsplit : ∀ {wa wb : α}, wa ∈ C.B3 bc → wb ∈ C.B3 bc →
        col wa = col za → col wb = col zb → False := by
      intro wa wb hwa hwb hca' hcb'
      have hzawa := (hcol ba hba bc hbc hca.symm za hza wa hwa).mpr hca'.symm
      have hwbzb := (hcol bc hbc bb hbb hcb wb hwb zb hzb).mpr hcb'
      have hnzab : ¬C.G.Adj za zb := fun h => hne_ab ((hcol ba hba bb hbb hab za hza zb hzb).mp h)
      have hnzawb : ¬C.G.Adj za wb := fun h => hne_ab (((hcol ba hba bc hbc hca.symm za hza wb hwb).mp h).trans hcb')
      have hnwazb : ¬C.G.Adj wa zb := fun h => hne_ab (hca'.symm.trans ((hcol bc hbc bb hbb hcb wa hwa zb hzb).mp h))
      by_cases hwab : C.G.Adj wa wb
      · exact no_P6 C.ht5 (C.hB3_adj_b hza).symm hzawa hwab hwbzb (C.hB3_adj_b hzb)
          (fun h => C.hB3_not_adj_L hwa hba hca.symm h.symm)
          (fun h => C.hB3_not_adj_L hwb hba hca.symm h.symm)
          (fun h => C.hB3_not_adj_L hzb hba hab h.symm) (C.hI_not_adj (C.hL_sub hba) (C.hL_sub hbb))
          hnzawb hnzab (C.hB3_not_adj_L hza hbb hab.symm)
          hnwazb (C.hB3_not_adj_L hwa hbb hcb.symm) (C.hB3_not_adj_L hwb hbb hcb.symm)
      · exact no_P6 C.ht5 (C.hB3_adj_b hza).symm hzawa (C.hB3_adj_b hwa) (C.hB3_adj_b hwb).symm hwbzb
          (fun h => C.hB3_not_adj_L hwa hba hca.symm h.symm)
          (C.hI_not_adj (C.hL_sub hba) (C.hL_sub hbc))
          (fun h => C.hB3_not_adj_L hwb hba hca.symm h.symm)
          (fun h => C.hB3_not_adj_L hzb hba hab h.symm)
          (C.hB3_not_adj_L hza hbc hca) hnzawb hnzab hwab hnwazb
          (fun h => C.hB3_not_adj_L hzb hbc hcb h.symm)
    cases hc1 : col w₁ <;> cases hc2 : col w₂ <;> cases hca' : col za <;> cases hcb' : col zb
    all_goals first
      | exact (hne_ab (hca'.trans hcb'.symm)).elim
      | exact (hne_w (hc1.trans hc2.symm)).elim
      | exact hsplit hw₁ hw₂ (hc1.trans hca'.symm) (hc2.trans hcb'.symm)
      | exact hsplit hw₂ hw₁ (hc2.trans hca'.symm) (hc1.trans hcb'.symm)
  have hcol12 : col z₁ ≠ col z₂ := fun h => hn12 ((hcol b₁ hb₁ b₂ hb₂ h12 z₁ hz₁ z₂ hz₂).mpr h)
  have hcard_er : 2 ≤ ((C.L.erase b₁).erase b₂).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h12.symm, hb₂⟩), Finset.card_erase_of_mem hb₁]
    have := C.hL_card; omega
  obtain ⟨b₃, hb3er, b₄, hb4er, h34⟩ := Finset.one_lt_card.mp (by omega : 1 < ((C.L.erase b₁).erase b₂).card)
  have h32 : b₃ ≠ b₂ := (Finset.mem_erase.mp hb3er).1
  have h31 : b₃ ≠ b₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hb3er).2).1
  have hb₃ : b₃ ∈ C.L := (Finset.mem_erase.mp (Finset.mem_erase.mp hb3er).2).2
  have h42 : b₄ ≠ b₂ := (Finset.mem_erase.mp hb4er).1
  have h41 : b₄ ≠ b₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hb4er).2).1
  have hb₄ : b₄ ∈ C.L := (Finset.mem_erase.mp (Finset.mem_erase.mp hb4er).2).2
  obtain ⟨z₃, hz₃⟩ := hB3_ne b₃ hb₃
  obtain ⟨z₄, hz₄⟩ := hB3_ne b₄ hb₄
  have hpure3 : ∀ x₁ ∈ C.B3 b₃, ∀ x₂ ∈ C.B3 b₃, col x₁ = col x₂ :=
    hpure hb₁ hb₂ hb₃ h12 h31 h32 hz₁ hz₂ hcol12
  have hfinish : ∀ {bs bo zs zo : α}, bs ∈ C.L → bo ∈ C.L →
      b₃ ≠ bs → b₃ ≠ bo → bs ≠ bo → zs ∈ C.B3 bs → zo ∈ C.B3 bo →
      col zs = col z₃ → col zo ≠ col z₃ →
      ∃ bStar ∈ C.L, ∃ b_same ∈ C.L, ∃ b_opp ∈ C.L,
        bStar ≠ b_same ∧ bStar ≠ b_opp ∧ b_same ≠ b_opp ∧
        C.B2 bStar = ∅ ∧
        ∃ z_same ∈ C.B3 b_same, ∃ z_opp ∈ C.B3 b_opp, ¬C.G.Adj z_same z_opp ∧
        (∀ x ∈ C.B3 bStar, C.G.Adj x z_same ∧ ¬C.G.Adj x z_opp) ∧
        (∀ b ∈ C.L, b ≠ bStar → ∀ v ∈ C.B3 b, ∀ x₁ ∈ C.B3 bStar, ∀ x₂ ∈ C.B3 bStar,
          C.G.Adj v x₁ → C.G.Adj v x₂) := by
    intro bs bo zs zo hbs hbo h3s h3o hso hzs hzo hcs hco
    have hnso : ¬C.G.Adj zs zo := fun h =>
      hco (((hcol bs hbs bo hbo hso zs hzs zo hzo).mp h).symm.trans hcs)
    refine ⟨b₃, hb₃, bs, hbs, bo, hbo, h3s, h3o, hso,
      C.kill4_B2_empty_third hbs hbo hb₃ hso h3s.symm h3o.symm hzs hzo hnso,
      zs, hzs, zo, hzo, hnso, fun x hx => ?_, fun b hb hbb3 v hv x₁ hx₁ x₂ hx₂ hvx1 => ?_⟩
    · have hcx : col x = col z₃ := hpure3 x hx z₃ hz₃
      exact ⟨(hcol b₃ hb₃ bs hbs h3s x hx zs hzs).mpr (hcx.trans hcs.symm),
        fun h => hco (((hcol b₃ hb₃ bo hbo h3o x hx zo hzo).mp h).symm.trans hcx)⟩
    · have hc1 := (hcol b hb b₃ hb₃ hbb3 v hv x₁ hx₁).mp hvx1
      exact (hcol b hb b₃ hb₃ hbb3 v hv x₂ hx₂).mpr (hc1.trans (hpure3 x₁ hx₁ x₂ hx₂))
  refine ⟨hB3_ne, ?_⟩
  by_cases hc34 : col z₃ = col z₄
  · by_cases hc13 : col z₁ = col z₃
    · exact hfinish hb₄ hb₂ h34 h32 h42 hz₄ hz₂ hc34.symm (fun h => hcol12 (hc13.trans h.symm))
    · exact hfinish hb₄ hb₁ h34 h31 h41 hz₄ hz₁ hc34.symm hc13
  · by_cases hc13 : col z₁ = col z₃
    · exact hfinish hb₁ hb₄ h31 h34 h41.symm hz₁ hz₄ hc13 (Ne.symm hc34)
    · have hc23 : col z₂ = col z₃ := by
        cases h1 : col z₁ <;> cases h2 : col z₂ <;> cases h3 : col z₃
        all_goals first | rfl | exact (hcol12 (h1.trans h2.symm)).elim | exact (hc13 (h1.trans h3.symm)).elim
      exact hfinish hb₂ hb₄ h32 h34 h42.symm hz₂ hz₄ hc23 (Ne.symm hc34)

private lemma kill4_S1_isolated (C : C7Ctx α)
    (hno2L : ∀ v : α, v ∉ C.I → (C.M v ∩ C.L).card ≤ 1)
    (hB3_ne : ∀ b ∈ C.L, (C.B3 b).Nonempty)
    {bStar b_same b_opp z_same z_opp : α}
    (hbStar : bStar ∈ C.L) (hbs : b_same ∈ C.L) (hbo : b_opp ∈ C.L)
    (h1s : bStar ≠ b_same) (h1o : bStar ≠ b_opp) (hso : b_same ≠ b_opp)
    (hB2e : C.B2 bStar = ∅)
    (hzs : z_same ∈ C.B3 b_same) (hzo : z_opp ∈ C.B3 b_opp) (hnso : ¬C.G.Adj z_same z_opp) :
    ∀ u ∈ insert bStar (C.S1 bStar), ∀ v ∈ Finset.univ \ (C.B3 bStar ∪ insert bStar (C.S1 bStar)),
      ¬C.G.Adj u v := by
  intro u huK v hvHA huv
  have hv_out := (Finset.mem_sdiff.mp hvHA).2
  rcases Finset.mem_insert.mp huK with huS0 | huS
  · subst u
    have hvI : v ∉ C.I := fun h => C.hI_not_adj (C.hL_sub hbStar) h huv
    rcases C.classify_no2L hno2L hvI with hvSK | ⟨b, hbL, hvB3 | hvB2 | hvS1⟩
    · exact C.hSK_not_adj_L hvSK hbStar huv.symm
    · have hbb : b = bStar := by by_contra h; exact C.hB3_not_adj_L hvB3 hbStar (Ne.symm h) huv.symm
      exact hv_out (Finset.mem_union_left _ (hbb ▸ hvB3))
    · have hbb : b = bStar := by by_contra h; exact C.hB2_not_adj_L hbL hvB2 hbStar (Ne.symm h) huv.symm
      have hv2 : v ∈ C.B2 bStar := hbb ▸ hvB2
      rw [hB2e] at hv2; exact Finset.notMem_empty v hv2
    · have hbb : b = bStar := by by_contra h; exact C.hS1_not_adj_I hvS1 (C.hL_sub hbStar) (Ne.symm h) huv.symm
      exact hv_out (Finset.mem_union_right _ (Finset.mem_insert_of_mem (hbb ▸ hvS1)))
  · by_cases hvI : v ∈ C.I
    · exact C.hS1_not_adj_I huS hvI
        (fun h => hv_out (Finset.mem_union_right _ (by rw [h]; exact Finset.mem_insert_self bStar _))) huv
    · rcases C.classify_no2L hno2L hvI with hvSK | ⟨b, hbL, hvB3 | hvB2 | hvS1⟩
      · obtain ⟨a, haM⟩ := Finset.card_pos.mp (by have := C.hM_pos hvI; omega : 0 < (C.M v).card)
        have haK : a ∈ C.K := (C.mem_SK.mp hvSK).2 haM
        have hva : C.G.Adj v a := (mem_indepNbhd.mp haM).2
        have hkill_notz : ∀ {bi zi : α}, bi ∈ C.L → bStar ≠ bi → zi ∈ C.B3 bi → ¬C.G.Adj v zi → False :=
          fun hbi h1i hzi hnvz => no_P6 C.ht5 (C.hS1_adj huS).symm huv hva (C.hB3_adj_K hzi haK).symm (C.hB3_adj_b hzi)
            (fun h => C.hSK_not_adj_L hvSK hbStar h.symm) (C.hI_not_adj (C.hL_sub hbStar) (C.hKI haK))
            (fun h => C.hB3_not_adj_L hzi hbStar h1i h.symm) (C.hI_not_adj (C.hL_sub hbStar) (C.hL_sub hbi))
            (C.hS1_L_not_adj_K hbStar huS haK) (C.not_adj_S1_B3 hbStar hbi h1i huS hzi)
            (C.hS1_not_adj_I huS (C.hL_sub hbi) h1i.symm)
            hnvz (C.hSK_not_adj_L hvSK hbi) (C.hI_not_adj (C.hKI haK) (C.hL_sub hbi))
        by_cases hvzo : C.G.Adj v z_opp
        · by_cases hvzs : C.G.Adj v z_same
          · exact no_claw6 C.ht5 hvzs huv.symm hvzo (C.hS1_adj huS) (C.hB3_adj_b hzo)
              (C.not_adj_S1_B3 hbStar hbo h1o huS hzo)
              (fun h => C.not_adj_S1_B3 hbStar hbs h1s huS hzs h.symm) hnso
              (C.hSK_not_adj_L hvSK hbStar) (C.hB3_not_adj_L hzs hbStar h1s)
              (C.hB3_not_adj_L hzo hbStar h1o)
              (C.hSK_not_adj_L hvSK hbo) (C.hB3_not_adj_L hzs hbo hso.symm)
              (C.hS1_not_adj_I huS (C.hL_sub hbo) h1o.symm) (C.hI_not_adj (C.hL_sub hbStar) (C.hL_sub hbo))
          · exact hkill_notz hbs h1s hzs hvzs
        · exact hkill_notz hbo h1o hzo hvzo
      · exact C.not_adj_S1_B3 hbStar hbL (fun h => hv_out (Finset.mem_union_left _ (h.symm ▸ hvB3))) huS hvB3 huv
      · have hbb : b ≠ bStar := fun h => by have h2 : v ∈ C.B2 bStar := h ▸ hvB2; rw [hB2e] at h2; exact Finset.notMem_empty v h2
        obtain ⟨a, haK, hvM⟩ := C.hB2_pair hbL hvB2
        obtain ⟨a', ha'K, ha'a, _⟩ := C.hK_other haK
        have hkillB2 : ∀ {bi zi : α}, bi ∈ C.L → b ≠ bi → bStar ≠ bi → zi ∈ C.B3 bi → False :=
          fun hbi hbbi h1i hzi => no_broom6 C.ht5 (C.hS1_adj huS).symm huv
            (C.adj_B2_B3 hbL hbi hbbi hvB2 hzi) (C.hB3_adj_K hzi ha'K) (C.hB3_adj_b hzi)
            (fun h => C.hB2_not_adj_L hbL hvB2 hbStar hbb.symm h.symm)
            (fun h => C.hB3_not_adj_L hzi hbStar h1i h.symm)
            (C.hI_not_adj (C.hL_sub hbStar) (C.hKI ha'K)) (C.hI_not_adj (C.hL_sub hbStar) (C.hL_sub hbi))
            (C.not_adj_S1_B3 hbStar hbi h1i huS hzi) (C.hS1_L_not_adj_K hbStar huS ha'K)
            (C.hS1_not_adj_I huS (C.hL_sub hbi) h1i.symm)
            (C.hB2_not_adj_otherK hbL hvM ha'K ha'a) (C.hB2_not_adj_L hbL hvB2 hbi hbbi.symm)
            (C.hI_not_adj (C.hKI ha'K) (C.hL_sub hbi)) (fun h => C.hL_notK hbi (h ▸ ha'K))
        by_cases hbbs : b = b_same
        · exact hkillB2 hbo (by rw [hbbs]; exact hso) h1o hzo
        · exact hkillB2 hbs hbbs h1s hzs
      · have hbb : b ≠ bStar := fun h => hv_out (Finset.mem_union_right _ (Finset.mem_insert_of_mem (h ▸ hvS1)))
        obtain ⟨zb, hzb⟩ := hB3_ne b hbL
        obtain ⟨k₀, hk₀, k₁, hk₁, hk01, _⟩ := C.hK_pair
        have hunzb := C.not_adj_S1_B3 hbStar hbL hbb.symm huS hzb
        by_cases hvzb : C.G.Adj v zb
        · exact no_broom6 C.ht5 (C.hS1_adj huS).symm huv hvzb (C.hB3_adj_K hzb hk₀) (C.hB3_adj_K hzb hk₁)
            (fun h => C.hS1_not_adj_I hvS1 (C.hL_sub hbStar) hbb.symm h.symm)
            (fun h => C.hB3_not_adj_L hzb hbStar hbb.symm h.symm)
            (C.hI_not_adj (C.hL_sub hbStar) (C.hKI hk₀)) (C.hI_not_adj (C.hL_sub hbStar) (C.hKI hk₁))
            hunzb (C.hS1_L_not_adj_K hbStar huS hk₀) (C.hS1_L_not_adj_K hbStar huS hk₁)
            (C.hS1_L_not_adj_K hbL hvS1 hk₀) (C.hS1_L_not_adj_K hbL hvS1 hk₁)
            (C.hI_not_adj (C.hKI hk₀) (C.hKI hk₁)) hk01
        · exact no_broom6 C.ht5 huv (C.hS1_adj hvS1) (C.hB3_adj_b hzb).symm
            (C.hB3_adj_K hzb hk₀) (C.hB3_adj_K hzb hk₁)
            (C.hS1_not_adj_I huS (C.hL_sub hbL) hbb) hunzb
            (C.hS1_L_not_adj_K hbStar huS hk₀) (C.hS1_L_not_adj_K hbStar huS hk₁)
            hvzb (C.hS1_L_not_adj_K hbL hvS1 hk₀) (C.hS1_L_not_adj_K hbL hvS1 hk₁)
            (C.hI_not_adj (C.hL_sub hbL) (C.hKI hk₀)) (C.hI_not_adj (C.hL_sub hbL) (C.hKI hk₁))
            (C.hI_not_adj (C.hKI hk₀) (C.hKI hk₁)) hk01

/-- **Killswitch 4 (`case7_kill4_twoCluster`)**: Assuming `hno2L` and `hBhi_ne`, if some
`z₁ ∈ B3 b₁` and `z₂ ∈ B3 b₂` (`b₁ ≠ b₂`) are non-adjacent, then `G` has a Hamiltonian path. -/
private lemma case7_kill4_twoCluster (C : C7Ctx α)
    (hno2L : ∀ v : α, v ∉ C.I → (C.M v ∩ C.L).card ≤ 1)
    (hBhi_ne : ∀ b ∈ C.L, (C.Bhi b).Nonempty)
    {b₁ b₂ z₁ z₂ : α} (hb₁ : b₁ ∈ C.L) (hb₂ : b₂ ∈ C.L) (h12 : b₁ ≠ b₂)
    (hz₁ : z₁ ∈ C.B3 b₁) (hz₂ : z₂ ∈ C.B3 b₂) (hn12 : ¬C.G.Adj z₁ z₂) : HasHamiltonianPath C.G := by
  classical
  obtain ⟨hB3_ne, bStar, hbStar, b_same, hbs, b_opp, hbo, h1s, h1o, hso, hB2e,
      z_same, hzs, z_opp, hzo, hnso, hpure_adj, hpure_mod⟩ :=
    C.kill4_pick_pure_block hBhi_ne hb₁ hb₂ h12 hz₁ hz₂ hn12
  obtain ⟨k₀, hk₀, _, _, _, _⟩ := C.hK_pair
  let F : Finset α := C.B3 bStar
  let K_b : Finset α := insert bStar (C.S1 bStar)
  let H_A : Finset α := Finset.univ \ (F ∪ K_b)
  have hdisjFK : Disjoint F K_b := Finset.disjoint_left.mpr fun w hwF hwK => by
    rcases Finset.mem_insert.mp hwK with rfl | hwS
    · exact (C.mem_B3.mp hwF).1 (C.hL_sub hbStar)
    · have hc := C.hB3_card hbStar hwF; rw [(C.mem_S1.mp hwS).2, Finset.card_singleton] at hc; omega
  have hK_isol := C.kill4_S1_isolated hno2L hB3_ne hbStar hbs hbo h1s h1o hso hB2e hzs hzo hnso
  have hαF : ∀ J : Finset α, J ⊆ F → C.G.IsIndepSet (J : Set α) → J.card ≤ 2 :=
    alpha_le_two_of_no_indep3 fun x₁ hx1 x₂ hx2 x₃ hx3 h12' h13' h23' hn12' hn13' hn23' =>
      no_fork6 C.ht5 (C.hB3_adj_K hx1 hk₀).symm (C.hB3_adj_K hx2 hk₀).symm (C.hB3_adj_K hx3 hk₀).symm
        (C.hB3_adj_K hzo hk₀).symm (C.hB3_adj_b hzo) hn12' hn13' hn23'
        (hpure_adj x₁ hx1).2 (hpure_adj x₂ hx2).2 (hpure_adj x₃ hx3).2
        (C.hI_not_adj (C.hKI hk₀) (C.hL_sub hbo))
        (C.hB3_not_adj_L hx1 hbo h1o.symm) (C.hB3_not_adj_L hx2 hbo h1o.symm)
        (C.hB3_not_adj_L hx3 hbo h1o.symm) h12' h13' h23'
  have hjoin : ∀ u ∈ K_b, ∀ x ∈ F, C.G.Adj u x := fun u huK x hxF => by
    rcases Finset.mem_insert.mp huK with rfl | huS
    · exact (C.hB3_adj_b hxF).symm
    · by_contra hnux
      exact no_P6 C.ht5 (C.hS1_adj huS) (C.hB3_adj_b hxF).symm (C.hB3_adj_K hxF hk₀)
        (C.hB3_adj_K hzo hk₀).symm (C.hB3_adj_b hzo)
        hnux (C.hS1_L_not_adj_K hbStar huS hk₀) (C.not_adj_S1_B3 hbStar hbo h1o huS hzo)
        (C.hS1_not_adj_I huS (C.hL_sub hbo) h1o.symm)
        (C.hI_not_adj (C.hL_sub hbStar) (C.hKI hk₀)) (fun h => C.hB3_not_adj_L hzo hbStar h1o h.symm)
        (C.hI_not_adj (C.hL_sub hbStar) (C.hL_sub hbo))
        (hpure_adj x hxF).2 (C.hB3_not_adj_L hxF hbo h1o.symm) (C.hI_not_adj (C.hKI hk₀) (C.hL_sub hbo))
  have hF_mod : ∀ v ∈ H_A, ∀ x₁ ∈ F, C.G.Adj v x₁ → ∀ x₂ ∈ F, C.G.Adj v x₂ := by
    intro v hvHA x₁ hx₁ hvx₁ x₂ hx₂
    have hv_out := (Finset.mem_sdiff.mp hvHA).2
    by_cases hvI : v ∈ C.I
    · by_cases hvK : v ∈ C.K
      · exact (C.hB3_adj_K hx₂ hvK).symm
      · exact (C.hB3_not_adj_L hx₁ (Finset.mem_sdiff.mpr ⟨hvI, hvK⟩)
          (fun h => hv_out (Finset.mem_union_right _ (h ▸ Finset.mem_insert_self bStar _))) hvx₁.symm).elim
    · rcases C.classify_no2L hno2L hvI with hvSK | ⟨b, hbL, hvB3 | hvB2 | hvS1⟩
      · by_contra hnvx2
        obtain ⟨a, haM⟩ := Finset.card_pos.mp (by have := C.hM_pos hvI; omega : 0 < (C.M v).card)
        have haK : a ∈ C.K := (C.mem_SK.mp hvSK).2 haM
        have hva : C.G.Adj v a := (mem_indepNbhd.mp haM).2
        by_cases hvzo : C.G.Adj v z_opp
        · by_cases hvzs : C.G.Adj v z_same
          · exact no_claw6 C.ht5 (C.hB3_adj_b hzs) hvzs.symm (hpure_adj x₂ hx₂).1.symm hvzo (C.hB3_adj_b hx₂)
              hnvx2 (fun h => C.hSK_not_adj_L hvSK hbs h.symm)
              (fun h => C.hB3_not_adj_L hx₂ hbs h1s.symm h.symm)
              hnso (fun h => C.hB3_not_adj_L hzo hbs hso h.symm) (hpure_adj x₂ hx₂).2
              (C.hB3_not_adj_L hzs hbStar h1s) (C.hI_not_adj (C.hL_sub hbs) (C.hL_sub hbStar))
              (C.hSK_not_adj_L hvSK hbStar) (C.hB3_not_adj_L hzo hbStar h1o)
          · exact no_claw6 C.ht5 (C.hB3_adj_b hx₁) hvx₁.symm (hpure_adj x₁ hx₁).1 hvzo (C.hB3_adj_b hzs)
              hvzs (fun h => C.hSK_not_adj_L hvSK hbStar h.symm) (fun h => C.hB3_not_adj_L hzs hbStar h1s h.symm)
              (hpure_adj x₁ hx₁).2 (fun h => C.hB3_not_adj_L hzo hbStar h1o h.symm) hnso
              (C.hB3_not_adj_L hx₁ hbs h1s.symm) (C.hI_not_adj (C.hL_sub hbStar) (C.hL_sub hbs))
              (C.hSK_not_adj_L hvSK hbs) (C.hB3_not_adj_L hzo hbs hso)
        · exact no_claw6 C.ht5 hva.symm (C.hB3_adj_K hx₂ haK).symm (C.hB3_adj_K hzo haK).symm
            (C.hB3_adj_b hx₂) (C.hB3_adj_b hzo)
            (hpure_adj x₂ hx₂).2 hnvx2 hvzo
            (C.hI_not_adj (C.hKI haK) (C.hL_sub hbStar)) (C.hSK_not_adj_L hvSK hbStar)
            (C.hB3_not_adj_L hzo hbStar h1o)
            (C.hI_not_adj (C.hKI haK) (C.hL_sub hbo)) (C.hSK_not_adj_L hvSK hbo)
            (C.hB3_not_adj_L hx₂ hbo h1o.symm) (C.hI_not_adj (C.hL_sub hbStar) (C.hL_sub hbo))
      · exact hpure_mod b hbL (fun h => hv_out (Finset.mem_union_left _ (show v ∈ C.B3 bStar from h ▸ hvB3))) v hvB3 x₁ hx₁ x₂ hx₂ hvx₁
      · have hbb : b ≠ bStar := fun h => by have h2 : v ∈ C.B2 bStar := h ▸ hvB2; rw [hB2e] at h2; exact Finset.notMem_empty v h2
        exact C.adj_B2_B3 hbL hbStar hbb hvB2 hx₂
      · exact (C.not_adj_S1_B3 hbL hbStar
          (fun h => hv_out (Finset.mem_union_right _ (Finset.mem_insert_of_mem (h ▸ hvS1)))) hvS1 hx₁ hvx₁).elim
  have hmemHA_I : ∀ a ∈ C.I, a ≠ bStar → a ∈ H_A := fun a haI hab =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
      rcases Finset.mem_union.mp h with h1 | h2
      · exact (C.mem_B3.mp h1).1 haI
      · rcases Finset.mem_insert.mp h2 with h3 | h4
        · exact hab h3
        · exact (C.mem_S1.mp h4).1 haI⟩
  have hmemHA_B3 : ∀ {b z}, b ∈ C.L → b ≠ bStar → z ∈ C.B3 b → z ∈ H_A := fun hbL hbb hz =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
      rcases Finset.mem_union.mp h with h1 | h2
      · exact C.hB3_not_adj_L hz hbStar hbb.symm (C.hB3_adj_b h1)
      · rcases Finset.mem_insert.mp h2 with h3 | h4
        · exact (C.mem_B3.mp hz).1 (h3 ▸ C.hL_sub hbStar)
        · have hc := C.hB3_card hbL hz; rw [(C.mem_S1.mp h4).2, Finset.card_singleton] at hc; omega⟩
  have hk₀_HA : k₀ ∈ H_A := hmemHA_I k₀ (C.hKI hk₀) (fun h => C.hL_notK hbStar (h ▸ hk₀))
  have hbs_HA : b_same ∈ H_A := hmemHA_I b_same (C.hL_sub hbs) h1s.symm
  have hHA2 : 2 ≤ H_A.card := by
    have hsub : ({k₀, b_same} : Finset α) ⊆ H_A := fun w hw => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact hk₀_HA
      · exact hbs_HA
    have := Finset.card_le_card hsub
    rw [Finset.card_pair (fun h : k₀ = b_same => C.hL_notK hbs (h ▸ hk₀))] at this; exact this
  have hHA_conn : (C.G.induce (H_A : Set α)).Connected := by
    refine connected_induce_of_reach_I (I := C.I) hk₀_HA (fun a haI haHA => ?_) (fun v hvHA hvI => ?_)
    · by_cases haK : a ∈ C.K
      · have hzsHA := hmemHA_B3 hbs h1s.symm hzs
        exact (SimpleGraph.Adj.reachable (show (C.G.induce (H_A : Set α)).Adj ⟨a, haHA⟩ ⟨z_same, hzsHA⟩ from
          (C.hB3_adj_K hzs haK).symm)).trans
          (SimpleGraph.Adj.reachable (show (C.G.induce (H_A : Set α)).Adj ⟨z_same, hzsHA⟩ ⟨k₀, hk₀_HA⟩ from
            C.hB3_adj_K hzs hk₀))
      · have haL : a ∈ C.L := Finset.mem_sdiff.mpr ⟨haI, haK⟩
        have hab : a ≠ bStar := fun h => (Finset.mem_sdiff.mp haHA).2 (Finset.mem_union_right _ (h ▸ Finset.mem_insert_self bStar _))
        obtain ⟨za, hza⟩ := hB3_ne a haL
        have hzaHA := hmemHA_B3 haL hab hza
        exact (SimpleGraph.Adj.reachable (show (C.G.induce (H_A : Set α)).Adj ⟨a, haHA⟩ ⟨za, hzaHA⟩ from
          (C.hB3_adj_b hza).symm)).trans
          (SimpleGraph.Adj.reachable (show (C.G.induce (H_A : Set α)).Adj ⟨za, hzaHA⟩ ⟨k₀, hk₀_HA⟩ from
            C.hB3_adj_K hza hk₀))
    · obtain ⟨a, haM⟩ := Finset.card_pos.mp (by have := C.hM_pos hvI; omega : 0 < (C.M v).card)
      have haI := (mem_indepNbhd.mp haM).1; have hva := (mem_indepNbhd.mp haM).2
      have hab : a ≠ bStar := fun h => hK_isol bStar (Finset.mem_insert_self bStar _) v hvHA (h ▸ hva.symm)
      exact ⟨a, haI, hmemHA_I a haI hab, hva⟩
  exact case7_fan_kill C.G C.h3 C.hmin F K_b hdisjFK ⟨bStar, Finset.mem_insert_self bStar _⟩
    hαF (C.hS1_insert_clique (C.hL_sub hbStar)) hjoin hHA2 hHA_conn hK_isol hF_mod


/-! ### Section 8: 1-Cluster Structural Invariants -/

private lemma inv_B2_same_anchor (C : C7Ctx α)
    (hBhi_ne : ∀ b ∈ C.L, (C.Bhi b).Nonempty)
    {b₁ b₂ a₁ a₂ y₁ y₂ : α} (hb₁ : b₁ ∈ C.L) (hb₂ : b₂ ∈ C.L) (h12 : b₁ ≠ b₂)
    (ha₁ : a₁ ∈ C.K) (ha₂ : a₂ ∈ C.K)
    (hy₁ : y₁ ∈ C.B2 b₁) (hy₂ : y₂ ∈ C.B2 b₂)
    (hM1 : C.M y₁ = {a₁, b₁}) (hM2 : C.M y₂ = {a₂, b₂}) : a₁ = a₂ := by
  by_contra ha12
  have hclaw : ∀ {ba bb bc ya yb zc : α}, ba ∈ C.L → bb ∈ C.L → bc ∈ C.L →
      ba ≠ bb → bc ≠ ba → bc ≠ bb → ya ∈ C.B2 ba → yb ∈ C.B2 bb → ¬C.G.Adj ya yb →
      zc ∈ C.B3 bc → False := fun hba hbb hbc hab hca hcb hya hyb hnyab hzc =>
    no_claw6 C.ht5 (C.hB3_adj_b hzc) (C.adj_B2_B3 hba hbc hca.symm hya hzc).symm
      (C.adj_B2_B3 hbb hbc hcb.symm hyb hzc).symm (C.hB2_adj_b hya) (C.hB2_adj_b hyb)
      hnyab (fun h => C.hB2_not_adj_L hba hya hbc hca h.symm)
      (fun h => C.hB2_not_adj_L hbb hyb hbc hcb h.symm)
      (C.hB3_not_adj_L hzc hba hca.symm) (C.hI_not_adj (C.hL_sub hbc) (C.hL_sub hba))
      (C.hB2_not_adj_L hbb hyb hba hab)
      (C.hB3_not_adj_L hzc hbb hcb.symm) (C.hI_not_adj (C.hL_sub hbc) (C.hL_sub hbb))
      (C.hB2_not_adj_L hba hya hbb hab.symm) (C.hI_not_adj (C.hL_sub hba) (C.hL_sub hbb))
  have hny12 := C.not_adj_B2_B2_diffK ha₁ ha₂ ha12 hb₁ hb₂ h12 (C.mem_B2.mp hy₁).1 (C.mem_B2.mp hy₂).1 hM1 hM2
  by_cases hex : ∃ b₃ ∈ C.L3, b₃ ≠ b₁ ∧ b₃ ≠ b₂
  · obtain ⟨b₃, hb₃L3, h31, h32⟩ := hex
    obtain ⟨z₃, hz₃⟩ := (C.mem_L3.mp hb₃L3).2
    exact hclaw hb₁ hb₂ (C.hL3_sub hb₃L3) h12 h31 h32 hy₁ hy₂ hny12 hz₃
  · push Not at hex
    have hb₁L3 : b₁ ∈ C.L3 := by
      by_contra hnot
      have hsub : C.L3 ⊆ {b₂} := fun b hb => Finset.mem_singleton.mpr (hex b hb (fun h => hnot (h ▸ hb)))
      have := Finset.card_le_card hsub; rw [Finset.card_singleton] at this; have := C.hL3_card; omega
    have hb₂L3 : b₂ ∈ C.L3 := by
      by_contra hnot
      have hsub : C.L3 ⊆ {b₁} := fun b hb => Finset.mem_singleton.mpr (by
        by_contra h1; exact hnot (hex b hb h1 ▸ hb))
      have := Finset.card_le_card hsub; rw [Finset.card_singleton] at this; have := C.hL3_card; omega
    obtain ⟨z₁, hz₁⟩ := (C.mem_L3.mp hb₁L3).2
    obtain ⟨z₂, hz₂⟩ := (C.mem_L3.mp hb₂L3).2
    obtain ⟨b₃, hb3er⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h12.symm, hb₂⟩), Finset.card_erase_of_mem hb₁]
      have := C.hL_card; omega : 0 < ((C.L.erase b₁).erase b₂).card)
    have h32 : b₃ ≠ b₂ := (Finset.mem_erase.mp hb3er).1
    have h31 : b₃ ≠ b₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hb3er).2).1
    have hb₃ : b₃ ∈ C.L := (Finset.mem_erase.mp (Finset.mem_erase.mp hb3er).2).2
    obtain ⟨y₃, hy₃hi⟩ := hBhi_ne b₃ hb₃
    have hy₃ : y₃ ∈ C.B2 b₃ := by
      rcases Finset.mem_union.mp hy₃hi with h3 | h2
      · exact (h32 (hex b₃ (C.mem_L3.mpr ⟨hb₃, ⟨y₃, h3⟩⟩) h31)).elim
      · exact h2
    obtain ⟨a₃, ha₃K, hM3⟩ := C.hB2_pair hb₃ hy₃
    have hKeq : C.K = {a₁, a₂} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact ha₁
        · exact ha₂
      · rw [Finset.card_pair ha12, C.hK2]
    have ha3_12 : a₃ = a₁ ∨ a₃ = a₂ := by
      rw [hKeq, Finset.mem_insert, Finset.mem_singleton] at ha₃K; exact ha₃K
    rcases ha3_12 with ha31 | ha32
    · subst a₃
      have hny32 := C.not_adj_B2_B2_diffK ha₁ ha₂ ha12 hb₃ hb₂ h32 (C.mem_B2.mp hy₃).1 (C.mem_B2.mp hy₂).1 hM3 hM2
      exact hclaw hb₃ hb₂ hb₁ h32 h31.symm h12 hy₃ hy₂ hny32 hz₁
    · subst a₃
      have hny31 := C.not_adj_B2_B2_diffK ha₂ ha₁ (Ne.symm ha12) hb₃ hb₁ h31 (C.mem_B2.mp hy₃).1 (C.mem_B2.mp hy₁).1 hM3 hM1
      exact hclaw hb₃ hb₁ hb₂ h31 h32.symm h12.symm hy₃ hy₁ hny31 hz₂

private lemma inv_Bhi_complete_multipartite (C : C7Ctx α)
    (hBhi_ne : ∀ b ∈ C.L, (C.Bhi b).Nonempty)
    (h1cl : ∀ b₁ ∈ C.L, ∀ b₂ ∈ C.L, b₁ ≠ b₂ → ∀ z₁ ∈ C.B3 b₁, ∀ z₂ ∈ C.B3 b₂, C.G.Adj z₁ z₂)
    {b₁ b₂ w₁ w₂ : α} (hb₁ : b₁ ∈ C.L) (hb₂ : b₂ ∈ C.L) (h12 : b₁ ≠ b₂)
    (hw₁ : w₁ ∈ C.Bhi b₁) (hw₂ : w₂ ∈ C.Bhi b₂) : C.G.Adj w₁ w₂ := by
  rcases Finset.mem_union.mp hw₁ with h13 | h12'
  · rcases Finset.mem_union.mp hw₂ with h23 | h22
    · exact h1cl b₁ hb₁ b₂ hb₂ h12 w₁ h13 w₂ h23
    · exact (C.adj_B2_B3 hb₂ hb₁ h12.symm h22 h13).symm
  · rcases Finset.mem_union.mp hw₂ with h23 | h22
    · exact C.adj_B2_B3 hb₁ hb₂ h12 h12' h23
    · obtain ⟨a, haK, hM1⟩ := C.hB2_pair hb₁ h12'
      obtain ⟨a₂, ha₂K, hM2⟩ := C.hB2_pair hb₂ h22
      have haeq := C.inv_B2_same_anchor hBhi_ne hb₁ hb₂ h12 haK ha₂K h12' h22 hM1 hM2
      subst haeq
      obtain ⟨a', ha'K, ha'a, _⟩ := C.hK_other haK
      have hadj_via_B3 : ∀ {ba bb bc ya yb : α}, ba ∈ C.L → bb ∈ C.L → bc ∈ C.L3 →
          ba ≠ bb → bc ≠ ba → bc ≠ bb → ya ∈ C.B2 ba → yb ∈ C.B2 bb →
          C.M ya = {a, ba} → C.M yb = {a, bb} → C.G.Adj ya yb := by
        intro ba bb bc ya yb hba hbb hbc hab hca hcb hya hyb hMa hMb
        by_contra hny
        obtain ⟨zc, hzc⟩ := (C.mem_L3.mp hbc).2
        have hbcL := C.hL3_sub hbc
        exact no_claw6 C.ht5 (C.hB3_adj_K hzc ha'K) (C.adj_B2_B3 hba hbcL hca.symm hya hzc).symm
          (C.adj_B2_B3 hbb hbcL hcb.symm hyb hzc).symm (C.hB2_adj_b hya) (C.hB2_adj_b hyb)
          hny (fun h => C.hB2_not_adj_otherK hba hMa ha'K ha'a h.symm)
          (fun h => C.hB2_not_adj_otherK hbb hMb ha'K ha'a h.symm)
          (C.hB3_not_adj_L hzc hba hca.symm) (C.hI_not_adj (C.hKI ha'K) (C.hL_sub hba))
          (C.hB2_not_adj_L hbb hyb hba hab)
          (C.hB3_not_adj_L hzc hbb hcb.symm) (C.hI_not_adj (C.hKI ha'K) (C.hL_sub hbb))
          (C.hB2_not_adj_L hba hya hbb hab.symm) (C.hI_not_adj (C.hL_sub hba) (C.hL_sub hbb))
      by_cases hex : ∃ b₃ ∈ C.L3, b₃ ≠ b₁ ∧ b₃ ≠ b₂
      · obtain ⟨b₃, hb₃, h31, h32⟩ := hex
        exact hadj_via_B3 hb₁ hb₂ hb₃ h12 h31 h32 h12' h22 hM1 hM2
      · push Not at hex
        have hb₁L3 : b₁ ∈ C.L3 := by
          by_contra hnot
          have hsub : C.L3 ⊆ {b₂} := fun b hb => Finset.mem_singleton.mpr (hex b hb (fun h => hnot (h ▸ hb)))
          have := Finset.card_le_card hsub; rw [Finset.card_singleton] at this; have := C.hL3_card; omega
        have hb₂L3 : b₂ ∈ C.L3 := by
          by_contra hnot
          have hsub : C.L3 ⊆ {b₁} := fun b hb => Finset.mem_singleton.mpr (by
            by_contra h1; exact hnot (hex b hb h1 ▸ hb))
          have := Finset.card_le_card hsub; rw [Finset.card_singleton] at this; have := C.hL3_card; omega
        obtain ⟨b₃, hb3er⟩ := Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h12.symm, hb₂⟩), Finset.card_erase_of_mem hb₁]
          have := C.hL_card; omega : 0 < ((C.L.erase b₁).erase b₂).card)
        have h32 : b₃ ≠ b₂ := (Finset.mem_erase.mp hb3er).1
        have h31 : b₃ ≠ b₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hb3er).2).1
        have hb₃ : b₃ ∈ C.L := (Finset.mem_erase.mp (Finset.mem_erase.mp hb3er).2).2
        obtain ⟨y₃, hy₃hi⟩ := hBhi_ne b₃ hb₃
        have hy₃ : y₃ ∈ C.B2 b₃ := by
          rcases Finset.mem_union.mp hy₃hi with h3 | h2
          · exact (h32 (hex b₃ (C.mem_L3.mpr ⟨hb₃, ⟨y₃, h3⟩⟩) h31)).elim
          · exact h2
        obtain ⟨a₃, ha₃K, hM3⟩ := C.hB2_pair hb₃ hy₃
        have ha3eq := C.inv_B2_same_anchor hBhi_ne hb₁ hb₃ h31.symm haK ha₃K h12' hy₃ hM1 hM3
        have hM3' : C.M y₃ = {a, b₃} := ha3eq.symm ▸ hM3
        have h13 := hadj_via_B3 hb₁ hb₃ hb₂L3 h31.symm h12.symm h32.symm h12' hy₃ hM1 hM3'
        have h23 := hadj_via_B3 hb₂ hb₃ hb₁L3 h32.symm h12 h31.symm h22 hy₃ hM2 hM3'
        by_contra hny
        exact no_claw6 C.ht5 (C.hB2_adj_b hy₃) h13.symm h23.symm (C.hB2_adj_b h12') (C.hB2_adj_b h22)
          hny (fun h => C.hB2_not_adj_L hb₁ h12' hb₃ h31 h.symm)
          (fun h => C.hB2_not_adj_L hb₂ h22 hb₃ h32 h.symm)
          (C.hB2_not_adj_L hb₃ hy₃ hb₁ h31.symm) (C.hI_not_adj (C.hL_sub hb₃) (C.hL_sub hb₁))
          (C.hB2_not_adj_L hb₂ h22 hb₁ h12)
          (C.hB2_not_adj_L hb₃ hy₃ hb₂ h32.symm) (C.hI_not_adj (C.hL_sub hb₃) (C.hL_sub hb₂))
          (C.hB2_not_adj_L hb₁ h12' hb₂ h12.symm) (C.hI_not_adj (C.hL_sub hb₁) (C.hL_sub hb₂))

private lemma inv_S1_not_Bhi_other (C : C7Ctx α)
    (hBhi_ne : ∀ b ∈ C.L, (C.Bhi b).Nonempty)
    (h1cl : ∀ b₁ ∈ C.L, ∀ b₂ ∈ C.L, b₁ ≠ b₂ → ∀ z₁ ∈ C.B3 b₁, ∀ z₂ ∈ C.B3 b₂, C.G.Adj z₁ z₂)
    {bStar b₁ u w : α} (hbStar : bStar ∈ C.L) (hb₁ : b₁ ∈ C.L) (h1s : b₁ ≠ bStar)
    (hu : u ∈ C.S1 bStar) (hw : w ∈ C.Bhi b₁) : ¬C.G.Adj u w := by
  rcases Finset.mem_union.mp hw with hw3 | hw2
  · exact C.not_adj_S1_B3 hbStar hb₁ h1s.symm hu hw3
  · intro huw
    by_cases hex : ∃ b₃ ∈ C.L3, b₃ ≠ bStar ∧ b₃ ≠ b₁
    · obtain ⟨b₃, hb₃L3, h3s, h31⟩ := hex
      have hb₃ := C.hL3_sub hb₃L3
      obtain ⟨z₃, hz₃⟩ := (C.mem_L3.mp hb₃L3).2
      exact no_claw6 C.ht5 (C.hB2_adj_b hw2) huw.symm (C.adj_B2_B3 hb₁ hb₃ h31.symm hw2 hz₃)
        (C.hS1_adj hu) (C.hB3_adj_b hz₃)
        (C.not_adj_S1_B3 hbStar hb₃ h3s.symm hu hz₃)
        (fun h => C.hS1_not_adj_I hu (C.hL_sub hb₁) h1s h.symm)
        (fun h => C.hB3_not_adj_L hz₃ hb₁ h31.symm h.symm)
        (C.hB2_not_adj_L hb₁ hw2 hbStar h1s.symm) (C.hI_not_adj (C.hL_sub hb₁) (C.hL_sub hbStar))
        (C.hB3_not_adj_L hz₃ hbStar h3s.symm)
        (C.hB2_not_adj_L hb₁ hw2 hb₃ h31) (C.hI_not_adj (C.hL_sub hb₁) (C.hL_sub hb₃))
        (C.hS1_not_adj_I hu (C.hL_sub hb₃) h3s) (C.hI_not_adj (C.hL_sub hbStar) (C.hL_sub hb₃))
    · push Not at hex
      have hb₁L3 : b₁ ∈ C.L3 := by
        by_contra hnot
        have hsub : C.L3 ⊆ {bStar} := fun b hb => Finset.mem_singleton.mpr (by
          by_contra hs; exact hnot (hex b hb hs ▸ hb))
        have := Finset.card_le_card hsub; rw [Finset.card_singleton] at this; have := C.hL3_card; omega
      obtain ⟨z₁, hz₁⟩ := (C.mem_L3.mp hb₁L3).2
      obtain ⟨b₃, hb3er⟩ := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h1s, hb₁⟩), Finset.card_erase_of_mem hbStar]
        have := C.hL_card; omega : 0 < ((C.L.erase bStar).erase b₁).card)
      have h31 : b₃ ≠ b₁ := (Finset.mem_erase.mp hb3er).1
      have h3s : b₃ ≠ bStar := (Finset.mem_erase.mp (Finset.mem_erase.mp hb3er).2).1
      have hb₃ : b₃ ∈ C.L := (Finset.mem_erase.mp (Finset.mem_erase.mp hb3er).2).2
      obtain ⟨y₃, hy₃hi⟩ := hBhi_ne b₃ hb₃
      have hy₃ : y₃ ∈ C.B2 b₃ := by
        rcases Finset.mem_union.mp hy₃hi with h3 | h2
        · exact (h31 (hex b₃ (C.mem_L3.mpr ⟨hb₃, ⟨y₃, h3⟩⟩) h3s)).elim
        · exact h2
      obtain ⟨a₃, ha₃K, hM3⟩ := C.hB2_pair hb₃ hy₃
      obtain ⟨a₃', ha₃'K, ha₃'a, _⟩ := C.hK_other ha₃K
      by_cases huy3 : C.G.Adj u y₃
      · exact no_broom6 C.ht5 (C.hS1_adj hu).symm huy3 (C.adj_B2_B3 hb₃ hb₁ h31 hy₃ hz₁)
          (C.hB3_adj_K hz₁ ha₃'K) (C.hB3_adj_b hz₁)
          (fun h => C.hB2_not_adj_L hb₃ hy₃ hbStar h3s.symm h.symm)
          (fun h => C.hB3_not_adj_L hz₁ hbStar h1s.symm h.symm)
          (C.hI_not_adj (C.hL_sub hbStar) (C.hKI ha₃'K))
          (C.hI_not_adj (C.hL_sub hbStar) (C.hL_sub hb₁))
          (C.not_adj_S1_B3 hbStar hb₁ h1s.symm hu hz₁)
          (C.hS1_L_not_adj_K hbStar hu ha₃'K) (C.hS1_not_adj_I hu (C.hL_sub hb₁) h1s)
          (C.hB2_not_adj_otherK hb₃ hM3 ha₃'K ha₃'a) (C.hB2_not_adj_L hb₃ hy₃ hb₁ h31.symm)
          (C.hI_not_adj (C.hKI ha₃'K) (C.hL_sub hb₁)) (fun h => C.hL_notK hb₁ (h ▸ ha₃'K))
      · have hwy3 := C.inv_Bhi_complete_multipartite hBhi_ne h1cl hb₁ hb₃ h31.symm hw hy₃hi
        exact no_claw6 C.ht5 (C.hB2_adj_b hw2) huw.symm hwy3 (C.hS1_adj hu) (C.hB2_adj_b hy₃)
          huy3 (fun h => C.hS1_not_adj_I hu (C.hL_sub hb₁) h1s h.symm)
          (fun h => C.hB2_not_adj_L hb₃ hy₃ hb₁ h31.symm h.symm)
          (C.hB2_not_adj_L hb₁ hw2 hbStar h1s.symm) (C.hI_not_adj (C.hL_sub hb₁) (C.hL_sub hbStar))
          (C.hB2_not_adj_L hb₃ hy₃ hbStar h3s.symm)
          (C.hB2_not_adj_L hb₁ hw2 hb₃ h31) (C.hI_not_adj (C.hL_sub hb₁) (C.hL_sub hb₃))
          (C.hS1_not_adj_I hu (C.hL_sub hb₃) h3s) (C.hI_not_adj (C.hL_sub hbStar) (C.hL_sub hb₃))

private lemma inv_S1_not_S1_or_S1K (C : C7Ctx α)
    (hBhi_ne : ∀ b ∈ C.L, (C.Bhi b).Nonempty)
    (h1cl : ∀ b₁ ∈ C.L, ∀ b₂ ∈ C.L, b₁ ≠ b₂ → ∀ z₁ ∈ C.B3 b₁, ∀ z₂ ∈ C.B3 b₂, C.G.Adj z₁ z₂)
    {bStar u : α} (hbStar : bStar ∈ C.L) (hu : u ∈ C.S1 bStar) :
    (∀ b₁ ∈ C.L, b₁ ≠ bStar → ∀ v ∈ C.S1 b₁, ¬C.G.Adj u v) ∧
    (∀ a ∈ C.K, ∀ q ∈ C.S1 a, ¬C.G.Adj u q) := by
  constructor
  · intro b₁ hb₁ h1s v hv huv
    obtain ⟨b₃, hb3er⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h1s, hb₁⟩), Finset.card_erase_of_mem hbStar]
      have := C.hL_card; omega : 0 < ((C.L.erase bStar).erase b₁).card)
    have h31 : b₃ ≠ b₁ := (Finset.mem_erase.mp hb3er).1
    have h3s : b₃ ≠ bStar := (Finset.mem_erase.mp (Finset.mem_erase.mp hb3er).2).1
    have hb₃ : b₃ ∈ C.L := (Finset.mem_erase.mp (Finset.mem_erase.mp hb3er).2).2
    obtain ⟨w₁, hw₁⟩ := hBhi_ne b₁ hb₁
    obtain ⟨w₃, hw₃⟩ := hBhi_ne b₃ hb₃
    have hw13 := C.inv_Bhi_complete_multipartite hBhi_ne h1cl hb₁ hb₃ h31.symm hw₁ hw₃
    have hunw1 := C.inv_S1_not_Bhi_other hBhi_ne h1cl hbStar hb₁ h1s hu hw₁
    have hunw3 := C.inv_S1_not_Bhi_other hBhi_ne h1cl hbStar hb₃ h3s hu hw₃
    have hvnw3 := C.inv_S1_not_Bhi_other hBhi_ne h1cl hb₁ hb₃ h31 hv hw₃
    by_cases hvw1 : C.G.Adj v w₁
    · exact no_P6 C.ht5 (C.hS1_adj hu).symm huv hvw1 hw13 (C.hBhi_adj_b hw₃)
        (fun h => C.hS1_not_adj_I hv (C.hL_sub hbStar) h1s.symm h.symm)
        (fun h => C.hBhi_not_adj_L hb₁ hw₁ hbStar h1s.symm h.symm)
        (fun h => C.hBhi_not_adj_L hb₃ hw₃ hbStar h3s.symm h.symm)
        (C.hI_not_adj (C.hL_sub hbStar) (C.hL_sub hb₃))
        hunw1 hunw3 (C.hS1_not_adj_I hu (C.hL_sub hb₃) h3s)
        hvnw3 (C.hS1_not_adj_I hv (C.hL_sub hb₃) h31) (C.hBhi_not_adj_L hb₁ hw₁ hb₃ h31)
    · exact no_P6 C.ht5 huv (C.hS1_adj hv) (C.hBhi_adj_b hw₁).symm hw13 (C.hBhi_adj_b hw₃)
        (C.hS1_not_adj_I hu (C.hL_sub hb₁) h1s) hunw1 hunw3 (C.hS1_not_adj_I hu (C.hL_sub hb₃) h3s)
        hvw1 hvnw3 (C.hS1_not_adj_I hv (C.hL_sub hb₃) h31)
        (fun h => C.hBhi_not_adj_L hb₃ hw₃ hb₁ h31.symm h.symm)
        (C.hI_not_adj (C.hL_sub hb₁) (C.hL_sub hb₃)) (C.hBhi_not_adj_L hb₁ hw₁ hb₃ h31)
  · intro a haK q hq huq
    obtain ⟨a', ha'K, ha'a, _⟩ := C.hK_other haK
    obtain ⟨b₁, hb₁L3, h1s⟩ := C.hL3_other bStar
    have hb₁ := C.hL3_sub hb₁L3
    obtain ⟨z₁, hz₁⟩ := (C.mem_L3.mp hb₁L3).2
    have hunz1 := C.not_adj_S1_B3 hbStar hb₁ h1s.symm hu hz₁
    have hqSK : q ∈ C.SK := C.mem_SK.mpr ⟨(C.mem_S1.mp hq).1, (C.mem_S1.mp hq).2.symm ▸ Finset.singleton_subset_iff.mpr haK⟩
    have ha'b1 : a' ≠ b₁ := fun h => C.hL_notK hb₁ (h ▸ ha'K)
    by_cases hqz1 : C.G.Adj q z₁
    · exact no_broom6 C.ht5 (C.hS1_adj hu).symm huq hqz1 (C.hB3_adj_K hz₁ ha'K) (C.hB3_adj_b hz₁)
        (fun h => C.hSK_not_adj_L hqSK hbStar h.symm)
        (fun h => C.hB3_not_adj_L hz₁ hbStar h1s.symm h.symm)
        (C.hI_not_adj (C.hL_sub hbStar) (C.hKI ha'K)) (C.hI_not_adj (C.hL_sub hbStar) (C.hL_sub hb₁))
        hunz1 (C.hS1_L_not_adj_K hbStar hu ha'K) (C.hS1_not_adj_I hu (C.hL_sub hb₁) h1s)
        (C.hS1_not_adj_I hq (C.hKI ha'K) ha'a) (C.hSK_not_adj_L hqSK hb₁)
        (C.hI_not_adj (C.hKI ha'K) (C.hL_sub hb₁)) ha'b1
    · exact no_broom6 C.ht5 huq (C.hS1_adj hq) (C.hB3_adj_K hz₁ haK).symm
        (C.hB3_adj_K hz₁ ha'K) (C.hB3_adj_b hz₁)
        (C.hS1_L_not_adj_K hbStar hu haK) hunz1 (C.hS1_L_not_adj_K hbStar hu ha'K)
        (C.hS1_not_adj_I hu (C.hL_sub hb₁) h1s)
        hqz1 (C.hS1_not_adj_I hq (C.hKI ha'K) ha'a) (C.hSK_not_adj_L hqSK hb₁)
        (C.hI_not_adj (C.hKI haK) (C.hKI ha'K)) (C.hI_not_adj (C.hKI haK) (C.hL_sub hb₁))
        (C.hI_not_adj (C.hKI ha'K) (C.hL_sub hb₁)) ha'b1


/-! ### Section 9: Killswitches 5 & 6 — `S₁(b*) ~ S₂(K)` and `S₁(b*) ≁ B₃(b*)` -/

private lemma kill5_q_adj_Bhi (C : C7Ctx α)
    (hBhi_ne : ∀ b ∈ C.L, (C.Bhi b).Nonempty)
    (h1cl : ∀ b₁ ∈ C.L, ∀ b₂ ∈ C.L, b₁ ≠ b₂ → ∀ z₁ ∈ C.B3 b₁, ∀ z₂ ∈ C.B3 b₂, C.G.Adj z₁ z₂)
    {bStar u q : α} (hbStar : bStar ∈ C.L) (hu : u ∈ C.S1 bStar) (hq : q ∈ C.S2K) (huq : C.G.Adj u q)
    {b w : α} (hb : b ∈ C.L) (hbb : b ≠ bStar) (hw : w ∈ C.Bhi b) : C.G.Adj q w := by
  by_contra hnqw
  have hqSK := C.hS2K_sub_SK hq
  obtain ⟨a, haK, hwa⟩ := C.hBhi_adj_some_K hw
  exact no_P6 C.ht5 (C.hS1_adj hu).symm huq (C.hS2K_adj_K hq haK) hwa.symm (C.hBhi_adj_b hw)
    (fun h => C.hSK_not_adj_L hqSK hbStar h.symm) (C.hI_not_adj (C.hL_sub hbStar) (C.hKI haK))
    (fun h => C.hBhi_not_adj_L hb hw hbStar hbb.symm h.symm) (C.hI_not_adj (C.hL_sub hbStar) (C.hL_sub hb))
    (C.hS1_L_not_adj_K hbStar hu haK) (C.inv_S1_not_Bhi_other hBhi_ne h1cl hbStar hb hbb hu hw)
    (C.hS1_not_adj_I hu (C.hL_sub hb) hbb)
    hnqw (C.hSK_not_adj_L hqSK hb) (C.hI_not_adj (C.hKI haK) (C.hL_sub hb))

private lemma kill5_B2_empty (C : C7Ctx α)
    (hBhi_ne : ∀ b ∈ C.L, (C.Bhi b).Nonempty)
    (h1cl : ∀ b₁ ∈ C.L, ∀ b₂ ∈ C.L, b₁ ≠ b₂ → ∀ z₁ ∈ C.B3 b₁, ∀ z₂ ∈ C.B3 b₂, C.G.Adj z₁ z₂)
    {bStar u q : α} (hbStar : bStar ∈ C.L) (hu : u ∈ C.S1 bStar) (hq : q ∈ C.S2K) (huq : C.G.Adj u q)
    {b : α} (hb : b ∈ C.L) (hbb : b ≠ bStar) : C.B2 b = ∅ := by
  ext y
  simp only [Finset.notMem_empty, iff_false]
  intro hy
  have hqSK := C.hS2K_sub_SK hq
  obtain ⟨a, haK, hyM⟩ := C.hB2_pair hb hy
  obtain ⟨a', ha'K, ha'a, _⟩ := C.hK_other haK
  have hqy := C.kill5_q_adj_Bhi hBhi_ne h1cl hbStar hu hq huq hb hbb (Finset.mem_union_right _ hy)
  exact no_claw6 C.ht5 (C.hS2K_adj_K hq ha'K) huq.symm hqy (C.hS1_adj hu) (C.hB2_adj_b hy)
    (C.inv_S1_not_Bhi_other hBhi_ne h1cl hbStar hb hbb hu (Finset.mem_union_right _ hy))
    (fun h => C.hS1_L_not_adj_K hbStar hu ha'K h.symm)
    (fun h => C.hB2_not_adj_otherK hb hyM ha'K ha'a h.symm)
    (C.hSK_not_adj_L hqSK hbStar) (C.hI_not_adj (C.hKI ha'K) (C.hL_sub hbStar))
    (C.hB2_not_adj_L hb hy hbStar hbb.symm)
    (C.hSK_not_adj_L hqSK hb) (C.hI_not_adj (C.hKI ha'K) (C.hL_sub hb))
    (C.hS1_not_adj_I hu (C.hL_sub hb) hbb) (C.hI_not_adj (C.hL_sub hbStar) (C.hL_sub hb))

private lemma kill5_S1_isolated (C : C7Ctx α)
    (hno2L : ∀ v : α, v ∉ C.I → (C.M v ∩ C.L).card ≤ 1)
    (hBhi_ne : ∀ b ∈ C.L, (C.Bhi b).Nonempty)
    (h1cl : ∀ b₁ ∈ C.L, ∀ b₂ ∈ C.L, b₁ ≠ b₂ → ∀ z₁ ∈ C.B3 b₁, ∀ z₂ ∈ C.B3 b₂, C.G.Adj z₁ z₂)
    {bStar u q b₁ : α} (hbStar : bStar ∈ C.L) (hu : u ∈ C.S1 bStar) (hq : q ∈ C.S2K) (huq : C.G.Adj u q)
    (hb₁ : b₁ ∈ C.L) (h1s : b₁ ≠ bStar) :
    ∀ u' ∈ insert b₁ (C.S1 b₁), ∀ v ∈ Finset.univ \ (C.B3 b₁ ∪ insert b₁ (C.S1 b₁)),
      ¬C.G.Adj u' v := by
  obtain ⟨b₃, hb3er⟩ := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h1s, hb₁⟩), Finset.card_erase_of_mem hbStar]
    have := C.hL_card; omega : 0 < ((C.L.erase bStar).erase b₁).card)
  have h31 : b₃ ≠ b₁ := (Finset.mem_erase.mp hb3er).1
  have h3s : b₃ ≠ bStar := (Finset.mem_erase.mp (Finset.mem_erase.mp hb3er).2).1
  have hb₃ : b₃ ∈ C.L := (Finset.mem_erase.mp (Finset.mem_erase.mp hb3er).2).2
  obtain ⟨w', hw'⟩ := hBhi_ne b₃ hb₃
  have hqSK := C.hS2K_sub_SK hq
  have hB2_b1 : C.B2 b₁ = ∅ := C.kill5_B2_empty hBhi_ne h1cl hbStar hu hq huq hb₁ h1s
  intro u' hu'K v hvHA hu'v
  have hv_out := (Finset.mem_sdiff.mp hvHA).2
  rcases Finset.mem_insert.mp hu'K with hu'1 | hu'S
  · subst u'
    have hvI : v ∉ C.I := fun h => C.hI_not_adj (C.hL_sub hb₁) h hu'v
    rcases C.classify_no2L hno2L hvI with hvSK | ⟨b, hbL, hvB3 | hvB2 | hvS1⟩
    · exact C.hSK_not_adj_L hvSK hb₁ hu'v.symm
    · have hbb : b = b₁ := by by_contra h; exact C.hB3_not_adj_L hvB3 hb₁ (Ne.symm h) hu'v.symm
      exact hv_out (Finset.mem_union_left _ (hbb ▸ hvB3))
    · have hbb : b = b₁ := by by_contra h; exact C.hB2_not_adj_L hbL hvB2 hb₁ (Ne.symm h) hu'v.symm
      have hv2 : v ∈ C.B2 b₁ := hbb ▸ hvB2
      rw [hB2_b1] at hv2; exact Finset.notMem_empty v hv2
    · have hbb : b = b₁ := by by_contra h; exact C.hS1_not_adj_I hvS1 (C.hL_sub hb₁) (Ne.symm h) hu'v.symm
      exact hv_out (Finset.mem_union_right _ (Finset.mem_insert_of_mem (hbb ▸ hvS1)))
  · by_cases hvI : v ∈ C.I
    · exact C.hS1_not_adj_I hu'S hvI
        (fun h => hv_out (Finset.mem_union_right _ (by rw [h]; exact Finset.mem_insert_self b₁ _))) hu'v
    · rcases C.classify_no2L hno2L hvI with hvSK | ⟨b, hbL, hvB3 | hvB2 | hvS1⟩
      · rcases C.classify_SK hvSK with hv2 | ⟨a, haK, hv1⟩
        · have huu' := (C.inv_S1_not_S1_or_S1K hBhi_ne h1cl hbStar hu).1 b₁ hb₁ h1s u' hu'S
          have hunw' := C.inv_S1_not_Bhi_other hBhi_ne h1cl hbStar hb₃ h3s hu hw'
          have hu'nw' := C.inv_S1_not_Bhi_other hBhi_ne h1cl hb₁ hb₃ h31 hu'S hw'
          have hnot_both : ∀ q' ∈ C.S2K, C.G.Adj u q' → ¬C.G.Adj u' q' := fun q' hq' huq' hu'q' =>
            no_claw6 C.ht5 (C.kill5_q_adj_Bhi hBhi_ne h1cl hbStar hu hq' huq' hb₃ h3s hw')
              huq'.symm hu'q'.symm (C.hS1_adj hu) (C.hS1_adj hu'S)
              huu' (fun h => hunw' h.symm) (fun h => hu'nw' h.symm)
              (C.hSK_not_adj_L (C.hS2K_sub_SK hq') hbStar) (C.hBhi_not_adj_L hb₃ hw' hbStar h3s.symm)
              (C.hS1_not_adj_I hu'S (C.hL_sub hbStar) h1s.symm)
              (C.hSK_not_adj_L (C.hS2K_sub_SK hq') hb₁) (C.hBhi_not_adj_L hb₃ hw' hb₁ h31.symm)
              (C.hS1_not_adj_I hu (C.hL_sub hb₁) h1s) (C.hI_not_adj (C.hL_sub hbStar) (C.hL_sub hb₁))
          have hnuv : ¬C.G.Adj u v := fun huv => hnot_both v hv2 huv hu'v
          have hnu'q : ¬C.G.Adj u' q := hnot_both q hq huq
          have hqw' := C.kill5_q_adj_Bhi hBhi_ne h1cl hbStar hu hq huq hb₃ h3s hw'
          have hvw' := C.kill5_q_adj_Bhi hBhi_ne h1cl hb₁ hu'S hv2 hu'v hb₃ h31 hw'
          by_cases hqv : C.G.Adj q v
          · exact no_P6 C.ht5 (C.hS1_adj hu).symm huq hqv hu'v.symm (C.hS1_adj hu'S)
              (fun h => C.hSK_not_adj_L hqSK hbStar h.symm) (fun h => C.hSK_not_adj_L hvSK hbStar h.symm)
              (fun h => C.hS1_not_adj_I hu'S (C.hL_sub hbStar) h1s.symm h.symm)
              (C.hI_not_adj (C.hL_sub hbStar) (C.hL_sub hb₁))
              hnuv huu' (C.hS1_not_adj_I hu (C.hL_sub hb₁) h1s)
              (fun h => hnu'q h.symm) (C.hSK_not_adj_L hqSK hb₁) (C.hSK_not_adj_L hvSK hb₁)
          · exact no_P6 C.ht5 (C.hS1_adj hu).symm huq hqw' hvw'.symm hu'v.symm
              (fun h => C.hSK_not_adj_L hqSK hbStar h.symm)
              (fun h => C.hBhi_not_adj_L hb₃ hw' hbStar h3s.symm h.symm)
              (fun h => C.hSK_not_adj_L hvSK hbStar h.symm)
              (fun h => C.hS1_not_adj_I hu'S (C.hL_sub hbStar) h1s.symm h.symm)
              hunw' hnuv huu' hqv (fun h => hnu'q h.symm) (fun h => hu'nw' h.symm)
        · exact (C.inv_S1_not_S1_or_S1K hBhi_ne h1cl hb₁ hu'S).2 a haK v hv1 hu'v
      · exact C.not_adj_S1_B3 hb₁ hbL (fun h => hv_out (Finset.mem_union_left _ (h.symm ▸ hvB3))) hu'S hvB3 hu'v
      · have hbb : b ≠ b₁ := fun h => by have hv2 : v ∈ C.B2 b₁ := h ▸ hvB2; rw [hB2_b1] at hv2; exact Finset.notMem_empty v hv2
        exact C.inv_S1_not_Bhi_other hBhi_ne h1cl hb₁ hbL hbb hu'S (Finset.mem_union_right _ hvB2) hu'v
      · exact (C.inv_S1_not_S1_or_S1K hBhi_ne h1cl hb₁ hu'S).1 b hbL
          (fun h => hv_out (Finset.mem_union_right _ (Finset.mem_insert_of_mem (h ▸ hvS1)))) v hvS1 hu'v

/-- **Killswitch 5 (`case7_kill5_s1_adj_s2K`)**: Under 1-Cluster + `hno2L` + `hBhi_ne`,
if some `u ∈ S1 bStar` (`bStar ∈ L`) sees some `q ∈ S2K`, then `G` has a Hamiltonian path. -/
private lemma case7_kill5_s1_adj_s2K (C : C7Ctx α)
    (hno2L : ∀ v : α, v ∉ C.I → (C.M v ∩ C.L).card ≤ 1)
    (hBhi_ne : ∀ b ∈ C.L, (C.Bhi b).Nonempty)
    (h1cl : ∀ b₁ ∈ C.L, ∀ b₂ ∈ C.L, b₁ ≠ b₂ → ∀ z₁ ∈ C.B3 b₁, ∀ z₂ ∈ C.B3 b₂, C.G.Adj z₁ z₂)
    {bStar u q : α} (hbStar : bStar ∈ C.L) (hu : u ∈ C.S1 bStar) (hq : q ∈ C.S2K) (huq : C.G.Adj u q) :
    HasHamiltonianPath C.G := by
  classical
  obtain ⟨b₁, hb₁L3, h1s⟩ := C.hL3_other bStar
  have hb₁ := C.hL3_sub hb₁L3
  obtain ⟨b₂, hb₂L3, h21⟩ := C.hL3_other b₁
  have hb₂ := C.hL3_sub hb₂L3
  obtain ⟨z₂, hz₂⟩ := (C.mem_L3.mp hb₂L3).2
  have hqSK := C.hS2K_sub_SK hq
  have hB2_b1 : C.B2 b₁ = ∅ := C.kill5_B2_empty hBhi_ne h1cl hbStar hu hq huq hb₁ h1s
  let F : Finset α := C.B3 b₁
  let K_b : Finset α := insert b₁ (C.S1 b₁)
  let H_A : Finset α := Finset.univ \ (F ∪ K_b)
  have hdisjFK : Disjoint F K_b := Finset.disjoint_left.mpr fun w hwF hwK => by
    rcases Finset.mem_insert.mp hwK with rfl | hwS
    · exact (C.mem_B3.mp hwF).1 (C.hL_sub hb₁)
    · have hc := C.hB3_card hb₁ hwF; rw [(C.mem_S1.mp hwS).2, Finset.card_singleton] at hc; omega
  have hK_isol := C.kill5_S1_isolated hno2L hBhi_ne h1cl hbStar hu hq huq hb₁ h1s
  have hq_HA : q ∈ H_A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
    rcases Finset.mem_union.mp h with h1 | h2
    · have hc := C.hB3_card hb₁ h1; rw [(C.mem_S2K.mp hq).2, C.hK2] at hc; omega
    · rcases Finset.mem_insert.mp h2 with rfl | h4
      · exact (C.mem_S2K.mp hq).1 (C.hL_sub hb₁)
      · have hc : (C.M q).card = 1 := by rw [(C.mem_S1.mp h4).2, Finset.card_singleton]
        rw [(C.mem_S2K.mp hq).2, C.hK2] at hc; omega⟩
  have hαF : ∀ J : Finset α, J ⊆ F → C.G.IsIndepSet (J : Set α) → J.card ≤ 2 :=
    alpha_le_two_of_no_indep3 fun w₁ hw1 w₂ hw2 w₃ hw3 h12' h13' h23' hn12 hn13 hn23 =>
      no_fork6 C.ht5 (C.kill5_q_adj_Bhi hBhi_ne h1cl hbStar hu hq huq hb₁ h1s (Finset.mem_union_left _ hw1))
        (C.kill5_q_adj_Bhi hBhi_ne h1cl hbStar hu hq huq hb₁ h1s (Finset.mem_union_left _ hw2))
        (C.kill5_q_adj_Bhi hBhi_ne h1cl hbStar hu hq huq hb₁ h1s (Finset.mem_union_left _ hw3))
        huq.symm (C.hS1_adj hu) hn12 hn13 hn23
        (fun h => C.not_adj_S1_B3 hbStar hb₁ h1s.symm hu hw1 h.symm)
        (fun h => C.not_adj_S1_B3 hbStar hb₁ h1s.symm hu hw2 h.symm)
        (fun h => C.not_adj_S1_B3 hbStar hb₁ h1s.symm hu hw3 h.symm)
        (C.hSK_not_adj_L hqSK hbStar) (C.hB3_not_adj_L hw1 hbStar h1s.symm)
        (C.hB3_not_adj_L hw2 hbStar h1s.symm) (C.hB3_not_adj_L hw3 hbStar h1s.symm) h12' h13' h23'
  have hjoin : ∀ u' ∈ K_b, ∀ w ∈ F, C.G.Adj u' w := fun u' hu'K w hwF => by
    rcases Finset.mem_insert.mp hu'K with rfl | hu'S
    · exact (C.hB3_adj_b hwF).symm
    · by_contra hnu'w
      exact no_P6 C.ht5 (C.hS1_adj hu'S) (C.hB3_adj_b hwF).symm
        (C.kill5_q_adj_Bhi hBhi_ne h1cl hbStar hu hq huq hb₁ h1s (Finset.mem_union_left _ hwF)).symm
        huq.symm (C.hS1_adj hu)
        hnu'w (hK_isol u' hu'K q hq_HA)
        (fun h => (C.inv_S1_not_S1_or_S1K hBhi_ne h1cl hbStar hu).1 b₁ hb₁ h1s u' hu'S h.symm)
        (C.hS1_not_adj_I hu'S (C.hL_sub hbStar) h1s.symm)
        (fun h => C.hSK_not_adj_L hqSK hb₁ h.symm)
        (fun h => C.hS1_not_adj_I hu (C.hL_sub hb₁) h1s h.symm)
        (C.hI_not_adj (C.hL_sub hb₁) (C.hL_sub hbStar))
        (fun h => C.not_adj_S1_B3 hbStar hb₁ h1s.symm hu hwF h.symm)
        (C.hB3_not_adj_L hwF hbStar h1s.symm) (C.hSK_not_adj_L hqSK hbStar)
  have hF_mod : ∀ v ∈ H_A, ∀ w₁ ∈ F, C.G.Adj v w₁ → ∀ w₂ ∈ F, C.G.Adj v w₂ := by
    intro v hvHA w₁ hw₁ hvw₁ w₂ hw₂
    have hv_out := (Finset.mem_sdiff.mp hvHA).2
    by_cases hvI : v ∈ C.I
    · by_cases hvK : v ∈ C.K
      · exact (C.hB3_adj_K hw₂ hvK).symm
      · exact (C.hB3_not_adj_L hw₁ (Finset.mem_sdiff.mpr ⟨hvI, hvK⟩)
          (fun h => hv_out (Finset.mem_union_right _ (h ▸ Finset.mem_insert_self b₁ _))) hvw₁.symm).elim
    · rcases C.classify_no2L hno2L hvI with hvSK | ⟨b, hbL, hvB3 | hvB2 | hvS1⟩
      · by_contra hnvw2
        have hvnu : ¬C.G.Adj v u := fun hvu => by
          rcases C.classify_SK hvSK with hv2 | ⟨a, haK, hv1⟩
          · exact hnvw2 (C.kill5_q_adj_Bhi hBhi_ne h1cl hbStar hu hv2 hvu.symm hb₁ h1s (Finset.mem_union_left _ hw₂))
          · exact (C.inv_S1_not_S1_or_S1K hBhi_ne h1cl hbStar hu).2 a haK v hv1 hvu.symm
        have hqw1 := C.kill5_q_adj_Bhi hBhi_ne h1cl hbStar hu hq huq hb₁ h1s (Finset.mem_union_left _ hw₁)
        have hqw2 := C.kill5_q_adj_Bhi hBhi_ne h1cl hbStar hu hq huq hb₁ h1s (Finset.mem_union_left _ hw₂)
        by_cases hvq : C.G.Adj v q
        · exact no_claw6 C.ht5 hvq.symm huq.symm hqw2 (C.hS1_adj hu) (C.hB3_adj_b hw₂)
            (C.not_adj_S1_B3 hbStar hb₁ h1s.symm hu hw₂) hvnu hnvw2
            (C.hSK_not_adj_L hqSK hbStar) (C.hSK_not_adj_L hvSK hbStar) (C.hB3_not_adj_L hw₂ hbStar h1s.symm)
            (C.hSK_not_adj_L hqSK hb₁) (C.hSK_not_adj_L hvSK hb₁)
            (C.hS1_not_adj_I hu (C.hL_sub hb₁) h1s) (C.hI_not_adj (C.hL_sub hbStar) (C.hL_sub hb₁))
        · exact no_broom6 C.ht5 (C.hS1_adj hu).symm huq hqw1 (C.hB3_adj_b hw₁) hvw₁.symm
            (fun h => C.hSK_not_adj_L hqSK hbStar h.symm) (fun h => C.hB3_not_adj_L hw₁ hbStar h1s.symm h.symm)
            (C.hI_not_adj (C.hL_sub hbStar) (C.hL_sub hb₁)) (fun h => C.hSK_not_adj_L hvSK hbStar h.symm)
            (C.not_adj_S1_B3 hbStar hb₁ h1s.symm hu hw₁)
            (C.hS1_not_adj_I hu (C.hL_sub hb₁) h1s) (fun h => hvnu h.symm)
            (C.hSK_not_adj_L hqSK hb₁) (fun h => hvq h.symm) (fun h => C.hSK_not_adj_L hvSK hb₁ h.symm)
            (fun h => hvI (h ▸ C.hL_sub hb₁))
      · exact h1cl b hbL b₁ hb₁ (fun h => hv_out (Finset.mem_union_left _ (show v ∈ C.B3 b₁ from h ▸ hvB3))) v hvB3 w₂ hw₂
      · have hbb : b ≠ b₁ := fun h => by have hv2 : v ∈ C.B2 b₁ := h ▸ hvB2; rw [hB2_b1] at hv2; exact Finset.notMem_empty v hv2
        exact C.adj_B2_B3 hbL hb₁ hbb hvB2 hw₂
      · exact (C.not_adj_S1_B3 hbL hb₁
          (fun h => hv_out (Finset.mem_union_right _ (Finset.mem_insert_of_mem (h ▸ hvS1)))) hvS1 hw₁ hvw₁).elim
  obtain ⟨k₀, hk₀, _, _, _, _⟩ := C.hK_pair
  have hmemHA_I : ∀ a ∈ C.I, a ≠ b₁ → a ∈ H_A := fun a haI hab1 =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
      rcases Finset.mem_union.mp h with h1 | h2
      · exact (C.mem_B3.mp h1).1 haI
      · rcases Finset.mem_insert.mp h2 with h3 | h4
        · exact hab1 h3
        · exact (C.mem_S1.mp h4).1 haI⟩
  have hmemHA_Bhi : ∀ {b w}, b ∈ C.L → b ≠ b₁ → w ∈ C.Bhi b → w ∈ H_A := fun hbL hbb1 hw =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
      rcases Finset.mem_union.mp h with h1 | h2
      · exact C.hBhi_not_adj_L hbL hw hb₁ hbb1.symm (C.hB3_adj_b h1)
      · rcases Finset.mem_insert.mp h2 with h3 | h4
        · exact C.hBhi_notI hw (h3 ▸ C.hL_sub hb₁)
        · exact C.hBhi_not_adj_L hbL hw hb₁ hbb1.symm (C.hS1_adj h4)⟩
  have hk₀_HA : k₀ ∈ H_A := hmemHA_I k₀ (C.hKI hk₀) (fun h => C.hL_notK hb₁ (h ▸ hk₀))
  have hb₂_HA : b₂ ∈ H_A := hmemHA_I b₂ (C.hL_sub hb₂) h21
  have hz₂_HA : z₂ ∈ H_A := hmemHA_Bhi hb₂ h21 (Finset.mem_union_left _ hz₂)
  have hHA2 : 2 ≤ H_A.card := by
    have hsub : ({k₀, b₂} : Finset α) ⊆ H_A := fun w hw => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact hk₀_HA
      · exact hb₂_HA
    have := Finset.card_le_card hsub
    rw [Finset.card_pair (fun h : k₀ = b₂ => C.hL_notK hb₂ (h ▸ hk₀))] at this; exact this
  have hHA_conn : (C.G.induce (H_A : Set α)).Connected := by
    have hK_reach : ∀ a ∈ C.K, ∀ ha : a ∈ H_A, (C.G.induce (H_A : Set α)).Reachable ⟨a, ha⟩ ⟨k₀, hk₀_HA⟩ :=
      fun a haK ha =>
        (SimpleGraph.Adj.reachable (show (C.G.induce (H_A : Set α)).Adj ⟨a, ha⟩ ⟨z₂, hz₂_HA⟩ from
          (C.hB3_adj_K hz₂ haK).symm)).trans
        (SimpleGraph.Adj.reachable (show (C.G.induce (H_A : Set α)).Adj ⟨z₂, hz₂_HA⟩ ⟨k₀, hk₀_HA⟩ from
          C.hB3_adj_K hz₂ hk₀))
    refine connected_induce_of_reach_I (I := C.I) hk₀_HA (fun a haI haHA => ?_) (fun v hvHA hvI => ?_)
    · by_cases haK : a ∈ C.K
      · exact hK_reach a haK haHA
      · have haL : a ∈ C.L := Finset.mem_sdiff.mpr ⟨haI, haK⟩
        have hab1 : a ≠ b₁ := fun h => (Finset.mem_sdiff.mp haHA).2 (Finset.mem_union_right _ (h ▸ Finset.mem_insert_self b₁ _))
        obtain ⟨wa, hwa⟩ := hBhi_ne a haL
        have hwaHA := hmemHA_Bhi haL hab1 hwa
        obtain ⟨ka, hkaK, hwaka⟩ := C.hBhi_adj_some_K hwa
        have hkaHA := hmemHA_I ka (C.hKI hkaK) (fun h => C.hL_notK hb₁ (h ▸ hkaK))
        exact ((SimpleGraph.Adj.reachable (show (C.G.induce (H_A : Set α)).Adj ⟨a, haHA⟩ ⟨wa, hwaHA⟩ from
          (C.hBhi_adj_b hwa).symm)).trans
          (SimpleGraph.Adj.reachable (show (C.G.induce (H_A : Set α)).Adj ⟨wa, hwaHA⟩ ⟨ka, hkaHA⟩ from hwaka))).trans
          (hK_reach ka hkaK hkaHA)
    · obtain ⟨a, haM⟩ := Finset.card_pos.mp (by have := C.hM_pos hvI; omega : 0 < (C.M v).card)
      have haI := (mem_indepNbhd.mp haM).1; have hva := (mem_indepNbhd.mp haM).2
      have hab1 : a ≠ b₁ := fun h => hK_isol b₁ (Finset.mem_insert_self b₁ _) v hvHA (h ▸ hva.symm)
      exact ⟨a, haI, hmemHA_I a haI hab1, hva⟩
  exact case7_fan_kill C.G C.h3 C.hmin F K_b hdisjFK ⟨b₁, Finset.mem_insert_self b₁ _⟩
    hαF (C.hS1_insert_clique (C.hL_sub hb₁)) hjoin hHA2 hHA_conn hK_isol hF_mod

private lemma inv_S1_isolated_in_U (C : C7Ctx α)
    (hno2L : ∀ v : α, v ∉ C.I → (C.M v ∩ C.L).card ≤ 1)
    (hBhi_ne : ∀ b ∈ C.L, (C.Bhi b).Nonempty)
    (h1cl : ∀ b₁ ∈ C.L, ∀ b₂ ∈ C.L, b₁ ≠ b₂ → ∀ z₁ ∈ C.B3 b₁, ∀ z₂ ∈ C.B3 b₂, C.G.Adj z₁ z₂)
    (hnoS1S2K : ∀ b ∈ C.L, ∀ u ∈ C.S1 b, ∀ q ∈ C.S2K, ¬C.G.Adj u q)
    {b : α} (hb : b ∈ C.L) :
    ∀ u ∈ insert b (C.S1 b), ∀ v, v ∉ C.Bhi b ∪ insert b (C.S1 b) → ¬C.G.Adj u v := by
  intro u huK v hv_out huv
  rcases Finset.mem_insert.mp huK with hub | huS
  · subst u
    have hvI : v ∉ C.I := fun h => C.hI_not_adj (C.hL_sub hb) h huv
    rcases C.classify_no2L hno2L hvI with hvSK | ⟨b', hb'L, hvB3 | hvB2 | hvS1⟩
    · exact C.hSK_not_adj_L hvSK hb huv.symm
    · have hbb' : b' = b := by by_contra h; exact C.hB3_not_adj_L hvB3 hb (Ne.symm h) huv.symm
      exact hv_out (Finset.mem_union_left _ (Finset.mem_union_left _ (hbb' ▸ hvB3)))
    · have hbb' : b' = b := by by_contra h; exact C.hB2_not_adj_L hb'L hvB2 hb (Ne.symm h) huv.symm
      exact hv_out (Finset.mem_union_left _ (Finset.mem_union_right _ (hbb' ▸ hvB2)))
    · have hbb' : b' = b := by by_contra h; exact C.hS1_not_adj_I hvS1 (C.hL_sub hb) (Ne.symm h) huv.symm
      exact hv_out (Finset.mem_union_right _ (Finset.mem_insert_of_mem (hbb' ▸ hvS1)))
  · by_cases hvI : v ∈ C.I
    · exact C.hS1_not_adj_I huS hvI
        (fun h => hv_out (Finset.mem_union_right _ (by rw [h]; exact Finset.mem_insert_self b _))) huv
    · rcases C.classify_no2L hno2L hvI with hvSK | ⟨b', hb'L, hvB3 | hvB2 | hvS1⟩
      · rcases C.classify_SK hvSK with hv2 | ⟨a, haK, hv1⟩
        · exact hnoS1S2K b hb u huS v hv2 huv
        · exact (C.inv_S1_not_S1_or_S1K hBhi_ne h1cl hb huS).2 a haK v hv1 huv
      · exact C.not_adj_S1_B3 hb hb'L
          (fun h => hv_out (Finset.mem_union_left _ (Finset.mem_union_left _ (h.symm ▸ hvB3)))) huS hvB3 huv
      · exact C.inv_S1_not_Bhi_other hBhi_ne h1cl hb hb'L
          (fun h => hv_out (Finset.mem_union_left _ (Finset.mem_union_right _ (h ▸ hvB2))))
          huS (Finset.mem_union_right _ hvB2) huv
      · exact (C.inv_S1_not_S1_or_S1K hBhi_ne h1cl hb huS).1 b' hb'L
          (fun h => hv_out (Finset.mem_union_right _ (Finset.mem_insert_of_mem (h ▸ hvS1)))) v hvS1 huv

/-- **Killswitch 6 (`case7_kill6_s1_miss_B3`)**: Under 1-Cluster + `hno2L` + `hBhi_ne` + `hnoS1S2K`,
if some `u ∈ S1 bStar` (`bStar ∈ L₃`) misses some `zStar ∈ B3 bStar`, then `G` has a Hamiltonian path. -/
private lemma case7_kill6_s1_miss_B3 (C : C7Ctx α)
    (hno2L : ∀ v : α, v ∉ C.I → (C.M v ∩ C.L).card ≤ 1)
    (hBhi_ne : ∀ b ∈ C.L, (C.Bhi b).Nonempty)
    (h1cl : ∀ b₁ ∈ C.L, ∀ b₂ ∈ C.L, b₁ ≠ b₂ → ∀ z₁ ∈ C.B3 b₁, ∀ z₂ ∈ C.B3 b₂, C.G.Adj z₁ z₂)
    (hnoS1S2K : ∀ b ∈ C.L, ∀ u ∈ C.S1 b, ∀ q ∈ C.S2K, ¬C.G.Adj u q)
    {bStar u zStar : α} (hbStarL3 : bStar ∈ C.L3)
    (hu : u ∈ C.S1 bStar) (hzStar : zStar ∈ C.B3 bStar) (hnuz : ¬C.G.Adj u zStar) :
    HasHamiltonianPath C.G := by
  classical
  have hbStar := C.hL3_sub hbStarL3
  obtain ⟨b₁, hb₁L3, h1s⟩ := C.hL3_other bStar
  have hb₁ := C.hL3_sub hb₁L3
  have hB2_b1 : C.B2 b₁ = ∅ := by
    ext y
    simp only [Finset.notMem_empty, iff_false]
    intro hy
    obtain ⟨a, haK, hyM⟩ := C.hB2_pair hb₁ hy
    obtain ⟨a', ha'K, ha'a, _⟩ := C.hK_other haK
    exact no_claw6 C.ht5 (C.hB3_adj_K hzStar ha'K) (C.hB3_adj_b hzStar)
      (C.adj_B2_B3 hb₁ hbStar h1s hy hzStar).symm (C.hS1_adj hu).symm (C.hB2_adj_b hy)
      (fun h => C.hB2_not_adj_L hb₁ hy hbStar h1s.symm h.symm)
      (C.hI_not_adj (C.hKI ha'K) (C.hL_sub hbStar))
      (fun h => C.hB2_not_adj_otherK hb₁ hyM ha'K ha'a h.symm)
      (fun h => hnuz h.symm) (fun h => C.hS1_L_not_adj_K hbStar hu ha'K h.symm)
      (fun h => C.inv_S1_not_Bhi_other hBhi_ne h1cl hbStar hb₁ h1s hu (Finset.mem_union_right _ hy) h.symm)
      (C.hB3_not_adj_L hzStar hb₁ h1s) (C.hI_not_adj (C.hKI ha'K) (C.hL_sub hb₁))
      (C.hI_not_adj (C.hL_sub hbStar) (C.hL_sub hb₁)) (C.hS1_not_adj_I hu (C.hL_sub hb₁) h1s)
  let F : Finset α := C.B3 b₁
  let K_b : Finset α := insert b₁ (C.S1 b₁)
  let H_A : Finset α := Finset.univ \ (F ∪ K_b)
  have hBhi_b1 : C.Bhi b₁ = F := by simp [Bhi, F, hB2_b1]
  have hdisjFK : Disjoint F K_b := Finset.disjoint_left.mpr fun w hwF hwK => by
    rcases Finset.mem_insert.mp hwK with rfl | hwS
    · exact (C.mem_B3.mp hwF).1 (C.hL_sub hb₁)
    · have hc := C.hB3_card hb₁ hwF; rw [(C.mem_S1.mp hwS).2, Finset.card_singleton] at hc; omega
  have hK_isol : ∀ v' ∈ K_b, ∀ v ∈ H_A, ¬C.G.Adj v' v := fun v' hv' v hv =>
    C.inv_S1_isolated_in_U hno2L hBhi_ne h1cl hnoS1S2K hb₁ v' hv' v (by
      rw [hBhi_b1]; exact (Finset.mem_sdiff.mp hv).2)
  have hαF : ∀ J : Finset α, J ⊆ F → C.G.IsIndepSet (J : Set α) → J.card ≤ 2 :=
    alpha_le_two_of_no_indep3 fun w₁ hw1 w₂ hw2 w₃ hw3 h12' h13' h23' hn12 hn13 hn23 =>
      no_fork6 C.ht5 (h1cl bStar hbStar b₁ hb₁ h1s.symm zStar hzStar w₁ hw1)
        (h1cl bStar hbStar b₁ hb₁ h1s.symm zStar hzStar w₂ hw2)
        (h1cl bStar hbStar b₁ hb₁ h1s.symm zStar hzStar w₃ hw3)
        (C.hB3_adj_b hzStar) (C.hS1_adj hu).symm hn12 hn13 hn23
        (C.hB3_not_adj_L hw1 hbStar h1s.symm) (C.hB3_not_adj_L hw2 hbStar h1s.symm)
        (C.hB3_not_adj_L hw3 hbStar h1s.symm)
        (fun h => hnuz h.symm)
        (fun h => C.not_adj_S1_B3 hbStar hb₁ h1s.symm hu hw1 h.symm)
        (fun h => C.not_adj_S1_B3 hbStar hb₁ h1s.symm hu hw2 h.symm)
        (fun h => C.not_adj_S1_B3 hbStar hb₁ h1s.symm hu hw3 h.symm) h12' h13' h23'
  have hjoin : ∀ v ∈ K_b, ∀ w ∈ F, C.G.Adj v w := fun v hvK w hwF => by
    rcases Finset.mem_insert.mp hvK with rfl | hvS
    · exact (C.hB3_adj_b hwF).symm
    · by_contra hnvw
      exact no_P6 C.ht5 (C.hS1_adj hu) (C.hB3_adj_b hzStar).symm
        (h1cl bStar hbStar b₁ hb₁ h1s.symm zStar hzStar w hwF) (C.hB3_adj_b hwF) (C.hS1_adj hvS).symm
        hnuz (C.not_adj_S1_B3 hbStar hb₁ h1s.symm hu hwF) (C.hS1_not_adj_I hu (C.hL_sub hb₁) h1s)
        ((C.inv_S1_not_S1_or_S1K hBhi_ne h1cl hbStar hu).1 b₁ hb₁ h1s v hvS)
        (fun h => C.hB3_not_adj_L hwF hbStar h1s.symm h.symm) (C.hI_not_adj (C.hL_sub hbStar) (C.hL_sub hb₁))
        (fun h => C.hS1_not_adj_I hvS (C.hL_sub hbStar) h1s.symm h.symm)
        (C.hB3_not_adj_L hzStar hb₁ h1s) (fun h => C.not_adj_S1_B3 hb₁ hbStar h1s hvS hzStar h.symm)
        (fun h => hnvw h.symm)
  have hF_mod : ∀ v ∈ H_A, ∀ w₁ ∈ F, C.G.Adj v w₁ → ∀ w₂ ∈ F, C.G.Adj v w₂ := by
    intro v hvHA w₁ hw₁ hvw₁ w₂ hw₂
    have hv_out := (Finset.mem_sdiff.mp hvHA).2
    by_cases hvI : v ∈ C.I
    · by_cases hvK : v ∈ C.K
      · exact (C.hB3_adj_K hw₂ hvK).symm
      · exact (C.hB3_not_adj_L hw₁ (Finset.mem_sdiff.mpr ⟨hvI, hvK⟩)
          (fun h => hv_out (Finset.mem_union_right _ (h ▸ Finset.mem_insert_self b₁ _))) hvw₁.symm).elim
    · rcases C.classify_no2L hno2L hvI with hvSK | ⟨b, hbL, hvB3 | hvB2 | hvS1⟩
      · by_contra hnvw2
        have hvnu : ¬C.G.Adj v u := fun hvu =>
          C.inv_S1_isolated_in_U hno2L hBhi_ne h1cl hnoS1S2K hbStar u (Finset.mem_insert_of_mem hu) v (fun h => by
            rcases Finset.mem_union.mp h with hhi | hK
            · exact C.hSK_not_adj_L hvSK hbStar (C.hBhi_adj_b hhi)
            · rcases Finset.mem_insert.mp hK with rfl | hS
              · exact hvI (C.hL_sub hbStar)
              · exact C.hSK_not_adj_L hvSK hbStar (C.hS1_adj hS)) hvu.symm
        by_cases hvz : C.G.Adj v zStar
        · exact no_claw6 C.ht5 hvz.symm (C.hB3_adj_b hzStar)
            (h1cl bStar hbStar b₁ hb₁ h1s.symm zStar hzStar w₂ hw₂) (C.hS1_adj hu).symm (C.hB3_adj_b hw₂)
            (fun h => C.hB3_not_adj_L hw₂ hbStar h1s.symm h.symm) (C.hSK_not_adj_L hvSK hbStar) hnvw2
            (fun h => hnuz h.symm) hvnu (fun h => C.not_adj_S1_B3 hbStar hb₁ h1s.symm hu hw₂ h.symm)
            (C.hB3_not_adj_L hzStar hb₁ h1s) (C.hSK_not_adj_L hvSK hb₁)
            (C.hI_not_adj (C.hL_sub hbStar) (C.hL_sub hb₁)) (C.hS1_not_adj_I hu (C.hL_sub hb₁) h1s)
        · exact no_broom6 C.ht5 (C.hS1_adj hu) (C.hB3_adj_b hzStar).symm
            (h1cl bStar hbStar b₁ hb₁ h1s.symm zStar hzStar w₁ hw₁) (C.hB3_adj_b hw₁) hvw₁.symm
            hnuz (C.not_adj_S1_B3 hbStar hb₁ h1s.symm hu hw₁) (C.hS1_not_adj_I hu (C.hL_sub hb₁) h1s)
            (fun h => hvnu h.symm)
            (fun h => C.hB3_not_adj_L hw₁ hbStar h1s.symm h.symm) (C.hI_not_adj (C.hL_sub hbStar) (C.hL_sub hb₁))
            (fun h => C.hSK_not_adj_L hvSK hbStar h.symm)
            (C.hB3_not_adj_L hzStar hb₁ h1s) (fun h => hvz h.symm)
            (fun h => C.hSK_not_adj_L hvSK hb₁ h.symm) (fun h => hvI (h ▸ C.hL_sub hb₁))
      · exact h1cl b hbL b₁ hb₁ (fun h => hv_out (Finset.mem_union_left _ (show v ∈ C.B3 b₁ from h ▸ hvB3))) v hvB3 w₂ hw₂
      · have hbb : b ≠ b₁ := fun h => by have hv2 : v ∈ C.B2 b₁ := h ▸ hvB2; rw [hB2_b1] at hv2; exact Finset.notMem_empty v hv2
        exact C.adj_B2_B3 hbL hb₁ hbb hvB2 hw₂
      · exact (C.not_adj_S1_B3 hbL hb₁
          (fun h => hv_out (Finset.mem_union_right _ (Finset.mem_insert_of_mem (h ▸ hvS1)))) hvS1 hw₁ hvw₁).elim
  obtain ⟨k₀, hk₀, _, _, _, _⟩ := C.hK_pair
  have hmemHA_I : ∀ a ∈ C.I, a ≠ b₁ → a ∈ H_A := fun a haI hab1 =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
      rcases Finset.mem_union.mp h with h1 | h2
      · exact (C.mem_B3.mp h1).1 haI
      · rcases Finset.mem_insert.mp h2 with h3 | h4
        · exact hab1 h3
        · exact (C.mem_S1.mp h4).1 haI⟩
  have hmemHA_Bhi : ∀ {b w}, b ∈ C.L → b ≠ b₁ → w ∈ C.Bhi b → w ∈ H_A := fun hbL hbb1 hw =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
      rcases Finset.mem_union.mp h with h1 | h2
      · exact C.hBhi_not_adj_L hbL hw hb₁ hbb1.symm (C.hB3_adj_b h1)
      · rcases Finset.mem_insert.mp h2 with h3 | h4
        · exact C.hBhi_notI hw (h3 ▸ C.hL_sub hb₁)
        · exact C.hBhi_not_adj_L hbL hw hb₁ hbb1.symm (C.hS1_adj h4)⟩
  have hk₀_HA : k₀ ∈ H_A := hmemHA_I k₀ (C.hKI hk₀) (fun h => C.hL_notK hb₁ (h ▸ hk₀))
  have hbStar_HA : bStar ∈ H_A := hmemHA_I bStar (C.hL_sub hbStar) h1s.symm
  have hzStar_HA : zStar ∈ H_A := hmemHA_Bhi hbStar h1s.symm (Finset.mem_union_left _ hzStar)
  have hHA2 : 2 ≤ H_A.card := by
    have hsub : ({k₀, bStar} : Finset α) ⊆ H_A := fun w hw => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact hk₀_HA
      · exact hbStar_HA
    have := Finset.card_le_card hsub
    rw [Finset.card_pair (fun h : k₀ = bStar => C.hL_notK hbStar (h ▸ hk₀))] at this; exact this
  have hHA_conn : (C.G.induce (H_A : Set α)).Connected := by
    have hK_reach : ∀ a ∈ C.K, ∀ ha : a ∈ H_A, (C.G.induce (H_A : Set α)).Reachable ⟨a, ha⟩ ⟨k₀, hk₀_HA⟩ :=
      fun a haK ha =>
        (SimpleGraph.Adj.reachable (show (C.G.induce (H_A : Set α)).Adj ⟨a, ha⟩ ⟨zStar, hzStar_HA⟩ from
          (C.hB3_adj_K hzStar haK).symm)).trans
        (SimpleGraph.Adj.reachable (show (C.G.induce (H_A : Set α)).Adj ⟨zStar, hzStar_HA⟩ ⟨k₀, hk₀_HA⟩ from
          C.hB3_adj_K hzStar hk₀))
    refine connected_induce_of_reach_I (I := C.I) hk₀_HA (fun a haI haHA => ?_) (fun v hvHA hvI => ?_)
    · by_cases haK : a ∈ C.K
      · exact hK_reach a haK haHA
      · have haL : a ∈ C.L := Finset.mem_sdiff.mpr ⟨haI, haK⟩
        have hab1 : a ≠ b₁ := fun h => (Finset.mem_sdiff.mp haHA).2 (Finset.mem_union_right _ (h ▸ Finset.mem_insert_self b₁ _))
        obtain ⟨wa, hwa⟩ := hBhi_ne a haL
        have hwaHA := hmemHA_Bhi haL hab1 hwa
        obtain ⟨ka, hkaK, hwaka⟩ := C.hBhi_adj_some_K hwa
        have hkaHA := hmemHA_I ka (C.hKI hkaK) (fun h => C.hL_notK hb₁ (h ▸ hkaK))
        exact ((SimpleGraph.Adj.reachable (show (C.G.induce (H_A : Set α)).Adj ⟨a, haHA⟩ ⟨wa, hwaHA⟩ from
          (C.hBhi_adj_b hwa).symm)).trans
          (SimpleGraph.Adj.reachable (show (C.G.induce (H_A : Set α)).Adj ⟨wa, hwaHA⟩ ⟨ka, hkaHA⟩ from hwaka))).trans
          (hK_reach ka hkaK hkaHA)
    · obtain ⟨a, haM⟩ := Finset.card_pos.mp (by have := C.hM_pos hvI; omega : 0 < (C.M v).card)
      have haI := (mem_indepNbhd.mp haM).1; have hva := (mem_indepNbhd.mp haM).2
      have hab1 : a ≠ b₁ := fun h => hK_isol b₁ (Finset.mem_insert_self b₁ _) v hvHA (h ▸ hva.symm)
      exact ⟨a, haI, hmemHA_I a haI hab1, hva⟩
  exact case7_fan_kill C.G C.h3 C.hmin F K_b hdisjFK ⟨b₁, Finset.mem_insert_self b₁ _⟩
    hαF (C.hS1_insert_clique (C.hL_sub hb₁)) hjoin hHA2 hHA_conn hK_isol hF_mod


/-! ### Section 10: Step 3.3C Residual 1-Cluster Assembly & Headline Theorem -/

private noncomputable def case7_build_coreBlocks (C : C7Ctx α)
    (hno2L : ∀ v : α, v ∉ C.I → (C.M v ∩ C.L).card ≤ 1)
    (hBhi_ne : ∀ b ∈ C.L, (C.Bhi b).Nonempty)
    (h1cl : ∀ b₁ ∈ C.L, ∀ b₂ ∈ C.L, b₁ ≠ b₂ → ∀ z₁ ∈ C.B3 b₁, ∀ z₂ ∈ C.B3 b₂, C.G.Adj z₁ z₂)
    (hnoS1S2K : ∀ b ∈ C.L, ∀ u ∈ C.S1 b, ∀ q ∈ C.S2K, ¬C.G.Adj u q)
    (hS1_join_B3 : ∀ b ∈ C.L3, ∀ u ∈ C.S1 b, ∀ z ∈ C.B3 b, C.G.Adj u z) :
    CoreBlocks (β := α) C.G where
  L := C.L
  hL3 := by have := C.hL_card; omega
  B := C.Bhi
  C := fun b => insert b (C.S1 b)
  hBC_disj := fun b hb => Finset.disjoint_left.mpr fun w hwB hwC => by
    rcases Finset.mem_insert.mp hwC with rfl | hwS
    · exact C.hBhi_notI hwB (C.hL_sub hb)
    · have h1 : (C.M w).card = 1 := by rw [(C.mem_S1.mp hwS).2, Finset.card_singleton]
      rcases Finset.mem_union.mp hwB with h3 | h2
      · have := C.hB3_card hb h3; omega
      · have := (C.mem_B2.mp h2).2.1; omega
  hU_disj := fun b₁ hb₁ b₂ hb₂ h12 => Finset.disjoint_left.mpr fun w hw1 hw2 => by
    rcases Finset.mem_union.mp hw1 with h1B | h1C
    · rcases Finset.mem_union.mp hw2 with h2B | h2C
      · exact C.hBhi_not_adj_L hb₁ h1B hb₂ h12.symm (C.hBhi_adj_b h2B)
      · rcases Finset.mem_insert.mp h2C with rfl | h2S
        · exact C.hBhi_notI h1B (C.hL_sub hb₂)
        · exact C.hBhi_not_adj_L hb₁ h1B hb₂ h12.symm (C.hS1_adj h2S)
    · rcases Finset.mem_insert.mp h1C with rfl | h1S
      · rcases Finset.mem_union.mp hw2 with h2B | h2C
        · exact C.hBhi_notI h2B (C.hL_sub hb₁)
        · rcases Finset.mem_insert.mp h2C with h | h2S
          · exact h12 h
          · exact (C.mem_S1.mp h2S).1 (C.hL_sub hb₁)
      · rcases Finset.mem_union.mp hw2 with h2B | h2C
        · exact C.hS1_not_adj_I h1S (C.hL_sub hb₂) h12.symm (C.hBhi_adj_b h2B)
        · rcases Finset.mem_insert.mp h2C with rfl | h2S
          · exact (C.mem_S1.mp h1S).1 (C.hL_sub hb₂)
          · exact C.hS1_not_adj_I h1S (C.hL_sub hb₂) h12.symm (C.hS1_adj h2S)
  hC_ne := fun b _ => ⟨b, Finset.mem_insert_self b _⟩
  hC_clq := fun b hb => C.hS1_insert_clique (C.hL_sub hb)
  hC_join := fun b hb u hu y hy => by
    rcases Finset.mem_insert.mp hu with rfl | huS
    · exact (C.hBhi_adj_b hy).symm
    · rcases Finset.mem_union.mp hy with hy3 | hy2
      · exact hS1_join_B3 b (C.mem_L3.mpr ⟨hb, ⟨y, hy3⟩⟩) u huS y hy3
      · by_contra hnuy
        obtain ⟨a, haK, hyM⟩ := C.hB2_pair hb hy2
        obtain ⟨a', ha'K, ha'a, _⟩ := C.hK_other haK
        obtain ⟨b', hb'L3, hb'b⟩ := C.hL3_other b
        have hb' := C.hL3_sub hb'L3
        obtain ⟨z', hz'⟩ := (C.mem_L3.mp hb'L3).2
        exact no_broom6 C.ht5 (C.hS1_adj huS) (C.hB2_adj_b hy2).symm
          (C.adj_B2_B3 hb hb' hb'b.symm hy2 hz') (C.hB3_adj_K hz' ha'K) (C.hB3_adj_b hz')
          hnuy (C.not_adj_S1_B3 hb hb' hb'b.symm huS hz')
          (C.hS1_L_not_adj_K hb huS ha'K) (C.hS1_not_adj_I huS (C.hL_sub hb') hb'b)
          (fun h => C.hB3_not_adj_L hz' hb hb'b.symm h.symm)
          (C.hI_not_adj (C.hL_sub hb) (C.hKI ha'K)) (C.hI_not_adj (C.hL_sub hb) (C.hL_sub hb'))
          (C.hB2_not_adj_otherK hb hyM ha'K ha'a) (C.hB2_not_adj_L hb hy2 hb' hb'b)
          (C.hI_not_adj (C.hKI ha'K) (C.hL_sub hb')) (fun h => C.hL_notK hb' (h ▸ ha'K))
  hB_card3 := fun b hb => by
    by_contra hlt
    have hconnB := connected_induce_compl_of_card_lt_vertexConnectivity (G := C.G) (S := C.Bhi b)
      (by have := C.h3; omega)
    obtain ⟨k₀, hk₀, _, _, _, _⟩ := C.hK_pair
    have hb_notB : b ∉ C.Bhi b := fun h => C.hBhi_notI h (C.hL_sub hb)
    have hk₀_notB : k₀ ∉ C.Bhi b := fun h => C.hBhi_notI h (C.hKI hk₀)
    obtain ⟨p⟩ := hconnB ⟨b, by simpa using hb_notB⟩ ⟨k₀, by simpa using hk₀_notB⟩
    have hstay : ∀ {x y : ↥((C.Bhi b : Set α)ᶜ)} (q : (C.G.induce ((C.Bhi b : Set α)ᶜ)).Walk x y),
        x.1 ∈ insert b (C.S1 b) → y.1 ∈ insert b (C.S1 b) := by
      intro x y q
      induction q with
      | nil => intro hx; exact hx
      | @cons a d _ had _ ih =>
        intro ha
        apply ih
        by_contra hd_not
        have hd_out : d.1 ∉ C.Bhi b ∪ insert b (C.S1 b) := fun h => by
          rcases Finset.mem_union.mp h with h1 | h2
          · exact d.2 h1
          · exact hd_not h2
        exact C.inv_S1_isolated_in_U hno2L hBhi_ne h1cl hnoS1S2K hb a.1 ha d.1 hd_out had
    rcases Finset.mem_insert.mp (hstay p (Finset.mem_insert_self b _)) with h1 | h2
    · exact C.hL_notK hb (h1 ▸ hk₀)
    · exact (C.mem_S1.mp h2).1 (C.hKI hk₀)
  hB_alpha3 := fun b hb J hJB hJind => by
    obtain ⟨b', hb'L3, hb'b⟩ := C.hL3_other b
    have hb' := C.hL3_sub hb'L3
    obtain ⟨z', hz'⟩ := (C.mem_L3.mp hb'L3).2
    have hb'_notJ : b' ∉ J := fun h => C.hBhi_notI (hJB h) (C.hL_sub hb')
    have hadj : ∀ x ∈ insert b' J, C.G.Adj z' x := fun x hx => by
      rcases Finset.mem_insert.mp hx with rfl | hxJ
      · exact C.hB3_adj_b hz'
      · exact C.inv_Bhi_complete_multipartite hBhi_ne h1cl hb' hb hb'b (Finset.mem_union_left _ hz') (hJB hxJ)
    have hind : C.G.IsIndepSet ((insert b' J : Finset α) : Set α) := by
      intro x hx y hy hxy hxyA
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxJ <;>
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hyJ
      · exact hxy rfl
      · exact C.hBhi_not_adj_L hb (hJB hyJ) hb' hb'b hxyA.symm
      · exact C.hBhi_not_adj_L hb (hJB hxJ) hb' hb'b hxyA
      · exact hJind hxJ hyJ hxy hxyA
    have hstar := card_add_one_le_largestInducedTreeSize_of_star z' (insert b' J) hadj hind
    rw [Finset.card_insert_of_notMem hb'_notJ] at hstar
    have := C.ht5
    omega
  hB_cross := fun b₁ hb₁ b₂ hb₂ h12 _ hw₁ _ hw₂ =>
    C.inv_Bhi_complete_multipartite hBhi_ne h1cl hb₁ hb₂ h12 hw₁ hw₂

private lemma case7_assembly_pathCover (C : C7Ctx α)
    (hno2L : ∀ v : α, v ∉ C.I → (C.M v ∩ C.L).card ≤ 1)
    (hBhi_ne : ∀ b ∈ C.L, (C.Bhi b).Nonempty)
    (h1cl : ∀ b₁ ∈ C.L, ∀ b₂ ∈ C.L, b₁ ≠ b₂ → ∀ z₁ ∈ C.B3 b₁, ∀ z₂ ∈ C.B3 b₂, C.G.Adj z₁ z₂)
    (hnoS1S2K : ∀ b ∈ C.L, ∀ u ∈ C.S1 b, ∀ q ∈ C.S2K, ¬C.G.Adj u q)
    (hS1_join_B3 : ∀ b ∈ C.L3, ∀ u ∈ C.S1 b, ∀ z ∈ C.B3 b, C.G.Adj u z) :
    Disjoint (C.K ∪ C.SK) (C.case7_build_coreBlocks hno2L hBhi_ne h1cl hnoS1S2K hS1_join_B3).B_all ∧
    (∀ v : α, v ∈ C.K ∪ C.SK ∨ v ∈ (C.case7_build_coreBlocks hno2L hBhi_ne h1cl hnoS1S2K hS1_join_B3).B_all) ∧
    ∃ Ps : List (List ↥((C.K ∪ C.SK : Finset α) : Set α)),
      Ps.length ≤ 2 ∧
      Ps.flatten.Nodup ∧
      (∀ v : ↥((C.K ∪ C.SK : Finset α) : Set α), v ∈ Ps.flatten) ∧
      (∀ P ∈ Ps, ∃ hP : P ≠ [], P.IsChain (C.G.induce ((C.K ∪ C.SK : Finset α) : Set α)).Adj ∧
        (∃ x ∈ (C.case7_build_coreBlocks hno2L hBhi_ne h1cl hnoS1S2K hS1_join_B3).B_hi,
          C.G.Adj (P.head hP).1 x) ∧
        (∃ x ∈ (C.case7_build_coreBlocks hno2L hBhi_ne h1cl hnoS1S2K hS1_join_B3).B_hi,
          C.G.Adj (P.getLast hP).1 x)) := by
  classical
  let CB : CoreBlocks (β := α) C.G := C.case7_build_coreBlocks hno2L hBhi_ne h1cl hnoS1S2K hS1_join_B3
  let H_V : Finset α := C.K ∪ C.SK
  have hHV_disj : Disjoint H_V CB.B_all := Finset.disjoint_left.mpr fun v hvH hvB => by
    obtain ⟨b, hbL, hvU⟩ := Finset.mem_biUnion.mp hvB
    rcases Finset.mem_union.mp hvH with hvK | hvSK
    · rcases Finset.mem_union.mp hvU with hvhi | hvC
      · exact C.hBhi_notI hvhi (C.hKI hvK)
      · rcases Finset.mem_insert.mp hvC with rfl | hvS
        · exact C.hL_notK hbL hvK
        · exact (C.mem_S1.mp hvS).1 (C.hKI hvK)
    · rcases Finset.mem_union.mp hvU with hvhi | hvC
      · exact C.hSK_not_adj_L hvSK hbL (C.hBhi_adj_b hvhi)
      · rcases Finset.mem_insert.mp hvC with rfl | hvS
        · exact (C.mem_SK.mp hvSK).1 (C.hL_sub hbL)
        · exact C.hSK_not_adj_L hvSK hbL (C.hS1_adj hvS)
  have hHV_cov : ∀ v : α, v ∈ H_V ∨ v ∈ CB.B_all := by
    intro v
    by_cases hvI : v ∈ C.I
    · by_cases hvK : v ∈ C.K
      · exact Or.inl (Finset.mem_union_left _ hvK)
      · have hvL : v ∈ C.L := Finset.mem_sdiff.mpr ⟨hvI, hvK⟩
        exact Or.inr (Finset.mem_biUnion.mpr ⟨v, hvL, Finset.mem_union_right _ (Finset.mem_insert_self v _)⟩)
    · rcases C.classify_no2L hno2L hvI with hvSK | ⟨b, hbL, hvB3 | hvB2 | hvS1⟩
      · exact Or.inl (Finset.mem_union_right _ hvSK)
      · exact Or.inr (Finset.mem_biUnion.mpr ⟨b, hbL, Finset.mem_union_left _ (Finset.mem_union_left _ hvB3)⟩)
      · exact Or.inr (Finset.mem_biUnion.mpr ⟨b, hbL, Finset.mem_union_left _ (Finset.mem_union_right _ hvB2)⟩)
      · exact Or.inr (Finset.mem_biUnion.mpr ⟨b, hbL, Finset.mem_union_right _ (Finset.mem_insert_of_mem hvS1)⟩)
  have htouch_Bhi : ∀ u ∈ H_V, ∀ w ∈ CB.B_all, C.G.Adj u w → w ∈ CB.B_hi := by
    intro u huH w hwB huw
    obtain ⟨b, hbL, hwU⟩ := Finset.mem_biUnion.mp hwB
    rcases Finset.mem_union.mp hwU with hwhi | hwC
    · exact Finset.mem_biUnion.mpr ⟨b, hbL, hwhi⟩
    · exfalso
      have hu_out : u ∉ C.Bhi b ∪ insert b (C.S1 b) := fun h =>
        Finset.disjoint_left.mp hHV_disj huH (Finset.mem_biUnion.mpr ⟨b, hbL, h⟩)
      exact C.inv_S1_isolated_in_U hno2L hBhi_ne h1cl hnoS1S2K hbL w hwC u hu_out huw.symm
  let H : SimpleGraph ↥(H_V : Set α) := C.G.induce (H_V : Set α)
  let A : Finset ↥(H_V : Set α) := Finset.univ.filter (fun u => ∃ x ∈ CB.B_hi, C.G.Adj u.1 x)
  let Q₀ : Finset ↥(H_V : Set α) := Finset.univ \ A
  have hpart : A ∪ Q₀ = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ A)
  have hαH : ∀ J : Finset ↥(H_V : Set α), H.IsIndepSet (J : Set ↥(H_V : Set α)) → J.card ≤ 2 := by
    intro J hJind
    let Jα : Finset α := J.image Subtype.val
    have hdisjJL : Disjoint Jα C.L := Finset.disjoint_left.mpr fun v hvJ hvL => by
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hvJ
      rcases Finset.mem_union.mp u.2 with huK | huSK
      · exact C.hL_notK hvL huK
      · exact (C.mem_SK.mp huSK).1 (C.hL_sub hvL)
    have hJLind : C.G.IsIndepSet ((Jα ∪ C.L : Finset α) : Set α) := by
      intro x hx y hy hxy hadj
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hxJ | hxL <;>
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hy) with hyJ | hyL
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hxJ
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hyJ
        exact hJind hu hw (fun h => hxy (congrArg Subtype.val h)) hadj
      · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hxJ
        rcases Finset.mem_union.mp u.2 with huK | huSK
        · exact C.hI_not_adj (C.hKI huK) (C.hL_sub hyL) hadj
        · exact C.hSK_not_adj_L huSK hyL hadj
      · obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hyJ
        rcases Finset.mem_union.mp w.2 with hwK | hwSK
        · exact C.hI_not_adj (C.hL_sub hxL) (C.hKI hwK) hadj
        · exact C.hSK_not_adj_L hwSK hxL hadj.symm
      · exact C.hI_not_adj (C.hL_sub hxL) (C.hL_sub hyL) hadj
    have hmax := C.hImax (Jα ∪ C.L) hJLind
    rw [Finset.card_union_of_disjoint hdisjJL, Finset.card_image_of_injective _ Subtype.val_injective] at hmax
    have hLI := Finset.card_sdiff_add_card_eq_card C.hKI
    have hK2 := C.hK2
    change C.L.card + C.K.card = C.I.card at hLI
    omega
  have hnoSep : ∀ X : Finset ↥(H_V : Set α), X.card ≤ 2 → ∀ q ∈ Q₀, ∀ hqX : q ∉ X,
      ∃ a ∈ A, ∃ haX : a ∉ X,
        (H.induce ((X : Set ↥(H_V : Set α))ᶜ)).Reachable ⟨q, by simpa using hqX⟩ ⟨a, by simpa using haX⟩ := by
    intro X hX2 q _ hqX
    let Xα : Finset α := X.image Subtype.val
    have hXα_card : Xα.card = X.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hconnX := connected_induce_compl_of_card_lt_vertexConnectivity (G := C.G) (S := Xα)
      (by have := C.h3; omega)
    obtain ⟨b₀, hb₀L⟩ := Finset.card_pos.mp (by have := C.hL_card; omega : 0 < C.L.card)
    have hnotX_of : ∀ u : ↥(H_V : Set α), u ∉ X → u.1 ∉ Xα := fun u hu hmem => by
      obtain ⟨w, hwX, hwu⟩ := Finset.mem_image.mp hmem
      exact hu ((Subtype.ext hwu) ▸ hwX)
    have hnotX_rev : ∀ u : ↥(H_V : Set α), u.1 ∉ Xα → u ∉ X := fun u hu hmem =>
      hu (Finset.mem_image.mpr ⟨u, hmem, rfl⟩)
    have hb₀_notHV : b₀ ∉ H_V := fun h =>
      Finset.disjoint_left.mp hHV_disj h
        (Finset.mem_biUnion.mpr ⟨b₀, hb₀L, Finset.mem_union_right _ (Finset.mem_insert_self b₀ _)⟩)
    have hb₀_notXα : b₀ ∉ Xα := fun h => by
      obtain ⟨w, _, hwb⟩ := Finset.mem_image.mp h
      exact hb₀_notHV (hwb ▸ w.2)
    obtain ⟨p⟩ := hconnX ⟨q.1, by simpa using hnotX_of q hqX⟩ ⟨b₀, by simpa using hb₀_notXα⟩
    have hwalk : ∀ {x y : ↥((Xα : Set α)ᶜ)} (r : (C.G.induce ((Xα : Set α)ᶜ)).Walk x y),
        ∀ (hxHV : x.1 ∈ H_V), y.1 ∉ H_V →
        ∃ a ∈ A, ∃ haX : a ∉ X,
          (H.induce ((X : Set ↥(H_V : Set α))ᶜ)).Reachable
            ⟨⟨x.1, hxHV⟩, by simpa using hnotX_rev ⟨x.1, hxHV⟩ x.2⟩
            ⟨a, by simpa using haX⟩ := by
      intro x y r
      induction r with
      | nil => intro hxHV hyNot; exact (hyNot hxHV).elim
      | @cons u w _ huw _ ih =>
        intro huHV hyNot
        have hu_notX : (⟨u.1, huHV⟩ : ↥(H_V : Set α)) ∉ X := hnotX_rev ⟨u.1, huHV⟩ u.2
        by_cases hwHV : w.1 ∈ H_V
        · have hw_notX : (⟨w.1, hwHV⟩ : ↥(H_V : Set α)) ∉ X := hnotX_rev ⟨w.1, hwHV⟩ w.2
          obtain ⟨a, haA, haX, hreach⟩ := ih hwHV hyNot
          exact ⟨a, haA, haX,
            (SimpleGraph.Adj.reachable (show (H.induce ((X : Set ↥(H_V : Set α))ᶜ)).Adj
              ⟨⟨u.1, huHV⟩, by simpa using hu_notX⟩ ⟨⟨w.1, hwHV⟩, by simpa using hw_notX⟩ from huw)).trans hreach⟩
        · have hwBall : w.1 ∈ CB.B_all := by
            rcases hHV_cov w.1 with h1 | h2
            · exact (hwHV h1).elim
            · exact h2
          exact ⟨⟨u.1, huHV⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.1, htouch_Bhi u.1 huHV w.1 hwBall huw, huw⟩,
            hu_notX, SimpleGraph.Reachable.refl _⟩
    exact hwalk p q.2 hb₀_notHV
  obtain ⟨Ps, hPsLen, hPsNd, hPsCov, hPsPr⟩ :=
    goodEndpoint_pathCover H hpart (k := 2) (by omega) hαH (fun J _ hJ => hαH J hJ) hnoSep
  exact ⟨hHV_disj, hHV_cov, Ps, hPsLen, hPsNd, hPsCov, fun P hP => by
    obtain ⟨hPne, hPch, hPh, hPl⟩ := hPsPr P hP
    exact ⟨hPne, hPch, (Finset.mem_filter.mp hPh).2, (Finset.mem_filter.mp hPl).2⟩⟩

private lemma case7_clean_1cluster_assembly (C : C7Ctx α)
    (hno2L : ∀ v : α, v ∉ C.I → (C.M v ∩ C.L).card ≤ 1)
    (hBhi_ne : ∀ b ∈ C.L, (C.Bhi b).Nonempty)
    (h1cl : ∀ b₁ ∈ C.L, ∀ b₂ ∈ C.L, b₁ ≠ b₂ → ∀ z₁ ∈ C.B3 b₁, ∀ z₂ ∈ C.B3 b₂, C.G.Adj z₁ z₂)
    (hnoS1S2K : ∀ b ∈ C.L, ∀ u ∈ C.S1 b, ∀ q ∈ C.S2K, ¬C.G.Adj u q)
    (hS1_join_B3 : ∀ b ∈ C.L3, ∀ u ∈ C.S1 b, ∀ z ∈ C.B3 b, C.G.Adj u z) :
    HasHamiltonianPath C.G := by
  classical
  let CB : CoreBlocks (β := α) C.G := C.case7_build_coreBlocks hno2L hBhi_ne h1cl hnoS1S2K hS1_join_B3
  let H_V : Finset α := C.K ∪ C.SK
  obtain ⟨k₀, hk₀, _, _, _, _⟩ := C.hK_pair
  have : Nonempty α := ⟨k₀⟩
  have hk₀_HV : k₀ ∈ H_V := Finset.mem_union_left _ hk₀
  obtain ⟨hHV_disj, hHV_cov, Ps, hPsLen, hPsNd, hPsCov, hPsPr⟩ :=
    C.case7_assembly_pathCover hno2L hBhi_ne h1cl hnoS1S2K hS1_join_B3
  have finish_t1 : ∀ (R : List α) (hR : R ≠ []),
      R.Nodup → R.IsChain C.G.Adj → (∀ z, z ∈ R ↔ z ∈ H_V) →
      (∃ x ∈ CB.B_hi, C.G.Adj (R.getLast hR) x) → HasHamiltonianPath C.G := by
    intro R hR hRnd hRch hRcov ⟨x₁, hx₁hi, hRx₁⟩
    obtain ⟨b₁, hb₁L, hx₁B⟩ := Finset.mem_biUnion.mp hx₁hi
    obtain ⟨P_B, hPB, hPBnd, hPBch, hPBcov, hPBh⟩ := CB.ham_path_B_all_pin1 hb₁L hx₁B
    have hWnd : (R ++ P_B).Nodup := List.nodup_append.mpr ⟨hRnd, hPBnd, fun a ha b hb hab => by
      subst hab; exact Finset.disjoint_left.mp hHV_disj ((hRcov a).mp ha) ((hPBcov a).mp hb)⟩
    have hWch : (R ++ P_B).IsChain C.G.Adj := isChain_append_adj_of hRch hPBch fun _ _ => by
      rw [hPBh]; exact hRx₁
    have hWcov : ∀ v : α, v ∈ R ++ P_B := fun v => List.mem_append.mpr <|
      (hHV_cov v).imp (hRcov v).mpr (hPBcov v).mpr
    exact hasHamiltonianPath_of_chain (R ++ P_B) hWnd hWch hWcov
  have hisChain_map_val : ∀ (L : List ↥(H_V : Set α)),
      L.IsChain (C.G.induce (H_V : Set α)).Adj → (L.map Subtype.val).IsChain C.G.Adj := by
    intro L; induction L with
    | nil => intro _; exact List.isChain_nil
    | cons a t ih =>
      cases t with
      | nil => intro _; exact List.isChain_singleton _
      | cons b t' =>
        intro h
        have ⟨hab, htail⟩ := List.isChain_cons_cons.mp h
        exact List.isChain_cons_cons.mpr ⟨hab, ih htail⟩
  match Ps with
  | [] =>
    exfalso
    exact List.not_mem_nil (hPsCov ⟨k₀, hk₀_HV⟩)
  | [R₁] =>
    obtain ⟨hR1, hR1ch, _, hR1l⟩ := hPsPr R₁ List.mem_cons_self
    let R₁' : List α := R₁.map Subtype.val
    have hR1'ne : R₁' ≠ [] := fun h => hR1 (List.map_eq_nil_iff.mp h)
    have hR1'nd : R₁'.Nodup := (by simpa using hPsNd : R₁.Nodup).map Subtype.val_injective
    have hR1'ch : R₁'.IsChain C.G.Adj := hisChain_map_val R₁ hR1ch
    have hR1'cov : ∀ z, z ∈ R₁' ↔ z ∈ H_V := fun z => by
      constructor
      · intro hz; obtain ⟨u, _, rfl⟩ := List.mem_map.mp hz; exact u.2
      · intro hz; exact List.mem_map.mpr ⟨⟨z, hz⟩, by simpa using hPsCov ⟨z, hz⟩, rfl⟩
    have hR1'last : R₁'.getLast hR1'ne = (R₁.getLast hR1).1 := List.getLast_map ..
    exact finish_t1 R₁' hR1'ne hR1'nd hR1'ch hR1'cov (by rw [hR1'last]; exact hR1l)
  | [R₁, R₂] =>
    obtain ⟨hR1, hR1ch, _, hR1l⟩ := hPsPr R₁ List.mem_cons_self
    obtain ⟨hR2, hR2ch, hR2h, hR2l⟩ := hPsPr R₂ (List.mem_cons_of_mem _ List.mem_cons_self)
    let R₁' : List α := R₁.map Subtype.val
    let R₂' : List α := R₂.map Subtype.val
    have hR1'ne : R₁' ≠ [] := fun h => hR1 (List.map_eq_nil_iff.mp h)
    have hR2'ne : R₂' ≠ [] := fun h => hR2 (List.map_eq_nil_iff.mp h)
    have hR12nd : (R₁' ++ R₂').Nodup := by
      have hflat : (R₁ ++ R₂).Nodup := by simpa using hPsNd
      rw [← List.map_append]
      exact hflat.map Subtype.val_injective
    have ⟨hR1'nd, hR2'nd, hR12disj⟩ := List.nodup_append.mp hR12nd
    have hR1'ch : R₁'.IsChain C.G.Adj := hisChain_map_val R₁ hR1ch
    have hR2'ch : R₂'.IsChain C.G.Adj := hisChain_map_val R₂ hR2ch
    have hR12cov : ∀ z, z ∈ R₁' ++ R₂' ↔ z ∈ H_V := fun z => by
      constructor
      · intro hz
        rcases List.mem_append.mp hz with h1 | h2
        · obtain ⟨u, _, rfl⟩ := List.mem_map.mp h1; exact u.2
        · obtain ⟨u, _, rfl⟩ := List.mem_map.mp h2; exact u.2
      · intro hz
        have hm : (⟨z, hz⟩ : ↥(H_V : Set α)) ∈ R₁ ++ R₂ := by simpa using hPsCov ⟨z, hz⟩
        rcases List.mem_append.mp hm with h1 | h2
        · exact List.mem_append_left _ (List.mem_map.mpr ⟨⟨z, hz⟩, h1, rfl⟩)
        · exact List.mem_append_right _ (List.mem_map.mpr ⟨⟨z, hz⟩, h2, rfl⟩)
    let v₁ : α := R₁'.getLast hR1'ne
    let u₂ : α := R₂'.head hR2'ne
    have hv1_eq : v₁ = (R₁.getLast hR1).1 := List.getLast_map ..
    have hu2_eq : u₂ = (R₂.head hR2).1 := List.head_map ..
    have hv1_HV : v₁ ∈ H_V := by rw [hv1_eq]; exact (R₁.getLast hR1).2
    have hu2_HV : u₂ ∈ H_V := by rw [hu2_eq]; exact (R₂.head hR2).2
    have hv1u2_ne : v₁ ≠ u₂ := hR12disj v₁ (List.getLast_mem hR1'ne) u₂ (List.head_mem hR2'ne)
    by_cases hv1u2 : C.G.Adj v₁ u₂
    · have hne12 : R₁' ++ R₂' ≠ [] := List.append_ne_nil_of_right_ne_nil R₁' hR2'ne
      have hch12 : (R₁' ++ R₂').IsChain C.G.Adj := isChain_append_adj_of hR1'ch hR2'ch fun _ _ => hv1u2
      have hlast12 : (R₁' ++ R₂').getLast hne12 = (R₂.getLast hR2).1 := by
        rw [List.getLast_append_of_ne_nil hne12 hR2'ne]; exact List.getLast_map ..
      exact finish_t1 (R₁' ++ R₂') hne12 hR12nd hch12 hR12cov (by rw [hlast12]; exact hR2l)
    · obtain ⟨x₁₀, hx10hi, hv1x10⟩ := hR1l
      obtain ⟨x₂₀, hx20hi, hu2x20⟩ := hR2h
      have hv1x10' : C.G.Adj v₁ x₁₀ := by rw [hv1_eq]; exact hv1x10
      have hu2x20' : C.G.Adj u₂ x₂₀ := by rw [hu2_eq]; exact hu2x20
      have hex_pair : ∃ x₁ ∈ CB.B_hi, ∃ x₂ ∈ CB.B_hi, x₁ ≠ x₂ ∧ C.G.Adj v₁ x₁ ∧ C.G.Adj x₂ u₂ := by
        by_cases hxx : x₁₀ ≠ x₂₀
        · exact ⟨x₁₀, hx10hi, x₂₀, hx20hi, hxx, hv1x10', hu2x20'.symm⟩
        · push Not at hxx; subst hxx
          obtain ⟨b₁, hb₁L, hxB⟩ := Finset.mem_biUnion.mp hx10hi
          by_cases hex : ∃ y ∈ CB.B_hi, y ≠ x₁₀ ∧ (C.G.Adj v₁ y ∨ C.G.Adj u₂ y)
          · obtain ⟨y, hyhi, hyx, hv1y | hu2y⟩ := hex
            · exact ⟨y, hyhi, x₁₀, hx10hi, hyx, hv1y, hu2x20'.symm⟩
            · exact ⟨x₁₀, hx10hi, y, hyhi, hyx.symm, hv1x10', hu2y.symm⟩
          · exfalso
            push Not at hex
            obtain ⟨b', hb'L3, hb'1⟩ := C.hL3_other b₁
            have hb' := C.hL3_sub hb'L3
            obtain ⟨z', hz'⟩ := (C.mem_L3.mp hb'L3).2
            have hz'hi : z' ∈ CB.B_hi := Finset.mem_biUnion.mpr ⟨b', hb', Finset.mem_union_left _ hz'⟩
            have hz'x : z' ≠ x₁₀ := fun h => C.hBhi_not_adj_L hb₁L hxB hb' hb'1 (h ▸ C.hB3_adj_b hz')
            have hv1nz' : ¬C.G.Adj v₁ z' := (hex z' hz'hi hz'x).1
            have hu2nz' : ¬C.G.Adj u₂ z' := (hex z' hz'hi hz'x).2
            have hv1SK : v₁ ∈ C.SK := by
              rcases Finset.mem_union.mp hv1_HV with hK | hSK
              · exact (hv1nz' (C.hB3_adj_K hz' hK).symm).elim
              · exact hSK
            have hu2SK : u₂ ∈ C.SK := by
              rcases Finset.mem_union.mp hu2_HV with hK | hSK
              · exact (hu2nz' (C.hB3_adj_K hz' hK).symm).elim
              · exact hSK
            exact no_fork6 C.ht5 (C.hBhi_adj_b hxB) hv1x10'.symm hu2x20'.symm
              (C.inv_Bhi_complete_multipartite hBhi_ne h1cl hb₁L hb' hb'1.symm hxB (Finset.mem_union_left _ hz'))
              (C.hB3_adj_b hz')
              (fun h => C.hSK_not_adj_L hv1SK hb₁L h.symm) (fun h => C.hSK_not_adj_L hu2SK hb₁L h.symm) hv1u2
              (fun h => C.hB3_not_adj_L hz' hb₁L hb'1.symm h.symm) hv1nz' hu2nz'
              (C.hBhi_not_adj_L hb₁L hxB hb' hb'1) (C.hI_not_adj (C.hL_sub hb₁L) (C.hL_sub hb'))
              (C.hSK_not_adj_L hv1SK hb') (C.hSK_not_adj_L hu2SK hb')
              (fun h => (C.mem_SK.mp hv1SK).1 (h ▸ C.hL_sub hb₁L))
              (fun h => (C.mem_SK.mp hu2SK).1 (h ▸ C.hL_sub hb₁L)) hv1u2_ne
      obtain ⟨x₁, hx₁hi, x₂, hx₂hi, hx12, hv1x1, hx2u2⟩ := hex_pair
      obtain ⟨b₁, hb₁L, hx₁B⟩ := Finset.mem_biUnion.mp hx₁hi
      obtain ⟨b₂, hb₂L, hx₂B⟩ := Finset.mem_biUnion.mp hx₂hi
      obtain ⟨P_B, hPB, hPBnd, hPBch, hPBcov, hPBh, hPBl⟩ := CB.ham_path_B_all_pin2 hb₁L hb₂L hx₁B hx₂B hx12
      have hR1PB_nd : (R₁' ++ P_B).Nodup := List.nodup_append.mpr ⟨hR1'nd, hPBnd, fun a ha b hb hab => by
        subst hab
        exact Finset.disjoint_left.mp hHV_disj ((hR12cov a).mp (List.mem_append_left _ ha)) ((hPBcov a).mp hb)⟩
      have hWnd : ((R₁' ++ P_B) ++ R₂').Nodup := List.nodup_append.mpr ⟨hR1PB_nd, hR2'nd, fun a ha b hb hab => by
        subst hab
        rcases List.mem_append.mp ha with h1 | hB
        · exact hR12disj a h1 a hb rfl
        · exact Finset.disjoint_left.mp hHV_disj ((hR12cov a).mp (List.mem_append_right _ hb)) ((hPBcov a).mp hB)⟩
      have hR1PB_ch : (R₁' ++ P_B).IsChain C.G.Adj := isChain_append_adj_of hR1'ch hPBch fun _ _ => by
        rw [hPBh]; exact hv1x1
      have hWch : ((R₁' ++ P_B) ++ R₂').IsChain C.G.Adj := isChain_append_adj_of hR1PB_ch hR2'ch fun hne _ => by
        rw [List.getLast_append_of_ne_nil hne hPB, hPBl]; exact hx2u2
      have hWcov : ∀ v : α, v ∈ (R₁' ++ P_B) ++ R₂' := fun v => by
        rcases hHV_cov v with hH | hB
        · rcases List.mem_append.mp ((hR12cov v).mpr hH) with h1 | h2
          · exact List.mem_append_left _ (List.mem_append_left _ h1)
          · exact List.mem_append_right _ h2
        · exact List.mem_append_left _ (List.mem_append_right _ ((hPBcov v).mpr hB))
      exact hasHamiltonianPath_of_chain ((R₁' ++ P_B) ++ R₂') hWnd hWch hWcov
  | _ :: _ :: _ :: _ =>
    exfalso; simp at hPsLen

end C7Ctx

/-- **Case 7 (`m = 3`, 2-Core at `|I| ≥ 6`)**: A vertex-minimal `3`-connected graph `G` with
`largestInducedTreeSize G ≤ 5` and a maximum independent set `I` (`|I| ≥ 6`) satisfying
`∀ x ∉ I, |M(x)| ≤ 3`, a `2`-core `K ⊆ I` (`|K| = 2`), `2 ≤ |ℱ₃|`, and `∀ A ∈ ℱ₃, K ⊆ A`,
admits a Hamiltonian path. -/
theorem k3_case7_hasHamiltonianPath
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
    (K : Finset α) (hKI : K ⊆ I) (hK2 : K.card = 2)
    (hF3_ge2 : 2 ≤ (((Finset.univ \ I).filter (fun x => (indepNbhd G I x).card = 3)).image (indepNbhd G I)).card)
    (hKall : ∀ A ∈ ((Finset.univ \ I).filter (fun x => (indepNbhd G I x).card = 3)).image (indepNbhd G I), K ⊆ A) :
    HasHamiltonianPath G := by
  let C : C7Ctx α := ⟨G, h3, ht5, hmin, I, hIind, hImax, hI6, hle3, K, hKI, hK2, hF3_ge2, hKall⟩
  by_cases hK1 : ∃ b₁ ∈ C.L3, ∃ b₂ ∈ C.L3, b₁ ≠ b₂ ∧ (C.S2L b₁ b₂).Nonempty
  · obtain ⟨b₁, hb₁, b₂, hb₂, h12, x, hx⟩ := hK1
    exact C.case7_kill1_twoCoreLeaf hb₁ hb₂ h12 hx
  have hnoK1 : ∀ b₁ ∈ C.L3, ∀ b₂ ∈ C.L3, b₁ ≠ b₂ → C.S2L b₁ b₂ = ∅ := by
    intro b₁ hb₁ b₂ hb₂ h12
    rw [← Finset.not_nonempty_iff_eq_empty]
    exact fun hne => hK1 ⟨b₁, hb₁, b₂, hb₂, h12, hne⟩
  by_cases hK2' : ∃ bStar ∈ C.L3, ∃ c ∈ C.L, c ∉ C.L3 ∧ (C.S2L bStar c).Nonempty
  · obtain ⟨bStar, hbStar, c, hcL, hcnotL3, y₀, hy₀⟩ := hK2'
    exact C.case7_kill2_extraS2Fan hnoK1 hbStar hcL hcnotL3 hy₀
  have hno2L : ∀ v : α, v ∉ C.I → (C.M v ∩ C.L).card ≤ 1 := by
    intro v hvI
    by_contra hgt
    obtain ⟨_, _, b₁, hb₁, b₂, hb₂, h12, hvM⟩ := C.k3_twoCore_propagation hvI (by omega)
    have hvS : v ∈ C.S2L b₁ b₂ := C.mem_S2L.mpr ⟨hvI, hvM⟩
    by_cases hb₂L3 : b₂ ∈ C.L3
    · rw [hnoK1 b₁ hb₁ b₂ hb₂L3 h12] at hvS
      exact Finset.notMem_empty v hvS
    · exact hK2' ⟨b₁, hb₁, b₂, hb₂, hb₂L3, v, hvS⟩
  by_cases hK3 : ∃ c ∈ C.L, C.Bhi c = ∅
  · obtain ⟨c, hcL, hce⟩ := hK3
    exact C.case7_kill3_pureS1 hno2L hcL hce
  have hBhi_ne : ∀ b ∈ C.L, (C.Bhi b).Nonempty := by
    intro b hbL
    rw [Finset.nonempty_iff_ne_empty]
    exact fun h => hK3 ⟨b, hbL, h⟩
  by_cases hK4 : ∃ b₁ ∈ C.L, ∃ b₂ ∈ C.L, b₁ ≠ b₂ ∧ ∃ z₁ ∈ C.B3 b₁, ∃ z₂ ∈ C.B3 b₂, ¬C.G.Adj z₁ z₂
  · obtain ⟨b₁, hb₁, b₂, hb₂, h12, z₁, hz₁, z₂, hz₂, hn12⟩ := hK4
    exact C.case7_kill4_twoCluster hno2L hBhi_ne hb₁ hb₂ h12 hz₁ hz₂ hn12
  have h1cl : ∀ b₁ ∈ C.L, ∀ b₂ ∈ C.L, b₁ ≠ b₂ → ∀ z₁ ∈ C.B3 b₁, ∀ z₂ ∈ C.B3 b₂, C.G.Adj z₁ z₂ := by
    intro b₁ hb₁ b₂ hb₂ h12 z₁ hz₁ z₂ hz₂
    by_contra hn
    exact hK4 ⟨b₁, hb₁, b₂, hb₂, h12, z₁, hz₁, z₂, hz₂, hn⟩
  by_cases hK5 : ∃ bStar ∈ C.L, ∃ u ∈ C.S1 bStar, ∃ q ∈ C.S2K, C.G.Adj u q
  · obtain ⟨bStar, hbStar, u, hu, q, hq, huq⟩ := hK5
    exact C.case7_kill5_s1_adj_s2K hno2L hBhi_ne h1cl hbStar hu hq huq
  have hnoS1S2K : ∀ b ∈ C.L, ∀ u ∈ C.S1 b, ∀ q ∈ C.S2K, ¬C.G.Adj u q :=
    fun b hb u hu q hq huq => hK5 ⟨b, hb, u, hu, q, hq, huq⟩
  by_cases hK6 : ∃ bStar ∈ C.L3, ∃ u ∈ C.S1 bStar, ∃ zStar ∈ C.B3 bStar, ¬C.G.Adj u zStar
  · obtain ⟨bStar, hbStar, u, hu, zStar, hzStar, hnuz⟩ := hK6
    exact C.case7_kill6_s1_miss_B3 hno2L hBhi_ne h1cl hnoS1S2K hbStar hu hzStar hnuz
  have hS1_join_B3 : ∀ b ∈ C.L3, ∀ u ∈ C.S1 b, ∀ z ∈ C.B3 b, C.G.Adj u z := by
    intro b hb u hu z hz
    by_contra hn
    exact hK6 ⟨b, hb, u, hu, z, hz, hn⟩
  exact C.case7_clean_1cluster_assembly hno2L hBhi_ne h1cl hnoS1S2K hS1_join_B3

end WOW199
