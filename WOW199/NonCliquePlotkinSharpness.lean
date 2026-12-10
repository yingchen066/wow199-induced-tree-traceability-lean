/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import WOW199.Defs
public import WOW199.UniversalToughness
public import Mathlib.Tactic.Linarith

/-!
# Universal Non-Clique Component Bounds & Sharpness of General-Separator Toughness

This file proves two complementary general-graph all-`κ` results establishing the exact
dichotomy between clique separators and non-clique separators in WOWII Conjecture 199:

## Part 1: Universal Non-Clique Component Branch Bound & 1-Toughness Upgrades (All `κ ≥ 1`)
- `nonClique_component_nbhd_bound`: For **every** connected WOWII #199 graph `G`, **every**
  separator `S ⊆ V(G)`, and **every** `x ∈ S`,
  $$|M_S(x)| + |\{C \in M_S(x) : \neg \mathrm{IsClique}(C)\}| \le \kappa(G) + 1.$$
- `one_tough_of_all_nonClique_components`: If `S ≠ ∅` and **no** component of `G - S` is a
  clique, then `c(G - S) ≤ |S|` (1-tough!).
- `scattering_one_small_cut_all_cliques`: If `1 ≤ |S| < 2κ(G)` and `c(G - S) = |S| + 1`, then
  **every** connected component of `G - S` is a **clique**!

## Part 2: Infinite Cycle-Blowup Family `cycleBlowupTrap L t m` & Refutation of Sub-Unit Slope
While every clique separator `K` satisfies `2 c(G - K) ≤ |K| + 2κ(G) + 1` (slope `1/2`,
`WOW199.cliqueSeparator_plotkin_bound`), we prove that **no** slope strictly less than `1`
can hold for general non-clique separators `S`:
- `cycleBlowupTrap L t m`: for `L ≥ 5, t ≥ 1, m ≥ 1`, `G[S] = C_L[K_t]` and
  `G - S = I_0 ⊔ ... ⊔ I_{L-1}` (`|I_i| = m`, each vertex in `I_i` joined to `V_i ∪ V_{i+1}`).
- `cycleBlowupTrap_kappa_eq`: `vertexConnectivity (cycleBlowupTrap L t m) = 2 * t`.
- `cycleBlowupTrap_tree_le`: `largestInducedTreeSize (cycleBlowupTrap L t m) ≤ (L - 1) + 2 * m`.
- `cycleBlowupTrap_wow199`: satisfies `tree(G) - 2 ≤ κ(G)` whenever `L - 1 + 2 * m ≤ 2 * t + 2`.
- `not_universal_cliquePlotkin_general_sep`: explicit 115-vertex WOWII #199 graph
  (`C_5(12; 11)`, `κ = 24, tree ≤ 26`) with `|S| = 60, c(G - S) = 55` violating
  `2 c(G - S) ≤ |S| + 2κ(G) + 1` (`110 > 109`).
- `not_universal_sublinear_toughness`: for **every** rational slope `p / q < 1` and **every**
  `C : ℕ`, there exists a connected WOWII #199 graph `G` and separator `S` with
  `q * c(G - S) > p * |S| + q * C * κ(G)`, proving that Universal Toughness (`c(G - S) ≤ |S| + 1`,
  slope `1`) is asymptotically sharp and that the `disjNonAdjPairs G S` defect term in
  `generalSeparator_plotkin_bound` cannot be dropped.
-/

@[expose] public section

namespace WOW199

open SimpleGraph

/-! ### Part 1: Universal Non-Clique Component Branch Bound (All `κ ≥ 1`) -/

section NonCliqueComponents

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Any non-clique connected component `c` of `G - S` touched by `x ∈ S` yields a 2-vertex
induced branch `{u₁, u₂} ⊆ c` attached to `x`: either a cherry `u₁ - x - u₂` (`u₁ ≁ u₂`) or a
pendant path `x - u₁ - u₂` (`x ≁ u₂`). -/
private lemma exists_two_vertex_branch_of_not_isClique
    {G : SimpleGraph α} {S : Finset α} {x : α}
    (c : (G.induce ((S : Set α)ᶜ)).ConnectedComponent)
    (htouch : ∃ v : α, ∃ hv : v ∉ S, (G.induce ((S : Set α)ᶜ)).connectedComponentMk ⟨v, hv⟩ = c ∧
      G.Adj x v)
    (hnc : ¬ G.IsClique {v : α | ∃ hv : v ∉ S,
      (G.induce ((S : Set α)ᶜ)).connectedComponentMk ⟨v, hv⟩ = c}) :
    ∃ (u₁ u₂ : α) (hu₁ : u₁ ∉ S) (hu₂ : u₂ ∉ S),
      u₁ ≠ u₂ ∧
      (G.induce ((S : Set α)ᶜ)).connectedComponentMk ⟨u₁, hu₁⟩ = c ∧
      (G.induce ((S : Set α)ᶜ)).connectedComponentMk ⟨u₂, hu₂⟩ = c ∧
      G.Adj x u₁ ∧
      ((G.Adj x u₂ ∧ ¬ G.Adj u₁ u₂) ∨ (¬ G.Adj x u₂ ∧ G.Adj u₁ u₂)) := by
  classical
  let H := G.induce ((S : Set α)ᶜ)
  obtain ⟨a, haS, hac, hxa⟩ := htouch
  by_cases hall : ∀ v : α, ∀ hv : v ∉ S, H.connectedComponentMk ⟨v, hv⟩ = c → G.Adj x v
  · -- Every vertex in `c` is adjacent to `x`; non-clique gives two non-adjacent vertices in `c`.
    unfold SimpleGraph.IsClique Set.Pairwise at hnc
    push Not at hnc
    obtain ⟨u₁, ⟨hu₁S, hu₁c⟩, u₂, ⟨hu₂S, hu₂c⟩, hne, hnadj⟩ := hnc
    exact ⟨u₁, u₂, hu₁S, hu₂S, hne, hu₁c, hu₂c, hall u₁ hu₁S hu₁c, Or.inl ⟨hall u₂ hu₂S hu₂c, hnadj⟩⟩
  · -- Some `w ∈ c` is NOT adjacent to `x`; walk from `a` to `w` in `H` to find the transition edge!
    push Not at hall
    obtain ⟨w, hwS, hwc, hnxw⟩ := hall
    have hreach : H.Reachable ⟨a, haS⟩ ⟨w, hwS⟩ :=
      SimpleGraph.ConnectedComponent.exact (hac.trans hwc.symm)
    obtain ⟨p⟩ := hreach
    have hfind : ∀ {y z : {v : α // v ∉ S}} (q : H.Walk y z),
        H.connectedComponentMk y = c → G.Adj x y.1 → ¬ G.Adj x z.1 →
        ∃ u₁ u₂ : {v : α // v ∉ S},
          u₁ ≠ u₂ ∧ H.connectedComponentMk u₁ = c ∧ H.connectedComponentMk u₂ = c ∧
          G.Adj x u₁.1 ∧ ¬ G.Adj x u₂.1 ∧ G.Adj u₁.1 u₂.1 := by
      intro y z q
      induction q with
      | nil => intro _ h1 h2; exact (h2 h1).elim
      | @cons y mid z hymid _ ih =>
        intro hyc hxy hnxz
        have hmidc : H.connectedComponentMk mid = c :=
          (SimpleGraph.ConnectedComponent.sound (Adj.reachable hymid)).symm.trans hyc
        by_cases hxmid : G.Adj x mid.1
        · exact ih hmidc hxmid hnxz
        · exact ⟨y, mid, H.ne_of_adj hymid, hyc, hmidc, hxy, hxmid, hymid⟩
    obtain ⟨u₁, u₂, hne, hu₁c, hu₂c, hxu₁, hnxu₂, hu₁u₂⟩ := hfind p hac hxa hnxw
    exact ⟨u₁.1, u₂.1, u₁.2, u₂.2, fun h => hne (Subtype.ext h), hu₁c, hu₂c, hxu₁,
      Or.inr ⟨hnxu₂, hu₁u₂⟩⟩

/-- Helper: in any cycle `p` (`p.IsCycle`), no vertex of degree `≤ 1` in `GT` can appear on `p`. -/
private lemma not_mem_cycle_of_unique_neighbor {β : Type*} [DecidableEq β] {GT : SimpleGraph β}
    {a : β} {p : GT.Walk a a} (hp : p.IsCycle) {v u : β}
    (hdeg1 : ∀ w : β, GT.Adj v w → w = u) : v ∉ p.support := by
  intro hv
  -- Rotate the cycle to start at `v`: then `p'` is a cycle from `v` to `v` of length `≥ 3`,
  -- whose second vertex and second-to-last vertex are distinct neighbors of `v`!
  let p' := p.rotate v hv
  have hp' : p'.IsCycle := hp.rotate hv
  have hlen3 : 3 ≤ p'.length := hp'.three_le_length
  cases h1 : p' with
  | nil => simp [h1] at hlen3
  | @cons _ w₁ _ hvw₁ q =>
    have hw₁_eq : w₁ = u := hdeg1 w₁ hvw₁
    -- The penultimate vertex of `p'` (last edge of `q` into `v`) is also a neighbor of `v`.
    cases h2 : q with
    | nil => simp [h1, h2] at hlen3
    | @cons _ w₂ _ hw₁w₂ r =>
      -- `q` has length `≥ 2`, so its `reverse` starts with an edge `v ~ w_last`!
      have hne_q : ¬ q.Nil := by simp [h2]
      have hrev_len : q.reverse.length = q.length := Walk.length_reverse q
      cases hrev : q.reverse with
      | nil =>
        have : q.length = 0 := by rw [← hrev_len, hrev]; rfl
        simp [h2] at this
      | @cons _ w_last _ hvw_last r' =>
        have hw_last_eq : w_last = u := hdeg1 w_last hvw_last
        -- In `p' = cons hvw₁ q`, the edge `s(v, w₁)` is the first edge and `s(w_last, v)` is the last edge!
        -- Wait: since `p'` is a trail (`p'.edges.Nodup`), its first and last edges are DISTINCT!
        have hedges_nd : p'.edges.Nodup := hp'.isTrail.edges_nodup
        rw [h1] at hedges_nd
        simp only [Walk.edges_cons, List.nodup_cons] at hedges_nd
        have hmem_last : s(w_last, v) ∈ q.edges := by
          have hmem_rev : s(v, w_last) ∈ q.reverse.edges := by
            rw [hrev]; simp
          rw [Walk.edges_reverse, List.mem_reverse] at hmem_rev
          simpa [Sym2.eq_swap] using hmem_rev
        have heq_edge : s(w_last, v) = s(v, w₁) := by
          rw [hw₁_eq, hw_last_eq, Sym2.eq_swap]
        exact hedges_nd.1 (heq_edge ▸ hmem_last)

/-- **UNIVERSAL NON-CLIQUE COMPONENT BRANCH BOUND (ALL `κ ≥ 1`)**:
For **every** finite WOWII #199 graph `G`, **every** separator `S ⊆ V(G)`, and **every**
`x ∈ S`, the number of components of `G - S` touched by `x` PLUS the number of *non-clique*
components touched by `x` is at most `vertexConnectivity G + 1`! -/
theorem nonClique_component_nbhd_bound
    (G : SimpleGraph α)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (S : Finset α) (x : α) (hxS : x ∈ S) :
    open scoped Classical in
    (compNbhd G S x).card +
      ((compNbhd G S x).filter (fun c =>
        ¬ G.IsClique {v : α | ∃ hv : v ∉ S,
          (G.induce ((S : Set α)ᶜ)).connectedComponentMk ⟨v, hv⟩ = c})).card ≤
      vertexConnectivity G + 1 := by
  classical
  let H := G.induce ((S : Set α)ᶜ)
  let M : Finset H.ConnectedComponent := compNbhd G S x
  let NC : Finset H.ConnectedComponent := M.filter (fun c =>
    ¬ G.IsClique {v : α | ∃ hv : v ∉ S, H.connectedComponentMk ⟨v, hv⟩ = c})
  change M.card + NC.card ≤ vertexConnectivity G + 1
  -- For each `c ∈ M`, choose a 1-vertex or 2-vertex branch `B c` inside `c`.
  have hbranch : ∀ c : H.ConnectedComponent, c ∈ M →
      ∃ B : Finset α,
        B.card = (if c ∈ NC then 2 else 1) ∧
        (∀ v ∈ B, ∃ hv : v ∉ S, H.connectedComponentMk ⟨v, hv⟩ = c) ∧
        ((∃ u, B = {u} ∧ G.Adj x u) ∨
         (∃ u₁ u₂, u₁ ≠ u₂ ∧ B = {u₁, u₂} ∧ G.Adj x u₁ ∧ G.Adj x u₂ ∧ ¬ G.Adj u₁ u₂) ∨
         (∃ u₁ u₂, u₁ ≠ u₂ ∧ B = {u₁, u₂} ∧ G.Adj x u₁ ∧ ¬ G.Adj x u₂ ∧ G.Adj u₁ u₂)) := by
    intro c hcM
    have htouch : ∃ v : α, ∃ hv : v ∉ S, H.connectedComponentMk ⟨v, hv⟩ = c ∧ G.Adj x v := by
      obtain ⟨⟨v, hv⟩, hvc, hxv⟩ := mem_compNbhd.mp hcM
      exact ⟨v, hv, hvc, hxv⟩
    by_cases hcNC : c ∈ NC
    · have hnc := (Finset.mem_filter.mp hcNC).2
      obtain ⟨u₁, u₂, hu₁S, hu₂S, hne, hu₁c, hu₂c, hxu₁, hkind⟩ :=
        exists_two_vertex_branch_of_not_isClique c htouch hnc
      refine ⟨{u₁, u₂}, by simp only [hcNC, ↓reduceIte, Finset.card_pair hne], fun v hv => ?_, ?_⟩
      · rcases Finset.mem_insert.mp hv with rfl | h2
        · exact ⟨hu₁S, hu₁c⟩
        · rw [Finset.mem_singleton.mp h2]; exact ⟨hu₂S, hu₂c⟩
      · rcases hkind with ⟨hxu₂, hnadj⟩ | ⟨hnxu₂, hadj⟩
        · exact Or.inr (Or.inl ⟨u₁, u₂, hne, rfl, hxu₁, hxu₂, hnadj⟩)
        · exact Or.inr (Or.inr ⟨u₁, u₂, hne, rfl, hxu₁, hnxu₂, hadj⟩)
    · obtain ⟨u, huS, huc, hxu⟩ := htouch
      refine ⟨{u}, by simp only [hcNC, ↓reduceIte, Finset.card_singleton], fun v hv => ?_, Or.inl ⟨u, rfl, hxu⟩⟩
      rw [Finset.mem_singleton.mp hv]; exact ⟨huS, huc⟩
  let B : H.ConnectedComponent → Finset α := fun c =>
    if hc : c ∈ M then (hbranch c hc).choose else ∅
  have hB_spec : ∀ c (hc : c ∈ M),
      (B c).card = (if c ∈ NC then 2 else 1) ∧
      (∀ v ∈ B c, ∃ hv : v ∉ S, H.connectedComponentMk ⟨v, hv⟩ = c) ∧
      ((∃ u, B c = {u} ∧ G.Adj x u) ∨
       (∃ u₁ u₂, u₁ ≠ u₂ ∧ B c = {u₁, u₂} ∧ G.Adj x u₁ ∧ G.Adj x u₂ ∧ ¬ G.Adj u₁ u₂) ∨
       (∃ u₁ u₂, u₁ ≠ u₂ ∧ B c = {u₁, u₂} ∧ G.Adj x u₁ ∧ ¬ G.Adj x u₂ ∧ G.Adj u₁ u₂)) := by
    intro c hc; simp only [B, hc, ↓reduceDIte]; exact (hbranch c hc).choose_spec
  let U : Finset α := M.biUnion B
  let T : Finset α := insert x U
  have hx_notU : x ∉ U := by
    intro hxU
    rcases Finset.mem_biUnion.mp hxU with ⟨c, hcM, hxc⟩
    obtain ⟨hv, _⟩ := (hB_spec c hcM).2.1 x hxc
    exact hv hxS
  have hB_disj : Set.PairwiseDisjoint (M : Set H.ConnectedComponent) B := by
    intro c₁ hc₁ c₂ hc₂ hne
    refine Finset.disjoint_left.mpr (fun v hv1 hv2 => ?_)
    obtain ⟨hvS₁, hv_c1⟩ := (hB_spec c₁ hc₁).2.1 v hv1
    obtain ⟨hvS₂, hv_c2⟩ := (hB_spec c₂ hc₂).2.1 v hv2
    exact hne (hv_c1.symm.trans hv_c2)
  have hTcard : T.card = 1 + M.card + NC.card := by
    rw [Finset.card_insert_of_notMem hx_notU, Finset.card_biUnion hB_disj]
    have hsum : ∑ c ∈ M, (B c).card = ∑ c ∈ M, (if c ∈ NC then 2 else 1) :=
      Finset.sum_congr rfl (fun c hc => (hB_spec c hc).1)
    rw [hsum]
    have hsplit : ∑ c ∈ M, (if c ∈ NC then 2 else 1) =
        ∑ c ∈ M, (1 + if c ∈ NC then 1 else 0) :=
      Finset.sum_congr rfl (fun c _ => by split_ifs <;> omega)
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.sum_boole, Nat.cast_id]
    have hfil : M.filter (fun c => c ∈ NC) = NC := by
      ext c; simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨(Finset.mem_filter.mp h).1, h⟩⟩
    rw [hfil]; omega
  -- Helper: no edges between distinct `B c₁` and `B c₂`.
  have hno_cross : ∀ {c₁ c₂} (hc₁ : c₁ ∈ M) (hc₂ : c₂ ∈ M), c₁ ≠ c₂ →
      ∀ v₁ ∈ B c₁, ∀ v₂ ∈ B c₂, ¬ G.Adj v₁ v₂ := by
    intro c₁ c₂ hc₁ hc₂ hne v₁ hv₁ v₂ hv₂ hadj
    obtain ⟨h1S, h1c⟩ := (hB_spec c₁ hc₁).2.1 v₁ hv₁
    obtain ⟨h2S, h2c⟩ := (hB_spec c₂ hc₂).2.1 v₂ hv₂
    have hreach : H.Reachable ⟨v₁, h1S⟩ ⟨v₂, h2S⟩ := Adj.reachable hadj
    exact hne (h1c.symm.trans ((SimpleGraph.ConnectedComponent.sound hreach).trans h2c))
  -- Prove `GT := G.induce (T : Set α)` is a tree (`IsTree`).
  let GT := G.induce (T : Set α)
  have hxT : x ∈ T := Finset.mem_insert_self x U
  have hGT_conn : GT.Connected := by
    refine ⟨fun a b => ?_⟩
    have hto_x : ∀ y : {v : α // v ∈ T}, GT.Reachable y ⟨x, hxT⟩ := by
      intro y
      rcases Finset.mem_insert.mp y.2 with hyx | hyU
      · have hy_eq : y = ⟨x, hxT⟩ := Subtype.ext hyx
        exact hy_eq ▸ Reachable.refl _
      · rcases Finset.mem_biUnion.mp hyU with ⟨c, hcM, hyc⟩
        rcases (hB_spec c hcM).2.2 with ⟨u, hBeq, hxu⟩ |
            ⟨u₁, u₂, _, hBeq, hxu₁, hxu₂, _⟩ |
            ⟨u₁, u₂, _, hBeq, hxu₁, _, hu₁u₂⟩
        · rw [hBeq, Finset.mem_singleton] at hyc
          have hadj : GT.Adj y ⟨x, hxT⟩ := (hyc ▸ hxu).symm
          exact Adj.reachable hadj
        · rw [hBeq] at hyc
          rcases Finset.mem_insert.mp hyc with hy1 | h2
          · have hadj : GT.Adj y ⟨x, hxT⟩ := (hy1 ▸ hxu₁).symm
            exact Adj.reachable hadj
          · rw [Finset.mem_singleton] at h2
            have hadj : GT.Adj y ⟨x, hxT⟩ := (h2 ▸ hxu₂).symm
            exact Adj.reachable hadj
        · rw [hBeq] at hyc
          have hu₁T : u₁ ∈ T := Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
            ⟨c, hcM, by rw [hBeq]; simp⟩)
          rcases Finset.mem_insert.mp hyc with hy1 | h2
          · have hadj : GT.Adj y ⟨x, hxT⟩ := (hy1 ▸ hxu₁).symm
            exact Adj.reachable hadj
          · rw [Finset.mem_singleton] at h2
            have h1 : GT.Adj y ⟨u₁, hu₁T⟩ := (h2 ▸ hu₁u₂).symm
            have h2' : GT.Adj ⟨u₁, hu₁T⟩ ⟨x, hxT⟩ := hxu₁.symm
            exact (Adj.reachable h1).trans (Adj.reachable h2')
    exact (hto_x a).trans (hto_x b).symm
  have hGT_acyc : GT.IsAcyclic := by
    intro a p hp
    -- First show no vertex `y ≠ x` in `T` can lie on `p`!
    have hnot_mem_other : ∀ y : {v : α // v ∈ T}, y.1 ≠ x → y ∉ p.support := by
      intro y hyx
      have hyU : y.1 ∈ U := (Finset.mem_insert.mp y.2).resolve_left hyx
      rcases Finset.mem_biUnion.mp hyU with ⟨c, hcM, hyc⟩
      -- Every `GT`-neighbor of `y` lies in `{x} ∪ B c`!
      have hnb_in : ∀ w : {v : α // v ∈ T}, GT.Adj y w → w.1 = x ∨ w.1 ∈ B c := by
        intro w hyw
        rcases Finset.mem_insert.mp w.2 with hwx | hwU
        · exact Or.inl hwx
        · rcases Finset.mem_biUnion.mp hwU with ⟨c', hc'M, hwc'⟩
          by_cases hcc' : c = c'
          · exact Or.inr (hcc' ▸ hwc')
          · exact (hno_cross hcM hc'M hcc' y.1 hyc w.1 hwc' hyw).elim
      rcases (hB_spec c hcM).2.2 with ⟨u, hBeq, _⟩ |
          ⟨u₁, u₂, _, hBeq, _, _, hnu₁u₂⟩ |
          ⟨u₁, u₂, hne, hBeq, _, hnxu₂, _⟩
      · -- `B c = {u}`: unique neighbor of `y` in `GT` is `x`!
        refine not_mem_cycle_of_unique_neighbor hp (u := ⟨x, hxT⟩) (fun w hyw => ?_)
        rcases hnb_in w hyw with hwx | hwc
        · exact Subtype.ext hwx
        · rw [hBeq, Finset.mem_singleton] at hyc hwc
          have h1 : G.Adj y.1 w.1 := hyw
          rw [hyc, hwc] at h1
          exact (G.loopless.irrefl u h1).elim
      · -- `B c = {u₁, u₂}` with `u₁ ≁ u₂`: unique neighbor of `y` in `GT` is `x`!
        refine not_mem_cycle_of_unique_neighbor hp (u := ⟨x, hxT⟩) (fun w hyw => ?_)
        rcases hnb_in w hyw with hwx | hwc
        · exact Subtype.ext hwx
        · rw [hBeq] at hyc hwc
          have h1 : G.Adj y.1 w.1 := hyw
          rcases Finset.mem_insert.mp hyc with hy1 | hy2 <;>
          rcases Finset.mem_insert.mp hwc with hw1 | hw2
          · rw [hy1, hw1] at h1; exact (G.loopless.irrefl _ h1).elim
          · rw [Finset.mem_singleton] at hw2; rw [hy1, hw2] at h1; exact (hnu₁u₂ h1).elim
          · rw [Finset.mem_singleton] at hy2; rw [hy2, hw1] at h1; exact (hnu₁u₂ h1.symm).elim
          · rw [Finset.mem_singleton] at hy2 hw2
            rw [hy2, hw2] at h1; exact (G.loopless.irrefl _ h1).elim
      · -- `B c = {u₁, u₂}` with `x ≁ u₂`: `u₂` has unique neighbor `u₁`, and `u₁`'s only neighbors are `x` and `u₂`!
        have hu₁T : u₁ ∈ T := Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
          ⟨c, hcM, by rw [hBeq]; simp⟩)
        have hu₂T : u₂ ∈ T := Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
          ⟨c, hcM, by rw [hBeq]; simp⟩)
        have hu₂_deg1 : ∀ w : {v : α // v ∈ T}, GT.Adj ⟨u₂, hu₂T⟩ w → w = ⟨u₁, hu₁T⟩ := by
          intro w hu₂w
          have hu₂c : u₂ ∈ B c := by rw [hBeq]; simp
          have h1 : G.Adj u₂ w.1 := hu₂w
          rcases Finset.mem_insert.mp w.2 with hwx | hwU
          · rw [hwx] at h1; exact (hnxu₂ h1.symm).elim
          · rcases Finset.mem_biUnion.mp hwU with ⟨c', hc'M, hwc'⟩
            by_cases hcc' : c = c'
            · rw [← hcc', hBeq] at hwc'
              rcases Finset.mem_insert.mp hwc' with hw1 | hw2
              · exact Subtype.ext hw1
              · rw [Finset.mem_singleton] at hw2
                rw [hw2] at h1; exact (G.loopless.irrefl u₂ h1).elim
            · exact (hno_cross hcM hc'M hcc' u₂ hu₂c w.1 hwc' hu₂w).elim
        have hu₂_not_p : (⟨u₂, hu₂T⟩ : {v : α // v ∈ T}) ∉ p.support :=
          not_mem_cycle_of_unique_neighbor hp hu₂_deg1
        rw [hBeq] at hyc
        rcases Finset.mem_insert.mp hyc with hy1 | hy2
        · -- `y = u₁`: rotate `p` to start at `y`; both its first and last edges use neighbors in `{x, u₂}`,
          -- neither can be `u₂` (not on `p`), so both equal `x`, contradicting `p.edges.Nodup`!
          intro hyp
          let p' := p.rotate y hyp
          have hp' : p'.IsCycle := hp.rotate hyp
          have hlen3 : 3 ≤ p'.length := hp'.three_le_length
          have hy_nb_x : ∀ w : {v : α // v ∈ T}, w ∈ p'.support → GT.Adj y w → w = ⟨x, hxT⟩ := by
            intro w hwp' hyw
            rcases hnb_in w hyw with hwx | hwc
            · exact Subtype.ext hwx
            · rw [hBeq] at hwc
              have h1 : G.Adj y.1 w.1 := hyw
              rcases Finset.mem_insert.mp hwc with hw1 | hw2
              · rw [hy1, hw1] at h1; exact (G.loopless.irrefl u₁ h1).elim
              · rw [Finset.mem_singleton] at hw2
                have hw_eq : w = ⟨u₂, hu₂T⟩ := Subtype.ext hw2
                rw [hw_eq] at hwp'
                exact (hu₂_not_p ((Walk.mem_support_rotate_iff p y hyp).mp hwp')).elim
          cases h1 : p' with
          | nil => simp [h1] at hlen3
          | @cons _ w₁ _ hyw₁ q =>
            have hw₁_mem : w₁ ∈ p'.support := by rw [h1]; simp
            have hw₁_eq : w₁ = ⟨x, hxT⟩ := hy_nb_x w₁ hw₁_mem hyw₁
            cases h2 : q with
            | nil => simp [h1, h2] at hlen3
            | @cons _ w₂ _ _ _ =>
              have hrev_len : q.reverse.length = q.length := Walk.length_reverse q
              cases hrev : q.reverse with
              | nil =>
                have : q.length = 0 := by rw [← hrev_len, hrev]; rfl
                simp [h2] at this
              | @cons _ w_last _ hyw_last _ =>
                have hw_last_mem : w_last ∈ p'.support := by
                  have hq : w_last ∈ q.support := by
                    have : w_last ∈ q.reverse.support := by rw [hrev]; simp
                    rwa [Walk.support_reverse, List.mem_reverse] at this
                  rw [h1]; exact List.mem_cons_of_mem _ hq
                have hw_last_eq : w_last = ⟨x, hxT⟩ := hy_nb_x w_last hw_last_mem hyw_last
                have hedges_nd : p'.edges.Nodup := hp'.isTrail.edges_nodup
                rw [h1] at hedges_nd
                simp only [Walk.edges_cons, List.nodup_cons] at hedges_nd
                have hmem_last : s(w_last, y) ∈ q.edges := by
                  have hmem_rev : s(y, w_last) ∈ q.reverse.edges := by rw [hrev]; simp
                  rw [Walk.edges_reverse, List.mem_reverse] at hmem_rev
                  simpa [Sym2.eq_swap] using hmem_rev
                have heq_edge : s(w_last, y) = s(y, w₁) := by
                  rw [hw₁_eq, hw_last_eq, Sym2.eq_swap]
                exact hedges_nd.1 (heq_edge ▸ hmem_last)
        · rw [Finset.mem_singleton] at hy2
          have hy_eq : y = ⟨u₂, hu₂T⟩ := Subtype.ext hy2
          rw [hy_eq]; exact hu₂_not_p
    -- Since `p` has length `≥ 3`, its first step `a ~ b` has `a ≠ b`, so one of `a, b` is `≠ x`!
    cases h1 : p with
    | nil => have := hp.three_le_length; simp [h1] at this
    | @cons _ b _ hab _ =>
      have hab_ne : a.1 ≠ b.1 := G.ne_of_adj hab
      by_cases ha : a.1 = x
      · exact hnot_mem_other b (by rw [← ha]; exact hab_ne.symm) (by rw [h1]; simp)
      · exact hnot_mem_other a ha (by rw [h1]; simp)
  have htree_le : T.card ≤ largestInducedTreeSize G := by
    have hbdd : BddAbove {n | ∃ s : Finset α, s.card = n ∧ (G.induce (s : Set α)).IsTree} :=
      ⟨Fintype.card α, fun n ⟨s, hsc, _⟩ => hsc ▸ Finset.card_le_univ s⟩
    exact le_csSup hbdd ⟨T, rfl, ⟨hGT_conn, hGT_acyc⟩⟩
  omega

/-- **ALL-NON-CLIQUE-COMPONENTS 1-TOUGHNESS (ALL `κ ≥ 1`)**:
In any connected WOWII #199 graph `G`, if `S ⊆ V(G)` is nonempty and **no** connected component
of `G - S` is a clique, then `c(G - S) ≤ |S|`! -/
theorem one_tough_of_all_nonClique_components [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (S : Finset α) (hSne : S.Nonempty)
    (hnoClique : ∀ c : (G.induce ((S : Set α)ᶜ)).ConnectedComponent,
      ¬ G.IsClique {v : α | ∃ hv : v ∉ S,
        (G.induce ((S : Set α)ᶜ)).connectedComponentMk ⟨v, hv⟩ = c}) :
    Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent ≤ S.card := by
  classical
  have hk_pos : 1 ≤ vertexConnectivity G := by
    by_contra h0
    have hz : vertexConnectivity G = 0 := by omega
    have h2 : 2 ≤ Fintype.card α := Fintype.one_lt_card
    unfold vertexConnectivity at hz
    simp only [show ¬ Fintype.card α ≤ 1 by omega, ↓reduceIte] at hz
    have hmem : 0 ∈ {n : ℕ | ∃ S : Finset α, S.card = n ∧
        (¬ (G.induce ((S : Set α)ᶜ)).Connected ∨ S.card = Fintype.card α - 1)} :=
      hz ▸ Nat.sInf_mem ⟨Fintype.card α - 1, Finset.univ.erase (Classical.arbitrary α),
        by simp [Finset.card_erase_of_mem], Or.inr (by simp [Finset.card_erase_of_mem])⟩
    obtain ⟨W, hW0, hWdis | hWfull⟩ := hmem
    · have hWe : W = ∅ := Finset.card_eq_zero.mp hW0
      subst hWe
      rw [Finset.coe_empty, Set.compl_empty] at hWdis
      exact hWdis (G.induceUnivIso.connected_iff.mpr hconn)
    · omega
  -- Every `x ∈ S` touches at most `κ` components (since every touched component is non-clique!).
  have hSplus_zero : (S.filter (fun x => (compNbhd G S x).card = vertexConnectivity G + 1)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hxS heq
    have hbd := nonClique_component_nbhd_bound G hκ S x hxS
    have hNC_eq : ((compNbhd G S x).filter (fun c =>
        ¬ G.IsClique {v : α | ∃ hv : v ∉ S,
          (G.induce ((S : Set α)ᶜ)).connectedComponentMk ⟨v, hv⟩ = c})).card =
        (compNbhd G S x).card := by
      congr 1; ext c; simp only [Finset.mem_filter]
      exact ⟨fun h => h.1, fun h => ⟨h, hnoClique c⟩⟩
    omega
  exact (universal_toughness G hconn hκ S).2 hSne (Or.inl (by omega))

/-- **SMALL SCATTERING-1 CUT ALL-CLIQUES THEOREM (ALL `κ ≥ 1`)**:
In **every** connected WOWII #199 graph `G`, if a nonempty separator `S` satisfies
`|S| < 2 * vertexConnectivity G` and `c(G - S) = |S| + 1`, then **every** connected component
of `G - S` is a **clique**! -/
theorem scattering_one_small_cut_all_cliques [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (S : Finset α) (hSne : S.Nonempty)
    (hSlt : S.card < 2 * vertexConnectivity G)
    (htight : Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent = S.card + 1) :
    ∀ c : (G.induce ((S : Set α)ᶜ)).ConnectedComponent,
      G.IsClique {v : α | ∃ hv : v ∉ S,
        (G.induce ((S : Set α)ᶜ)).connectedComponentMk ⟨v, hv⟩ = c} := by
  classical
  intro c₀
  by_contra hnc
  let H := G.induce ((S : Set α)ᶜ)
  have : Finite H.ConnectedComponent := Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  -- Since `c(G - S) = |S| + 1 ≥ 2`, there is another component `c₁ ≠ c₀`.
  have hSpos : 1 ≤ S.card := Finset.card_pos.mpr hSne
  have htight' : Nat.card H.ConnectedComponent = S.card + 1 := htight
  have hcard2 : 2 ≤ Fintype.card H.ConnectedComponent := by
    rw [← Nat.card_eq_fintype_card]; omega
  obtain ⟨c₁, hc₁ne⟩ : ∃ c₁ : H.ConnectedComponent, c₁ ≠ c₀ := by
    by_contra hall
    push Not at hall
    have : Fintype.card H.ConnectedComponent ≤ 1 :=
      Fintype.card_le_one_iff.mpr (fun a b => (hall a).trans (hall b).symm)
    omega
  obtain ⟨⟨v₀, hv₀S⟩, hv₀c⟩ := Quot.exists_rep c₀
  obtain ⟨⟨v₁, hv₁S⟩, hv₁c⟩ := Quot.exists_rep c₁
  -- Let `N := {x ∈ S | x touches c₀}`. Show `N` separates `v₀` from `v₁`, hence `κ ≤ N.card`.
  let N : Finset α := S.filter (fun x =>
    ∃ v : α, ∃ hv : v ∉ S, H.connectedComponentMk ⟨v, hv⟩ = c₀ ∧ G.Adj x v)
  have hN_sep : ¬ (G.induce ((N : Set α)ᶜ)).Connected := by
    intro hNconn
    have hv₀N : v₀ ∉ N := fun h => hv₀S (Finset.mem_filter.mp h).1
    have hv₁N : v₁ ∉ N := fun h => hv₁S (Finset.mem_filter.mp h).1
    obtain ⟨w⟩ := hNconn.preconnected ⟨v₀, hv₀N⟩ ⟨v₁, hv₁N⟩
    have hstay : ∀ {a b : {v : α // v ∉ N}} (p : (G.induce ((N : Set α)ᶜ)).Walk a b),
        (∃ ha : a.1 ∉ S, H.connectedComponentMk ⟨a.1, ha⟩ = c₀) →
        (∃ hb : b.1 ∉ S, H.connectedComponentMk ⟨b.1, hb⟩ = c₀) := by
      intro a b p
      induction p with
      | nil => exact id
      | @cons a z b haz _ ih =>
        rintro ⟨haS, hac⟩
        apply ih
        have hzS : z.1 ∉ S := fun hz => z.2 (Finset.mem_filter.mpr ⟨hz, a.1, haS, hac, haz.symm⟩)
        have hstep : H.Adj ⟨a.1, haS⟩ ⟨z.1, hzS⟩ := haz
        exact ⟨hzS, (SimpleGraph.ConnectedComponent.sound (Adj.reachable hstep)).symm.trans hac⟩
    obtain ⟨_, h1c0⟩ := hstay w ⟨hv₀S, hv₀c⟩
    exact hc₁ne (hv₁c.symm.trans h1c0)
  have hκ_le_N : vertexConnectivity G ≤ N.card := by
    have h2 : 2 ≤ Fintype.card α := Fintype.one_lt_card
    unfold vertexConnectivity
    simp only [show ¬ Fintype.card α ≤ 1 by omega, ↓reduceIte]
    exact Nat.sInf_le ⟨N, rfl, Or.inl hN_sep⟩
  -- Every `x ∈ N` touches non-clique `c₀`, so `x` touches at most `κ` components (NOT `κ + 1`).
  let Splus := S.filter (fun x => (compNbhd G S x).card = vertexConnectivity G + 1)
  have hdisj_SN : Disjoint Splus N := by
    refine Finset.disjoint_left.mpr (fun x hxP hxN => ?_)
    have hxS : x ∈ S := (Finset.mem_filter.mp hxP).1
    have hbd := nonClique_component_nbhd_bound G hκ S x hxS
    have hc₀M : c₀ ∈ compNbhd G S x := by
      rw [mem_compNbhd]
      obtain ⟨v, hv, hvc, hxv⟩ := (Finset.mem_filter.mp hxN).2
      exact ⟨⟨v, hv⟩, hvc, hxv⟩
    have hc₀NC : c₀ ∈ (compNbhd G S x).filter (fun c =>
        ¬ G.IsClique {v : α | ∃ hv : v ∉ S,
          (G.induce ((S : Set α)ᶜ)).connectedComponentMk ⟨v, hv⟩ = c}) :=
      Finset.mem_filter.mpr ⟨hc₀M, hnc⟩
    have hNCpos : 1 ≤ ((compNbhd G S x).filter (fun c =>
        ¬ G.IsClique {v : α | ∃ hv : v ∉ S,
          (G.induce ((S : Set α)ᶜ)).connectedComponentMk ⟨v, hv⟩ = c})).card :=
      Finset.card_pos.mpr ⟨c₀, hc₀NC⟩
    have hM_eq : (compNbhd G S x).card = vertexConnectivity G + 1 := (Finset.mem_filter.mp hxP).2
    omega
  have hSplus_lt : Splus.card < vertexConnectivity G := by
    have hsub : Splus ∪ N ⊆ S :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj_SN] at hle
    omega
  have hle := (universal_toughness G hconn hκ S).2 hSne (Or.inl hSplus_lt)
  omega

end NonCliqueComponents

/-! ### Part 2: Infinite Cycle-Blowup Refutation Family `C_L(t; m)` (Sharpness of Slope 1) -/

section CycleBlowupRefutation

/-- Vertex type of the cycle-blowup family `C_L(t; m)`:
`Sum.inl (i, a)` are vertices of clique bag `V_i` (`|V_i| = t`), and
`Sum.inr (j, b)` are independent vertices of bag `I_j` (`|I_j| = m`) adjacent to `V_j ∪ V_{j+1}`. -/
abbrev CycleTrapV (L t m : ℕ) := (Fin L × Fin t) ⊕ (Fin L × Fin m)

/-- Cyclic successor on `Fin L` (`L > 0`). -/
def cycleNext {L : ℕ} (hL : 0 < L) (i : Fin L) : Fin L :=
  ⟨(i.1 + 1) % L, Nat.mod_lt _ hL⟩

private lemma cycleNext_ne_self {L : ℕ} (hL : 2 ≤ L) (i : Fin L) :
    cycleNext (by omega : 0 < L) i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [cycleNext] at hv
  by_cases hlast : i.1 + 1 < L
  · rw [Nat.mod_eq_of_lt hlast] at hv; omega
  · have hi : i.1 + 1 = L := by omega
    rw [hi, Nat.mod_self] at hv; omega

private lemma cycleNext_injective {L : ℕ} (hL : 0 < L) : Function.Injective (cycleNext hL) := by
  intro i j hij
  have hv := congrArg Fin.val hij
  dsimp [cycleNext] at hv
  apply Fin.ext
  by_cases hi : i.1 + 1 < L <;> by_cases hj : j.1 + 1 < L
  · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hv; omega
  · have hj' : j.1 + 1 = L := by omega
    rw [Nat.mod_eq_of_lt hi, hj', Nat.mod_self] at hv; omega
  · have hi' : i.1 + 1 = L := by omega
    rw [hi', Nat.mod_self, Nat.mod_eq_of_lt hj] at hv; omega
  · omega

/-- The explicit infinite WOWII #199 non-clique-separator family `C_L(t; m)` (`L ≥ 5, t ≥ 1, m ≥ 1`). -/
def cycleBlowupTrap (L t m : ℕ) (hL : 5 ≤ L) : SimpleGraph (CycleTrapV L t m) where
  Adj u v :=
    match u, v with
    | Sum.inl (i, a), Sum.inl (j, b) =>
        (i = j ∧ a ≠ b) ∨ cycleNext (by omega) i = j ∨ cycleNext (by omega) j = i
    | Sum.inl (i, _), Sum.inr (j, _) => i = j ∨ i = cycleNext (by omega) j
    | Sum.inr (j, _), Sum.inl (i, _) => i = j ∨ i = cycleNext (by omega) j
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun u v h => by
    cases u with
    | inl p =>
      cases v with
      | inl q =>
        rcases h with ⟨h1, hne⟩ | h1 | h2
        · exact Or.inl ⟨h1.symm, hne.symm⟩
        · exact Or.inr (Or.inr h1)
        · exact Or.inr (Or.inl h2)
      | inr q => exact h
    | inr p =>
      cases v with
      | inl q => exact h
      | inr q => exact h⟩
  loopless := ⟨fun u h => by
    cases u with
    | inl p =>
      rcases h with ⟨_, hne⟩ | h1 | h2
      · exact hne rfl
      · exact cycleNext_ne_self (by omega) p.1 h1
      · exact cycleNext_ne_self (by omega) p.1 h2
    | inr p => exact h⟩

/-- Helper: cyclic distance `(j - i) mod L` on `Fin L`. -/
private def cycDist {L : ℕ} (i j : Fin L) : ℕ :=
  if i.1 ≤ j.1 then j.1 - i.1 else L + j.1 - i.1

private lemma cycDist_lt {L : ℕ} (i j : Fin L) : cycDist i j < L := by
  unfold cycDist; split_ifs <;> omega

private lemma cycDist_eq_zero_iff {L : ℕ} (i j : Fin L) : cycDist i j = 0 ↔ i = j := by
  unfold cycDist
  split_ifs with h
  · constructor
    · intro h0; exact Fin.ext (by omega)
    · rintro rfl; omega
  · constructor
    · intro h0; omega
    · rintro rfl; omega

private lemma cycDist_cycleNext {L : ℕ} (hL : 2 ≤ L) (i j : Fin L) (hne : cycleNext (by omega) j ≠ i) :
    cycDist i (cycleNext (by omega) j) = cycDist i j + 1 := by
  have hval : (cycleNext (by omega) j).1 = (j.1 + 1) % L := rfl
  have hne' : (j.1 + 1) % L ≠ i.1 := fun h => hne (Fin.ext h)
  unfold cycDist
  rw [hval]
  by_cases hj : j.1 + 1 < L
  · rw [Nat.mod_eq_of_lt hj] at hne' ⊢
    split_ifs <;> omega
  · have hj' : j.1 + 1 = L := by omega
    rw [hj', Nat.mod_self] at hne' ⊢
    split_ifs <;> omega

/-- Exact vertex connectivity of `cycleBlowupTrap L t m`: `κ = 2 * t`! -/
theorem cycleBlowupTrap_kappa_eq {L t m : ℕ} (hL : 5 ≤ L) (ht : 1 ≤ t) (hm : 1 ≤ m) :
    vertexConnectivity (cycleBlowupTrap L t m hL) = 2 * t := by
  classical
  let G := cycleBlowupTrap L t m hL
  have hLpos : 0 < L := by omega
  have hcardV : Fintype.card (CycleTrapV L t m) = L * t + L * m := by
    simp [CycleTrapV]
  have h2lt : ¬ Fintype.card (CycleTrapV L t m) ≤ 1 := by
    rw [hcardV]; nlinarith
  -- Step 1: Lower bound `2 * t ≤ vertexConnectivity G`.
  have hlb : 2 * t ≤ vertexConnectivity G := by
    unfold vertexConnectivity
    simp only [h2lt, ↓reduceIte]
    refine le_csInf ⟨Fintype.card (CycleTrapV L t m) - 1,
      Finset.univ.erase (Sum.inl (⟨0, hLpos⟩, ⟨0, ht⟩)),
      by simp [Finset.card_erase_of_mem], Or.inr (by simp [Finset.card_erase_of_mem])⟩ ?_
    rintro n ⟨W, rfl, hdisc | hfull⟩
    · by_contra hlt
      push Not at hlt
      -- At most one clique bag `V_i` can be completely contained in `W`!
      let killed : Finset (Fin L) := Finset.univ.filter (fun i => ∀ a : Fin t, Sum.inl (i, a) ∈ W)
      have hkilled_le1 : killed.card ≤ 1 := by
        by_contra hk2
        push Not at hk2
        obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < killed.card)
        let B₁ : Finset (CycleTrapV L t m) := Finset.univ.image (fun a : Fin t => Sum.inl (i₁, a))
        let B₂ : Finset (CycleTrapV L t m) := Finset.univ.image (fun a : Fin t => Sum.inl (i₂, a))
        have hsub : B₁ ∪ B₂ ⊆ W := by
          refine Finset.union_subset ?_ ?_
          · intro x hx; rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
            exact (Finset.mem_filter.mp hi₁).2 a
          · intro x hx; rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
            exact (Finset.mem_filter.mp hi₂).2 a
        have hdisj : Disjoint B₁ B₂ := Finset.disjoint_left.mpr (fun x hx1 hx2 => by
          rcases Finset.mem_image.mp hx1 with ⟨a, _, rfl⟩
          rcases Finset.mem_image.mp hx2 with ⟨b, _, hb⟩
          have : i₂ = i₁ := congrArg Prod.fst (Sum.inl.inj hb)
          exact hne this.symm)
        have hc1 : B₁.card = t := by
          rw [Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd (Sum.inl.inj h))]
          simp
        have hc2 : B₂.card = t := by
          rw [Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd (Sum.inl.inj h))]
          simp
        have hle := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj, hc1, hc2] at hle
        omega
      -- Every bag `i ∉ killed` has a surviving vertex `rep i ∉ W`.
      have hsurv : ∀ i : Fin L, i ∉ killed → ∃ a : Fin t, Sum.inl (i, a) ∉ W := by
        intro i hi
        by_contra hall; push Not at hall
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hall⟩)
      -- Pick a base bag `i₀` (the unique killed bag if `killed.Nonempty`, else `0`).
      let i₀ : Fin L := if hk : killed.Nonempty then hk.choose else ⟨0, hLpos⟩
      have hnot_killed : ∀ i : Fin L, i ≠ i₀ → i ∉ killed := by
        intro i hne hi
        have hk : killed.Nonempty := ⟨i, hi⟩
        have hi₀_mem : i₀ ∈ killed := by simp only [i₀, hk, ↓reduceDIte]; exact hk.choose_spec
        have h2 : 2 ≤ killed.card := by
          have : ({i, i₀} : Finset (Fin L)) ⊆ killed := by
            intro x hx; rcases Finset.mem_insert.mp hx with rfl | h2
            · exact hi
            · rw [Finset.mem_singleton.mp h2]; exact hi₀_mem
          have := Finset.card_le_card this
          rw [Finset.card_pair hne] at this; exact this
        omega
      let HW := G.induce ((W : Set (CycleTrapV L t m))ᶜ)
      -- Pick a fixed anchor `base ∈ V_{cycleNext i₀} \ W`.
      let baseIdx : Fin L := cycleNext hLpos i₀
      have hbase_ne : baseIdx ≠ i₀ := cycleNext_ne_self (by omega) i₀
      obtain ⟨a_base, ha_base⟩ := hsurv baseIdx (hnot_killed baseIdx hbase_ne)
      let baseV : {v : CycleTrapV L t m // v ∉ W} := ⟨Sum.inl (baseIdx, a_base), ha_base⟩
      -- Show every surviving `Sum.inl (i, a)` (`i ≠ i₀`) reaches `baseV` in `HW` by induction on `cycDist baseIdx i`!
      have hinl_reach : ∀ (d : ℕ) (i : Fin L) (hi : i ≠ i₀) (a : Fin t)
          (haW : Sum.inl (i, a) ∉ W), cycDist baseIdx i = d →
          HW.Reachable ⟨Sum.inl (i, a), haW⟩ baseV := by
        intro d
        induction d with
        | zero =>
          intro i _ a haW hd0
          have hieq : baseIdx = i := (cycDist_eq_zero_iff baseIdx i).mp hd0
          subst hieq
          by_cases ha : a = a_base
          · subst ha; exact Reachable.refl _
          · exact Adj.reachable (G := HW) (Or.inl ⟨rfl, ha⟩)
        | succ d ih =>
          intro i hi a haW hd
          -- Predecessor `prev` of `i` satisfies `cycleNext hLpos prev = i` and `prev ≠ i₀`!
          let prev : Fin L := ⟨(i.1 + L - 1) % L, Nat.mod_lt _ hLpos⟩
          have hprev_next : cycleNext hLpos prev = i := by
            apply Fin.ext; dsimp [cycleNext, prev]
            by_cases hi0 : i.1 = 0
            · rw [hi0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : L - 1 < L),
                Nat.sub_add_cancel (by omega : 1 ≤ L), Nat.mod_self]
            · have h1 : i.1 + L - 1 = (i.1 - 1) + L := by omega
              rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.1 - 1 < L),
                Nat.sub_add_cancel (by omega : 1 ≤ i.1), Nat.mod_eq_of_lt i.2]
          have hprev_ne_i₀ : prev ≠ i₀ := by
            intro h
            have : i = baseIdx := hprev_next.symm.trans (congrArg (cycleNext hLpos) h)
            subst this
            have : cycDist baseIdx baseIdx = 0 := (cycDist_eq_zero_iff _ _).mpr rfl
            omega
          have hdist_prev : cycDist baseIdx prev = d := by
            have hne_b : cycleNext hLpos prev ≠ baseIdx := by
              rw [hprev_next]; intro h; subst h
              have : cycDist baseIdx baseIdx = 0 := (cycDist_eq_zero_iff _ _).mpr rfl; omega
            have := cycDist_cycleNext (by omega) baseIdx prev hne_b
            rw [hprev_next] at this; omega
          obtain ⟨a_p, ha_p⟩ := hsurv prev (hnot_killed prev hprev_ne_i₀)
          have hadj : HW.Adj ⟨Sum.inl (i, a), haW⟩ ⟨Sum.inl (prev, a_p), ha_p⟩ :=
            Or.inr (Or.inr hprev_next)
          exact (Adj.reachable hadj).trans (ih prev hprev_ne_i₀ a_p ha_p hdist_prev)
      -- Now show EVERY surviving vertex `x ∉ W` reaches `baseV` in `HW`!
      have hall_reach : ∀ x : {v : CycleTrapV L t m // v ∉ W}, HW.Reachable x baseV := by
        intro x
        cases hx : x.1 with
        | inl p =>
          rcases p with ⟨i, a⟩
          by_cases hi : i = i₀
          · subst hi
            have hadj : HW.Adj x baseV := by
              change G.Adj x.1 (Sum.inl (baseIdx, a_base))
              rw [hx]; exact Or.inr (Or.inl rfl)
            exact Adj.reachable hadj
          · have haW : Sum.inl (i, a) ∉ W := hx ▸ x.2
            have hxe : x = ⟨Sum.inl (i, a), haW⟩ := Subtype.ext hx
            rw [hxe]; exact hinl_reach (cycDist baseIdx i) i hi a haW rfl
        | inr p =>
          rcases p with ⟨j, b⟩
          by_cases hj : j = i₀
          · subst hj
            have hadj : HW.Adj x baseV := by
              change G.Adj x.1 (Sum.inl (baseIdx, a_base))
              rw [hx]; exact Or.inr rfl
            exact Adj.reachable hadj
          · obtain ⟨a_j, ha_j⟩ := hsurv j (hnot_killed j hj)
            have hadj : HW.Adj x ⟨Sum.inl (j, a_j), ha_j⟩ := by
              change G.Adj x.1 (Sum.inl (j, a_j))
              rw [hx]; exact Or.inl rfl
            exact (Adj.reachable hadj).trans (hinl_reach (cycDist baseIdx j) j hj a_j ha_j rfl)
      exact hdisc { preconnected := fun x y => (hall_reach x).trans (hall_reach y).symm,
                    nonempty := ⟨baseV⟩ }
    · rw [hcardV] at hfull
      have hge : 2 * t + 1 ≤ L * t + L * m := by nlinarith
      omega
  -- Step 2: Upper bound `vertexConnectivity G ≤ 2 * t` by deleting `V_0 ∪ V_2`.
  have hub : vertexConnectivity G ≤ 2 * t := by
    let i0 : Fin L := ⟨0, by omega⟩
    let i1 : Fin L := ⟨1, by omega⟩
    let i2 : Fin L := ⟨2, by omega⟩
    let i3 : Fin L := ⟨3, by omega⟩
    let W : Finset (CycleTrapV L t m) :=
      (Finset.univ.image (fun a : Fin t => Sum.inl (i0, a))) ∪
      (Finset.univ.image (fun a : Fin t => Sum.inl (i2, a)))
    have hWcard : W.card = 2 * t := by
      have hdisj : Disjoint (Finset.univ.image (fun a : Fin t => (Sum.inl (i0, a) : CycleTrapV L t m)))
          (Finset.univ.image (fun a : Fin t => (Sum.inl (i2, a) : CycleTrapV L t m))) :=
        Finset.disjoint_left.mpr (fun x hx1 hx2 => by
          rcases Finset.mem_image.mp hx1 with ⟨a, _, rfl⟩
          rcases Finset.mem_image.mp hx2 with ⟨b, _, hb⟩
          have : i2 = i0 := congrArg Prod.fst (Sum.inl.inj hb)
          have := congrArg Fin.val this; dsimp [i0, i2] at this; omega)
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd (Sum.inl.inj h)),
        Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd (Sum.inl.inj h))]
      simp; omega
    have hWdisc : ¬ (G.induce ((W : Set (CycleTrapV L t m))ᶜ)).Connected := by
      intro hWconn
      let v1 : CycleTrapV L t m := Sum.inl (i1, ⟨0, ht⟩)
      let v3 : CycleTrapV L t m := Sum.inl (i3, ⟨0, ht⟩)
      have hv1 : v1 ∉ W := by
        intro h; rcases Finset.mem_union.mp h with h1 | h2 <;>
        · rcases Finset.mem_image.mp (by assumption) with ⟨_, _, heq⟩
          have := congrArg Fin.val (congrArg Prod.fst (Sum.inl.inj heq))
          dsimp [i0, i1, i2] at this; omega
      have hv3 : v3 ∉ W := by
        intro h; rcases Finset.mem_union.mp h with h1 | h2 <;>
        · rcases Finset.mem_image.mp (by assumption) with ⟨_, _, heq⟩
          have := congrArg Fin.val (congrArg Prod.fst (Sum.inl.inj heq))
          dsimp [i0, i2, i3] at this; omega
      obtain ⟨w⟩ := hWconn.preconnected ⟨v1, hv1⟩ ⟨v3, hv3⟩
      -- Invariant: stay in `{inl (1, _), inr (0, _), inr (1, _)}`.
      let inSide : CycleTrapV L t m → Prop
        | Sum.inl (i, _) => i.1 = 1
        | Sum.inr (j, _) => j.1 = 0 ∨ j.1 = 1
      have hstay : ∀ {x y : {v : CycleTrapV L t m // v ∉ W}}
          (p : (G.induce ((W : Set (CycleTrapV L t m))ᶜ)).Walk x y),
          inSide x.1 → inSide y.1 := by
        intro x y p
        induction p with
        | nil => exact id
        | @cons x z y hxz _ ih =>
          intro hxS
          apply ih
          cases hx : x.1 with
          | inl px =>
            rcases px with ⟨ix, ax⟩
            rw [hx] at hxS; dsimp [inSide] at hxS
            cases hz : z.1 with
            | inl pz =>
              rcases pz with ⟨iz, az⟩
              have hadj : G.Adj (Sum.inl (ix, ax)) (Sum.inl (iz, az)) := hx ▸ hz ▸ hxz
              rcases hadj with ⟨rfl, _⟩ | h1 | h2
              · exact hxS
              · have hv : iz.1 = (ix.1 + 1) % L := (congrArg Fin.val h1).symm
                rw [hxS, Nat.mod_eq_of_lt (by omega : 2 < L)] at hv
                exact (z.2 (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
                  ⟨az, Finset.mem_univ _, by rw [hz]; congr 2; exact Fin.ext hv.symm⟩)))).elim
              · have hv : ix.1 = (iz.1 + 1) % L := (congrArg Fin.val h2).symm
                have hz0 : iz.1 = 0 := by
                  by_cases hlt : iz.1 + 1 < L
                  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
                  · have : iz.1 + 1 = L := by omega
                    rw [this, Nat.mod_self] at hv; omega
                exact (z.2 (Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr
                  ⟨az, Finset.mem_univ _, by rw [hz]; congr 2; exact Fin.ext hz0.symm⟩)))).elim
            | inr pz =>
              rcases pz with ⟨jz, bz⟩
              have hadj : G.Adj (Sum.inl (ix, ax)) (Sum.inr (jz, bz)) := hx ▸ hz ▸ hxz
              dsimp [inSide]
              rcases hadj with h1 | h2
              · right; have := congrArg Fin.val h1; omega
              · left; have hv := congrArg Fin.val h2; dsimp [cycleNext] at hv
                by_cases hlt : jz.1 + 1 < L
                · rw [Nat.mod_eq_of_lt hlt] at hv; omega
                · have : jz.1 + 1 = L := by omega
                  rw [this, Nat.mod_self] at hv; omega
          | inr px =>
            rcases px with ⟨jx, bx⟩
            rw [hx] at hxS; dsimp [inSide] at hxS
            cases hz : z.1 with
            | inr _ =>
              have hadj : G.Adj x.1 z.1 := hxz
              rw [hx, hz] at hadj
              exact hadj.elim
            | inl pz =>
              rcases pz with ⟨iz, az⟩
              have hadj : G.Adj (Sum.inr (jx, bx)) (Sum.inl (iz, az)) := hx ▸ hz ▸ hxz
              dsimp [inSide]
              rcases hadj with h1 | h2
              · have hv := congrArg Fin.val h1
                rcases hxS with hj0 | hj1
                · exact (z.2 (Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr
                    ⟨az, Finset.mem_univ _, by
                      rw [hz]; congr 2; exact Fin.ext (by dsimp [i0]; omega)⟩)))).elim
                · omega
              · have hv := congrArg Fin.val h2; dsimp [cycleNext] at hv
                rcases hxS with hj0 | hj1
                · rw [hj0, Nat.mod_eq_of_lt (by omega : 1 < L)] at hv; exact hv
                · rw [hj1, Nat.mod_eq_of_lt (by omega : 2 < L)] at hv
                  exact (z.2 (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
                    ⟨az, Finset.mem_univ _, by rw [hz]; congr 2; exact Fin.ext hv.symm⟩)))).elim
      have h3 := hstay w rfl
      dsimp [inSide, v3, i3] at h3
      omega
    unfold vertexConnectivity
    simp only [h2lt, ↓reduceIte]
    exact Nat.sInf_le ⟨W, hWcard, Or.inl hWdisc⟩
  dsimp only [G] at hlb hub
  omega

/-- `cycleBlowupTrap L t m` is connected for all `L ≥ 5, t ≥ 1, m ≥ 1`. -/
theorem cycleBlowupTrap_connected {L t m : ℕ} (hL : 5 ≤ L) (ht : 1 ≤ t) (hm : 1 ≤ m) :
    (cycleBlowupTrap L t m hL).Connected :=
  connected_of_one_le_vertexConnectivity (by rw [cycleBlowupTrap_kappa_eq hL ht hm]; omega)

/-- Exact induced-tree upper bound: `largestInducedTreeSize (cycleBlowupTrap L t m) ≤ (L - 1) + 2 * m`! -/
theorem cycleBlowupTrap_tree_le {L t m : ℕ} (hL : 5 ≤ L) (ht : 1 ≤ t) (hm : 1 ≤ m) :
    largestInducedTreeSize (cycleBlowupTrap L t m hL) ≤ (L - 1) + 2 * m := by
  classical
  let G := cycleBlowupTrap L t m hL
  have hLpos : 0 < L := by omega
  unfold largestInducedTreeSize
  apply csSup_le
  · have hne_s : Nonempty ↑({(Sum.inl (⟨0, hLpos⟩, ⟨0, ht⟩) : CycleTrapV L t m)} : Finset _) :=
      ⟨⟨Sum.inl (⟨0, hLpos⟩, ⟨0, ht⟩), Finset.mem_singleton_self _⟩⟩
    refine ⟨1, {Sum.inl (⟨0, hLpos⟩, ⟨0, ht⟩)}, Finset.card_singleton _,
      ⟨⟨fun a b => by
          have : a = b := Subtype.ext (by
            have ha := Finset.mem_singleton.mp a.2
            have hb := Finset.mem_singleton.mp b.2; exact ha.trans hb.symm)
          subst this; exact Reachable.refl _⟩,
       fun a p hp => by
          have hlen := hp.three_le_length
          cases h1 : p with
          | nil => simp [h1] at hlen
          | @cons _ b _ hab _ =>
            have ha := Finset.mem_singleton.mp a.2
            have hb := Finset.mem_singleton.mp b.2
            have h' : G.Adj a.1 b.1 := hab
            rw [ha, hb] at h'
            exact G.loopless.irrefl _ h'⟩⟩
  · rintro n ⟨T, rfl, hT⟩
    by_cases hT2 : T.card ≤ 2
    · omega
    · have hT3 : 3 ≤ T.card := by omega
      let GT := G.induce (T : Set (CycleTrapV L t m))
      -- Helper: no triangle `a - b - c - a` in `GT`.
      have hno_tri : ∀ a b c : {v : CycleTrapV L t m // v ∈ T},
          GT.Adj a b → GT.Adj b c → GT.Adj c a → False := by
        intro a b c hab hbc hca
        let cyc : GT.Walk a a := Walk.cons hab (Walk.cons hbc (Walk.cons hca Walk.nil))
        have hne_ab : a ≠ b := GT.ne_of_adj hab
        have hne_bc : b ≠ c := GT.ne_of_adj hbc
        have hne_ca : c ≠ a := GT.ne_of_adj hca
        refine hT.isAcyclic cyc ⟨⟨⟨?_⟩, by simp [cyc]⟩, ?_⟩
        · simp only [cyc, Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
            List.mem_nil_iff, or_false, List.nodup_nil, not_or, and_true]
          refine ⟨⟨?_, ?_⟩, ?_, not_false⟩
          · intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hne_ab h1
            · exact hne_ca h1.symm
          · intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hne_ca h1.symm
            · exact hne_bc h2
          · intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hne_bc h1
            · exact hne_ab h1.symm
        · simp [cyc, hne_bc, hne_ca, hne_ab.symm]
      -- Step 1: True-twin uniqueness — for each `i : Fin L`, at most ONE `a : Fin t` has `Sum.inl (i, a) ∈ T`.
      have htwin_uniq : ∀ (i : Fin L) (a b : Fin t),
          Sum.inl (i, a) ∈ T → Sum.inl (i, b) ∈ T → a = b := by
        intro i a b ha hb
        by_contra hne
        -- Pick a third vertex `z ∈ T` distinct from `Sum.inl (i, a)` and `Sum.inl (i, b)`.
        have hex_z : ∃ z ∈ T, z ≠ Sum.inl (i, a) ∧ z ≠ Sum.inl (i, b) := by
          have hsub : (T.erase (Sum.inl (i, a))).erase (Sum.inl (i, b)) |>.Nonempty := by
            apply Finset.card_pos.mp
            have h1 := Finset.card_erase_of_mem ha
            have hb' : Sum.inl (i, b) ∈ T.erase (Sum.inl (i, a)) :=
              Finset.mem_erase.mpr ⟨fun h => hne (congrArg Prod.snd (Sum.inl.inj h)).symm, hb⟩
            have h2 := Finset.card_erase_of_mem hb'
            omega
          obtain ⟨z, hz⟩ := hsub
          exact ⟨z, (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2,
            (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1, (Finset.mem_erase.mp hz).1⟩
        obtain ⟨z, hzT, hza, hzb⟩ := hex_z
        obtain ⟨p⟩ := hT.1.preconnected ⟨z, hzT⟩ ⟨Sum.inl (i, a), ha⟩
        -- Walk along `p` to the last vertex outside `{Sum.inl (i, a), Sum.inl (i, b)}`, giving a neighbor `w` of one of them!
        have hfind_w : ∀ {u v : {x : CycleTrapV L t m // x ∈ T}} (q : GT.Walk u v),
            u.1 ≠ Sum.inl (i, a) → u.1 ≠ Sum.inl (i, b) →
            (v.1 = Sum.inl (i, a) ∨ v.1 = Sum.inl (i, b)) →
            ∃ w : {x : CycleTrapV L t m // x ∈ T},
              w.1 ≠ Sum.inl (i, a) ∧ w.1 ≠ Sum.inl (i, b) ∧
              (GT.Adj w ⟨Sum.inl (i, a), ha⟩ ∨ GT.Adj w ⟨Sum.inl (i, b), hb⟩) := by
          intro u v q
          induction q with
          | nil => intro h1 h2 hv; rcases hv with h | h <;> contradiction
          | @cons u mid v humid _ ih =>
            intro hu1 hu2 hv
            by_cases hm1 : mid.1 = Sum.inl (i, a)
            · have hmid : mid = ⟨Sum.inl (i, a), ha⟩ := Subtype.ext hm1
              exact ⟨u, hu1, hu2, Or.inl (hmid ▸ humid)⟩
            · by_cases hm2 : mid.1 = Sum.inl (i, b)
              · have hmid : mid = ⟨Sum.inl (i, b), hb⟩ := Subtype.ext hm2
                exact ⟨u, hu1, hu2, Or.inr (hmid ▸ humid)⟩
              · exact ih hm1 hm2 hv
        obtain ⟨w, hwa, hwb, hadj⟩ := hfind_w p hza hzb (Or.inl rfl)
        -- Since `Sum.inl (i, a)` and `Sum.inl (i, b)` are true twins outside `{a, b}`, `w` sees BOTH!
        have htwin_adj : ∀ c d : Fin t, w.1 ≠ Sum.inl (i, d) →
            G.Adj w.1 (Sum.inl (i, c)) → G.Adj w.1 (Sum.inl (i, d)) := by
          intro c d hwd hwc
          cases hw : w.1 with
          | inl pw =>
            rcases pw with ⟨iw, aw⟩
            rw [hw] at hwc hwd
            rcases hwc with ⟨rfl, _⟩ | h1 | h2
            · exact Or.inl ⟨rfl, fun h => hwd (by rw [h])⟩
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr h2)
          | inr pw =>
            rcases pw with ⟨jw, bw⟩
            rw [hw] at hwc; exact hwc
        have hwa_adj : GT.Adj w ⟨Sum.inl (i, a), ha⟩ := by
          rcases hadj with h | h
          · exact h
          · exact htwin_adj b a hwa h
        have hwb_adj : GT.Adj w ⟨Sum.inl (i, b), hb⟩ := by
          rcases hadj with h | h
          · exact htwin_adj a b hwb h
          · exact h
        have hab_gt : GT.Adj ⟨Sum.inl (i, a), ha⟩ ⟨Sum.inl (i, b), hb⟩ := by
          change G.Adj (Sum.inl (i, a)) (Sum.inl (i, b))
          exact Or.inl ⟨rfl, hne⟩
        exact hno_tri ⟨Sum.inl (i, a), ha⟩ ⟨Sum.inl (i, b), hb⟩ w
          hab_gt hwb_adj.symm hwa_adj
      -- Define `A := {i : Fin L | ∃ a, Sum.inl (i, a) ∈ T}`.
      let A : Finset (Fin L) := Finset.univ.filter (fun i => ∃ a : Fin t, Sum.inl (i, a) ∈ T)
      have hrep : ∀ i ∈ A, ∃ a : Fin t, Sum.inl (i, a) ∈ T := fun i hi => (Finset.mem_filter.mp hi).2
      -- Step 2: `A.card ≤ L - 1` (if `A = univ`, the `L` representatives form an `L`-cycle in `GT`!).
      have hA_lt_L : A.card < L := by
        by_contra hge
        have hAuniv : A = Finset.univ := Finset.eq_univ_of_card A (by
          have h1 := Finset.card_le_univ A
          rw [Fintype.card_fin] at h1 ⊢
          omega)
        let rV : Fin L → {v : CycleTrapV L t m // v ∈ T} := fun i =>
          let h := hrep i (hAuniv ▸ Finset.mem_univ i)
          ⟨Sum.inl (i, h.choose), h.choose_spec⟩
        have hstep : ∀ i : Fin L, GT.Adj (rV i) (rV (cycleNext hLpos i)) := fun i => by
          change G.Adj (rV i).1 (rV (cycleNext hLpos i)).1
          exact Or.inr (Or.inl rfl)
        -- Construct a simple path from `rV 2` to `rV 0` visiting only `rV j` (`j ≥ 2`) and `rV 0`!
        have hwalk_arc2 : ∀ (k : ℕ) (hk2 : 2 ≤ k) (hk : k < L),
            ∃ p : GT.Walk (rV ⟨k, hk⟩) (rV ⟨0, hLpos⟩),
              p.support.Nodup ∧ (∀ x ∈ p.support, x ≠ rV ⟨0, hLpos⟩ →
                ∃ j : Fin L, x = rV j ∧ k ≤ j.1) := by
          intro k hk2 hk
          induction hrem : L - k generalizing k with
          | zero => omega
          | succ d ih =>
            by_cases hlast : k + 1 = L
            · have hnext : cycleNext hLpos ⟨k, hk⟩ = ⟨0, hLpos⟩ := by
                apply Fin.ext; dsimp [cycleNext]; rw [hlast, Nat.mod_self]
              have hadj : GT.Adj (rV ⟨k, hk⟩) (rV ⟨0, hLpos⟩) := hnext ▸ hstep ⟨k, hk⟩
              refine ⟨Walk.cons hadj Walk.nil, by simp [GT.ne_of_adj hadj], ?_⟩
              intro x hx hx0
              simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl
              · exact ⟨⟨k, hk⟩, rfl, le_rfl⟩
              · exact (hx0 rfl).elim
            · have hk1' : k + 1 < L := by omega
              obtain ⟨q, hqnd, hqge⟩ := ih (k + 1) (by omega) hk1' (by omega)
              have hnext : cycleNext hLpos ⟨k, hk⟩ = ⟨k + 1, hk1'⟩ := by
                apply Fin.ext; dsimp [cycleNext]; exact Nat.mod_eq_of_lt hk1'
              have hadj : GT.Adj (rV ⟨k, hk⟩) (rV ⟨k + 1, hk1'⟩) := hnext ▸ hstep ⟨k, hk⟩
              have hrk_notq : rV ⟨k, hk⟩ ∉ q.support := by
                intro hmem
                have hne0 : rV ⟨k, hk⟩ ≠ rV ⟨0, hLpos⟩ := fun heq => by
                  have h3 := congrArg Fin.val (congrArg Prod.fst (Sum.inl.inj (congrArg Subtype.val heq)))
                  dsimp at h3; omega
                obtain ⟨j, hj, hjk⟩ := hqge _ hmem hne0
                have h3 := congrArg Fin.val (congrArg Prod.fst (Sum.inl.inj (congrArg Subtype.val hj)))
                dsimp at h3; omega
              refine ⟨Walk.cons hadj q, by simp [hqnd, hrk_notq], ?_⟩
              intro x hx hx0
              rcases List.mem_cons.mp hx with rfl | hxq
              · exact ⟨⟨k, hk⟩, rfl, le_rfl⟩
              · obtain ⟨j, hj, hjk⟩ := hqge x hxq hx0
                exact ⟨j, hj, by omega⟩
        obtain ⟨q₂, hq₂nd, hq₂ge⟩ := hwalk_arc2 2 le_rfl (by omega)
        have h01 : GT.Adj (rV ⟨0, hLpos⟩) (rV ⟨1, by omega⟩) := by
          have : cycleNext hLpos ⟨0, hLpos⟩ = ⟨1, by omega⟩ :=
            Fin.ext (by dsimp [cycleNext]; exact Nat.mod_eq_of_lt (by omega))
          exact this ▸ hstep ⟨0, hLpos⟩
        have h12 : GT.Adj (rV ⟨1, by omega⟩) (rV ⟨2, by omega⟩) := by
          have : cycleNext hLpos ⟨1, by omega⟩ = ⟨2, by omega⟩ :=
            Fin.ext (by dsimp [cycleNext]; exact Nat.mod_eq_of_lt (by omega))
          exact this ▸ hstep ⟨1, by omega⟩
        have hr1_not_q2 : rV ⟨1, by omega⟩ ∉ q₂.support := by
          intro hmem
          have hne0 : rV ⟨1, by omega⟩ ≠ rV ⟨0, hLpos⟩ := fun heq => by
            have h3 := congrArg Fin.val (congrArg Prod.fst (Sum.inl.inj (congrArg Subtype.val heq)))
            dsimp at h3; omega
          obtain ⟨j, hj, hj2⟩ := hq₂ge _ hmem hne0
          have h3 := congrArg Fin.val (congrArg Prod.fst (Sum.inl.inj (congrArg Subtype.val hj)))
          dsimp at h3; omega
        let q := Walk.cons h12 q₂
        have hqnd : q.support.Nodup := by simp [q, hq₂nd, hr1_not_q2]
        let cyc : GT.Walk (rV ⟨0, hLpos⟩) (rV ⟨0, hLpos⟩) := Walk.cons h01 q
        refine hT.isAcyclic cyc ⟨⟨⟨?_⟩, by simp [cyc]⟩, by simpa [cyc] using hqnd⟩
        have hq_edges_nd : q.edges.Nodup := (Walk.IsPath.mk' hqnd).edges_nodup
        have h01_not_q : s(rV ⟨0, hLpos⟩, rV ⟨1, by omega⟩) ∉ q.edges := by
          intro hmem
          simp only [q, Walk.edges_cons, List.mem_cons] at hmem
          rcases hmem with hfirst | hrest
          · rcases Sym2.eq_iff.mp hfirst with ⟨h1, _⟩ | ⟨h1, _⟩
            · have h3 := congrArg Fin.val (congrArg Prod.fst (Sum.inl.inj (congrArg Subtype.val h1)))
              dsimp at h3; omega
            · have h3 := congrArg Fin.val (congrArg Prod.fst (Sum.inl.inj (congrArg Subtype.val h1)))
              dsimp at h3; omega
          · exact hr1_not_q2 (Walk.fst_mem_support_of_mem_edges q₂ (Sym2.eq_swap ▸ hrest))
        exact List.nodup_cons.mpr ⟨h01_not_q, hq_edges_nd⟩
      -- Step 3: For every `Sum.inr (j, b) ∈ T`, NOT (`j ∈ A ∧ cycleNext j ∈ A`), and `Sum.inr (j, b)` has degree `≤ 1` in `GT`!
      have hinr_not_both : ∀ j b, Sum.inr (j, b) ∈ T → ¬ (j ∈ A ∧ cycleNext hLpos j ∈ A) := by
        intro j b hjb ⟨hj, hnj⟩
        obtain ⟨a₁, ha₁⟩ := hrep j hj
        obtain ⟨a₂, ha₂⟩ := hrep (cycleNext hLpos j) hnj
        have h12 : GT.Adj ⟨Sum.inl (j, a₁), ha₁⟩ ⟨Sum.inl (cycleNext hLpos j, a₂), ha₂⟩ :=
          Or.inr (Or.inl rfl)
        have h23 : GT.Adj ⟨Sum.inl (cycleNext hLpos j, a₂), ha₂⟩ ⟨Sum.inr (j, b), hjb⟩ := Or.inr rfl
        have h31 : GT.Adj ⟨Sum.inr (j, b), hjb⟩ ⟨Sum.inl (j, a₁), ha₁⟩ := Or.inl rfl
        exact hno_tri _ _ _ h12 h23 h31
      have hinr_deg1 : ∀ (j : Fin L) (b : Fin m) (hjb : Sum.inr (j, b) ∈ T),
          ∃! w : {v : CycleTrapV L t m // v ∈ T}, GT.Adj ⟨Sum.inr (j, b), hjb⟩ w := by
        intro j b hjb
        -- Since `T.card ≥ 3` and `GT` is connected, `Sum.inr (j, b)` has at least one neighbor in `GT`.
        have hex_nb : ∃ w : {v : CycleTrapV L t m // v ∈ T}, GT.Adj ⟨Sum.inr (j, b), hjb⟩ w := by
          have hex_other : ∃ z ∈ T, z ≠ Sum.inr (j, b) := by
            have := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hjb]; omega :
              0 < (T.erase (Sum.inr (j, b))).card)
            obtain ⟨z, hz⟩ := this
            exact ⟨z, (Finset.mem_erase.mp hz).2, (Finset.mem_erase.mp hz).1⟩
          obtain ⟨z, hzT, hzne⟩ := hex_other
          obtain ⟨p⟩ := hT.1.preconnected ⟨Sum.inr (j, b), hjb⟩ ⟨z, hzT⟩
          cases p with
          | nil => exact (hzne rfl).elim
          | @cons _ w _ hadj _ => exact ⟨w, hadj⟩
        obtain ⟨w, hw_adj⟩ := hex_nb
        refine ⟨w, hw_adj, fun w' hw'_adj => ?_⟩
        have hw_adj' : G.Adj (Sum.inr (j, b)) w.1 := hw_adj
        have hw'_adj' : G.Adj (Sum.inr (j, b)) w'.1 := hw'_adj
        cases hw : w.1 with
        | inr _ => rw [hw] at hw_adj'; exact hw_adj'.elim
        | inl pw =>
          rcases pw with ⟨iw, aw⟩
          cases hw' : w'.1 with
          | inr _ => rw [hw'] at hw'_adj'; exact hw'_adj'.elim
          | inl pw' =>
            rcases pw' with ⟨iw', aw'⟩
            rw [hw] at hw_adj'
            rw [hw'] at hw'_adj'
            have h1 : iw = j ∨ iw = cycleNext hLpos j := hw_adj'
            have h2 : iw' = j ∨ iw' = cycleNext hLpos j := hw'_adj'
            have hiwA : iw ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ iw, aw, hw ▸ w.2⟩
            have hiw'A : iw' ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ iw', aw', hw' ▸ w'.2⟩
            have hi_eq : iw = iw' := by
              rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
              · exact h1a.trans h2a.symm
              · exact (hinr_not_both j b hjb ⟨h1a ▸ hiwA, h2b ▸ hiw'A⟩).elim
              · exact (hinr_not_both j b hjb ⟨h2a ▸ hiw'A, h1b ▸ hiwA⟩).elim
              · exact h1b.trans h2b.symm
            subst hi_eq
            have ha_eq : aw = aw' := htwin_uniq iw aw aw' (hw ▸ w.2) (hw' ▸ w'.2)
            subst ha_eq
            exact Subtype.ext (hw'.trans hw.symm)
      -- Every `Sum.inr (j, b) ∈ T` has `(j ∈ A ∧ cycleNext j ∉ A) ∨ (j ∉ A ∧ cycleNext j ∈ A)`.
      let B_out : Finset (Fin L) := Finset.univ.filter (fun j => j ∈ A ∧ cycleNext hLpos j ∉ A)
      let B_in : Finset (Fin L) := Finset.univ.filter (fun j => j ∉ A ∧ cycleNext hLpos j ∈ A)
      have hinr_boundary : ∀ j b, Sum.inr (j, b) ∈ T → j ∈ B_out ∪ B_in := by
        intro j b hjb
        obtain ⟨w, hw_adj, _⟩ := hinr_deg1 j b hjb
        have hw_adj' : G.Adj (Sum.inr (j, b)) w.1 := hw_adj
        cases hw : w.1 with
        | inr _ => rw [hw] at hw_adj'; exact hw_adj'.elim
        | inl pw =>
          rcases pw with ⟨iw, aw⟩
          rw [hw] at hw_adj'
          have hiwA : iw ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ iw, aw, hw ▸ w.2⟩
          have hnb := hinr_not_both j b hjb
          rcases (hw_adj' : iw = j ∨ iw = cycleNext hLpos j) with h1 | h2
          · rw [← h1]
            exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, hiwA, fun h => hnb ⟨h1 ▸ hiwA, h1 ▸ h⟩⟩))
          · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, fun h => hnb ⟨h, h2 ▸ hiwA⟩, h2 ▸ hiwA⟩))
      -- Step 4: `A` is connected in `C_L` (any simple path in `GT` between two `inl` vertices avoids all `inr` vertices!).
      have hA_conn : ∀ i₁ ∈ A, ∀ i₂ ∈ A,
          ∃ p : List (Fin L), p ≠ [] ∧ p.head? = some i₁ ∧ p.getLast? = some i₂ ∧
            (∀ x ∈ p, x ∈ A) ∧
            p.IsChain (fun u v => u = v ∨ cycleNext hLpos u = v ∨ cycleNext hLpos v = u) := by
        intro i₁ hi₁ i₂ hi₂
        obtain ⟨a₁, ha₁⟩ := hrep i₁ hi₁
        obtain ⟨a₂, ha₂⟩ := hrep i₂ hi₂
        obtain ⟨w⟩ := hT.1.preconnected ⟨Sum.inl (i₁, a₁), ha₁⟩ ⟨Sum.inl (i₂, a₂), ha₂⟩
        let p := w.toPath
        have hpnd : p.1.support.Nodup := p.2.support_nodup
        -- No `inr` vertex can appear on `p.1.support` (since endpoints are `inl` and every `inr` has degree 1!).
        have hno_inr : ∀ x ∈ p.1.support, ∃ i a, x.1 = Sum.inl (i, a) := by
          intro x hx
          cases hxv : x.1 with
          | inl pr => exact ⟨pr.1, pr.2, rfl⟩
          | inr pr =>
            exfalso
            rcases pr with ⟨j, b⟩
            obtain ⟨u₀, _, hu₀_uniq⟩ := hinr_deg1 j b (hxv ▸ x.2)
            -- Since `x` is not an endpoint of `p.1` (both endpoints are `inl`), `x` has 2 distinct neighbors on `p.1`!
            have hx_ne_start : x ≠ ⟨Sum.inl (i₁, a₁), ha₁⟩ := fun h => by
              have := congrArg Subtype.val h; rw [hxv] at this; cases this
            have hx_ne_end : x ≠ ⟨Sum.inl (i₂, a₂), ha₂⟩ := fun h => by
              have := congrArg Subtype.val h; rw [hxv] at this; cases this
            -- Split `p.1` at `x`: `p.1 = q₁.append q₂`, both non-nil!
            have hidx : ∃ k : ℕ, ∃ hk : k < p.1.support.length, p.1.support[k]'hk = x :=
              List.getElem_of_mem hx
            obtain ⟨k, hk, hkx⟩ := hidx
            have hk_pos : 0 < k := by
              by_contra h0
              have hk0 : k = 0 := by omega
              have hstart : ∀ {u v} (q : GT.Walk u v) (h : 0 < q.support.length),
                  q.support[0]'h = u := fun q _ => by cases q <;> rfl
              have := hstart p.1 (by omega)
              exact hx_ne_start (hkx.symm.trans (by simp [hk0, this]))
            have hk_lt : k + 1 < p.1.support.length := by
              by_contra hge
              have hklast : k = p.1.support.length - 1 := by omega
              have hgl : p.1.support.getLast (Walk.support_ne_nil p.1) = ⟨Sum.inl (i₂, a₂), ha₂⟩ :=
                Walk.getLast_support p.1
              rw [List.getLast_eq_getElem] at hgl
              exact hx_ne_end (hkx.symm.trans (by subst hklast; exact hgl))
            have hch : p.1.support.IsChain GT.Adj := Walk.isChain_adj_support p.1
            have hadj_prev : GT.Adj (p.1.support[k - 1]'(by omega)) x := by
              have := List.isChain_iff_getElem.mp hch (k - 1) (by omega)
              simpa [Nat.sub_add_cancel hk_pos, hkx] using this
            have hadj_next : GT.Adj x (p.1.support[k + 1]'hk_lt) := by
              have := List.isChain_iff_getElem.mp hch k hk_lt
              simpa [hkx] using this
            have hx_eq : x = ⟨Sum.inr (j, b), hxv ▸ x.2⟩ := Subtype.ext hxv
            have heq_prev := hu₀_uniq (p.1.support[k - 1]'(by omega)) (hx_eq ▸ hadj_prev.symm)
            have heq_next := hu₀_uniq (p.1.support[k + 1]'hk_lt) (hx_eq ▸ hadj_next)
            have hinj := List.nodup_iff_injective_getElem.mp hpnd
              (a₁ := ⟨k - 1, by omega⟩) (a₂ := ⟨k + 1, hk_lt⟩)
              (heq_prev.trans heq_next.symm)
            have hval := congrArg Fin.val hinj
            dsimp at hval; omega
        -- Project `p.1.support` to `List (Fin L)`.
        let proj : {v : CycleTrapV L t m // v ∈ T} → Fin L := fun x =>
          match x.1 with
          | Sum.inl (i, _) => i
          | Sum.inr (j, _) => j
        let Lidx := p.1.support.map proj
        refine ⟨Lidx, by simp [Lidx], ?_, ?_, ?_, ?_⟩
        · have hhead : ∀ {u v} (q : GT.Walk u v), q.support.head? = some u :=
            fun q => by cases q <;> rfl
          rw [List.head?_map, hhead]; rfl
        · rw [List.getLast?_map, List.getLast?_eq_some_getLast (Walk.support_ne_nil p.1),
            Walk.getLast_support p.1]; rfl
        · intro i hi
          rcases List.mem_map.mp hi with ⟨x, hxp, rfl⟩
          obtain ⟨ix, ax, hxv⟩ := hno_inr x hxp
          have : proj x = ix := by simp [proj, hxv]
          rw [this]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ ix, ax, hxv ▸ x.2⟩
        · have hch := Walk.isChain_adj_support p.1
          -- Prove chain along `Lidx` directly via `List.isChain_iff_getElem`.
          rw [List.isChain_iff_getElem]
          intro k hk
          simp only [Lidx, List.length_map] at hk
          simp only [Lidx, List.getElem_map]
          have hadj := List.isChain_iff_getElem.mp hch k hk
          set u := p.1.support[k]'(by omega)
          set v := p.1.support[k + 1]'hk
          obtain ⟨i_a, a_a, hxa⟩ := hno_inr u (List.getElem_mem (by omega))
          obtain ⟨i_b, a_b, hxb⟩ := hno_inr v (List.getElem_mem hk)
          have h1 : proj u = i_a := by simp [proj, hxa]
          have h2 : proj v = i_b := by simp [proj, hxb]
          rw [h1, h2]
          have hadj' : G.Adj u.1 v.1 := hadj
          rw [hxa, hxb] at hadj'
          rcases hadj' with ⟨h, _⟩ | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
      -- Step 5: `B_out.card ≤ 1` and `B_in.card ≤ 1` via clockwise-distance 2-coloring!
      have hBout_le1 : B_out.card ≤ 1 := by
        by_contra hgt
        push Not at hgt
        obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < B_out.card)
        have hj₁A : j₁ ∈ A := (Finset.mem_filter.mp hj₁).2.1
        have hnj₁_notA : cycleNext hLpos j₁ ∉ A := (Finset.mem_filter.mp hj₁).2.2
        have hj₂A : j₂ ∈ A := (Finset.mem_filter.mp hj₂).2.1
        have hnj₂_notA : cycleNext hLpos j₂ ∉ A := (Finset.mem_filter.mp hj₂).2.2
        let p₁ := cycleNext hLpos j₁
        let p₂ := cycleNext hLpos j₂
        have hp₁₂ : p₁ ≠ p₂ := fun h => hne (cycleNext_injective hLpos h)
        have hdist_p₂_pos : 0 < cycDist p₁ p₂ := by
          by_contra h0; exact hp₁₂ ((cycDist_eq_zero_iff p₁ p₂).mp (by omega))
        -- Color every `x ∈ A` by `cycDist p₁ x < cycDist p₁ p₂`.
        have hcol_adj : ∀ u v : Fin L, u ∈ A → v ∈ A →
            (u = v ∨ cycleNext hLpos u = v ∨ cycleNext hLpos v = u) →
            ((cycDist p₁ u < cycDist p₁ p₂) ↔ (cycDist p₁ v < cycDist p₁ p₂)) := by
          have hstep_col : ∀ u v : Fin L, u ∈ A → v ∈ A → cycleNext hLpos u = v →
              ((cycDist p₁ u < cycDist p₁ p₂) ↔ (cycDist p₁ v < cycDist p₁ p₂)) := by
            intro u v huA hvA huv
            have hv_ne_p₁ : v ≠ p₁ := fun h => hnj₁_notA (by dsimp [p₁] at h; exact h ▸ hvA)
            have hv_ne_p₂ : v ≠ p₂ := fun h => hnj₂_notA (by dsimp [p₂] at h; exact h ▸ hvA)
            have hu_ne_p₂ : u ≠ p₂ := fun h => hnj₂_notA (by dsimp [p₂] at h; exact h ▸ huA)
            have hstep_d : cycDist p₁ v = cycDist p₁ u + 1 := by
              rw [← huv]; exact cycDist_cycleNext (by omega) p₁ u (huv.symm ▸ hv_ne_p₁)
            have hdu_ne : cycDist p₁ u ≠ cycDist p₁ p₂ := fun h => by
              have : u = p₂ := by
                unfold cycDist at h; split_ifs at h <;> exact Fin.ext (by omega)
              exact hu_ne_p₂ this
            have hdv_ne : cycDist p₁ v ≠ cycDist p₁ p₂ := fun h => by
              have : v = p₂ := by
                unfold cycDist at h; split_ifs at h <;> exact Fin.ext (by omega)
              exact hv_ne_p₂ this
            omega
          intro u v huA hvA hrel
          rcases hrel with rfl | h1 | h2
          · exact Iff.rfl
          · exact hstep_col u v huA hvA h1
          · exact (hstep_col v u hvA huA h2).symm
        obtain ⟨P, hPne, hPhd, hPlast, hPinA, hPch⟩ := hA_conn j₁ hj₁A j₂ hj₂A
        have hP_col : ∀ (Q : List (Fin L)) (hQne : Q ≠ []), (∀ x ∈ Q, x ∈ A) →
            Q.IsChain (fun u v => u = v ∨ cycleNext hLpos u = v ∨ cycleNext hLpos v = u) →
            ∀ x ∈ Q, (cycDist p₁ (Q.head hQne) < cycDist p₁ p₂) ↔
                     (cycDist p₁ x < cycDist p₁ p₂) := by
          intro Q
          induction Q with
          | nil => intro h; exact (h rfl).elim
          | cons a t ih =>
            intro _ hA' hch' x hx
            rcases List.mem_cons.mp hx with rfl | hxt
            · exact Iff.rfl
            · cases t with
              | nil => simp at hxt
              | cons b r =>
                have ⟨hab, hbr⟩ := List.isChain_cons_cons.mp hch'
                have h1 := hcol_adj a b (hA' a (by simp)) (hA' b (by simp)) hab
                have h2 := ih (by simp) (fun y hy => hA' y (by simp [hy])) hbr x hxt
                exact h1.trans h2
        have hj₁_eq : P.head hPne = j₁ := by
          rw [List.head?_eq_some_head hPne] at hPhd; exact Option.some.inj hPhd
        have hj₂_mem : j₂ ∈ P := by
          rw [List.getLast?_eq_some_getLast hPne] at hPlast
          rw [← Option.some.inj hPlast]; exact List.getLast_mem hPne
        have hiff := hP_col P hPne hPinA hPch j₂ hj₂_mem
        rw [hj₁_eq] at hiff
        -- Compute `cycDist p₁ j₁ = L - 1 ≥ cycDist p₁ p₂`, while `cycDist p₁ j₂ + 1 = cycDist p₁ p₂`!
        have hd_j₁ : cycDist p₁ j₁ = L - 1 := by
          have hp1v : p₁.1 = (j₁.1 + 1) % L := rfl
          unfold cycDist
          rw [hp1v]
          by_cases h1 : j₁.1 + 1 < L
          · rw [Nat.mod_eq_of_lt h1]; split_ifs <;> omega
          · have : j₁.1 + 1 = L := by omega
            rw [this, Nat.mod_self]; split_ifs <;> omega
        have hd_j₂ : cycDist p₁ p₂ = cycDist p₁ j₂ + 1 :=
          cycDist_cycleNext (by omega) p₁ j₂ hp₁₂.symm
        have hlt_p₂ : cycDist p₁ p₂ < L := cycDist_lt p₁ p₂
        have hfalse_j₁ : ¬ (cycDist p₁ j₁ < cycDist p₁ p₂) := by omega
        have htrue_j₂ : cycDist p₁ j₂ < cycDist p₁ p₂ := by omega
        exact hfalse_j₁ (hiff.mpr htrue_j₂)
      have hBin_le1 : B_in.card ≤ 1 := by
        by_contra hgt
        push Not at hgt
        obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < B_in.card)
        have hj₁_notA : j₁ ∉ A := (Finset.mem_filter.mp hj₁).2.1
        have hnj₁A : cycleNext hLpos j₁ ∈ A := (Finset.mem_filter.mp hj₁).2.2
        have hj₂_notA : j₂ ∉ A := (Finset.mem_filter.mp hj₂).2.1
        have hnj₂A : cycleNext hLpos j₂ ∈ A := (Finset.mem_filter.mp hj₂).2.2
        have hdist_j₂_pos : 0 < cycDist j₁ j₂ := by
          by_contra h0; exact hne ((cycDist_eq_zero_iff j₁ j₂).mp (by omega))
        have hcol_adj : ∀ u v : Fin L, u ∈ A → v ∈ A →
            (u = v ∨ cycleNext hLpos u = v ∨ cycleNext hLpos v = u) →
            ((cycDist j₁ u < cycDist j₁ j₂) ↔ (cycDist j₁ v < cycDist j₁ j₂)) := by
          have hstep_col : ∀ u v : Fin L, u ∈ A → v ∈ A → cycleNext hLpos u = v →
              ((cycDist j₁ u < cycDist j₁ j₂) ↔ (cycDist j₁ v < cycDist j₁ j₂)) := by
            intro u v huA hvA huv
            have hv_ne_j₁ : v ≠ j₁ := fun h => hj₁_notA (h ▸ hvA)
            have hv_ne_j₂ : v ≠ j₂ := fun h => hj₂_notA (h ▸ hvA)
            have hu_ne_j₂ : u ≠ j₂ := fun h => hj₂_notA (h ▸ huA)
            have hstep_d : cycDist j₁ v = cycDist j₁ u + 1 := by
              rw [← huv]; exact cycDist_cycleNext (by omega) j₁ u (huv.symm ▸ hv_ne_j₁)
            have hdu_ne : cycDist j₁ u ≠ cycDist j₁ j₂ := fun h => by
              have : u = j₂ := by
                unfold cycDist at h; split_ifs at h <;> exact Fin.ext (by omega)
              exact hu_ne_j₂ this
            have hdv_ne : cycDist j₁ v ≠ cycDist j₁ j₂ := fun h => by
              have : v = j₂ := by
                unfold cycDist at h; split_ifs at h <;> exact Fin.ext (by omega)
              exact hv_ne_j₂ this
            omega
          intro u v huA hvA hrel
          rcases hrel with rfl | h1 | h2
          · exact Iff.rfl
          · exact hstep_col u v huA hvA h1
          · exact (hstep_col v u hvA huA h2).symm
        obtain ⟨P, hPne, hPhd, hPlast, hPinA, hPch⟩ :=
          hA_conn (cycleNext hLpos j₁) hnj₁A (cycleNext hLpos j₂) hnj₂A
        have hP_col : ∀ (Q : List (Fin L)) (hQne : Q ≠ []), (∀ x ∈ Q, x ∈ A) →
            Q.IsChain (fun u v => u = v ∨ cycleNext hLpos u = v ∨ cycleNext hLpos v = u) →
            ∀ x ∈ Q, (cycDist j₁ (Q.head hQne) < cycDist j₁ j₂) ↔
                     (cycDist j₁ x < cycDist j₁ j₂) := by
          intro Q
          induction Q with
          | nil => intro h; exact (h rfl).elim
          | cons a t ih =>
            intro _ hA' hch' x hx
            rcases List.mem_cons.mp hx with rfl | hxt
            · exact Iff.rfl
            · cases t with
              | nil => simp at hxt
              | cons b r =>
                have ⟨hab, hbr⟩ := List.isChain_cons_cons.mp hch'
                have h1 := hcol_adj a b (hA' a (by simp)) (hA' b (by simp)) hab
                have h2 := ih (by simp) (fun y hy => hA' y (by simp [hy])) hbr x hxt
                exact h1.trans h2
        have hhd_eq : P.head hPne = cycleNext hLpos j₁ := by
          rw [List.head?_eq_some_head hPne] at hPhd; exact Option.some.inj hPhd
        have hlast_mem : cycleNext hLpos j₂ ∈ P := by
          rw [List.getLast?_eq_some_getLast hPne] at hPlast
          rw [← Option.some.inj hPlast]; exact List.getLast_mem hPne
        have hiff := hP_col P hPne hPinA hPch (cycleNext hLpos j₂) hlast_mem
        rw [hhd_eq] at hiff
        have hd_nj₁ : cycDist j₁ (cycleNext hLpos j₁) = 1 := by
          have := cycDist_cycleNext (by omega) j₁ j₁ (cycleNext_ne_self (by omega) j₁)
          rw [(cycDist_eq_zero_iff j₁ j₁).mpr rfl] at this; omega
        have hd_nj₂ : cycDist j₁ (cycleNext hLpos j₂) = cycDist j₁ j₂ + 1 := by
          refine cycDist_cycleNext (by omega) j₁ j₂ (fun h => hj₁_notA (h ▸ hnj₂A))
        have hlt_nj₂ : cycDist j₁ j₂ > 1 := by
          by_contra hle
          have heq1 : cycDist j₁ j₂ = 1 := by omega
          have h1 : cycleNext hLpos j₁ = j₂ := by
            have hdeq : cycDist j₁ (cycleNext hLpos j₁) = cycDist j₁ j₂ := hd_nj₁.trans heq1.symm
            unfold cycDist at hdeq; split_ifs at hdeq <;> exact Fin.ext (by omega)
          exact hj₂_notA (h1 ▸ hnj₁A)
        have htrue_1 : cycDist j₁ (cycleNext hLpos j₁) < cycDist j₁ j₂ := by omega
        have hfalse_2 : ¬ (cycDist j₁ (cycleNext hLpos j₂) < cycDist j₁ j₂) := by omega
        exact hfalse_2 (hiff.mp htrue_1)
      -- Step 6: Tally `T.card = |T ∩ inl| + |T ∩ inr| ≤ |A| + |B_out ∪ B_in| * m ≤ (L - 1) + 2 * m`!
      let T_inl := T.filter (fun v => v.isLeft)
      let T_inr := T.filter (fun v => v.isRight)
      have hT_split : T.card = T_inl.card + T_inr.card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr (fun v h1 h2 => by
          have a := (Finset.mem_filter.mp h1).2
          have b := (Finset.mem_filter.mp h2).2
          cases v <;> simp at a b))]
        congr 1; ext v; simp only [T_inl, T_inr, Finset.mem_union, Finset.mem_filter]
        cases v <;> simp
      have hT_inl_le : T_inl.card ≤ A.card := by
        refine Finset.card_le_card_of_injOn (fun v => match v with | Sum.inl (i, _) => i | Sum.inr _ => ⟨0, hLpos⟩)
          (fun v hv => by
            rcases Finset.mem_filter.mp hv with ⟨hvT, hvl⟩
            cases v with
            | inl p => exact Finset.mem_filter.mpr ⟨Finset.mem_univ p.1, p.2, hvT⟩
            | inr _ => simp at hvl)
          (fun v₁ hv₁ v₂ hv₂ heq => by
            rcases Finset.mem_filter.mp hv₁ with ⟨hv₁T, hv₁l⟩
            rcases Finset.mem_filter.mp hv₂ with ⟨hv₂T, hv₂l⟩
            cases v₁ with
            | inr _ => simp at hv₁l
            | inl p₁ =>
              cases v₂ with
              | inr _ => simp at hv₂l
              | inl p₂ =>
                rcases p₁ with ⟨i₁, a₁⟩
                rcases p₂ with ⟨i₂, a₂⟩
                dsimp at heq
                subst heq
                have ha := htwin_uniq i₁ a₁ a₂ hv₁T hv₂T
                subst ha; rfl)
      have hT_inr_le : T_inr.card ≤ (B_out ∪ B_in).card * m := by
        have hsub : T_inr ⊆ ((B_out ∪ B_in) ×ˢ (Finset.univ : Finset (Fin m))).image Sum.inr := by
          intro v hv
          rcases Finset.mem_filter.mp hv with ⟨hvT, hvr⟩
          cases v with
          | inl _ => simp at hvr
          | inr p =>
            exact Finset.mem_image.mpr ⟨p, Finset.mem_product.mpr
              ⟨hinr_boundary p.1 p.2 hvT, Finset.mem_univ p.2⟩, rfl⟩
        calc T_inr.card
            ≤ (((B_out ∪ B_in) ×ˢ (Finset.univ : Finset (Fin m))).image Sum.inr).card :=
              Finset.card_le_card hsub
          _ ≤ ((B_out ∪ B_in) ×ˢ (Finset.univ : Finset (Fin m))).card := Finset.card_image_le
          _ = (B_out ∪ B_in).card * m := by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
      have hB_le2 : (B_out ∪ B_in).card ≤ 2 :=
        le_trans (Finset.card_union_le B_out B_in) (by omega)
      have hm_le : (B_out ∪ B_in).card * m ≤ 2 * m := Nat.mul_le_mul_right m hB_le2
      omega

/-- `cycleBlowupTrap L t m` satisfies WOWII Conjecture 199 whenever `L - 1 + 2 * m ≤ 2 * t + 2`. -/
theorem cycleBlowupTrap_wow199 {L t m : ℕ} (hL : 5 ≤ L) (ht : 1 ≤ t) (hm : 1 ≤ m)
    (hcond : (L - 1) + 2 * m ≤ 2 * t + 2) :
    largestInducedTreeSize (cycleBlowupTrap L t m hL) - 2 ≤
      vertexConnectivity (cycleBlowupTrap L t m hL) := by
  have htree := cycleBlowupTrap_tree_le hL ht hm
  have hκ := cycleBlowupTrap_kappa_eq hL ht hm
  omega

/-- On `S := {Sum.inl (i, a)}`, `|S| = L * t` and `c(G - S) = L * m`. -/
theorem cycleBlowupTrap_sep_comps {L t m : ℕ} (hL : 5 ≤ L) :
    let S : Finset (CycleTrapV L t m) := Finset.univ.image Sum.inl
    S.card = L * t ∧
    Nat.card ((cycleBlowupTrap L t m hL).induce ((S : Set (CycleTrapV L t m))ᶜ)).ConnectedComponent =
      L * m := by
  classical
  dsimp only
  let G := cycleBlowupTrap L t m hL
  let S : Finset (CycleTrapV L t m) := Finset.univ.image Sum.inl
  have hScard : S.card = L * t := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective]
    simp
  refine ⟨hScard, ?_⟩
  let H := G.induce ((S : Set (CycleTrapV L t m))ᶜ)
  have : Finite H.ConnectedComponent := Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  -- `G - S` is an independent set of size `L * m`, so `H.ConnectedComponent ≃ Fin L × Fin m`!
  have hinr_notS : ∀ p : Fin L × Fin m, (Sum.inr p : CycleTrapV L t m) ∉ S := fun p hp => by
    rcases Finset.mem_image.mp hp with ⟨_, _, h⟩; cases h
  let f : Fin L × Fin m → H.ConnectedComponent := fun p =>
    H.connectedComponentMk ⟨Sum.inr p, hinr_notS p⟩
  have hf_bij : Function.Bijective f := by
    constructor
    · intro p₁ p₂ heq
      obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact heq
      cases w with
      | nil => rfl
      | @cons _ z _ hadj _ =>
        have hadj' : G.Adj (Sum.inr p₁) z.1 := hadj
        cases hz : z.1 with
        | inl q => exact (z.2 (Finset.mem_image.mpr ⟨q, Finset.mem_univ _, hz.symm⟩)).elim
        | inr q => rw [hz] at hadj'; exact hadj'.elim
    · intro c
      obtain ⟨⟨v, hvS⟩, rfl⟩ := Quot.exists_rep c
      cases v with
      | inl q => exact (hvS (Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩)).elim
      | inr p => exact ⟨p, rfl⟩
  rw [Nat.card_eq_fintype_card, ← Fintype.card_of_bijective hf_bij]
  simp

/-- **DISPROOF OF UNIVERSAL CLIQUE-PLOTKIN BOUND FOR GENERAL NON-CLIQUE SEPARATORS**:
There exists a finite connected WOWII #199 graph (`C_5(12; 11)`, `115` vertices, `κ = 24`,
`tree ≤ 26`) and a non-clique separator `S` (`|S| = 60`, `c(G - S) = 55`) with
`2 * c(G - S) > |S| + 2 * κ(G) + 1` (`110 > 109`)! -/
theorem not_universal_cliquePlotkin_general_sep :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (_ : Nontrivial α)
      (G : SimpleGraph α) (S : Finset α),
      G.Connected ∧
      largestInducedTreeSize G - 2 ≤ vertexConnectivity G ∧
      S.card + 2 * vertexConnectivity G + 1 <
        2 * Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent := by
  let L := 5
  let t := 12
  let m := 11
  have hL : 5 ≤ L := le_rfl
  have ht : 1 ≤ t := by omega
  have hm : 1 ≤ m := by omega
  have : Nontrivial (CycleTrapV L t m) := ⟨⟨Sum.inl (⟨0, by omega⟩, ⟨0, ht⟩),
    Sum.inr (⟨0, by omega⟩, ⟨0, hm⟩), by simp⟩⟩
  let S : Finset (CycleTrapV L t m) := Finset.univ.image Sum.inl
  refine ⟨CycleTrapV L t m, inferInstance, inferInstance, inferInstance,
    cycleBlowupTrap L t m hL, S,
    cycleBlowupTrap_connected hL ht hm,
    cycleBlowupTrap_wow199 hL ht hm (by omega), ?_⟩
  have hκ := cycleBlowupTrap_kappa_eq hL ht hm
  obtain ⟨hSc, hCc⟩ := cycleBlowupTrap_sep_comps (t := t) (m := m) hL
  dsimp only [S] at hSc hCc ⊢
  omega

/-- **ASYMPTOTIC SHARPNESS OF UNIVERSAL TOUGHNESS SLOPE `1` (ALL `p / q < 1`, ALL `C`)**:
For **every** rational slope `p / q < 1` (`p < q`) and **every** additive constant `C : ℕ`,
there exists a finite connected WOWII #199 graph `G` and separator `S` satisfying
`q * c(G - S) > p * |S| + q * C * κ(G)`!
Thus no sub-unit slope toughness inequality can hold universally for non-clique separators in
WOWII #199 graphs; Universal Toughness (`c(G - S) ≤ |S| + 1`, slope `1`) is asymptotically sharp. -/
theorem not_universal_sublinear_toughness (p q C : ℕ) (hpq : p < q) :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (_ : Nontrivial α)
      (G : SimpleGraph α) (S : Finset α),
      G.Connected ∧
      largestInducedTreeSize G - 2 ≤ vertexConnectivity G ∧
      p * S.card + q * C * vertexConnectivity G <
        q * Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent := by
  let L : ℕ := 2 * (q * C) + 5
  let t : ℕ := q * L * L + L
  let m : ℕ := t - (q * C + 1)
  have hLdef : L = 2 * (q * C) + 5 := rfl
  have htdef : t = q * L * L + L := rfl
  have hmdef : m = t - (q * C + 1) := rfl
  have hq : 1 ≤ q := by omega
  have hL : 5 ≤ L := by omega
  have hlt_L : q * C + 1 < L := by omega
  have hqLL_pos : 0 < q * L * L := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hL_lt_t : L < t := by omega
  have ht : 1 ≤ t := by omega
  have hm : 1 ≤ m := by omega
  have hcond : (L - 1) + 2 * m ≤ 2 * t + 2 := by omega
  have : Nontrivial (CycleTrapV L t m) := ⟨⟨Sum.inl (⟨0, by omega⟩, ⟨0, ht⟩),
    Sum.inr (⟨0, by omega⟩, ⟨0, hm⟩), by simp⟩⟩
  let S : Finset (CycleTrapV L t m) := Finset.univ.image Sum.inl
  refine ⟨CycleTrapV L t m, inferInstance, inferInstance, inferInstance,
    cycleBlowupTrap L t m hL, S,
    cycleBlowupTrap_connected hL ht hm,
    cycleBlowupTrap_wow199 hL ht hm hcond, ?_⟩
  have hκ := cycleBlowupTrap_kappa_eq hL ht hm
  obtain ⟨hSc, hCc⟩ := cycleBlowupTrap_sep_comps (t := t) (m := m) hL
  dsimp only [S] at hSc hCc ⊢
  rw [hSc, hCc, hκ]
  -- Algebraic proof: `p * (L * t) + q * C * (2 * t) < q * (L * m)`.
  have h1 : q * C + 1 ≤ t := by omega
  have hLm : L * m + L * (q * C + 1) = L * t := by
    rw [← Nat.mul_add, hmdef, Nat.sub_add_cancel h1]
  have hqLm : q * (L * m) + q * (L * (q * C + 1)) = q * (L * t) := by
    rw [← Nat.mul_add, hLm]
  have h5t : p * (L * t) + q * C * (2 * t) + 5 * t ≤ q * (L * t) := by
    have hp1 : p + 1 ≤ q := hpq
    have hsub : (p + 1) * (L * t) ≤ q * (L * t) := Nat.mul_le_mul_right _ hp1
    nlinarith
  have hrem : q * (L * (q * C + 1)) < 5 * t := by
    have hqpos : 0 < q := by omega
    have hLpos : 0 < L := by omega
    have hmul : q * (L * (q * C + 1)) < q * (L * L) :=
      Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hlt_L hLpos) hqpos
    have hassoc : q * (L * L) = q * L * L := (Nat.mul_assoc q L L).symm
    omega
  omega

end CycleBlowupRefutation

end WOW199
