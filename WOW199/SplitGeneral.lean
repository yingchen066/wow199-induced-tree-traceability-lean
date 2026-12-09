/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import WOW199.Defs
public import WOW199.ChvatalErdos
public import WOW199.ClawFreeP5Free
public import WOW199.ClawTraceable
public import WOW199.SplitTraceable

/-!
# General Split-Graph Traceability for WOWII Conjecture 199

Extending `WOW199.SplitTraceable` (`|K| < 2 * κ(G)`, all `κ ≥ 1`), this file proves two complete,
unconditional split-graph traceability theorems:

1. **`split_wow199_of_card_indep_eq_card_clique`** (*All `κ ≥ 1`, Balanced Boundary `|I| = |K|`*):
   Every connected split graph `G = (K, I)` with `|I| = |K|` and
   `largestInducedTreeSize G - 2 ≤ vertexConnectivity G` has a Hamiltonian path.
2. **`split_wow199_of_vertexConnectivity_le_three`** (*All Connected Split Graphs with `κ(G) ≤ 3`*):
   Every connected split graph `G = (K, I)` with `vertexConnectivity G ≤ 3` and
   `largestInducedTreeSize G - 2 ≤ vertexConnectivity G` has a Hamiltonian path (for ALL `|K|`
   and ALL `|I|`, with no clique-size restriction).
-/

@[expose] public section

namespace WOW199

open SimpleGraph

/-! ### Section 1: Plotkin Quadratic Sum Inequality & Balanced Boundary `|I| = |K|` (All `κ ≥ 1`) -/

/-- The Plotkin quadratic sum inequality for split graphs:
`2 * ∑ u ∈ I, c(u) * (|K| - c(u)) ≤ |K| * (|K| - 1) * k`. -/
lemma split_plotkin_sum
    {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {K I : Finset α} (hS : IsSplitGraph G K I)
    {k : ℕ} (htree : largestInducedTreeSize G ≤ k + 2) :
    open scoped Classical in
    2 * ∑ u ∈ I, (K.filter (G.Adj u)).card * (K.card - (K.filter (G.Adj u)).card) ≤
      K.card * (K.card - 1) * k := by
  classical
  set s := K.card
  let N (x : α) := I.filter (G.Adj x)
  let c (u : α) := (K.filter (G.Adj u)).card
  have hsum_sdiff_eq :
      ∑ x ∈ K, ∑ y ∈ K, (N x \ N y).card = ∑ u ∈ I, c u * (s - c u) := by
    have h1 : ∑ x ∈ K, ∑ y ∈ K, (N x \ N y).card =
        ∑ x ∈ K, ∑ y ∈ K, ∑ u ∈ I, (if G.Adj x u ∧ ¬G.Adj y u then 1 else 0) := by
      congr 1; ext x; congr 1; ext y
      have hfilt : N x \ N y = I.filter (fun u => G.Adj x u ∧ ¬G.Adj y u) := by
        ext u; simp only [N, Finset.mem_sdiff, Finset.mem_filter]; tauto
      rw [hfilt, Finset.card_filter]
    rw [h1]
    have h2 : ∑ x ∈ K, ∑ y ∈ K, ∑ u ∈ I, (if G.Adj x u ∧ ¬G.Adj y u then 1 else 0) =
        ∑ u ∈ I, ∑ x ∈ K, ∑ y ∈ K, (if G.Adj x u ∧ ¬G.Adj y u then 1 else 0) := by
      trans (∑ x ∈ K, ∑ u ∈ I, ∑ y ∈ K, (if G.Adj x u ∧ ¬G.Adj y u then 1 else 0))
      · congr 1; ext x; exact Finset.sum_comm
      · exact Finset.sum_comm
    rw [h2]
    congr 1; ext u
    have hcompl : (K.filter (fun y => ¬G.Adj y u)).card = s - c u := by
      have hadd : (K.filter (fun y => G.Adj y u)).card +
          (K.filter (fun y => ¬G.Adj y u)).card = s := by
        rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
        calc ∑ y ∈ K, ((if G.Adj y u then 1 else 0) + (if ¬G.Adj y u then 1 else 0))
            = ∑ _y ∈ K, 1 := Finset.sum_congr rfl (fun y _ => by split_ifs <;> omega)
          _ = s := by simp [s]
      have hsym : (K.filter (fun y => G.Adj y u)).card = c u := by
        congr 1; ext y; simp only [Finset.mem_filter, G.adj_comm]
      omega
    have hsym_card : (K.filter (fun x => G.Adj x u)).card = c u := by
      congr 1; ext x; simp only [Finset.mem_filter, G.adj_comm]
    calc ∑ x ∈ K, ∑ y ∈ K, (if G.Adj x u ∧ ¬G.Adj y u then 1 else 0)
        = ∑ x ∈ K, (if G.Adj x u then (K.filter (fun y => ¬G.Adj y u)).card else 0) := by
            congr 1; ext x
            by_cases hx : G.Adj x u
            · simp [hx, Finset.card_filter]
            · simp [hx]
      _ = (K.filter (fun x => G.Adj x u)).card * (K.filter (fun y => ¬G.Adj y u)).card := by
            rw [← Finset.sum_filter]; simp [Finset.sum_const, smul_eq_mul]
      _ = c u * (s - c u) := by rw [hsym_card, hcompl]
  have hsum_sym :
      2 * ∑ x ∈ K, ∑ y ∈ K, (N x \ N y).card =
        ∑ x ∈ K, ∑ y ∈ K, ((N x \ N y).card + (N y \ N x).card) := by
    have hswap : ∑ x ∈ K, ∑ y ∈ K, (N y \ N x).card = ∑ x ∈ K, ∑ y ∈ K, (N x \ N y).card :=
      Finset.sum_comm
    calc 2 * ∑ x ∈ K, ∑ y ∈ K, (N x \ N y).card
        = ∑ x ∈ K, ∑ y ∈ K, (N x \ N y).card + ∑ x ∈ K, ∑ y ∈ K, (N y \ N x).card := by
            rw [hswap, two_mul]
      _ = ∑ x ∈ K, ∑ y ∈ K, ((N x \ N y).card + (N y \ N x).card) := by
            simp only [Finset.sum_add_distrib]
  have hsum_ub :
      ∑ x ∈ K, ∑ y ∈ K, ((N x \ N y).card + (N y \ N x).card) ≤ s * (s - 1) * k := by
    calc ∑ x ∈ K, ∑ y ∈ K, ((N x \ N y).card + (N y \ N x).card)
        ≤ ∑ x ∈ K, ∑ y ∈ K, (if x = y then 0 else k) := by
            refine Finset.sum_le_sum (fun x hx => Finset.sum_le_sum (fun y hy => ?_))
            by_cases hxy : x = y
            · subst hxy; simp
            · simp only [hxy, ↓reduceIte]
              exact split_symmDiff_bound hS htree hx hy hxy
      _ = ∑ x ∈ K, (s - 1) * k := by
            refine Finset.sum_congr rfl (fun x hx => ?_)
            rw [← Finset.sum_filter_not_add_sum_filter K (fun y => x = y)]
            have h1 : (K.filter (fun y => x = y)).sum (fun y => if x = y then 0 else k) = 0 := by
              refine Finset.sum_eq_zero (fun y hy => ?_)
              simp [(Finset.mem_filter.mp hy).2]
            have h2 : K.filter (fun y => ¬x = y) = K.erase x := by
              ext y; simp only [Finset.mem_filter, Finset.mem_erase]
              exact ⟨fun ⟨h1, h2⟩ => ⟨Ne.symm h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, Ne.symm h1⟩⟩
            have h3 : (K.erase x).sum (fun y => if x = y then 0 else k) = (s - 1) * k := by
              have hconst : (K.erase x).sum (fun y => if x = y then 0 else k) =
                  (K.erase x).sum (fun _ => k) := by
                refine Finset.sum_congr rfl (fun y hy => ?_)
                have hne : x ≠ y := (Finset.mem_erase.mp hy).1.symm
                simp [hne]
              rw [hconst, Finset.sum_const, Finset.card_erase_of_mem hx, smul_eq_mul]
            rw [h1, Nat.add_zero, h2, h3]
      _ = s * (s - 1) * k := by
            rw [Finset.sum_const, smul_eq_mul, Nat.mul_assoc]
  rw [← hsum_sdiff_eq, hsum_sym]
  exact hsum_ub

/-- **Balanced Split-Graph Traceability (`|I| = |K|`, All `κ ≥ 1`)**:
Every connected split graph `G = (K, I)` with `|I| = |K|` and
`largestInducedTreeSize G - 2 ≤ vertexConnectivity G` has a Hamiltonian path. -/
theorem split_wow199_of_card_indep_eq_card_clique
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) {K I : Finset α} (hS : IsSplitGraph G K I)
    (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hIK : I.card = K.card) :
    HasHamiltonianPath G := by
  classical
  set k := vertexConnectivity G
  set s := K.card
  by_cases hlt : s < 2 * k
  · exact split_wow199_of_card_clique_lt_two_mul G hS hconn hκ hlt
  have hk1 : 1 ≤ k := one_le_vertexConnectivity_of_connected hconn
  have htree : largestInducedTreeSize G ≤ k + 2 := by omega
  have hI2 : 2 ≤ I.card := by omega
  have hdegI : ∀ u ∈ I, k ≤ (K.filter (G.Adj u)).card :=
    fun u hu => split_vertexConnectivity_le_deg hS hI2 hu
  have hdegK : ∀ x ∈ K, (I.filter (G.Adj x)).card ≤ k + 1 :=
    fun x hx => split_star_bound hS htree hx
  have hplot := (split_plotkin_bound hS hk1 htree hdegI).1
  have hs_cases : s = 2 * k ∨ s = 2 * k + 1 := by omega
  have hsum_eq := split_sum_deg_eq G K I
  have hplot_sum := split_plotkin_sum hS htree
  -- Build the padded bipartite graph `B'` of part size `m = s + 1` (with `qDummy = 1`).
  set m := s + 1
  have hm2 : 2 ≤ m := by omega
  let X := ↥K ⊕ Unit
  let Y := ↥I ⊕ Fin (K.card + 1 - I.card)
  let B : X → Y → Prop := fun x y =>
    match x, y with
    | Sum.inl kx, Sum.inl iy => G.Adj kx.1 iy.1
    | _, _ => True
  have hXcard : Fintype.card X = m := by simp [X, m, s, Fintype.card_sum, Fintype.card_coe]
  have hYcard : Fintype.card Y = m := by
    simp [Y, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]; omega
  have hdegX_dummy : ∀ u : Unit, (Finset.univ.filter (fun y : Y => B (Sum.inr u) y)).card = m := by
    intro u
    have : Finset.univ.filter (fun y : Y => B (Sum.inr u) y) = Finset.univ := by ext y; simp [B]
    rw [this, Finset.card_univ, hYcard]
  have hdegY_dummy : ∀ d : Fin (K.card + 1 - I.card),
      (Finset.univ.filter (fun x : X => B x (Sum.inr d))).card = m := by
    intro d
    have : Finset.univ.filter (fun x : X => B x (Sum.inr d)) = Finset.univ := by
      ext x; cases x <;> simp [B]
    rw [this, Finset.card_univ, hXcard]
  have hdegX_real : ∀ kx : ↥K,
      (Finset.univ.filter (fun y : Y => B (Sum.inl kx) y)).card =
        (I.filter (G.Adj kx.1)).card + 1 := by
    intro kx
    let fL : Finset Y := (Finset.univ.filter (fun iy : ↥I => G.Adj kx.1 iy.1)).map
      ⟨Sum.inl, Sum.inl_injective⟩
    let fR : Finset Y := (Finset.univ : Finset (Fin (K.card + 1 - I.card))).map
      ⟨Sum.inr, Sum.inr_injective⟩
    have heq : Finset.univ.filter (fun y : Y => B (Sum.inl kx) y) = fL ∪ fR := by
      ext y; cases y <;> simp [fL, fR, B]
    have hdisj : Disjoint fL fR := by
      rw [Finset.disjoint_left]; intro y h1 h2
      simp only [fL, fR, Finset.mem_map] at h1 h2
      obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, heq'⟩ := h2; exact Sum.inr_ne_inl heq'
    rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
      Finset.card_univ, Fintype.card_fin]
    have hq1 : K.card + 1 - I.card = 1 := by omega
    rw [hq1]; congr 1
    refine Finset.card_bij (fun iy _ => iy.1)
      (fun iy hiy => Finset.mem_filter.mpr ⟨iy.2, (Finset.mem_filter.mp hiy).2⟩)
      (fun a _ b _ hab => Subtype.ext hab)
      (fun u hu => ⟨⟨u, (Finset.mem_filter.mp hu).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩, rfl⟩)
  have hdegY_real : ∀ iy : ↥I,
      (Finset.univ.filter (fun x : X => B x (Sum.inl iy))).card =
        (K.filter (G.Adj iy.1)).card + 1 := by
    intro iy
    let fL : Finset X := (Finset.univ.filter (fun kx : ↥K => G.Adj kx.1 iy.1)).map
      ⟨Sum.inl, Sum.inl_injective⟩
    let fR : Finset X := {Sum.inr ()}
    have heq : Finset.univ.filter (fun x : X => B x (Sum.inl iy)) = fL ∪ fR := by
      ext x; cases x with | inl _ => simp [fL, fR, B] | inr u => cases u; simp [fL, fR, B]
    have hdisj : Disjoint fL fR := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [fL, fR, Finset.mem_map, Finset.mem_singleton] at h1 h2
      obtain ⟨_, _, rfl⟩ := h1; exact Sum.inl_ne_inr h2
    rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_singleton]
    congr 1
    refine Finset.card_bij (fun kx _ => kx.1)
      (fun kx hkx => Finset.mem_filter.mpr ⟨kx.2, (Finset.mem_filter.mp hkx).2.symm⟩)
      (fun a _ b _ hab => Subtype.ext hab)
      (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.symm⟩, rfl⟩)
  -- Helper: from `X_{≤ r}` (size `≥ m - q`) extract `K_{≤ r - 1} ⊆ K` of the same size.
  have hKlow_card : ∀ (r q : ℕ), r < m →
      m - q ≤ (Finset.univ.filter (fun x : X => (Finset.univ.filter (fun y : Y => B x y)).card ≤ r)).card →
      m - q ≤ (K.filter (fun x => (I.filter (G.Adj x)).card + 1 ≤ r)).card := by
    intro r q hr hXcnt
    let FX := Finset.univ.filter (fun x : X => (Finset.univ.filter (fun y : Y => B x y)).card ≤ r)
    have hbij : FX.card ≤ (K.filter (fun x => (I.filter (G.Adj x)).card + 1 ≤ r)).card := by
      refine Finset.card_le_card_of_injOn (fun x => match x with | Sum.inl kx => kx.1 | Sum.inr _ => Classical.choice ⟨(Finset.card_pos.mp (by omega : 0 < K.card)).choose⟩)
        (fun x hx => ?_) (fun a ha b hb hab => ?_)
      · cases x with
        | inr u =>
          have hdeg := (Finset.mem_filter.mp hx).2
          have hm_le : m ≤ r := by rw [← hdegX_dummy u]; convert hdeg
          omega
        | inl kx =>
          have hdeg := (Finset.mem_filter.mp hx).2
          have hdeg' : (I.filter (G.Adj kx.1)).card + 1 ≤ r := by rw [← hdegX_real kx]; convert hdeg
          exact Finset.mem_filter.mpr ⟨kx.2, hdeg'⟩
      · cases a with
        | inr u =>
          have hdeg := (Finset.mem_filter.mp ha).2
          have hm_le : m ≤ r := by rw [← hdegX_dummy u]; convert hdeg
          omega
        | inl ka =>
          cases b with
          | inr u =>
            have hdeg := (Finset.mem_filter.mp hb).2
            have hm_le : m ≤ r := by rw [← hdegX_dummy u]; convert hdeg
            omega
          | inl kb => exact congrArg Sum.inl (Subtype.ext hab)
    change m - q ≤ FX.card at hXcnt
    omega
  -- Helper: if `∃ u₀ ∈ I, c(u₀) = s`, then `2 ≤ r` in any Chvátal violation `(r, q)`.
  have hr_ge2_of_univ : ∀ (r q : ℕ), q < m →
      (∃ u₀ ∈ I, (K.filter (G.Adj u₀)).card = s) →
      m - r ≤ (Finset.univ.filter (fun y : Y => (Finset.univ.filter (fun x : X => B x y)).card ≤ q)).card →
      2 ≤ r := by
    intro r q hq ⟨u₀, hu₀I, hu₀deg⟩ hYcnt
    let FY := Finset.univ.filter (fun y : Y => (Finset.univ.filter (fun x : X => B x y)).card ≤ q)
    let y0 : Y := Sum.inl ⟨u₀, hu₀I⟩
    let d0 : Y := Sum.inr ⟨0, by omega⟩
    have hy0_not : y0 ∉ FY := by
      intro hm; have hd := (Finset.mem_filter.mp hm).2; rw [hdegY_real ⟨u₀, hu₀I⟩, hu₀deg] at hd; omega
    have hd0_not : d0 ∉ FY := by
      intro hm; have hd := (Finset.mem_filter.mp hm).2; rw [hdegY_dummy] at hd; omega
    have hsub : FY ⊆ (Finset.univ.erase y0).erase d0 := by
      intro y hy
      refine Finset.mem_erase.mpr ⟨fun h => hd0_not (h ▸ hy),
        Finset.mem_erase.mpr ⟨fun h => hy0_not (h ▸ hy), Finset.mem_univ y⟩⟩
    have hne : d0 ≠ y0 := Sum.inr_ne_inl
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ d0⟩),
      Finset.card_erase_of_mem (Finset.mem_univ y0), Finset.card_univ, hYcard] at hle
    change m - r ≤ FY.card at hYcnt
    omega
  -- Helper: edge-sum upper bound from `t0` vertices of `K` having `d_x ≤ r - 1` (for `r ≤ k + 2`).
  have hsumK_ub' : ∀ (r t0 : ℕ), 1 ≤ r → r ≤ k + 2 → t0 ≤ s →
      t0 ≤ (K.filter (fun x => (I.filter (G.Adj x)).card + 1 ≤ r)).card →
      ∑ x ∈ K, (I.filter (G.Adj x)).card ≤ t0 * (r - 1) + (s - t0) * (k + 1) := by
    intro r t0 hr1 hrk ht0s hlow
    let L := K.filter (fun x => (I.filter (G.Adj x)).card + 1 ≤ r)
    change t0 ≤ L.card at hlow
    have hLsub : L ⊆ K := Finset.filter_subset _ _
    have hsplit : ∑ x ∈ K, (I.filter (G.Adj x)).card =
        ∑ x ∈ L, (I.filter (G.Adj x)).card + ∑ x ∈ K \ L, (I.filter (G.Adj x)).card := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hLsub]
    have h1 : ∑ x ∈ L, (I.filter (G.Adj x)).card ≤ L.card * (r - 1) := by
      calc ∑ x ∈ L, (I.filter (G.Adj x)).card
          ≤ ∑ _x ∈ L, (r - 1) := Finset.sum_le_sum (fun x hx => by have := (Finset.mem_filter.mp hx).2; omega)
        _ = L.card * (r - 1) := by simp [Finset.sum_const, smul_eq_mul]
    have h2 : ∑ x ∈ K \ L, (I.filter (G.Adj x)).card ≤ (s - L.card) * (k + 1) := by
      calc ∑ x ∈ K \ L, (I.filter (G.Adj x)).card
          ≤ ∑ _x ∈ K \ L, (k + 1) := Finset.sum_le_sum (fun x hx => hdegK x (Finset.mem_sdiff.mp hx).1)
        _ = (K \ L).card * (k + 1) := by simp [Finset.sum_const, smul_eq_mul]
        _ = (s - L.card) * (k + 1) := by rw [Finset.card_sdiff_of_subset hLsub]
    have hLle : L.card ≤ s := Finset.card_le_card hLsub
    have hdiff : (L.card - t0) * (r - 1) ≤ (L.card - t0) * (k + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have hA : L.card * (r - 1) = t0 * (r - 1) + (L.card - t0) * (r - 1) := by
      rw [← Nat.add_mul, Nat.add_sub_cancel' hlow]
    have hB : (s - t0) * (k + 1) = (s - L.card) * (k + 1) + (L.card - t0) * (k + 1) := by
      rw [← Nat.add_mul]; congr 1; omega
    omega
  -- Helper: `2 ≤ r ≤ k + 1 → k < r * (k + 2 - r)`.
  have hquad_gt_k : ∀ r : ℕ, 2 ≤ r → r ≤ k + 1 → k < r * (k + 2 - r) := by
    intro r hr2 hrk
    by_cases htop : r = k + 1
    · subst htop; simp [show k + 2 - (k + 1) = 1 by omega]
    · have hle : r ≤ k := by omega
      have hnonneg : 2 * k ≤ r * (k + 2 - r) := by
        -- `r * (k + 2 - r) - 2*k = (r - 2) * (k - r)`!
        have h1 : 2 * k + (r - 2) * (k - r) = r * (k + 2 - r) := by
          have ha : r * (k + 2 - r) = 2 * (k + 2 - r) + (r - 2) * (k + 2 - r) := by
            rw [← Nat.add_mul, Nat.add_sub_cancel' hr2]
          have hb : (r - 2) * (k + 2 - r) = (r - 2) * 2 + (r - 2) * (k - r) := by
            rw [← Nat.mul_add]; congr 1; omega
          rw [ha, hb]
          have hc : 2 * (k + 2 - r) + (r - 2) * 2 = 2 * k := by
            rw [Nat.mul_comm (r - 2) 2, ← Nat.mul_add]; congr 1; omega
          omega
        omega
      omega
  -- Verify Chvátal's condition on `B'`!
  have hham : HasBipHamCycle m B := by
    refine bipartite_chvatal_hamiltonian hm2 hXcard hYcard B ?_
    intro r q hr hq hrq ⟨hXcnt, hYcnt⟩
    -- Since `r < m`, `Y_{≤ q}` is nonempty, forcing `q ≥ k + 1`.
    have hYne : (Finset.univ.filter (fun y : Y =>
        (Finset.univ.filter (fun x : X => B x y)).card ≤ q)).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨y1, hy1⟩ := hYne
    have hy1_deg := (Finset.mem_filter.mp hy1).2
    have hq_ge : k + 1 ≤ q := by
      cases y1 with
      | inr d => rw [hdegY_dummy d] at hy1_deg; omega
      | inl iy => rw [hdegY_real iy] at hy1_deg; have := hdegI iy.1 iy.2; omega
    -- Also `r ≥ 1` since `d0` dummy in `Y` has degree `m > q`.
    have hr_ge1 : 1 ≤ r := by
      let FY := Finset.univ.filter (fun y : Y => (Finset.univ.filter (fun x : X => B x y)).card ≤ q)
      let d0 : Y := Sum.inr ⟨0, by omega⟩
      have hd0_not : d0 ∉ FY := by
        intro hm; have hd := (Finset.mem_filter.mp hm).2; rw [hdegY_dummy] at hd; omega
      have hle := Finset.card_le_card (show FY ⊆ Finset.univ.erase d0 from
        fun y hy => Finset.mem_erase.mpr ⟨fun h => hd0_not (h ▸ hy), Finset.mem_univ y⟩)
      rw [Finset.card_erase_of_mem (Finset.mem_univ d0), Finset.card_univ, hYcard] at hle
      change m - r ≤ FY.card at hYcnt
      omega
    have hKlow := hKlow_card r q hr hXcnt
    rcases hs_cases with hs2k | hs2k1
    · -- **Case `s = t = 2 * k`** (`m = 2 * k + 1`, `r ≤ k`).
      have hr_le_k : r ≤ k := by omega
      by_cases huniv : ∃ u₀ ∈ I, (K.filter (G.Adj u₀)).card = s
      · have hr2 : 2 ≤ r := hr_ge2_of_univ r q hq huniv hYcnt
        obtain ⟨u₀, hu₀I, hu₀deg⟩ := huniv
        have hsumI_lb : 2 * k * k + k ≤ ∑ u ∈ I, (K.filter (G.Adj u)).card := by
          rw [← Finset.add_sum_erase I _ hu₀I, hu₀deg]
          have hrest : (2 * k - 1) * k ≤ ∑ u ∈ I.erase u₀, (K.filter (G.Adj u)).card := by
            calc (2 * k - 1) * k
                = (I.erase u₀).card * k := by rw [Finset.card_erase_of_mem hu₀I]; congr 1; omega
              _ = ∑ _u ∈ I.erase u₀, k := by simp [Finset.sum_const, smul_eq_mul]
              _ ≤ ∑ u ∈ I.erase u₀, (K.filter (G.Adj u)).card :=
                  Finset.sum_le_sum (fun u hu => hdegI u (Finset.mem_erase.mp hu).2)
          have h1 : (2 * k - 1) * k + s = 2 * k * k + k := by
            rw [hs2k, Nat.sub_mul, Nat.one_mul]
            have : k ≤ 2 * k * k := by
              calc k = 1 * k := (Nat.one_mul k).symm
                _ ≤ (2 * k) * k := Nat.mul_le_mul_right k (by omega)
            omega
          omega
        have hsumK := hsumK_ub' r r hr_ge1 (by omega) (by omega) (by omega)
        -- `r * (r - 1) + (2*k - r) * (k + 1) + r * (k + 2 - r) = 2*k * (k + 1)`.
        have hident : r * (r - 1) + (s - r) * (k + 1) + r * (k + 2 - r) = 2 * k * (k + 1) := by
          have h1 : r * (r - 1) + r * (k + 2 - r) = r * (k + 1) := by
            rw [← Nat.mul_add]; congr 1; omega
          have h2 : r * (k + 1) + (s - r) * (k + 1) = s * (k + 1) := by
            rw [← Nat.add_mul, Nat.add_sub_cancel' (by omega)]
          rw [hs2k] at h2 ⊢; omega
        have h2kk : 2 * k * (k + 1) = 2 * k * k + 2 * k := by rw [Nat.mul_add, Nat.mul_one]
        have hgt := hquad_gt_k r hr2 (by omega)
        omega
      · -- No `u₀ ∈ I` has `c(u₀) = 2*k`. Let `p = r - 1 ∈ [0, k - 1]`.
        have hsumI_lb : 2 * k * k ≤ ∑ u ∈ I, (K.filter (G.Adj u)).card := by
          calc 2 * k * k = I.card * k := by rw [hIK, hs2k]
            _ = ∑ _u ∈ I, k := by simp [Finset.sum_const, smul_eq_mul]
            _ ≤ ∑ u ∈ I, (K.filter (G.Adj u)).card := Finset.sum_le_sum hdegI
        -- Check `r = 1` (`d_x = 0` for some `x₀ ∈ K`) first!
        by_cases hr1 : r = 1
        · have hLne : (K.filter (fun x => (I.filter (G.Adj x)).card + 1 ≤ r)).Nonempty :=
            Finset.card_pos.mp (by omega)
          obtain ⟨x₀, hx₀⟩ := hLne
          have hx₀K : x₀ ∈ K := (Finset.mem_filter.mp hx₀).1
          have hx₀deg : (I.filter (G.Adj x₀)).card = 0 := by have := (Finset.mem_filter.mp hx₀).2; omega
          have hx₀emp : I.filter (G.Adj x₀) = ∅ := Finset.card_eq_zero.mp hx₀deg
          have hle_k : ∀ y ∈ K.erase x₀, (I.filter (G.Adj y)).card ≤ k := by
            intro y hy
            have hyK := (Finset.mem_erase.mp hy).2
            have hne := (Finset.mem_erase.mp hy).1
            have hsd := split_symmDiff_bound hS htree hyK hx₀K hne
            rw [hx₀emp, Finset.sdiff_empty] at hsd; omega
          have hsum_le : ∑ x ∈ K, (I.filter (G.Adj x)).card ≤ (2 * k - 1) * k := by
            rw [← Finset.add_sum_erase K _ hx₀K, hx₀deg, Nat.zero_add]
            calc ∑ y ∈ K.erase x₀, (I.filter (G.Adj y)).card
                ≤ ∑ _y ∈ K.erase x₀, k := Finset.sum_le_sum hle_k
              _ = (K.erase x₀).card * k := by simp [Finset.sum_const, smul_eq_mul]
              _ = (2 * k - 1) * k := by rw [Finset.card_erase_of_mem hx₀K, show K.card = s from rfl, hs2k]
          have hsub : (2 * k - 1) * k + k = 2 * k * k := by
            rw [Nat.sub_mul, Nat.one_mul]
            have : k ≤ 2 * k * k := by
              calc k = 1 * k := (Nat.one_mul k).symm
                _ ≤ (2 * k) * k := Nat.mul_le_mul_right k (by omega)
            omega
          omega
        · -- `2 ≤ r ≤ k`: `r * (k + 2 - r) ≥ 2 * k`, with equality forcing `∀ u ∈ I, c(u) = k`, contradicting Plotkin!
          have hr2 : 2 ≤ r := by omega
          have hsumK := hsumK_ub' r r hr_ge1 (by omega) (by omega) (by omega)
          have hident : r * (r - 1) + (s - r) * (k + 1) + r * (k + 2 - r) = 2 * k * (k + 1) := by
            have h1 : r * (r - 1) + r * (k + 2 - r) = r * (k + 1) := by
              rw [← Nat.mul_add]; congr 1; omega
            have h2 : r * (k + 1) + (s - r) * (k + 1) = s * (k + 1) := by
              rw [← Nat.add_mul, Nat.add_sub_cancel' (by omega)]
            rw [hs2k] at h2 ⊢; omega
          have h2kk : 2 * k * (k + 1) = 2 * k * k + 2 * k := by rw [Nat.mul_add, Nat.mul_one]
          have hquad_ge : 2 * k ≤ r * (k + 2 - r) := by
            have ha : r * (k + 2 - r) = 2 * (k + 2 - r) + (r - 2) * (k + 2 - r) := by
              rw [← Nat.add_mul, Nat.add_sub_cancel' hr2]
            have hb : (r - 2) * (k + 2 - r) = (r - 2) * 2 + (r - 2) * (k - r) := by
              rw [← Nat.mul_add]; congr 1; omega
            have hc : 2 * (k + 2 - r) + (r - 2) * 2 = 2 * k := by
              rw [Nat.mul_comm (r - 2) 2, ← Nat.mul_add]; congr 1; omega
            omega
          -- Hence equality holds: `∑ u ∈ I, c(u) = 2 * k * k`, forcing `∀ u ∈ I, c(u) = k`!
          have hsum_eq_2kk : ∑ u ∈ I, (K.filter (G.Adj u)).card = 2 * k * k := by omega
          have hall_k : ∀ u ∈ I, (K.filter (G.Adj u)).card = k := by
            intro u hu
            by_contra hne
            have hgt : k + 1 ≤ (K.filter (G.Adj u)).card := by have := hdegI u hu; omega
            have hlb : 2 * k * k + 1 ≤ ∑ v ∈ I, (K.filter (G.Adj v)).card := by
              rw [← Finset.add_sum_erase I _ hu]
              have hrest : (2 * k - 1) * k ≤ ∑ v ∈ I.erase u, (K.filter (G.Adj v)).card := by
                calc (2 * k - 1) * k = (I.erase u).card * k := by rw [Finset.card_erase_of_mem hu]; congr 1; omega
                  _ = ∑ _v ∈ I.erase u, k := by simp [Finset.sum_const, smul_eq_mul]
                  _ ≤ ∑ v ∈ I.erase u, (K.filter (G.Adj v)).card :=
                      Finset.sum_le_sum (fun v hv => hdegI v (Finset.mem_erase.mp hv).2)
              have h1 : (2 * k - 1) * k + k = 2 * k * k := by
                rw [Nat.sub_mul, Nat.one_mul]
                have : k ≤ 2 * k * k := by
                  calc k = 1 * k := (Nat.one_mul k).symm
                    _ ≤ (2 * k) * k := Nat.mul_le_mul_right k (by omega)
                omega
              omega
            omega
          -- Plug `c(u) = k` into `hplot_sum`: `2 * (2*k * (k * k)) ≤ 2*k * (2*k - 1) * k` → contradiction!
          have hLplot : ∑ u ∈ I, (K.filter (G.Adj u)).card * (K.card - (K.filter (G.Adj u)).card) =
              2 * k * (k * k) := by
            calc ∑ u ∈ I, (K.filter (G.Adj u)).card * (K.card - (K.filter (G.Adj u)).card)
                = ∑ _u ∈ I, k * k := Finset.sum_congr rfl (fun u hu => by rw [hall_k u hu]; congr 1; omega)
              _ = I.card * (k * k) := by simp [Finset.sum_const, smul_eq_mul]
              _ = 2 * k * (k * k) := by rw [hIK, hs2k]
          rw [hLplot] at hplot_sum
          have hRplot : K.card * (K.card - 1) * k + 2 * k * k = 2 * (2 * k * (k * k)) := by
            have h1 : K.card = 2 * k := hs2k
            rw [h1]
            have h2 : (2 * k - 1) * k + k = 2 * k * k := by
              rw [Nat.sub_mul, Nat.one_mul]
              have : k ≤ 2 * k * k := by
                calc k = 1 * k := (Nat.one_mul k).symm
                  _ ≤ (2 * k) * k := Nat.mul_le_mul_right k (by omega)
              omega
            calc 2 * k * (2 * k - 1) * k + 2 * k * k
                = 2 * k * ((2 * k - 1) * k + k) := by rw [Nat.mul_assoc, ← Nat.mul_add]
              _ = 2 * k * (2 * k * k) := by rw [h2]
              _ = 2 * (2 * k * (k * k)) := by
                    calc 2 * k * (2 * k * k) = 2 * (k * (2 * k * k)) := Nat.mul_assoc 2 k _
                      _ = 2 * (2 * k * k * k) := by rw [Nat.mul_comm k (2 * k * k)]
                      _ = 2 * (2 * k * (k * k)) := by rw [Nat.mul_assoc (2 * k) k k]
          have hpos : 0 < 2 * k * k := Nat.mul_pos (by omega) hk1
          omega
    · -- **Case `s = t = 2 * k + 1`** (`m = 2 * k + 2`): Plotkin forces `∃ u₀ ∈ I, c(u₀) = 2 * k + 1`!
      have huniv : ∃ u₀ ∈ I, (K.filter (G.Adj u₀)).card = s := by
        by_contra hnone
        push Not at hnone
        -- For every `u ∈ I`, `δ(u) := c(u) - k ≤ k`, so `δ(u)^2 ≤ k * δ(u)`.
        let δ (u : α) := (K.filter (G.Adj u)).card - k
        have hδ_le : ∀ u ∈ I, δ u ≤ k := by
          intro u hu
          have hle : (K.filter (G.Adj u)).card ≤ s := Finset.card_filter_le K _
          have hne := hnone u hu
          dsimp [δ]; omega
        have hterm : ∀ u ∈ I,
            (K.filter (G.Adj u)).card * (s - (K.filter (G.Adj u)).card) + δ u * δ u =
              k * (k + 1) + δ u := by
          intro u hu
          have hc_ge := hdegI u hu
          have hc_le : (K.filter (G.Adj u)).card ≤ s := Finset.card_filter_le K _
          set d := δ u
          have hce : (K.filter (G.Adj u)).card = k + d := by dsimp [d, δ]; omega
          rw [hce, show s - (k + d) = k + 1 - d by omega]
          have hd_le : d ≤ k + 1 := by have := hδ_le u hu; omega
          have h1 : (k + d) * (k + 1 - d) + d * d = (k + d) * (k + 1 - d) + d * d := rfl
          have h2 : (k + d) * (k + 1 - d) + (k + d) * d = (k + d) * (k + 1) := by
            rw [← Nat.mul_add, Nat.sub_add_cancel hd_le]
          have h3 : (k + d) * (k + 1) = k * (k + 1) + d * k + d := by
            rw [Nat.add_mul, Nat.mul_add d k 1, Nat.mul_one, ← Nat.add_assoc]
          have h4 : (k + d) * d = d * k + d * d := by
            rw [Nat.add_mul, Nat.mul_comm k d]
          omega
        have hsum_id :
            ∑ u ∈ I, (K.filter (G.Adj u)).card * (s - (K.filter (G.Adj u)).card) +
              ∑ u ∈ I, δ u * δ u =
            (2 * k + 1) * (k * (k + 1)) + ∑ u ∈ I, δ u := by
          rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
            Finset.sum_const, smul_eq_mul, hIK, hs2k1]
        have hplot_half :
            ∑ u ∈ I, (K.filter (G.Adj u)).card * (s - (K.filter (G.Adj u)).card) ≤
              (2 * k + 1) * (k * k) := by
          have hR : K.card * (K.card - 1) * k = 2 * ((2 * k + 1) * (k * k)) := by
            have : K.card = 2 * k + 1 := hs2k1
            rw [this, show 2 * k + 1 - 1 = 2 * k by omega]
            calc (2 * k + 1) * (2 * k) * k = (2 * k + 1) * (2 * (k * k)) := by
                    rw [Nat.mul_assoc (2 * k + 1), Nat.mul_assoc 2 k k]
              _ = 2 * ((2 * k + 1) * (k * k)) := Nat.mul_left_comm (2 * k + 1) 2 (k * k)
          rw [hR] at hplot_sum
          exact Nat.le_of_mul_le_mul_left hplot_sum (by decide : 0 < 2)
        have hsumδ_le : ∑ u ∈ I, δ u ≤ 2 * k + 1 := by
          have h1 : ∑ u ∈ I, (K.filter (G.Adj u)).card = (2 * k + 1) * k + ∑ u ∈ I, δ u := by
            have hcon : ∑ u ∈ I, (K.filter (G.Adj u)).card = ∑ u ∈ I, (k + δ u) :=
              Finset.sum_congr rfl (fun u hu => by have := hdegI u hu; dsimp [δ]; omega)
            rw [hcon, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hIK, hs2k1]
          have h2 : ∑ x ∈ K, (I.filter (G.Adj x)).card ≤ (2 * k + 1) * (k + 1) := by
            calc ∑ x ∈ K, (I.filter (G.Adj x)).card
                ≤ ∑ _x ∈ K, (k + 1) := Finset.sum_le_sum hdegK
              _ = K.card * (k + 1) := by simp [Finset.sum_const, smul_eq_mul]
              _ = (2 * k + 1) * (k + 1) := by rw [show K.card = s from rfl, hs2k1]
          have h3 : (2 * k + 1) * (k + 1) = (2 * k + 1) * k + (2 * k + 1) := by
            rw [Nat.mul_add, Nat.mul_one]
          omega
        have hsumδ2_le : ∑ u ∈ I, δ u * δ u ≤ k * ∑ u ∈ I, δ u := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum (fun u hu => Nat.mul_le_mul_right (δ u) (hδ_le u hu))
        have hstep : (2 * k + 1) * (k * (k + 1)) = (2 * k + 1) * (k * k) + (2 * k + 1) * k := by
          rw [Nat.mul_add k k 1, Nat.mul_one, Nat.mul_add]
        have hbound : (2 * k + 1) * k + ∑ u ∈ I, δ u ≤ k * ∑ u ∈ I, δ u := by omega
        have hbound2 : (2 * k + 1) * k ≤ (k - 1) * ∑ u ∈ I, δ u := by
          have hmul : k * ∑ u ∈ I, δ u = (k - 1) * ∑ u ∈ I, δ u + ∑ u ∈ I, δ u := by
            have hk : k = (k - 1) + 1 := by omega
            conv_lhs => rw [hk]
            rw [Nat.add_mul, Nat.one_mul]
          omega
        have hbound3 : (k - 1) * ∑ u ∈ I, δ u ≤ (k - 1) * (2 * k + 1) :=
          Nat.mul_le_mul_left _ hsumδ_le
        have hbound4 : (2 * k + 1) * k = (k - 1) * (2 * k + 1) + (2 * k + 1) := by
          calc (2 * k + 1) * k = k * (2 * k + 1) := Nat.mul_comm _ _
            _ = ((k - 1) + 1) * (2 * k + 1) := by rw [Nat.sub_add_cancel hk1]
            _ = (k - 1) * (2 * k + 1) + (2 * k + 1) := by rw [Nat.add_mul, Nat.one_mul]
        omega
      -- Now use `huniv` to contradict Chvátal on `B'`!
      have hr2 : 2 ≤ r := hr_ge2_of_univ r q hq huniv hYcnt
      have hr_le : r ≤ k + 1 := by omega
      obtain ⟨u₀, hu₀I, hu₀deg⟩ := huniv
      have hsumI_lb : 2 * k * k + 2 * k + 1 ≤ ∑ u ∈ I, (K.filter (G.Adj u)).card := by
        rw [← Finset.add_sum_erase I _ hu₀I, hu₀deg]
        have hrest : 2 * k * k ≤ ∑ u ∈ I.erase u₀, (K.filter (G.Adj u)).card := by
          calc 2 * k * k = (I.erase u₀).card * k := by rw [Finset.card_erase_of_mem hu₀I]; congr 1; omega
            _ = ∑ _u ∈ I.erase u₀, k := by simp [Finset.sum_const, smul_eq_mul]
            _ ≤ ∑ u ∈ I.erase u₀, (K.filter (G.Adj u)).card :=
                Finset.sum_le_sum (fun u hu => hdegI u (Finset.mem_erase.mp hu).2)
        omega
      have hsumK := hsumK_ub' r r hr_ge1 (by omega) (by omega) (by omega)
      have hident : r * (r - 1) + (s - r) * (k + 1) + r * (k + 2 - r) = (2 * k + 1) * (k + 1) := by
        have h1 : r * (r - 1) + r * (k + 2 - r) = r * (k + 1) := by
          rw [← Nat.mul_add]; congr 1; omega
        have h2 : r * (k + 1) + (s - r) * (k + 1) = s * (k + 1) := by
          rw [← Nat.add_mul, Nat.add_sub_cancel' (by omega)]
        rw [hs2k1] at h2 ⊢; omega
      have hprod : (2 * k + 1) * (k + 1) = 2 * k * k + 3 * k + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
      have hgt := hquad_gt_k r hr2 hr_le
      omega
  exact split_hasHamiltonianPath_of_padded_bipHamCycle hS (by omega) hham

/-! ### Section 2: Complete Resolution for All Connected Split Graphs with `κ(G) ≤ 3` -/

/-- Helper: concatenate a list of vertex-disjoint nonempty chains whose first and last vertices all
lie in the clique `K` into a single adjacency chain. -/
private lemma isChain_flatten_clique_blocks {α : Type*} {G : SimpleGraph α} {K : Finset α}
    (hclique : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → G.Adj x y) :
    ∀ (Bs : List (List α)),
      Bs.flatten.Nodup →
      (∀ B ∈ Bs, ∃ hB : B ≠ [], B.IsChain G.Adj ∧ B.head hB ∈ K ∧ B.getLast hB ∈ K) →
      Bs.flatten.IsChain G.Adj := by
  intro Bs
  induction Bs with
  | nil => intro _ _; simp
  | cons B rest ih =>
    intro hnd hprops
    simp only [List.flatten_cons] at hnd ⊢
    obtain ⟨hBne, hBch, _, hBlastK⟩ := hprops B List.mem_cons_self
    have hrest_ch := ih (List.nodup_append.mp hnd).2.1 (fun P hP => hprops P (List.mem_cons_of_mem B hP))
    refine List.isChain_append.mpr ⟨hBch, hrest_ch, fun x hx y hy => ?_⟩
    rw [Option.mem_def, List.getLast?_eq_some_getLast hBne] at hx
    have hxEq : x = B.getLast hBne := (Option.some.inj hx).symm
    have hrest_ne : rest.flatten ≠ [] := by
      intro hemp; rw [hemp] at hy; simp at hy
    cases hreq : rest with
    | nil => simp [hreq] at hrest_ne
    | cons B₂ ts =>
      obtain ⟨hB2ne, _, hB2hK, _⟩ := hprops B₂ (hreq ▸ List.mem_cons_of_mem B List.mem_cons_self)
      have hyEq : y = B₂.head hB2ne := by
        rw [hreq, List.flatten_cons, Option.mem_def,
          List.head?_eq_some_head (List.append_ne_nil_of_left_ne_nil hB2ne _),
          List.head_append_of_ne_nil hB2ne] at hy
        exact (Option.some.inj hy).symm
      have hne : x ≠ y := by
        have hdisj := (List.nodup_append.mp hnd).2.2
        exact hdisj x (hxEq ▸ List.getLast_mem hBne) y (List.mem_of_head? hy)
      rw [hxEq, hyEq]
      exact hclique _ hBlastK _ hB2hK (hxEq ▸ hyEq ▸ hne)

/-- Elementary 4-matching lemma (Hall's theorem on 4 elements): given 4 finsets `N₀, N₁, N₂, N₃`
such that every `|N_i| ≥ 2`, every union of 3 has size `≥ 3`, and the union of all 4 has size `≥ 4`,
there exist 4 pairwise distinct elements `y₀ ∈ N₀, y₁ ∈ N₁, y₂ ∈ N₂, y₃ ∈ N₃`. -/
private lemma exists_four_matching {α : Type*} [DecidableEq α]
    (N₀ N₁ N₂ N₃ : Finset α)
    (h0 : 2 ≤ N₀.card) (h1 : 2 ≤ N₁.card) (h2 : 2 ≤ N₂.card) (h3 : 2 ≤ N₃.card)
    (h012 : 3 ≤ (N₀ ∪ N₁ ∪ N₂).card)
    (h013 : 3 ≤ (N₀ ∪ N₁ ∪ N₃).card)
    (h023 : 3 ≤ (N₀ ∪ N₂ ∪ N₃).card)
    (h123 : 3 ≤ (N₁ ∪ N₂ ∪ N₃).card)
    (hall : 4 ≤ (N₀ ∪ N₁ ∪ N₂ ∪ N₃).card) :
    ∃ y₀ y₁ y₂ y₃ : α,
      y₀ ∈ N₀ ∧ y₁ ∈ N₁ ∧ y₂ ∈ N₂ ∧ y₃ ∈ N₃ ∧
      y₀ ≠ y₁ ∧ y₀ ≠ y₂ ∧ y₀ ≠ y₃ ∧ y₁ ≠ y₂ ∧ y₁ ≠ y₃ ∧ y₂ ≠ y₃ := by
  -- Step 1: Build a 3-matching `(z₀, z₁, z₂)` on `(N₀, N₁, N₂)`.
  have h3m : ∃ z₀ z₁ z₂ : α, z₀ ∈ N₀ ∧ z₁ ∈ N₁ ∧ z₂ ∈ N₂ ∧ z₀ ≠ z₁ ∧ z₀ ≠ z₂ ∧ z₁ ≠ z₂ := by
    obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < N₀.card)
    obtain ⟨a₁, ha₁, ha₁₀⟩ := Finset.exists_mem_ne (by omega : 1 < N₁.card) a₀
    by_cases h2out : (N₂ \ {a₀, a₁}).Nonempty
    · obtain ⟨a₂, ha₂⟩ := h2out
      have h2m := (Finset.mem_sdiff.mp ha₂).1
      have h2n := (Finset.mem_sdiff.mp ha₂).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h2n
      exact ⟨a₀, a₁, a₂, ha₀, ha₁, h2m, ha₁₀.symm, Ne.symm h2n.1, Ne.symm h2n.2⟩
    · -- `N₂ ⊆ {a₀, a₁}` and `|N₂| ≥ 2`, so `a₀ ∈ N₂ ∧ a₁ ∈ N₂`!
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h2out
      have hN2eq : N₂ = {a₀, a₁} :=
        Finset.eq_of_subset_of_card_le h2out (by rw [Finset.card_pair ha₁₀.symm]; exact h2)
      have ha0_N2 : a₀ ∈ N₂ := hN2eq ▸ Finset.mem_insert_self a₀ _
      have ha1_N2 : a₁ ∈ N₂ := hN2eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a₁)
      have hrem : ((N₀ ∪ N₁ ∪ N₂) \ {a₀, a₁}).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have hle := Finset.card_le_card hsub
        rw [Finset.card_pair ha₁₀.symm] at hle; omega
      obtain ⟨w, hw⟩ := hrem
      have hwm := (Finset.mem_sdiff.mp hw).1
      have hwn := (Finset.mem_sdiff.mp hw).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwn
      simp only [Finset.mem_union] at hwm
      rcases hwm with (hw0 | hw1) | hw2
      · exact ⟨w, a₁, a₀, hw0, ha₁, ha0_N2, hwn.2, hwn.1, ha₁₀⟩
      · exact ⟨a₀, w, a₁, ha₀, hw1, ha1_N2, Ne.symm hwn.1, ha₁₀.symm, hwn.2⟩
      · exact (hwn.1 ((Finset.mem_insert.mp (hN2eq ▸ hw2)).resolve_right (fun h => hwn.2 (Finset.mem_singleton.mp h)))).elim
  obtain ⟨z₀, z₁, z₂, hz₀, hz₁, hz₂, h01, h02, h12⟩ := h3m
  -- Step 2: If `N₃ \ {z₀, z₁, z₂}` is nonempty, done immediately!
  by_cases h3out : (N₃ \ {z₀, z₁, z₂}).Nonempty
  · obtain ⟨w, hw⟩ := h3out
    have hwm := (Finset.mem_sdiff.mp hw).1
    have hwn := (Finset.mem_sdiff.mp hw).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwn
    exact ⟨z₀, z₁, z₂, w, hz₀, hz₁, hz₂, hwm, h01, h02, Ne.symm hwn.1, h12, Ne.symm hwn.2.1, Ne.symm hwn.2.2⟩
  rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h3out
  -- Step 3: `N₃ ⊆ {z₀, z₁, z₂}`. Pick `w ∈ (N₀ ∪ N₁ ∪ N₂) \ {z₀, z₁, z₂}` (exists since `|union| ≥ 4`).
  have hrem4 : ((N₀ ∪ N₁ ∪ N₂ ∪ N₃) \ {z₀, z₁, z₂}).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    have hcard3 : ({z₀, z₁, z₂} : Finset α).card = 3 := by simp [h01, h02, h12]
    omega
  obtain ⟨w, hw⟩ := hrem4
  have hwm := (Finset.mem_sdiff.mp hw).1
  have hwn := (Finset.mem_sdiff.mp hw).2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwn
  have hw_not3 : w ∉ N₃ := fun hm => by
    have := h3out hm; simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl <;> first | exact hwn.1 rfl | exact hwn.2.1 rfl | exact hwn.2.2 rfl
  -- Helper: given a permutation of `(N_a, N_b, N_c)` with `w ∈ N_a \ {za, zb, zc}`, extend to a 4-matching!
  have hsym : ∀ (Na Nb Nc : Finset α) (za zb zc : α),
      za ∈ Na → zb ∈ Nb → zc ∈ Nc →
      za ≠ zb → za ≠ zc → zb ≠ zc →
      w ∈ Na → w ≠ za → w ≠ zb → w ≠ zc →
      N₃ ⊆ {za, zb, zc} → 3 ≤ (Nb ∪ Nc ∪ N₃).card →
      ∃ ya yb yc y3 : α, ya ∈ Na ∧ yb ∈ Nb ∧ yc ∈ Nc ∧ y3 ∈ N₃ ∧
        ya ≠ yb ∧ ya ≠ yc ∧ ya ≠ y3 ∧ yb ≠ yc ∧ yb ≠ y3 ∧ yc ≠ y3 := by
    intro Na Nb Nc za zb zc hza hzb hzc hab hac hbc hwa hwa' hwb' hwc' h3sub hbc3
    by_cases hza3 : za ∈ N₃
    · exact ⟨w, zb, zc, za, hwa, hzb, hzc, hza3, hwb', hwc', hwa', hbc, hab.symm, hac.symm⟩
    · -- `za ∉ N₃` and `N₃ ⊆ {za, zb, zc}` with `|N₃| ≥ 2` forces `N₃ = {zb, zc}`!
      have h3sub2 : N₃ ⊆ {zb, zc} := fun x hx => by
        have hm := h3sub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with rfl | h'
        · exact (hza3 hx).elim
        · exact h'
      have hN3eq : N₃ = {zb, zc} := Finset.eq_of_subset_of_card_le h3sub2 (by rw [Finset.card_pair hbc]; exact h3)
      have hzb3 : zb ∈ N₃ := hN3eq ▸ Finset.mem_insert_self zb _
      have hzc3 : zc ∈ N₃ := hN3eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self zc)
      have hbc_rem : ((Nb ∪ Nc ∪ N₃) \ {zb, zc}).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro hemp
        have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
        rw [Finset.card_pair hbc] at hle; omega
      obtain ⟨u, hu⟩ := hbc_rem
      have hum := (Finset.mem_sdiff.mp hu).1
      have hun := (Finset.mem_sdiff.mp hu).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hun
      simp only [Finset.mem_union] at hum
      rcases hum with (hub | huc) | hu3
      · by_cases huza : u = za
        · subst huza; exact ⟨w, u, zc, zb, hwa, hub, hzc, hzb3, hwa', hwc', hwb', hac, hab, hbc.symm⟩
        · exact ⟨za, u, zc, zb, hza, hub, hzc, hzb3, Ne.symm huza, hac, hab, hun.2, hun.1, hbc.symm⟩
      · by_cases huza : u = za
        · subst huza; exact ⟨w, zb, u, zc, hwa, hzb, huc, hzc3, hwb', hwa', hwc', hab.symm, hbc, hac⟩
        · exact ⟨za, zb, u, zc, hza, hzb, huc, hzc3, hab, Ne.symm huza, hac, Ne.symm hun.1, hbc, hun.2⟩
      · exact (hun.1 ((Finset.mem_insert.mp (hN3eq ▸ hu3)).resolve_right (fun h => hun.2 (Finset.mem_singleton.mp h)))).elim
  simp only [Finset.mem_union] at hwm
  rcases hwm with ((hw0 | hw1) | hw2) | hw3
  · exact hsym N₀ N₁ N₂ z₀ z₁ z₂ hz₀ hz₁ hz₂ h01 h02 h12 hw0 hwn.1 hwn.2.1 hwn.2.2 h3out h123
  · obtain ⟨y1, y0, y2, y3, h1', h0', h2', h3', e1, e2, e3, e4, e5, e6⟩ :=
      hsym N₁ N₀ N₂ z₁ z₀ z₂ hz₁ hz₀ hz₂ h01.symm h12 h02 hw1 hwn.2.1 hwn.1 hwn.2.2
        (by intro x hx; have := h3out hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; tauto) h023
    exact ⟨y0, y1, y2, y3, h0', h1', h2', h3', e1.symm, e4, e5, e2, e3, e6⟩
  · obtain ⟨y2, y0, y1, y3, h2', h0', h1', h3', e1, e2, e3, e4, e5, e6⟩ :=
      hsym N₂ N₀ N₁ z₂ z₀ z₁ hz₂ hz₀ hz₁ h02.symm h12.symm h01 hw2 hwn.2.2 hwn.1 hwn.2.1
        (by intro x hx; have := h3out hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; tauto) h013
    exact ⟨y0, y1, y2, y3, h0', h1', h2', h3', e4, e1.symm, e5, e2.symm, e6, e3⟩
  · exact (hw_not3 hw3).elim

/-- **Complete Split-Graph Traceability for `κ(G) ≤ 3` (All `|K|`, All `|I|`)**:
Every connected split graph `G = (K, I)` with `vertexConnectivity G ≤ 3` and
`largestInducedTreeSize G - 2 ≤ vertexConnectivity G` has a Hamiltonian path. -/
theorem split_wow199_of_vertexConnectivity_le_three
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) {K I : Finset α} (hS : IsSplitGraph G K I)
    (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hκ3 : vertexConnectivity G ≤ 3) :
    HasHamiltonianPath G := by
  classical
  -- `κ ≤ 2` is already proved for ALL graphs (not just split graphs)!
  by_cases hκ2 : vertexConnectivity G ≤ 2
  · by_cases hle1 : vertexConnectivity G ≤ 1
    · exact largestInducedTreeSize_le_three_traceable G hconn (by omega)
    · have h2 : 2 ≤ vertexConnectivity G := by omega
      have ht4 : largestInducedTreeSize G ≤ 4 := by omega
      by_cases hclaw : IsClawFree G
      · exact clawFree_p5Free_hasHamiltonianPath G h2 hclaw (isP5Free_of_tree_le_four ht4)
      · unfold IsClawFree at hclaw; push Not at hclaw
        obtain ⟨c, x, y, z, hxy, hxz, hyz, hcx, hcy, hcz, hnxy, hnxz, hnyz⟩ := hclaw
        exact inducedClaw_traceable G h2 ht4 ⟨c, x, y, z, hxy, hxz, hyz, hcx, hcy, hcz, hnxy, hnxz, hnyz⟩
  -- Now `κ(G) = 3` and `largestInducedTreeSize G ≤ 5`!
  have hk3 : vertexConnectivity G = 3 := by omega
  have ht5 : largestInducedTreeSize G ≤ 5 := by omega
  by_cases hKlt6 : K.card < 6
  · exact split_wow199_of_card_clique_lt_two_mul G hS hconn hκ (by omega)
  have hK6 : 6 ≤ K.card := by omega
  by_cases hI1 : I.card ≤ 1
  · exact split_traceable_of_card_indep_le_one hS hconn hI1
  have hI2 : 2 ≤ I.card := by omega
  have hdegI : ∀ u ∈ I, 3 ≤ (K.filter (G.Adj u)).card := fun u hu =>
    hk3 ▸ split_vertexConnectivity_le_deg hS hI2 hu
  -- Pick `x₀ ∈ K` maximizing `d₀ = |N_I(x₀)|`, set `D₀ = N_I(x₀)`, `R = I \ D₀`.
  have hKne : K.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x₀, hx₀K, hx₀max⟩ := Finset.exists_max_image K (fun x => (I.filter (G.Adj x)).card) hKne
  let D₀ : Finset α := I.filter (G.Adj x₀)
  let R : Finset α := I \ D₀
  have hD₀_sub : D₀ ⊆ I := Finset.filter_subset _ _
  have hD₀_le4 : D₀.card ≤ 4 := split_star_bound hS (k := 3) ht5 hx₀K
  -- Fact #6 at `k = 3`: for every `y ∈ K \ {x₀}`, `|N_R(y)| ≤ 1` and `|N_{D₀}(y)| ≥ d₀ - 3 + |N_R(y)|`!
  have hFact6 : ∀ y ∈ K, y ≠ x₀ →
      (R.filter (G.Adj y)).card ≤ 1 ∧
      D₀.card + (R.filter (G.Adj y)).card ≤ (D₀.filter (G.Adj y)).card + 3 := by
    intro y hyK hyne
    have hsd := split_symmDiff_bound hS (k := 3) ht5 hx₀K hyK hyne.symm
    have hymax : (I.filter (G.Adj y)).card ≤ D₀.card := hx₀max y hyK
    have hpart_y : (I.filter (G.Adj y)).card = (D₀.filter (G.Adj y)).card + (R.filter (G.Adj y)).card := by
      have heq : I.filter (G.Adj y) = D₀.filter (G.Adj y) ∪ R.filter (G.Adj y) := by
        ext u; simp only [D₀, R, Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]; tauto
      have hdj : Disjoint (D₀.filter (G.Adj y)) (R.filter (G.Adj y)) := by
        rw [Finset.disjoint_left]; intro u h1 h2
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
      rw [heq, Finset.card_union_of_disjoint hdj]
    have hs1 : (I.filter (G.Adj x₀) \ I.filter (G.Adj y)).card = D₀.card - (D₀.filter (G.Adj y)).card := by
      have heq : I.filter (G.Adj x₀) \ I.filter (G.Adj y) = D₀ \ D₀.filter (G.Adj y) := by
        ext u; simp only [D₀, Finset.mem_sdiff, Finset.mem_filter]; tauto
      rw [heq, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
    have hs2 : (I.filter (G.Adj y) \ I.filter (G.Adj x₀)).card = (R.filter (G.Adj y)).card := by
      congr 1; ext u; simp only [D₀, R, Finset.mem_sdiff, Finset.mem_filter]; tauto
    have hleD : (D₀.filter (G.Adj y)).card ≤ D₀.card := Finset.card_filter_le _ _
    rw [hs1, hs2] at hsd
    omega
  -- Consequently: `N_K(r)` (`r ∈ R`) are PAIRWISE DISJOINT subsets of `K \ {x₀}`, each of size `≥ 3`!
  have hR_not_x0 : ∀ r ∈ R, ¬G.Adj r x₀ := fun r hr hadj =>
    (Finset.mem_sdiff.mp hr).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hr).1, hadj.symm⟩)
  have hR_disj : ∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ ≠ r₂ →
      Disjoint (K.filter (G.Adj r₁)) (K.filter (G.Adj r₂)) := by
    intro r₁ hr₁ r₂ hr₂ hne
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    have hyK := (Finset.mem_filter.mp hy1).1
    have hy_ne : y ≠ x₀ := fun h => hR_not_x0 r₁ hr₁ (h ▸ (Finset.mem_filter.mp hy1).2)
    have hle1 := (hFact6 y hyK hy_ne).1
    have hsub : ({r₁, r₂} : Finset α) ⊆ R.filter (G.Adj y) := by
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hr₁, (Finset.mem_filter.mp hy1).2.symm⟩
      · exact Finset.mem_filter.mpr ⟨hr₂, (Finset.mem_filter.mp hy2).2.symm⟩
    have hcard2 := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at hcard2; omega
  have hR_deg3 : ∀ r ∈ R, 3 ≤ (K.filter (G.Adj r)).card := fun r hr =>
    hdegI r (Finset.mem_sdiff.mp hr).1
  have hD₀_pos : 1 ≤ D₀.card := by
    obtain ⟨u, huI⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by have := hdegI u huI; omega : 0 < (K.filter (G.Adj u)).card)
    have hyK := (Finset.mem_filter.mp hy).1
    have h1 : 1 ≤ (I.filter (G.Adj y)).card :=
      Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨huI, (Finset.mem_filter.mp hy).2.symm⟩⟩
    have h2 := hx₀max y hyK
    change (I.filter (G.Adj y)).card ≤ D₀.card at h2
    omega
  -- Helper: assemble a Hamiltonian path from a valid list of disjoint `KK`-blocks covering `R` + `D₀`
  -- plus up to 2 `KI`-blocks (`L_left` ending in `K`, `L_right` starting in `K`), with all remaining
  -- vertices of `K` inserted as singleton blocks in the middle!
  have hassemble : ∀ (L_left L_right : List α) (Mids : List (List α)),
      (∀ h : L_left ≠ [], L_left.getLast h ∈ K) →
      (∀ h : L_right ≠ [], L_right.head h ∈ K) →
      L_left.IsChain G.Adj → L_right.IsChain G.Adj →
      (∀ B ∈ Mids, ∃ hB : B ≠ [], B.IsChain G.Adj ∧ B.head hB ∈ K ∧ B.getLast hB ∈ K) →
      (L_left ++ Mids.flatten ++ L_right).Nodup →
      (∀ u ∈ I, u ∈ L_left ++ Mids.flatten ++ L_right) →
      HasHamiltonianPath G := by
    intro L_left L_right Mids hLlK hRrK hLch hRch hMids hnd hIcov
    let used : Finset α := (L_left ++ Mids.flatten ++ L_right).toFinset
    let Kfree : List α := (K \ used).toList
    let freeBlocks : List (List α) := Kfree.map (fun x => [x])
    let allMids : List (List α) := Mids ++ freeBlocks
    have hfree_flat : freeBlocks.flatten = Kfree := by
      have haux : ∀ L : List α, (L.map (fun x => [x])).flatten = L := by
        intro L; induction L with | nil => rfl | cons a t ih => simp [ih]
      exact haux Kfree
    have hfree_nd : Kfree.Nodup := Finset.nodup_toList _
    have hfree_disj : ∀ x ∈ Kfree, x ∉ L_left ++ Mids.flatten ++ L_right := by
      intro x hx
      have hx' := Finset.mem_toList.mp hx
      have hnot := (Finset.mem_sdiff.mp hx').2
      simpa [used] using hnot
    let Q := L_left ++ allMids.flatten ++ L_right
    have hallMids_flat : allMids.flatten = Mids.flatten ++ Kfree := by
      simp [allMids, hfree_flat]
    have hQnd : Q.Nodup := by
      rw [show Q = (L_left ++ Mids.flatten) ++ (Kfree ++ L_right) by
        simp [Q, hallMids_flat, List.append_assoc]]
      rw [List.nodup_append] at hnd
      refine List.nodup_append.mpr ⟨hnd.1, List.nodup_append.mpr ⟨hfree_nd, hnd.2.1, fun x hx y hy hxy => ?_⟩, ?_⟩
      · subst hxy; exact hfree_disj x hx (List.mem_append_right _ hy)
      · intro x hx y hy hxy; subst hxy
        rcases List.mem_append.mp hy with hyF | hyR
        · exact hfree_disj x hyF (List.mem_append_left _ hx)
        · exact hnd.2.2 x hx x hyR rfl
    have hallMids_props : ∀ B ∈ allMids, ∃ hB : B ≠ [], B.IsChain G.Adj ∧ B.head hB ∈ K ∧ B.getLast hB ∈ K := by
      intro B hB
      rcases List.mem_append.mp hB with hM | hF
      · exact hMids B hM
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hF
        have hxK : x ∈ K := (Finset.mem_sdiff.mp (Finset.mem_toList.mp hx)).1
        exact ⟨List.cons_ne_nil x [], List.isChain_singleton x, hxK, hxK⟩
    have hallMids_nd : allMids.flatten.Nodup := by
      have h1 : Q.Nodup := hQnd
      rw [show Q = L_left ++ (allMids.flatten ++ L_right) by simp [Q, List.append_assoc]] at h1
      exact (List.nodup_append.mp (List.nodup_append.mp h1).2.1).1
    have hallMids_ch : allMids.flatten.IsChain G.Adj :=
      isChain_flatten_clique_blocks hS.clique allMids hallMids_nd hallMids_props
    have hallMids_ends : ∀ h : allMids.flatten ≠ [],
        allMids.flatten.head h ∈ K ∧ allMids.flatten.getLast h ∈ K := by
      have haux : ∀ (Bs : List (List α)),
          (∀ B ∈ Bs, ∃ hB : B ≠ [], B.IsChain G.Adj ∧ B.head hB ∈ K ∧ B.getLast hB ∈ K) →
          ∀ h : Bs.flatten ≠ [], Bs.flatten.head h ∈ K ∧ Bs.flatten.getLast h ∈ K := by
        intro Bs
        induction Bs with
        | nil => intro _ h; exact (h rfl).elim
        | cons B ts ih =>
          intro hpr hne
          obtain ⟨hBne, _, hBhK, hBlK⟩ := hpr B List.mem_cons_self
          have hhead : (B :: ts).flatten.head hne ∈ K := by
            simp only [List.flatten_cons]
            rw [List.head_append_of_ne_nil hBne]; exact hBhK
          refine ⟨hhead, ?_⟩
          by_cases hts : ts.flatten = []
          · have hlast : (B :: ts).flatten.getLast hne = B.getLast hBne := by
              simp only [List.flatten_cons, hts, List.append_nil]
            rw [hlast]; exact hBlK
          · simp only [List.flatten_cons]
            rw [List.getLast_append_of_ne_nil _ hts]
            exact (ih (fun P hP => hpr P (List.mem_cons_of_mem B hP)) hts).2
      exact haux allMids hallMids_props
    have hQch : Q.IsChain G.Adj := by
      have h1 : (L_left ++ allMids.flatten).IsChain G.Adj := by
        refine List.isChain_append.mpr ⟨hLch, hallMids_ch, fun x hx y hy => ?_⟩
        have hLne : L_left ≠ [] := by intro h0; subst h0; simp at hx
        have hMne : allMids.flatten ≠ [] := by intro h0; rw [h0] at hy; simp at hy
        rw [Option.mem_def, List.getLast?_eq_some_getLast hLne] at hx
        rw [Option.mem_def, List.head?_eq_some_head hMne] at hy
        have hxEq : x = L_left.getLast hLne := (Option.some.inj hx).symm
        have hyEq : y = allMids.flatten.head hMne := (Option.some.inj hy).symm
        have hdisj := (List.nodup_append.mp (List.nodup_append.mp hQnd).1).2.2
        have hne : x ≠ y := hdisj x (hxEq ▸ List.getLast_mem hLne) y (hyEq ▸ List.head_mem hMne)
        exact hS.clique (hxEq ▸ hLlK hLne) (hyEq ▸ (hallMids_ends hMne).1) hne
      refine List.isChain_append.mpr ⟨h1, hRch, fun x hx y hy => ?_⟩
      have hRne : L_right ≠ [] := by intro h0; subst h0; simp at hy
      have hLMne : L_left ++ allMids.flatten ≠ [] := by intro h0; rw [h0] at hx; simp at hx
      rw [Option.mem_def, List.getLast?_eq_some_getLast hLMne] at hx
      rw [Option.mem_def, List.head?_eq_some_head hRne] at hy
      have hxEq : x = (L_left ++ allMids.flatten).getLast hLMne := (Option.some.inj hx).symm
      have hyEq : y = L_right.head hRne := (Option.some.inj hy).symm
      have hxK : x ∈ K := by
        rw [hxEq]
        by_cases hMne : allMids.flatten = []
        · have hLne : L_left ≠ [] := by intro h0; exact hLMne (by simp [h0, hMne])
          have hlast : (L_left ++ allMids.flatten).getLast hLMne = L_left.getLast hLne := by
            simp [hMne]
          rw [hlast]; exact hLlK hLne
        · rw [List.getLast_append_of_ne_nil _ hMne]; exact (hallMids_ends hMne).2
      have hdisj := (List.nodup_append.mp hQnd).2.2
      have hne : x ≠ y := hdisj x (hxEq ▸ List.getLast_mem hLMne) y (hyEq ▸ List.head_mem hRne)
      exact hS.clique hxK (hyEq ▸ hRrK hRne) hne
    have hQcov : ∀ x : α, x ∈ Q := by
      intro x
      rcases hS.mem_K_or_I x with hxK | hxI
      · by_cases hxu : x ∈ used
        · have hm := List.mem_toFinset.mp hxu
          simp only [Q, hallMids_flat, List.mem_append] at hm ⊢; tauto
        · have hxF : x ∈ Kfree := Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨hxK, hxu⟩)
          simp only [Q, hallMids_flat, List.mem_append]; tauto
      · have hm := hIcov x hxI
        simp only [Q, hallMids_flat, List.mem_append] at hm ⊢; tauto
    exact hasHamiltonianPath_of_chain Q hQnd hQch hQcov
  -- Helper: build a list of disjoint `KK`-cherries `[a_r, r, b_r]` for any subset `R' ⊆ R`, given
  -- a forbidden set `Forb ⊆ K` such that `∀ r ∈ R', 2 ≤ (K.filter (G.Adj r) \ Forb).card`!
  have hcherries_avoid : ∀ (R' Forb : Finset α), R' ⊆ R → Forb ⊆ K →
      (∀ r ∈ R', 2 ≤ (K.filter (G.Adj r) \ Forb).card) →
      ∃ Bs : List (List α),
        Bs.flatten.Nodup ∧
        (∀ B ∈ Bs, ∃ hB : B ≠ [], B.IsChain G.Adj ∧ B.head hB ∈ K ∧ B.getLast hB ∈ K) ∧
        (∀ r ∈ R', r ∈ Bs.flatten) ∧
        (∀ x ∈ Bs.flatten, x ∉ Forb ∧ (x ∈ R' ∨ ∃ r ∈ R', x ∈ K.filter (G.Adj r))) := by
    intro R' Forb hR'sub hForbK hdeg2
    let pick (r : α) : List α :=
      if h : r ∈ R' then
        let S := K.filter (G.Adj r) \ Forb
        have hS2 : 2 ≤ S.card := hdeg2 r h
        let a := (Finset.card_pos.mp (by omega : 0 < S.card)).choose
        let b := (Finset.exists_mem_ne (by omega : 1 < S.card) a).choose
        [a, r, b]
      else []
    have hpick_spec : ∀ r ∈ R', ∃ a b : α, pick r = [a, r, b] ∧
        a ∈ K.filter (G.Adj r) \ Forb ∧ b ∈ K.filter (G.Adj r) \ Forb ∧ a ≠ b := by
      intro r hr
      dsimp only [pick]
      rw [dite_eq_left hr]
      set S := K.filter (G.Adj r) \ Forb
      have hS2 : 2 ≤ S.card := hdeg2 r hr
      set a := (Finset.card_pos.mp (by omega : 0 < S.card)).choose
      have ha : a ∈ S := (Finset.card_pos.mp (by omega : 0 < S.card)).choose_spec
      set b := (Finset.exists_mem_ne (by omega : 1 < S.card) a).choose
      have hb := (Finset.exists_mem_ne (by omega : 1 < S.card) a).choose_spec
      exact ⟨a, b, rfl, ha, hb.1, hb.2.symm⟩
    let Bs := R'.toList.map pick
    refine ⟨Bs, ?_, ?_, ?_, ?_⟩
    · -- `Bs.flatten.Nodup`
      rw [List.nodup_flatten]
      refine ⟨fun B hB => ?_, ?_⟩
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hB
        have hr' : r ∈ R' := Finset.mem_toList.mp hr
        obtain ⟨a, b, heq, ha, hb, hab⟩ := hpick_spec r hr'
        rw [heq]
        have haK : a ∈ K := (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).1
        have hbK : b ∈ K := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb).1).1
        have hrI : r ∈ I := (Finset.mem_sdiff.mp (hR'sub hr')).1
        have har : a ≠ r := fun h => hS.not_mem_I_of_mem_K haK (h ▸ hrI)
        have hbr : r ≠ b := fun h => hS.not_mem_I_of_mem_K hbK (h ▸ hrI)
        simp [har, hab, hbr]
      · refine List.pairwise_map.mpr ((Finset.nodup_toList R').imp_of_mem (fun {r₁ r₂} hr₁ hr₂ hne => ?_))
        have hr1' : r₁ ∈ R' := Finset.mem_toList.mp hr₁
        have hr2' : r₂ ∈ R' := Finset.mem_toList.mp hr₂
        obtain ⟨a₁, b₁, heq1, ha1, hb1, _⟩ := hpick_spec r₁ hr1'
        obtain ⟨a₂, b₂, heq2, ha2, hb2, _⟩ := hpick_spec r₂ hr2'
        rw [heq1, heq2, List.disjoint_left]
        intro x hx1 hx2
        have hdisj12 := hR_disj r₁ (hR'sub hr1') r₂ (hR'sub hr2') hne
        have hr1I : r₁ ∈ I := (Finset.mem_sdiff.mp (hR'sub hr1')).1
        have hr2I : r₂ ∈ I := (Finset.mem_sdiff.mp (hR'sub hr2')).1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2
        rcases hx1 with rfl | rfl | rfl <;> rcases hx2 with h1 | h2 | h3
        · exact Finset.disjoint_left.mp hdisj12 (Finset.mem_sdiff.mp ha1).1 (h1 ▸ (Finset.mem_sdiff.mp ha2).1)
        · exact hS.not_mem_I_of_mem_K (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha1).1).1 (h2 ▸ hr2I)
        · exact Finset.disjoint_left.mp hdisj12 (Finset.mem_sdiff.mp ha1).1 (h3 ▸ (Finset.mem_sdiff.mp hb2).1)
        · exact hS.not_mem_I_of_mem_K (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha2).1).1 (h1.symm ▸ hr1I)
        · exact hne h2
        · exact hS.not_mem_I_of_mem_K (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb2).1).1 (h3.symm ▸ hr1I)
        · exact Finset.disjoint_left.mp hdisj12 (Finset.mem_sdiff.mp hb1).1 (h1 ▸ (Finset.mem_sdiff.mp ha2).1)
        · exact hS.not_mem_I_of_mem_K (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb1).1).1 (h2 ▸ hr2I)
        · exact Finset.disjoint_left.mp hdisj12 (Finset.mem_sdiff.mp hb1).1 (h3 ▸ (Finset.mem_sdiff.mp hb2).1)
    · intro B hB
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hB
      obtain ⟨a, b, heq, ha, hb, _⟩ := hpick_spec r (Finset.mem_toList.mp hr)
      rw [heq]
      have ha' := Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1
      have hb' := Finset.mem_filter.mp (Finset.mem_sdiff.mp hb).1
      exact ⟨List.cons_ne_nil _ _, by simp [ha'.2.symm, hb'.2], ha'.1, hb'.1⟩
    · intro r hr
      obtain ⟨a, b, heq, _, _, _⟩ := hpick_spec r hr
      rw [List.mem_flatten]
      exact ⟨pick r, List.mem_map.mpr ⟨r, Finset.mem_toList.mpr hr, rfl⟩, by rw [heq]; simp⟩
    · intro x hx
      rw [List.mem_flatten] at hx
      obtain ⟨B, hB, hxB⟩ := hx
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hB
      have hr' := Finset.mem_toList.mp hr
      obtain ⟨a, b, heq, ha, hb, _⟩ := hpick_spec r hr'
      rw [heq] at hxB
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxB
      rcases hxB with h | h | h
      · rw [h]; exact ⟨(Finset.mem_sdiff.mp ha).2, Or.inr ⟨r, hr', (Finset.mem_sdiff.mp ha).1⟩⟩
      · rw [h]
        have hr_notForb : r ∉ Forb := fun hm =>
          hS.not_mem_I_of_mem_K (hForbK hm) (Finset.mem_sdiff.mp (hR'sub hr')).1
        exact ⟨hr_notForb, Or.inl hr'⟩
      · rw [h]; exact ⟨(Finset.mem_sdiff.mp hb).2, Or.inr ⟨r, hr', (Finset.mem_sdiff.mp hb).1⟩⟩
  -- Helper: every `v ∈ D₀` has `≥ 2` neighbors in `K.erase x₀`.
  have hD₀_deg2 : ∀ v ∈ D₀, 2 ≤ ((K.erase x₀).filter (G.Adj v)).card := by
    intro v hv
    have hvI : v ∈ I := hD₀_sub hv
    have h3 := hdegI v hvI
    have hsub : K.filter (G.Adj v) ⊆ insert x₀ ((K.erase x₀).filter (G.Adj v)) := by
      intro y hy
      by_cases hyx : y = x₀
      · subst hyx; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨hyx, (Finset.mem_filter.mp hy).1⟩, (Finset.mem_filter.mp hy).2⟩)
    have hle := Finset.card_le_card hsub
    have hins := Finset.card_insert_le x₀ ((K.erase x₀).filter (G.Adj v))
    omega
  -- Helper: assemble when `Bs` comes from `hcherries_avoid R' Forb`, where `L_left`, `pref`, `L_right`
  -- only touch `K`-vertices in `Forb` and `I`-vertices outside `R'`.
  have hassemble_with_cherries :
      ∀ (L_left L_right : List α) (pref : List (List α)) (R' Forb : Finset α),
        R' ⊆ R → Forb ⊆ K →
        (∀ r ∈ R', 2 ≤ (K.filter (G.Adj r) \ Forb).card) →
        (∀ h : L_left ≠ [], L_left.getLast h ∈ K) →
        (∀ h : L_right ≠ [], L_right.head h ∈ K) →
        L_left.IsChain G.Adj → L_right.IsChain G.Adj →
        (∀ B ∈ pref, ∃ hB : B ≠ [], B.IsChain G.Adj ∧ B.head hB ∈ K ∧ B.getLast hB ∈ K) →
        (L_left ++ pref.flatten ++ L_right).Nodup →
        (∀ x ∈ L_left ++ pref.flatten ++ L_right, x ∈ Forb ∨ (x ∈ I ∧ x ∉ R')) →
        (∀ u ∈ I, u ∈ R' ∨ u ∈ L_left ++ pref.flatten ++ L_right) →
        HasHamiltonianPath G := by
    intro L_left L_right pref R' Forb hR'sub hForbK hdeg2 hLlK hRrK hLch hRch hpref hnd hcore hIcov
    obtain ⟨Bs, hBs_nd, hBs_pr, hBs_cov, hBs_mem⟩ := hcherries_avoid R' Forb hR'sub hForbK hdeg2
    have hdisj : ∀ x ∈ L_left ++ pref.flatten ++ L_right, x ∉ Bs.flatten := by
      intro x hx hxBs
      obtain ⟨hxNotF, hxR' | ⟨r, _, hxr⟩⟩ := hBs_mem x hxBs
      · rcases hcore x hx with hxF | ⟨_, hxNotR'⟩
        · exact hxNotF hxF
        · exact hxNotR' hxR'
      · rcases hcore x hx with hxF | ⟨hxI, _⟩
        · exact hxNotF hxF
        · exact hS.not_mem_I_of_mem_K (Finset.mem_filter.mp hxr).1 hxI
    refine hassemble L_left L_right (pref ++ Bs) hLlK hRrK hLch hRch ?_ ?_ ?_
    · intro B hB
      rcases List.mem_append.mp hB with h1 | h2
      · exact hpref B h1
      · exact hBs_pr B h2
    · rw [List.flatten_append]
      have h1 : (L_left ++ pref.flatten ++ L_right).Nodup := hnd
      rw [List.nodup_append] at h1
      have h1L := List.nodup_append.mp h1.1
      rw [show L_left ++ (pref.flatten ++ Bs.flatten) ++ L_right =
          (L_left ++ pref.flatten) ++ (Bs.flatten ++ L_right) by simp [List.append_assoc]]
      refine List.nodup_append.mpr ⟨h1.1, List.nodup_append.mpr ⟨hBs_nd, h1.2.1, fun x hx y hy hxy => ?_⟩, ?_⟩
      · subst hxy; exact hdisj x (List.mem_append_right _ hy) hx
      · intro x hx y hy hxy; subst hxy
        rcases List.mem_append.mp hy with hyB | hyR
        · exact hdisj x (List.mem_append_left _ hx) hyB
        · exact h1.2.2 x hx x hyR rfl
    · intro u huI
      rw [List.flatten_append]
      rcases hIcov u huI with huR' | huC
      · have hm := hBs_cov u huR'
        simp only [List.mem_append]; exact Or.inl (Or.inr (Or.inr hm))
      · simp only [List.mem_append] at huC ⊢
        rcases huC with (h1 | h2) | h3
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr (Or.inl h2))
        · exact Or.inr h3
  -- Case split on `D₀.card ∈ {1, 2, 3, 4}`!
  have hD₀_cases : D₀.card = 1 ∨ D₀.card = 2 ∨ D₀.card = 3 ∨ D₀.card = 4 := by omega
  rcases hD₀_cases with hD1 | hD2 | hD3 | hD4
  · -- **Case `|D₀| = 1`**: `D₀ = {v₁}`, `L_left = []`, `L_right = [x₀, v₁]`, `Forb = {x₀}`.
    obtain ⟨v₁, hv₁eq⟩ := Finset.card_eq_one.mp hD1
    have hv₁D : v₁ ∈ D₀ := hv₁eq ▸ Finset.mem_singleton_self v₁
    have hv₁I : v₁ ∈ I := hD₀_sub hv₁D
    have hx₀v₁ : G.Adj x₀ v₁ := (Finset.mem_filter.mp hv₁D).2
    have hv₁_ne_x₀ : x₀ ≠ v₁ := fun h => hS.not_mem_I_of_mem_K hx₀K (h ▸ hv₁I)
    refine hassemble_with_cherries [] [x₀, v₁] [] R {x₀} (Finset.Subset.refl _)
      (Finset.singleton_subset_iff.mpr hx₀K) ?_ ?_ ?_ (by simp) (by simp [hx₀v₁]) (by simp) ?_ ?_ ?_
    · intro r hr
      have hnot : x₀ ∉ K.filter (G.Adj r) := fun hm => hR_not_x0 r hr (Finset.mem_filter.mp hm).2
      have heq : K.filter (G.Adj r) \ {x₀} = K.filter (G.Adj r) := by
        ext y; simp only [Finset.mem_sdiff, Finset.mem_singleton, and_iff_left_iff_imp]
        intro hy h; exact hnot (h ▸ hy)
      rw [heq]; have := hR_deg3 r hr; omega
    · intro h; exact (h rfl).elim
    · intro _; simpa using hx₀K
    · simp [hv₁_ne_x₀]
    · intro x hx; simp only [List.flatten_nil, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with h | h
      · rw [h]; exact Or.inl (Finset.mem_singleton_self x₀)
      · rw [h]; exact Or.inr ⟨hv₁I, fun hm => (Finset.mem_sdiff.mp hm).2 hv₁D⟩
    · intro u huI
      by_cases huD : u ∈ D₀
      · rw [hv₁eq, Finset.mem_singleton] at huD; subst huD; right; simp
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨huI, huD⟩)
  · -- **Case `|D₀| = 2`**: `D₀ = {v₁, v₂}`, pick `y₁ ∈ N_{K\{x₀}}(v₁)`, `L_left = [v₂, x₀, v₁, y₁]`.
    obtain ⟨v₁, v₂, hv12, hDeq⟩ := Finset.card_eq_two.mp hD2
    have hv₁D : v₁ ∈ D₀ := hDeq ▸ Finset.mem_insert_self v₁ _
    have hv₂D : v₂ ∈ D₀ := hDeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v₂)
    have hv₁I : v₁ ∈ I := hD₀_sub hv₁D
    have hv₂I : v₂ ∈ I := hD₀_sub hv₂D
    have hx₀v₁ : G.Adj x₀ v₁ := (Finset.mem_filter.mp hv₁D).2
    have hx₀v₂ : G.Adj x₀ v₂ := (Finset.mem_filter.mp hv₂D).2
    obtain ⟨y₁, hy₁⟩ := Finset.card_pos.mp (by have := hD₀_deg2 v₁ hv₁D; omega : 0 < ((K.erase x₀).filter (G.Adj v₁)).card)
    have hy₁K : y₁ ∈ K := (Finset.mem_erase.mp (Finset.mem_filter.mp hy₁).1).2
    have hy₁ne : y₁ ≠ x₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp hy₁).1).1
    have hv₁y₁ : G.Adj v₁ y₁ := (Finset.mem_filter.mp hy₁).2
    have hK_ne_I : ∀ x ∈ K, ∀ u ∈ I, x ≠ u := fun x hx u hu h => hS.not_mem_I_of_mem_K hx (h ▸ hu)
    refine hassemble_with_cherries [v₂, x₀, v₁, y₁] [] [] R {x₀, y₁} (Finset.Subset.refl _) ?_ ?_ ?_ ?_
      (by simp [hx₀v₂.symm, hx₀v₁, hv₁y₁]) (by simp) (by simp) ?_ ?_ ?_
    · intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> assumption
    · intro r hr
      have hnot : x₀ ∉ K.filter (G.Adj r) := fun hm => hR_not_x0 r hr (Finset.mem_filter.mp hm).2
      have hsub : (K.filter (G.Adj r)).erase y₁ ⊆ K.filter (G.Adj r) \ {x₀, y₁} := by
        intro y hy
        refine Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hy).2, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hnot (h ▸ (Finset.mem_erase.mp hy).2), (Finset.mem_erase.mp hy).1⟩
      have hle := Finset.card_le_card hsub
      have her := Finset.card_erase_le (s := K.filter (G.Adj r)) (a := y₁)
      have hge : (K.filter (G.Adj r)).card - 1 ≤ ((K.filter (G.Adj r)).erase y₁).card := by
        by_cases hm : y₁ ∈ K.filter (G.Adj r)
        · rw [Finset.card_erase_of_mem hm]
        · rw [Finset.erase_eq_of_notMem hm]; omega
      have h3 := hR_deg3 r hr; omega
    · intro _; simpa using hy₁K
    · intro h; exact (h rfl).elim
    · simp only [List.flatten_nil, List.append_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil,
        or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨(hK_ne_I x₀ hx₀K v₂ hv₂I).symm, hv12.symm, (hK_ne_I y₁ hy₁K v₂ hv₂I).symm⟩,
        ⟨hK_ne_I x₀ hx₀K v₁ hv₁I, hy₁ne.symm⟩, (hK_ne_I y₁ hy₁K v₁ hv₁I).symm⟩
    · intro x hx; simp only [List.flatten_nil, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with h | h | h | h
      · rw [h]; exact Or.inr ⟨hv₂I, fun hm => (Finset.mem_sdiff.mp hm).2 hv₂D⟩
      · rw [h]; exact Or.inl (Finset.mem_insert_self x₀ _)
      · rw [h]; exact Or.inr ⟨hv₁I, fun hm => (Finset.mem_sdiff.mp hm).2 hv₁D⟩
      · rw [h]; exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_singleton_self y₁))
    · intro u huI
      by_cases huD : u ∈ D₀
      · rw [hDeq] at huD; simp only [Finset.mem_insert, Finset.mem_singleton] at huD
        rcases huD with rfl | rfl <;> right <;> simp
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨huI, huD⟩)
  · -- **Case `|D₀| = 3`**: `D₀ = {v₁, v₂, v₃}`, pick distinct `y₁ ∈ N_{K\{x₀}}(v₁)`, `y₂ ∈ N_{K\{x₀}}(v₂)`.
    obtain ⟨v₁, v₂, v₃, hv12, hv13, hv23, hDeq⟩ := Finset.card_eq_three.mp hD3
    have hv₁D : v₁ ∈ D₀ := hDeq ▸ Finset.mem_insert_self v₁ _
    have hv₂D : v₂ ∈ D₀ := hDeq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self v₂ _)
    have hv₃D : v₃ ∈ D₀ := hDeq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self v₃))
    have hv₁I : v₁ ∈ I := hD₀_sub hv₁D
    have hv₂I : v₂ ∈ I := hD₀_sub hv₂D
    have hv₃I : v₃ ∈ I := hD₀_sub hv₃D
    have hx₀v₁ : G.Adj x₀ v₁ := (Finset.mem_filter.mp hv₁D).2
    have hx₀v₃ : G.Adj x₀ v₃ := (Finset.mem_filter.mp hv₃D).2
    obtain ⟨y₁, hy₁⟩ := Finset.card_pos.mp (by have := hD₀_deg2 v₁ hv₁D; omega : 0 < ((K.erase x₀).filter (G.Adj v₁)).card)
    obtain ⟨y₂, hy₂, hy21⟩ := Finset.exists_mem_ne (by have := hD₀_deg2 v₂ hv₂D; omega : 1 < ((K.erase x₀).filter (G.Adj v₂)).card) y₁
    have hy₁K : y₁ ∈ K := (Finset.mem_erase.mp (Finset.mem_filter.mp hy₁).1).2
    have hy₁ne : y₁ ≠ x₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp hy₁).1).1
    have hv₁y₁ : G.Adj v₁ y₁ := (Finset.mem_filter.mp hy₁).2
    have hy₂K : y₂ ∈ K := (Finset.mem_erase.mp (Finset.mem_filter.mp hy₂).1).2
    have hy₂ne : y₂ ≠ x₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp hy₂).1).1
    have hv₂y₂ : G.Adj v₂ y₂ := (Finset.mem_filter.mp hy₂).2
    have hK_ne_I : ∀ x ∈ K, ∀ u ∈ I, x ≠ u := fun x hx u hu h => hS.not_mem_I_of_mem_K hx (h ▸ hu)
    by_cases hboth : ∃ r₀ ∈ R, y₁ ∈ K.filter (G.Adj r₀) ∧ y₂ ∈ K.filter (G.Adj r₀)
    · -- Unique `r₀ ∈ R` sees both `y₁` and `y₂`: pick `c₀ ∈ N_K(r₀) \ {y₁, y₂}` and absorb `r₀` into `L_left`!
      obtain ⟨r₀, hr₀R, hr₀y₁, hr₀y₂⟩ := hboth
      have hr₀I : r₀ ∈ I := (Finset.mem_sdiff.mp hr₀R).1
      have hr₀_notD : r₀ ∉ D₀ := (Finset.mem_sdiff.mp hr₀R).2
      have hrem_pos : 0 < (K.filter (G.Adj r₀) \ {y₁, y₂}).card := by
        have h3 := hR_deg3 r₀ hr₀R
        have hsub : K.filter (G.Adj r₀) ⊆ (K.filter (G.Adj r₀) \ {y₁, y₂}) ∪ {y₁, y₂} := by
          intro y hy; by_cases h : y ∈ ({y₁, y₂} : Finset α)
          · exact Finset.mem_union_right _ h
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hy, h⟩)
        have hle := Finset.card_le_card hsub
        have hun := Finset.card_union_le (K.filter (G.Adj r₀) \ {y₁, y₂}) {y₁, y₂}
        rw [Finset.card_pair hy21.symm] at hun; omega
      obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp hrem_pos
      have hc₀N := (Finset.mem_sdiff.mp hc₀).1
      have hc₀not := (Finset.mem_sdiff.mp hc₀).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc₀not
      have hc₀K : c₀ ∈ K := (Finset.mem_filter.mp hc₀N).1
      have hr₀c₀ : G.Adj r₀ c₀ := (Finset.mem_filter.mp hc₀N).2
      have hc₀_ne_x₀ : c₀ ≠ x₀ := fun h => hR_not_x0 r₀ hr₀R (h ▸ hr₀c₀)
      have hr₀_ne_v₁ : r₀ ≠ v₁ := fun h => hr₀_notD (h ▸ hv₁D)
      have hr₀_ne_v₂ : r₀ ≠ v₂ := fun h => hr₀_notD (h ▸ hv₂D)
      have hr₀_ne_v₃ : r₀ ≠ v₃ := fun h => hr₀_notD (h ▸ hv₃D)
      refine hassemble_with_cherries [v₃, x₀, v₁, y₁, r₀, c₀] [y₂, v₂] [] (R.erase r₀) {x₀, y₁, y₂, c₀}
        (Finset.erase_subset _ _) ?_ ?_ ?_ ?_
        (by simp [hx₀v₃.symm, hx₀v₁, hv₁y₁, (Finset.mem_filter.mp hr₀y₁).2.symm, hr₀c₀])
        (by simp [hv₂y₂.symm]) (by simp) ?_ ?_ ?_
      · intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl <;> assumption
      · intro r hr
        have hrR := (Finset.mem_erase.mp hr).2
        have hrne := (Finset.mem_erase.mp hr).1
        have hdj := hR_disj r hrR r₀ hr₀R hrne
        have heq : K.filter (G.Adj r) \ {x₀, y₁, y₂, c₀} = K.filter (G.Adj r) := by
          ext y; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or,
            and_iff_left_iff_imp]
          intro hy
          refine ⟨fun h => hR_not_x0 r hrR (h ▸ (Finset.mem_filter.mp hy).2),
            fun h => Finset.disjoint_left.mp hdj hy (h ▸ hr₀y₁),
            fun h => Finset.disjoint_left.mp hdj hy (h ▸ hr₀y₂),
            fun h => Finset.disjoint_left.mp hdj hy (h ▸ hc₀N)⟩
        rw [heq]; have := hR_deg3 r hrR; omega
      · intro _; simpa using hc₀K
      · intro _; simpa using hy₂K
      · simp only [List.flatten_nil, List.append_nil, List.cons_append, List.nil_append,
          List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨(hK_ne_I x₀ hx₀K v₃ hv₃I).symm, hv13.symm, (hK_ne_I y₁ hy₁K v₃ hv₃I).symm, hr₀_ne_v₃.symm,
            (hK_ne_I c₀ hc₀K v₃ hv₃I).symm, (hK_ne_I y₂ hy₂K v₃ hv₃I).symm, hv23.symm⟩,
          ⟨hK_ne_I x₀ hx₀K v₁ hv₁I, hy₁ne.symm, hK_ne_I x₀ hx₀K r₀ hr₀I, hc₀_ne_x₀.symm, hy₂ne.symm,
            hK_ne_I x₀ hx₀K v₂ hv₂I⟩,
          ⟨(hK_ne_I y₁ hy₁K v₁ hv₁I).symm, hr₀_ne_v₁.symm, (hK_ne_I c₀ hc₀K v₁ hv₁I).symm,
            (hK_ne_I y₂ hy₂K v₁ hv₁I).symm, hv12⟩,
          ⟨hK_ne_I y₁ hy₁K r₀ hr₀I, Ne.symm hc₀not.1, hy21.symm, hK_ne_I y₁ hy₁K v₂ hv₂I⟩,
          ⟨(hK_ne_I c₀ hc₀K r₀ hr₀I).symm, (hK_ne_I y₂ hy₂K r₀ hr₀I).symm, hr₀_ne_v₂⟩,
          ⟨hc₀not.2, hK_ne_I c₀ hc₀K v₂ hv₂I⟩,
          hK_ne_I y₂ hy₂K v₂ hv₂I⟩
      · intro x hx
        simp only [List.flatten_nil, List.append_nil, List.cons_append, List.nil_append,
          List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inr ⟨hv₃I, fun h => (Finset.mem_sdiff.mp (Finset.mem_erase.mp h).2).2 hv₃D⟩
        · exact Or.inl (by simp)
        · exact Or.inr ⟨hv₁I, fun h => (Finset.mem_sdiff.mp (Finset.mem_erase.mp h).2).2 hv₁D⟩
        · exact Or.inl (by simp)
        · exact Or.inr ⟨hr₀I, fun h => (Finset.mem_erase.mp h).1 rfl⟩
        · exact Or.inl (by simp)
        · exact Or.inl (by simp)
        · exact Or.inr ⟨hv₂I, fun h => (Finset.mem_sdiff.mp (Finset.mem_erase.mp h).2).2 hv₂D⟩
      · intro u huI
        by_cases huD : u ∈ D₀
        · rw [hDeq] at huD; simp only [Finset.mem_insert, Finset.mem_singleton] at huD
          rcases huD with rfl | rfl | rfl <;> right <;> simp
        · by_cases hur : u = r₀
          · subst hur; right; simp
          · exact Or.inl (Finset.mem_erase.mpr ⟨hur, Finset.mem_sdiff.mpr ⟨huI, huD⟩⟩)
    · -- No `r ∈ R` sees both `y₁` and `y₂`: `Forb = {x₀, y₁, y₂}` leaves `≥ 2` neighbors for every `r ∈ R`!
      push Not at hboth
      refine hassemble_with_cherries [v₃, x₀, v₁, y₁] [y₂, v₂] [] R {x₀, y₁, y₂} (Finset.Subset.refl _) ?_ ?_ ?_ ?_
        (by simp [hx₀v₃.symm, hx₀v₁, hv₁y₁]) (by simp [hv₂y₂.symm]) (by simp) ?_ ?_ ?_
      · intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl <;> assumption
      · intro r hr
        have hnot : x₀ ∉ K.filter (G.Adj r) := fun hm => hR_not_x0 r hr (Finset.mem_filter.mp hm).2
        have h3 := hR_deg3 r hr
        by_cases hy1r : y₁ ∈ K.filter (G.Adj r)
        · have hy2not : y₂ ∉ K.filter (G.Adj r) := hboth r hr hy1r
          have hsub : (K.filter (G.Adj r)).erase y₁ ⊆ K.filter (G.Adj r) \ {x₀, y₁, y₂} := by
            intro y hy
            refine Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hy).2, ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h => hnot (h ▸ (Finset.mem_erase.mp hy).2), (Finset.mem_erase.mp hy).1,
              fun h => hy2not (h ▸ (Finset.mem_erase.mp hy).2)⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hy1r] at hle; omega
        · have hsub : (K.filter (G.Adj r)).erase y₂ ⊆ K.filter (G.Adj r) \ {x₀, y₁, y₂} := by
            intro y hy
            refine Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hy).2, ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h => hnot (h ▸ (Finset.mem_erase.mp hy).2),
              fun h => hy1r (h ▸ (Finset.mem_erase.mp hy).2), (Finset.mem_erase.mp hy).1⟩
          have hle := Finset.card_le_card hsub
          have hge : (K.filter (G.Adj r)).card - 1 ≤ ((K.filter (G.Adj r)).erase y₂).card := by
            by_cases hm : y₂ ∈ K.filter (G.Adj r)
            · rw [Finset.card_erase_of_mem hm]
            · rw [Finset.erase_eq_of_notMem hm]; omega
          omega
      · intro _; simpa using hy₁K
      · intro _; simpa using hy₂K
      · simp only [List.flatten_nil, List.append_nil, List.cons_append, List.nil_append,
          List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨(hK_ne_I x₀ hx₀K v₃ hv₃I).symm, hv13.symm, (hK_ne_I y₁ hy₁K v₃ hv₃I).symm,
            (hK_ne_I y₂ hy₂K v₃ hv₃I).symm, hv23.symm⟩,
          ⟨hK_ne_I x₀ hx₀K v₁ hv₁I, hy₁ne.symm, hy₂ne.symm, hK_ne_I x₀ hx₀K v₂ hv₂I⟩,
          ⟨(hK_ne_I y₁ hy₁K v₁ hv₁I).symm, (hK_ne_I y₂ hy₂K v₁ hv₁I).symm, hv12⟩,
          ⟨hy21.symm, hK_ne_I y₁ hy₁K v₂ hv₂I⟩, hK_ne_I y₂ hy₂K v₂ hv₂I⟩
      · intro x hx
        simp only [List.flatten_nil, List.append_nil, List.cons_append, List.nil_append,
          List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inr ⟨hv₃I, fun h => (Finset.mem_sdiff.mp h).2 hv₃D⟩
        · exact Or.inl (by simp)
        · exact Or.inr ⟨hv₁I, fun h => (Finset.mem_sdiff.mp h).2 hv₁D⟩
        · exact Or.inl (by simp)
        · exact Or.inl (by simp)
        · exact Or.inr ⟨hv₂I, fun h => (Finset.mem_sdiff.mp h).2 hv₂D⟩
      · intro u huI
        by_cases huD : u ∈ D₀
        · rw [hDeq] at huD; simp only [Finset.mem_insert, Finset.mem_singleton] at huD
          rcases huD with rfl | rfl | rfl <;> right <;> simp
        · exact Or.inl (Finset.mem_sdiff.mpr ⟨huI, huD⟩)
  · -- **Case `|D₀| = 4`**: `D₀ = {v₀, v₁, v₂, v₃}`.
    obtain ⟨v₀, hv₀D⟩ := Finset.card_pos.mp (by omega : 0 < D₀.card)
    have hD3' : (D₀.erase v₀).card = 3 := by rw [Finset.card_erase_of_mem hv₀D]; omega
    obtain ⟨v₁, v₂, v₃, hv12, hv13, hv23, hDeq3⟩ := Finset.card_eq_three.mp hD3'
    have hv₁e : v₁ ∈ D₀.erase v₀ := hDeq3 ▸ Finset.mem_insert_self v₁ _
    have hv₂e : v₂ ∈ D₀.erase v₀ := hDeq3 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self v₂ _)
    have hv₃e : v₃ ∈ D₀.erase v₀ := hDeq3 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self v₃))
    have hv01 : v₀ ≠ v₁ := (Finset.mem_erase.mp hv₁e).1.symm
    have hv02 : v₀ ≠ v₂ := (Finset.mem_erase.mp hv₂e).1.symm
    have hv03 : v₀ ≠ v₃ := (Finset.mem_erase.mp hv₃e).1.symm
    have hv₁D : v₁ ∈ D₀ := (Finset.mem_erase.mp hv₁e).2
    have hv₂D : v₂ ∈ D₀ := (Finset.mem_erase.mp hv₂e).2
    have hv₃D : v₃ ∈ D₀ := (Finset.mem_erase.mp hv₃e).2
    have hD_mem : ∀ u, u ∈ D₀ ↔ u = v₀ ∨ u = v₁ ∨ u = v₂ ∨ u = v₃ := by
      intro u
      by_cases hu0 : u = v₀
      · subst hu0; simp [hv₀D]
      · have : u ∈ D₀ ↔ u ∈ D₀.erase v₀ := by simp [Finset.mem_erase, hu0]
        rw [this, hDeq3]; simp [hu0]
    have hK_ne_I : ∀ x ∈ K, ∀ u ∈ I, x ≠ u := fun x hx u hu h => hS.not_mem_I_of_mem_K hx (h ▸ hu)
    let N (v : α) : Finset α := (K.erase x₀).filter (G.Adj v)
    -- Every `y ∈ K.erase x₀` has `|N_{D₀}(y)| ≥ 1`, so `N v₀ ∪ N v₁ ∪ N v₂ ∪ N v₃ = K.erase x₀` (`≥ 5`).
    have hKex_cov : ∀ y ∈ K.erase x₀, 1 ≤ (D₀.filter (G.Adj y)).card := by
      intro y hy
      have h6 := hFact6 y (Finset.mem_erase.mp hy).2 (Finset.mem_erase.mp hy).1
      omega
    -- Helper: if some 3-subset `{va, vb, vc}` of `D₀` (with 4th element `vd`) has `|(N va ∪ N vb ∪ N vc)| ≤ 2`,
    -- then `R = ∅` and we immediately build a Hamiltonian path!
    have hbad3 : ∀ (va vb vc vd : α),
        va ∈ D₀ → vb ∈ D₀ → vc ∈ D₀ → vd ∈ D₀ →
        va ≠ vb → va ≠ vc → va ≠ vd → vb ≠ vc → vb ≠ vd → vc ≠ vd →
        (∀ u ∈ D₀, u = va ∨ u = vb ∨ u = vc ∨ u = vd) →
        (N va ∪ N vb ∪ N vc).card ≤ 2 →
        HasHamiltonianPath G := by
      intro va vb vc vd hvaD hvbD hvcD hvdD hab hac had hbc hbd hcd hDcov hUle2
      have hNa2 : 2 ≤ (N va).card := hD₀_deg2 va hvaD
      have hNb2 : 2 ≤ (N vb).card := hD₀_deg2 vb hvbD
      have hNc2 : 2 ≤ (N vc).card := hD₀_deg2 vc hvcD
      let U := N va ∪ N vb ∪ N vc
      change U.card ≤ 2 at hUle2
      have hUeq2 : U.card = 2 := by
        have hle := Finset.card_le_card (show N va ⊆ U from Finset.subset_union_left.trans Finset.subset_union_left)
        omega
      obtain ⟨w₁, w₂, hw12, hUeq⟩ := Finset.card_eq_two.mp hUeq2
      have hNa_eq : N va = U := Finset.eq_of_subset_of_card_le
        (Finset.subset_union_left.trans Finset.subset_union_left) (by omega)
      have hNb_eq : N vb = U := Finset.eq_of_subset_of_card_le
        (Finset.subset_union_right.trans Finset.subset_union_left) (by omega)
      have hNc_eq : N vc = U := Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)
      have hw₁U : w₁ ∈ U := hUeq ▸ Finset.mem_insert_self w₁ _
      have hw₂U : w₂ ∈ U := hUeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w₂)
      have hw₁K : w₁ ∈ K := (Finset.mem_erase.mp (Finset.mem_filter.mp (hNa_eq ▸ hw₁U)).1).2
      have hw₁ne : w₁ ≠ x₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp (hNa_eq ▸ hw₁U)).1).1
      have hw₂K : w₂ ∈ K := (Finset.mem_erase.mp (Finset.mem_filter.mp (hNa_eq ▸ hw₂U)).1).2
      have hw₂ne : w₂ ≠ x₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp (hNa_eq ▸ hw₂U)).1).1
      -- Every `y ∈ (K.erase x₀) \ U` has `D₀.filter (G.Adj y) ⊆ {vd}`, hence `|N_R(y)| = 0` and `G.Adj y vd`!
      have hout : ∀ y ∈ (K.erase x₀) \ U, G.Adj y vd ∧ (R.filter (G.Adj y)).card = 0 := by
        intro y hy
        have hyKex := (Finset.mem_sdiff.mp hy).1
        have hyNotU := (Finset.mem_sdiff.mp hy).2
        have hsub : D₀.filter (G.Adj y) ⊆ {vd} := by
          intro u hu
          have huD := (Finset.mem_filter.mp hu).1
          have huy := (Finset.mem_filter.mp hu).2
          rcases hDcov u huD with h | h | h | h
          · rw [h] at huy; exact (hyNotU (hNa_eq ▸ Finset.mem_filter.mpr ⟨hyKex, huy.symm⟩)).elim
          · rw [h] at huy; exact (hyNotU (hNb_eq ▸ Finset.mem_filter.mpr ⟨hyKex, huy.symm⟩)).elim
          · rw [h] at huy; exact (hyNotU (hNc_eq ▸ Finset.mem_filter.mpr ⟨hyKex, huy.symm⟩)).elim
          · rw [h]; exact Finset.mem_singleton_self vd
        have hle1 : (D₀.filter (G.Adj y)).card ≤ 1 := by
          have := Finset.card_le_card hsub; simpa using this
        have h6 := hFact6 y (Finset.mem_erase.mp hyKex).2 (Finset.mem_erase.mp hyKex).1
        have hpos : 1 ≤ (D₀.filter (G.Adj y)).card := by omega
        obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
        have hEq : u = vd := Finset.mem_singleton.mp (hsub hu)
        exact ⟨hEq ▸ (Finset.mem_filter.mp hu).2, by omega⟩
      -- Hence `R = ∅`!
      have hRemp : R = ∅ := by
        by_contra hne
        obtain ⟨r, hr⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have hsub : K.filter (G.Adj r) ⊆ U := by
          intro y hy
          by_contra hyNotU
          have hyne : y ≠ x₀ := fun h => hR_not_x0 r hr (h ▸ (Finset.mem_filter.mp hy).2)
          have hyKex : y ∈ K.erase x₀ := Finset.mem_erase.mpr ⟨hyne, (Finset.mem_filter.mp hy).1⟩
          have h0 := (hout y (Finset.mem_sdiff.mpr ⟨hyKex, hyNotU⟩)).2
          have hmem : r ∈ R.filter (G.Adj y) := Finset.mem_filter.mpr ⟨hr, (Finset.mem_filter.mp hy).2.symm⟩
          have hpos := Finset.card_pos.mpr ⟨r, hmem⟩; omega
        have hle := Finset.card_le_card hsub
        have h3 := hR_deg3 r hr; omega
      -- Pick `yd ∈ (K.erase x₀) \ U` (size `≥ 5 - 2 = 3`).
      have hrem_pos : 0 < ((K.erase x₀) \ U).card := by
        have hUsub : U ⊆ K.erase x₀ := by
          intro y hy; rw [← hNa_eq] at hy; exact (Finset.mem_filter.mp hy).1
        rw [Finset.card_sdiff_of_subset hUsub, Finset.card_erase_of_mem hx₀K]; omega
      obtain ⟨yd, hyd⟩ := Finset.card_pos.mp hrem_pos
      have hydK : yd ∈ K := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hyd).1).2
      have hyd_ne_x₀ : yd ≠ x₀ := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hyd).1).1
      have hyd_notU : yd ∉ U := (Finset.mem_sdiff.mp hyd).2
      have hyd_ne_w1 : yd ≠ w₁ := fun h => hyd_notU (h ▸ hw₁U)
      have hyd_ne_w2 : yd ≠ w₂ := fun h => hyd_notU (h ▸ hw₂U)
      have hyd_vd : G.Adj yd vd := (hout yd hyd).1
      have hvaw1 : G.Adj va w₁ := (Finset.mem_filter.mp (hNa_eq ▸ hw₁U)).2
      have hvbw1 : G.Adj vb w₁ := (Finset.mem_filter.mp (hNb_eq ▸ hw₁U)).2
      have hvcw2 : G.Adj vc w₂ := (Finset.mem_filter.mp (hNc_eq ▸ hw₂U)).2
      have hx₀vb : G.Adj x₀ vb := (Finset.mem_filter.mp hvbD).2
      have hx₀vc : G.Adj x₀ vc := (Finset.mem_filter.mp hvcD).2
      refine hassemble [va, w₁, vb, x₀, vc, w₂] [yd, vd] []
        (fun _ => by simpa using hw₂K) (fun _ => by simpa using hydK)
        (by simp [hvaw1, hvbw1.symm, hx₀vb.symm, hx₀vc, hvcw2])
        (by simp [hyd_vd]) (by simp) ?_ ?_
      · simp only [List.flatten_nil, List.append_nil, List.cons_append, List.nil_append,
          List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨(hK_ne_I w₁ hw₁K va (hD₀_sub hvaD)).symm, hab, (hK_ne_I x₀ hx₀K va (hD₀_sub hvaD)).symm,
            hac, (hK_ne_I w₂ hw₂K va (hD₀_sub hvaD)).symm, (hK_ne_I yd hydK va (hD₀_sub hvaD)).symm, had⟩,
          ⟨hK_ne_I w₁ hw₁K vb (hD₀_sub hvbD), hw₁ne, hK_ne_I w₁ hw₁K vc (hD₀_sub hvcD), hw12,
            hyd_ne_w1.symm, hK_ne_I w₁ hw₁K vd (hD₀_sub hvdD)⟩,
          ⟨(hK_ne_I x₀ hx₀K vb (hD₀_sub hvbD)).symm, hbc, (hK_ne_I w₂ hw₂K vb (hD₀_sub hvbD)).symm,
            (hK_ne_I yd hydK vb (hD₀_sub hvbD)).symm, hbd⟩,
          ⟨hK_ne_I x₀ hx₀K vc (hD₀_sub hvcD), hw₂ne.symm, hyd_ne_x₀.symm, hK_ne_I x₀ hx₀K vd (hD₀_sub hvdD)⟩,
          ⟨(hK_ne_I w₂ hw₂K vc (hD₀_sub hvcD)).symm, (hK_ne_I yd hydK vc (hD₀_sub hvcD)).symm, hcd⟩,
          ⟨hyd_ne_w2.symm, hK_ne_I w₂ hw₂K vd (hD₀_sub hvdD)⟩,
          hK_ne_I yd hydK vd (hD₀_sub hvdD)⟩
      · intro u huI
        have huD : u ∈ D₀ := by
          by_contra hnot
          have : u ∈ R := Finset.mem_sdiff.mpr ⟨huI, hnot⟩
          rw [hRemp] at this; exact Finset.notMem_empty u this
        rcases hDcov u huD with rfl | rfl | rfl | rfl <;> simp
    -- Check the four 3-union Hall conditions; if any fails, `hbad3` closes immediately!
    by_cases h012 : (N v₀ ∪ N v₁ ∪ N v₂).card ≤ 2
    · exact hbad3 v₀ v₁ v₂ v₃ hv₀D hv₁D hv₂D hv₃D hv01 hv02 hv03 hv12 hv13 hv23
        (fun u hu => (hD_mem u).mp hu) h012
    by_cases h013 : (N v₀ ∪ N v₁ ∪ N v₃).card ≤ 2
    · exact hbad3 v₀ v₁ v₃ v₂ hv₀D hv₁D hv₃D hv₂D hv01 hv03 hv02 hv13 hv12 hv23.symm
        (fun u hu => by
          rcases (hD_mem u).mp hu with h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inr h))
          · exact Or.inr (Or.inr (Or.inl h))) h013
    by_cases h023 : (N v₀ ∪ N v₂ ∪ N v₃).card ≤ 2
    · exact hbad3 v₀ v₂ v₃ v₁ hv₀D hv₂D hv₃D hv₁D hv02 hv03 hv01 hv23 hv12.symm hv13.symm
        (fun u hu => by
          rcases (hD_mem u).mp hu with h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inr h))
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))) h023
    by_cases h123 : (N v₁ ∪ N v₂ ∪ N v₃).card ≤ 2
    · exact hbad3 v₁ v₂ v₃ v₀ hv₁D hv₂D hv₃D hv₀D hv12 hv13 hv01.symm hv23 hv02.symm hv03.symm
        (fun u hu => by
          rcases (hD_mem u).mp hu with h | h | h | h
          · exact Or.inr (Or.inr (Or.inr h))
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))) h123
    -- All 4 Hall conditions hold (`N v₀ ∪ N v₁ ∪ N v₂ ∪ N v₃ = K.erase x₀` has size `≥ 5 ≥ 4`)!
    have hall4 : 4 ≤ (N v₀ ∪ N v₁ ∪ N v₂ ∪ N v₃).card := by
      have hsub : K.erase x₀ ⊆ N v₀ ∪ N v₁ ∪ N v₂ ∪ N v₃ := by
        intro y hy
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (hKex_cov y hy)
        have huD := (Finset.mem_filter.mp hu).1
        have huy := (Finset.mem_filter.mp hu).2
        rcases (hD_mem u).mp huD with rfl | rfl | rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hy, huy.symm⟩)))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy, huy.symm⟩)))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy, huy.symm⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy, huy.symm⟩)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hx₀K] at hle; omega
    obtain ⟨y₀, y₁, y₂, y₃, hy0, hy1, hy2, hy3, h01, h02, h03, h12, h13, h23⟩ :=
      exists_four_matching (N v₀) (N v₁) (N v₂) (N v₃)
        (hD₀_deg2 v₀ hv₀D) (hD₀_deg2 v₁ hv₁D) (hD₀_deg2 v₂ hv₂D) (hD₀_deg2 v₃ hv₃D)
        (by omega) (by omega) (by omega) (by omega) hall4
    let Y : Finset α := {y₀, y₁, y₂, y₃}
    have hy0K : y₀ ∈ K := (Finset.mem_erase.mp (Finset.mem_filter.mp hy0).1).2
    have hy1K : y₁ ∈ K := (Finset.mem_erase.mp (Finset.mem_filter.mp hy1).1).2
    have hy2K : y₂ ∈ K := (Finset.mem_erase.mp (Finset.mem_filter.mp hy2).1).2
    have hy3K : y₃ ∈ K := (Finset.mem_erase.mp (Finset.mem_filter.mp hy3).1).2
    have hy0ne : y₀ ≠ x₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp hy0).1).1
    have hy1ne : y₁ ≠ x₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp hy1).1).1
    have hy2ne : y₂ ≠ x₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp hy2).1).1
    have hy3ne : y₃ ≠ x₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp hy3).1).1
    have hYcard : Y.card = 4 := by simp [Y, h01, h02, h03, h12, h13, h23]
    -- Split on whether some `r* ∈ R` has `N_K(r*) ⊆ Y` (`|N_K(r*) \ Y| = 0`)!
    by_cases hsubY : ∃ rStar ∈ R, (K.filter (G.Adj rStar) \ Y).card = 0
    · -- **Subcase 4A**: `N_K(r*) ⊆ Y`, so `|N_K(r*)| ≥ 3` hits both `{y₀, y₁}` and `{y₂, y₃}`!
      obtain ⟨rStar, hrStarR, hrStar0⟩ := hsubY
      have hrStar_sub : K.filter (G.Adj rStar) ⊆ Y :=
        Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hrStar0)
      have hrStar3 := hR_deg3 rStar hrStarR
      -- Helper to build the exact 4A path given `(va, ya), (vb, yb), (vc, yc), (vd, yd)` where `r*` sees `ya` and `yc`.
      have h4A : ∀ (va vb vc vd ya yb yc yd : α),
          va ∈ D₀ → vb ∈ D₀ → vc ∈ D₀ → vd ∈ D₀ →
          va ≠ vb → va ≠ vc → va ≠ vd → vb ≠ vc → vb ≠ vd → vc ≠ vd →
          (∀ u ∈ D₀, u = va ∨ u = vb ∨ u = vc ∨ u = vd) →
          ya ∈ Y → yb ∈ Y → yc ∈ Y → yd ∈ Y →
          ya ∈ K → yb ∈ K → yc ∈ K → yd ∈ K →
          ya ≠ x₀ → yb ≠ x₀ → yc ≠ x₀ → yd ≠ x₀ →
          ya ≠ yb → ya ≠ yc → ya ≠ yd → yb ≠ yc → yb ≠ yd → yc ≠ yd →
          (∀ y ∈ Y, y = ya ∨ y = yb ∨ y = yc ∨ y = yd) →
          G.Adj va ya → G.Adj vb yb → G.Adj vc yc → G.Adj vd yd →
          G.Adj rStar ya → G.Adj rStar yc →
          HasHamiltonianPath G := by
        intro va vb vc vd ya yb yc yd hvaD hvbD hvcD hvdD hab hac had hbc hbd hcd hDcov
          hyaY hybY hycY hydY hyaK hybK hycK hydK hyane hybne hycne hydne
          hyab hyac hyad hybc hybd hycd hYcov hvaya hvbyb hvcyc hvdyd hrSya hrSyc
        have hrStarI : rStar ∈ I := (Finset.mem_sdiff.mp hrStarR).1
        have hrStar_notD : rStar ∉ D₀ := (Finset.mem_sdiff.mp hrStarR).2
        have hx₀va : G.Adj x₀ va := (Finset.mem_filter.mp hvaD).2
        have hx₀vb : G.Adj x₀ vb := (Finset.mem_filter.mp hvbD).2
        refine hassemble_with_cherries [vc, yc, rStar, ya, va, x₀, vb, yb] [yd, vd] []
          (R.erase rStar) (insert x₀ Y) (Finset.erase_subset _ _) ?_ ?_
          (fun _ => by simpa using hybK) (fun _ => by simpa using hydK)
          (by simp [hvcyc, hrSyc.symm, hrSya, hvaya.symm, hx₀va.symm, hx₀vb, hvbyb])
          (by simp [hvdyd.symm]) (by simp) ?_ ?_ ?_
        · intro y hy; rcases Finset.mem_insert.mp hy with rfl | hyY
          · exact hx₀K
          · rcases hYcov y hyY with rfl | rfl | rfl | rfl <;> assumption
        · intro r hr
          have hrR := (Finset.mem_erase.mp hr).2
          have hrne := (Finset.mem_erase.mp hr).1
          have hdj := hR_disj r hrR rStar hrStarR hrne
          have hcap_sub : K.filter (G.Adj r) ∩ insert x₀ Y ⊆ Y \ K.filter (G.Adj rStar) := by
            intro y hy
            have hyr := (Finset.mem_inter.mp hy).1
            have hyF := (Finset.mem_inter.mp hy).2
            have hyY : y ∈ Y := by
              rcases Finset.mem_insert.mp hyF with rfl | hyY'
              · exact (hR_not_x0 r hrR (Finset.mem_filter.mp hyr).2).elim
              · exact hyY'
            exact Finset.mem_sdiff.mpr ⟨hyY, fun hm => Finset.disjoint_left.mp hdj hyr hm⟩
          have hcap_le : (K.filter (G.Adj r) ∩ insert x₀ Y).card ≤ 1 := by
            have hle := Finset.card_le_card hcap_sub
            rw [Finset.card_sdiff_of_subset hrStar_sub, hYcard] at hle; omega
          have hpart := Finset.card_sdiff_add_card_inter (K.filter (G.Adj r)) (insert x₀ Y)
          have h3 := hR_deg3 r hrR; omega
        · simp only [List.flatten_nil, List.append_nil, List.cons_append, List.nil_append,
            List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
          have hrne_a : rStar ≠ va := fun h => hrStar_notD (h ▸ hvaD)
          have hrne_b : rStar ≠ vb := fun h => hrStar_notD (h ▸ hvbD)
          have hrne_c : rStar ≠ vc := fun h => hrStar_notD (h ▸ hvcD)
          have hrne_d : rStar ≠ vd := fun h => hrStar_notD (h ▸ hvdD)
          exact ⟨⟨(hK_ne_I yc hycK vc (hD₀_sub hvcD)).symm, hrne_c.symm, (hK_ne_I ya hyaK vc (hD₀_sub hvcD)).symm,
              hac.symm, (hK_ne_I x₀ hx₀K vc (hD₀_sub hvcD)).symm, hbc.symm, (hK_ne_I yb hybK vc (hD₀_sub hvcD)).symm,
              (hK_ne_I yd hydK vc (hD₀_sub hvcD)).symm, hcd⟩,
            ⟨hK_ne_I yc hycK rStar hrStarI, hyac.symm, hK_ne_I yc hycK va (hD₀_sub hvaD), hycne,
              hK_ne_I yc hycK vb (hD₀_sub hvbD), hybc.symm, hycd, hK_ne_I yc hycK vd (hD₀_sub hvdD)⟩,
            ⟨(hK_ne_I ya hyaK rStar hrStarI).symm, hrne_a, (hK_ne_I x₀ hx₀K rStar hrStarI).symm, hrne_b,
              (hK_ne_I yb hybK rStar hrStarI).symm, (hK_ne_I yd hydK rStar hrStarI).symm, hrne_d⟩,
            ⟨hK_ne_I ya hyaK va (hD₀_sub hvaD), hyane, hK_ne_I ya hyaK vb (hD₀_sub hvbD), hyab, hyad,
              hK_ne_I ya hyaK vd (hD₀_sub hvdD)⟩,
            ⟨(hK_ne_I x₀ hx₀K va (hD₀_sub hvaD)).symm, hab, (hK_ne_I yb hybK va (hD₀_sub hvaD)).symm,
              (hK_ne_I yd hydK va (hD₀_sub hvaD)).symm, had⟩,
            ⟨hK_ne_I x₀ hx₀K vb (hD₀_sub hvbD), hybne.symm, hydne.symm, hK_ne_I x₀ hx₀K vd (hD₀_sub hvdD)⟩,
            ⟨(hK_ne_I yb hybK vb (hD₀_sub hvbD)).symm, (hK_ne_I yd hydK vb (hD₀_sub hvbD)).symm, hbd⟩,
            ⟨hybd, hK_ne_I yb hybK vd (hD₀_sub hvdD)⟩,
            hK_ne_I yd hydK vd (hD₀_sub hvdD)⟩
        · intro x hx
          simp only [List.flatten_nil, List.append_nil, List.cons_append, List.nil_append,
            List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with h | h | h | h | h | h | h | h | h | h
          · rw [h]; exact Or.inr ⟨hD₀_sub hvcD, fun hm => (Finset.mem_sdiff.mp (Finset.mem_erase.mp hm).2).2 hvcD⟩
          · rw [h]; exact Or.inl (Finset.mem_insert_of_mem hycY)
          · rw [h]; exact Or.inr ⟨hrStarI, fun hm => (Finset.mem_erase.mp hm).1 rfl⟩
          · rw [h]; exact Or.inl (Finset.mem_insert_of_mem hyaY)
          · rw [h]; exact Or.inr ⟨hD₀_sub hvaD, fun hm => (Finset.mem_sdiff.mp (Finset.mem_erase.mp hm).2).2 hvaD⟩
          · rw [h]; exact Or.inl (Finset.mem_insert_self x₀ _)
          · rw [h]; exact Or.inr ⟨hD₀_sub hvbD, fun hm => (Finset.mem_sdiff.mp (Finset.mem_erase.mp hm).2).2 hvbD⟩
          · rw [h]; exact Or.inl (Finset.mem_insert_of_mem hybY)
          · rw [h]; exact Or.inl (Finset.mem_insert_of_mem hydY)
          · rw [h]; exact Or.inr ⟨hD₀_sub hvdD, fun hm => (Finset.mem_sdiff.mp (Finset.mem_erase.mp hm).2).2 hvdD⟩
        · intro u huI
          by_cases huD : u ∈ D₀
          · rcases hDcov u huD with rfl | rfl | rfl | rfl <;> right <;> simp
          · by_cases hur : u = rStar
            · subst hur; right; simp
            · exact Or.inl (Finset.mem_erase.mpr ⟨hur, Finset.mem_sdiff.mpr ⟨huI, huD⟩⟩)
      -- Since `N_K(r*) ⊆ {y₀, y₁, y₂, y₃}` has size `≥ 3`, it hits both `{y₀, y₁}` and `{y₂, y₃}`!
      have hhit01 : G.Adj rStar y₀ ∨ G.Adj rStar y₁ := by
        by_contra hnone; push Not at hnone
        have hsub : K.filter (G.Adj rStar) ⊆ {y₂, y₃} := by
          intro y hy
          have hyY := hrStar_sub hy
          simp only [Y, Finset.mem_insert, Finset.mem_singleton] at hyY ⊢
          rcases hyY with rfl | rfl | h'
          · exact (hnone.1 (Finset.mem_filter.mp hy).2).elim
          · exact (hnone.2 (Finset.mem_filter.mp hy).2).elim
          · exact h'
        have hle := Finset.card_le_card hsub; rw [Finset.card_pair h23] at hle; omega
      have hhit23 : G.Adj rStar y₂ ∨ G.Adj rStar y₃ := by
        by_contra hnone; push Not at hnone
        have hsub : K.filter (G.Adj rStar) ⊆ {y₀, y₁} := by
          intro y hy
          have hyY := hrStar_sub hy
          simp only [Y, Finset.mem_insert, Finset.mem_singleton] at hyY ⊢
          rcases hyY with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact (hnone.1 (Finset.mem_filter.mp hy).2).elim
          · exact (hnone.2 (Finset.mem_filter.mp hy).2).elim
        have hle := Finset.card_le_card hsub; rw [Finset.card_pair h01] at hle; omega
      have hy0Y : y₀ ∈ Y := by simp [Y]
      have hy1Y : y₁ ∈ Y := by simp [Y]
      have hy2Y : y₂ ∈ Y := by simp [Y]
      have hy3Y : y₃ ∈ Y := by simp [Y]
      have hY_mem : ∀ y ∈ Y, y = y₀ ∨ y = y₁ ∨ y = y₂ ∨ y = y₃ := by
        intro y hy; simpa [Y] using hy
      rcases hhit01 with hS0 | hS1 <;> rcases hhit23 with hS2 | hS3
      · exact h4A v₀ v₁ v₂ v₃ y₀ y₁ y₂ y₃ hv₀D hv₁D hv₂D hv₃D hv01 hv02 hv03 hv12 hv13 hv23
          (fun u hu => (hD_mem u).mp hu) hy0Y hy1Y hy2Y hy3Y hy0K hy1K hy2K hy3K hy0ne hy1ne hy2ne hy3ne
          h01 h02 h03 h12 h13 h23 hY_mem
          (Finset.mem_filter.mp hy0).2 (Finset.mem_filter.mp hy1).2 (Finset.mem_filter.mp hy2).2 (Finset.mem_filter.mp hy3).2 hS0 hS2
      · exact h4A v₀ v₁ v₃ v₂ y₀ y₁ y₃ y₂ hv₀D hv₁D hv₃D hv₂D hv01 hv03 hv02 hv13 hv12 hv23.symm
          (fun u hu => by rcases (hD_mem u).mp hu with h | h | h | h
                          · exact Or.inl h
                          · exact Or.inr (Or.inl h)
                          · exact Or.inr (Or.inr (Or.inr h))
                          · exact Or.inr (Or.inr (Or.inl h)))
          hy0Y hy1Y hy3Y hy2Y hy0K hy1K hy3K hy2K hy0ne hy1ne hy3ne hy2ne
          h01 h03 h02 h13 h12 h23.symm
          (fun y hy => by rcases hY_mem y hy with h | h | h | h
                          · exact Or.inl h
                          · exact Or.inr (Or.inl h)
                          · exact Or.inr (Or.inr (Or.inr h))
                          · exact Or.inr (Or.inr (Or.inl h)))
          (Finset.mem_filter.mp hy0).2 (Finset.mem_filter.mp hy1).2 (Finset.mem_filter.mp hy3).2 (Finset.mem_filter.mp hy2).2 hS0 hS3
      · exact h4A v₁ v₀ v₂ v₃ y₁ y₀ y₂ y₃ hv₁D hv₀D hv₂D hv₃D hv01.symm hv12 hv13 hv02 hv03 hv23
          (fun u hu => by rcases (hD_mem u).mp hu with h | h | h | h
                          · exact Or.inr (Or.inl h)
                          · exact Or.inl h
                          · exact Or.inr (Or.inr (Or.inl h))
                          · exact Or.inr (Or.inr (Or.inr h)))
          hy1Y hy0Y hy2Y hy3Y hy1K hy0K hy2K hy3K hy1ne hy0ne hy2ne hy3ne
          h01.symm h12 h13 h02 h03 h23
          (fun y hy => by rcases hY_mem y hy with h | h | h | h
                          · exact Or.inr (Or.inl h)
                          · exact Or.inl h
                          · exact Or.inr (Or.inr (Or.inl h))
                          · exact Or.inr (Or.inr (Or.inr h)))
          (Finset.mem_filter.mp hy1).2 (Finset.mem_filter.mp hy0).2 (Finset.mem_filter.mp hy2).2 (Finset.mem_filter.mp hy3).2 hS1 hS2
      · exact h4A v₁ v₀ v₃ v₂ y₁ y₀ y₃ y₂ hv₁D hv₀D hv₃D hv₂D hv01.symm hv13 hv12 hv03 hv02 hv23.symm
          (fun u hu => by rcases (hD_mem u).mp hu with h | h | h | h
                          · exact Or.inr (Or.inl h)
                          · exact Or.inl h
                          · exact Or.inr (Or.inr (Or.inr h))
                          · exact Or.inr (Or.inr (Or.inl h)))
          hy1Y hy0Y hy3Y hy2Y hy1K hy0K hy3K hy2K hy1ne hy0ne hy3ne hy2ne
          h01.symm h13 h12 h03 h02 h23.symm
          (fun y hy => by rcases hY_mem y hy with h | h | h | h
                          · exact Or.inr (Or.inl h)
                          · exact Or.inl h
                          · exact Or.inr (Or.inr (Or.inr h))
                          · exact Or.inr (Or.inr (Or.inl h)))
          (Finset.mem_filter.mp hy1).2 (Finset.mem_filter.mp hy0).2 (Finset.mem_filter.mp hy3).2 (Finset.mem_filter.mp hy2).2 hS1 hS3
    · -- **Subcase 4B**: `∀ r ∈ R, 1 ≤ (N_K(r) \ Y).card`.
      -- Partition `R = R_bad ∪ R_good`, attach each `r ∈ R_bad` to its unique anchor `y_r ∈ N_K(r) ∩ Y`
      -- via `[y_r, r, c_r]`, and cherry-cover `R_good` avoiding `Forb = {x₀} ∪ Y ∪ ⋃_{r ∈ R_bad} N_K(r)`!
      push Not at hsubY
      let R_bad : Finset α := R.filter (fun r => (K.filter (G.Adj r) \ Y).card = 1)
      let R_good : Finset α := R \ R_bad
      have hRbad_sub : R_bad ⊆ R := Finset.filter_subset _ _
      have hRgood_sub : R_good ⊆ R := Finset.sdiff_subset
      -- For each `r ∈ R_bad`, pick `anchor r ∈ N_K(r) ∩ Y` and `extK r ∈ N_K(r) \ Y`.
      have hbad_data : ∀ r ∈ R_bad,
          (K.filter (G.Adj r) ∩ Y).Nonempty ∧ (K.filter (G.Adj r) \ Y).Nonempty := by
        intro r hr
        have hrR := (Finset.mem_filter.mp hr).1
        have h1 := (Finset.mem_filter.mp hr).2
        have h3 := hR_deg3 r hrR
        have hpart := Finset.card_sdiff_add_card_inter (K.filter (G.Adj r)) Y
        exact ⟨Finset.card_pos.mp (by omega), Finset.card_pos.mp (by omega)⟩
      let anchor (r : α) : α :=
        if h : r ∈ R_bad then (hbad_data r h).1.choose else r
      let extK (r : α) : α :=
        if h : r ∈ R_bad then (hbad_data r h).2.choose else r
      have hanchor_mem : ∀ r ∈ R_bad, anchor r ∈ K.filter (G.Adj r) ∩ Y := by
        intro r hr; dsimp only [anchor]; rw [dite_eq_left hr]; exact (hbad_data r hr).1.choose_spec
      have hextK_mem : ∀ r ∈ R_bad, extK r ∈ K.filter (G.Adj r) \ Y := by
        intro r hr; dsimp only [extK]; rw [dite_eq_left hr]; exact (hbad_data r hr).2.choose_spec
      have hanchor_inj : ∀ r₁ ∈ R_bad, ∀ r₂ ∈ R_bad, anchor r₁ = anchor r₂ → r₁ = r₂ := by
        intro r₁ hr₁ r₂ hr₂ heq
        by_contra hne
        have hdj := hR_disj r₁ (hRbad_sub hr₁) r₂ (hRbad_sub hr₂) hne
        exact Finset.disjoint_left.mp hdj (Finset.mem_inter.mp (hanchor_mem r₁ hr₁)).1
          (heq ▸ (Finset.mem_inter.mp (hanchor_mem r₂ hr₂)).1)
      -- Define tail extensions `extR y` (`[y, r, extK r]` or `[y]`) and `extL y` (`[extK r, r, y]` or `[y]`).
      let extR (y : α) : List α :=
        if h : ∃ r ∈ R_bad, anchor r = y then [y, h.choose, extK h.choose] else [y]
      let extL (y : α) : List α :=
        if h : ∃ r ∈ R_bad, anchor r = y then [extK h.choose, h.choose, y] else [y]
      let Forb : Finset α := insert x₀ (Y ∪ R_bad.biUnion (fun r => K.filter (G.Adj r)))
      have hForbK : Forb ⊆ K := by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy1
        · exact hx₀K
        · rcases Finset.mem_union.mp hy1 with hyY | hyB
          · simp only [Y, Finset.mem_insert, Finset.mem_singleton] at hyY
            rcases hyY with rfl | rfl | rfl | rfl <;> assumption
          · obtain ⟨r, _, hyr⟩ := Finset.mem_biUnion.mp hyB
            exact (Finset.mem_filter.mp hyr).1
      -- Properties of `extR` and `extL` for `y ∈ Y`:
      have hextR_prop : ∀ y ∈ Y,
          (∃ hne : extR y ≠ [], (extR y).IsChain G.Adj ∧ (extR y).head hne = y ∧ (extR y).getLast hne ∈ K) ∧
          (extR y).Nodup ∧
          (∀ z ∈ extR y, z = y ∨ ∃ r ∈ R_bad, anchor r = y ∧ (z = r ∨ z = extK r)) := by
        intro y hyY
        have hyK : y ∈ K := hForbK (Finset.mem_insert_of_mem (Finset.mem_union_left _ hyY))
        by_cases h : ∃ r ∈ R_bad, anchor r = y
        · set r := h.choose
          have hr : r ∈ R_bad := h.choose_spec.1
          have hanc : anchor r = y := h.choose_spec.2
          have hrR : r ∈ R := hRbad_sub hr
          have hrI : r ∈ I := (Finset.mem_sdiff.mp hrR).1
          have hyr : G.Adj r y := (Finset.mem_filter.mp (hanc ▸ (Finset.mem_inter.mp (hanchor_mem r hr)).1)).2
          have hce := hextK_mem r hr
          have hcK : extK r ∈ K := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hce).1).1
          have hrc : G.Adj r (extK r) := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hce).1).2
          have hc_ne_y : extK r ≠ y := fun heq => (Finset.mem_sdiff.mp hce).2 (heq ▸ hyY)
          have heq : extR y = [y, r, extK r] := by dsimp only [extR]; rw [dite_eq_left h]
          rw [heq]
          refine ⟨⟨List.cons_ne_nil _ _, by simp [hyr.symm, hrc], rfl, by simpa using hcK⟩, ?_, ?_⟩
          · simp [hK_ne_I y hyK r hrI, hc_ne_y.symm, (hK_ne_I (extK r) hcK r hrI).symm]
          · intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr ⟨r, hr, hanc, Or.inl rfl⟩
            · exact Or.inr ⟨r, hr, hanc, Or.inr rfl⟩
        · have heq : extR y = [y] := by dsimp only [extR]; rw [dite_eq_right h]
          rw [heq]
          exact ⟨⟨List.cons_ne_nil _ _, List.isChain_singleton y, rfl, by simpa using hyK⟩,
            List.nodup_singleton y, fun z hz => Or.inl (List.mem_singleton.mp hz)⟩
      have hextL_prop : ∀ y ∈ Y,
          (∃ hne : extL y ≠ [], (extL y).IsChain G.Adj ∧ (extL y).head hne ∈ K ∧ (extL y).getLast hne = y) ∧
          (extL y).Nodup ∧
          (∀ z ∈ extL y, z = y ∨ ∃ r ∈ R_bad, anchor r = y ∧ (z = r ∨ z = extK r)) := by
        intro y hyY
        have hyK : y ∈ K := hForbK (Finset.mem_insert_of_mem (Finset.mem_union_left _ hyY))
        by_cases h : ∃ r ∈ R_bad, anchor r = y
        · set r := h.choose
          have hr : r ∈ R_bad := h.choose_spec.1
          have hanc : anchor r = y := h.choose_spec.2
          have hrR : r ∈ R := hRbad_sub hr
          have hrI : r ∈ I := (Finset.mem_sdiff.mp hrR).1
          have hyr : G.Adj r y := (Finset.mem_filter.mp (hanc ▸ (Finset.mem_inter.mp (hanchor_mem r hr)).1)).2
          have hce := hextK_mem r hr
          have hcK : extK r ∈ K := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hce).1).1
          have hrc : G.Adj r (extK r) := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hce).1).2
          have hc_ne_y : extK r ≠ y := fun heq => (Finset.mem_sdiff.mp hce).2 (heq ▸ hyY)
          have heq : extL y = [extK r, r, y] := by dsimp only [extL]; rw [dite_eq_left h]
          rw [heq]
          refine ⟨⟨List.cons_ne_nil _ _, by simp [hrc.symm, hyr], by simpa using hcK, rfl⟩, ?_, ?_⟩
          · simp [hK_ne_I (extK r) hcK r hrI, hc_ne_y, (hK_ne_I y hyK r hrI).symm]
          · intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl | rfl
            · exact Or.inr ⟨r, hr, hanc, Or.inr rfl⟩
            · exact Or.inr ⟨r, hr, hanc, Or.inl rfl⟩
            · exact Or.inl rfl
        · have heq : extL y = [y] := by dsimp only [extL]; rw [dite_eq_right h]
          rw [heq]
          exact ⟨⟨List.cons_ne_nil _ _, List.isChain_singleton y, by simpa using hyK, rfl⟩,
            List.nodup_singleton y, fun z hz => Or.inl (List.mem_singleton.mp hz)⟩
      -- Pairwise disjointness across distinct `y ≠ y'` in `Y`, and disjointness from `D₀ ∪ {x₀}`!
      have hext_disj_core : ∀ (y : α) (L : List α), y ∈ Y →
          (∀ z ∈ L, z = y ∨ ∃ r ∈ R_bad, anchor r = y ∧ (z = r ∨ z = extK r)) →
          (∀ z ∈ L, z ∉ D₀ ∧ z ≠ x₀ ∧ (z ∈ Forb ∨ (z ∈ I ∧ z ∉ R_good))) := by
        intro y L hyY hL z hz
        rcases hL z hz with h | ⟨r, hr, _, h | h⟩
        · rw [h]
          have hyK : y ∈ K := hForbK (Finset.mem_insert_of_mem (Finset.mem_union_left _ hyY))
          have hyne : y ≠ x₀ := by
            simp only [Y, Finset.mem_insert, Finset.mem_singleton] at hyY
            rcases hyY with rfl | rfl | rfl | rfl <;> assumption
          exact ⟨fun hm => hS.not_mem_I_of_mem_K hyK (hD₀_sub hm), hyne,
            Or.inl (Finset.mem_insert_of_mem (Finset.mem_union_left _ hyY))⟩
        · rw [h]
          have hrR := hRbad_sub hr
          have hrI := (Finset.mem_sdiff.mp hrR).1
          exact ⟨(Finset.mem_sdiff.mp hrR).2, (hK_ne_I x₀ hx₀K r hrI).symm,
            Or.inr ⟨hrI, fun hm => (Finset.mem_sdiff.mp hm).2 hr⟩⟩
        · rw [h]
          have hce := (Finset.mem_sdiff.mp (hextK_mem r hr)).1
          have hcK := (Finset.mem_filter.mp hce).1
          have hcne : extK r ≠ x₀ := fun hm => hR_not_x0 r (hRbad_sub hr) (hm ▸ (Finset.mem_filter.mp hce).2)
          exact ⟨fun hm => hS.not_mem_I_of_mem_K hcK (hD₀_sub hm), hcne,
            Or.inl (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, hr, hce⟩)))⟩
      have hext_disj_pair : ∀ (ya yb : α) (La Lb : List α), ya ∈ Y → yb ∈ Y → ya ≠ yb →
          (∀ z ∈ La, z = ya ∨ ∃ r ∈ R_bad, anchor r = ya ∧ (z = r ∨ z = extK r)) →
          (∀ z ∈ Lb, z = yb ∨ ∃ r ∈ R_bad, anchor r = yb ∧ (z = r ∨ z = extK r)) →
          List.Disjoint La Lb := by
        intro ya yb La Lb hyaY hybY hab hLa hLb z hza hzb
        have hyaK : ya ∈ K := hForbK (Finset.mem_insert_of_mem (Finset.mem_union_left _ hyaY))
        have hybK : yb ∈ K := hForbK (Finset.mem_insert_of_mem (Finset.mem_union_left _ hybY))
        rcases hLa z hza with rfl | ⟨ra, hra, hanca, rfl | rfl⟩ <;>
        rcases hLb _ hzb with h1 | ⟨rb, hrb, hancb, h2 | h3⟩
        · exact hab h1
        · exact hS.not_mem_I_of_mem_K hyaK (h2 ▸ (Finset.mem_sdiff.mp (hRbad_sub hrb)).1)
        · exact (Finset.mem_sdiff.mp (hextK_mem rb hrb)).2 (h3 ▸ hyaY)
        · exact hS.not_mem_I_of_mem_K hybK (h1.symm ▸ (Finset.mem_sdiff.mp (hRbad_sub hra)).1)
        · exact hab (hanca.symm.trans ((congrArg anchor h2).trans hancb))
        · exact hS.not_mem_I_of_mem_K (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hextK_mem rb hrb)).1).1
            (h3.symm ▸ (Finset.mem_sdiff.mp (hRbad_sub hra)).1)
        · exact (Finset.mem_sdiff.mp (hextK_mem ra hra)).2 (h1 ▸ hybY)
        · exact hS.not_mem_I_of_mem_K (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hextK_mem ra hra)).1).1
            (h2 ▸ (Finset.mem_sdiff.mp (hRbad_sub hrb)).1)
        · have hne : ra ≠ rb := fun heq => hab (hanca.symm.trans ((congrArg anchor heq).trans hancb))
          have hdj := hR_disj ra (hRbad_sub hra) rb (hRbad_sub hrb) hne
          exact Finset.disjoint_left.mp hdj (Finset.mem_sdiff.mp (hextK_mem ra hra)).1
            (h3 ▸ (Finset.mem_sdiff.mp (hextK_mem rb hrb)).1)
      -- Assemble `L_left = v₂ :: extR y₂`, `B_01 = extL y₀ ++ [v₀, x₀, v₁] ++ extR y₁`, `L_right = extL y₃ ++ [v₃]`!
      have hy0Y : y₀ ∈ Y := by simp [Y]
      have hy1Y : y₁ ∈ Y := by simp [Y]
      have hy2Y : y₂ ∈ Y := by simp [Y]
      have hy3Y : y₃ ∈ Y := by simp [Y]
      obtain ⟨⟨hE0ne, hE0ch, hE0hK, hE0last⟩, hE0nd, hE0mem⟩ := hextL_prop y₀ hy0Y
      obtain ⟨⟨hE1ne, hE1ch, hE1head, hE1lK⟩, hE1nd, hE1mem⟩ := hextR_prop y₁ hy1Y
      obtain ⟨⟨hE2ne, hE2ch, hE2head, hE2lK⟩, hE2nd, hE2mem⟩ := hextR_prop y₂ hy2Y
      obtain ⟨⟨hE3ne, hE3ch, hE3hK, hE3last⟩, hE3nd, hE3mem⟩ := hextL_prop y₃ hy3Y
      let L_left := v₂ :: extR y₂
      let B_01 := extL y₀ ++ [v₀, x₀, v₁] ++ extR y₁
      let L_right := extL y₃ ++ [v₃]
      have hx₀v₀ : G.Adj x₀ v₀ := (Finset.mem_filter.mp hv₀D).2
      have hx₀v₁ : G.Adj x₀ v₁ := (Finset.mem_filter.mp hv₁D).2
      have hLch : L_left.IsChain G.Adj := by
        dsimp only [L_left]
        rw [show v₂ :: extR y₂ = [v₂] ++ extR y₂ from rfl, List.isChain_append]
        refine ⟨List.isChain_singleton v₂, hE2ch, fun x hx y hy => ?_⟩
        rw [Option.mem_def, List.getLast?_singleton] at hx
        rw [Option.mem_def, List.head?_eq_some_head hE2ne] at hy
        rw [← Option.some.inj hx, ← Option.some.inj hy, hE2head]
        exact (Finset.mem_filter.mp hy2).2
      have hRch : L_right.IsChain G.Adj := by
        dsimp only [L_right]
        rw [List.isChain_append]
        refine ⟨hE3ch, List.isChain_singleton v₃, fun x hx y hy => ?_⟩
        rw [Option.mem_def, List.getLast?_eq_some_getLast hE3ne] at hx
        rw [Option.mem_def, List.head?_cons] at hy
        rw [← Option.some.inj hx, ← Option.some.inj hy, hE3last]
        exact (Finset.mem_filter.mp hy3).2.symm
      have hB01ch : B_01.IsChain G.Adj := by
        dsimp only [B_01]
        have h1 : (extL y₀ ++ [v₀, x₀, v₁]).IsChain G.Adj := by
          rw [List.isChain_append]
          refine ⟨hE0ch, by simp [hx₀v₀.symm, hx₀v₁], fun x hx y hy => ?_⟩
          rw [Option.mem_def, List.getLast?_eq_some_getLast hE0ne] at hx
          rw [Option.mem_def, List.head?_cons] at hy
          rw [← Option.some.inj hx, ← Option.some.inj hy, hE0last]
          exact (Finset.mem_filter.mp hy0).2.symm
        rw [List.isChain_append]
        refine ⟨h1, hE1ch, fun x hx y hy => ?_⟩
        have hne1 : extL y₀ ++ [v₀, x₀, v₁] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
        rw [Option.mem_def, List.getLast?_eq_some_getLast hne1,
          List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hx
        rw [Option.mem_def, List.head?_eq_some_head hE1ne] at hy
        have hxEq : x = v₁ := by simpa using (Option.some.inj hx).symm
        rw [hxEq, ← Option.some.inj hy, hE1head]
        exact (Finset.mem_filter.mp hy1).2
      have hB01ne : B_01 ≠ [] := by
        dsimp only [B_01]; exact List.append_ne_nil_of_right_ne_nil _ hE1ne
      have hB01hK : B_01.head hB01ne ∈ K := by
        dsimp only [B_01]
        have h1 : extL y₀ ++ [v₀, x₀, v₁] ≠ [] := List.append_ne_nil_of_left_ne_nil hE0ne _
        rw [List.head_append_of_ne_nil h1, List.head_append_of_ne_nil hE0ne]; exact hE0hK
      have hB01lK : B_01.getLast hB01ne ∈ K := by
        dsimp only [B_01]; rw [List.getLast_append_of_ne_nil _ hE1ne]; exact hE1lK
      -- Every `r ∈ R_good` has `≥ 2` neighbors in `K.filter (G.Adj r) \ Forb`!
      have hRgood_deg2 : ∀ r ∈ R_good, 2 ≤ (K.filter (G.Adj r) \ Forb).card := by
        intro r hr
        have hrR := (Finset.mem_sdiff.mp hr).1
        have hrNotBad := (Finset.mem_sdiff.mp hr).2
        have hne0 : (K.filter (G.Adj r) \ Y).card ≠ 0 := hsubY r hrR
        have hne1 : (K.filter (G.Adj r) \ Y).card ≠ 1 := fun h1 =>
          hrNotBad (Finset.mem_filter.mpr ⟨hrR, h1⟩)
        have hge2 : 2 ≤ (K.filter (G.Adj r) \ Y).card := by omega
        have hsub : K.filter (G.Adj r) \ Y ⊆ K.filter (G.Adj r) \ Forb := by
          intro y hy
          have hyr := (Finset.mem_sdiff.mp hy).1
          have hyNotY := (Finset.mem_sdiff.mp hy).2
          refine Finset.mem_sdiff.mpr ⟨hyr, fun hyF => ?_⟩
          rcases Finset.mem_insert.mp hyF with rfl | hy1
          · exact hR_not_x0 r hrR (Finset.mem_filter.mp hyr).2
          · rcases Finset.mem_union.mp hy1 with hyY | hyB
            · exact hyNotY hyY
            · obtain ⟨rb, hrb, hyrb⟩ := Finset.mem_biUnion.mp hyB
              have hrne : r ≠ rb := fun heq => hrNotBad (heq ▸ hrb)
              exact Finset.disjoint_left.mp (hR_disj r hrR rb (hRbad_sub hrb) hrne) hyr hyrb
        have hle := Finset.card_le_card hsub; omega
      -- Nodup of `L_left ++ B_01 ++ L_right` (5 disjoint pieces: `extR y₂`, `extL y₀`, `extR y₁`, `extL y₃`, and `{v₀, v₁, v₂, v₃, x₀}`)!
      have hnd_all : (L_left ++ [B_01].flatten ++ L_right).Nodup := by
        -- Prove via pairwise disjointness of `[v₂] ++ extR y₂ ++ extL y₀ ++ [v₀, x₀, v₁] ++ extR y₁ ++ extL y₃ ++ [v₃]`.
        have hcore5 : ([v₂, v₀, x₀, v₁, v₃] : List α).Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            not_false_eq_true, List.nodup_nil, and_true]
          exact ⟨⟨hv02.symm, (hK_ne_I x₀ hx₀K v₂ (hD₀_sub hv₂D)).symm, hv12.symm, hv23⟩,
            ⟨(hK_ne_I x₀ hx₀K v₀ (hD₀_sub hv₀D)).symm, hv01, hv03⟩,
            ⟨hK_ne_I x₀ hx₀K v₁ (hD₀_sub hv₁D), hK_ne_I x₀ hx₀K v₃ (hD₀_sub hv₃D)⟩, hv13⟩
        have hdisj_c : ∀ (y : α) (L : List α), y ∈ Y →
            (∀ z ∈ L, z = y ∨ ∃ r ∈ R_bad, anchor r = y ∧ (z = r ∨ z = extK r)) →
            List.Disjoint L [v₂, v₀, x₀, v₁, v₃] := by
          intro y L hyY hL z hzL hzC
          have hc := hext_disj_core y L hyY hL z hzL
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hzC
          rcases hzC with rfl | rfl | rfl | rfl | rfl
          · exact hc.1 hv₂D
          · exact hc.1 hv₀D
          · exact hc.2.1 rfl
          · exact hc.1 hv₁D
          · exact hc.1 hv₃D
        have h01_dj := hext_disj_pair y₀ y₁ (extL y₀) (extR y₁) hy0Y hy1Y h01 hE0mem hE1mem
        have h02_dj := hext_disj_pair y₀ y₂ (extL y₀) (extR y₂) hy0Y hy2Y h02 hE0mem hE2mem
        have h03_dj := hext_disj_pair y₀ y₃ (extL y₀) (extL y₃) hy0Y hy3Y h03 hE0mem hE3mem
        have h12_dj := hext_disj_pair y₁ y₂ (extR y₁) (extR y₂) hy1Y hy2Y h12 hE1mem hE2mem
        have h13_dj := hext_disj_pair y₁ y₃ (extR y₁) (extL y₃) hy1Y hy3Y h13 hE1mem hE3mem
        have h23_dj := hext_disj_pair y₂ y₃ (extR y₂) (extL y₃) hy2Y hy3Y h23 hE2mem hE3mem
        have h0c := hdisj_c y₀ (extL y₀) hy0Y hE0mem
        have h1c := hdisj_c y₁ (extR y₁) hy1Y hE1mem
        have h2c := hdisj_c y₂ (extR y₂) hy2Y hE2mem
        have h3c := hdisj_c y₃ (extL y₃) hy3Y hE3mem
        have hperm : List.Perm (L_left ++ [B_01].flatten ++ L_right)
            ([v₂, v₀, x₀, v₁, v₃] ++ (extR y₂ ++ (extL y₀ ++ (extR y₁ ++ extL y₃)))) := by
          simp only [L_left, B_01, L_right, List.flatten_cons, List.flatten_nil, List.append_nil]
          have h1 : List.Perm (v₂ :: extR y₂ ++ (extL y₀ ++ [v₀, x₀, v₁] ++ extR y₁) ++ (extL y₃ ++ [v₃]))
              ([v₂] ++ extR y₂ ++ extL y₀ ++ [v₀, x₀, v₁] ++ extR y₁ ++ extL y₃ ++ [v₃]) := by
            simp [List.append_assoc]
          refine h1.trans ?_
          -- Move `[v₀, x₀, v₁]` and `[v₃]` to the front using `List.perm_append_comm`!
          have p1 : List.Perm ([v₂] ++ extR y₂ ++ extL y₀ ++ [v₀, x₀, v₁])
              ([v₂, v₀, x₀, v₁] ++ (extR y₂ ++ extL y₀)) := by
            have pa : List.Perm ((extR y₂ ++ extL y₀) ++ [v₀, x₀, v₁]) ([v₀, x₀, v₁] ++ (extR y₂ ++ extL y₀)) :=
              List.perm_append_comm
            simpa [List.append_assoc] using pa.append_left [v₂]
          have p2 : List.Perm (([v₂] ++ extR y₂ ++ extL y₀ ++ [v₀, x₀, v₁]) ++ (extR y₁ ++ extL y₃ ++ [v₃]))
              (([v₂, v₀, x₀, v₁] ++ (extR y₂ ++ extL y₀)) ++ ([v₃] ++ (extR y₁ ++ extL y₃))) :=
            p1.append (by simpa [List.append_assoc] using (List.perm_append_comm (l₁ := extR y₁ ++ extL y₃) (l₂ := [v₃])))
          have p3 : List.Perm (([v₂, v₀, x₀, v₁] ++ (extR y₂ ++ extL y₀)) ++ ([v₃] ++ (extR y₁ ++ extL y₃)))
              ([v₂, v₀, x₀, v₁, v₃] ++ (extR y₂ ++ (extL y₀ ++ (extR y₁ ++ extL y₃)))) := by
            have pb : List.Perm ((extR y₂ ++ extL y₀) ++ [v₃]) ([v₃] ++ (extR y₂ ++ extL y₀)) :=
              List.perm_append_comm
            have pc := (pb.append_left [v₂, v₀, x₀, v₁]).append_right (extR y₁ ++ extL y₃)
            simpa [List.append_assoc] using pc
          have p2' : List.Perm ([v₂] ++ extR y₂ ++ extL y₀ ++ [v₀, x₀, v₁] ++ extR y₁ ++ extL y₃ ++ [v₃])
              (([v₂, v₀, x₀, v₁] ++ (extR y₂ ++ extL y₀)) ++ ([v₃] ++ (extR y₁ ++ extL y₃))) := by
            simpa [List.append_assoc] using p2
          exact p2'.trans p3
        rw [hperm.nodup_iff]
        refine List.nodup_append.mpr ⟨hcore5, ?_, fun x hx y hy hxy => ?_⟩
        · refine List.nodup_append.mpr ⟨hE2nd, List.nodup_append.mpr ⟨hE0nd, List.nodup_append.mpr ⟨hE1nd, hE3nd, fun x hx y hy hxy => h13_dj hx (hxy ▸ hy)⟩,
            fun x hx y hy hxy => ?_⟩, fun x hx y hy hxy => ?_⟩
          · rcases List.mem_append.mp hy with hy1 | hy3
            · exact h01_dj hx (hxy ▸ hy1)
            · exact h03_dj hx (hxy ▸ hy3)
          · rcases List.mem_append.mp hy with hy0 | hy13
            · exact h02_dj hy0 (hxy ▸ hx)
            · rcases List.mem_append.mp hy13 with hy1 | hy3
              · exact h12_dj hy1 (hxy ▸ hx)
              · exact h23_dj hx (hxy ▸ hy3)
        · subst hxy
          rcases List.mem_append.mp hy with hy2 | hy013
          · exact h2c hy2 hx
          · rcases List.mem_append.mp hy013 with hy0 | hy13
            · exact h0c hy0 hx
            · rcases List.mem_append.mp hy13 with hy1 | hy3
              · exact h1c hy1 hx
              · exact h3c hy3 hx
      refine hassemble_with_cherries L_left L_right [B_01] R_good Forb hRgood_sub hForbK hRgood_deg2
        (fun _ => by dsimp only [L_left]; rw [List.getLast_cons hE2ne]; exact hE2lK)
        (fun _ => by dsimp only [L_right]; rw [List.head_append_of_ne_nil hE3ne]; exact hE3hK)
        hLch hRch (fun B hB => by
          rw [List.mem_singleton.mp hB]; exact ⟨hB01ne, hB01ch, hB01hK, hB01lK⟩) hnd_all ?_ ?_
      · intro x hx
        simp only [L_left, B_01, L_right, List.flatten_cons, List.flatten_nil, List.append_nil,
          List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with ((rfl | hx2) | ((hx0 | (rfl | rfl | rfl)) | hx1)) | (hx3 | rfl)
        · exact Or.inr ⟨hD₀_sub hv₂D, fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).2 hv₂D⟩
        · exact (hext_disj_core y₂ (extR y₂) hy2Y hE2mem x hx2).2.2
        · exact (hext_disj_core y₀ (extL y₀) hy0Y hE0mem x hx0).2.2
        · exact Or.inr ⟨hD₀_sub hv₀D, fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).2 hv₀D⟩
        · exact Or.inl (by simp [Forb])
        · exact Or.inr ⟨hD₀_sub hv₁D, fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).2 hv₁D⟩
        · exact (hext_disj_core y₁ (extR y₁) hy1Y hE1mem x hx1).2.2
        · exact (hext_disj_core y₃ (extL y₃) hy3Y hE3mem x hx3).2.2
        · exact Or.inr ⟨hD₀_sub hv₃D, fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).2 hv₃D⟩
      · intro u huI
        by_cases huD : u ∈ D₀
        · right
          simp only [L_left, B_01, L_right, List.flatten_cons, List.flatten_nil, List.append_nil,
            List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
          rcases (hD_mem u).mp huD with h | h | h | h
          · rw [h]; exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inl rfl))))
          · rw [h]; exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr rfl)))))
          · rw [h]; exact Or.inl (Or.inl (Or.inl rfl))
          · rw [h]; exact Or.inr (Or.inr rfl)
        · have huR : u ∈ R := Finset.mem_sdiff.mpr ⟨huI, huD⟩
          by_cases huB : u ∈ R_bad
          · right
            have hancY : anchor u ∈ Y := (Finset.mem_inter.mp (hanchor_mem u huB)).2
            have hmem_extR : ∀ y, anchor u = y → u ∈ extR y := by
              intro y hy
              have hex : ∃ r ∈ R_bad, anchor r = y := ⟨u, huB, hy⟩
              have heq : extR y = [y, hex.choose, extK hex.choose] := by dsimp only [extR]; rw [dite_eq_left hex]
              have hch : hex.choose = u := hanchor_inj hex.choose hex.choose_spec.1 u huB (hex.choose_spec.2.trans hy.symm)
              rw [heq, hch]; simp
            have hmem_extL : ∀ y, anchor u = y → u ∈ extL y := by
              intro y hy
              have hex : ∃ r ∈ R_bad, anchor r = y := ⟨u, huB, hy⟩
              have heq : extL y = [extK hex.choose, hex.choose, y] := by dsimp only [extL]; rw [dite_eq_left hex]
              have hch : hex.choose = u := hanchor_inj hex.choose hex.choose_spec.1 u huB (hex.choose_spec.2.trans hy.symm)
              rw [heq, hch]; simp
            simp only [Y, Finset.mem_insert, Finset.mem_singleton] at hancY
            simp only [L_left, B_01, L_right, List.flatten_cons, List.flatten_nil, List.append_nil,
              List.mem_append, List.mem_cons]
            rcases hancY with h0 | h1 | h2 | h3
            · exact Or.inl (Or.inr (Or.inl (Or.inl (hmem_extL y₀ h0))))
            · exact Or.inl (Or.inr (Or.inr (hmem_extR y₁ h1)))
            · exact Or.inl (Or.inl (Or.inr (hmem_extR y₂ h2)))
            · exact Or.inr (Or.inl (hmem_extL y₃ h3))
          · exact Or.inl (Finset.mem_sdiff.mpr ⟨huR, huB⟩)

end WOW199
