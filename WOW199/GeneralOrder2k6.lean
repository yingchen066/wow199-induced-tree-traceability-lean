/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import WOW199.Defs
public import WOW199.UniversalToughness
public import WOW199.ToughnessAndExtremal
public import WOW199.ClawFreeP5Free
public import WOW199.ClawTraceable
public import WOW199.BigalkeJung
public import WOW199.SplitTraceable
public import WOW199.K3Main
public import WOW199.GeneralOrderAndTightScattering

/-!
# All-`κ` Balanced-Partition Traceability & Sharp Order Threshold `|V(G)| ≤ 2κ(G) + 6`

This module proves two unconditional all-`κ` (`κ(G) ≥ 1`) traceability theorems for **arbitrary
general graphs** (no split, bipartite, chordal, or claw-free assumptions):

1. **`wow199_traceable_of_balanced_indep`** (*All-`κ` Balanced-Partition General Graphs*):
   Every finite connected graph `G` (`|V| ≥ 2`) with `largestInducedTreeSize G - 2 ≤ κ(G)` and
   an independent set `I` of half the vertices (`2 * |I| = |V|`) satisfying either `κ ≤ 3`,
   `(κ = 4 ∧ |I| ≤ 7)`, or `(5 ≤ κ ∧ |I| ≤ 2 * κ - 2)` has a Hamiltonian path — with **arbitrary**
   induced subgraph on `V \ I`.

2. **`wow199_traceable_of_card_le_two_kappa_add_six`** (*All-`κ` Order Threshold `2κ + 6`*):
   Every finite connected graph `G` (`|V| ≥ 2`) with `largestInducedTreeSize G - 2 ≤ κ(G)` and
   `|V(G)| ≤ 2 * κ(G) + 6` has a Hamiltonian path (for **all** `κ(G) ≥ 1`), strictly beating Jung's
   sharp 1-tough-join threshold `2κ + 5` (at `2κ + 6`, `G_k^sharp = K_k ∨ (Net ⊔ K̄_k)` is a
   1-tough-join non-traceable graph with `tree = κ + 4`).
-/

@[expose] public section

namespace WOW199

open SimpleGraph

section GeneralOrder2k6

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ### Section 1: Compact Bipartite Cycle Rotation, Reversal, Closure, and Prefix Stitching -/

private def go26_rotEquiv {m : ℕ} (hm : 0 < m) (c : Fin m) : Fin m ≃ Fin m where
  toFun j := ⟨(c.1 + j.1) % m, Nat.mod_lt _ hm⟩
  invFun j := ⟨(j.1 + m - c.1) % m, Nat.mod_lt _ hm⟩
  left_inv j := by
    apply Fin.ext; dsimp
    set v := (c.1 + j.1) % m
    by_cases hij : c.1 + j.1 < m
    · have hv : v = c.1 + j.1 := Nat.mod_eq_of_lt hij
      rw [hv, show c.1 + j.1 + m - c.1 = j.1 + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
    · have hv : v = c.1 + j.1 - m := by
        have h1 : c.1 + j.1 = (c.1 + j.1 - m) + m := by omega
        calc v = ((c.1 + j.1 - m) + m) % m := by rw [← h1]
          _ = (c.1 + j.1 - m) % m := Nat.add_mod_right _ m
          _ = c.1 + j.1 - m := Nat.mod_eq_of_lt (by omega)
      rw [hv, show c.1 + j.1 - m + m - c.1 = j.1 by omega, Nat.mod_eq_of_lt j.2]
  right_inv j := by
    apply Fin.ext; dsimp
    rw [Nat.add_mod_mod, show c.1 + (j.1 + m - c.1) = j.1 + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt j.2]

private lemma go26_rotEquiv_finNext {m : ℕ} (hm : 0 < m) (c j : Fin m) :
    go26_rotEquiv hm c (finNext j) = finNext (go26_rotEquiv hm c j) := by
  apply Fin.ext; dsimp [go26_rotEquiv, finNext]
  rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]

private lemma go26_isBipHamCycle_rot {X Y : Type*} {m : ℕ} (hm : 0 < m)
    {B : X → Y → Prop} {f : Fin m ≃ X} {g : Fin m ≃ Y}
    (hcyc : IsBipHamCycle B f g) (c : Fin m) :
    IsBipHamCycle B ((go26_rotEquiv hm c).trans f) ((go26_rotEquiv hm c).trans g) := by
  intro j
  have h := hcyc (go26_rotEquiv hm c j)
  refine ⟨h.1, ?_⟩
  change B (f (go26_rotEquiv hm c (finNext j))) (g (go26_rotEquiv hm c j))
  rw [go26_rotEquiv_finNext]
  exact h.2

private def go26_revX {m : ℕ} (hm : 0 < m) : Fin m ≃ Fin m :=
  Function.Involutive.toPerm (fun j : Fin m => ⟨(m - j.1) % m, Nat.mod_lt _ hm⟩) (by
    intro j; apply Fin.ext; dsimp
    by_cases hj : j.1 = 0
    · simp [hj]
    · have h1 : (m - j.1) % m = m - j.1 := Nat.mod_eq_of_lt (by omega)
      rw [h1, show m - (m - j.1) = j.1 by omega, Nat.mod_eq_of_lt j.2])

private def go26_revY {m : ℕ} : Fin m ≃ Fin m :=
  Function.Involutive.toPerm (fun j : Fin m => ⟨m - 1 - j.1, by omega⟩) (by
    intro j; apply Fin.ext; dsimp; omega)

private lemma go26_revY_invol {m : ℕ} (j : Fin m) : go26_revY (go26_revY j) = j :=
  Fin.ext (by change m - 1 - (m - 1 - j.1) = j.1; omega)

private lemma go26_finNext_revY {m : ℕ} (hm : 0 < m) (j : Fin m) :
    finNext (go26_revY j) = go26_revX hm j := by
  apply Fin.ext
  change (m - 1 - j.1 + 1) % m = (m - j.1) % m
  rw [show m - 1 - j.1 + 1 = m - j.1 by omega]

private lemma go26_revX_finNext {m : ℕ} (hm : 0 < m) (j : Fin m) :
    go26_revX hm (finNext j) = go26_revY j := by
  apply Fin.ext
  change (m - (j.1 + 1) % m) % m = m - 1 - j.1
  by_cases hj : j.1 + 1 < m
  · rw [Nat.mod_eq_of_lt hj, show m - (j.1 + 1) = m - 1 - j.1 by omega,
      Nat.mod_eq_of_lt (by omega)]
  · have hjm : j.1 + 1 = m := by omega
    rw [hjm, Nat.mod_self, Nat.sub_zero, Nat.mod_self]; omega

private lemma go26_isBipHamCycle_rev {X Y : Type*} {m : ℕ} (hm : 0 < m)
    {B : X → Y → Prop} {f : Fin m ≃ X} {g : Fin m ≃ Y}
    (hcyc : IsBipHamCycle B f g) :
    IsBipHamCycle B ((go26_revX hm).trans f) (go26_revY.trans g) := by
  intro j
  change B (f (go26_revX hm j)) (g (go26_revY j)) ∧
    B (f (go26_revX hm (finNext j))) (g (go26_revY j))
  rw [← go26_finNext_revY hm j, go26_revX_finNext hm j]
  exact ⟨(hcyc (go26_revY j)).2, (hcyc (go26_revY j)).1⟩

private lemma go26_bip_degree_crossover
    {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {m : ℕ} (hm2 : 2 ≤ m)
    {B : X → Y → Prop} [∀ x y, Decidable (B x y)]
    (f : Fin m ≃ X) (g : Fin m ≃ Y)
    (hfg : ∀ j : Fin m, B (f j) (g j))
    (hgf : ∀ (j : ℕ) (hj : j + 1 < m), B (f ⟨j + 1, hj⟩) (g ⟨j, by omega⟩))
    (hno : ¬B (f ⟨0, by omega⟩) (g ⟨m - 1, by omega⟩))
    (hdeg : m + 1 ≤ (Finset.univ.filter (fun y => B (f ⟨0, by omega⟩) y)).card +
      (Finset.univ.filter (fun x => B x (g ⟨m - 1, by omega⟩))).card) :
    HasBipHamCycle m B := by
  classical
  let x0 := f ⟨0, by omega⟩
  let y0 := g ⟨m - 1, by omega⟩
  let A : Finset (Fin m) := Finset.univ.filter (fun k => B x0 (g k))
  let C : Finset (Fin m) := Finset.univ.filter (fun k => B (f k) y0)
  have hAcard : A.card = (Finset.univ.filter (fun y => B x0 y)).card := by
    refine Finset.card_bij (fun k _ => g k) (fun k hk => ?_)
      (fun _ _ _ _ hab => g.injective hab) (fun y hy => ?_)
    · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk
    · refine ⟨g.symm y, ?_, g.apply_symm_apply y⟩
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rwa [g.apply_symm_apply]
  have hCcard : C.card = (Finset.univ.filter (fun x => B x y0)).card := by
    refine Finset.card_bij (fun k _ => f k) (fun k hk => ?_)
      (fun _ _ _ _ hab => f.injective hab) (fun x hx => ?_)
    · simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk
    · refine ⟨f.symm x, ?_, f.apply_symm_apply x⟩
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rwa [f.apply_symm_apply]
  have hAC_pos : 0 < (A ∩ C).card := by
    have hunion : (A ∪ C).card ≤ m := by
      calc (A ∪ C).card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
        _ = m := Fintype.card_fin m
    have hiu := Finset.card_union_add_card_inter A C
    dsimp only [x0, y0] at hAcard hCcard
    omega
  obtain ⟨k, hkAC⟩ := Finset.card_pos.mp hAC_pos
  have hkA : B x0 (g k) := (Finset.mem_filter.mp (Finset.mem_inter.mp hkAC).1).2
  have hkC : B (f k) y0 := (Finset.mem_filter.mp (Finset.mem_inter.mp hkAC).2).2
  have hk_gt0 : 1 ≤ k.1 := by
    by_contra hlt
    have hk0 : k = ⟨0, by omega⟩ := Fin.ext (by change k.1 = 0; omega)
    rw [hk0] at hkC; exact hno hkC
  have hk_lt : k.1 + 1 < m := by
    by_contra hge
    have hkm : k = ⟨m - 1, by omega⟩ := Fin.ext (by change k.1 = m - 1; omega)
    rw [hkm] at hkA; exact hno hkA
  let σX_fn : Fin m → Fin m := fun t =>
    if h : t.1 ≤ k.1 then t else ⟨m + k.1 - t.1, by omega⟩
  have hσX_inv : Function.Involutive σX_fn := by
    intro t; dsimp only [σX_fn]
    by_cases h1 : t.1 ≤ k.1
    · simp only [h1, ↓reduceDIte]
    · simp only [h1, show ¬(m + k.1 - t.1 ≤ k.1) by omega, ↓reduceDIte]
      exact Fin.ext (by dsimp; omega)
  let σY_fn : Fin m → Fin m := fun t =>
    if h : t.1 < k.1 then t else ⟨m - 1 + k.1 - t.1, by omega⟩
  have hσY_inv : Function.Involutive σY_fn := by
    intro t; dsimp only [σY_fn]
    by_cases h1 : t.1 < k.1
    · simp only [h1, ↓reduceDIte]
    · simp only [h1, show ¬(m - 1 + k.1 - t.1 < k.1) by omega, ↓reduceDIte]
      exact Fin.ext (by dsimp; omega)
  refine ⟨hσX_inv.toPerm.trans f, hσY_inv.toPerm.trans g, fun t => ?_⟩
  change B (f (σX_fn t)) (g (σY_fn t)) ∧ B (f (σX_fn (finNext t))) (g (σY_fn t))
  constructor
  · by_cases htk : t.1 < k.1
    · have h1 : σX_fn t = t := by dsimp [σX_fn]; simp only [show t.1 ≤ k.1 by omega, ↓reduceDIte]
      have h2 : σY_fn t = t := by dsimp [σY_fn]; simp only [htk, ↓reduceDIte]
      rw [h1, h2]; exact hfg t
    · by_cases hteq : t.1 = k.1
      · have h1 : σX_fn t = k := by
          dsimp [σX_fn]; simp only [show t.1 ≤ k.1 by omega, ↓reduceDIte]; exact Fin.ext hteq
        have h2 : σY_fn t = ⟨m - 1, by omega⟩ := by
          dsimp [σY_fn]; simp only [htk, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)
        rw [h1, h2]; exact hkC
      · let s : ℕ := m - 1 + k.1 - t.1
        have hs1 : s + 1 < m := by omega
        have h1 : σX_fn t = ⟨s + 1, hs1⟩ := by
          dsimp [σX_fn]; simp only [show ¬(t.1 ≤ k.1) by omega, ↓reduceDIte]
          exact Fin.ext (by dsimp [s]; omega)
        have h2 : σY_fn t = ⟨s, by omega⟩ := by
          dsimp [σY_fn]; simp only [htk, ↓reduceDIte]; rfl
        rw [h1, h2]; exact hgf s hs1
  · by_cases htk : t.1 < k.1
    · have hnext : finNext t = ⟨t.1 + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
      have h1 : σX_fn (finNext t) = ⟨t.1 + 1, by omega⟩ := by
        rw [hnext]; dsimp [σX_fn]; simp only [show t.1 + 1 ≤ k.1 by omega, ↓reduceDIte]
      have h2 : σY_fn t = ⟨t.1, by omega⟩ := by
        dsimp [σY_fn]; simp only [htk, ↓reduceDIte]
      rw [h1, h2]; exact hgf t.1 (by omega)
    · by_cases htm : t.1 + 1 < m
      · have hnext : finNext t = ⟨t.1 + 1, htm⟩ := Fin.ext (Nat.mod_eq_of_lt htm)
        let s : ℕ := m - 1 + k.1 - t.1
        have h1 : σX_fn (finNext t) = ⟨s, by omega⟩ := by
          rw [hnext]; dsimp [σX_fn]; simp only [show ¬(t.1 + 1 ≤ k.1) by omega, ↓reduceDIte]
          exact Fin.ext (by dsimp [s]; omega)
        have h2 : σY_fn t = ⟨s, by omega⟩ := by
          dsimp [σY_fn]; simp only [htk, ↓reduceDIte]; rfl
        rw [h1, h2]; exact hfg ⟨s, by omega⟩
      · have hnext : finNext t = ⟨0, by omega⟩ := by
          apply Fin.ext; change (t.1 + 1) % m = 0
          rw [show t.1 + 1 = m by omega, Nat.mod_self]
        have h1 : σX_fn (finNext t) = ⟨0, by omega⟩ := by
          rw [hnext]; dsimp only [σX_fn]; simp only [Nat.zero_le, ↓reduceDIte]
        have h2 : σY_fn t = k := by
          dsimp [σY_fn]; simp only [htk, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)
        rw [h1, h2]; exact hkA

private lemma go26_bip_closure_step
    {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {m : ℕ} (hm2 : 2 ≤ m)
    {B : X → Y → Prop} [∀ x y, Decidable (B x y)]
    {x0 : X} {y0 : Y} (hno : ¬B x0 y0)
    (hdeg : m + 1 ≤ (Finset.univ.filter (fun y => B x0 y)).card +
      (Finset.univ.filter (fun x => B x y0)).card)
    (hham : HasBipHamCycle m (fun x y => B x y ∨ (x = x0 ∧ y = y0))) :
    HasBipHamCycle m B := by
  classical
  have hm : 0 < m := by omega
  have hsecond : ∀ (f : Fin m ≃ X) (g : Fin m ≃ Y) (i0 : Fin m),
      IsBipHamCycle (fun x y => B x y ∨ (x = x0 ∧ y = y0)) f g →
      f (finNext i0) = x0 → g i0 = y0 → HasBipHamCycle m B := by
    intro f g i0 hcyc hfx hgy
    let c := finNext i0
    let f' := (go26_rotEquiv hm c).trans f
    let g' := (go26_rotEquiv hm c).trans g
    have hcyc' := go26_isBipHamCycle_rot hm hcyc c
    have hrot0 : go26_rotEquiv hm c ⟨0, hm⟩ = finNext i0 := Fin.ext (by simp [go26_rotEquiv, c, finNext])
    have hrotLast : go26_rotEquiv hm c ⟨m - 1, by omega⟩ = i0 := by
      apply Fin.ext; dsimp [go26_rotEquiv, c, finNext]
      rw [Nat.mod_add_mod, show i0.1 + 1 + (m - 1) = i0.1 + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i0.2]
    have hf'0 : f' ⟨0, hm⟩ = x0 := by change f (go26_rotEquiv hm c ⟨0, hm⟩) = x0; rw [hrot0, hfx]
    have hg'last : g' ⟨m - 1, by omega⟩ = y0 := by
      change g (go26_rotEquiv hm c ⟨m - 1, by omega⟩) = y0; rw [hrotLast, hgy]
    have hf'g' : ∀ j : Fin m, B (f' j) (g' j) := by
      intro j
      rcases (hcyc' j).1 with hB | ⟨hx', hy'⟩
      · exact hB
      · exfalso
        have h1 : go26_rotEquiv hm c j = finNext i0 := f.injective (hx'.trans hfx.symm)
        have h2 : go26_rotEquiv hm c j = i0 := g.injective (hy'.trans hgy.symm)
        have hval : (i0.1 + 1) % m = i0.1 := congrArg Fin.val (h1.symm.trans h2)
        by_cases hlt : i0.1 + 1 < m
        · rw [Nat.mod_eq_of_lt hlt] at hval; omega
        · rw [show i0.1 + 1 = m by omega, Nat.mod_self] at hval; omega
    have hg'f' : ∀ (j : ℕ) (hj : j + 1 < m), B (f' ⟨j + 1, hj⟩) (g' ⟨j, by omega⟩) := by
      intro j hj
      have hnxt : finNext (⟨j, by omega⟩ : Fin m) = ⟨j + 1, hj⟩ := Fin.ext (Nat.mod_eq_of_lt hj)
      have hB' := (hcyc' ⟨j, by omega⟩).2
      rw [hnxt] at hB'
      rcases hB' with hB | ⟨_, hy'⟩
      · exact hB
      · exfalso
        have h2 : go26_rotEquiv hm c ⟨j, by omega⟩ = i0 := g.injective (hy'.trans hgy.symm)
        have h3 : (⟨j, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ :=
          (go26_rotEquiv hm c).injective (h2.trans hrotLast.symm)
        have := congrArg Fin.val h3; dsimp at this; omega
    exact go26_bip_degree_crossover hm2 f' g' hf'g' hg'f'
      (by rw [hf'0, hg'last]; exact hno)
      (by rw [hf'0, hg'last]; exact hdeg)
  obtain ⟨f, g, hcyc⟩ := hham
  by_cases hall : ∀ i : Fin m, B (f i) (g i) ∧ B (f (finNext i)) (g i)
  · exact ⟨f, g, hall⟩
  push Not at hall
  obtain ⟨i0, hi0⟩ := hall
  by_cases h1 : B (f i0) (g i0)
  · obtain ⟨hfx, hgy⟩ := (hcyc i0).2.resolve_left (hi0 h1)
    exact hsecond f g i0 hcyc hfx hgy
  · obtain ⟨hfx, hgy⟩ := (hcyc i0).1.resolve_left h1
    let fR := (go26_revX hm).trans f
    let gR := go26_revY.trans g
    have hcycR := go26_isBipHamCycle_rev hm hcyc
    let j0 := go26_revY i0
    have hfxR : fR (finNext j0) = x0 := by
      change f (go26_revX hm (finNext (go26_revY i0))) = x0
      rw [go26_revX_finNext hm (go26_revY i0), go26_revY_invol i0]
      exact hfx
    have hgyR : gR j0 = y0 := by
      change g (go26_revY (go26_revY i0)) = y0
      rw [go26_revY_invol i0]
      exact hgy
    exact hsecond fR gR j0 hcycR hfxR hgyR

/-- Batch Bondy–Chvátal bipartite closure step: if `B ≤ B'` and every added edge `(x, y)` in
`B' \ B` satisfies `deg_B(x) + deg_B(y) ≥ m + 1`, then `HasBipHamCycle m B' → HasBipHamCycle m B`. -/
private lemma go26_bip_closure_monotone
    {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {m : ℕ} (hm2 : 2 ≤ m)
    {B B' : X → Y → Prop}
    (hle : ∀ x y, B x y → B' x y)
    (hstep : open scoped Classical in ∀ x y, B' x y → ¬B x y →
      m + 1 ≤ (Finset.univ.filter (fun y' => B x y')).card +
              (Finset.univ.filter (fun x' => B x' y)).card)
    (hham : HasBipHamCycle m B') :
    HasBipHamCycle m B := by
  classical
  have hgen : ∀ (n : ℕ) (C : X → Y → Prop),
      (Finset.univ.filter (fun p : X × Y => B' p.1 p.2 ∧ ¬C p.1 p.2)).card = n →
      (∀ x y, C x y → B' x y) →
      (∀ x y, B' x y → ¬C x y →
        m + 1 ≤ (Finset.univ.filter (fun y' => C x y')).card +
                (Finset.univ.filter (fun x' => C x' y)).card) →
      HasBipHamCycle m C := by
    intro n
    induction n with
    | zero =>
      intro C hzero hCB _
      have heq : C = B' := by
        funext x y
        apply propext
        refine ⟨hCB x y, fun hB' => ?_⟩
        by_contra hnot
        have hpos : 0 < (Finset.univ.filter (fun p : X × Y => B' p.1 p.2 ∧ ¬C p.1 p.2)).card :=
          Finset.card_pos.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB', hnot⟩⟩
        omega
      rwa [heq]
    | succ n ih =>
      intro C hcnt hCB hst
      set D := Finset.univ.filter (fun p : X × Y => B' p.1 p.2 ∧ ¬C p.1 p.2)
      obtain ⟨⟨x0, y0⟩, hpD⟩ := Finset.card_pos.mp (by omega : 0 < D.card)
      have hpB' : B' x0 y0 := (Finset.mem_filter.mp hpD).2.1
      have hpNC : ¬C x0 y0 := (Finset.mem_filter.mp hpD).2.2
      let C' : X → Y → Prop := fun x y => C x y ∨ (x = x0 ∧ y = y0)
      have hcnt' : (Finset.univ.filter (fun p : X × Y => B' p.1 p.2 ∧ ¬C' p.1 p.2)).card = n := by
        have heq : Finset.univ.filter (fun p : X × Y => B' p.1 p.2 ∧ ¬C' p.1 p.2) = D.erase (x0, y0) := by
          ext ⟨x, y⟩
          simp only [D, C', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
            ne_eq, Prod.mk.injEq, not_or, not_and]
          tauto
        rw [heq, Finset.card_erase_of_mem hpD, hcnt]; omega
      have hCB' : ∀ x y, C' x y → B' x y := by
        intro x y h
        rcases h with hC | ⟨rfl, rfl⟩
        · exact hCB x y hC
        · exact hpB'
      have hst' : ∀ x y, B' x y → ¬C' x y →
          m + 1 ≤ (Finset.univ.filter (fun y' => C' x y')).card +
                  (Finset.univ.filter (fun x' => C' x' y)).card := by
        intro x y hB' hNC'
        have hNC : ¬C x y := fun h => hNC' (Or.inl h)
        have h1 : (Finset.univ.filter (fun y' => C x y')).card ≤
            (Finset.univ.filter (fun y' => C' x y')).card :=
          Finset.card_le_card (fun y' hy' => Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Or.inl (Finset.mem_filter.mp hy').2⟩)
        have h2 : (Finset.univ.filter (fun x' => C x' y)).card ≤
            (Finset.univ.filter (fun x' => C' x' y)).card :=
          Finset.card_le_card (fun x' hx' => Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Or.inl (Finset.mem_filter.mp hx').2⟩)
        have h0 := hst x y hB' hNC
        omega
      have hham' := ih C' (by convert hcnt') hCB' (by convert hst')
      exact go26_bip_closure_step hm2 hpNC (hst x0 y0 hpB' hpNC) hham'
  exact hgen _ B rfl hle hstep

omit [Fintype α] in
/-- Build a `Nodup`, `IsChain G.Adj` alternating list covering `S' ∪ I'` from a bipartite
Hamiltonian cycle `(f, g)` on `(↥S', ↥I')`, starting at `f 0`. -/
private lemma go26_chain_of_bipHamCycle
    {G : SimpleGraph α} {S' I' : Finset α} (hdisj : Disjoint S' I')
    {m' : ℕ} (hm' : 1 ≤ m')
    {f : Fin m' ≃ ↥S'} {g : Fin m' ≃ ↥I'}
    (hcyc : IsBipHamCycle (fun (x : ↥S') (y : ↥I') => G.Adj x.1 y.1) f g) :
    ∃ Q : List α, ∃ hQne : Q ≠ [],
      Q.Nodup ∧ Q.IsChain G.Adj ∧ Q.head hQne = (f ⟨0, by omega⟩).1 ∧
      ∀ v : α, v ∈ Q ↔ v ∈ S' ∪ I' := by
  let seq : Fin (2 * m') → α := fun i =>
    if _ : i.1 % 2 = 0 then (f ⟨i.1 / 2, by omega⟩).1
    else (g ⟨i.1 / 2, by omega⟩).1
  let Q : List α := List.ofFn seq
  have hQne : Q ≠ [] := by
    intro h0
    have := congrArg List.length h0
    simp only [Q, List.length_ofFn, List.length_nil] at this
    omega
  have hseq_inj : Function.Injective seq := by
    intro i j hij
    by_cases hi : i.1 % 2 = 0 <;> by_cases hj : j.1 % 2 = 0
    · simp only [seq, hi, hj, ↓reduceDIte] at hij
      have hdiv := congrArg Fin.val (f.injective (Subtype.ext hij))
      dsimp at hdiv; apply Fin.ext; omega
    · have hiS : seq i ∈ S' := by simp only [seq, hi, ↓reduceDIte]; exact (f _).2
      have hjI : seq j ∈ I' := by simp only [seq, hj, ↓reduceDIte]; exact (g _).2
      exact (Finset.disjoint_left.mp hdisj hiS (hij ▸ hjI)).elim
    · have hiI : seq i ∈ I' := by simp only [seq, hi, ↓reduceDIte]; exact (g _).2
      have hjS : seq j ∈ S' := by simp only [seq, hj, ↓reduceDIte]; exact (f _).2
      exact (Finset.disjoint_left.mp hdisj hjS (hij ▸ hiI)).elim
    · simp only [seq, hi, hj, ↓reduceDIte] at hij
      have hdiv := congrArg Fin.val (g.injective (Subtype.ext hij))
      dsimp at hdiv; apply Fin.ext; omega
  have hQnd : Q.Nodup := List.nodup_ofFn.mpr hseq_inj
  have hQhead : Q.head hQne = (f ⟨0, by omega⟩).1 := by
    rw [List.head_eq_getElem_zero]
    simp only [Q, List.getElem_ofFn, seq, Nat.zero_mod, ↓reduceDIte, Nat.zero_div]
  have hQch : Q.IsChain G.Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    rw [List.length_ofFn] at hi
    simp only [Q, List.getElem_ofFn]
    by_cases hev : i % 2 = 0
    · have hodd : (i + 1) % 2 ≠ 0 := by omega
      simp only [seq, hev, hodd, ↓reduceDIte]
      have hfin : (⟨(i + 1) / 2, by omega⟩ : Fin m') = ⟨i / 2, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hfin]
      exact (hcyc ⟨i / 2, by omega⟩).1
    · have hev1 : (i + 1) % 2 = 0 := by omega
      simp only [seq, hev, hev1, ↓reduceDIte]
      have h2 := (hcyc ⟨i / 2, by omega⟩).2
      have hnxt : finNext (⟨i / 2, by omega⟩ : Fin m') = ⟨(i + 1) / 2, by omega⟩ := by
        apply Fin.ext; dsimp [finNext]
        have hlt : i / 2 + 1 < m' := by omega
        rw [Nat.mod_eq_of_lt hlt]; omega
      rw [hnxt] at h2
      exact h2.symm
  have hQmem : ∀ v : α, v ∈ Q ↔ v ∈ S' ∪ I' := by
    intro v
    rw [List.mem_ofFn, Finset.mem_union]
    constructor
    · rintro ⟨i, rfl⟩
      by_cases hi : i.1 % 2 = 0
      · left; simp only [seq, hi, ↓reduceDIte]; exact (f _).2
      · right; simp only [seq, hi, ↓reduceDIte]; exact (g _).2
    · rintro (hvS | hvI)
      · let idx := f.symm ⟨v, hvS⟩
        refine ⟨⟨2 * idx.1, by omega⟩, ?_⟩
        simp only [seq, show (2 * idx.1) % 2 = 0 by omega, ↓reduceDIte]
        have hfin : (⟨(2 * idx.1) / 2, by omega⟩ : Fin m') = idx := Fin.ext (by dsimp; omega)
        rw [hfin]; exact congrArg Subtype.val (f.apply_symm_apply ⟨v, hvS⟩)
      · let idx := g.symm ⟨v, hvI⟩
        refine ⟨⟨2 * idx.1 + 1, by omega⟩, ?_⟩
        simp only [seq, show (2 * idx.1 + 1) % 2 ≠ 0 by omega, ↓reduceDIte]
        have hfin : (⟨(2 * idx.1 + 1) / 2, by omega⟩ : Fin m') = idx := Fin.ext (by dsimp; omega)
        rw [hfin]; exact congrArg Subtype.val (g.apply_symm_apply ⟨v, hvI⟩)
  exact ⟨Q, hQne, hQnd, hQch, hQhead, hQmem⟩

/-- Convert a spanning balanced bipartite Hamiltonian cycle on `(S, I)` into `HasHamiltonianPath G`. -/
private lemma go26_hamPath_of_bipHamCycle [Nonempty α]
    {G : SimpleGraph α} {S I : Finset α}
    (hdisj : Disjoint S I) (hcov : S ∪ I = Finset.univ)
    {m : ℕ} (hm1 : 1 ≤ m)
    (hham : HasBipHamCycle m (X := ↥S) (Y := ↥I) (fun x y => G.Adj x.1 y.1)) :
    HasHamiltonianPath G := by
  obtain ⟨f, g, hcyc⟩ := hham
  obtain ⟨Q, _, hQnd, hQch, _, hQmem⟩ := go26_chain_of_bipHamCycle hdisj hm1 hcyc
  exact hasHamiltonianPath_of_chain Q hQnd hQch (fun v => (hQmem v).mpr (hcov.symm ▸ Finset.mem_univ v))

/-- **Prefix-plus-Cycle Stitching Lemma**:
If `P₀` is a `Nodup` `G.Adj`-chain covering `S₀ ∪ I₀` (`S₀ ⊆ S`, `I₀ ⊆ I`), `(S \ S₀, I \ I₀)`
has a bipartite Hamiltonian cycle `C`, and `P₀.getLast` is adjacent to some `y ∈ S \ S₀`, then
rotating `C` to start at `y` and appending it to `P₀` yields `HasHamiltonianPath G`! -/
private lemma go26_hamPath_of_prefix_and_bipHamCycle [Nonempty α]
    {G : SimpleGraph α} {S I S₀ I₀ : Finset α}
    (hdisj : Disjoint S I) (hcov : S ∪ I = Finset.univ)
    (hS₀ : S₀ ⊆ S) (hI₀ : I₀ ⊆ I)
    {P₀ : List α} (hP₀ne : P₀ ≠ []) (hP₀nd : P₀.Nodup) (hP₀ch : P₀.IsChain G.Adj)
    (hP₀mem : ∀ v, v ∈ P₀ ↔ v ∈ S₀ ∪ I₀)
    {m' : ℕ} (hm' : 1 ≤ m')
    (hham : HasBipHamCycle m' (X := ↥(S \ S₀)) (Y := ↥(I \ I₀)) (fun x y => G.Adj x.1 y.1))
    {y : α} (hy : y ∈ S \ S₀) (hadj : G.Adj (P₀.getLast hP₀ne) y) :
    HasHamiltonianPath G := by
  obtain ⟨f, g, hcyc⟩ := hham
  let c : Fin m' := f.symm ⟨y, hy⟩
  have hcyc' := go26_isBipHamCycle_rot (by omega : 0 < m') hcyc c
  have hdisj' : Disjoint (S \ S₀) (I \ I₀) := hdisj.mono Finset.sdiff_subset Finset.sdiff_subset
  obtain ⟨Q, hQne, hQnd, hQch, hQhead, hQmem⟩ := go26_chain_of_bipHamCycle hdisj' hm' hcyc'
  have hQhead_eq : Q.head hQne = y := by
    rw [hQhead]
    change (f (go26_rotEquiv (by omega) c ⟨0, by omega⟩)).1 = y
    have h0 : go26_rotEquiv (by omega) c ⟨0, by omega⟩ = c :=
      Fin.ext (by simp [go26_rotEquiv, Nat.mod_eq_of_lt c.2])
    rw [h0, Equiv.apply_symm_apply]
  have hdisj_PQ : ∀ a ∈ P₀, ∀ b ∈ Q, a ≠ b := by
    intro a ha b hb hab
    subst hab
    rw [hP₀mem, Finset.mem_union] at ha
    rw [hQmem, Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff] at hb
    rcases ha with haS₀ | haI₀ <;> rcases hb with ⟨haS, haNS₀⟩ | ⟨haI, haNI₀⟩
    · exact haNS₀ haS₀
    · exact Finset.disjoint_left.mp hdisj (hS₀ haS₀) haI
    · exact Finset.disjoint_right.mp hdisj (hI₀ haI₀) haS
    · exact haNI₀ haI₀
  have hnd : (P₀ ++ Q).Nodup := List.nodup_append.mpr ⟨hP₀nd, hQnd, hdisj_PQ⟩
  have hch : (P₀ ++ Q).IsChain G.Adj := by
    rw [List.isChain_append]
    refine ⟨hP₀ch, hQch, fun a ha b hb => ?_⟩
    rw [Option.mem_def, List.getLast?_eq_some_getLast hP₀ne] at ha
    rw [Option.mem_def, List.head?_eq_some_head hQne] at hb
    rw [← Option.some.inj ha, ← Option.some.inj hb, hQhead_eq]
    exact hadj
  refine hasHamiltonianPath_of_chain (P₀ ++ Q) hnd hch (fun v => ?_)
  rw [List.mem_append, hP₀mem, hQmem]
  have hvUI : v ∈ S ∪ I := hcov.symm ▸ Finset.mem_univ v
  rcases Finset.mem_union.mp hvUI with hvS | hvI
  · by_cases hv0 : v ∈ S₀
    · exact Or.inl (Finset.mem_union_left _ hv0)
    · exact Or.inr (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hvS, hv0⟩))
  · by_cases hv0 : v ∈ I₀
    · exact Or.inl (Finset.mem_union_right _ hv0)
    · exact Or.inr (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvI, hv0⟩))

omit [Fintype α] [DecidableEq α] in
private lemma go26_sub_degX_eq {G : SimpleGraph α} {S' I' : Finset α} (x : ↥S') :
    open scoped Classical in
    (Finset.univ.filter (fun y : ↥I' => G.Adj x.1 y.1)).card = (I'.filter (G.Adj x.1)).card := by
  classical
  refine Finset.card_bij (fun y _ => y.1)
    (fun y hy => Finset.mem_filter.mpr ⟨y.2, (Finset.mem_filter.mp hy).2⟩)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun u hu => ⟨⟨u, (Finset.mem_filter.mp hu).1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩, rfl⟩)

omit [Fintype α] [DecidableEq α] in
private lemma go26_sub_degY_eq {G : SimpleGraph α} {S' I' : Finset α} (y : ↥I') :
    open scoped Classical in
    (Finset.univ.filter (fun x : ↥S' => G.Adj x.1 y.1)).card = (S'.filter (G.Adj y.1)).card := by
  classical
  refine Finset.card_bij (fun x _ => x.1)
    (fun x hx => Finset.mem_filter.mpr ⟨x.2, (Finset.mem_filter.mp hx).2.symm⟩)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.symm⟩, rfl⟩)

omit [Fintype α] [DecidableEq α] in
private lemma go26_sub_cntX_eq {G : SimpleGraph α} {S' I' : Finset α} (r : ℕ) :
    open scoped Classical in
    (Finset.univ.filter (fun x : ↥S' => (Finset.univ.filter (fun y : ↥I' => G.Adj x.1 y.1)).card ≤ r)).card =
      (S'.filter (fun x => (I'.filter (G.Adj x)).card ≤ r)).card := by
  classical
  refine Finset.card_bij (fun x _ => x.1)
    (fun x hx => by
      have h := (Finset.mem_filter.mp hx).2
      rw [go26_sub_degX_eq] at h
      exact Finset.mem_filter.mpr ⟨x.2, h⟩)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [go26_sub_degX_eq]; exact (Finset.mem_filter.mp hx).2⟩, rfl⟩)

omit [Fintype α] [DecidableEq α] in
private lemma go26_sub_cntY_eq {G : SimpleGraph α} {S' I' : Finset α} (q : ℕ) :
    open scoped Classical in
    (Finset.univ.filter (fun y : ↥I' => (Finset.univ.filter (fun x : ↥S' => G.Adj x.1 y.1)).card ≤ q)).card =
      (I'.filter (fun u => (S'.filter (G.Adj u)).card ≤ q)).card := by
  classical
  refine Finset.card_bij (fun y _ => y.1)
    (fun y hy => by
      have h := (Finset.mem_filter.mp hy).2
      rw [go26_sub_degY_eq] at h
      exact Finset.mem_filter.mpr ⟨y.2, h⟩)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun u hu => ⟨⟨u, (Finset.mem_filter.mp hu).1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [go26_sub_degY_eq]; exact (Finset.mem_filter.mp hu).2⟩, rfl⟩)

omit [Fintype α] in
/-- Clean Finset wrapper for `bipartite_chvatal_hamiltonian` on `(S', I')`. -/
private lemma go26_bipHamCycle_of_finset_chvatal
    {G : SimpleGraph α} {S' I' : Finset α} {m' : ℕ}
    (hm2 : 2 ≤ m') (hSc : S'.card = m') (hIc : I'.card = m')
    (hchv : open scoped Classical in
      ∀ r q : ℕ, r < m' → q < m' → r + q ≤ m' →
        ¬(m' - q ≤ (S'.filter (fun x => (I'.filter (G.Adj x)).card ≤ r)).card ∧
          m' - r ≤ (I'.filter (fun u => (S'.filter (G.Adj u)).card ≤ q)).card)) :
    HasBipHamCycle m' (X := ↥S') (Y := ↥I') (fun x y => G.Adj x.1 y.1) := by
  classical
  refine bipartite_chvatal_hamiltonian hm2 (by rw [Fintype.card_coe, hSc])
    (by rw [Fintype.card_coe, hIc]) (fun (x : ↥S') (y : ↥I') => G.Adj x.1 y.1) ?_
  intro r q hr hq hrq ⟨hX, hY⟩
  rw [go26_sub_cntX_eq] at hX
  rw [go26_sub_cntY_eq] at hY
  exact hchv r q hr hq hrq ⟨hX, hY⟩

omit [Fintype α] in
/-- Simple Dirac-type bipartite corollary: if `δ_S' + δ_I' > m'`, then `(S', I')` has a
bipartite Hamiltonian cycle! -/
private lemma go26_bipHamCycle_of_minDeg_sum
    {G : SimpleGraph α} {S' I' : Finset α} {m' dS dI : ℕ}
    (hm2 : 2 ≤ m') (hSc : S'.card = m') (hIc : I'.card = m')
    (hdS : open scoped Classical in ∀ x ∈ S', dS ≤ (I'.filter (G.Adj x)).card)
    (hdI : open scoped Classical in ∀ u ∈ I', dI ≤ (S'.filter (G.Adj u)).card)
    (hsum : m' < dS + dI) :
    HasBipHamCycle m' (X := ↥S') (Y := ↥I') (fun x y => G.Adj x.1 y.1) := by
  classical
  refine go26_bipHamCycle_of_finset_chvatal hm2 hSc hIc (fun r q hr hq hrq ⟨hX, hY⟩ => ?_)
  obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < (S'.filter (fun x => (I'.filter (G.Adj x)).card ≤ r)).card)
  obtain ⟨u0, hu0⟩ := Finset.card_pos.mp (by omega : 0 < (I'.filter (fun u => (S'.filter (G.Adj u)).card ≤ q)).card)
  have h1 := hdS x0 (Finset.mem_filter.mp hx0).1
  have h2 := (Finset.mem_filter.mp hx0).2
  have h3 := hdI u0 (Finset.mem_filter.mp hu0).1
  have h4 := (Finset.mem_filter.mp hu0).2
  omega

omit [Fintype α] in
private lemma go26_card_filter_sdiff_ge {G : SimpleGraph α} (A B : Finset α) (x : α) :
    open scoped Classical in
    (A.filter (G.Adj x)).card - B.card ≤ ((A \ B).filter (G.Adj x)).card := by
  classical
  have hsub : A.filter (G.Adj x) ⊆ (A \ B).filter (G.Adj x) ∪ B := by
    intro u hu
    have huA := (Finset.mem_filter.mp hu).1
    have hxu := (Finset.mem_filter.mp hu).2
    by_cases huB : u ∈ B
    · exact Finset.mem_union_right _ huB
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨huA, huB⟩, hxu⟩)
  have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

omit [Fintype α] in
private lemma go26_card_filter_sdiff_eq_of_not_adj {G : SimpleGraph α} (A B : Finset α) (x : α)
    (hno : ∀ b ∈ B, ¬G.Adj x b) :
    open scoped Classical in
    ((A \ B).filter (G.Adj x)).card = (A.filter (G.Adj x)).card := by
  classical
  congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_sdiff]
  exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, fun huB => hno u huB h2⟩, h2⟩⟩

omit [Fintype α] in
private lemma go26_mem_six_iff {a b c d e f : α} (v : α) :
    v ∈ ([a, b, c, d, e, f] : List α) ↔ v ∈ ({a, c, e} : Finset α) ∪ {b, d, f} := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_union,
    Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp,
    fun h => by rcases h with (rfl | rfl | rfl) | (rfl | rfl | rfl) <;> simp⟩

omit [Fintype α] [DecidableEq α] in
private lemma go26_nodup_six_bipartite {S I : Finset α} (hdisj : Disjoint S I)
    {x₁ x₂ x₃ u₁ u₂ u₃ : α}
    (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S) (hx₃ : x₃ ∈ S)
    (hu₁ : u₁ ∈ I) (hu₂ : u₂ ∈ I) (hu₃ : u₃ ∈ I)
    (hx12 : x₁ ≠ x₂) (hx13 : x₁ ≠ x₃) (hx23 : x₂ ≠ x₃)
    (hu12 : u₁ ≠ u₂) (hu13 : u₁ ≠ u₃) (hu23 : u₂ ≠ u₃) :
    ([x₁, u₁, x₂, u₂, x₃, u₃] : List α).Nodup := by
  have hSI : ∀ a ∈ S, ∀ b ∈ I, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hdisj ha (h ▸ hb)
  have h1 := hSI x₁ hx₁ u₁ hu₁; have h2 := hSI x₁ hx₁ u₂ hu₂; have h3 := hSI x₁ hx₁ u₃ hu₃
  have h4 := (hSI x₂ hx₂ u₁ hu₁).symm; have h5 := (hSI x₃ hx₃ u₁ hu₁).symm
  have h6 := hSI x₂ hx₂ u₂ hu₂; have h7 := hSI x₂ hx₂ u₃ hu₃
  have h8 := (hSI x₃ hx₃ u₂ hu₂).symm; have h9 := hSI x₃ hx₃ u₃ hu₃
  rw [List.nodup_cons, List.nodup_cons, List.nodup_cons, List.nodup_cons, List.nodup_cons]
  simp [h1, hx12, h2, hx13, h3, h4, hu12, h5, hu13, h6, hx23, h7, h8, hu23, h9]

/-! ### Section 2: Balanced-Partition Regimes (`k ≥ 5` and `k = 4, m = 7`) -/

private lemma go26_k_le_3_traceable [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hk3 : vertexConnectivity G ≤ 3) : HasHamiltonianPath G := by
  by_cases hk1 : vertexConnectivity G ≤ 1
  · exact largestInducedTreeSize_le_three_traceable G hconn (by omega)
  · by_cases hk2 : vertexConnectivity G ≤ 2
    · by_cases hclaw : IsClawFree G
      · exact clawFree_p5Free_hasHamiltonianPath G (by omega) hclaw (isP5Free_of_tree_le_four (by omega))
      · unfold IsClawFree at hclaw
        push Not at hclaw
        obtain ⟨c, x, y, z, hxy, hxz, hyz, hcx, hcy, hcz, hnxy, hnxz, hnyz⟩ := hclaw
        exact inducedClaw_traceable G (by omega) (by omega)
          ⟨c, x, y, z, hxy, hxz, hyz, hcx, hcy, hcz, hnxy, hnxz, hnyz⟩
    · exact largestInducedTreeSize_le_five_traceable G (by omega) (by omega)

/-- Regime 2b helper (`k ≥ 5, m = 2k - 2`, two disjoint deg-2 vertices in `S`). -/
private lemma go26_ge5_regime2b [Nontrivial α]
    {G : SimpleGraph α} {S I : Finset α} {k : ℕ}
    (hdisj : Disjoint S I) (hcov : S ∪ I = Finset.univ)
    (hSc : S.card = 2 * k - 2) (hIc : I.card = 2 * k - 2) (hk5 : 5 ≤ k)
    (hdegI : open scoped Classical in ∀ u ∈ I, k ≤ (S.filter (G.Adj u)).card)
    {x₁ x₂ : α} (hx₁S : x₁ ∈ S) (hx₂S : x₂ ∈ S) (hx12 : x₁ ≠ x₂)
    (hx₁d : open scoped Classical in (I.filter (G.Adj x₁)).card = 2)
    (hx₂d : open scoped Classical in (I.filter (G.Adj x₂)).card = 2)
    (hS'_full : open scoped Classical in ∀ y ∈ S \ {x₁, x₂}, (I.filter (G.Adj y)).card = k + 1)
    (hdisj12 : open scoped Classical in Disjoint (I.filter (G.Adj x₁)) (I.filter (G.Adj x₂))) :
    HasHamiltonianPath G := by
  classical
  set S' := S \ {x₁, x₂}
  have hS₀2 : ({x₁, x₂} : Finset α) ⊆ S := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hS'c : S'.card = 2 * k - 4 := by
    rw [Finset.card_sdiff_of_subset hS₀2, Finset.card_pair hx12, hSc]; omega
  obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp (by omega : 0 < (I.filter (G.Adj x₁)).card)
  have hu₁I : u₁ ∈ I := (Finset.mem_filter.mp hu₁).1
  have hx₁u₁ : G.Adj x₁ u₁ := (Finset.mem_filter.mp hu₁).2
  have hnu₁x₂ : ¬G.Adj u₁ x₂ := fun h =>
    Finset.disjoint_left.mp hdisj12 hu₁ (Finset.mem_filter.mpr ⟨hu₁I, h.symm⟩)
  obtain ⟨u₂, hu₂, u₃, hu₃, hu23⟩ := Finset.one_lt_card.mp (by omega : 1 < (I.filter (G.Adj x₂)).card)
  have hu₂I : u₂ ∈ I := (Finset.mem_filter.mp hu₂).1
  have hx₂u₂ : G.Adj x₂ u₂ := (Finset.mem_filter.mp hu₂).2
  have hu₃I : u₃ ∈ I := (Finset.mem_filter.mp hu₃).1
  have hx₂u₃ : G.Adj x₂ u₃ := (Finset.mem_filter.mp hu₃).2
  have hu12 : u₁ ≠ u₂ := fun h => Finset.disjoint_left.mp hdisj12 hu₁ (h ▸ hu₂)
  have hu13 : u₁ ≠ u₃ := fun h => Finset.disjoint_left.mp hdisj12 hu₁ (h ▸ hu₃)
  have hnu₂x₁ : ¬G.Adj u₂ x₁ := fun h =>
    Finset.disjoint_right.mp hdisj12 hu₂ (Finset.mem_filter.mpr ⟨hu₂I, h.symm⟩)
  have hnu₃x₁ : ¬G.Adj u₃ x₁ := fun h =>
    Finset.disjoint_right.mp hdisj12 hu₃ (Finset.mem_filter.mpr ⟨hu₃I, h.symm⟩)
  have hx₂_nb_eq : I.filter (G.Adj x₂) = {u₂, u₃} := by
    refine (Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair hu23, hx₂d])).symm
    intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> assumption
  have hdeg_u1 : k - 1 ≤ (S'.filter (G.Adj u₁)).card := by
    have h1 : S' = (S \ {x₂}) \ {x₁} := by
      ext z; simp only [S', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [h1]
    have h2 := go26_card_filter_sdiff_ge (G := G) (S \ {x₂}) {x₁} u₁
    rw [Finset.card_singleton, go26_card_filter_sdiff_eq_of_not_adj S {x₂} u₁
      (fun b hb h => hnu₁x₂ (Finset.mem_singleton.mp hb ▸ h))] at h2
    have := hdegI u₁ hu₁I; omega
  have hdeg_u2 : k - 1 ≤ (S'.filter (G.Adj u₂)).card := by
    have h1 : S' = (S \ {x₁}) \ {x₂} := by
      ext z; simp only [S', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [h1]
    have h2 := go26_card_filter_sdiff_ge (G := G) (S \ {x₁}) {x₂} u₂
    rw [Finset.card_singleton, go26_card_filter_sdiff_eq_of_not_adj S {x₁} u₂
      (fun b hb h => hnu₂x₁ (Finset.mem_singleton.mp hb ▸ h))] at h2
    have := hdegI u₂ hu₂I; omega
  have hy1_pos : 0 < ((S'.filter (G.Adj u₁)) ∩ (S'.filter (G.Adj u₂))).card := by
    have hunion : ((S'.filter (G.Adj u₁)) ∪ (S'.filter (G.Adj u₂))).card ≤ S'.card :=
      Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    have hiu := Finset.card_union_add_card_inter (S'.filter (G.Adj u₁)) (S'.filter (G.Adj u₂))
    omega
  obtain ⟨y₁, hy₁⟩ := Finset.card_pos.mp hy1_pos
  have hy₁S' : y₁ ∈ S' := (Finset.mem_filter.mp (Finset.mem_inter.mp hy₁).1).1
  have hy₁S : y₁ ∈ S := (Finset.mem_sdiff.mp hy₁S').1
  have hy₁ne1 : y₁ ≠ x₁ := fun h => (Finset.mem_sdiff.mp hy₁S').2 (by simp [h])
  have hy₁ne2 : y₁ ≠ x₂ := fun h => (Finset.mem_sdiff.mp hy₁S').2 (by simp [h])
  have hu₁y₁ : G.Adj u₁ y₁ := (Finset.mem_filter.mp (Finset.mem_inter.mp hy₁).1).2
  have hu₂y₁ : G.Adj u₂ y₁ := (Finset.mem_filter.mp (Finset.mem_inter.mp hy₁).2).2
  set S₀ : Finset α := {x₁, y₁, x₂}
  set I₀ : Finset α := {u₁, u₂, u₃}
  set S'' := S \ S₀
  set I'' := I \ I₀
  have hS₀sub : S₀ ⊆ S := by
    intro x hx; simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hI₀sub : I₀ ⊆ I := by
    intro u hu; simp only [I₀, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> assumption
  have hS₀c : S₀.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hy₁ne1.symm, hx12]), Finset.card_pair hy₁ne2]
  have hI₀c : I₀.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hu12, hu13]), Finset.card_pair hu23]
  have hS''c : S''.card = 2 * k - 5 := by
    rw [Finset.card_sdiff_of_subset hS₀sub, hS₀c, hSc]; omega
  have hI''c : I''.card = 2 * k - 5 := by
    rw [Finset.card_sdiff_of_subset hI₀sub, hI₀c, hIc]; omega
  have hham'' : HasBipHamCycle (2 * k - 5) (X := ↥S'') (Y := ↥I'') (fun x y => G.Adj x.1 y.1) := by
    refine go26_bipHamCycle_of_minDeg_sum (dS := k - 2) (dI := k - 2) (by omega) hS''c hI''c ?_ ?_ (by omega)
    · intro y hy
      have hyS' : y ∈ S' := by
        have h1 := Finset.mem_sdiff.mp hy
        refine Finset.mem_sdiff.mpr ⟨h1.1, fun h => h1.2 ?_⟩
        simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at h ⊢
        rcases h with rfl | rfl <;> simp
      have h1 := go26_card_filter_sdiff_ge (G := G) I I₀ y
      rw [hS'_full y hyS', hI₀c] at h1
      change k + 1 - 3 ≤ (I''.filter (G.Adj y)).card at h1; omega
    · intro u hu
      have huI : u ∈ I := (Finset.mem_sdiff.mp hu).1
      have huN : u ∉ I₀ := (Finset.mem_sdiff.mp hu).2
      have hnx₂ : ¬G.Adj u x₂ := fun h => by
        have hm : u ∈ ({u₂, u₃} : Finset α) := hx₂_nb_eq ▸ Finset.mem_filter.mpr ⟨huI, h.symm⟩
        apply huN; simp only [I₀, Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with rfl | rfl <;> simp
      have hS''_eq : S'' = (S \ {x₂}) \ {x₁, y₁} := by
        ext z; simp only [S'', S₀, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hzS, hnot⟩; exact ⟨⟨hzS, fun h => hnot (Or.inr (Or.inr h))⟩, fun h => hnot (Or.elim h Or.inl (fun h2 => Or.inr (Or.inl h2)))⟩
        · rintro ⟨⟨hzS, h2⟩, h1⟩; refine ⟨hzS, ?_⟩; rintro (rfl | rfl | rfl)
          · exact h1 (Or.inl rfl)
          · exact h1 (Or.inr rfl)
          · exact h2 rfl
      have h2 := go26_card_filter_sdiff_ge (G := G) (S \ {x₂}) {x₁, y₁} u
      rw [Finset.card_pair hy₁ne1.symm, go26_card_filter_sdiff_eq_of_not_adj S {x₂} u
        (fun b hb h => hnx₂ (Finset.mem_singleton.mp hb ▸ h)), ← hS''_eq] at h2
      have := hdegI u huI; omega
  have hu₃S''_pos : 0 < (S''.filter (G.Adj u₃)).card := by
    have hS''_eq : S'' = (S \ {x₁}) \ {x₂, y₁} := by
      ext z; simp only [S'', S₀, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hzS, hnot⟩; exact ⟨⟨hzS, fun h => hnot (Or.inl h)⟩, fun h => hnot (Or.elim h (fun h2 => Or.inr (Or.inr h2)) (fun h2 => Or.inr (Or.inl h2)))⟩
      · rintro ⟨⟨hzS, h1⟩, h2⟩; refine ⟨hzS, ?_⟩; rintro (rfl | rfl | rfl)
        · exact h1 rfl
        · exact h2 (Or.inr rfl)
        · exact h2 (Or.inl rfl)
    have h2 := go26_card_filter_sdiff_ge (G := G) (S \ {x₁}) {x₂, y₁} u₃
    rw [Finset.card_pair hy₁ne2.symm, go26_card_filter_sdiff_eq_of_not_adj S {x₁} u₃
      (fun b hb h => hnu₃x₁ (Finset.mem_singleton.mp hb ▸ h)), ← hS''_eq] at h2
    have := hdegI u₃ hu₃I; omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hu₃S''_pos
  have hP₀nd : ([x₁, u₁, y₁, u₂, x₂, u₃] : List α).Nodup :=
    go26_nodup_six_bipartite hdisj hx₁S hy₁S hx₂S hu₁I hu₂I hu₃I hy₁ne1.symm hx12 hy₁ne2 hu12 hu13 hu23
  have hP₀ch : ([x₁, u₁, y₁, u₂, x₂, u₃] : List α).IsChain G.Adj := by
    simp [hx₁u₁, hu₁y₁, hu₂y₁.symm, hx₂u₂.symm, hx₂u₃]
  exact go26_hamPath_of_prefix_and_bipHamCycle hdisj hcov hS₀sub hI₀sub
    (P₀ := [x₁, u₁, y₁, u₂, x₂, u₃]) (List.cons_ne_nil _ _) hP₀nd hP₀ch
    go26_mem_six_iff (by omega) hham'' (Finset.mem_filter.mp hy).1
    (by simpa using (Finset.mem_filter.mp hy).2)

/-- **Regime 1 & Regime 2 (`k ≥ 5`, `k + 3 ≤ m ≤ 2k - 2`)**:
Handles ALL `k ≥ 5` and `|S| = |I| = m ∈ [k + 3, 2k - 2]` simultaneously! -/
private lemma go26_balanced_indep_ge5 [Nontrivial α]
    {G : SimpleGraph α} {S I : Finset α} {k m : ℕ}
    (hdisj : Disjoint S I) (hcov : S ∪ I = Finset.univ)
    (hSc : S.card = m) (hIc : I.card = m)
    (hk5 : 5 ≤ k) (hmlo : k + 3 ≤ m) (hmhi : m ≤ 2 * k - 2)
    (hdegI : open scoped Classical in ∀ u ∈ I, k ≤ (S.filter (G.Adj u)).card)
    (hdegS_ub : open scoped Classical in ∀ x ∈ S, (I.filter (G.Adj x)).card ≤ k + 1)
    (hdegS_lb : open scoped Classical in ∀ x ∈ S, 1 ≤ (I.filter (G.Adj x)).card)
    (hdef : open scoped Classical in ∑ x ∈ S, (k + 1 - (I.filter (G.Adj x)).card) ≤ m) :
    HasHamiltonianPath G := by
  classical
  -- Step A: Handle `∃ x₀ ∈ S, deg_I(x₀) = 1` (unified for all `m ≤ 2k - 2`)!
  by_cases hex1 : ∃ x₀ ∈ S, (I.filter (G.Adj x₀)).card = 1
  · obtain ⟨x₀, hx₀S, hx₀deg1⟩ := hex1
    obtain ⟨u₀, hu₀eq⟩ := Finset.card_eq_one.mp hx₀deg1
    have hu₀_mem : u₀ ∈ I.filter (G.Adj x₀) := hu₀eq.symm ▸ Finset.mem_singleton_self u₀
    have hu₀I : u₀ ∈ I := (Finset.mem_filter.mp hu₀_mem).1
    have hx₀u₀ : G.Adj x₀ u₀ := (Finset.mem_filter.mp hu₀_mem).2
    have hx₀_only : ∀ u ∈ I, G.Adj x₀ u → u = u₀ := fun u hu h =>
      Finset.mem_singleton.mp (hu₀eq ▸ Finset.mem_filter.mpr ⟨hu, h⟩)
    set S' := S \ {x₀}
    set I' := I \ {u₀}
    have hS'c : S'.card = m - 1 := by
      dsimp only [S']; rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hx₀S, hSc]
    have hI'c : I'.card = m - 1 := by
      dsimp only [I']; rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hu₀I, hIc]
    have hdegI' : ∀ u ∈ I', k ≤ (S'.filter (G.Adj u)).card := by
      intro u hu
      have huI : u ∈ I := (Finset.mem_sdiff.mp hu).1
      have hune : u ≠ u₀ := fun h => (Finset.mem_sdiff.mp hu).2 (by simp [h])
      dsimp only [S']
      rw [go26_card_filter_sdiff_eq_of_not_adj S {x₀} u (fun b hb hadj => by
        rw [Finset.mem_singleton.mp hb] at hadj
        exact hune (hx₀_only u huI hadj.symm))]
      exact hdegI u huI
    have hdef' : ∑ x ∈ S', (k + 1 - (I.filter (G.Adj x)).card) ≤ m - k := by
      have hsplit : ∑ x ∈ S, (k + 1 - (I.filter (G.Adj x)).card) =
          (k + 1 - (I.filter (G.Adj x₀)).card) + ∑ x ∈ S.erase x₀, (k + 1 - (I.filter (G.Adj x)).card) :=
        (Finset.add_sum_erase S _ hx₀S).symm
      dsimp only [S']; rw [Finset.sdiff_singleton_eq_erase]
      omega
    have hham' : HasBipHamCycle (m - 1) (X := ↥S') (Y := ↥I') (fun x y => G.Adj x.1 y.1) := by
      refine go26_bipHamCycle_of_finset_chvatal (by omega) hS'c hI'c (fun r' q' hr' hq' hrq' ⟨hX, hY⟩ => ?_)
      obtain ⟨u1, hu1⟩ := Finset.card_pos.mp (by omega : 0 < (I'.filter (fun u => (S'.filter (G.Adj u)).card ≤ q')).card)
      have hq'_ge : k ≤ q' := le_trans (hdegI' u1 (Finset.mem_filter.mp hu1).1) (Finset.mem_filter.mp hu1).2
      set t' := m - 1 - q'
      set RS' := S'.filter (fun x => (I'.filter (G.Adj x)).card ≤ r')
      have hlb : t' * (k - t') ≤ m - k := by
        calc t' * (k - t') ≤ RS'.card * (k - t') := Nat.mul_le_mul_right _ hX
          _ = ∑ _x ∈ RS', (k - t') := by simp
          _ ≤ ∑ x ∈ RS', (k + 1 - (I.filter (G.Adj x)).card) :=
              Finset.sum_le_sum (fun x hx => by
                have h1 : (I'.filter (G.Adj x)).card ≤ r' := (Finset.mem_filter.mp hx).2
                have h2 := go26_card_filter_sdiff_ge (G := G) I {u₀} x
                rw [Finset.card_singleton] at h2
                change (I.filter (G.Adj x)).card - 1 ≤ (I'.filter (G.Adj x)).card at h2
                omega)
          _ ≤ ∑ x ∈ S', (k + 1 - (I.filter (G.Adj x)).card) :=
              Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          _ ≤ m - k := hdef'
      have ht'1 : 1 ≤ t' := by omega
      have ht'hi : t' ≤ m - 1 - k := by omega
      have hmk : k ≤ m := by omega
      have hkt' : t' ≤ k := by omega
      have hm1k : k + 1 ≤ m := by omega
      have h2k2 : 2 ≤ 2 * k := by omega
      zify [hkt', hmk, show 1 ≤ m by omega, show k ≤ m - 1 by omega, h2k2] at hlb ht'1 ht'hi hmhi
      nlinarith
    have hu₀S'_pos : 0 < (S'.filter (G.Adj u₀)).card := by
      have h1 := go26_card_filter_sdiff_ge (G := G) S {x₀} u₀
      have h2 := hdegI u₀ hu₀I
      rw [Finset.card_singleton] at h1
      change (S.filter (G.Adj u₀)).card - 1 ≤ (S'.filter (G.Adj u₀)).card at h1
      omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hu₀S'_pos
    exact go26_hamPath_of_prefix_and_bipHamCycle hdisj hcov
      (Finset.singleton_subset_iff.mpr hx₀S) (Finset.singleton_subset_iff.mpr hu₀I)
      (P₀ := [x₀, u₀]) (List.cons_ne_nil _ _) (by simp [hx₀u₀.ne]) (by simp [hx₀u₀])
      (fun v => by simp) (by omega) hham' (Finset.mem_filter.mp hy).1
      (by simpa using (Finset.mem_filter.mp hy).2)
  -- Step B: Every `x ∈ S` has `2 ≤ deg_I(x)`!
  push Not at hex1
  have hdegS_ge2 : ∀ x ∈ S, 2 ≤ (I.filter (G.Adj x)).card := by
    intro x hx; have := hdegS_lb x hx; have := hex1 x hx; omega
  by_cases hchv_ok : ∀ r q : ℕ, r < m → q < m → r + q ≤ m →
      ¬(m - q ≤ (S.filter (fun x => (I.filter (G.Adj x)).card ≤ r)).card ∧
        m - r ≤ (I.filter (fun u => (S.filter (G.Adj u)).card ≤ q)).card)
  · exact go26_hamPath_of_bipHamCycle hdisj hcov (by omega)
      (go26_bipHamCycle_of_finset_chvatal (by omega) hSc hIc hchv_ok)
  push Not at hchv_ok
  obtain ⟨r, q, hr, hq, hrq, hX, hY⟩ := hchv_ok
  obtain ⟨u1, hu1⟩ := Finset.card_pos.mp (by omega : 0 < (I.filter (fun u => (S.filter (G.Adj u)).card ≤ q)).card)
  have hq_ge : k ≤ q := le_trans (hdegI u1 (Finset.mem_filter.mp hu1).1) (Finset.mem_filter.mp hu1).2
  set t := m - q
  set RS := S.filter (fun x => (I.filter (G.Adj x)).card ≤ r)
  have ht_ge2 : 2 ≤ t := by
    by_contra hlt
    have ht1 : t = 1 := by omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < RS.card)
    have := hdegS_ge2 x (Finset.mem_filter.mp hx).1
    have := (Finset.mem_filter.mp hx).2
    omega
  have hlb : t * (k + 1 - t) ≤ m := by
    calc t * (k + 1 - t) ≤ RS.card * (k + 1 - t) := Nat.mul_le_mul_right _ hX
      _ = ∑ _x ∈ RS, (k + 1 - t) := by simp
      _ ≤ ∑ x ∈ RS, (k + 1 - (I.filter (G.Adj x)).card) :=
          Finset.sum_le_sum (fun x hx => by have := (Finset.mem_filter.mp hx).2; omega)
      _ ≤ ∑ x ∈ S, (k + 1 - (I.filter (G.Adj x)).card) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ m := hdef
  have htk1 : t ≤ k + 1 := by omega
  have ht_eq2 : t = 2 ∧ m = 2 * k - 2 := by
    have ht_le_mk : t ≤ m - k := by omega
    by_cases ht2 : t = 2
    · refine ⟨ht2, ?_⟩; rw [ht2] at hlb; omega
    · exfalso
      have ht3 : 3 ≤ t := by omega
      have hmk : k ≤ m := by omega
      have h2k2 : 2 ≤ 2 * k := by omega
      zify [htk1, hmk, h2k2] at hlb ht3 ht_le_mk hmhi
      nlinarith
  obtain ⟨ht2, hmeq⟩ := ht_eq2
  obtain ⟨x₁, hx₁RS, x₂, hx₂RS, hx12⟩ := Finset.one_lt_card.mp (by omega : 1 < RS.card)
  have hx₁S : x₁ ∈ S := (Finset.mem_filter.mp hx₁RS).1
  have hx₂S : x₂ ∈ S := (Finset.mem_filter.mp hx₂RS).1
  have hx₁d : (I.filter (G.Adj x₁)).card = 2 := by
    have := hdegS_ge2 x₁ hx₁S; have := (Finset.mem_filter.mp hx₁RS).2; omega
  have hx₂d : (I.filter (G.Adj x₂)).card = 2 := by
    have := hdegS_ge2 x₂ hx₂S; have := (Finset.mem_filter.mp hx₂RS).2; omega
  set S' := S \ {x₁, x₂}
  have hS₀2 : ({x₁, x₂} : Finset α) ⊆ S := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hS'c : S'.card = 2 * k - 4 := by
    rw [Finset.card_sdiff_of_subset hS₀2, Finset.card_pair hx12, hSc]; omega
  have hS'_full : ∀ y ∈ S', (I.filter (G.Adj y)).card = k + 1 := by
    have hsplit : ∑ x ∈ S, (k + 1 - (I.filter (G.Adj x)).card) =
        (∑ x ∈ ({x₁, x₂} : Finset α), (k + 1 - (I.filter (G.Adj x)).card)) +
        ∑ y ∈ S', (k + 1 - (I.filter (G.Adj y)).card) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hS₀2]
    rw [Finset.sum_pair hx12, hx₁d, hx₂d] at hsplit
    have hsum0 : ∑ y ∈ S', (k + 1 - (I.filter (G.Adj y)).card) = 0 := by omega
    intro y hy
    have hy0 : k + 1 - (I.filter (G.Adj y)).card = 0 := (Finset.sum_eq_zero_iff.mp hsum0) y hy
    have hub := hdegS_ub y (Finset.mem_sdiff.mp hy).1
    omega
  by_cases hinter : ((I.filter (G.Adj x₁)) ∩ (I.filter (G.Adj x₂))).Nonempty
  · -- Regime 2a: prefix `P₀ = [x₁, u₁, x₂, u₂]`.
    obtain ⟨u₁, hu₁⟩ := hinter
    have hu₁1 := Finset.mem_filter.mp (Finset.mem_inter.mp hu₁).1
    have hu₁2 := Finset.mem_filter.mp (Finset.mem_inter.mp hu₁).2
    have hu₁I : u₁ ∈ I := hu₁1.1
    have hx₁u₁ : G.Adj x₁ u₁ := hu₁1.2
    have hx₂u₁ : G.Adj x₂ u₁ := hu₁2.2
    obtain ⟨u₂, hu₂⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem (Finset.mem_inter.mp hu₁).2, hx₂d]; omega :
      0 < ((I.filter (G.Adj x₂)).erase u₁).card)
    have hu21 : u₂ ≠ u₁ := Finset.ne_of_mem_erase hu₂
    have hu₂I : u₂ ∈ I := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu₂)).1
    have hx₂u₂ : G.Adj x₂ u₂ := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu₂)).2
    have hx₂_nb_eq : I.filter (G.Adj x₂) = {u₁, u₂} := by
      refine (Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair hu21.symm, hx₂d])).symm
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact (Finset.mem_inter.mp hu₁).2
      · exact Finset.mem_of_mem_erase hu₂
    set I'' := I \ {u₁, u₂}
    have hI''sub : ({u₁, u₂} : Finset α) ⊆ I := by
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> assumption
    have hI''c : I''.card = 2 * k - 4 := by
      rw [Finset.card_sdiff_of_subset hI''sub, Finset.card_pair hu21.symm, hIc]; omega
    have hham'' : HasBipHamCycle (2 * k - 4) (X := ↥S') (Y := ↥I'') (fun x y => G.Adj x.1 y.1) := by
      refine go26_bipHamCycle_of_minDeg_sum (dS := k - 1) (dI := k - 1) (by omega) hS'c hI''c ?_ ?_ (by omega)
      · intro y hy
        have h1 := go26_card_filter_sdiff_ge (G := G) I {u₁, u₂} y
        rw [hS'_full y hy, Finset.card_pair hu21.symm] at h1
        change k + 1 - 2 ≤ (I''.filter (G.Adj y)).card at h1; omega
      · intro u hu
        have huI : u ∈ I := (Finset.mem_sdiff.mp hu).1
        have huN : u ∉ ({u₁, u₂} : Finset α) := (Finset.mem_sdiff.mp hu).2
        have hnx₂ : ¬G.Adj u x₂ := fun h => huN (hx₂_nb_eq ▸ Finset.mem_filter.mpr ⟨huI, h.symm⟩)
        have h1 : S' = (S \ {x₂}) \ {x₁} := by
          ext z; simp only [S', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]; tauto
        have h2 := go26_card_filter_sdiff_ge (G := G) (S \ {x₂}) {x₁} u
        rw [Finset.card_singleton, go26_card_filter_sdiff_eq_of_not_adj S {x₂} u
          (fun b hb h => hnx₂ (Finset.mem_singleton.mp hb ▸ h)), ← h1] at h2
        have := hdegI u huI; omega
    have hu₂S'_pos : 0 < (S'.filter (G.Adj u₂)).card := by
      have h1 := go26_card_filter_sdiff_ge (G := G) S {x₁, x₂} u₂
      rw [Finset.card_pair hx12] at h1
      change (S.filter (G.Adj u₂)).card - 2 ≤ (S'.filter (G.Adj u₂)).card at h1
      have := hdegI u₂ hu₂I; omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hu₂S'_pos
    have hP₀nd : ([x₁, u₁, x₂, u₂] : List α).Nodup := by
      have hne1 : x₁ ≠ u₁ := fun h => Finset.disjoint_left.mp hdisj hx₁S (h ▸ hu₁I)
      have hne2 : x₁ ≠ u₂ := fun h => Finset.disjoint_left.mp hdisj hx₁S (h ▸ hu₂I)
      have hne3 : x₂ ≠ u₁ := fun h => Finset.disjoint_left.mp hdisj hx₂S (h ▸ hu₁I)
      have hne4 : x₂ ≠ u₂ := fun h => Finset.disjoint_left.mp hdisj hx₂S (h ▸ hu₂I)
      simp [hne1, hx12, hne2, hne3.symm, hu21.symm, hne4]
    have hP₀ch : ([x₁, u₁, x₂, u₂] : List α).IsChain G.Adj := by
      simp [hx₁u₁, hx₂u₁.symm, hx₂u₂]
    exact go26_hamPath_of_prefix_and_bipHamCycle hdisj hcov hS₀2 hI''sub
      (P₀ := [x₁, u₁, x₂, u₂]) (List.cons_ne_nil _ _) hP₀nd hP₀ch
      (fun v => by simp; tauto) (by omega) hham'' (Finset.mem_filter.mp hy).1
      (by simpa using (Finset.mem_filter.mp hy).2)
  · exact go26_ge5_regime2b hdisj hcov (hmeq ▸ hSc) (hmeq ▸ hIc) hk5 hdegI hx₁S hx₂S hx12 hx₁d hx₂d
      hS'_full (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hinter))

/-- Regime 3 Case 1 (`k = 4, m = 7`, some `x₀ ∈ S` has `deg_I(x₀) = 1`). -/
private lemma go26_k4_m7_case1 [Nontrivial α]
    {G : SimpleGraph α} {S I : Finset α}
    (hdisj : Disjoint S I) (hcov : S ∪ I = Finset.univ)
    (hSc : S.card = 7) (hIc : I.card = 7)
    (hdegI : open scoped Classical in ∀ u ∈ I, 4 ≤ (S.filter (G.Adj u)).card)
    (hdegS_ub : open scoped Classical in ∀ x ∈ S, (I.filter (G.Adj x)).card ≤ 5)
    (hdef : open scoped Classical in ∑ x ∈ S, (5 - (I.filter (G.Adj x)).card) ≤ 7)
    {x₀ : α} (hx₀S : x₀ ∈ S) (hx₀d1 : open scoped Classical in (I.filter (G.Adj x₀)).card = 1) :
    HasHamiltonianPath G := by
  classical
  have hSI_ne : ∀ a ∈ S, ∀ b ∈ I, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hdisj ha (h ▸ hb)
  obtain ⟨u₀, hu₀eq⟩ := Finset.card_eq_one.mp hx₀d1
  have hu₀m : u₀ ∈ I.filter (G.Adj x₀) := hu₀eq.symm ▸ Finset.mem_singleton_self u₀
  have hu₀I : u₀ ∈ I := (Finset.mem_filter.mp hu₀m).1
  have hx₀u₀ : G.Adj x₀ u₀ := (Finset.mem_filter.mp hu₀m).2
  have hx₀_only : ∀ u ∈ I, G.Adj x₀ u → u = u₀ := fun u hu h =>
    Finset.mem_singleton.mp (hu₀eq ▸ Finset.mem_filter.mpr ⟨hu, h⟩)
  set S' := S \ {x₀}
  set I' := I \ {u₀}
  have hS'c : S'.card = 6 := by
    dsimp only [S']; rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hx₀S, hSc]
  have hI'c : I'.card = 6 := by
    dsimp only [I']; rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hu₀I, hIc]
  have hdegI' : ∀ u ∈ I', 4 ≤ (S'.filter (G.Adj u)).card := by
    intro u hu
    have huI := (Finset.mem_sdiff.mp hu).1
    have hne : u ≠ u₀ := fun h => (Finset.mem_sdiff.mp hu).2 (by simp [h])
    dsimp only [S']
    rw [go26_card_filter_sdiff_eq_of_not_adj S {x₀} u (fun b hb h =>
      hne (hx₀_only u huI (Finset.mem_singleton.mp hb ▸ h).symm))]
    exact hdegI u huI
  have hdef' : ∑ x ∈ S', (5 - (I.filter (G.Adj x)).card) ≤ 3 := by
    have hsplit : ∑ x ∈ S, (5 - (I.filter (G.Adj x)).card) =
        (5 - (I.filter (G.Adj x₀)).card) + ∑ x ∈ S.erase x₀, (5 - (I.filter (G.Adj x)).card) :=
      (Finset.add_sum_erase S _ hx₀S).symm
    dsimp only [S']; rw [Finset.sdiff_singleton_eq_erase]
    omega
  by_cases hchv' : ∀ r' q' : ℕ, r' < 6 → q' < 6 → r' + q' ≤ 6 →
      ¬(6 - q' ≤ (S'.filter (fun x => (I'.filter (G.Adj x)).card ≤ r')).card ∧
        6 - r' ≤ (I'.filter (fun u => (S'.filter (G.Adj u)).card ≤ q')).card)
  · have hham' := go26_bipHamCycle_of_finset_chvatal (by omega) hS'c hI'c hchv'
    have hu₀_pos : 0 < (S'.filter (G.Adj u₀)).card := by
      have h1 := go26_card_filter_sdiff_ge (G := G) S {x₀} u₀
      rw [Finset.card_singleton] at h1
      change (S.filter (G.Adj u₀)).card - 1 ≤ (S'.filter (G.Adj u₀)).card at h1
      have := hdegI u₀ hu₀I; omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hu₀_pos
    exact go26_hamPath_of_prefix_and_bipHamCycle hdisj hcov
      (Finset.singleton_subset_iff.mpr hx₀S) (Finset.singleton_subset_iff.mpr hu₀I)
      (P₀ := [x₀, u₀]) (List.cons_ne_nil _ _) (by simp [hx₀u₀.ne]) (by simp [hx₀u₀])
      (fun v => by simp) (by omega) hham' (Finset.mem_filter.mp hy).1
      (by simpa using (Finset.mem_filter.mp hy).2)
  · push Not at hchv'
    obtain ⟨r', q', hr', hq', hrq', hX', hY'⟩ := hchv'
    obtain ⟨u1, hu1⟩ := Finset.card_pos.mp (by omega : 0 < (I'.filter (fun u => (S'.filter (G.Adj u)).card ≤ q')).card)
    have hq'_ge : 4 ≤ q' := le_trans (hdegI' u1 (Finset.mem_filter.mp hu1).1) (Finset.mem_filter.mp hu1).2
    set RS' := S'.filter (fun x => (I'.filter (G.Adj x)).card ≤ r')
    have hq'_eq5 : q' = 5 := by
      by_contra hne
      have hq4 : q' = 4 := by omega
      have hRS2 : 2 ≤ RS'.card := by omega
      have hlb : 4 ≤ ∑ x ∈ S', (5 - (I.filter (G.Adj x)).card) := by
        calc 4 = 2 * 2 := by norm_num
          _ ≤ RS'.card * 2 := Nat.mul_le_mul_right 2 hRS2
          _ = ∑ _x ∈ RS', 2 := by simp
          _ ≤ ∑ x ∈ RS', (5 - (I.filter (G.Adj x)).card) := Finset.sum_le_sum (fun x hx => by
              have h1 : (I'.filter (G.Adj x)).card ≤ r' := (Finset.mem_filter.mp hx).2
              have h2 := go26_card_filter_sdiff_ge (G := G) I {u₀} x
              rw [Finset.card_singleton] at h2
              change (I.filter (G.Adj x)).card - 1 ≤ (I'.filter (G.Adj x)).card at h2
              omega)
          _ ≤ ∑ x ∈ S', (5 - (I.filter (G.Adj x)).card) :=
              Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      omega
    obtain ⟨x₁, hx₁RS'⟩ := Finset.card_pos.mp (by omega : 0 < RS'.card)
    have hx₁S' : x₁ ∈ S' := (Finset.mem_filter.mp hx₁RS').1
    have hx₁S : x₁ ∈ S := (Finset.mem_sdiff.mp hx₁S').1
    have hx10 : x₁ ≠ x₀ := fun h => (Finset.mem_sdiff.mp hx₁S').2 (by simp [h])
    have hx₁d' : (I'.filter (G.Adj x₁)).card ≤ 1 := by
      have h1 : (I'.filter (G.Adj x₁)).card ≤ r' := (Finset.mem_filter.mp hx₁RS').2; omega
    have hx₁dI_le : (I.filter (G.Adj x₁)).card ≤ 2 := by
      have h2 := go26_card_filter_sdiff_ge (G := G) I {u₀} x₁
      rw [Finset.card_singleton] at h2
      change (I.filter (G.Adj x₁)).card - 1 ≤ (I'.filter (G.Adj x₁)).card at h2; omega
    have hsplit' : ∑ x ∈ S', (5 - (I.filter (G.Adj x)).card) =
        (5 - (I.filter (G.Adj x₁)).card) + ∑ y ∈ S'.erase x₁, (5 - (I.filter (G.Adj y)).card) :=
      (Finset.add_sum_erase S' _ hx₁S').symm
    have hx₁dI : (I.filter (G.Adj x₁)).card = 2 := by omega
    have hx₁d'1 : (I'.filter (G.Adj x₁)).card = 1 := by
      have h2 := go26_card_filter_sdiff_ge (G := G) I {u₀} x₁
      rw [Finset.card_singleton] at h2
      change (I.filter (G.Adj x₁)).card - 1 ≤ (I'.filter (G.Adj x₁)).card at h2; omega
    have hx₁u₀ : G.Adj x₁ u₀ := by
      by_contra hno
      have heq := go26_card_filter_sdiff_eq_of_not_adj I {u₀} x₁ (fun b hb h =>
        hno (Finset.mem_singleton.mp hb ▸ h))
      change (I'.filter (G.Adj x₁)).card = (I.filter (G.Adj x₁)).card at heq
      omega
    obtain ⟨u₁, hu₁eq⟩ := Finset.card_eq_one.mp hx₁d'1
    have hu₁m : u₁ ∈ I'.filter (G.Adj x₁) := hu₁eq.symm ▸ Finset.mem_singleton_self u₁
    have hu₁I' : u₁ ∈ I' := (Finset.mem_filter.mp hu₁m).1
    have hu₁I : u₁ ∈ I := (Finset.mem_sdiff.mp hu₁I').1
    have hu10 : u₁ ≠ u₀ := fun h => (Finset.mem_sdiff.mp hu₁I').2 (by simp [h])
    have hx₁u₁ : G.Adj x₁ u₁ := (Finset.mem_filter.mp hu₁m).2
    have hx₁_only : ∀ u ∈ I, G.Adj x₁ u → u = u₀ ∨ u = u₁ := by
      intro u hu h
      by_cases h0 : u = u₀
      · exact Or.inl h0
      · right
        have hm : u ∈ I'.filter (G.Adj x₁) :=
          Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hu, by simp [h0]⟩, h⟩
        exact Finset.mem_singleton.mp (hu₁eq ▸ hm)
    have hS''_full : ∀ y ∈ S'.erase x₁, (I.filter (G.Adj y)).card = 5 := by
      have hsum0 : ∑ y ∈ S'.erase x₁, (5 - (I.filter (G.Adj y)).card) = 0 := by omega
      intro y hy
      have hy0 := (Finset.sum_eq_zero_iff.mp hsum0) y hy
      have hub := hdegS_ub y (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hy)).1
      omega
    set S₀ : Finset α := {x₀, x₁}
    set I₀ : Finset α := {u₀, u₁}
    set S'' := S \ S₀
    set I'' := I \ I₀
    have hS''_eq : S'' = S'.erase x₁ := by
      ext z; simp only [S'', S₀, S', Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert,
        Finset.mem_singleton]; tauto
    have hS₀sub : S₀ ⊆ S := by
      intro x hx; simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hI₀sub : I₀ ⊆ I := by
      intro u hu; simp only [I₀, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> assumption
    have hS''c : S''.card = 5 := by
      rw [Finset.card_sdiff_of_subset hS₀sub, Finset.card_pair hx10.symm, hSc]
    have hI''c : I''.card = 5 := by
      rw [Finset.card_sdiff_of_subset hI₀sub, Finset.card_pair hu10.symm, hIc]
    have hham'' : HasBipHamCycle 5 (X := ↥S'') (Y := ↥I'') (fun x y => G.Adj x.1 y.1) := by
      refine go26_bipHamCycle_of_minDeg_sum (dS := 3) (dI := 4) (by omega) hS''c hI''c ?_ ?_ (by omega)
      · intro y hy
        have h1 := go26_card_filter_sdiff_ge (G := G) I I₀ y
        rw [hS''_full y (hS''_eq ▸ hy), Finset.card_pair hu10.symm] at h1
        change 5 - 2 ≤ (I''.filter (G.Adj y)).card at h1; omega
      · intro u hu
        have huI := (Finset.mem_sdiff.mp hu).1
        have huN := (Finset.mem_sdiff.mp hu).2
        dsimp only [S'']
        rw [go26_card_filter_sdiff_eq_of_not_adj S S₀ u (fun b hb h => by
          simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hb
          rcases hb with rfl | rfl
          · exact huN (by simp [I₀, hx₀_only u huI h.symm])
          · rcases hx₁_only u huI h.symm with rfl | rfl <;> exact huN (by simp [I₀]))]
        exact hdegI u huI
    have hu₁S''_pos : 0 < (S''.filter (G.Adj u₁)).card := by
      have h1 := go26_card_filter_sdiff_ge (G := G) S S₀ u₁
      rw [Finset.card_pair hx10.symm] at h1
      change (S.filter (G.Adj u₁)).card - 2 ≤ (S''.filter (G.Adj u₁)).card at h1
      have := hdegI u₁ hu₁I; omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hu₁S''_pos
    have hP₀nd : ([x₀, u₀, x₁, u₁] : List α).Nodup := by
      simp [hSI_ne x₀ hx₀S u₀ hu₀I, hx10.symm, hSI_ne x₀ hx₀S u₁ hu₁I,
        (hSI_ne x₁ hx₁S u₀ hu₀I).symm, hu10.symm, hSI_ne x₁ hx₁S u₁ hu₁I]
    have hP₀ch : ([x₀, u₀, x₁, u₁] : List α).IsChain G.Adj := by
      simp [hx₀u₀, hx₁u₀.symm, hx₁u₁]
    exact go26_hamPath_of_prefix_and_bipHamCycle hdisj hcov hS₀sub hI₀sub
      (P₀ := [x₀, u₀, x₁, u₁]) (List.cons_ne_nil _ _) hP₀nd hP₀ch
      (fun v => by simp [S₀, I₀]; tauto) (by omega) hham'' (Finset.mem_filter.mp hy).1
      (by simpa using (Finset.mem_filter.mp hy).2)

/-- Regime 3 Case 2 (`k = 4, m = 7`, at least two vertices of `S` have `deg_I = 2`). -/
private lemma go26_k4_m7_case2 [Nontrivial α]
    {G : SimpleGraph α} {S I : Finset α}
    (hdisj : Disjoint S I) (hcov : S ∪ I = Finset.univ)
    (hSc : S.card = 7) (hIc : I.card = 7)
    (hdegI : open scoped Classical in ∀ u ∈ I, 4 ≤ (S.filter (G.Adj u)).card)
    (hdegS_ub : open scoped Classical in ∀ x ∈ S, (I.filter (G.Adj x)).card ≤ 5)
    (hdef : open scoped Classical in ∑ x ∈ S, (5 - (I.filter (G.Adj x)).card) ≤ 7)
    {x₁ x₂ : α} (hx₁S : x₁ ∈ S) (hx₂S : x₂ ∈ S) (hx12 : x₁ ≠ x₂)
    (hx₁d : open scoped Classical in (I.filter (G.Adj x₁)).card = 2)
    (hx₂d : open scoped Classical in (I.filter (G.Adj x₂)).card = 2) :
    HasHamiltonianPath G := by
  classical
  have hSI_ne : ∀ a ∈ S, ∀ b ∈ I, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hdisj ha (h ▸ hb)
  set S' := S \ {x₁, x₂}
  have hS₀2 : ({x₁, x₂} : Finset α) ⊆ S := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hS'c : S'.card = 5 := by
    rw [Finset.card_sdiff_of_subset hS₀2, Finset.card_pair hx12, hSc]
  have hdef' : ∑ y ∈ S', (5 - (I.filter (G.Adj y)).card) ≤ 1 := by
    have hsplit : ∑ x ∈ S, (5 - (I.filter (G.Adj x)).card) =
        (∑ x ∈ ({x₁, x₂} : Finset α), (5 - (I.filter (G.Adj x)).card)) +
        ∑ y ∈ S', (5 - (I.filter (G.Adj y)).card) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hS₀2]
    rw [Finset.sum_pair hx12, hx₁d, hx₂d] at hsplit
    omega
  have hS'_ge4 : ∀ y ∈ S', 4 ≤ (I.filter (G.Adj y)).card := by
    intro y hy
    have h1 := Finset.single_le_sum (f := fun z => 5 - (I.filter (G.Adj z)).card)
      (fun _ _ => Nat.zero_le _) hy
    omega
  have hS'_lt5_le1 : (S'.filter (fun y => (I.filter (G.Adj y)).card ≤ 4)).card ≤ 1 := by
    calc (S'.filter (fun y => (I.filter (G.Adj y)).card ≤ 4)).card
        = ∑ _y ∈ S'.filter (fun y => (I.filter (G.Adj y)).card ≤ 4), 1 := by simp
      _ ≤ ∑ y ∈ S'.filter (fun y => (I.filter (G.Adj y)).card ≤ 4), (5 - (I.filter (G.Adj y)).card) :=
          Finset.sum_le_sum (fun y hy => by have := (Finset.mem_filter.mp hy).2; omega)
      _ ≤ ∑ y ∈ S', (5 - (I.filter (G.Adj y)).card) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ 1 := hdef'
  by_cases hinter : ((I.filter (G.Adj x₁)) ∩ (I.filter (G.Adj x₂))).Nonempty
  · -- Subcase 2a: `u₁ ∈ N_I(x₁) ∩ N_I(x₂)`, `u₂ ∈ N_I(x₂) \ {u₁}`!
    obtain ⟨u₁, hu₁⟩ := hinter
    have hu₁1 := Finset.mem_filter.mp (Finset.mem_inter.mp hu₁).1
    have hu₁2 := Finset.mem_filter.mp (Finset.mem_inter.mp hu₁).2
    have hu₁I : u₁ ∈ I := hu₁1.1
    have hx₁u₁ : G.Adj x₁ u₁ := hu₁1.2
    have hx₂u₁ : G.Adj x₂ u₁ := hu₁2.2
    obtain ⟨u₂, hu₂⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem (Finset.mem_inter.mp hu₁).2, hx₂d]; omega :
      0 < ((I.filter (G.Adj x₂)).erase u₁).card)
    have hu21 : u₂ ≠ u₁ := Finset.ne_of_mem_erase hu₂
    have hu₂I : u₂ ∈ I := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu₂)).1
    have hx₂u₂ : G.Adj x₂ u₂ := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu₂)).2
    have hx₂_eq : I.filter (G.Adj x₂) = {u₁, u₂} := by
      refine (Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair hu21.symm, hx₂d])).symm
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact (Finset.mem_inter.mp hu₁).2
      · exact Finset.mem_of_mem_erase hu₂
    set I'' := I \ {u₁, u₂}
    have hI₀2 : ({u₁, u₂} : Finset α) ⊆ I := by
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> assumption
    have hI''c : I''.card = 5 := by
      rw [Finset.card_sdiff_of_subset hI₀2, Finset.card_pair hu21.symm, hIc]
    have hham'' : HasBipHamCycle 5 (X := ↥S') (Y := ↥I'') (fun x y => G.Adj x.1 y.1) := by
      refine go26_bipHamCycle_of_finset_chvatal (by omega) hS'c hI''c (fun r q hr hq hrq ⟨hX, hY⟩ => ?_)
      have hdS' : ∀ y ∈ S', 2 ≤ (I''.filter (G.Adj y)).card := by
        intro y hy
        have h1 := go26_card_filter_sdiff_ge (G := G) I {u₁, u₂} y
        rw [Finset.card_pair hu21.symm] at h1
        change (I.filter (G.Adj y)).card - 2 ≤ (I''.filter (G.Adj y)).card at h1
        have := hS'_ge4 y hy; omega
      have hdI'' : ∀ u ∈ I'', 3 ≤ (S'.filter (G.Adj u)).card := by
        intro u hu
        have huI := (Finset.mem_sdiff.mp hu).1
        have huN := (Finset.mem_sdiff.mp hu).2
        have hnx₂ : ¬G.Adj u x₂ := fun h => huN (hx₂_eq ▸ Finset.mem_filter.mpr ⟨huI, h.symm⟩)
        have h1 : S' = (S \ {x₂}) \ {x₁} := by
          ext z; simp only [S', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]; tauto
        have h2 := go26_card_filter_sdiff_ge (G := G) (S \ {x₂}) {x₁} u
        rw [Finset.card_singleton, go26_card_filter_sdiff_eq_of_not_adj S {x₂} u
          (fun b hb h => hnx₂ (Finset.mem_singleton.mp hb ▸ h)), ← h1] at h2
        have := hdegI u huI; omega
      obtain ⟨y0, hy0⟩ := Finset.card_pos.mp (by omega : 0 < (S'.filter (fun y => (I''.filter (G.Adj y)).card ≤ r)).card)
      obtain ⟨u0, hu0⟩ := Finset.card_pos.mp (by omega : 0 < (I''.filter (fun u => (S'.filter (G.Adj u)).card ≤ q)).card)
      have hr_ge2 : 2 ≤ r := le_trans (hdS' y0 (Finset.mem_filter.mp hy0).1) (Finset.mem_filter.mp hy0).2
      have hq_ge3 : 3 ≤ q := le_trans (hdI'' u0 (Finset.mem_filter.mp hu0).1) (Finset.mem_filter.mp hu0).2
      have hsub : S'.filter (fun y => (I''.filter (G.Adj y)).card ≤ r) ⊆
          S'.filter (fun y => (I.filter (G.Adj y)).card ≤ 4) := by
        intro y hy
        have hyS' := (Finset.mem_filter.mp hy).1
        have h1 : (I''.filter (G.Adj y)).card ≤ r := (Finset.mem_filter.mp hy).2
        have h2 := go26_card_filter_sdiff_ge (G := G) I {u₁, u₂} y
        rw [Finset.card_pair hu21.symm] at h2
        change (I.filter (G.Adj y)).card - 2 ≤ (I''.filter (G.Adj y)).card at h2
        exact Finset.mem_filter.mpr ⟨hyS', by omega⟩
      have := Finset.card_le_card hsub; omega
    have hu₂_pos : 0 < (S'.filter (G.Adj u₂)).card := by
      have h1 := go26_card_filter_sdiff_ge (G := G) S {x₁, x₂} u₂
      rw [Finset.card_pair hx12] at h1
      change (S.filter (G.Adj u₂)).card - 2 ≤ (S'.filter (G.Adj u₂)).card at h1
      have := hdegI u₂ hu₂I; omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hu₂_pos
    have hP₀nd : ([x₁, u₁, x₂, u₂] : List α).Nodup := by
      simp [hSI_ne x₁ hx₁S u₁ hu₁I, hx12, hSI_ne x₁ hx₁S u₂ hu₂I,
        (hSI_ne x₂ hx₂S u₁ hu₁I).symm, hu21.symm, hSI_ne x₂ hx₂S u₂ hu₂I]
    have hP₀ch : ([x₁, u₁, x₂, u₂] : List α).IsChain G.Adj := by
      simp [hx₁u₁, hx₂u₁.symm, hx₂u₂]
    exact go26_hamPath_of_prefix_and_bipHamCycle hdisj hcov hS₀2 hI₀2
      (P₀ := [x₁, u₁, x₂, u₂]) (List.cons_ne_nil _ _) hP₀nd hP₀ch
      (fun v => by simp; tauto) (by omega) hham'' (Finset.mem_filter.mp hy).1
      (by simpa using (Finset.mem_filter.mp hy).2)
  · -- Subcase 2b: `N_I(x₁)` and `N_I(x₂)` are disjoint!
    have hdisj12 : Disjoint (I.filter (G.Adj x₁)) (I.filter (G.Adj x₂)) :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hinter)
    obtain ⟨u₁, hu₁, u₄, hu₄, hu14⟩ := Finset.one_lt_card.mp (by omega : 1 < (I.filter (G.Adj x₁)).card)
    obtain ⟨u₂, hu₂, u₃, hu₃, hu23⟩ := Finset.one_lt_card.mp (by omega : 1 < (I.filter (G.Adj x₂)).card)
    have hu₁I : u₁ ∈ I := (Finset.mem_filter.mp hu₁).1
    have hx₁u₁ : G.Adj x₁ u₁ := (Finset.mem_filter.mp hu₁).2
    have hu₂I : u₂ ∈ I := (Finset.mem_filter.mp hu₂).1
    have hx₂u₂ : G.Adj x₂ u₂ := (Finset.mem_filter.mp hu₂).2
    have hu₃I : u₃ ∈ I := (Finset.mem_filter.mp hu₃).1
    have hx₂u₃ : G.Adj x₂ u₃ := (Finset.mem_filter.mp hu₃).2
    have hu12 : u₁ ≠ u₂ := fun h => Finset.disjoint_left.mp hdisj12 hu₁ (h ▸ hu₂)
    have hu13 : u₁ ≠ u₃ := fun h => Finset.disjoint_left.mp hdisj12 hu₁ (h ▸ hu₃)
    have hx₁_eq : I.filter (G.Adj x₁) = {u₁, u₄} := by
      refine (Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair hu14, hx₁d])).symm
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> assumption
    have hx₂_eq : I.filter (G.Adj x₂) = {u₂, u₃} := by
      refine (Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair hu23, hx₂d])).symm
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> assumption
    set I₀ : Finset α := {u₁, u₂, u₃}
    have hI₀sub : I₀ ⊆ I := by
      intro u hu; simp only [I₀, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> assumption
    have hI₀c : I₀.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hu12, hu13]), Finset.card_pair hu23]
    have hex_y1 : ∃ y₁ ∈ S', G.Adj u₁ y₁ ∧ G.Adj u₂ y₁ ∧
        ∀ y ∈ S'.erase y₁, 2 ≤ ((I \ I₀).filter (G.Adj y)).card := by
      by_cases hbad : ∃ ystar ∈ S', (I.filter (G.Adj ystar)).card = 4 ∧
          G.Adj ystar u₁ ∧ G.Adj ystar u₂ ∧ G.Adj ystar u₃
      · obtain ⟨ystar, hysS', hysd, h1, h2, _⟩ := hbad
        refine ⟨ystar, hysS', h1.symm, h2.symm, fun y hy => ?_⟩
        have hyS' := Finset.mem_of_mem_erase hy
        have hyne := Finset.ne_of_mem_erase hy
        have hyd5 : (I.filter (G.Adj y)).card = 5 := by
          by_contra hne5
          have hyd4 : (I.filter (G.Adj y)).card ≤ 4 := by have := hdegS_ub y (Finset.mem_sdiff.mp hyS').1; omega
          have h2sub : ({y, ystar} : Finset α) ⊆ S'.filter (fun z => (I.filter (G.Adj z)).card ≤ 4) := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨hyS', hyd4⟩
            · exact Finset.mem_filter.mpr ⟨hysS', by omega⟩
          have := Finset.card_le_card h2sub
          rw [Finset.card_pair hyne] at this; omega
        have hsub := go26_card_filter_sdiff_ge (G := G) I I₀ y
        rw [hyd5, hI₀c] at hsub; omega
      · push Not at hbad
        have hdeg_u1 : 3 ≤ (S'.filter (G.Adj u₁)).card := by
          have h1 : S' = (S \ {x₂}) \ {x₁} := by
            ext z; simp only [S', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]; tauto
          have h2 := go26_card_filter_sdiff_ge (G := G) (S \ {x₂}) {x₁} u₁
          rw [Finset.card_singleton, go26_card_filter_sdiff_eq_of_not_adj S {x₂} u₁
            (fun b hb h => Finset.disjoint_left.mp hdisj12 hu₁
              (Finset.mem_filter.mpr ⟨hu₁I, (Finset.mem_singleton.mp hb ▸ h).symm⟩)), ← h1] at h2
          have := hdegI u₁ hu₁I; omega
        have hdeg_u2 : 3 ≤ (S'.filter (G.Adj u₂)).card := by
          have h1 : S' = (S \ {x₁}) \ {x₂} := by
            ext z; simp only [S', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]; tauto
          have h2 := go26_card_filter_sdiff_ge (G := G) (S \ {x₁}) {x₂} u₂
          rw [Finset.card_singleton, go26_card_filter_sdiff_eq_of_not_adj S {x₁} u₂
            (fun b hb h => Finset.disjoint_right.mp hdisj12 hu₂
              (Finset.mem_filter.mpr ⟨hu₂I, (Finset.mem_singleton.mp hb ▸ h).symm⟩)), ← h1] at h2
          have := hdegI u₂ hu₂I; omega
        have hy1_pos : 0 < ((S'.filter (G.Adj u₁)) ∩ (S'.filter (G.Adj u₂))).card := by
          have hunion : ((S'.filter (G.Adj u₁)) ∪ (S'.filter (G.Adj u₂))).card ≤ S'.card :=
            Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          have hiu := Finset.card_union_add_card_inter (S'.filter (G.Adj u₁)) (S'.filter (G.Adj u₂))
          omega
        obtain ⟨y₁, hy₁⟩ := Finset.card_pos.mp hy1_pos
        refine ⟨y₁, (Finset.mem_filter.mp (Finset.mem_inter.mp hy₁).1).1,
          (Finset.mem_filter.mp (Finset.mem_inter.mp hy₁).1).2,
          (Finset.mem_filter.mp (Finset.mem_inter.mp hy₁).2).2, fun y hy => ?_⟩
        have hyS' := Finset.mem_of_mem_erase hy
        by_cases hy5 : (I.filter (G.Adj y)).card = 5
        · have hsub := go26_card_filter_sdiff_ge (G := G) I I₀ y
          rw [hy5, hI₀c] at hsub; omega
        · have hy4 : (I.filter (G.Adj y)).card = 4 := by
            have := hS'_ge4 y hyS'; have := hdegS_ub y (Finset.mem_sdiff.mp hyS').1; omega
          have hnotall : ¬(G.Adj y u₁ ∧ G.Adj y u₂ ∧ G.Adj y u₃) := by
            rintro ⟨h1, h2, h3⟩; exact hbad y hyS' hy4 h1 h2 h3
          have hI₀y_le2 : (I₀.filter (G.Adj y)).card ≤ 2 := by
            by_contra hgt
            have hle3 : (I₀.filter (G.Adj y)).card ≤ 3 :=
              (Finset.card_filter_le I₀ (G.Adj y)).trans (le_of_eq hI₀c)
            have heq : I₀.filter (G.Adj y) = I₀ :=
              Finset.eq_of_subset_of_card_le (Finset.filter_subset (G.Adj y) I₀) (by omega)
            have hm1 : u₁ ∈ I₀.filter (G.Adj y) := heq.symm ▸ (by simp [I₀])
            have hm2 : u₂ ∈ I₀.filter (G.Adj y) := heq.symm ▸ (by simp [I₀])
            have hm3 : u₃ ∈ I₀.filter (G.Adj y) := heq.symm ▸ (by simp [I₀])
            exact hnotall ⟨(Finset.mem_filter.mp hm1).2, (Finset.mem_filter.mp hm2).2,
              (Finset.mem_filter.mp hm3).2⟩
          have hpart : (I.filter (G.Adj y)).card =
              ((I \ I₀).filter (G.Adj y)).card + (I₀.filter (G.Adj y)).card := by
            rw [← Finset.card_union_of_disjoint (Finset.sdiff_disjoint.mono
              (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
              ← Finset.filter_union, Finset.sdiff_union_of_subset hI₀sub]
          omega
    obtain ⟨y₁, hy₁S', hu₁y₁, hu₂y₁, hy_deg2⟩ := hex_y1
    have hy₁S : y₁ ∈ S := (Finset.mem_sdiff.mp hy₁S').1
    have hy₁ne1 : y₁ ≠ x₁ := fun h => (Finset.mem_sdiff.mp hy₁S').2 (by simp [h])
    have hy₁ne2 : y₁ ≠ x₂ := fun h => (Finset.mem_sdiff.mp hy₁S').2 (by simp [h])
    set S₀ : Finset α := {x₁, y₁, x₂}
    set S'' := S \ S₀
    set I'' := I \ I₀
    have hS₀sub : S₀ ⊆ S := by
      intro x hx; simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hS₀c : S₀.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hy₁ne1.symm, hx12]), Finset.card_pair hy₁ne2]
    have hS''c : S''.card = 4 := by rw [Finset.card_sdiff_of_subset hS₀sub, hS₀c, hSc]
    have hI''c : I''.card = 4 := by rw [Finset.card_sdiff_of_subset hI₀sub, hI₀c, hIc]
    have hS''_eq : S'' = S'.erase y₁ := by
      ext z; simp only [S'', S₀, S', Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hzS, hnot⟩
        exact ⟨fun h => hnot (Or.inr (Or.inl h)), hzS, fun h => hnot (Or.elim h Or.inl (fun h2 => Or.inr (Or.inr h2)))⟩
      · rintro ⟨hyz, hzS, hnot⟩; refine ⟨hzS, ?_⟩
        rintro (rfl | rfl | rfl)
        · exact hnot (Or.inl rfl)
        · exact hyz rfl
        · exact hnot (Or.inr rfl)
    have hham'' : HasBipHamCycle 4 (X := ↥S'') (Y := ↥I'') (fun x y => G.Adj x.1 y.1) := by
      refine go26_bipHamCycle_of_finset_chvatal (by omega) hS''c hI''c (fun r q hr hq hrq ⟨hX, hY⟩ => ?_)
      have hdI'' : ∀ u ∈ I'', 2 ≤ (S''.filter (G.Adj u)).card := by
        intro u hu
        have huI := (Finset.mem_sdiff.mp hu).1
        have huN := (Finset.mem_sdiff.mp hu).2
        have hnx₂ : ¬G.Adj u x₂ := fun h => by
          have hm := hx₂_eq ▸ Finset.mem_filter.mpr ⟨huI, h.symm⟩
          apply huN; simp only [I₀, Finset.mem_insert, Finset.mem_singleton] at hm ⊢
          rcases hm with rfl | rfl <;> simp
        have h1 : S'' = (S \ {x₂}) \ {x₁, y₁} := by
          ext z; simp only [S'', S₀, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hzS, hnot⟩; exact ⟨⟨hzS, fun h => hnot (Or.inr (Or.inr h))⟩, fun h => hnot (Or.elim h Or.inl (fun h2 => Or.inr (Or.inl h2)))⟩
          · rintro ⟨⟨hzS, h2⟩, h1⟩; refine ⟨hzS, ?_⟩; rintro (rfl | rfl | rfl)
            · exact h1 (Or.inl rfl)
            · exact h1 (Or.inr rfl)
            · exact h2 rfl
        have h2 := go26_card_filter_sdiff_ge (G := G) (S \ {x₂}) {x₁, y₁} u
        rw [Finset.card_pair hy₁ne1.symm, go26_card_filter_sdiff_eq_of_not_adj S {x₂} u
          (fun b hb h => hnx₂ (Finset.mem_singleton.mp hb ▸ h)), ← h1] at h2
        have := hdegI u huI; omega
      obtain ⟨y0, hy0⟩ := Finset.card_pos.mp (by omega : 0 < (S''.filter (fun y => (I''.filter (G.Adj y)).card ≤ r)).card)
      obtain ⟨u0, hu0⟩ := Finset.card_pos.mp (by omega : 0 < (I''.filter (fun u => (S''.filter (G.Adj u)).card ≤ q)).card)
      have hr_ge2 : 2 ≤ r := le_trans (hy_deg2 y0 (hS''_eq ▸ (Finset.mem_filter.mp hy0).1)) (Finset.mem_filter.mp hy0).2
      have hq_ge2 : 2 ≤ q := le_trans (hdI'' u0 (Finset.mem_filter.mp hu0).1) (Finset.mem_filter.mp hu0).2
      have hsub : I''.filter (fun u => (S''.filter (G.Adj u)).card ≤ q) ⊆ {u₄} := by
        intro u hu
        rw [Finset.mem_singleton]
        by_contra hne4
        have huI'' := (Finset.mem_filter.mp hu).1
        have huI := (Finset.mem_sdiff.mp huI'').1
        have huN := (Finset.mem_sdiff.mp huI'').2
        have hnx12 : ∀ b ∈ ({x₁, x₂} : Finset α), ¬G.Adj u b := by
          intro b hb h; simp only [Finset.mem_insert, Finset.mem_singleton] at hb
          rcases hb with rfl | rfl
          · have hm := hx₁_eq ▸ Finset.mem_filter.mpr ⟨huI, h.symm⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl
            · exact huN (by simp [I₀])
            · exact hne4 rfl
          · have hm := hx₂_eq ▸ Finset.mem_filter.mpr ⟨huI, h.symm⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl <;> exact huN (by simp [I₀])
        have h1 : S'' = (S \ {x₁, x₂}) \ {y₁} := by
          ext z; simp only [S'', S₀, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hzS, hnot⟩; exact ⟨⟨hzS, fun h => hnot (Or.elim h Or.inl (fun h2 => Or.inr (Or.inr h2)))⟩, fun h => hnot (Or.inr (Or.inl h))⟩
          · rintro ⟨⟨hzS, h12⟩, hy⟩; refine ⟨hzS, ?_⟩; rintro (rfl | rfl | rfl)
            · exact h12 (Or.inl rfl)
            · exact hy rfl
            · exact h12 (Or.inr rfl)
        have h2 := go26_card_filter_sdiff_ge (G := G) (S \ {x₁, x₂}) {y₁} u
        rw [Finset.card_singleton, go26_card_filter_sdiff_eq_of_not_adj S {x₁, x₂} u hnx12, ← h1] at h2
        have := hdegI u huI; have := (Finset.mem_filter.mp hu).2; omega
      have := Finset.card_le_card hsub; rw [Finset.card_singleton] at this; omega
    have hu₃_pos : 0 < (S''.filter (G.Adj u₃)).card := by
      have h1 : S'' = (S \ {x₁}) \ {x₂, y₁} := by
        ext z; simp only [S'', S₀, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hzS, hnot⟩; exact ⟨⟨hzS, fun h => hnot (Or.inl h)⟩, fun h => hnot (Or.elim h (fun h2 => Or.inr (Or.inr h2)) (fun h2 => Or.inr (Or.inl h2)))⟩
        · rintro ⟨⟨hzS, h1⟩, h2⟩; refine ⟨hzS, ?_⟩; rintro (rfl | rfl | rfl)
          · exact h1 rfl
          · exact h2 (Or.inr rfl)
          · exact h2 (Or.inl rfl)
      have h2 := go26_card_filter_sdiff_ge (G := G) (S \ {x₁}) {x₂, y₁} u₃
      rw [Finset.card_pair hy₁ne2.symm, go26_card_filter_sdiff_eq_of_not_adj S {x₁} u₃
        (fun b hb h => Finset.disjoint_right.mp hdisj12 hu₃
          (Finset.mem_filter.mpr ⟨hu₃I, (Finset.mem_singleton.mp hb ▸ h).symm⟩)), ← h1] at h2
      have := hdegI u₃ hu₃I; omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hu₃_pos
    have hP₀nd : ([x₁, u₁, y₁, u₂, x₂, u₃] : List α).Nodup :=
      go26_nodup_six_bipartite hdisj hx₁S hy₁S hx₂S hu₁I hu₂I hu₃I hy₁ne1.symm hx12 hy₁ne2 hu12 hu13 hu23
    have hP₀ch : ([x₁, u₁, y₁, u₂, x₂, u₃] : List α).IsChain G.Adj := by
      simp [hx₁u₁, hu₁y₁, hu₂y₁.symm, hx₂u₂.symm, hx₂u₃]
    exact go26_hamPath_of_prefix_and_bipHamCycle hdisj hcov hS₀sub hI₀sub
      (P₀ := [x₁, u₁, y₁, u₂, x₂, u₃]) (List.cons_ne_nil _ _) hP₀nd hP₀ch
      go26_mem_six_iff (by omega) hham'' (Finset.mem_filter.mp hy).1
      (by simpa using (Finset.mem_filter.mp hy).2)

/-- Regime 3 Case 3b (`k = 4, m = 7`, `4 ≤ |N_I(X)|`): 4-step Bondy–Chvátal bipartite closure to `K_{7, 7}`. -/
private lemma go26_k4_m7_case3b [Nontrivial α]
    {G : SimpleGraph α} {S I X U : Finset α}
    (hdisj : Disjoint S I) (hcov : S ∪ I = Finset.univ)
    (hSc : S.card = 7) (hIc : I.card = 7)
    (hXS : X ⊆ S) (hUI : U ⊆ I)
    {x₁ x₂ x₃ : α} (hx12 : x₁ ≠ x₂) (hXeq : X = {x₁, x₂, x₃})
    (hx₁S : x₁ ∈ S) (hx₂S : x₂ ∈ S)
    (hx₁d : open scoped Classical in (I.filter (G.Adj x₁)).card = 3)
    (hx₂d : open scoped Classical in (I.filter (G.Adj x₂)).card = 3)
    (hx₃d : open scoped Classical in 2 ≤ (I.filter (G.Adj x₃)).card)
    (hdegI : open scoped Classical in ∀ u ∈ I, 4 ≤ (S.filter (G.Adj u)).card)
    (hY_ge4 : open scoped Classical in ∀ y ∈ S \ X, 4 ≤ (I.filter (G.Adj y)).card)
    (hYc : (S \ X).card = 4)
    (hU_def : ∀ u ∈ U, ∃ x ∈ X, G.Adj x u)
    (hU_ge4 : 4 ≤ U.card) :
    HasHamiltonianPath G := by
  classical
  set Y := S \ X
  let B₀ : ↥S → ↥I → Prop := fun x y => G.Adj x.1 y.1
  let B₁ : ↥S → ↥I → Prop := fun x y => G.Adj x.1 y.1 ∨ x.1 ∈ Y
  let B₂ : ↥S → ↥I → Prop := fun x y => (G.Adj x.1 y.1 ∨ x.1 ∈ Y) ∨ ((x.1 = x₁ ∨ x.1 = x₂) ∧ y.1 ∈ U)
  let B₃ : ↥S → ↥I → Prop := fun x y => (G.Adj x.1 y.1 ∨ x.1 ∈ Y) ∨ (x.1 = x₁ ∨ x.1 = x₂)
  let B₄ : ↥S → ↥I → Prop := fun _ _ => True
  have hham4 : HasBipHamCycle 7 B₄ := by
    let f : Fin 7 ≃ ↥S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hSc])).symm
    let g : Fin 7 ≃ ↥I := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hIc])).symm
    exact ⟨f, g, fun _ => ⟨trivial, trivial⟩⟩
  have hham3 : HasBipHamCycle 7 B₃ := by
    refine go26_bip_closure_monotone (m := 7) (by omega) (fun _ _ _ => trivial) (fun x y _ hnot => ?_) hham4
    have hxNY : x.1 ∉ Y := fun h => hnot (Or.inl (Or.inr h))
    have hxN1 : x.1 ≠ x₁ := fun h => hnot (Or.inr (Or.inl h))
    have hxN2 : x.1 ≠ x₂ := fun h => hnot (Or.inr (Or.inr h))
    have hx3eq : x.1 = x₃ := by
      have hxX : x.1 ∈ X := by
        by_contra hnotX; exact hxNY (Finset.mem_sdiff.mpr ⟨x.2, hnotX⟩)
      rw [hXeq] at hxX; simp only [Finset.mem_insert, Finset.mem_singleton] at hxX
      rcases hxX with h1 | h2 | h3
      · exact (hxN1 h1).elim
      · exact (hxN2 h2).elim
      · exact h3
    have hdx : 2 ≤ (Finset.univ.filter (fun y' : ↥I => B₃ x y')).card := by
      have hsub : Finset.univ.filter (fun y' : ↥I => G.Adj x.1 y'.1) ⊆
          Finset.univ.filter (fun y' : ↥I => B₃ x y') := fun y' hy' =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (Or.inl (Finset.mem_filter.mp hy').2)⟩
      have h1 := Finset.card_le_card hsub
      have hcard := go26_sub_degX_eq (G := G) (S' := S) (I' := I) x
      have hx3d' : 2 ≤ (I.filter (G.Adj x.1)).card := by rw [hx3eq]; exact hx₃d
      omega
    have hdy : 6 ≤ (Finset.univ.filter (fun x' : ↥S => B₃ x' y)).card := by
      have hsub : Finset.univ.filter (fun x' : ↥S => x'.1 ∈ Y ∪ {x₁, x₂}) ⊆
          Finset.univ.filter (fun x' : ↥S => B₃ x' y) := by
        intro x' hx'
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases Finset.mem_union.mp (Finset.mem_filter.mp hx').2 with hY' | h12
        · exact Or.inl (Or.inr hY')
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h12; exact Or.inr h12
      have hcard_eq : (Finset.univ.filter (fun x' : ↥S => x'.1 ∈ Y ∪ {x₁, x₂})).card = (Y ∪ {x₁, x₂}).card := by
        refine Finset.card_bij (fun x' _ => x'.1) (fun x' hx' => (Finset.mem_filter.mp hx').2)
          (fun _ _ _ _ h => Subtype.ext h) (fun z hz => ?_)
        have hzS : z ∈ S := by
          rcases Finset.mem_union.mp hz with hY' | h12
          · exact (Finset.mem_sdiff.mp hY').1
          · simp only [Finset.mem_insert, Finset.mem_singleton] at h12
            rcases h12 with rfl | rfl <;> assumption
        exact ⟨⟨z, hzS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩, rfl⟩
      have hdisjY12 : Disjoint Y ({x₁, x₂} : Finset α) := by
        rw [Finset.disjoint_left]; intro z hzY hz12
        apply (Finset.mem_sdiff.mp hzY).2
        rw [hXeq]; simp only [Finset.mem_insert, Finset.mem_singleton] at hz12 ⊢
        rcases hz12 with rfl | rfl <;> simp
      have h1 := Finset.card_le_card hsub
      rw [hcard_eq, Finset.card_union_of_disjoint hdisjY12, hYc, Finset.card_pair hx12] at h1; omega
    convert Nat.add_le_add hdx hdy using 2 <;>
      exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)
  have hham2 : HasBipHamCycle 7 B₂ := by
    refine go26_bip_closure_monotone (m := 7) (by omega)
      (fun x y h => h.elim Or.inl (fun h12 => Or.inr h12.1))
      (fun x y h3 hnot => ?_) hham3
    have hx12' : x.1 = x₁ ∨ x.1 = x₂ := h3.resolve_left (fun h => hnot (Or.inl h))
    have hdx : 4 ≤ (Finset.univ.filter (fun y' : ↥I => B₂ x y')).card := by
      have hsub : Finset.univ.filter (fun y' : ↥I => y'.1 ∈ U) ⊆
          Finset.univ.filter (fun y' : ↥I => B₂ x y') := fun y' hy' =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hx12', (Finset.mem_filter.mp hy').2⟩⟩
      have hcard_eq : (Finset.univ.filter (fun y' : ↥I => y'.1 ∈ U)).card = U.card := by
        refine Finset.card_bij (fun y' _ => y'.1) (fun y' hy' => (Finset.mem_filter.mp hy').2)
          (fun _ _ _ _ h => Subtype.ext h) (fun u hu => ⟨⟨u, hUI hu⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩)
      have h1 := Finset.card_le_card hsub; rw [hcard_eq] at h1; omega
    have hdy : 4 ≤ (Finset.univ.filter (fun x' : ↥S => B₂ x' y)).card := by
      have hsub : Finset.univ.filter (fun x' : ↥S => x'.1 ∈ Y) ⊆
          Finset.univ.filter (fun x' : ↥S => B₂ x' y) := fun x' hx' =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (Or.inr (Finset.mem_filter.mp hx').2)⟩
      have hcard_eq : (Finset.univ.filter (fun x' : ↥S => x'.1 ∈ Y)).card = Y.card := by
        refine Finset.card_bij (fun x' _ => x'.1) (fun x' hx' => (Finset.mem_filter.mp hx').2)
          (fun _ _ _ _ h => Subtype.ext h) (fun z hz => ⟨⟨z, (Finset.mem_sdiff.mp hz).1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩, rfl⟩)
      have h1 := Finset.card_le_card hsub; rw [hcard_eq, hYc] at h1; omega
    convert Nat.add_le_add hdx hdy using 2 <;>
      exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)
  have hham1 : HasBipHamCycle 7 B₁ := by
    refine go26_bip_closure_monotone (m := 7) (by omega) (fun _ _ h => Or.inl h) (fun x y h2 hnot => ?_) hham2
    obtain ⟨hx12', hyU⟩ := h2.resolve_left hnot
    have hdx : 3 ≤ (Finset.univ.filter (fun y' : ↥I => B₁ x y')).card := by
      have hsub : Finset.univ.filter (fun y' : ↥I => G.Adj x.1 y'.1) ⊆
          Finset.univ.filter (fun y' : ↥I => B₁ x y') := fun y' hy' =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (Finset.mem_filter.mp hy').2⟩
      have h1 := Finset.card_le_card hsub
      have hcard := go26_sub_degX_eq (G := G) (S' := S) (I' := I) x
      have h3 : 3 ≤ (I.filter (G.Adj x.1)).card := by
        rcases hx12' with h | h <;> rw [h] <;> omega
      omega
    have hdy : 5 ≤ (Finset.univ.filter (fun x' : ↥S => B₁ x' y)).card := by
      obtain ⟨x', hx'X, hx'y⟩ := hU_def y.1 hyU
      have hsub : Finset.univ.filter (fun z : ↥S => z.1 ∈ insert x' Y) ⊆
          Finset.univ.filter (fun z : ↥S => B₁ z y) := by
        intro z hz
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases Finset.mem_insert.mp (Finset.mem_filter.mp hz).2 with hzx' | hzY
        · exact Or.inl (hzx'.symm ▸ hx'y)
        · exact Or.inr hzY
      have hcard_eq : (Finset.univ.filter (fun z : ↥S => z.1 ∈ insert x' Y)).card = (insert x' Y).card := by
        refine Finset.card_bij (fun z _ => z.1) (fun z hz => (Finset.mem_filter.mp hz).2)
          (fun _ _ _ _ h => Subtype.ext h) (fun z hz => ?_)
        have hzS : z ∈ S := by
          rcases Finset.mem_insert.mp hz with rfl | hzY
          · exact hXS hx'X
          · exact (Finset.mem_sdiff.mp hzY).1
        exact ⟨⟨z, hzS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩, rfl⟩
      have hx'NY : x' ∉ Y := fun h => (Finset.mem_sdiff.mp h).2 hx'X
      have h1 := Finset.card_le_card hsub
      rw [hcard_eq, Finset.card_insert_of_notMem hx'NY, hYc] at h1; omega
    convert Nat.add_le_add hdx hdy using 2 <;>
      exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)
  have hham0 : HasBipHamCycle 7 B₀ := by
    refine go26_bip_closure_monotone (m := 7) (by omega) (fun _ _ h => Or.inl h) (fun x y h1 hnot => ?_) hham1
    have hxY : x.1 ∈ Y := h1.resolve_left hnot
    have hdx : 4 ≤ (Finset.univ.filter (fun y' : ↥I => B₀ x y')).card := by
      rw [go26_sub_degX_eq]; exact hY_ge4 x.1 hxY
    have hdy : 4 ≤ (Finset.univ.filter (fun x' : ↥S => B₀ x' y)).card := by
      rw [go26_sub_degY_eq]; exact hdegI y.1 y.2
    omega
  exact go26_hamPath_of_bipHamCycle hdisj hcov (by omega) hham0

/-- Regime 3 Case 3 (`k = 4, m = 7`, `∀ x ∈ S, 2 ≤ deg_I(x)` and at most one `deg_I = 2`). -/
private lemma go26_k4_m7_case3 [Nontrivial α]
    {G : SimpleGraph α} {S I : Finset α}
    (hdisj : Disjoint S I) (hcov : S ∪ I = Finset.univ)
    (hSc : S.card = 7) (hIc : I.card = 7)
    (hdegI : open scoped Classical in ∀ u ∈ I, 4 ≤ (S.filter (G.Adj u)).card)
    (hdegS_ge2 : open scoped Classical in ∀ x ∈ S, 2 ≤ (I.filter (G.Adj x)).card)
    (hSdeg2_le1 : open scoped Classical in (S.filter (fun x => (I.filter (G.Adj x)).card = 2)).card ≤ 1)
    (hdef : open scoped Classical in ∑ x ∈ S, (5 - (I.filter (G.Adj x)).card) ≤ 7) :
    HasHamiltonianPath G := by
  classical
  by_cases hchv : ∀ r q : ℕ, r < 7 → q < 7 → r + q ≤ 7 →
      ¬(7 - q ≤ (S.filter (fun x => (I.filter (G.Adj x)).card ≤ r)).card ∧
        7 - r ≤ (I.filter (fun u => (S.filter (G.Adj u)).card ≤ q)).card)
  · exact go26_hamPath_of_bipHamCycle hdisj hcov (by omega)
      (go26_bipHamCycle_of_finset_chvatal (by omega) hSc hIc hchv)
  push Not at hchv
  obtain ⟨r, q, hr, hq, hrq, hX, hY⟩ := hchv
  obtain ⟨u0, hu0⟩ := Finset.card_pos.mp (by omega : 0 < (I.filter (fun u => (S.filter (G.Adj u)).card ≤ q)).card)
  have hq_ge4 : 4 ≤ q := le_trans (hdegI u0 (Finset.mem_filter.mp hu0).1) (Finset.mem_filter.mp hu0).2
  have hq_eq4 : q = 4 := by
    by_contra hne
    by_cases hr1 : r ≤ 1
    · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (S.filter (fun x => (I.filter (G.Adj x)).card ≤ r)).card)
      have := hdegS_ge2 x (Finset.mem_filter.mp hx).1; have := (Finset.mem_filter.mp hx).2; omega
    · have hsub : S.filter (fun x => (I.filter (G.Adj x)).card ≤ r) ⊆
          S.filter (fun x => (I.filter (G.Adj x)).card = 2) := by
        intro x hx; have hxS := (Finset.mem_filter.mp hx).1; have h1 := (Finset.mem_filter.mp hx).2
        have h2 := hdegS_ge2 x hxS; exact Finset.mem_filter.mpr ⟨hxS, by omega⟩
      have := Finset.card_le_card hsub; omega
  set A := S.filter (fun x => (I.filter (G.Adj x)).card ≤ 3)
  have hA_ge3 : 3 ≤ A.card := by
    have hsub : S.filter (fun x => (I.filter (G.Adj x)).card ≤ r) ⊆ A := fun x hx =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, by have := (Finset.mem_filter.mp hx).2; omega⟩
    have := Finset.card_le_card hsub; omega
  obtain ⟨X, hXA, hXc⟩ := Finset.exists_subset_card_eq hA_ge3
  have hXS : X ⊆ S := Finset.Subset.trans hXA (Finset.filter_subset _ S)
  obtain ⟨a, haX, b, hbX, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < X.card)
  obtain ⟨c, hcX⟩ := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hbX⟩),
      Finset.card_erase_of_mem haX, hXc]; omega : 0 < ((X.erase a).erase b).card)
  have hca : c ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hcX)
  have hcb : c ≠ b := Finset.ne_of_mem_erase hcX
  have hcX' : c ∈ X := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hcX)
  have hXeq_abc : X = {a, b, c} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · rw [Finset.card_insert_of_notMem (by simp [hab, hca.symm]), Finset.card_pair hcb.symm, hXc]
  have hdeg_le3 : ∀ x ∈ X, (I.filter (G.Adj x)).card ≤ 3 := fun x hx => (Finset.mem_filter.mp (hXA hx)).2
  have hnot_both2 : ∀ p ∈ X, ∀ q ∈ X, p ≠ q →
      (I.filter (G.Adj p)).card = 2 → (I.filter (G.Adj q)).card = 3 := by
    intro p hp q hq hpq hpd
    have hqge := hdegS_ge2 q (hXS hq)
    have hqle := hdeg_le3 q hq
    by_contra hne3
    have hqd : (I.filter (G.Adj q)).card = 2 := by omega
    have hsub : ({p, q} : Finset α) ⊆ S.filter (fun x => (I.filter (G.Adj x)).card = 2) := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hXS hp, hpd⟩
      · exact Finset.mem_filter.mpr ⟨hXS hq, hqd⟩
    have := Finset.card_le_card hsub; rw [Finset.card_pair hpq] at this; omega
  have hex_ord : ∃ x₁ x₂ x₃ : α, x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧ X = {x₁, x₂, x₃} ∧
      (I.filter (G.Adj x₁)).card = 3 ∧ (I.filter (G.Adj x₂)).card = 3 ∧
      2 ≤ (I.filter (G.Adj x₃)).card := by
    by_cases ha2 : (I.filter (G.Adj a)).card = 2
    · exact ⟨b, c, a, hcb.symm, hab.symm, hca, by rw [hXeq_abc]; ext z; simp; tauto,
        hnot_both2 a haX b hbX hab ha2, hnot_both2 a haX c hcX' hca.symm ha2, by omega⟩
    · by_cases hb2 : (I.filter (G.Adj b)).card = 2
      · exact ⟨a, c, b, hca.symm, hab, hcb, by rw [hXeq_abc]; ext z; simp; tauto,
          hnot_both2 b hbX a haX hab.symm hb2, hnot_both2 b hbX c hcX' hcb.symm hb2, by omega⟩
      · exact ⟨a, b, c, hab, hca.symm, hcb.symm, hXeq_abc,
          by have := hdegS_ge2 a (hXS haX); have := hdeg_le3 a haX; omega,
          by have := hdegS_ge2 b (hXS hbX); have := hdeg_le3 b hbX; omega,
          hdegS_ge2 c (hXS hcX')⟩
  obtain ⟨x₁, x₂, x₃, hx12, hx13, hx23, hXeq, hx₁d, hx₂d, hx₃d⟩ := hex_ord
  have hx₁S : x₁ ∈ S := hXS (by rw [hXeq]; simp)
  have hx₂S : x₂ ∈ S := hXS (by rw [hXeq]; simp)
  have hx₃S : x₃ ∈ S := hXS (by rw [hXeq]; simp)
  set Y := S \ X
  have hYc : Y.card = 4 := by rw [Finset.card_sdiff_of_subset hXS, hXc, hSc]
  have hY_ge4 : ∀ y ∈ Y, 4 ≤ (I.filter (G.Adj y)).card := by
    have hdefY : ∑ y ∈ Y, (5 - (I.filter (G.Adj y)).card) ≤ 1 := by
      have hsplit : ∑ x ∈ S, (5 - (I.filter (G.Adj x)).card) =
          (∑ x ∈ X, (5 - (I.filter (G.Adj x)).card)) + ∑ y ∈ Y, (5 - (I.filter (G.Adj y)).card) := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hXS]
      have hXdef : 6 ≤ ∑ x ∈ X, (5 - (I.filter (G.Adj x)).card) := by
        calc 6 = X.card * 2 := by rw [hXc]
          _ = ∑ _x ∈ X, 2 := by simp
          _ ≤ ∑ x ∈ X, (5 - (I.filter (G.Adj x)).card) :=
              Finset.sum_le_sum (fun x hx => by have := hdeg_le3 x hx; omega)
      omega
    intro y hy
    have h1 := Finset.single_le_sum (f := fun z => 5 - (I.filter (G.Adj z)).card)
      (fun _ _ => Nat.zero_le _) hy
    omega
  set U := I.filter (fun u => ∃ x ∈ X, G.Adj x u)
  have hUI : U ⊆ I := Finset.filter_subset _ I
  have hU_ge3 : 3 ≤ U.card := by
    have hsub : I.filter (G.Adj x₁) ⊆ U := fun u hu =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, x₁, by rw [hXeq]; simp, (Finset.mem_filter.mp hu).2⟩
    have := Finset.card_le_card hsub; omega
  by_cases hU3 : U.card = 3
  · -- Subcase 3a: `|N_I(X)| = 3` → 6-vertex prefix + complete `K_{4, 4}` on `(Y, I \ U)`!
    have hx₁U : I.filter (G.Adj x₁) = U :=
      Finset.eq_of_subset_of_card_le
        (fun u hu => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, x₁, by rw [hXeq]; simp,
          (Finset.mem_filter.mp hu).2⟩) (by omega)
    have hx₂U : I.filter (G.Adj x₂) = U :=
      Finset.eq_of_subset_of_card_le
        (fun u hu => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, x₂, by rw [hXeq]; simp,
          (Finset.mem_filter.mp hu).2⟩) (by omega)
    have hx₃U : I.filter (G.Adj x₃) ⊆ U := fun u hu =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, x₃, by rw [hXeq]; simp,
        (Finset.mem_filter.mp hu).2⟩
    obtain ⟨u₂, hu₂, u₃, hu₃, hu23⟩ := Finset.one_lt_card.mp (by omega : 1 < (I.filter (G.Adj x₃)).card)
    have hu₂U : u₂ ∈ U := hx₃U hu₂
    have hu₃U : u₃ ∈ U := hx₃U hu₃
    have hu₂I : u₂ ∈ I := (Finset.mem_filter.mp hu₂).1
    have hu₃I : u₃ ∈ I := (Finset.mem_filter.mp hu₃).1
    have hx₃u₂ : G.Adj x₃ u₂ := (Finset.mem_filter.mp hu₂).2
    have hx₃u₃ : G.Adj x₃ u₃ := (Finset.mem_filter.mp hu₃).2
    obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu23.symm, hu₃U⟩),
        Finset.card_erase_of_mem hu₂U, hU3]; omega : 0 < ((U.erase u₂).erase u₃).card)
    have hu12 : u₁ ≠ u₂ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hu₁)
    have hu13 : u₁ ≠ u₃ := Finset.ne_of_mem_erase hu₁
    have hu₁U : u₁ ∈ U := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu₁)
    have hu₁I : u₁ ∈ I := hUI hu₁U
    have hx₁u₁ : G.Adj x₁ u₁ := (Finset.mem_filter.mp (hx₁U.symm ▸ hu₁U)).2
    have hx₂u₁ : G.Adj x₂ u₁ := (Finset.mem_filter.mp (hx₂U.symm ▸ hu₁U)).2
    have hx₂u₂ : G.Adj x₂ u₂ := (Finset.mem_filter.mp (hx₂U.symm ▸ hu₂U)).2
    have hUeq : U = {u₁, u₂, u₃} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> assumption
      · rw [Finset.card_insert_of_notMem (by simp [hu12, hu13]), Finset.card_pair hu23, hU3]
    set I' := I \ U
    have hI'c : I'.card = 4 := by rw [Finset.card_sdiff_of_subset hUI, hU3, hIc]
    have hcomp : ∀ y ∈ Y, ∀ u ∈ I', G.Adj y u := by
      intro y hy u hu
      have huI := (Finset.mem_sdiff.mp hu).1
      have huNU := (Finset.mem_sdiff.mp hu).2
      have hdegY : (Y.filter (G.Adj u)).card = 4 := by
        have h1 := go26_card_filter_sdiff_eq_of_not_adj S X u (fun b hb h =>
          huNU (Finset.mem_filter.mpr ⟨huI, b, hb, h.symm⟩))
        change (Y.filter (G.Adj u)).card = (S.filter (G.Adj u)).card at h1
        have h2 := hdegI u huI
        have h3 := Finset.card_filter_le Y (G.Adj u)
        omega
      have heqY : Y.filter (G.Adj u) = Y :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ Y) (by omega)
      exact (Finset.mem_filter.mp (heqY.symm ▸ hy)).2.symm
    have hham' : HasBipHamCycle 4 (X := ↥Y) (Y := ↥I') (fun x y => G.Adj x.1 y.1) := by
      let f : Fin 4 ≃ ↥Y := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hYc])).symm
      let g : Fin 4 ≃ ↥I' := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hI'c])).symm
      exact ⟨f, g, fun i => ⟨hcomp _ (f i).2 _ (g i).2, hcomp _ (f (finNext i)).2 _ (g i).2⟩⟩
    have hu₃Y_pos : 0 < (Y.filter (G.Adj u₃)).card := by
      have h1 := go26_card_filter_sdiff_ge (G := G) S X u₃
      rw [hXc] at h1
      change (S.filter (G.Adj u₃)).card - 3 ≤ (Y.filter (G.Adj u₃)).card at h1
      have := hdegI u₃ hu₃I; omega
    obtain ⟨y₁, hy₁⟩ := Finset.card_pos.mp hu₃Y_pos
    have hP₀nd : ([x₁, u₁, x₂, u₂, x₃, u₃] : List α).Nodup :=
      go26_nodup_six_bipartite hdisj hx₁S hx₂S hx₃S hu₁I hu₂I hu₃I hx12 hx13 hx23 hu12 hu13 hu23
    have hP₀ch : ([x₁, u₁, x₂, u₂, x₃, u₃] : List α).IsChain G.Adj := by
      simp [hx₁u₁, hx₂u₁.symm, hx₂u₂, hx₃u₂.symm, hx₃u₃]
    exact go26_hamPath_of_prefix_and_bipHamCycle hdisj hcov hXS hUI
      (P₀ := [x₁, u₁, x₂, u₂, x₃, u₃]) (List.cons_ne_nil _ _) hP₀nd hP₀ch
      (fun v => by rw [hXeq, hUeq]; exact go26_mem_six_iff v) (by omega) hham'
      (Finset.mem_filter.mp hy₁).1 (by simpa using (Finset.mem_filter.mp hy₁).2)
  · exact go26_k4_m7_case3b hdisj hcov hSc hIc hXS hUI hx12 hXeq hx₁S hx₂S hx₁d hx₂d hx₃d
      hdegI hY_ge4 hYc (fun u hu => (Finset.mem_filter.mp hu).2) (by omega)

/-- **Regime 3 (`k = 4`, `m = 7`)**:
Resolves the boundary case `κ = 4, |S| = |I| = 7` (order 14 = `2κ + 6`) for arbitrary `G[S]`! -/
private lemma go26_balanced_indep_k4_m7 [Nontrivial α]
    {G : SimpleGraph α} {S I : Finset α}
    (hdisj : Disjoint S I) (hcov : S ∪ I = Finset.univ)
    (hSc : S.card = 7) (hIc : I.card = 7)
    (hdegI : open scoped Classical in ∀ u ∈ I, 4 ≤ (S.filter (G.Adj u)).card)
    (hdegS_ub : open scoped Classical in ∀ x ∈ S, (I.filter (G.Adj x)).card ≤ 5)
    (hdegS_lb : open scoped Classical in ∀ x ∈ S, 1 ≤ (I.filter (G.Adj x)).card)
    (hdef : open scoped Classical in ∑ x ∈ S, (5 - (I.filter (G.Adj x)).card) ≤ 7) :
    HasHamiltonianPath G := by
  classical
  by_cases hex1 : ∃ x₀ ∈ S, (I.filter (G.Adj x₀)).card = 1
  · obtain ⟨x₀, hx₀S, hx₀d1⟩ := hex1
    exact go26_k4_m7_case1 hdisj hcov hSc hIc hdegI hdegS_ub hdef hx₀S hx₀d1
  · push Not at hex1
    have hdegS_ge2 : ∀ x ∈ S, 2 ≤ (I.filter (G.Adj x)).card := by
      intro x hx; have := hdegS_lb x hx; have := hex1 x hx; omega
    by_cases h2ge2 : 2 ≤ (S.filter (fun x => (I.filter (G.Adj x)).card = 2)).card
    · obtain ⟨x₁, hx₁2, x₂, hx₂2, hx12⟩ := Finset.one_lt_card.mp (by omega :
        1 < (S.filter (fun x => (I.filter (G.Adj x)).card = 2)).card)
      exact go26_k4_m7_case2 hdisj hcov hSc hIc hdegI hdegS_ub hdef
        (Finset.mem_filter.mp hx₁2).1 (Finset.mem_filter.mp hx₂2).1 hx12
        (Finset.mem_filter.mp hx₁2).2 (Finset.mem_filter.mp hx₂2).2
    · exact go26_k4_m7_case3 hdisj hcov hSc hIc hdegI hdegS_ge2 (by omega) hdef

/-! ### Section 3: Public Headline Theorems -/

/-- **ALL-`κ` BALANCED-PARTITION GENERAL-GRAPH TRACEABILITY (`wow199_traceable_of_balanced_indep`)**:
For **every** finite connected graph `G` (`|V| ≥ 2`) with `largestInducedTreeSize G - 2 ≤ κ(G)`
and every independent set `I` with `2 * |I| = |V|` satisfying either `κ ≤ 3`, `(κ = 4 ∧ |I| ≤ 7)`,
or `(5 ≤ κ ∧ |I| ≤ 2 * κ - 2)`, `G` has a Hamiltonian path — with **arbitrary** induced subgraph
on `V \ I`! -/
theorem wow199_traceable_of_balanced_indep [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (I : Finset α) (hIind : G.IsIndepSet (I : Set α))
    (hbal : 2 * I.card = Fintype.card α)
    (hbound : vertexConnectivity G ≤ 3 ∨
      (vertexConnectivity G = 4 ∧ I.card ≤ 7) ∨
      (5 ≤ vertexConnectivity G ∧ I.card ≤ 2 * vertexConnectivity G - 2)) :
    HasHamiltonianPath G := by
  classical
  set k := vertexConnectivity G
  by_cases hk3 : k ≤ 3
  · exact go26_k_le_3_traceable G hconn hκ hk3
  · have hk4 : 4 ≤ k := by omega
    by_cases hsmall : I.card ≤ k + 2
    · exact wow199_traceable_of_card_le_two_kappa_add_five G hconn hκ (by omega)
    · have hmlo : k + 3 ≤ I.card := by omega
      have htree : largestInducedTreeSize G ≤ k + 2 := by omega
      set S : Finset α := Finset.univ \ I
      have hdisj : Disjoint S I := Finset.sdiff_disjoint
      have hcov : S ∪ I = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ I)
      have hSI_sum : S.card + I.card = Fintype.card α := by
        rw [← Finset.card_union_of_disjoint hdisj, hcov, Finset.card_univ]
      set m := I.card
      have hSc : S.card = m := by omega
      -- Step 1: Every `u ∈ I` has `k ≤ deg_S(u)`.
      have hdegI : ∀ u ∈ I, k ≤ (S.filter (G.Adj u)).card := by
        intro u hu
        set Nu := S.filter (G.Adj u)
        by_contra hlt
        have hconnNu : (G.induce ((Nu : Set α)ᶜ)).Connected :=
          connected_induce_compl_of_card_lt_vertexConnectivity (by omega)
        have hunotNu : u ∉ Nu := fun h => G.loopless.irrefl u (Finset.mem_filter.mp h).2
        obtain ⟨v, hvI, hvu⟩ : ∃ v ∈ I, v ≠ u := by
          obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hu]; omega : 0 < (I.erase u).card)
          exact ⟨v, Finset.mem_of_mem_erase hv, Finset.ne_of_mem_erase hv⟩
        have hvnotNu : v ∉ Nu := fun h => Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp h).1 hvI
        obtain ⟨w⟩ := hconnNu.preconnected ⟨u, hunotNu⟩ ⟨v, hvnotNu⟩
        cases w with
        | nil => exact hvu rfl
        | @cons _ z _ huz _ =>
          have hzS : z.1 ∈ S := by
            rw [Finset.mem_sdiff]
            refine ⟨Finset.mem_univ _, fun hzI => hIind hu hzI (G.ne_of_adj huz) huz⟩
          exact z.2 (Finset.mem_filter.mpr ⟨hzS, huz⟩)
      -- Step 2: Every `x ∈ S` has `deg_I(x) ≤ k + 1` (star tree `{x} ∪ N_I(x)`).
      have hdegS_ub : ∀ x ∈ S, (I.filter (G.Adj x)).card ≤ k + 1 := by
        intro x hx
        set Nx := I.filter (G.Adj x)
        have hxnotNx : x ∉ Nx := fun h => Finset.disjoint_left.mp hdisj hx (Finset.mem_filter.mp h).1
        have hT : (G.induce ((insert x Nx : Finset α) : Set α)).IsTree := by
          have h1 := isTree_induce_union_leaves (isTree_induce_singleton G x)
            (Finset.mem_singleton_self x) (Finset.disjoint_singleton_right.mpr hxnotNx)
            (fun v hv => (Finset.mem_filter.mp hv).2)
            (fun _ _ w hw _ => Finset.mem_singleton.mp hw)
            (hIind.mono (fun v hv => (Finset.mem_filter.mp hv).1))
          rwa [Finset.singleton_union] at h1
        have hle := card_le_largestInducedTreeSize hT
        rw [Finset.card_insert_of_notMem hxnotNx] at hle
        omega
      -- Step 3: Every `x ∈ S` has `1 ≤ deg_I(x)` (else deleting `S.erase x` violates `universal_toughness`).
      have hdegS_lb : ∀ x ∈ S, 1 ≤ (I.filter (G.Adj x)).card := by
        intro x hx
        by_contra hlt
        have h0 : I.filter (G.Adj x) = ∅ := Finset.card_eq_zero.mp (by omega)
        let S' := S.erase x
        have hut := (universal_toughness G hconn hκ S').1
        let H := G.induce ((S' : Set α)ᶜ)
        change Nat.card H.ConnectedComponent ≤ S'.card + 1 at hut
        have : Finite H.ConnectedComponent := Finite.of_surjective H.connectedComponentMk Quot.exists_rep
        let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
        have hxNI : x ∉ I := Finset.disjoint_left.mp hdisj hx
        have hnotS' : ∀ v ∈ insert x I, v ∉ S' := by
          intro v hv hvS'
          rcases Finset.mem_insert.mp hv with rfl | hvI
          · exact (Finset.ne_of_mem_erase hvS') rfl
          · exact Finset.disjoint_left.mp hdisj (Finset.mem_of_mem_erase hvS') hvI
        have hind_xI : G.IsIndepSet ((insert x I : Finset α) : Set α) := by
          intro a ha b hb hab hadj
          rcases Finset.mem_insert.mp ha with rfl | haI <;> rcases Finset.mem_insert.mp hb with rfl | hbI
          · exact hab rfl
          · exact Finset.notMem_empty b (h0 ▸ Finset.mem_filter.mpr ⟨hbI, hadj⟩)
          · exact Finset.notMem_empty a (h0 ▸ Finset.mem_filter.mpr ⟨haI, hadj.symm⟩)
          · exact hIind haI hbI hab hadj
        let f : ↥(insert x I) → H.ConnectedComponent := fun u => H.connectedComponentMk ⟨u.1, hnotS' u.1 u.2⟩
        have hf_inj : Function.Injective f := by
          rintro ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ heq
          obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact heq
          cases w with
          | nil => exact Subtype.ext rfl
          | @cons _ z _ huz _ =>
            have hz_in : z.1 ∈ insert x I := by
              have hzUI : z.1 ∈ S ∪ I := hcov.symm ▸ Finset.mem_univ z.1
              rcases Finset.mem_union.mp hzUI with hzS | hzI
              · by_cases hzx : z.1 = x
                · exact Finset.mem_insert.mpr (Or.inl hzx)
                · exact (z.2 (Finset.mem_erase.mpr ⟨hzx, hzS⟩)).elim
              · exact Finset.mem_insert_of_mem hzI
            exact (hind_xI hu₁ hz_in (G.ne_of_adj huz) huz).elim
        have hle := Fintype.card_le_of_injective f hf_inj
        rw [Fintype.card_coe, Finset.card_insert_of_notMem hxNI, ← Nat.card_eq_fintype_card] at hle
        have hS'c : S'.card = m - 1 := by rw [Finset.card_erase_of_mem hx, hSc]
        omega
      -- Step 4: Total deficit `∑ x ∈ S, (k + 1 - deg_I(x)) ≤ m`.
      have hdef : ∑ x ∈ S, (k + 1 - (I.filter (G.Adj x)).card) ≤ m := by
        have hedge_eq : ∑ u ∈ I, (S.filter (G.Adj u)).card = ∑ x ∈ S, (I.filter (G.Adj x)).card := by
          calc ∑ u ∈ I, (S.filter (G.Adj u)).card
              = ∑ u ∈ I, ∑ x ∈ S, (if G.Adj u x then 1 else 0) :=
                Finset.sum_congr rfl (fun u _ => Finset.card_filter _ _)
            _ = ∑ x ∈ S, ∑ u ∈ I, (if G.Adj u x then 1 else 0) := Finset.sum_comm
            _ = ∑ x ∈ S, ∑ u ∈ I, (if G.Adj x u then 1 else 0) :=
                Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun u _ => by simp only [G.adj_comm]))
            _ = ∑ x ∈ S, (I.filter (G.Adj x)).card :=
                Finset.sum_congr rfl (fun x _ => (Finset.card_filter _ _).symm)
        have hsum_ge : m * k ≤ ∑ x ∈ S, (I.filter (G.Adj x)).card := by
          rw [← hedge_eq]
          calc m * k = ∑ _u ∈ I, k := by simp [m]
            _ ≤ ∑ u ∈ I, (S.filter (G.Adj u)).card := Finset.sum_le_sum hdegI
        have hadd : (∑ x ∈ S, (k + 1 - (I.filter (G.Adj x)).card)) +
            (∑ x ∈ S, (I.filter (G.Adj x)).card) = m * (k + 1) := by
          rw [← Finset.sum_add_distrib]
          calc ∑ x ∈ S, ((k + 1 - (I.filter (G.Adj x)).card) + (I.filter (G.Adj x)).card)
              = ∑ _x ∈ S, (k + 1) := Finset.sum_congr rfl (fun x hx => Nat.sub_add_cancel (hdegS_ub x hx))
            _ = m * (k + 1) := by simp [hSc]
        nlinarith
      -- Dispatch Regime 3 (`k = 4, m = 7`) vs Regimes 1 & 2 (`k ≥ 5, k + 3 ≤ m ≤ 2k - 2`)!
      rcases hbound with hk3' | ⟨hk4eq, hm7⟩ | ⟨hk5, hmhi⟩
      · omega
      · have hmeq7 : m = 7 := by omega
        rw [hk4eq] at hdegI hdegS_ub hdef
        exact go26_balanced_indep_k4_m7 hdisj hcov (hSc.trans hmeq7) hmeq7 hdegI hdegS_ub hdegS_lb
          (hmeq7 ▸ hdef)
      · exact go26_balanced_indep_ge5 hdisj hcov hSc rfl hk5 hmlo hmhi hdegI hdegS_ub hdegS_lb hdef

/-- **ALL-`κ` ORDER THRESHOLD `|V(G)| ≤ 2κ(G) + 6` (`wow199_traceable_of_card_le_two_kappa_add_six`)**:
For **every** `κ(G) ≥ 1`, every finite connected graph `G` (`|V| ≥ 2`) with
`largestInducedTreeSize G - 2 ≤ vertexConnectivity G` and `|V(G)| ≤ 2 * κ(G) + 6` has a
Hamiltonian path — strictly beating Jung's sharp 1-tough-join threshold `2κ + 5`! -/
theorem wow199_traceable_of_card_le_two_kappa_add_six [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hcard : Fintype.card α ≤ 2 * vertexConnectivity G + 6) :
    HasHamiltonianPath G := by
  classical
  set k := vertexConnectivity G
  by_cases hk3 : k ≤ 3
  · exact go26_k_le_3_traceable G hconn hκ hk3
  · by_cases hle5 : Fintype.card α ≤ 2 * k + 5
    · exact wow199_traceable_of_card_le_two_kappa_add_five G hconn hκ hle5
    · have hk4 : 4 ≤ k := by omega
      have hcard_eq : Fintype.card α = 2 * k + 6 := by omega
      by_cases hα : ∀ I : Finset α, G.IsIndepSet (I : Set α) → I.card ≤ k + 2
      · exact wow199_traceable_of_alpha_le_kappa_add_two G (by omega) hκ hα
      · push Not at hα
        obtain ⟨I, hIind, hIgt⟩ := hα
        let S : Finset α := Finset.univ \ I
        have hut := (universal_toughness G hconn hκ S).1
        let H := G.induce ((S : Set α)ᶜ)
        have : Finite H.ConnectedComponent := Finite.of_surjective H.connectedComponentMk Quot.exists_rep
        let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
        have hI_compl : ∀ u ∈ I, u ∉ S := fun u hu hS => (Finset.mem_sdiff.mp hS).2 hu
        let f : ↥I → H.ConnectedComponent := fun u => H.connectedComponentMk ⟨u.1, hI_compl u.1 u.2⟩
        have hf_inj : Function.Injective f := by
          rintro ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ heq
          obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact heq
          cases w with
          | nil => exact Subtype.ext rfl
          | @cons _ z _ huz _ =>
            have hzI : z.1 ∈ I := by
              by_contra hznotI
              exact z.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hznotI⟩)
            exact (hIind hu₁ hzI (G.ne_of_adj huz) huz).elim
        have hcardI_le : I.card ≤ Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent := by
          change I.card ≤ Nat.card H.ConnectedComponent
          rw [Nat.card_eq_fintype_card, ← Fintype.card_coe I]
          exact Fintype.card_le_of_injective f hf_inj
        have hScard : S.card + I.card = Fintype.card α := by
          rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
            Finset.sdiff_union_of_subset (Finset.subset_univ I), Finset.card_univ]
        have hIeq : I.card = k + 3 := by omega
        have hbal : 2 * I.card = Fintype.card α := by omega
        have hbound : k ≤ 3 ∨ (k = 4 ∧ I.card ≤ 7) ∨ (5 ≤ k ∧ I.card ≤ 2 * k - 2) := by
          by_cases hk4eq : k = 4
          · exact Or.inr (Or.inl ⟨hk4eq, by omega⟩)
          · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
        exact wow199_traceable_of_balanced_indep G hconn hκ I hIind hbal hbound

end GeneralOrder2k6

end WOW199
