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
public import WOW199.NonCliquePlotkinSharpness
public import WOW199.SplitTraceable
public import WOW199.ClawFreeP5Free
public import WOW199.ClawTraceable
public import WOW199.K3Main
public import WOW199.GeneralOrderAndTightScattering
public import WOW199.GeneralOrder2k6

/-!
# Balanced-Partition Upgrades (`κ = 5, |I| = 9` and `κ = 4, |I| = 8`) & All-`κ` Transfer Thresholds

This module establishes the unconditional Stage 6 balanced-partition traceability upgrades for
arbitrary finite connected graphs satisfying WOWII Conjecture 199 (`tree(G) - 2 ≤ κ(G)`):

1. **`balanced_strict_hall_expansion`** (*All-`κ` Strict Hall Expansion*):
   For every connected WOWII #199 graph `G` with a balanced independent set `I` (`2 * |I| = |V|`,
   `|I| ≤ 2 * κ(G)`), every `X ⊆ V \ I` with `2 ≤ |X| < |I|` satisfies `|X| + 1 ≤ |N_I(X)|`.
2. **`wow199_traceable_of_balanced_indep_k5_m9`**:
   Unconditional traceability for `κ(G) = 5`, `|I| = 9`, `|V| = 18` (arbitrary `G[V \ I]`).
3. **`wow199_traceable_of_balanced_indep_k4_m8`**:
   Unconditional traceability for `κ(G) = 4`, `|I| = 8`, `|V| = 16` (arbitrary `G[V \ I]`),
   combining `balanced_strict_hall_expansion`, a unified Longest-Path Bipartite Dirac theorem for
   all `∀ x ∈ S, 3 ≤ deg_I(x)`, and short Bondy–Chvátal peels for low-degree regimes.
4. **`wow199_traceable_of_balanced_indep_extended`**:
   Unified all-`κ` headline theorem covering `κ ≤ 3`, `(κ = 4 ∧ |I| ≤ 8)`, `(κ = 5 ∧ |I| ≤ 9)`,
   and `(6 ≤ κ ∧ |I| ≤ 2 * κ - 2)`.
5. **`wow199_traceable_of_card_le_two_kappa_add_seven_of_alpha_le_add_three`** and
   **`wow199_traceable_of_card_le_two_kappa_add_eight_of_alpha_le_add_three`**:
   All-`κ` order-threshold transfer theorems reducing `|V| ≤ 2κ + 7` and `|V| ≤ 2κ + 8` to
   `α(G) ≤ κ(G) + 3`.
-/

@[expose] public section

namespace WOW199

open SimpleGraph

section BalancedIndepUpgrades

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ### Section 1: Bipartite Infrastructure, Peel Wrappers, and Strict Hall Expansion -/

private def biu_rotEquiv {m : ℕ} (hm : 0 < m) (c : Fin m) : Fin m ≃ Fin m where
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

private lemma biu_rotEquiv_finNext {m : ℕ} (hm : 0 < m) (c j : Fin m) :
    biu_rotEquiv hm c (finNext j) = finNext (biu_rotEquiv hm c j) := by
  apply Fin.ext; dsimp [biu_rotEquiv, finNext]
  rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]

private lemma biu_isBipHamCycle_rot {X Y : Type*} {m : ℕ} (hm : 0 < m)
    {B : X → Y → Prop} {f : Fin m ≃ X} {g : Fin m ≃ Y}
    (hcyc : IsBipHamCycle B f g) (c : Fin m) :
    IsBipHamCycle B ((biu_rotEquiv hm c).trans f) ((biu_rotEquiv hm c).trans g) := by
  intro j
  have h := hcyc (biu_rotEquiv hm c j)
  refine ⟨h.1, ?_⟩
  change B (f (biu_rotEquiv hm c (finNext j))) (g (biu_rotEquiv hm c j))
  rw [biu_rotEquiv_finNext]
  exact h.2

omit [Fintype α] in
private lemma biu_chain_of_bipHamCycle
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

private lemma biu_hamPath_of_bipHamCycle [Nonempty α]
    {G : SimpleGraph α} {S I : Finset α}
    (hdisj : Disjoint S I) (hcov : S ∪ I = Finset.univ)
    {m : ℕ} (hm1 : 1 ≤ m)
    (hham : HasBipHamCycle m (X := ↥S) (Y := ↥I) (fun x y => G.Adj x.1 y.1)) :
    HasHamiltonianPath G := by
  obtain ⟨f, g, hcyc⟩ := hham
  obtain ⟨Q, _, hQnd, hQch, _, hQmem⟩ := biu_chain_of_bipHamCycle hdisj hm1 hcyc
  exact hasHamiltonianPath_of_chain Q hQnd hQch (fun v => (hQmem v).mpr (hcov.symm ▸ Finset.mem_univ v))

private lemma biu_hamPath_of_prefix_and_bipHamCycle [Nonempty α]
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
  have hcyc' := biu_isBipHamCycle_rot (by omega : 0 < m') hcyc c
  have hdisj' : Disjoint (S \ S₀) (I \ I₀) := hdisj.mono Finset.sdiff_subset Finset.sdiff_subset
  obtain ⟨Q, hQne, hQnd, hQch, hQhead, hQmem⟩ := biu_chain_of_bipHamCycle hdisj' hm' hcyc'
  have hQhead_eq : Q.head hQne = y := by
    rw [hQhead]
    change (f (biu_rotEquiv (by omega) c ⟨0, by omega⟩)).1 = y
    have h0 : biu_rotEquiv (by omega) c ⟨0, by omega⟩ = c :=
      Fin.ext (by simp [biu_rotEquiv, Nat.mod_eq_of_lt c.2])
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
private lemma biu_sub_degX_eq {G : SimpleGraph α} {S' I' : Finset α} (x : ↥S') :
    open scoped Classical in
    (Finset.univ.filter (fun y : ↥I' => G.Adj x.1 y.1)).card = (I'.filter (G.Adj x.1)).card := by
  classical
  refine Finset.card_bij (fun y _ => y.1)
    (fun y hy => Finset.mem_filter.mpr ⟨y.2, (Finset.mem_filter.mp hy).2⟩)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun u hu => ⟨⟨u, (Finset.mem_filter.mp hu).1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩, rfl⟩)

omit [Fintype α] [DecidableEq α] in
private lemma biu_sub_degY_eq {G : SimpleGraph α} {S' I' : Finset α} (y : ↥I') :
    open scoped Classical in
    (Finset.univ.filter (fun x : ↥S' => G.Adj x.1 y.1)).card = (S'.filter (G.Adj y.1)).card := by
  classical
  refine Finset.card_bij (fun x _ => x.1)
    (fun x hx => Finset.mem_filter.mpr ⟨x.2, (Finset.mem_filter.mp hx).2.symm⟩)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.symm⟩, rfl⟩)

omit [Fintype α] [DecidableEq α] in
private lemma biu_sub_cntX_eq {G : SimpleGraph α} {S' I' : Finset α} (r : ℕ) :
    open scoped Classical in
    (Finset.univ.filter (fun x : ↥S' => (Finset.univ.filter (fun y : ↥I' => G.Adj x.1 y.1)).card ≤ r)).card =
      (S'.filter (fun x => (I'.filter (G.Adj x)).card ≤ r)).card := by
  classical
  refine Finset.card_bij (fun x _ => x.1)
    (fun x hx => by
      have h := (Finset.mem_filter.mp hx).2
      rw [biu_sub_degX_eq] at h
      exact Finset.mem_filter.mpr ⟨x.2, h⟩)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [biu_sub_degX_eq]; exact (Finset.mem_filter.mp hx).2⟩, rfl⟩)

omit [Fintype α] [DecidableEq α] in
private lemma biu_sub_cntY_eq {G : SimpleGraph α} {S' I' : Finset α} (q : ℕ) :
    open scoped Classical in
    (Finset.univ.filter (fun y : ↥I' => (Finset.univ.filter (fun x : ↥S' => G.Adj x.1 y.1)).card ≤ q)).card =
      (I'.filter (fun u => (S'.filter (G.Adj u)).card ≤ q)).card := by
  classical
  refine Finset.card_bij (fun y _ => y.1)
    (fun y hy => by
      have h := (Finset.mem_filter.mp hy).2
      rw [biu_sub_degY_eq] at h
      exact Finset.mem_filter.mpr ⟨y.2, h⟩)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun u hu => ⟨⟨u, (Finset.mem_filter.mp hu).1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [biu_sub_degY_eq]; exact (Finset.mem_filter.mp hu).2⟩, rfl⟩)

omit [Fintype α] in
private lemma biu_bipHamCycle_of_finset_chvatal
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
  rw [biu_sub_cntX_eq] at hX
  rw [biu_sub_cntY_eq] at hY
  exact hchv r q hr hq hrq ⟨hX, hY⟩

omit [Fintype α] in
private lemma biu_card_filter_sdiff_ge {G : SimpleGraph α} (A B : Finset α) (x : α) :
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
private lemma biu_card_filter_sdiff_add {G : SimpleGraph α} {A B : Finset α}
    (hBA : B ⊆ A) (x : α) :
    open scoped Classical in
    ((A \ B).filter (G.Adj x)).card + (B.filter (G.Adj x)).card = (A.filter (G.Adj x)).card := by
  classical
  rw [← Finset.card_union_of_disjoint (Finset.sdiff_disjoint.mono
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
    ← Finset.filter_union, Finset.sdiff_union_of_subset hBA]

omit [Fintype α] in
private lemma biu_card_filter_sdiff_eq_of_not_adj {G : SimpleGraph α} (A B : Finset α) (x : α)
    (hno : ∀ b ∈ B, ¬G.Adj x b) :
    open scoped Classical in
    ((A \ B).filter (G.Adj x)).card = (A.filter (G.Adj x)).card := by
  classical
  congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_sdiff]
  exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, fun huB => hno u huB h2⟩, h2⟩⟩

omit [Fintype α] in
private lemma biu_sdiff_pair_eq (A : Finset α) (a b : α) :
    A \ {a, b} = (A \ {b}) \ {a} := by
  ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨hA, hnot⟩ => ⟨⟨hA, fun h => hnot (Or.inr h)⟩, fun h => hnot (Or.inl h)⟩,
    fun ⟨⟨hA, hb⟩, ha⟩ => ⟨hA, fun h => h.elim ha hb⟩⟩

omit [Fintype α] in
private lemma biu_sdiff_triple_eq1 (A : Finset α) (a b c : α) :
    A \ {a, b, c} = (A \ {a}) \ {b, c} := by
  ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨hA, hnot⟩ => ⟨⟨hA, fun h => hnot (Or.inl h)⟩, fun h => hnot (Or.inr h)⟩,
    fun ⟨⟨hA, ha⟩, hbc⟩ => ⟨hA, fun h => h.elim ha hbc⟩⟩

omit [Fintype α] in
private lemma biu_sdiff_triple_eq3 (A : Finset α) (a b c : α) :
    A \ {a, b, c} = (A \ {c}) \ {a, b} := by
  ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨hA, hnot⟩ => ⟨⟨hA, fun h => hnot (Or.inr (Or.inr h))⟩,
      fun h => hnot (h.elim Or.inl (fun h2 => Or.inr (Or.inl h2)))⟩,
    fun ⟨⟨hA, hc⟩, hab⟩ => ⟨hA, fun h => h.elim (fun h1 => hab (Or.inl h1))
      (fun h2 => h2.elim (fun h3 => hab (Or.inr h3)) hc)⟩⟩

omit [Fintype α] in
private lemma biu_sdiff_triple_eq13 (A : Finset α) (a b c : α) :
    A \ {a, b, c} = (A \ {a, c}) \ {b} := by
  ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨hA, hnot⟩ => ⟨⟨hA, fun h => hnot (h.elim Or.inl (fun h2 => Or.inr (Or.inr h2)))⟩,
      fun h => hnot (Or.inr (Or.inl h))⟩,
    fun ⟨⟨hA, hac⟩, hb⟩ => ⟨hA, fun h => h.elim (fun h1 => hac (Or.inl h1))
      (fun h2 => h2.elim hb (fun h3 => hac (Or.inr h3)))⟩⟩

omit [Fintype α] [DecidableEq α] in
private lemma biu_sum_deg_eq {G : SimpleGraph α} (A B : Finset α) :
    open scoped Classical in
    ∑ x ∈ A, (B.filter (G.Adj x)).card = ∑ u ∈ B, (A.filter (G.Adj u)).card := by
  classical
  calc ∑ x ∈ A, (B.filter (G.Adj x)).card
      = ∑ x ∈ A, ∑ u ∈ B, (if G.Adj x u then 1 else 0) :=
        Finset.sum_congr rfl (fun _ _ => Finset.card_filter _ _)
    _ = ∑ u ∈ B, ∑ x ∈ A, (if G.Adj x u then 1 else 0) := Finset.sum_comm
    _ = ∑ u ∈ B, ∑ x ∈ A, (if G.Adj u x then 1 else 0) :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by simp only [G.adj_comm]))
    _ = ∑ u ∈ B, (A.filter (G.Adj u)).card :=
        Finset.sum_congr rfl (fun _ _ => (Finset.card_filter _ _).symm)

omit [Fintype α] [DecidableEq α] in
private lemma biu_exists_lt_of_sum_lt {β : Type*} {U : Finset β} {f : β → ℕ} {d : ℕ}
    (hlt : ∑ u ∈ U, f u < d * U.card) : ∃ u ∈ U, f u < d := by
  by_contra hall
  push Not at hall
  have hge : d * U.card ≤ ∑ u ∈ U, f u := by
    calc d * U.card = ∑ _u ∈ U, d := by simp [Nat.mul_comm]
      _ ≤ ∑ u ∈ U, f u := Finset.sum_le_sum hall
  omega

/-- 1-pair peel wrapper: peels `[x₁, u₁]` and runs Bondy–Chvátal on `(S \ {x₁}, I \ {u₁})`. -/
private lemma biu_hamPath_of_peel1 [Nonempty α]
    {G : SimpleGraph α} {S I : Finset α} {m : ℕ}
    (hdisj : Disjoint S I) (hcov : S ∪ I = Finset.univ)
    (hSc : S.card = m) (hIc : I.card = m) (hm3 : 3 ≤ m)
    {x₁ u₁ : α} (hx₁ : x₁ ∈ S) (hu₁ : u₁ ∈ I) (h1 : G.Adj x₁ u₁)
    (hlink : ∃ y ∈ S \ {x₁}, G.Adj u₁ y)
    (hchv : open scoped Classical in
      ∀ r q : ℕ, r < m - 1 → q < m - 1 → r + q ≤ m - 1 →
        ¬((m - 1) - q ≤ ((S \ {x₁}).filter (fun x => ((I \ {u₁}).filter (G.Adj x)).card ≤ r)).card ∧
          (m - 1) - r ≤ ((I \ {u₁}).filter (fun u => ((S \ {x₁}).filter (G.Adj u)).card ≤ q)).card)) :
    HasHamiltonianPath G := by
  have hS'c : (S \ {x₁}).card = m - 1 := by
    rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hx₁, hSc]
  have hI'c : (I \ {u₁}).card = m - 1 := by
    rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hu₁, hIc]
  have hham := biu_bipHamCycle_of_finset_chvatal (by omega) hS'c hI'c hchv
  obtain ⟨y, hy, huy⟩ := hlink
  exact biu_hamPath_of_prefix_and_bipHamCycle hdisj hcov
    (Finset.singleton_subset_iff.mpr hx₁) (Finset.singleton_subset_iff.mpr hu₁)
    (P₀ := [x₁, u₁]) (List.cons_ne_nil _ _) (by simp [h1.ne]) (by simp [h1])
    (fun v => by simp) (by omega) hham hy (by simpa using huy)

/-- 2-pair peel wrapper: peels `[x₁, u₁, x₂, u₂]` and runs Bondy–Chvátal on `(S \ {x₁, x₂}, I \ {u₁, u₂})`. -/
private lemma biu_hamPath_of_peel2 [Nonempty α]
    {G : SimpleGraph α} {S I : Finset α} {m : ℕ}
    (hdisj : Disjoint S I) (hcov : S ∪ I = Finset.univ)
    (hSc : S.card = m) (hIc : I.card = m) (hm4 : 4 ≤ m)
    {x₁ x₂ u₁ u₂ : α} (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S) (hx12 : x₁ ≠ x₂)
    (hu₁ : u₁ ∈ I) (hu₂ : u₂ ∈ I) (hu12 : u₁ ≠ u₂)
    (h1 : G.Adj x₁ u₁) (h2 : G.Adj x₂ u₁) (h3 : G.Adj x₂ u₂)
    (hlink : ∃ y ∈ S \ {x₁, x₂}, G.Adj u₂ y)
    (hchv : open scoped Classical in
      ∀ r q : ℕ, r < m - 2 → q < m - 2 → r + q ≤ m - 2 →
        ¬((m - 2) - q ≤ ((S \ {x₁, x₂}).filter (fun x => ((I \ {u₁, u₂}).filter (G.Adj x)).card ≤ r)).card ∧
          (m - 2) - r ≤ ((I \ {u₁, u₂}).filter (fun u => ((S \ {x₁, x₂}).filter (G.Adj u)).card ≤ q)).card)) :
    HasHamiltonianPath G := by
  have hSI : ∀ a ∈ S, ∀ b ∈ I, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hdisj ha (h ▸ hb)
  have hS0 : ({x₁, x₂} : Finset α) ⊆ S := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hI0 : ({u₁, u₂} : Finset α) ⊆ I := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hS'c : (S \ {x₁, x₂}).card = m - 2 := by
    rw [Finset.card_sdiff_of_subset hS0, Finset.card_pair hx12, hSc]
  have hI'c : (I \ {u₁, u₂}).card = m - 2 := by
    rw [Finset.card_sdiff_of_subset hI0, Finset.card_pair hu12, hIc]
  have hham := biu_bipHamCycle_of_finset_chvatal (by omega) hS'c hI'c hchv
  obtain ⟨y, hy, huy⟩ := hlink
  have hnd : ([x₁, u₁, x₂, u₂] : List α).Nodup := by
    simp [hSI x₁ hx₁ u₁ hu₁, hx12, hSI x₁ hx₁ u₂ hu₂,
      (hSI x₂ hx₂ u₁ hu₁).symm, hu12, hSI x₂ hx₂ u₂ hu₂]
  have hch : ([x₁, u₁, x₂, u₂] : List α).IsChain G.Adj := by
    simp [h1, h2.symm, h3]
  exact biu_hamPath_of_prefix_and_bipHamCycle hdisj hcov hS0 hI0
    (P₀ := [x₁, u₁, x₂, u₂]) (List.cons_ne_nil _ _) hnd hch
    (fun v => by simp; tauto) (by omega) hham hy (by simpa using huy)

/-- 3-pair peel wrapper: peels `[x₁, u₁, x₂, u₂, x₃, u₃]` and runs Bondy–Chvátal on `(S \ {x₁, x₂, x₃}, I \ {u₁, u₂, u₃})`. -/
private lemma biu_hamPath_of_peel3 [Nonempty α]
    {G : SimpleGraph α} {S I : Finset α} {m : ℕ}
    (hdisj : Disjoint S I) (hcov : S ∪ I = Finset.univ)
    (hSc : S.card = m) (hIc : I.card = m) (hm5 : 5 ≤ m)
    {x₁ x₂ x₃ u₁ u₂ u₃ : α}
    (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S) (hx₃ : x₃ ∈ S)
    (hx12 : x₁ ≠ x₂) (hx13 : x₁ ≠ x₃) (hx23 : x₂ ≠ x₃)
    (hu₁ : u₁ ∈ I) (hu₂ : u₂ ∈ I) (hu₃ : u₃ ∈ I)
    (hu12 : u₁ ≠ u₂) (hu13 : u₁ ≠ u₃) (hu23 : u₂ ≠ u₃)
    (h1 : G.Adj x₁ u₁) (h2 : G.Adj x₂ u₁) (h3 : G.Adj x₂ u₂)
    (h4 : G.Adj x₃ u₂) (h5 : G.Adj x₃ u₃)
    (hlink : ∃ y ∈ S \ {x₁, x₂, x₃}, G.Adj u₃ y)
    (hchv : open scoped Classical in
      ∀ r q : ℕ, r < m - 3 → q < m - 3 → r + q ≤ m - 3 →
        ¬((m - 3) - q ≤ ((S \ {x₁, x₂, x₃}).filter (fun x => ((I \ {u₁, u₂, u₃}).filter (G.Adj x)).card ≤ r)).card ∧
          (m - 3) - r ≤ ((I \ {u₁, u₂, u₃}).filter (fun u => ((S \ {x₁, x₂, x₃}).filter (G.Adj u)).card ≤ q)).card)) :
    HasHamiltonianPath G := by
  have hSI : ∀ a ∈ S, ∀ b ∈ I, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hdisj ha (h ▸ hb)
  have hS0 : ({x₁, x₂, x₃} : Finset α) ⊆ S := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hI0 : ({u₁, u₂, u₃} : Finset α) ⊆ I := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hS0c : ({x₁, x₂, x₃} : Finset α).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hx12, hx13]), Finset.card_pair hx23]
  have hI0c : ({u₁, u₂, u₃} : Finset α).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hu12, hu13]), Finset.card_pair hu23]
  have hS'c : (S \ {x₁, x₂, x₃}).card = m - 3 := by
    rw [Finset.card_sdiff_of_subset hS0, hS0c, hSc]
  have hI'c : (I \ {u₁, u₂, u₃}).card = m - 3 := by
    rw [Finset.card_sdiff_of_subset hI0, hI0c, hIc]
  have hham := biu_bipHamCycle_of_finset_chvatal (by omega) hS'c hI'c hchv
  obtain ⟨y, hy, huy⟩ := hlink
  have hnd : ([x₁, u₁, x₂, u₂, x₃, u₃] : List α).Nodup := by
    have a1 := hSI x₁ hx₁ u₁ hu₁; have a2 := hSI x₁ hx₁ u₂ hu₂; have a3 := hSI x₁ hx₁ u₃ hu₃
    have a4 := (hSI x₂ hx₂ u₁ hu₁).symm; have a5 := (hSI x₃ hx₃ u₁ hu₁).symm
    have a6 := hSI x₂ hx₂ u₂ hu₂; have a7 := hSI x₂ hx₂ u₃ hu₃
    have a8 := (hSI x₃ hx₃ u₂ hu₂).symm; have a9 := hSI x₃ hx₃ u₃ hu₃
    rw [List.nodup_cons, List.nodup_cons, List.nodup_cons, List.nodup_cons, List.nodup_cons]
    simp [a1, hx12, a2, hx13, a3, a4, hu12, a5, hu13, a6, hx23, a7, a8, hu23, a9]
  have hch : ([x₁, u₁, x₂, u₂, x₃, u₃] : List α).IsChain G.Adj := by
    simp [h1, h2.symm, h3, h4.symm, h5]
  have hmem : ∀ v : α, v ∈ ([x₁, u₁, x₂, u₂, x₃, u₃] : List α) ↔
      v ∈ ({x₁, x₂, x₃} : Finset α) ∪ {u₁, u₂, u₃} := by
    intro v
    simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton]
    tauto
  exact biu_hamPath_of_prefix_and_bipHamCycle hdisj hcov hS0 hI0
    (P₀ := [x₁, u₁, x₂, u₂, x₃, u₃]) (List.cons_ne_nil _ _) hnd hch
    hmem (by omega) hham hy (by simpa using huy)

private lemma biu_k_le_3_traceable [Nontrivial α]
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

/-- **ALL-`κ` STRICT HALL EXPANSION FOR BALANCED INDEPENDENT SETS (`balanced_strict_hall_expansion`)**:
For every connected WOWII #199 graph `G` (`|V| ≥ 2`) with an independent set `I` satisfying
`2 * |I| = |V|` and `|I| ≤ 2 * κ(G)`, setting `S := univ \ I`, every subset `X ⊆ S` with
`2 ≤ |X| < |I|` satisfies `|X| + 1 ≤ |N_I(X)|`! -/
theorem balanced_strict_hall_expansion [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (I : Finset α) (hIind : G.IsIndepSet (I : Set α))
    (hbal : 2 * I.card = Fintype.card α)
    (hIle : I.card ≤ 2 * vertexConnectivity G)
    (X : Finset α) (hXS : X ⊆ Finset.univ \ I) (hX2 : 2 ≤ X.card) (hXlt : X.card < I.card) :
    open scoped Classical in
    X.card + 1 ≤ (I.filter (fun u => ∃ x ∈ X, G.Adj x u)).card := by
  classical
  set S : Finset α := Finset.univ \ I
  have hdisj : Disjoint S I := Finset.sdiff_disjoint
  have hcov : S ∪ I = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ I)
  have hSc : S.card = I.card := by
    have hsum : S.card + I.card = Fintype.card α := by
      rw [← Finset.card_union_of_disjoint hdisj, hcov, Finset.card_univ]
    omega
  set S' : Finset α := S \ X
  have hS'c : S'.card = I.card - X.card := by
    rw [Finset.card_sdiff_of_subset hXS, hSc]
  have hS'ne : S'.Nonempty := Finset.card_pos.mp (by omega)
  have hS'lt : S'.card < 2 * vertexConnectivity G := by omega
  set U : Finset α := I.filter (fun u => ∃ x ∈ X, G.Adj x u)
  have hUI : U ⊆ I := Finset.filter_subset _ I
  by_contra hlt
  push Not at hlt
  set R : Finset α := I \ U
  have hRc : R.card = I.card - U.card := Finset.card_sdiff_of_subset hUI
  let H := G.induce ((S' : Set α)ᶜ)
  have : Finite H.ConnectedComponent := Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have hnotS'_of_I : ∀ u ∈ I, u ∉ S' := fun u hu hS' =>
    Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mp hS').1 hu
  have hnotS'_of_X : ∀ x ∈ X, x ∉ S' := fun x hx hS' =>
    (Finset.mem_sdiff.mp hS').2 hx
  have hR_iso : ∀ u ∈ R, ∀ w : ↥((S' : Set α)ᶜ), ¬G.Adj u w.1 := by
    intro u huR w huw
    have huI : u ∈ I := (Finset.mem_sdiff.mp huR).1
    have huNU : u ∉ U := (Finset.mem_sdiff.mp huR).2
    have hwUI : w.1 ∈ S ∪ I := hcov.symm ▸ Finset.mem_univ w.1
    rcases Finset.mem_union.mp hwUI with hwS | hwI
    · have hwX : w.1 ∈ X := by
        by_contra hnotX
        exact w.2 (Finset.mem_sdiff.mpr ⟨hwS, hnotX⟩)
      exact huNU (Finset.mem_filter.mpr ⟨huI, w.1, hwX, huw.symm⟩)
    · exact hIind huI hwI (G.ne_of_adj huw) huw
  have hR_comp_eq : ∀ u (hu : u ∈ R) (v : ↥((S' : Set α)ᶜ)),
      H.connectedComponentMk ⟨u, hnotS'_of_I u (Finset.mem_sdiff.mp hu).1⟩ = H.connectedComponentMk v →
      v.1 = u := by
    intro u hu v heq
    obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact heq
    cases w with
    | nil => rfl
    | @cons _ z _ huz _ => exact (hR_iso u hu z huz).elim
  obtain ⟨x₀, hx₀X⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
  have hx₀NR : x₀ ∉ R := fun h =>
    Finset.disjoint_left.mp hdisj (hXS hx₀X) (Finset.mem_sdiff.mp h).1
  let W : Finset α := insert x₀ R
  have hW_notS' : ∀ v ∈ W, v ∉ S' := by
    intro v hv
    rcases Finset.mem_insert.mp hv with hv0 | hvR
    · exact hv0 ▸ hnotS'_of_X x₀ hx₀X
    · exact hnotS'_of_I v (Finset.mem_sdiff.mp hvR).1
  let f : ↥W → H.ConnectedComponent := fun v => H.connectedComponentMk ⟨v.1, hW_notS' v.1 v.2⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ heq
    rcases Finset.mem_insert.mp ha with ha0 | haR
    · rcases Finset.mem_insert.mp hb with hb0 | hbR
      · exact Subtype.ext (ha0.trans hb0.symm)
      · have hab : a = b := hR_comp_eq b hbR ⟨a, hW_notS' a ha⟩ heq.symm
        exact (hx₀NR (ha0 ▸ hab ▸ hbR)).elim
    · exact Subtype.ext (hR_comp_eq a haR ⟨b, hW_notS' b hb⟩ heq).symm
  have hWcard : W.card = R.card + 1 := Finset.card_insert_of_notMem hx₀NR
  have hle_comp : W.card ≤ Nat.card H.ConnectedComponent := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe W]
    exact Fintype.card_le_of_injective f hf_inj
  have hut := (universal_toughness G hconn hκ S').1
  change Nat.card H.ConnectedComponent ≤ S'.card + 1 at hut
  have hUeq : U.card = X.card := by omega
  have htight : Nat.card (G.induce ((S' : Set α)ᶜ)).ConnectedComponent = S'.card + 1 := by
    change Nat.card H.ConnectedComponent = S'.card + 1; omega
  have hcard_eq : Fintype.card ↥W = Fintype.card H.ConnectedComponent := by
    rw [Fintype.card_coe, ← Nat.card_eq_fintype_card]; omega
  have hf_surj : Function.Surjective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard_eq⟩ |>.2
  -- Every `u ∈ U` lies in the component of `x₀` in `H`!
  have hU_in_x₀ : ∀ u (hu : u ∈ U),
      H.connectedComponentMk ⟨u, hnotS'_of_I u (hUI hu)⟩ =
        H.connectedComponentMk ⟨x₀, hnotS'_of_X x₀ hx₀X⟩ := by
    intro u hu
    obtain ⟨⟨v, hvW⟩, hv_eq⟩ := hf_surj (H.connectedComponentMk ⟨u, hnotS'_of_I u (hUI hu)⟩)
    rcases Finset.mem_insert.mp hvW with rfl | hvR
    · exact hv_eq.symm
    · exfalso
      have huv : u = v := hR_comp_eq v hvR ⟨u, hnotS'_of_I u (hUI hu)⟩ hv_eq
      exact (Finset.mem_sdiff.mp (huv ▸ hvR)).2 hu
  obtain ⟨u₁, hu₁, u₂, hu₂, hu12⟩ := Finset.one_lt_card.mp (by omega : 1 < U.card)
  have hcl := scattering_one_small_cut_all_cliques G hconn hκ S' hS'ne hS'lt htight
    (H.connectedComponentMk ⟨x₀, hnotS'_of_X x₀ hx₀X⟩)
  have hadj : G.Adj u₁ u₂ :=
    hcl ⟨hnotS'_of_I u₁ (hUI hu₁), hU_in_x₀ u₁ hu₁⟩
      ⟨hnotS'_of_I u₂ (hUI hu₂), hU_in_x₀ u₂ hu₂⟩ hu12
  exact hIind (hUI hu₁) (hUI hu₂) hu12 hadj

/-- Reusable invariants bundle for a balanced independent set `I` (`2 * |I| = |V|`, `2 ≤ |I| ≤ 2κ`). -/
private lemma biu_balanced_invariants [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (I : Finset α) (hIind : G.IsIndepSet (I : Set α))
    (hbal : 2 * I.card = Fintype.card α)
    (hI2 : 2 ≤ I.card) (hIle : I.card ≤ 2 * vertexConnectivity G) :
    open scoped Classical in
    let S := Finset.univ \ I
    let k := vertexConnectivity G
    Disjoint S I ∧ S ∪ I = Finset.univ ∧ S.card = I.card ∧
      (∀ u ∈ I, k ≤ (S.filter (G.Adj u)).card) ∧
      (∀ x ∈ S, (I.filter (G.Adj x)).card ≤ k + 1) ∧
      (∀ x ∈ S, 1 ≤ (I.filter (G.Adj x)).card) ∧
      (∑ x ∈ S, (k + 1 - (I.filter (G.Adj x)).card) ≤ I.card) ∧
      (∀ X ⊆ S, 2 ≤ X.card → X.card < I.card →
        X.card + 1 ≤ (I.filter (fun u => ∃ x ∈ X, G.Adj x u)).card) := by
  classical
  set S : Finset α := Finset.univ \ I
  set k := vertexConnectivity G
  have hdisj : Disjoint S I := Finset.sdiff_disjoint
  have hcov : S ∪ I = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ I)
  have hSc : S.card = I.card := by
    have hsum : S.card + I.card = Fintype.card α := by
      rw [← Finset.card_union_of_disjoint hdisj, hcov, Finset.card_univ]
    omega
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
      have hzS : z.1 ∈ S := Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _, fun hzI => hIind hu hzI (G.ne_of_adj huz) huz⟩
      exact z.2 (Finset.mem_filter.mpr ⟨hzS, huz⟩)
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
    have hS'c : S'.card = I.card - 1 := by rw [Finset.card_erase_of_mem hx, hSc]
    omega
  have hdef : ∑ x ∈ S, (k + 1 - (I.filter (G.Adj x)).card) ≤ I.card := by
    have hedge_eq : ∑ u ∈ I, (S.filter (G.Adj u)).card = ∑ x ∈ S, (I.filter (G.Adj x)).card :=
      (biu_sum_deg_eq S I).symm
    have hsum_ge : I.card * k ≤ ∑ x ∈ S, (I.filter (G.Adj x)).card := by
      rw [← hedge_eq]
      calc I.card * k = ∑ _u ∈ I, k := by simp
        _ ≤ ∑ u ∈ I, (S.filter (G.Adj u)).card := Finset.sum_le_sum hdegI
    have hadd : (∑ x ∈ S, (k + 1 - (I.filter (G.Adj x)).card)) +
        (∑ x ∈ S, (I.filter (G.Adj x)).card) = I.card * (k + 1) := by
      rw [← Finset.sum_add_distrib]
      calc ∑ x ∈ S, ((k + 1 - (I.filter (G.Adj x)).card) + (I.filter (G.Adj x)).card)
          = ∑ _x ∈ S, (k + 1) := Finset.sum_congr rfl (fun x hx => Nat.sub_add_cancel (hdegS_ub x hx))
        _ = I.card * (k + 1) := by simp [hSc]
    nlinarith
  have hHall : ∀ X ⊆ S, 2 ≤ X.card → X.card < I.card →
      X.card + 1 ≤ (I.filter (fun u => ∃ x ∈ X, G.Adj x u)).card :=
    fun X hXS hX2 hXlt => balanced_strict_hall_expansion G hconn hκ I hIind hbal hIle X hXS hX2 hXlt
  exact ⟨hdisj, hcov, hSc, hdegI, hdegS_ub, hdegS_lb, hdef, hHall⟩

/-! ### Section 2: Unconditional Balanced-Partition Theorem for `(κ = 5, |I| = 9)` (Order 18) -/

private lemma biu_k5_m9_case1 [Nontrivial α]
    {G : SimpleGraph α} {S I : Finset α}
    (hdisj : Disjoint S I) (hcov : S ∪ I = Finset.univ)
    (hSc : S.card = 9) (hIc : I.card = 9)
    (hdegI : open scoped Classical in ∀ u ∈ I, 5 ≤ (S.filter (G.Adj u)).card)
    (hdef : open scoped Classical in ∑ x ∈ S, (6 - (I.filter (G.Adj x)).card) ≤ 9)
    (hHall : open scoped Classical in ∀ X ⊆ S, 2 ≤ X.card → X.card < 9 →
      X.card + 1 ≤ (I.filter (fun u => ∃ x ∈ X, G.Adj x u)).card)
    {x₀ : α} (hx₀S : x₀ ∈ S) (hx₀d : open scoped Classical in (I.filter (G.Adj x₀)).card = 1) :
    HasHamiltonianPath G := by
  classical
  obtain ⟨u₀, hu₀eq⟩ := Finset.card_eq_one.mp hx₀d
  have hu₀m : u₀ ∈ I.filter (G.Adj x₀) := hu₀eq.symm ▸ Finset.mem_singleton_self u₀
  have hu₀I : u₀ ∈ I := (Finset.mem_filter.mp hu₀m).1
  have hx₀u₀ : G.Adj x₀ u₀ := (Finset.mem_filter.mp hu₀m).2
  have hx₀_only : ∀ u ∈ I, G.Adj x₀ u → u = u₀ := fun u hu h =>
    Finset.mem_singleton.mp (hu₀eq ▸ Finset.mem_filter.mpr ⟨hu, h⟩)
  have hlink : ∃ y ∈ S \ {x₀}, G.Adj u₀ y := by
    have h1 := biu_card_filter_sdiff_ge (G := G) S {x₀} u₀
    rw [Finset.card_singleton] at h1
    have h2 := hdegI u₀ hu₀I
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < ((S \ {x₀}).filter (G.Adj u₀)).card)
    exact ⟨y, (Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2⟩
  refine biu_hamPath_of_peel1 hdisj hcov hSc hIc (by omega) hx₀S hu₀I hx₀u₀ hlink ?_
  intro r' q' hr' hq' hrq' ⟨hX', hY'⟩
  have hdegI' : ∀ u ∈ I \ {u₀}, 5 ≤ ((S \ {x₀}).filter (G.Adj u)).card := by
    intro u hu
    have huI := (Finset.mem_sdiff.mp hu).1
    have hne : u ≠ u₀ := fun h => (Finset.mem_sdiff.mp hu).2 (by simp [h])
    rw [biu_card_filter_sdiff_eq_of_not_adj S {x₀} u (fun b hb h =>
      hne (hx₀_only u huI (Finset.mem_singleton.mp hb ▸ h).symm))]
    exact hdegI u huI
  have hdegS' : ∀ x ∈ S \ {x₀}, 2 ≤ ((I \ {u₀}).filter (G.Adj x)).card := by
    intro x hx
    have hxS := (Finset.mem_sdiff.mp hx).1
    have hne : x ≠ x₀ := fun h => (Finset.mem_sdiff.mp hx).2 (by simp [h])
    have hpair_sub : ({x₀, x} : Finset α) ⊆ S := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hH := hHall {x₀, x} hpair_sub (by rw [Finset.card_pair hne.symm]) (by rw [Finset.card_pair hne.symm]; omega)
    rw [Finset.card_pair hne.symm] at hH
    have hsub : I.filter (fun u => ∃ z ∈ ({x₀, x} : Finset α), G.Adj z u) ⊆
        insert u₀ ((I \ {u₀}).filter (G.Adj x)) := by
      intro u hu
      have huI := (Finset.mem_filter.mp hu).1
      obtain ⟨z, hz, hzu⟩ := (Finset.mem_filter.mp hu).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_insert.mpr (Or.inl (hx₀_only u huI hzu))
      · by_cases hu0 : u = u₀
        · exact Finset.mem_insert.mpr (Or.inl hu0)
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨huI, by simp [hu0]⟩, hzu⟩)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    omega
  obtain ⟨x1, hx1⟩ := Finset.card_pos.mp (by omega :
    0 < ((S \ {x₀}).filter (fun x => ((I \ {u₀}).filter (G.Adj x)).card ≤ r')).card)
  obtain ⟨u1, hu1⟩ := Finset.card_pos.mp (by omega :
    0 < ((I \ {u₀}).filter (fun u => ((S \ {x₀}).filter (G.Adj u)).card ≤ q')).card)
  have hr'_ge2 : 2 ≤ r' := le_trans (hdegS' x1 (Finset.mem_filter.mp hx1).1) (Finset.mem_filter.mp hx1).2
  have hq'_ge5 : 5 ≤ q' := le_trans (hdegI' u1 (Finset.mem_filter.mp hu1).1) (Finset.mem_filter.mp hu1).2
  have hdef' : ∑ x ∈ S \ {x₀}, (6 - (I.filter (G.Adj x)).card) ≤ 4 := by
    have hsplit : ∑ x ∈ S, (6 - (I.filter (G.Adj x)).card) =
        (6 - (I.filter (G.Adj x₀)).card) + ∑ x ∈ S.erase x₀, (6 - (I.filter (G.Adj x)).card) :=
      (Finset.add_sum_erase S _ hx₀S).symm
    rw [Finset.sdiff_singleton_eq_erase]; omega
  let RS' := (S \ {x₀}).filter (fun x => ((I \ {u₀}).filter (G.Adj x)).card ≤ r')
  have hlb : (8 - q') * (5 - r') ≤ 4 := by
    calc (8 - q') * (5 - r') ≤ RS'.card * (5 - r') := Nat.mul_le_mul_right _ hX'
      _ = ∑ _x ∈ RS', (5 - r') := by simp
      _ ≤ ∑ x ∈ RS', (6 - (I.filter (G.Adj x)).card) := Finset.sum_le_sum (fun x hx => by
          have h1 := (Finset.mem_filter.mp hx).2
          have h2 := biu_card_filter_sdiff_ge (G := G) I {u₀} x
          rw [Finset.card_singleton] at h2; omega)
      _ ≤ ∑ x ∈ S \ {x₀}, (6 - (I.filter (G.Adj x)).card) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ 4 := hdef'
  have h1 : r' = 2 ∨ r' = 3 := by omega
  rcases h1 with rfl | rfl <;> omega

private lemma biu_k5_m9_case2a [Nontrivial α]
    {G : SimpleGraph α} {S I : Finset α}
    (hdisj : Disjoint S I) (hcov : S ∪ I = Finset.univ)
    (hSc : S.card = 9) (hIc : I.card = 9)
    (hdegI : open scoped Classical in ∀ u ∈ I, 5 ≤ (S.filter (G.Adj u)).card)
    {x₁ x₂ : α} (hx₁S : x₁ ∈ S) (hx₂S : x₂ ∈ S) (hx12 : x₁ ≠ x₂)
    (hx₂d : open scoped Classical in (I.filter (G.Adj x₂)).card = 2)
    (hS'_ge5 : open scoped Classical in ∀ y ∈ S \ {x₁, x₂}, 5 ≤ (I.filter (G.Adj y)).card)
    (hS'_lt6_le1 : open scoped Classical in ((S \ {x₁, x₂}).filter (fun y => (I.filter (G.Adj y)).card ≤ 5)).card ≤ 1)
    (hinter : open scoped Classical in ((I.filter (G.Adj x₁)) ∩ (I.filter (G.Adj x₂))).Nonempty) :
    HasHamiltonianPath G := by
  classical
  obtain ⟨u₁, hu₁⟩ := hinter
  have hu₁I : u₁ ∈ I := (Finset.mem_filter.mp (Finset.mem_inter.mp hu₁).1).1
  have hx₁u₁ : G.Adj x₁ u₁ := (Finset.mem_filter.mp (Finset.mem_inter.mp hu₁).1).2
  have hx₂u₁ : G.Adj x₂ u₁ := (Finset.mem_filter.mp (Finset.mem_inter.mp hu₁).2).2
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
  have hlink : ∃ y ∈ S \ {x₁, x₂}, G.Adj u₂ y := by
    have h1 := biu_card_filter_sdiff_ge (G := G) S {x₁, x₂} u₂
    rw [Finset.card_pair hx12] at h1
    have := hdegI u₂ hu₂I
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < ((S \ {x₁, x₂}).filter (G.Adj u₂)).card)
    exact ⟨y, (Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2⟩
  refine biu_hamPath_of_peel2 hdisj hcov hSc hIc (by omega) hx₁S hx₂S hx12
    hu₁I hu₂I hu21.symm hx₁u₁ hx₂u₁ hx₂u₂ hlink ?_
  intro r' q' hr' hq' hrq' ⟨hX', hY'⟩
  have hdS' : ∀ y ∈ S \ {x₁, x₂}, 3 ≤ ((I \ {u₁, u₂}).filter (G.Adj y)).card := by
    intro y hy
    have h1 := biu_card_filter_sdiff_ge (G := G) I {u₁, u₂} y
    rw [Finset.card_pair hu21.symm] at h1
    have := hS'_ge5 y hy; omega
  have hdI'' : ∀ u ∈ I \ {u₁, u₂}, 4 ≤ ((S \ {x₁, x₂}).filter (G.Adj u)).card := by
    intro u hu
    have huI := (Finset.mem_sdiff.mp hu).1
    have huN := (Finset.mem_sdiff.mp hu).2
    have hnx₂ : ¬G.Adj u x₂ := fun h => huN (hx₂_eq ▸ Finset.mem_filter.mpr ⟨huI, h.symm⟩)
    have h2 := biu_card_filter_sdiff_ge (G := G) (S \ {x₂}) {x₁} u
    rw [Finset.card_singleton, biu_card_filter_sdiff_eq_of_not_adj S {x₂} u
      (fun b hb h => hnx₂ (Finset.mem_singleton.mp hb ▸ h)), ← biu_sdiff_pair_eq S x₁ x₂] at h2
    have := hdegI u huI; omega
  obtain ⟨y1, hy1⟩ := Finset.card_pos.mp (by omega :
    0 < ((S \ {x₁, x₂}).filter (fun y => ((I \ {u₁, u₂}).filter (G.Adj y)).card ≤ r')).card)
  obtain ⟨u3, hu3⟩ := Finset.card_pos.mp (by omega :
    0 < ((I \ {u₁, u₂}).filter (fun u => ((S \ {x₁, x₂}).filter (G.Adj u)).card ≤ q')).card)
  have hr'_ge3 : 3 ≤ r' := le_trans (hdS' y1 (Finset.mem_filter.mp hy1).1) (Finset.mem_filter.mp hy1).2
  have hq'_ge4 : 4 ≤ q' := le_trans (hdI'' u3 (Finset.mem_filter.mp hu3).1) (Finset.mem_filter.mp hu3).2
  have hsub : (S \ {x₁, x₂}).filter (fun y => ((I \ {u₁, u₂}).filter (G.Adj y)).card ≤ r') ⊆
      (S \ {x₁, x₂}).filter (fun y => (I.filter (G.Adj y)).card ≤ 5) := by
    intro y hy
    have hyS' := (Finset.mem_filter.mp hy).1
    have h1 := (Finset.mem_filter.mp hy).2
    have h2 := biu_card_filter_sdiff_ge (G := G) I {u₁, u₂} y
    rw [Finset.card_pair hu21.symm] at h2
    exact Finset.mem_filter.mpr ⟨hyS', by omega⟩
  have := Finset.card_le_card hsub; omega

private lemma biu_k5_m9_case2b [Nontrivial α]
    {G : SimpleGraph α} {S I : Finset α}
    (hdisj : Disjoint S I) (hcov : S ∪ I = Finset.univ)
    (hSc : S.card = 9) (hIc : I.card = 9)
    (hdegI : open scoped Classical in ∀ u ∈ I, 5 ≤ (S.filter (G.Adj u)).card)
    {x₁ x₂ : α} (hx₁S : x₁ ∈ S) (hx₂S : x₂ ∈ S) (hx12 : x₁ ≠ x₂)
    (hx₁d : open scoped Classical in (I.filter (G.Adj x₁)).card = 2)
    (hx₂d : open scoped Classical in (I.filter (G.Adj x₂)).card = 2)
    (hS'c : (S \ {x₁, x₂}).card = 7)
    (hS'_ge5 : open scoped Classical in ∀ y ∈ S \ {x₁, x₂}, 5 ≤ (I.filter (G.Adj y)).card)
    (hS'_lt6_le1 : open scoped Classical in ((S \ {x₁, x₂}).filter (fun y => (I.filter (G.Adj y)).card ≤ 5)).card ≤ 1)
    (hdisj12 : open scoped Classical in Disjoint (I.filter (G.Adj x₁)) (I.filter (G.Adj x₂))) :
    HasHamiltonianPath G := by
  classical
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
  have hdeg_u1 : 4 ≤ ((S \ {x₁, x₂}).filter (G.Adj u₁)).card := by
    have h2 := biu_card_filter_sdiff_ge (G := G) (S \ {x₂}) {x₁} u₁
    rw [Finset.card_singleton, biu_card_filter_sdiff_eq_of_not_adj S {x₂} u₁
      (fun b hb h => Finset.disjoint_left.mp hdisj12 hu₁
        (Finset.mem_filter.mpr ⟨hu₁I, (Finset.mem_singleton.mp hb ▸ h).symm⟩)),
      ← biu_sdiff_pair_eq S x₁ x₂] at h2
    have := hdegI u₁ hu₁I; omega
  have hdeg_u2 : 4 ≤ ((S \ {x₁, x₂}).filter (G.Adj u₂)).card := by
    have h1 : S \ {x₁, x₂} = (S \ {x₁}) \ {x₂} := by
      rw [Finset.pair_comm x₁ x₂, biu_sdiff_pair_eq]
    have h2 := biu_card_filter_sdiff_ge (G := G) (S \ {x₁}) {x₂} u₂
    rw [Finset.card_singleton, biu_card_filter_sdiff_eq_of_not_adj S {x₁} u₂
      (fun b hb h => Finset.disjoint_right.mp hdisj12 hu₂
        (Finset.mem_filter.mpr ⟨hu₂I, (Finset.mem_singleton.mp hb ▸ h).symm⟩)), ← h1] at h2
    have := hdegI u₂ hu₂I; omega
  have hy0_pos : 0 < (((S \ {x₁, x₂}).filter (G.Adj u₁)) ∩ ((S \ {x₁, x₂}).filter (G.Adj u₂))).card := by
    have hunion : (((S \ {x₁, x₂}).filter (G.Adj u₁)) ∪ ((S \ {x₁, x₂}).filter (G.Adj u₂))).card ≤ (S \ {x₁, x₂}).card :=
      Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    have hiu := Finset.card_union_add_card_inter ((S \ {x₁, x₂}).filter (G.Adj u₁)) ((S \ {x₁, x₂}).filter (G.Adj u₂))
    omega
  obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp hy0_pos
  have hy₀S' : y₀ ∈ S \ {x₁, x₂} := (Finset.mem_filter.mp (Finset.mem_inter.mp hy₀).1).1
  have hy₀S : y₀ ∈ S := (Finset.mem_sdiff.mp hy₀S').1
  have hy₀ne1 : y₀ ≠ x₁ := fun h => (Finset.mem_sdiff.mp hy₀S').2 (by simp [h])
  have hy₀ne2 : y₀ ≠ x₂ := fun h => (Finset.mem_sdiff.mp hy₀S').2 (by simp [h])
  have hu₁y₀ : G.Adj u₁ y₀ := (Finset.mem_filter.mp (Finset.mem_inter.mp hy₀).1).2
  have hu₂y₀ : G.Adj u₂ y₀ := (Finset.mem_filter.mp (Finset.mem_inter.mp hy₀).2).2
  have hlink : ∃ y ∈ S \ {x₁, y₀, x₂}, G.Adj u₃ y := by
    have h2 := biu_card_filter_sdiff_ge (G := G) (S \ {x₁}) {y₀, x₂} u₃
    rw [Finset.card_pair hy₀ne2, biu_card_filter_sdiff_eq_of_not_adj S {x₁} u₃
      (fun b hb h => Finset.disjoint_right.mp hdisj12 hu₃
        (Finset.mem_filter.mpr ⟨hu₃I, (Finset.mem_singleton.mp hb ▸ h).symm⟩)),
      ← biu_sdiff_triple_eq1 S x₁ y₀ x₂] at h2
    have := hdegI u₃ hu₃I
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < ((S \ {x₁, y₀, x₂}).filter (G.Adj u₃)).card)
    exact ⟨y, (Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2⟩
  refine biu_hamPath_of_peel3 hdisj hcov hSc hIc (by omega) hx₁S hy₀S hx₂S
    hy₀ne1.symm hx12 hy₀ne2 hu₁I hu₂I hu₃I hu12 hu13 hu23
    hx₁u₁ hu₁y₀.symm hu₂y₀.symm hx₂u₂ hx₂u₃ hlink ?_
  intro r' q' hr' hq' hrq' ⟨hX', hY'⟩
  have hI0c : ({u₁, u₂, u₃} : Finset α).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hu12, hu13]), Finset.card_pair hu23]
  have hSsub : S \ {x₁, y₀, x₂} ⊆ S \ {x₁, x₂} := by
    rw [biu_sdiff_triple_eq13]; exact Finset.sdiff_subset
  have hdS'' : ∀ y ∈ S \ {x₁, y₀, x₂}, 2 ≤ ((I \ {u₁, u₂, u₃}).filter (G.Adj y)).card := by
    intro y hy
    have h1 := biu_card_filter_sdiff_ge (G := G) I {u₁, u₂, u₃} y
    rw [hI0c] at h1; have := hS'_ge5 y (hSsub hy); omega
  have hdI'' : ∀ u ∈ I \ {u₁, u₂, u₃}, 3 ≤ ((S \ {x₁, y₀, x₂}).filter (G.Adj u)).card := by
    intro u hu
    have huI := (Finset.mem_sdiff.mp hu).1
    have huN := (Finset.mem_sdiff.mp hu).2
    have hnx₂ : ¬G.Adj u x₂ := fun h => by
      have hm := hx₂_eq ▸ Finset.mem_filter.mpr ⟨huI, h.symm⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl <;> exact huN (by simp)
    have h2 := biu_card_filter_sdiff_ge (G := G) (S \ {x₂}) {x₁, y₀} u
    rw [Finset.card_pair hy₀ne1.symm, biu_card_filter_sdiff_eq_of_not_adj S {x₂} u
      (fun b hb h => hnx₂ (Finset.mem_singleton.mp hb ▸ h)), ← biu_sdiff_triple_eq3 S x₁ y₀ x₂] at h2
    have := hdegI u huI; omega
  obtain ⟨y1, hy1⟩ := Finset.card_pos.mp (by omega :
    0 < ((S \ {x₁, y₀, x₂}).filter (fun y => ((I \ {u₁, u₂, u₃}).filter (G.Adj y)).card ≤ r')).card)
  obtain ⟨u5, hu5⟩ := Finset.card_pos.mp (by omega :
    0 < ((I \ {u₁, u₂, u₃}).filter (fun u => ((S \ {x₁, y₀, x₂}).filter (G.Adj u)).card ≤ q')).card)
  have hr'_ge2 : 2 ≤ r' := le_trans (hdS'' y1 (Finset.mem_filter.mp hy1).1) (Finset.mem_filter.mp hy1).2
  have hq'_ge3 : 3 ≤ q' := le_trans (hdI'' u5 (Finset.mem_filter.mp hu5).1) (Finset.mem_filter.mp hu5).2
  by_cases hq3 : q' = 3
  · have hsub : (I \ {u₁, u₂, u₃}).filter (fun u => ((S \ {x₁, y₀, x₂}).filter (G.Adj u)).card ≤ q') ⊆ {u₄} := by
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
          · exact huN (by simp)
          · exact hne4 rfl
        · have hm := hx₂_eq ▸ Finset.mem_filter.mpr ⟨huI, h.symm⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl <;> exact huN (by simp)
      have h2 := biu_card_filter_sdiff_ge (G := G) (S \ {x₁, x₂}) {y₀} u
      rw [Finset.card_singleton, biu_card_filter_sdiff_eq_of_not_adj S {x₁, x₂} u hnx12,
        ← biu_sdiff_triple_eq13 S x₁ y₀ x₂] at h2
      have := hdegI u huI; have := (Finset.mem_filter.mp hu).2; omega
    have := Finset.card_le_card hsub; rw [Finset.card_singleton] at this; omega
  · have hsub : (S \ {x₁, y₀, x₂}).filter (fun y => ((I \ {u₁, u₂, u₃}).filter (G.Adj y)).card ≤ r') ⊆
        (S \ {x₁, x₂}).filter (fun y => (I.filter (G.Adj y)).card ≤ 5) := by
      intro y hy
      have hyS'' := (Finset.mem_filter.mp hy).1
      have h1 := (Finset.mem_filter.mp hy).2
      have h2 := biu_card_filter_sdiff_ge (G := G) I {u₁, u₂, u₃} y
      rw [hI0c] at h2; exact Finset.mem_filter.mpr ⟨hSsub hyS'', by omega⟩
    have := Finset.card_le_card hsub; omega

private lemma biu_k5_m9_case3 [Nontrivial α]
    {G : SimpleGraph α} {S I : Finset α}
    (hdisj : Disjoint S I) (hcov : S ∪ I = Finset.univ)
    (hSc : S.card = 9) (hIc : I.card = 9)
    (hdegI : open scoped Classical in ∀ u ∈ I, 5 ≤ (S.filter (G.Adj u)).card)
    (hdegS_ub : open scoped Classical in ∀ x ∈ S, (I.filter (G.Adj x)).card ≤ 6)
    (hdef : open scoped Classical in ∑ x ∈ S, (6 - (I.filter (G.Adj x)).card) ≤ 9)
    (hHall : open scoped Classical in ∀ X ⊆ S, 2 ≤ X.card → X.card < 9 →
      X.card + 1 ≤ (I.filter (fun u => ∃ x ∈ X, G.Adj x u)).card)
    (hRS3 : open scoped Classical in 3 ≤ (S.filter (fun x => (I.filter (G.Adj x)).card ≤ 3)).card) :
    HasHamiltonianPath G := by
  classical
  set RS := S.filter (fun x => (I.filter (G.Adj x)).card ≤ 3)
  have hX_sub : RS ⊆ S := Finset.filter_subset _ S
  have hRSc3 : RS.card = 3 := by
    have hge : RS.card * 3 ≤ 9 := by
      calc RS.card * 3 = ∑ _x ∈ RS, 3 := by simp
        _ ≤ ∑ x ∈ RS, (6 - (I.filter (G.Adj x)).card) :=
            Finset.sum_le_sum (fun x hx => by have := (Finset.mem_filter.mp hx).2; omega)
        _ ≤ ∑ x ∈ S, (6 - (I.filter (G.Adj x)).card) := Finset.sum_le_sum_of_subset hX_sub
        _ ≤ 9 := hdef
    omega
  have hRS_eq3 : ∀ x ∈ RS, (I.filter (G.Adj x)).card = 3 := by
    intro x hx
    by_contra hne3
    have hlt3 : (I.filter (G.Adj x)).card ≤ 2 := by have := (Finset.mem_filter.mp hx).2; omega
    have hsplit := (Finset.add_sum_erase RS (fun z => 6 - (I.filter (G.Adj z)).card) hx).symm
    have her : (RS.erase x).card * 3 ≤ ∑ z ∈ RS.erase x, (6 - (I.filter (G.Adj z)).card) := by
      calc (RS.erase x).card * 3 = ∑ _z ∈ RS.erase x, 3 := by simp
        _ ≤ ∑ z ∈ RS.erase x, (6 - (I.filter (G.Adj z)).card) :=
            Finset.sum_le_sum (fun z hz => by have := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hz)).2; omega)
    have htot := Finset.sum_le_sum_of_subset (f := fun z => 6 - (I.filter (G.Adj z)).card) hX_sub
    rw [Finset.card_erase_of_mem hx, hRSc3] at her; omega
  have hY_eq6 : ∀ y ∈ S \ RS, (I.filter (G.Adj y)).card = 6 := by
    have hsplit : ∑ x ∈ S, (6 - (I.filter (G.Adj x)).card) =
        (∑ x ∈ RS, (6 - (I.filter (G.Adj x)).card)) + ∑ y ∈ S \ RS, (6 - (I.filter (G.Adj y)).card) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hX_sub]
    have hRS_sum : ∑ x ∈ RS, (6 - (I.filter (G.Adj x)).card) = 9 := by
      calc ∑ x ∈ RS, (6 - (I.filter (G.Adj x)).card) = ∑ _x ∈ RS, 3 :=
            Finset.sum_congr rfl (fun x hx => by rw [hRS_eq3 x hx])
        _ = 9 := by simp [hRSc3]
    have hsum0 : ∑ y ∈ S \ RS, (6 - (I.filter (G.Adj y)).card) = 0 := by omega
    intro y hy
    have hy0 := (Finset.sum_eq_zero_iff.mp hsum0) y hy
    have hub := hdegS_ub y (Finset.mem_sdiff.mp hy).1; omega
  set U := I.filter (fun u => ∃ x ∈ RS, G.Adj x u)
  have hU4 : 4 ≤ U.card := by
    have h := hHall RS hX_sub (by omega) (by omega)
    change RS.card + 1 ≤ U.card at h; omega
  have hsumU : ∑ u ∈ U, (RS.filter (G.Adj u)).card = 9 := by
    have h1 : ∑ u ∈ U, (RS.filter (G.Adj u)).card = ∑ u ∈ I, (RS.filter (G.Adj u)).card := by
      refine Finset.sum_subset (Finset.filter_subset _ I) (fun u huI huNU => ?_)
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hxRS hux; exact huNU (Finset.mem_filter.mpr ⟨huI, x, hxRS, hux.symm⟩)
    rw [h1, ← biu_sum_deg_eq RS I]
    calc ∑ x ∈ RS, (I.filter (G.Adj x)).card = ∑ _x ∈ RS, 3 :=
          Finset.sum_congr rfl (fun x hx => hRS_eq3 x hx)
      _ = 9 := by simp [hRSc3]
  obtain ⟨u₁, hu₁U, hu₁lt⟩ := biu_exists_lt_of_sum_lt (d := 3) (by omega : ∑ u ∈ U, (RS.filter (G.Adj u)).card < 3 * U.card)
  have hu₁I : u₁ ∈ I := (Finset.mem_filter.mp hu₁U).1
  obtain ⟨x₁, hx₁RS, hx₁u₁⟩ := (Finset.mem_filter.mp hu₁U).2
  have hx₁S : x₁ ∈ S := hX_sub hx₁RS
  have hlink : ∃ y ∈ S \ {x₁}, G.Adj u₁ y := by
    have h1 := biu_card_filter_sdiff_ge (G := G) S {x₁} u₁
    rw [Finset.card_singleton] at h1; have := hdegI u₁ hu₁I
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < ((S \ {x₁}).filter (G.Adj u₁)).card)
    exact ⟨y, (Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2⟩
  refine biu_hamPath_of_peel1 hdisj hcov hSc hIc (by omega) hx₁S hu₁I hx₁u₁ hlink ?_
  intro r' q' hr' hq' hrq' ⟨hX', hY'⟩
  have hdI' : ∀ u ∈ I \ {u₁}, 4 ≤ ((S \ {x₁}).filter (G.Adj u)).card := by
    intro u hu
    have h1 := biu_card_filter_sdiff_ge (G := G) S {x₁} u
    rw [Finset.card_singleton] at h1; have := hdegI u (Finset.mem_sdiff.mp hu).1; omega
  have hdS' : ∀ x ∈ S \ {x₁}, 2 ≤ ((I \ {u₁}).filter (G.Adj x)).card := by
    intro x hx
    have h1 := biu_card_filter_sdiff_ge (G := G) I {u₁} x
    rw [Finset.card_singleton] at h1
    have hxS := (Finset.mem_sdiff.mp hx).1
    by_cases hxRS : x ∈ RS
    · rw [hRS_eq3 x hxRS] at h1; omega
    · rw [hY_eq6 x (Finset.mem_sdiff.mpr ⟨hxS, hxRS⟩)] at h1; omega
  obtain ⟨x2, hx2⟩ := Finset.card_pos.mp (by omega :
    0 < ((S \ {x₁}).filter (fun x => ((I \ {u₁}).filter (G.Adj x)).card ≤ r')).card)
  obtain ⟨u2, hu2⟩ := Finset.card_pos.mp (by omega :
    0 < ((I \ {u₁}).filter (fun u => ((S \ {x₁}).filter (G.Adj u)).card ≤ q')).card)
  have hr'_ge2 : 2 ≤ r' := le_trans (hdS' x2 (Finset.mem_filter.mp hx2).1) (Finset.mem_filter.mp hx2).2
  have hq'_ge4 : 4 ≤ q' := le_trans (hdI' u2 (Finset.mem_filter.mp hu2).1) (Finset.mem_filter.mp hu2).2
  by_cases hq4 : q' = 4
  · have hsub : (I \ {u₁}).filter (fun u => ((S \ {x₁}).filter (G.Adj u)).card ≤ 4) ⊆ (I.filter (G.Adj x₁)).erase u₁ := by
      intro u hu
      have huI' := (Finset.mem_filter.mp hu).1
      have huI := (Finset.mem_sdiff.mp huI').1
      have hne : u ≠ u₁ := fun h => (Finset.mem_sdiff.mp huI').2 (by simp [h])
      refine Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨huI, ?_⟩⟩
      by_contra hno
      have heq := biu_card_filter_sdiff_eq_of_not_adj S {x₁} u (fun b hb h => hno (Finset.mem_singleton.mp hb ▸ h).symm)
      have := hdegI u huI; have := (Finset.mem_filter.mp hu).2; omega
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hu₁I, hx₁u₁⟩), hRS_eq3 x₁ hx₁RS] at hle
    subst hq4; omega
  · by_cases hq5 : q' = 5
    · have hsub : (S \ {x₁}).filter (fun x => ((I \ {u₁}).filter (G.Adj x)).card ≤ r') ⊆ RS.erase x₁ := by
        intro x hx
        have hxS' := (Finset.mem_filter.mp hx).1
        have hxS := (Finset.mem_sdiff.mp hxS').1
        have hne : x ≠ x₁ := fun h => (Finset.mem_sdiff.mp hxS').2 (by simp [h])
        refine Finset.mem_erase.mpr ⟨hne, ?_⟩
        by_contra hnot
        have h1 := biu_card_filter_sdiff_ge (G := G) I {u₁} x
        rw [Finset.card_singleton, hY_eq6 x (Finset.mem_sdiff.mpr ⟨hxS, hnot⟩)] at h1
        have := (Finset.mem_filter.mp hx).2; omega
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hx₁RS, hRSc3] at hle; omega
    · have hsub : (S \ {x₁}).filter (fun x => ((I \ {u₁}).filter (G.Adj x)).card ≤ r') ⊆ (RS.filter (G.Adj u₁)).erase x₁ := by
        intro x hx
        have hxS' := (Finset.mem_filter.mp hx).1
        have hxS := (Finset.mem_sdiff.mp hxS').1
        have hne : x ≠ x₁ := fun h => (Finset.mem_sdiff.mp hxS').2 (by simp [h])
        have hxRS : x ∈ RS := by
          by_contra hnot
          have h1 := biu_card_filter_sdiff_ge (G := G) I {u₁} x
          rw [Finset.card_singleton, hY_eq6 x (Finset.mem_sdiff.mpr ⟨hxS, hnot⟩)] at h1
          have := (Finset.mem_filter.mp hx).2; omega
        refine Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨hxRS, ?_⟩⟩
        by_contra hno
        have heq := biu_card_filter_sdiff_eq_of_not_adj I {u₁} x (fun b hb h => hno (Finset.mem_singleton.mp hb ▸ h).symm)
        rw [hRS_eq3 x hxRS] at heq
        have := (Finset.mem_filter.mp hx).2; omega
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hx₁RS, hx₁u₁.symm⟩)] at hle; omega

private lemma biu_k5_m9_case4 [Nontrivial α]
    {G : SimpleGraph α} {S I : Finset α}
    (hdisj : Disjoint S I) (hcov : S ∪ I = Finset.univ)
    (hSc : S.card = 9) (hIc : I.card = 9)
    (hdegI : open scoped Classical in ∀ u ∈ I, 5 ≤ (S.filter (G.Adj u)).card)
    (hdef : open scoped Classical in ∑ x ∈ S, (6 - (I.filter (G.Adj x)).card) ≤ 9)
    (hHall : open scoped Classical in ∀ X ⊆ S, 2 ≤ X.card → X.card < 9 →
      X.card + 1 ≤ (I.filter (fun u => ∃ x ∈ X, G.Adj x u)).card)
    (hRS4 : open scoped Classical in 4 ≤ (S.filter (fun x => (I.filter (G.Adj x)).card ≤ 4)).card) :
    HasHamiltonianPath G := by
  classical
  set RS := S.filter (fun x => (I.filter (G.Adj x)).card ≤ 4)
  have hX_sub : RS ⊆ S := Finset.filter_subset _ S
  have hRSc4 : RS.card = 4 := by
    have hge : RS.card * 2 ≤ 9 := by
      calc RS.card * 2 = ∑ _x ∈ RS, 2 := by simp
        _ ≤ ∑ x ∈ RS, (6 - (I.filter (G.Adj x)).card) :=
            Finset.sum_le_sum (fun x hx => by have := (Finset.mem_filter.mp hx).2; omega)
        _ ≤ ∑ x ∈ S, (6 - (I.filter (G.Adj x)).card) := Finset.sum_le_sum_of_subset hX_sub
        _ ≤ 9 := hdef
    omega
  have hRS_ge3 : ∀ x ∈ RS, 3 ≤ (I.filter (G.Adj x)).card := by
    intro x hx
    by_contra hlt3
    have hsplit := (Finset.add_sum_erase RS (fun z => 6 - (I.filter (G.Adj z)).card) hx).symm
    have her : (RS.erase x).card * 2 ≤ ∑ z ∈ RS.erase x, (6 - (I.filter (G.Adj z)).card) := by
      calc (RS.erase x).card * 2 = ∑ _z ∈ RS.erase x, 2 := by simp
        _ ≤ ∑ z ∈ RS.erase x, (6 - (I.filter (G.Adj z)).card) :=
            Finset.sum_le_sum (fun z hz => by have := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hz)).2; omega)
    have htot := Finset.sum_le_sum_of_subset (f := fun z => 6 - (I.filter (G.Adj z)).card) hX_sub
    rw [Finset.card_erase_of_mem hx, hRSc4] at her; omega
  have hY_ge5 : ∀ y ∈ S \ RS, 5 ≤ (I.filter (G.Adj y)).card := by
    intro y hy
    have hyS := (Finset.mem_sdiff.mp hy).1
    have hyNR := (Finset.mem_sdiff.mp hy).2
    by_contra hlt5; exact hyNR (Finset.mem_filter.mpr ⟨hyS, by omega⟩)
  set U := I.filter (fun u => ∃ x ∈ RS, G.Adj x u)
  have hU5 : 5 ≤ U.card := by
    have h := hHall RS hX_sub (by omega) (by omega)
    change RS.card + 1 ≤ U.card at h; omega
  have hex_peel : ∃ x₁ ∈ RS, ∃ u₁ ∈ I, G.Adj x₁ u₁ ∧
      (∀ x ∈ S \ {x₁}, 3 ≤ ((I \ {u₁}).filter (G.Adj x)).card) ∧
      ((S \ {x₁}).filter (fun x => ((I \ {u₁}).filter (G.Adj x)).card ≤ 3)).card ≤ 2 := by
    by_cases hex3 : ∃ x₀ ∈ RS, (I.filter (G.Adj x₀)).card = 3
    · obtain ⟨x₀, hx₀RS, hx₀d3⟩ := hex3
      have hRS_other4 : ∀ x ∈ RS.erase x₀, (I.filter (G.Adj x)).card = 4 := by
        intro x hx
        have hxRS := Finset.mem_of_mem_erase hx
        by_contra hne4
        have hxd3 : (I.filter (G.Adj x)).card = 3 := by
          have := hRS_ge3 x hxRS; have := (Finset.mem_filter.mp hxRS).2; omega
        have hsplit := (Finset.add_sum_erase RS (fun z => 6 - (I.filter (G.Adj z)).card) hx₀RS).symm
        have hsplit2 := (Finset.add_sum_erase (RS.erase x₀) (fun z => 6 - (I.filter (G.Adj z)).card) hx).symm
        have hrem : ((RS.erase x₀).erase x).card * 2 ≤ ∑ z ∈ (RS.erase x₀).erase x, (6 - (I.filter (G.Adj z)).card) := by
          calc ((RS.erase x₀).erase x).card * 2 = ∑ _z ∈ (RS.erase x₀).erase x, 2 := by simp
            _ ≤ ∑ z ∈ (RS.erase x₀).erase x, (6 - (I.filter (G.Adj z)).card) :=
                Finset.sum_le_sum (fun z hz => by
                  have := (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz))).2; omega)
        have htot := Finset.sum_le_sum_of_subset (f := fun z => 6 - (I.filter (G.Adj z)).card) hX_sub
        rw [Finset.card_erase_of_mem hx, Finset.card_erase_of_mem hx₀RS, hRSc4] at hrem; omega
      by_cases hgood0 : ∃ u₁ ∈ I.filter (G.Adj x₀), ((RS.erase x₀).filter (G.Adj u₁)).card ≤ 2
      · obtain ⟨u₁, hu₁m, hu₁le2⟩ := hgood0
        have hu₁I := (Finset.mem_filter.mp hu₁m).1
        have hx₀u₁ := (Finset.mem_filter.mp hu₁m).2
        refine ⟨x₀, hx₀RS, u₁, hu₁I, hx₀u₁, ?_, ?_⟩
        · intro x hx
          have hxS := (Finset.mem_sdiff.mp hx).1
          have hne : x ≠ x₀ := fun h => (Finset.mem_sdiff.mp hx).2 (by simp [h])
          have h1 := biu_card_filter_sdiff_ge (G := G) I {u₁} x
          rw [Finset.card_singleton] at h1
          by_cases hxRS : x ∈ RS
          · rw [hRS_other4 x (Finset.mem_erase.mpr ⟨hne, hxRS⟩)] at h1; omega
          · have := hY_ge5 x (Finset.mem_sdiff.mpr ⟨hxS, hxRS⟩); omega
        · have hsub : (S \ {x₀}).filter (fun x => ((I \ {u₁}).filter (G.Adj x)).card ≤ 3) ⊆
              (RS.erase x₀).filter (G.Adj u₁) := by
            intro x hx
            have hxS' := (Finset.mem_filter.mp hx).1
            have hxS := (Finset.mem_sdiff.mp hxS').1
            have hne : x ≠ x₀ := fun h => (Finset.mem_sdiff.mp hxS').2 (by simp [h])
            have hle3 := (Finset.mem_filter.mp hx).2
            have hxRS : x ∈ RS := by
              by_contra hnot
              have h1 := biu_card_filter_sdiff_ge (G := G) I {u₁} x
              rw [Finset.card_singleton] at h1
              have := hY_ge5 x (Finset.mem_sdiff.mpr ⟨hxS, hnot⟩); omega
            refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, hxRS⟩, ?_⟩
            by_contra hno
            have heq := biu_card_filter_sdiff_eq_of_not_adj I {u₁} x (fun b hb h => hno (Finset.mem_singleton.mp hb ▸ h).symm)
            rw [hRS_other4 x (Finset.mem_erase.mpr ⟨hne, hxRS⟩)] at heq; omega
          exact (Finset.card_le_card hsub).trans hu₁le2
      · push Not at hgood0
        have hall3 : ∀ u ∈ I.filter (G.Adj x₀), ∀ x ∈ RS.erase x₀, G.Adj x u := by
          intro u hu x hx
          have hge3 : 3 ≤ ((RS.erase x₀).filter (G.Adj u)).card := by have := hgood0 u hu; omega
          have hc3 : (RS.erase x₀).card = 3 := by rw [Finset.card_erase_of_mem hx₀RS, hRSc4]
          have heq : (RS.erase x₀).filter (G.Adj u) = RS.erase x₀ :=
            Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
          exact (Finset.mem_filter.mp (heq.symm ▸ hx)).2.symm
        set N₀ := I.filter (G.Adj x₀)
        have hN₀U : N₀ ⊆ U := fun u hu =>
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, x₀, hx₀RS, (Finset.mem_filter.mp hu).2⟩
        set U' := U \ N₀
        have hU'c : 2 ≤ U'.card := by rw [Finset.card_sdiff_of_subset hN₀U, hx₀d3]; omega
        have hsumU' : ∑ u ∈ U', ((RS.erase x₀).filter (G.Adj u)).card = 3 := by
          rw [← biu_sum_deg_eq (RS.erase x₀) U']
          calc ∑ x ∈ RS.erase x₀, (U'.filter (G.Adj x)).card
              = ∑ _x ∈ RS.erase x₀, 1 := Finset.sum_congr rfl (fun x hx => by
                have hsub : I.filter (G.Adj x) ⊆ U := fun u hu =>
                  Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, x, Finset.mem_of_mem_erase hx,
                    (Finset.mem_filter.mp hu).2⟩
                have hU_eq : U.filter (G.Adj x) = I.filter (G.Adj x) := by
                  ext u; simp only [Finset.mem_filter]
                  exact ⟨fun ⟨huU, hxu⟩ => ⟨(Finset.mem_filter.mp huU).1, hxu⟩,
                    fun ⟨huI, hxu⟩ => ⟨hsub (Finset.mem_filter.mpr ⟨huI, hxu⟩), hxu⟩⟩
                have hN₀_eq : N₀.filter (G.Adj x) = N₀ := by
                  ext u; simp only [Finset.mem_filter, and_iff_left_iff_imp]
                  exact fun hu => hall3 u hu x hx
                have hadd := biu_card_filter_sdiff_add (G := G) hN₀U x
                rw [hU_eq, hN₀_eq, hRS_other4 x hx, hx₀d3] at hadd
                change (U'.filter (G.Adj x)).card + 3 = 4 at hadd; omega)
            _ = 3 := by rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hx₀RS, hRSc4]
        obtain ⟨u₁, hu₁U', hu₁lt2⟩ := biu_exists_lt_of_sum_lt (d := 2)
          (by omega : ∑ u ∈ U', ((RS.erase x₀).filter (G.Adj u)).card < 2 * U'.card)
        have hu₁U : u₁ ∈ U := (Finset.mem_sdiff.mp hu₁U').1
        have hu₁NN₀ : u₁ ∉ N₀ := (Finset.mem_sdiff.mp hu₁U').2
        have hu₁I : u₁ ∈ I := (Finset.mem_filter.mp hu₁U).1
        have hnx₀u₁ : ¬G.Adj x₀ u₁ := fun h => hu₁NN₀ (Finset.mem_filter.mpr ⟨hu₁I, h⟩)
        obtain ⟨x₁, hx₁RS, hx₁u₁⟩ := (Finset.mem_filter.mp hu₁U).2
        have hx10 : x₁ ≠ x₀ := fun h => hnx₀u₁ (h ▸ hx₁u₁)
        have hx₁_uniq : ∀ x ∈ RS.erase x₀, G.Adj x u₁ → x = x₁ := by
          intro x hx hxu
          by_contra hne
          have hsub : ({x, x₁} : Finset α) ⊆ (RS.erase x₀).filter (G.Adj u₁) := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨hx, hxu.symm⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hx10, hx₁RS⟩, hx₁u₁.symm⟩
          have := Finset.card_le_card hsub; rw [Finset.card_pair hne] at this; omega
        refine ⟨x₁, hx₁RS, u₁, hu₁I, hx₁u₁, ?_, ?_⟩
        · intro x hx
          have hxS := (Finset.mem_sdiff.mp hx).1
          by_cases hx0 : x = x₀
          · subst hx0
            rw [biu_card_filter_sdiff_eq_of_not_adj I {u₁} x (fun b hb h => hnx₀u₁ (Finset.mem_singleton.mp hb ▸ h)), hx₀d3]
          · have h1 := biu_card_filter_sdiff_ge (G := G) I {u₁} x
            rw [Finset.card_singleton] at h1
            by_cases hxRS : x ∈ RS
            · rw [hRS_other4 x (Finset.mem_erase.mpr ⟨hx0, hxRS⟩)] at h1; omega
            · have := hY_ge5 x (Finset.mem_sdiff.mpr ⟨hxS, hxRS⟩); omega
        · have hsub : (S \ {x₁}).filter (fun x => ((I \ {u₁}).filter (G.Adj x)).card ≤ 3) ⊆ {x₀} := by
            intro x hx
            rw [Finset.mem_singleton]
            by_contra hx0
            have hxS' := (Finset.mem_filter.mp hx).1
            have hxS := (Finset.mem_sdiff.mp hxS').1
            have hne1 : x ≠ x₁ := fun h => (Finset.mem_sdiff.mp hxS').2 (by simp [h])
            have hle3 := (Finset.mem_filter.mp hx).2
            by_cases hxRS : x ∈ RS
            · have hnxu₁ : ¬G.Adj x u₁ := fun h => hne1 (hx₁_uniq x (Finset.mem_erase.mpr ⟨hx0, hxRS⟩) h)
              have heq := biu_card_filter_sdiff_eq_of_not_adj I {u₁} x (fun b hb h => hnxu₁ (Finset.mem_singleton.mp hb ▸ h))
              rw [hRS_other4 x (Finset.mem_erase.mpr ⟨hx0, hxRS⟩)] at heq; omega
            · have h1 := biu_card_filter_sdiff_ge (G := G) I {u₁} x
              rw [Finset.card_singleton] at h1
              have := hY_ge5 x (Finset.mem_sdiff.mpr ⟨hxS, hxRS⟩); omega
          have := Finset.card_le_card hsub; rw [Finset.card_singleton] at this; omega
    · push Not at hex3
      have hRS_eq4 : ∀ x ∈ RS, (I.filter (G.Adj x)).card = 4 := by
        intro x hx; have := hRS_ge3 x hx; have := (Finset.mem_filter.mp hx).2; have := hex3 x hx; omega
      have hsumU : ∑ u ∈ U, (RS.filter (G.Adj u)).card = 16 := by
        have h1 : ∑ u ∈ U, (RS.filter (G.Adj u)).card = ∑ u ∈ I, (RS.filter (G.Adj u)).card := by
          refine Finset.sum_subset (Finset.filter_subset _ I) (fun u huI huNU => ?_)
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro x hxRS hux; exact huNU (Finset.mem_filter.mpr ⟨huI, x, hxRS, hux.symm⟩)
        rw [h1, ← biu_sum_deg_eq RS I]
        calc ∑ x ∈ RS, (I.filter (G.Adj x)).card = ∑ _x ∈ RS, 4 :=
              Finset.sum_congr rfl (fun x hx => hRS_eq4 x hx)
          _ = 16 := by simp [hRSc4]
      obtain ⟨u₁, hu₁U, hu₁lt4⟩ := biu_exists_lt_of_sum_lt (d := 4)
        (by omega : ∑ u ∈ U, (RS.filter (G.Adj u)).card < 4 * U.card)
      have hu₁I : u₁ ∈ I := (Finset.mem_filter.mp hu₁U).1
      obtain ⟨x₁, hx₁RS, hx₁u₁⟩ := (Finset.mem_filter.mp hu₁U).2
      refine ⟨x₁, hx₁RS, u₁, hu₁I, hx₁u₁, ?_, ?_⟩
      · intro x hx
        have hxS := (Finset.mem_sdiff.mp hx).1
        have h1 := biu_card_filter_sdiff_ge (G := G) I {u₁} x
        rw [Finset.card_singleton] at h1
        by_cases hxRS : x ∈ RS
        · rw [hRS_eq4 x hxRS] at h1; omega
        · have := hY_ge5 x (Finset.mem_sdiff.mpr ⟨hxS, hxRS⟩); omega
      · have hsub : (S \ {x₁}).filter (fun x => ((I \ {u₁}).filter (G.Adj x)).card ≤ 3) ⊆
            (RS.filter (G.Adj u₁)).erase x₁ := by
          intro x hx
          have hxS' := (Finset.mem_filter.mp hx).1
          have hxS := (Finset.mem_sdiff.mp hxS').1
          have hne1 : x ≠ x₁ := fun h => (Finset.mem_sdiff.mp hxS').2 (by simp [h])
          have hle3 := (Finset.mem_filter.mp hx).2
          have hxRS : x ∈ RS := by
            by_contra hnot
            have h1 := biu_card_filter_sdiff_ge (G := G) I {u₁} x
            rw [Finset.card_singleton] at h1
            have := hY_ge5 x (Finset.mem_sdiff.mpr ⟨hxS, hnot⟩); omega
          refine Finset.mem_erase.mpr ⟨hne1, Finset.mem_filter.mpr ⟨hxRS, ?_⟩⟩
          by_contra hno
          have heq := biu_card_filter_sdiff_eq_of_not_adj I {u₁} x (fun b hb h => hno (Finset.mem_singleton.mp hb ▸ h).symm)
          rw [hRS_eq4 x hxRS] at heq; omega
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hx₁RS, hx₁u₁.symm⟩)] at hle; omega
  obtain ⟨x₁, hx₁RS, u₁, hu₁I, hx₁u₁, hS'_ge3, hS'_le2⟩ := hex_peel
  have hx₁S : x₁ ∈ S := hX_sub hx₁RS
  have hlink : ∃ y ∈ S \ {x₁}, G.Adj u₁ y := by
    have h1 := biu_card_filter_sdiff_ge (G := G) S {x₁} u₁
    rw [Finset.card_singleton] at h1; have := hdegI u₁ hu₁I
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < ((S \ {x₁}).filter (G.Adj u₁)).card)
    exact ⟨y, (Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2⟩
  refine biu_hamPath_of_peel1 hdisj hcov hSc hIc (by omega) hx₁S hu₁I hx₁u₁ hlink ?_
  intro r' q' hr' hq' hrq' ⟨hX', hY'⟩
  have hdI' : ∀ u ∈ I \ {u₁}, 4 ≤ ((S \ {x₁}).filter (G.Adj u)).card := by
    intro u hu
    have h1 := biu_card_filter_sdiff_ge (G := G) S {x₁} u
    rw [Finset.card_singleton] at h1; have := hdegI u (Finset.mem_sdiff.mp hu).1; omega
  obtain ⟨x2, hx2⟩ := Finset.card_pos.mp (by omega :
    0 < ((S \ {x₁}).filter (fun x => ((I \ {u₁}).filter (G.Adj x)).card ≤ r')).card)
  obtain ⟨u2, hu2⟩ := Finset.card_pos.mp (by omega :
    0 < ((I \ {u₁}).filter (fun u => ((S \ {x₁}).filter (G.Adj u)).card ≤ q')).card)
  have hr'_ge3 : 3 ≤ r' := le_trans (hS'_ge3 x2 (Finset.mem_filter.mp hx2).1) (Finset.mem_filter.mp hx2).2
  have hq'_ge4 : 4 ≤ q' := le_trans (hdI' u2 (Finset.mem_filter.mp hu2).1) (Finset.mem_filter.mp hu2).2
  by_cases hq4 : q' = 4
  · have hsub : (I \ {u₁}).filter (fun u => ((S \ {x₁}).filter (G.Adj u)).card ≤ 4) ⊆ (I.filter (G.Adj x₁)).erase u₁ := by
      intro u hu
      have huI' := (Finset.mem_filter.mp hu).1
      have huI := (Finset.mem_sdiff.mp huI').1
      have hne : u ≠ u₁ := fun h => (Finset.mem_sdiff.mp huI').2 (by simp [h])
      refine Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨huI, ?_⟩⟩
      by_contra hno
      have heq := biu_card_filter_sdiff_eq_of_not_adj S {x₁} u (fun b hb h => hno (Finset.mem_singleton.mp hb ▸ h).symm)
      have := hdegI u huI; have := (Finset.mem_filter.mp hu).2; omega
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hu₁I, hx₁u₁⟩)] at hle
    have hx₁d4 : (I.filter (G.Adj x₁)).card ≤ 4 := (Finset.mem_filter.mp hx₁RS).2
    subst hq4; omega
  · have hr'3 : r' = 3 := by omega
    have hq'5 : q' = 5 := by omega
    subst hr'3; subst hq'5; omega

private lemma biu_balanced_indep_k5_m9 [Nontrivial α]
    {G : SimpleGraph α} {S I : Finset α}
    (hdisj : Disjoint S I) (hcov : S ∪ I = Finset.univ)
    (hSc : S.card = 9) (hIc : I.card = 9)
    (hdegI : open scoped Classical in ∀ u ∈ I, 5 ≤ (S.filter (G.Adj u)).card)
    (hdegS_ub : open scoped Classical in ∀ x ∈ S, (I.filter (G.Adj x)).card ≤ 6)
    (hdegS_lb : open scoped Classical in ∀ x ∈ S, 1 ≤ (I.filter (G.Adj x)).card)
    (hdef : open scoped Classical in ∑ x ∈ S, (6 - (I.filter (G.Adj x)).card) ≤ 9)
    (hHall : open scoped Classical in ∀ X ⊆ S, 2 ≤ X.card → X.card < 9 →
      X.card + 1 ≤ (I.filter (fun u => ∃ x ∈ X, G.Adj x u)).card) :
    HasHamiltonianPath G := by
  classical
  by_cases hex1 : ∃ x₀ ∈ S, (I.filter (G.Adj x₀)).card = 1
  · obtain ⟨x₀, hx₀S, hx₀d⟩ := hex1
    exact biu_k5_m9_case1 hdisj hcov hSc hIc hdegI hdef hHall hx₀S hx₀d
  push Not at hex1
  have hdegS_ge2 : ∀ x ∈ S, 2 ≤ (I.filter (G.Adj x)).card := by
    intro x hx; have := hdegS_lb x hx; have := hex1 x hx; omega
  by_cases hchv_ok : ∀ r q : ℕ, r < 9 → q < 9 → r + q ≤ 9 →
      ¬(9 - q ≤ (S.filter (fun x => (I.filter (G.Adj x)).card ≤ r)).card ∧
        9 - r ≤ (I.filter (fun u => (S.filter (G.Adj u)).card ≤ q)).card)
  · exact biu_hamPath_of_bipHamCycle hdisj hcov (by omega)
      (biu_bipHamCycle_of_finset_chvatal (by omega) hSc hIc hchv_ok)
  push Not at hchv_ok
  obtain ⟨r, q, hr, hq, hrq, hX, hY⟩ := hchv_ok
  obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < (S.filter (fun x => (I.filter (G.Adj x)).card ≤ r)).card)
  obtain ⟨u0, hu0⟩ := Finset.card_pos.mp (by omega : 0 < (I.filter (fun u => (S.filter (G.Adj u)).card ≤ q)).card)
  have hr_ge2 : 2 ≤ r := le_trans (hdegS_ge2 x0 (Finset.mem_filter.mp hx0).1) (Finset.mem_filter.mp hx0).2
  have hq_ge5 : 5 ≤ q := le_trans (hdegI u0 (Finset.mem_filter.mp hu0).1) (Finset.mem_filter.mp hu0).2
  let RS := S.filter (fun x => (I.filter (G.Adj x)).card ≤ r)
  have hlb : (9 - q) * (6 - r) ≤ 9 := by
    calc (9 - q) * (6 - r) ≤ RS.card * (6 - r) := Nat.mul_le_mul_right _ hX
      _ = ∑ _x ∈ RS, (6 - r) := by simp
      _ ≤ ∑ x ∈ RS, (6 - (I.filter (G.Adj x)).card) :=
          Finset.sum_le_sum (fun x hx => by have := (Finset.mem_filter.mp hx).2; omega)
      _ ≤ ∑ x ∈ S, (6 - (I.filter (G.Adj x)).card) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ 9 := hdef
  have hcases : (r = 2 ∧ q = 7) ∨ (r = 3 ∧ q = 6) ∨ (r = 4 ∧ q = 5) := by
    have hq_cases : q = 5 ∨ q = 6 ∨ q = 7 := by omega
    rcases hq_cases with rfl | rfl | rfl
    · have hr_cases : r = 2 ∨ r = 3 ∨ r = 4 := by omega
      rcases hr_cases with rfl | rfl | rfl <;> omega
    · have hr_cases : r = 2 ∨ r = 3 := by omega
      rcases hr_cases with rfl | rfl <;> omega
    · omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hRS2 : 2 ≤ RS.card := hX
    obtain ⟨x₁, hx₁RS, x₂, hx₂RS, hx12⟩ := Finset.one_lt_card.mp (by omega : 1 < RS.card)
    have hx₁S : x₁ ∈ S := (Finset.mem_filter.mp hx₁RS).1
    have hx₂S : x₂ ∈ S := (Finset.mem_filter.mp hx₂RS).1
    have hx₁d : (I.filter (G.Adj x₁)).card = 2 := by
      have := hdegS_ge2 x₁ hx₁S; have := (Finset.mem_filter.mp hx₁RS).2; omega
    have hx₂d : (I.filter (G.Adj x₂)).card = 2 := by
      have := hdegS_ge2 x₂ hx₂S; have := (Finset.mem_filter.mp hx₂RS).2; omega
    have hS02 : ({x₁, x₂} : Finset α) ⊆ S := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hS'c : (S \ {x₁, x₂}).card = 7 := by rw [Finset.card_sdiff_of_subset hS02, Finset.card_pair hx12, hSc]
    have hdef' : ∑ y ∈ S \ {x₁, x₂}, (6 - (I.filter (G.Adj y)).card) ≤ 1 := by
      have hsplit : ∑ x ∈ S, (6 - (I.filter (G.Adj x)).card) =
          (∑ x ∈ ({x₁, x₂} : Finset α), (6 - (I.filter (G.Adj x)).card)) +
          ∑ y ∈ S \ {x₁, x₂}, (6 - (I.filter (G.Adj y)).card) := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hS02]
      rw [Finset.sum_pair hx12, hx₁d, hx₂d] at hsplit; omega
    have hS'_ge5 : ∀ y ∈ S \ {x₁, x₂}, 5 ≤ (I.filter (G.Adj y)).card := by
      intro y hy
      have h1 := Finset.single_le_sum (f := fun z => 6 - (I.filter (G.Adj z)).card)
        (fun _ _ => Nat.zero_le _) hy
      omega
    have hS'_lt6_le1 : ((S \ {x₁, x₂}).filter (fun y => (I.filter (G.Adj y)).card ≤ 5)).card ≤ 1 := by
      calc ((S \ {x₁, x₂}).filter (fun y => (I.filter (G.Adj y)).card ≤ 5)).card
          = ∑ _y ∈ (S \ {x₁, x₂}).filter (fun y => (I.filter (G.Adj y)).card ≤ 5), 1 := by simp
        _ ≤ ∑ y ∈ (S \ {x₁, x₂}).filter (fun y => (I.filter (G.Adj y)).card ≤ 5), (6 - (I.filter (G.Adj y)).card) :=
            Finset.sum_le_sum (fun y hy => by have := (Finset.mem_filter.mp hy).2; omega)
        _ ≤ ∑ y ∈ S \ {x₁, x₂}, (6 - (I.filter (G.Adj y)).card) :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ ≤ 1 := hdef'
    by_cases hinter : ((I.filter (G.Adj x₁)) ∩ (I.filter (G.Adj x₂))).Nonempty
    · exact biu_k5_m9_case2a hdisj hcov hSc hIc hdegI hx₁S hx₂S hx12 hx₂d hS'_ge5 hS'_lt6_le1 hinter
    · exact biu_k5_m9_case2b hdisj hcov hSc hIc hdegI hx₁S hx₂S hx12 hx₁d hx₂d hS'c hS'_ge5 hS'_lt6_le1
        (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hinter))
  · exact biu_k5_m9_case3 hdisj hcov hSc hIc hdegI hdegS_ub hdef hHall hX
  · exact biu_k5_m9_case4 hdisj hcov hSc hIc hdegI hdef hHall hX

/-- **UNCONDITIONAL BALANCED-PARTITION TRACEABILITY AT `(κ = 5, |I| = 9)` (ORDER 18)**:
Every finite connected WOWII #199 graph `G` with `vertexConnectivity G = 5` and an independent set
`I` of size `9` with `2 * |I| = |V(G)|` (arbitrary induced subgraph on `V \ I`) has a Hamiltonian
path! -/
theorem wow199_traceable_of_balanced_indep_k5_m9 [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hk5 : vertexConnectivity G = 5)
    (I : Finset α) (hIind : G.IsIndepSet (I : Set α))
    (hbal : 2 * I.card = Fintype.card α)
    (hI9 : I.card = 9) :
    HasHamiltonianPath G := by
  classical
  obtain ⟨hdisj, hcov, hSc, hdegI, hdegS_ub, hdegS_lb, hdef, hHall⟩ :=
    biu_balanced_invariants G hconn hκ I hIind hbal (by omega) (by omega)
  rw [hk5] at hdegI hdegS_ub hdef
  rw [hI9] at hSc hdef hHall
  exact biu_balanced_indep_k5_m9 hdisj hcov hSc hI9 hdegI hdegS_ub hdegS_lb hdef hHall

/-! ### Section 3: Unified Longest-Path Bipartite Dirac Theorem (`κ = 4, |S| = |I| = 8, δ_S ≥ 3`) -/

private def BipAdj (G : SimpleGraph α) (S I : Finset α) (a b : α) : Prop :=
  G.Adj a b ∧ ((a ∈ S ∧ b ∈ I) ∨ (a ∈ I ∧ b ∈ S))

omit [Fintype α] [DecidableEq α] in
private lemma biu_bipAdj_symm {G : SimpleGraph α} {S I : Finset α} {a b : α}
    (h : BipAdj G S I a b) : BipAdj G S I b a :=
  ⟨h.1.symm, h.2.elim (fun ⟨ha, hb⟩ => Or.inr ⟨hb, ha⟩) (fun ⟨ha, hb⟩ => Or.inl ⟨hb, ha⟩)⟩

omit [Fintype α] [DecidableEq α] in
private lemma biu_bipAdj_SI {G : SimpleGraph α} {S I : Finset α} {a b : α}
    (ha : a ∈ S) (hb : b ∈ I) (hab : G.Adj a b) : BipAdj G S I a b :=
  ⟨hab, Or.inl ⟨ha, hb⟩⟩

omit [Fintype α] [DecidableEq α] in
private lemma biu_bipAdj_IS {G : SimpleGraph α} {S I : Finset α} {a b : α}
    (ha : a ∈ I) (hb : b ∈ S) (hab : G.Adj a b) : BipAdj G S I a b :=
  ⟨hab, Or.inr ⟨ha, hb⟩⟩

omit [Fintype α] [DecidableEq α] in
private lemma biu_isChain_adj_of_bipAdj {G : SimpleGraph α} {S I : Finset α} {L : List α}
    (h : L.IsChain (BipAdj G S I)) : L.IsChain G.Adj :=
  h.imp (fun _ _ hab => hab.1)

omit [Fintype α] [DecidableEq α] in
private lemma biu_isChain_bipAdj_reverse {G : SimpleGraph α} {S I : Finset α} {L : List α}
    (h : L.IsChain (BipAdj G S I)) : L.reverse.IsChain (BipAdj G S I) := by
  rw [List.isChain_reverse]
  exact h.imp (fun _ _ hab => biu_bipAdj_symm hab)

omit [Fintype α] [DecidableEq α] in
private lemma biu_altPath_of_fn {G : SimpleGraph α} {S I : Finset α} {N : ℕ}
    (seq : Fin N → α) (hinj : Function.Injective seq)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < N), BipAdj G S I (seq ⟨i, by omega⟩) (seq ⟨i + 1, hi⟩)) :
    ∃ L : List α, L.Nodup ∧ L.IsChain (BipAdj G S I) ∧ L.length = N := by
  refine ⟨List.ofFn seq, List.nodup_ofFn.mpr hinj, ?_, List.length_ofFn⟩
  rw [List.isChain_iff_getElem]
  intro i hi
  rw [List.length_ofFn] at hi
  simp only [List.getElem_ofFn]
  exact hstep i hi

private lemma biu_hamPath_of_altPath16 [Nonempty α]
    {G : SimpleGraph α} {S I : Finset α}
    (hdisj : Disjoint S I) (hcov : S ∪ I = Finset.univ)
    (hSc : S.card = 8) (hIc : I.card = 8)
    {L : List α} (hnd : L.Nodup) (hch : L.IsChain (BipAdj G S I)) (hlen : L.length = 16) :
    HasHamiltonianPath G := by
  have hcard : Fintype.card α = 16 := by
    have hsum : S.card + I.card = Fintype.card α := by
      rw [← Finset.card_union_of_disjoint hdisj, hcov, Finset.card_univ]
    omega
  have hfull : L.toFinset = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [List.toFinset_card_of_nodup hnd, hlen, hcard]
  exact hasHamiltonianPath_of_chain L hnd (biu_isChain_adj_of_bipAdj hch)
    (fun v => List.mem_toFinset.mp (hfull.symm ▸ Finset.mem_univ v))

/-- Alternating even path of length `2p` (`xs 0, us 0, ..., xs (p-1), us (p-1)`). -/
private structure EvenAltPath (G : SimpleGraph α) (S I : Finset α) (p : ℕ) where
  xs : Fin p → α
  us : Fin p → α
  hxs : ∀ i, xs i ∈ S
  hus : ∀ i, us i ∈ I
  hxs_inj : Function.Injective xs
  hus_inj : Function.Injective us
  hfg : ∀ i : Fin p, G.Adj (xs i) (us i)
  hgf : ∀ (i : ℕ) (hi : i + 1 < p), G.Adj (us ⟨i, by omega⟩) (xs ⟨i + 1, hi⟩)

/-- Alternating odd path of length `2p + 1` with both endpoints in `S`. -/
private structure OddSAltPath (G : SimpleGraph α) (S I : Finset α) (p : ℕ) where
  xs : Fin (p + 1) → α
  us : Fin p → α
  hxs : ∀ i, xs i ∈ S
  hus : ∀ i, us i ∈ I
  hxs_inj : Function.Injective xs
  hus_inj : Function.Injective us
  hfg : ∀ i : Fin p, G.Adj (xs ⟨i.1, by omega⟩) (us i)
  hgf : ∀ i : Fin p, G.Adj (us i) (xs ⟨i.1 + 1, by omega⟩)

/-- Alternating odd path of length `2p + 1` with both endpoints in `I`. -/
private structure OddIAltPath (G : SimpleGraph α) (S I : Finset α) (p : ℕ) where
  us : Fin (p + 1) → α
  xs : Fin p → α
  hus : ∀ i, us i ∈ I
  hxs : ∀ i, xs i ∈ S
  hus_inj : Function.Injective us
  hxs_inj : Function.Injective xs
  hfg : ∀ i : Fin p, G.Adj (us ⟨i.1, by omega⟩) (xs i)
  hgf : ∀ i : Fin p, G.Adj (xs i) (us ⟨i.1 + 1, by omega⟩)

omit [Fintype α] [DecidableEq α] in
private lemma biu_oddSPath_to_list {G : SimpleGraph α} {S I : Finset α} {p : ℕ}
    (hdisj : Disjoint S I) (P : OddSAltPath G S I p) :
    ∃ L : List α, L.Nodup ∧ L.IsChain (BipAdj G S I) ∧ L.length = 2 * p + 1 := by
  let seq : Fin (2 * p + 1) → α := fun i =>
    if _ : i.1 % 2 = 0 then P.xs ⟨i.1 / 2, by omega⟩ else P.us ⟨i.1 / 2, by omega⟩
  refine biu_altPath_of_fn seq (fun i j hij => ?_) (fun i hi => ?_)
  · by_cases hi : i.1 % 2 = 0 <;> by_cases hj : j.1 % 2 = 0
    · simp only [seq, hi, hj, ↓reduceDIte] at hij
      have := congrArg Fin.val (P.hxs_inj hij); dsimp at this; exact Fin.ext (by omega)
    · simp only [seq, hi, hj, ↓reduceDIte] at hij
      exact (Finset.disjoint_left.mp hdisj (P.hxs _) (hij ▸ P.hus _)).elim
    · simp only [seq, hi, hj, ↓reduceDIte] at hij
      exact (Finset.disjoint_left.mp hdisj (P.hxs _) (hij.symm ▸ P.hus _)).elim
    · simp only [seq, hi, hj, ↓reduceDIte] at hij
      have := congrArg Fin.val (P.hus_inj hij); dsimp at this; exact Fin.ext (by omega)
  · by_cases hev : i % 2 = 0
    · have hodd : (i + 1) % 2 ≠ 0 := by omega
      simp only [seq, hev, hodd, ↓reduceDIte]
      have hfin : (⟨(i + 1) / 2, by omega⟩ : Fin p) = ⟨i / 2, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hfin]
      exact biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨i / 2, by omega⟩)
    · have hev1 : (i + 1) % 2 = 0 := by omega
      simp only [seq, hev, hev1, ↓reduceDIte]
      have hfin : (⟨(i + 1) / 2, by omega⟩ : Fin (p + 1)) = ⟨i / 2 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hfin]
      exact biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf ⟨i / 2, by omega⟩)

omit [Fintype α] [DecidableEq α] in
private lemma biu_oddIPath_to_list {G : SimpleGraph α} {S I : Finset α} {p : ℕ}
    (hdisj : Disjoint S I) (P : OddIAltPath G S I p) :
    ∃ L : List α, L.Nodup ∧ L.IsChain (BipAdj G S I) ∧ L.length = 2 * p + 1 := by
  let seq : Fin (2 * p + 1) → α := fun i =>
    if _ : i.1 % 2 = 0 then P.us ⟨i.1 / 2, by omega⟩ else P.xs ⟨i.1 / 2, by omega⟩
  refine biu_altPath_of_fn seq (fun i j hij => ?_) (fun i hi => ?_)
  · by_cases hi : i.1 % 2 = 0 <;> by_cases hj : j.1 % 2 = 0
    · simp only [seq, hi, hj, ↓reduceDIte] at hij
      have := congrArg Fin.val (P.hus_inj hij); dsimp at this; exact Fin.ext (by omega)
    · simp only [seq, hi, hj, ↓reduceDIte] at hij
      exact (Finset.disjoint_left.mp hdisj (P.hxs _) (hij.symm ▸ P.hus _)).elim
    · simp only [seq, hi, hj, ↓reduceDIte] at hij
      exact (Finset.disjoint_left.mp hdisj (P.hxs _) (hij ▸ P.hus _)).elim
    · simp only [seq, hi, hj, ↓reduceDIte] at hij
      have := congrArg Fin.val (P.hxs_inj hij); dsimp at this; exact Fin.ext (by omega)
  · by_cases hev : i % 2 = 0
    · have hodd : (i + 1) % 2 ≠ 0 := by omega
      simp only [seq, hev, hodd, ↓reduceDIte]
      have hfin : (⟨(i + 1) / 2, by omega⟩ : Fin p) = ⟨i / 2, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hfin]
      exact biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hfg ⟨i / 2, by omega⟩)
    · have hev1 : (i + 1) % 2 = 0 := by omega
      simp only [seq, hev, hev1, ↓reduceDIte]
      have hfin : (⟨(i + 1) / 2, by omega⟩ : Fin (p + 1)) = ⟨i / 2 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hfin]
      exact biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hgf ⟨i / 2, by omega⟩)

omit [Fintype α] in
/-- Extend a `2p`-cycle on `(xs, us)` (`1 ≤ p ≤ 7`) into a `(2p + 1)`-vertex alternating path. -/
private lemma biu_extend_even_cycle {G : SimpleGraph α} {S I : Finset α} {p : ℕ}
    (hdisj : Disjoint S I) (hp1 : 1 ≤ p) (hp7 : p ≤ 7)
    (hdegS_ge3 : open scoped Classical in ∀ x ∈ S, 3 ≤ (I.filter (G.Adj x)).card)
    (hHall : open scoped Classical in ∀ X ⊆ S, 2 ≤ X.card → X.card < 8 →
      X.card + 1 ≤ (I.filter (fun u => ∃ x ∈ X, G.Adj x u)).card)
    (xs us : Fin p → α) (hxs : ∀ i, xs i ∈ S) (hus : ∀ i, us i ∈ I)
    (hxs_inj : Function.Injective xs) (hus_inj : Function.Injective us)
    (hfg : ∀ i : Fin p, G.Adj (xs i) (us i))
    (hcyc : ∀ i : Fin p, G.Adj (xs (finNext i)) (us i)) :
    ∃ L : List α, L.Nodup ∧ L.IsChain (BipAdj G S I) ∧ L.length = 2 * p + 1 := by
  classical
  let Xset : Finset α := Finset.univ.image xs
  let Uset : Finset α := Finset.univ.image us
  have hXc : Xset.card = p := by rw [Finset.card_image_of_injective _ hxs_inj, Finset.card_fin]
  have hUc : Uset.card = p := by rw [Finset.card_image_of_injective _ hus_inj, Finset.card_fin]
  have hXS : Xset ⊆ S := fun x hx => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hxs i
  have hNge : p + 1 ≤ (I.filter (fun u => ∃ x ∈ Xset, G.Adj x u)).card := by
    by_cases hp2 : 2 ≤ p
    · have := hHall Xset hXS (by omega) (by omega); omega
    · have hsub : I.filter (G.Adj (xs ⟨0, by omega⟩)) ⊆ I.filter (fun u => ∃ x ∈ Xset, G.Adj x u) :=
        fun u hu => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, xs ⟨0, by omega⟩,
          Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩, (Finset.mem_filter.mp hu).2⟩
      have h1 := Finset.card_le_card hsub
      have h2 := hdegS_ge3 (xs ⟨0, by omega⟩) (hxs _)
      omega
  have hdiff_pos : 0 < ((I.filter (fun u => ∃ x ∈ Xset, G.Adj x u)) \ Uset).card := by
    have h1 := Finset.card_sdiff_add_card_inter (I.filter (fun u => ∃ x ∈ Xset, G.Adj x u)) Uset
    have h2 : ((I.filter (fun u => ∃ x ∈ Xset, G.Adj x u)) ∩ Uset).card ≤ Uset.card :=
      Finset.card_le_card Finset.inter_subset_right
    omega
  obtain ⟨uStar, huStar⟩ := Finset.card_pos.mp hdiff_pos
  have huStarI : uStar ∈ I := (Finset.mem_filter.mp (Finset.mem_sdiff.mp huStar).1).1
  have huStarNU : uStar ∉ Uset := (Finset.mem_sdiff.mp huStar).2
  obtain ⟨xHit, hxHitX, hxHitu⟩ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp huStar).1).2
  obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hxHitX
  have huStar_ne_us : ∀ j : Fin p, us j ≠ uStar := fun j h =>
    huStarNU (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h⟩)
  let r : Fin p ≃ Fin p := biu_rotEquiv (by omega : 0 < p) c
  let seq : Fin (2 * p + 1) → α := fun i =>
    if _ : i.1 = 0 then uStar
    else if _ : i.1 % 2 = 1 then xs (r ⟨(i.1 - 1) / 2, by omega⟩)
    else us (r ⟨(i.1 - 1) / 2, by omega⟩)
  refine biu_altPath_of_fn seq (fun i j hij => ?_) (fun i hi => ?_)
  · by_cases hi0 : i.1 = 0 <;> by_cases hj0 : j.1 = 0
    · exact Fin.ext (by omega)
    · simp only [seq, hi0, hj0, ↓reduceDIte] at hij
      by_cases hj1 : j.1 % 2 = 1
      · simp only [hj1, ↓reduceDIte] at hij
        exact (Finset.disjoint_left.mp hdisj (hxs _) (hij ▸ huStarI)).elim
      · simp only [hj1, ↓reduceDIte] at hij
        exact (huStar_ne_us _ hij.symm).elim
    · simp only [seq, hi0, hj0, ↓reduceDIte] at hij
      by_cases hi1 : i.1 % 2 = 1
      · simp only [hi1, ↓reduceDIte] at hij
        exact (Finset.disjoint_left.mp hdisj (hxs _) (hij.symm ▸ huStarI)).elim
      · simp only [hi1, ↓reduceDIte] at hij
        exact (huStar_ne_us _ hij).elim
    · simp only [seq, hi0, hj0, ↓reduceDIte] at hij
      by_cases hi1 : i.1 % 2 = 1 <;> by_cases hj1 : j.1 % 2 = 1
      · simp only [hi1, hj1, ↓reduceDIte] at hij
        have := congrArg Fin.val (r.injective (hxs_inj hij)); dsimp at this; exact Fin.ext (by omega)
      · simp only [hi1, hj1, ↓reduceDIte] at hij
        exact (Finset.disjoint_left.mp hdisj (hxs _) (hij ▸ hus _)).elim
      · simp only [hi1, hj1, ↓reduceDIte] at hij
        exact (Finset.disjoint_left.mp hdisj (hxs _) (hij.symm ▸ hus _)).elim
      · simp only [hi1, hj1, ↓reduceDIte] at hij
        have := congrArg Fin.val (r.injective (hus_inj hij)); dsimp at this; exact Fin.ext (by omega)
  · by_cases hi0 : i = 0
    · subst hi0
      simp only [seq, ↓reduceDIte, show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) % 2 = 1 by omega]
      have hr0 : r ⟨0, by omega⟩ = c := Fin.ext (by simp [r, biu_rotEquiv, Nat.mod_eq_of_lt c.2])
      rw [hr0]
      exact biu_bipAdj_IS huStarI (hxs c) hxHitu.symm
    · by_cases hi1 : i % 2 = 1
      · simp only [seq, hi0, hi1, show i + 1 ≠ 0 by omega, show (i + 1) % 2 ≠ 1 by omega, ↓reduceDIte]
        have hfin : (⟨(i + 1 - 1) / 2, by omega⟩ : Fin p) = ⟨(i - 1) / 2, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hfin]
        exact biu_bipAdj_SI (hxs _) (hus _) (hfg _)
      · simp only [seq, hi0, hi1, show i + 1 ≠ 0 by omega, show (i + 1) % 2 = 1 by omega, ↓reduceDIte]
        have hnxt : finNext (r ⟨(i - 1) / 2, by omega⟩) = r ⟨(i + 1 - 1) / 2, by omega⟩ := by
          rw [← biu_rotEquiv_finNext (by omega : 0 < p) c]
          congr 1; apply Fin.ext; dsimp [finNext]
          rw [Nat.mod_eq_of_lt (by omega : (i - 1) / 2 + 1 < p)]; omega
        rw [← hnxt]
        exact biu_bipAdj_IS (hus _) (hxs _) (hcyc _).symm

omit [Fintype α] in
/-- Closing an even path `P` of length `2p` (`1 ≤ p ≤ 7`) into a `2p`-cycle via Dirac crossover. -/
private lemma biu_even_cycle_contra {G : SimpleGraph α} {S I : Finset α} {p : ℕ}
    (hdisj : Disjoint S I) (hp1 : 1 ≤ p) (hp7 : p ≤ 7)
    (hdegS_ge3 : open scoped Classical in ∀ x ∈ S, 3 ≤ (I.filter (G.Adj x)).card)
    (hHall : open scoped Classical in ∀ X ⊆ S, 2 ≤ X.card → X.card < 8 →
      X.card + 1 ≤ (I.filter (fun u => ∃ x ∈ X, G.Adj x u)).card)
    (P : EvenAltPath G S I p)
    (hclose : G.Adj (P.xs ⟨0, by omega⟩) (P.us ⟨p - 1, by omega⟩) ∨
      ∃ k : Fin p, G.Adj (P.xs ⟨0, by omega⟩) (P.us k) ∧ G.Adj (P.us ⟨p - 1, by omega⟩) (P.xs k)) :
    ∃ L : List α, L.Nodup ∧ L.IsChain (BipAdj G S I) ∧ L.length = 2 * p + 1 := by
  by_cases hdir : G.Adj (P.xs ⟨0, by omega⟩) (P.us ⟨p - 1, by omega⟩)
  · refine biu_extend_even_cycle hdisj hp1 hp7 hdegS_ge3 hHall P.xs P.us P.hxs P.hus
      P.hxs_inj P.hus_inj P.hfg (fun j => ?_)
    by_cases hj : j.1 + 1 < p
    · have hnxt : finNext j = ⟨j.1 + 1, hj⟩ := Fin.ext (Nat.mod_eq_of_lt hj)
      rw [hnxt]; exact (P.hgf j.1 hj).symm
    · have hjm : j = ⟨p - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hnxt : finNext j = ⟨0, by omega⟩ := by
        apply Fin.ext; change (j.1 + 1) % p = 0
        rw [show j.1 + 1 = p by omega, Nat.mod_self]
      rw [hnxt, congrArg P.us hjm]; exact hdir
  · obtain ⟨k, hkA, hkC⟩ := hclose.resolve_left hdir
    have hk_gt0 : 1 ≤ k.1 := by
      by_contra h0
      have hk0 : k = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hk0] at hkC; exact hdir hkC.symm
    have hk_lt : k.1 + 1 < p := by
      by_contra hge
      have hkm : k = ⟨p - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hkm] at hkA; exact hdir hkA
    let σX_fn : Fin p → Fin p := fun t =>
      if _ : t.1 ≤ k.1 then t else ⟨p + k.1 - t.1, by omega⟩
    have hσX_inv : Function.Involutive σX_fn := by
      intro t; dsimp only [σX_fn]
      by_cases h1 : t.1 ≤ k.1
      · simp only [h1, ↓reduceDIte]
      · simp only [h1, show ¬(p + k.1 - t.1 ≤ k.1) by omega, ↓reduceDIte]
        exact Fin.ext (by dsimp; omega)
    let σY_fn : Fin p → Fin p := fun t =>
      if _ : t.1 < k.1 then t else ⟨p - 1 + k.1 - t.1, by omega⟩
    have hσY_inv : Function.Involutive σY_fn := by
      intro t; dsimp only [σY_fn]
      by_cases h1 : t.1 < k.1
      · simp only [h1, ↓reduceDIte]
      · simp only [h1, show ¬(p - 1 + k.1 - t.1 < k.1) by omega, ↓reduceDIte]
        exact Fin.ext (by dsimp; omega)
    refine biu_extend_even_cycle hdisj hp1 hp7 hdegS_ge3 hHall
      (fun t => P.xs (σX_fn t)) (fun t => P.us (σY_fn t))
      (fun t => P.hxs _) (fun t => P.hus _)
      (P.hxs_inj.comp hσX_inv.injective) (P.hus_inj.comp hσY_inv.injective) (fun t => ?_) (fun t => ?_)
    · by_cases htk : t.1 < k.1
      · have h1 : σX_fn t = t := by dsimp [σX_fn]; simp only [show t.1 ≤ k.1 by omega, ↓reduceDIte]
        have h2 : σY_fn t = t := by dsimp [σY_fn]; simp only [htk, ↓reduceDIte]
        rw [h1, h2]; exact P.hfg t
      · by_cases hteq : t.1 = k.1
        · have h1 : σX_fn t = k := by
            dsimp [σX_fn]; simp only [show t.1 ≤ k.1 by omega, ↓reduceDIte]; exact Fin.ext hteq
          have h2 : σY_fn t = ⟨p - 1, by omega⟩ := by
            dsimp [σY_fn]; simp only [htk, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)
          rw [h1, h2]; exact hkC.symm
        · let s : ℕ := p - 1 + k.1 - t.1
          have hs1 : s + 1 < p := by omega
          have h1 : σX_fn t = ⟨s + 1, hs1⟩ := by
            dsimp [σX_fn]; simp only [show ¬(t.1 ≤ k.1) by omega, ↓reduceDIte]; exact Fin.ext (by dsimp [s]; omega)
          have h2 : σY_fn t = ⟨s, by omega⟩ := by
            dsimp [σY_fn]; simp only [htk, ↓reduceDIte]; rfl
          rw [h1, h2]; exact (P.hgf s hs1).symm
    · by_cases htk : t.1 < k.1
      · have hnext : finNext t = ⟨t.1 + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
        have h1 : σX_fn (finNext t) = ⟨t.1 + 1, by omega⟩ := by
          rw [hnext]; dsimp [σX_fn]; simp only [show t.1 + 1 ≤ k.1 by omega, ↓reduceDIte]
        have h2 : σY_fn t = ⟨t.1, by omega⟩ := by dsimp [σY_fn]; simp only [htk, ↓reduceDIte]
        rw [h1, h2]; exact (P.hgf t.1 (by omega)).symm
      · by_cases htp : t.1 + 1 < p
        · have hnext : finNext t = ⟨t.1 + 1, htp⟩ := Fin.ext (Nat.mod_eq_of_lt htp)
          let s : ℕ := p - 1 + k.1 - t.1
          have h1 : σX_fn (finNext t) = ⟨s, by omega⟩ := by
            rw [hnext]; dsimp [σX_fn]; simp only [show ¬(t.1 + 1 ≤ k.1) by omega, ↓reduceDIte]
            exact Fin.ext (by dsimp [s]; omega)
          have h2 : σY_fn t = ⟨s, by omega⟩ := by dsimp [σY_fn]; simp only [htk, ↓reduceDIte]; rfl
          rw [h1, h2]; exact P.hfg ⟨s, by omega⟩
        · have hnext : finNext t = ⟨0, by omega⟩ := by
            apply Fin.ext; change (t.1 + 1) % p = 0
            rw [show t.1 + 1 = p by omega, Nat.mod_self]
          have h1 : σX_fn (finNext t) = ⟨0, by omega⟩ := by
            rw [hnext]; dsimp only [σX_fn]; simp only [Nat.zero_le, ↓reduceDIte]
          have h2 : σY_fn t = k := by
            dsimp [σY_fn]; simp only [htk, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)
          rw [h1, h2]; exact hkA

omit [Fintype α] [DecidableEq α] in
/-- Prefix reversal of an even alternating path `P` at `j` (`1 ≤ j.1`, `xs 0 ~ us j`). -/
private def biu_even_prefix_rev {G : SimpleGraph α} {S I : Finset α} {p : ℕ}
    (P : EvenAltPath G S I p) (j : Fin p) (hj1 : 1 ≤ j.1)
    (hadj : G.Adj (P.xs ⟨0, by omega⟩) (P.us j)) : EvenAltPath G S I p where
  xs r := if _ : r.1 ≤ j.1 then P.xs ⟨j.1 - r.1, by omega⟩ else P.xs r
  us r := if _ : r.1 < j.1 then P.us ⟨j.1 - 1 - r.1, by omega⟩ else P.us r
  hxs r := by split_ifs <;> exact P.hxs _
  hus r := by split_ifs <;> exact P.hus _
  hxs_inj := by
    intro a b hab
    by_cases ha : a.1 ≤ j.1 <;> by_cases hb : b.1 ≤ j.1
    · simp only [ha, hb, ↓reduceDIte] at hab
      have := congrArg Fin.val (P.hxs_inj hab); dsimp at this; exact Fin.ext (by omega)
    · simp only [ha, hb, ↓reduceDIte] at hab
      have := congrArg Fin.val (P.hxs_inj hab); dsimp at this; omega
    · simp only [ha, hb, ↓reduceDIte] at hab
      have := congrArg Fin.val (P.hxs_inj hab); dsimp at this; omega
    · simp only [ha, hb, ↓reduceDIte] at hab; exact P.hxs_inj hab
  hus_inj := by
    intro a b hab
    by_cases ha : a.1 < j.1 <;> by_cases hb : b.1 < j.1
    · simp only [ha, hb, ↓reduceDIte] at hab
      have := congrArg Fin.val (P.hus_inj hab); dsimp at this; exact Fin.ext (by omega)
    · simp only [ha, hb, ↓reduceDIte] at hab
      have := congrArg Fin.val (P.hus_inj hab); dsimp at this; omega
    · simp only [ha, hb, ↓reduceDIte] at hab
      have := congrArg Fin.val (P.hus_inj hab); dsimp at this; omega
    · simp only [ha, hb, ↓reduceDIte] at hab; exact P.hus_inj hab
  hfg r := by
    by_cases hr : r.1 < j.1
    · simp only [show r.1 ≤ j.1 by omega, hr, ↓reduceDIte]
      have hfin : (⟨j.1 - r.1, by omega⟩ : Fin p) = ⟨(j.1 - 1 - r.1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hfin]; exact (P.hgf (j.1 - 1 - r.1) (by omega)).symm
    · by_cases hreq : r.1 = j.1
      · simp only [show r.1 ≤ j.1 by omega, hr, ↓reduceDIte]
        have h1 : (⟨j.1 - r.1, by omega⟩ : Fin p) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
        have h2 : r = j := Fin.ext hreq
        rw [h1]; exact h2.symm ▸ hadj
      · simp only [show ¬(r.1 ≤ j.1) by omega, hr, ↓reduceDIte]
        exact P.hfg r
  hgf i hi := by
    by_cases hij : i < j.1
    · simp only [hij, show i + 1 ≤ j.1 by omega, ↓reduceDIte]
      have hfin : (⟨j.1 - (i + 1), by omega⟩ : Fin p) = ⟨j.1 - 1 - i, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hfin]; exact (P.hfg ⟨j.1 - 1 - i, by omega⟩).symm
    · simp only [hij, show ¬(i + 1 ≤ j.1) by omega, ↓reduceDIte]
      exact P.hgf i hi

omit [Fintype α] [DecidableEq α] in
/-- Prepend `uStar ∈ I \ im(P.us)` to an even alternating path when `uStar ~ P.xs 0`. -/
private lemma biu_even_prepend {G : SimpleGraph α} {S I : Finset α} {p : ℕ}
    (hdisj : Disjoint S I) (hp : 1 ≤ p) (P : EvenAltPath G S I p)
    {uStar : α} (huI : uStar ∈ I) (huOut : ∀ i, P.us i ≠ uStar)
    (hadj : G.Adj uStar (P.xs ⟨0, by omega⟩)) :
    ∃ L : List α, L.Nodup ∧ L.IsChain (BipAdj G S I) ∧ L.length = 2 * p + 1 := by
  let P' : OddIAltPath G S I p := {
    us := fun i => if _ : i.1 = 0 then uStar else P.us ⟨i.1 - 1, by omega⟩
    xs := P.xs
    hus := fun i => by split_ifs; exact huI; exact P.hus _
    hxs := P.hxs
    hus_inj := fun a b hab => by
      by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
      · exact Fin.ext (by omega)
      · simp only [ha, hb, ↓reduceDIte] at hab; exact (huOut _ hab.symm).elim
      · simp only [ha, hb, ↓reduceDIte] at hab; exact (huOut _ hab).elim
      · simp only [ha, hb, ↓reduceDIte] at hab
        have := congrArg Fin.val (P.hus_inj hab); dsimp at this; exact Fin.ext (by omega)
    hxs_inj := P.hxs_inj
    hfg := fun i => by
      by_cases hi : i.1 = 0
      · simp only [hi, ↓reduceDIte]
        have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
        exact hi0.symm ▸ hadj
      · simp only [hi, ↓reduceDIte]
        have hfin : (⟨i.1 - 1 + 1, by omega⟩ : Fin p) = i := Fin.ext (by dsimp; omega)
        exact hfin ▸ P.hgf (i.1 - 1) (by omega)
    hgf := fun i => by
      simp only [show i.1 + 1 ≠ 0 by omega, ↓reduceDIte]
      have hfin : (⟨i.1 + 1 - 1, by omega⟩ : Fin p) = i := Fin.ext (by simp)
      rw [hfin]; exact P.hfg i }
  exact biu_oddIPath_to_list hdisj P'

omit [Fintype α] [DecidableEq α] in
/-- Append `xStar ∈ S \ im(P.xs)` to an even alternating path when `P.us (p-1) ~ xStar`. -/
private lemma biu_even_append {G : SimpleGraph α} {S I : Finset α} {p : ℕ}
    (hdisj : Disjoint S I) (hp : 1 ≤ p) (P : EvenAltPath G S I p)
    {xStar : α} (hxS : xStar ∈ S) (hxOut : ∀ i, P.xs i ≠ xStar)
    (hadj : G.Adj (P.us ⟨p - 1, by omega⟩) xStar) :
    ∃ L : List α, L.Nodup ∧ L.IsChain (BipAdj G S I) ∧ L.length = 2 * p + 1 := by
  let P' : OddSAltPath G S I p := {
    xs := fun i => if h : i.1 < p then P.xs ⟨i.1, h⟩ else xStar
    us := P.us
    hxs := fun i => by split_ifs; exact P.hxs _; exact hxS
    hus := P.hus
    hxs_inj := fun a b hab => by
      by_cases ha : a.1 < p <;> by_cases hb : b.1 < p
      · simp only [ha, hb, ↓reduceDIte] at hab
        have := congrArg Fin.val (P.hxs_inj hab); dsimp at this; exact Fin.ext this
      · simp only [ha, hb, ↓reduceDIte] at hab; exact (hxOut _ hab).elim
      · simp only [ha, hb, ↓reduceDIte] at hab; exact (hxOut _ hab.symm).elim
      · exact Fin.ext (by omega)
    hus_inj := P.hus_inj
    hfg := fun i => by simp only [i.2, ↓reduceDIte]; exact P.hfg i
    hgf := fun i => by
      by_cases hi : i.1 + 1 < p
      · simp only [hi, ↓reduceDIte]; exact P.hgf i.1 hi
      · simp only [hi, ↓reduceDIte]
        have him : i = ⟨p - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        exact him.symm ▸ hadj }
  exact biu_oddSPath_to_list hdisj P'

omit [Fintype α] [DecidableEq α] in
/-- Suffix reversal of an even alternating path `P` at `k` (`k.1 + 1 < p`, `us (p-1) ~ xs k`). -/
private def biu_even_suffix_rev {G : SimpleGraph α} {S I : Finset α} {p : ℕ}
    (P : EvenAltPath G S I p) (k : Fin p) (hk : k.1 + 1 < p)
    (hadj : G.Adj (P.us ⟨p - 1, by omega⟩) (P.xs k)) : EvenAltPath G S I p where
  xs r := if _ : r.1 ≤ k.1 then P.xs r else P.xs ⟨p + k.1 - r.1, by omega⟩
  us r := if _ : r.1 < k.1 then P.us r else P.us ⟨p - 1 + k.1 - r.1, by omega⟩
  hxs r := by split_ifs <;> exact P.hxs _
  hus r := by split_ifs <;> exact P.hus _
  hxs_inj := by
    intro a b hab
    by_cases ha : a.1 ≤ k.1 <;> by_cases hb : b.1 ≤ k.1
    · simp only [ha, hb, ↓reduceDIte] at hab; exact P.hxs_inj hab
    · simp only [ha, hb, ↓reduceDIte] at hab
      have := congrArg Fin.val (P.hxs_inj hab); dsimp at this; omega
    · simp only [ha, hb, ↓reduceDIte] at hab
      have := congrArg Fin.val (P.hxs_inj hab); dsimp at this; omega
    · simp only [ha, hb, ↓reduceDIte] at hab
      have := congrArg Fin.val (P.hxs_inj hab); dsimp at this; exact Fin.ext (by omega)
  hus_inj := by
    intro a b hab
    by_cases ha : a.1 < k.1 <;> by_cases hb : b.1 < k.1
    · simp only [ha, hb, ↓reduceDIte] at hab; exact P.hus_inj hab
    · simp only [ha, hb, ↓reduceDIte] at hab
      have := congrArg Fin.val (P.hus_inj hab); dsimp at this; omega
    · simp only [ha, hb, ↓reduceDIte] at hab
      have := congrArg Fin.val (P.hus_inj hab); dsimp at this; omega
    · simp only [ha, hb, ↓reduceDIte] at hab
      have := congrArg Fin.val (P.hus_inj hab); dsimp at this; exact Fin.ext (by omega)
  hfg r := by
    by_cases hr : r.1 < k.1
    · simp only [show r.1 ≤ k.1 by omega, hr, ↓reduceDIte]; exact P.hfg r
    · by_cases hreq : r.1 = k.1
      · simp only [show r.1 ≤ k.1 by omega, hr, ↓reduceDIte]
        have h1 : r = k := Fin.ext hreq
        have h2 : (⟨p - 1 + k.1 - r.1, by omega⟩ : Fin p) = ⟨p - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [h2]; exact h1.symm ▸ hadj.symm
      · simp only [show ¬(r.1 ≤ k.1) by omega, hr, ↓reduceDIte]
        let s := p - 1 + k.1 - r.1
        have h1 : (⟨p + k.1 - r.1, by omega⟩ : Fin p) = ⟨s + 1, by omega⟩ := Fin.ext (by dsimp [s]; omega)
        rw [h1]; exact (P.hgf s (by omega)).symm
  hgf i hi := by
    by_cases hik : i < k.1
    · simp only [hik, show i + 1 ≤ k.1 by omega, ↓reduceDIte]; exact P.hgf i hi
    · simp only [hik, show ¬(i + 1 ≤ k.1) by omega, ↓reduceDIte]
      have hfin : (⟨p + k.1 - (i + 1), by omega⟩ : Fin p) = ⟨p - 1 + k.1 - i, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hfin]; exact (P.hfg ⟨p - 1 + k.1 - i, by omega⟩).symm

omit [Fintype α] [DecidableEq α] in
/-- Canonical injective embedding `Fin 8 ⊕ Fin 8 → α` from a 14-vertex even path + `(xStar, uStar)`. -/
private def biu_even7_embed {G : SimpleGraph α} {S I : Finset α}
    (P : EvenAltPath G S I 7) (xStar uStar : α) : Fin 8 ⊕ Fin 8 → α
  | Sum.inl i => if h : i.1 < 7 then P.xs ⟨i.1, h⟩ else xStar
  | Sum.inr i => if h : i.1 < 7 then P.us ⟨i.1, h⟩ else uStar

omit [Fintype α] [DecidableEq α] in
private lemma biu_even7_embed_inj {G : SimpleGraph α} {S I : Finset α}
    (hdisj : Disjoint S I) (P : EvenAltPath G S I 7) {xStar uStar : α}
    (hxStarS : xStar ∈ S) (huStarI : uStar ∈ I)
    (hxOut : ∀ i, P.xs i ≠ xStar) (huOut : ∀ i, P.us i ≠ uStar) :
    Function.Injective (biu_even7_embed P xStar uStar) := by
  rintro (a | a) (b | b) hab
  · dsimp [biu_even7_embed] at hab
    by_cases ha : a.1 < 7 <;> by_cases hb : b.1 < 7
    · simp only [ha, hb, ↓reduceDIte] at hab
      have := congrArg Fin.val (P.hxs_inj hab); dsimp at this; exact congrArg Sum.inl (Fin.ext this)
    · simp only [ha, hb, ↓reduceDIte] at hab; exact (hxOut _ hab).elim
    · simp only [ha, hb, ↓reduceDIte] at hab; exact (hxOut _ hab.symm).elim
    · exact congrArg Sum.inl (Fin.ext (by omega))
  · have h1 : biu_even7_embed P xStar uStar (Sum.inl a) ∈ S := by
      dsimp [biu_even7_embed]; split_ifs; exact P.hxs _; exact hxStarS
    have h2 : biu_even7_embed P xStar uStar (Sum.inr b) ∈ I := by
      dsimp [biu_even7_embed]; split_ifs; exact P.hus _; exact huStarI
    exact (Finset.disjoint_left.mp hdisj h1 (hab ▸ h2)).elim
  · have h1 : biu_even7_embed P xStar uStar (Sum.inr a) ∈ I := by
      dsimp [biu_even7_embed]; split_ifs; exact P.hus _; exact huStarI
    have h2 : biu_even7_embed P xStar uStar (Sum.inl b) ∈ S := by
      dsimp [biu_even7_embed]; split_ifs; exact P.hxs _; exact hxStarS
    exact (Finset.disjoint_left.mp hdisj h2 (hab.symm ▸ h1)).elim
  · dsimp [biu_even7_embed] at hab
    by_cases ha : a.1 < 7 <;> by_cases hb : b.1 < 7
    · simp only [ha, hb, ↓reduceDIte] at hab
      have := congrArg Fin.val (P.hus_inj hab); dsimp at this; exact congrArg Sum.inr (Fin.ext this)
    · simp only [ha, hb, ↓reduceDIte] at hab; exact (huOut _ hab).elim
    · simp only [ha, hb, ↓reduceDIte] at hab; exact (huOut _ hab.symm).elim
    · exact congrArg Sum.inr (Fin.ext (by omega))

omit [Fintype α] [DecidableEq α] in
private lemma biu_even7_insert_pair {G : SimpleGraph α} {S I : Finset α}
    (hdisj : Disjoint S I) (P : EvenAltPath G S I 7) {xStar uStar : α}
    (hxStarS : xStar ∈ S) (huStarI : uStar ∈ I)
    (hxOut : ∀ i, P.xs i ≠ xStar) (huOut : ∀ i, P.us i ≠ uStar)
    (hxu : G.Adj xStar uStar) {j : Fin 7} (hj1 : 1 ≤ j.1) (hj5 : j.1 ≤ 5)
    (h1 : G.Adj xStar (P.us j)) (h2 : G.Adj uStar (P.xs ⟨j.1 + 1, by omega⟩)) :
    ∃ L : List α, L.Nodup ∧ L.IsChain (BipAdj G S I) ∧ L.length = 16 := by
  let e := biu_even7_embed P xStar uStar
  have he := biu_even7_embed_inj hdisj P hxStarS huStarI hxOut huOut
  have hmk : ∀ (idxL : List (Fin 8 ⊕ Fin 8)), idxL.Nodup → idxL.length = 16 →
      (idxL.map e).IsChain (BipAdj G S I) →
      ∃ L : List α, L.Nodup ∧ L.IsChain (BipAdj G S I) ∧ L.length = 16 :=
    fun idxL hnd hlen hch => ⟨idxL.map e, hnd.map he, hch, by rw [List.length_map, hlen]⟩
  have hjc : j = ⟨1, by omega⟩ ∨ j = ⟨2, by omega⟩ ∨ j = ⟨3, by omega⟩ ∨
      j = ⟨4, by omega⟩ ∨ j = ⟨5, by omega⟩ := by
    have : j.1 = 1 ∨ j.1 = 2 ∨ j.1 = 3 ∨ j.1 = 4 ∨ j.1 = 5 := by omega
    rcases this with h | h | h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h))))
  rcases hjc with hj | hj | hj | hj | hj
  · have h1' : G.Adj xStar (P.us ⟨1, by omega⟩) := hj ▸ h1
    have h2' : G.Adj uStar (P.xs ⟨2, by omega⟩) := by
      have : (⟨j.1 + 1, by omega⟩ : Fin 7) = ⟨2, by omega⟩ := Fin.ext (by simp [hj])
      exact this ▸ h2
    refine hmk [Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1, Sum.inl 7, Sum.inr 7,
      Sum.inl 2, Sum.inr 2, Sum.inl 3, Sum.inr 3, Sum.inl 4, Sum.inr 4,
      Sum.inl 5, Sum.inr 5, Sum.inl 6, Sum.inr 6] (by decide) rfl ?_
    simp only [e, biu_even7_embed, List.map_cons, List.map_nil, List.isChain_cons_cons,
      List.isChain_singleton, and_true, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 8).1 = 3 by rfl, show (4 : Fin 8).1 = 4 by rfl, show (5 : Fin 8).1 = 5 by rfl,
      show (6 : Fin 8).1 = 6 by rfl, show (7 : Fin 8).1 = 7 by rfl,
      show (0 : ℕ) < 7 by omega, show (1 : ℕ) < 7 by omega, show (2 : ℕ) < 7 by omega,
      show (3 : ℕ) < 7 by omega, show (4 : ℕ) < 7 by omega, show (5 : ℕ) < 7 by omega,
      show (6 : ℕ) < 7 by omega, show ¬((7 : ℕ) < 7) by omega, ↓reduceDIte]
    exact ⟨biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨0, by omega⟩),
      biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf 0 (by omega)),
      biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨1, by omega⟩),
      biu_bipAdj_IS (P.hus _) hxStarS h1'.symm, biu_bipAdj_SI hxStarS huStarI hxu,
      biu_bipAdj_IS huStarI (P.hxs _) h2', biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨2, by omega⟩),
      biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf 2 (by omega)),
      biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨3, by omega⟩),
      biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf 3 (by omega)),
      biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨4, by omega⟩),
      biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf 4 (by omega)),
      biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨5, by omega⟩),
      biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf 5 (by omega)),
      biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨6, by omega⟩)⟩
  · have h1' : G.Adj xStar (P.us ⟨2, by omega⟩) := hj ▸ h1
    have h2' : G.Adj uStar (P.xs ⟨3, by omega⟩) := by
      have : (⟨j.1 + 1, by omega⟩ : Fin 7) = ⟨3, by omega⟩ := Fin.ext (by simp [hj])
      exact this ▸ h2
    refine hmk [Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1, Sum.inl 2, Sum.inr 2,
      Sum.inl 7, Sum.inr 7, Sum.inl 3, Sum.inr 3, Sum.inl 4, Sum.inr 4,
      Sum.inl 5, Sum.inr 5, Sum.inl 6, Sum.inr 6] (by decide) rfl ?_
    simp only [e, biu_even7_embed, List.map_cons, List.map_nil, List.isChain_cons_cons,
      List.isChain_singleton, and_true, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 8).1 = 3 by rfl, show (4 : Fin 8).1 = 4 by rfl, show (5 : Fin 8).1 = 5 by rfl,
      show (6 : Fin 8).1 = 6 by rfl, show (7 : Fin 8).1 = 7 by rfl,
      show (0 : ℕ) < 7 by omega, show (1 : ℕ) < 7 by omega, show (2 : ℕ) < 7 by omega,
      show (3 : ℕ) < 7 by omega, show (4 : ℕ) < 7 by omega, show (5 : ℕ) < 7 by omega,
      show (6 : ℕ) < 7 by omega, show ¬((7 : ℕ) < 7) by omega, ↓reduceDIte]
    exact ⟨biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨0, by omega⟩),
      biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf 0 (by omega)),
      biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨1, by omega⟩),
      biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf 1 (by omega)),
      biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨2, by omega⟩),
      biu_bipAdj_IS (P.hus _) hxStarS h1'.symm, biu_bipAdj_SI hxStarS huStarI hxu,
      biu_bipAdj_IS huStarI (P.hxs _) h2', biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨3, by omega⟩),
      biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf 3 (by omega)),
      biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨4, by omega⟩),
      biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf 4 (by omega)),
      biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨5, by omega⟩),
      biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf 5 (by omega)),
      biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨6, by omega⟩)⟩
  · have h1' : G.Adj xStar (P.us ⟨3, by omega⟩) := hj ▸ h1
    have h2' : G.Adj uStar (P.xs ⟨4, by omega⟩) := by
      have : (⟨j.1 + 1, by omega⟩ : Fin 7) = ⟨4, by omega⟩ := Fin.ext (by simp [hj])
      exact this ▸ h2
    refine hmk [Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1, Sum.inl 2, Sum.inr 2,
      Sum.inl 3, Sum.inr 3, Sum.inl 7, Sum.inr 7, Sum.inl 4, Sum.inr 4,
      Sum.inl 5, Sum.inr 5, Sum.inl 6, Sum.inr 6] (by decide) rfl ?_
    simp only [e, biu_even7_embed, List.map_cons, List.map_nil, List.isChain_cons_cons,
      List.isChain_singleton, and_true, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 8).1 = 3 by rfl, show (4 : Fin 8).1 = 4 by rfl, show (5 : Fin 8).1 = 5 by rfl,
      show (6 : Fin 8).1 = 6 by rfl, show (7 : Fin 8).1 = 7 by rfl,
      show (0 : ℕ) < 7 by omega, show (1 : ℕ) < 7 by omega, show (2 : ℕ) < 7 by omega,
      show (3 : ℕ) < 7 by omega, show (4 : ℕ) < 7 by omega, show (5 : ℕ) < 7 by omega,
      show (6 : ℕ) < 7 by omega, show ¬((7 : ℕ) < 7) by omega, ↓reduceDIte]
    exact ⟨biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨0, by omega⟩),
      biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf 0 (by omega)),
      biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨1, by omega⟩),
      biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf 1 (by omega)),
      biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨2, by omega⟩),
      biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf 2 (by omega)),
      biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨3, by omega⟩),
      biu_bipAdj_IS (P.hus _) hxStarS h1'.symm, biu_bipAdj_SI hxStarS huStarI hxu,
      biu_bipAdj_IS huStarI (P.hxs _) h2', biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨4, by omega⟩),
      biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf 4 (by omega)),
      biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨5, by omega⟩),
      biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf 5 (by omega)),
      biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨6, by omega⟩)⟩
  · have h1' : G.Adj xStar (P.us ⟨4, by omega⟩) := hj ▸ h1
    have h2' : G.Adj uStar (P.xs ⟨5, by omega⟩) := by
      have : (⟨j.1 + 1, by omega⟩ : Fin 7) = ⟨5, by omega⟩ := Fin.ext (by simp [hj])
      exact this ▸ h2
    refine hmk [Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1, Sum.inl 2, Sum.inr 2,
      Sum.inl 3, Sum.inr 3, Sum.inl 4, Sum.inr 4, Sum.inl 7, Sum.inr 7,
      Sum.inl 5, Sum.inr 5, Sum.inl 6, Sum.inr 6] (by decide) rfl ?_
    simp only [e, biu_even7_embed, List.map_cons, List.map_nil, List.isChain_cons_cons,
      List.isChain_singleton, and_true, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 8).1 = 3 by rfl, show (4 : Fin 8).1 = 4 by rfl, show (5 : Fin 8).1 = 5 by rfl,
      show (6 : Fin 8).1 = 6 by rfl, show (7 : Fin 8).1 = 7 by rfl,
      show (0 : ℕ) < 7 by omega, show (1 : ℕ) < 7 by omega, show (2 : ℕ) < 7 by omega,
      show (3 : ℕ) < 7 by omega, show (4 : ℕ) < 7 by omega, show (5 : ℕ) < 7 by omega,
      show (6 : ℕ) < 7 by omega, show ¬((7 : ℕ) < 7) by omega, ↓reduceDIte]
    exact ⟨biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨0, by omega⟩),
      biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf 0 (by omega)),
      biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨1, by omega⟩),
      biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf 1 (by omega)),
      biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨2, by omega⟩),
      biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf 2 (by omega)),
      biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨3, by omega⟩),
      biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf 3 (by omega)),
      biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨4, by omega⟩),
      biu_bipAdj_IS (P.hus _) hxStarS h1'.symm, biu_bipAdj_SI hxStarS huStarI hxu,
      biu_bipAdj_IS huStarI (P.hxs _) h2', biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨5, by omega⟩),
      biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf 5 (by omega)),
      biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨6, by omega⟩)⟩
  · have h1' : G.Adj xStar (P.us ⟨5, by omega⟩) := hj ▸ h1
    have h2' : G.Adj uStar (P.xs ⟨6, by omega⟩) := by
      have : (⟨j.1 + 1, by omega⟩ : Fin 7) = ⟨6, by omega⟩ := Fin.ext (by simp [hj])
      exact this ▸ h2
    refine hmk [Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1, Sum.inl 2, Sum.inr 2,
      Sum.inl 3, Sum.inr 3, Sum.inl 4, Sum.inr 4, Sum.inl 5, Sum.inr 5,
      Sum.inl 7, Sum.inr 7, Sum.inl 6, Sum.inr 6] (by decide) rfl ?_
    simp only [e, biu_even7_embed, List.map_cons, List.map_nil, List.isChain_cons_cons,
      List.isChain_singleton, and_true, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 8).1 = 3 by rfl, show (4 : Fin 8).1 = 4 by rfl, show (5 : Fin 8).1 = 5 by rfl,
      show (6 : Fin 8).1 = 6 by rfl, show (7 : Fin 8).1 = 7 by rfl,
      show (0 : ℕ) < 7 by omega, show (1 : ℕ) < 7 by omega, show (2 : ℕ) < 7 by omega,
      show (3 : ℕ) < 7 by omega, show (4 : ℕ) < 7 by omega, show (5 : ℕ) < 7 by omega,
      show (6 : ℕ) < 7 by omega, show ¬((7 : ℕ) < 7) by omega, ↓reduceDIte]
    exact ⟨biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨0, by omega⟩),
      biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf 0 (by omega)),
      biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨1, by omega⟩),
      biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf 1 (by omega)),
      biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨2, by omega⟩),
      biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf 2 (by omega)),
      biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨3, by omega⟩),
      biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf 3 (by omega)),
      biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨4, by omega⟩),
      biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf 4 (by omega)),
      biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨5, by omega⟩),
      biu_bipAdj_IS (P.hus _) hxStarS h1'.symm, biu_bipAdj_SI hxStarS huStarI hxu,
      biu_bipAdj_IS huStarI (P.hxs _) h2', biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨6, by omega⟩)⟩

omit [Fintype α] [DecidableEq α] in
private lemma biu_even7_case1b_path {G : SimpleGraph α} {S I : Finset α}
    (hdisj : Disjoint S I) (P : EvenAltPath G S I 7) {xStar uStar : α}
    (hxStarS : xStar ∈ S) (huStarI : uStar ∈ I)
    (hxOut : ∀ i, P.xs i ≠ xStar) (huOut : ∀ i, P.us i ≠ uStar)
    {a₁ : Fin 7} (ha1_2 : 2 ≤ a₁.1) (ha1_3 : a₁.1 ≤ 3)
    (hxStar_u0 : G.Adj xStar (P.us ⟨0, by omega⟩))
    (hx0_ua1 : G.Adj (P.xs ⟨0, by omega⟩) (P.us a₁))
    (huStar_x1 : G.Adj uStar (P.xs ⟨1, by omega⟩))
    (huStar_xa1p1 : G.Adj uStar (P.xs ⟨a₁.1 + 1, by omega⟩)) :
    ∃ L : List α, L.Nodup ∧ L.IsChain (BipAdj G S I) ∧ L.length = 16 := by
  let e := biu_even7_embed P xStar uStar
  have he := biu_even7_embed_inj hdisj P hxStarS huStarI hxOut huOut
  have ha1c : a₁ = ⟨2, by omega⟩ ∨ a₁ = ⟨3, by omega⟩ := by
    have : a₁.1 = 2 ∨ a₁.1 = 3 := by omega
    exact this.elim (fun h => Or.inl (Fin.ext h)) (fun h => Or.inr (Fin.ext h))
  rcases ha1c with ha | ha
  · have hx0_u2 : G.Adj (P.xs ⟨0, by omega⟩) (P.us ⟨2, by omega⟩) := ha ▸ hx0_ua1
    have huStar_x3 : G.Adj uStar (P.xs ⟨3, by omega⟩) := by
      have : (⟨a₁.1 + 1, by omega⟩ : Fin 7) = ⟨3, by omega⟩ := Fin.ext (by simp [ha])
      exact this ▸ huStar_xa1p1
    let idxL : List (Fin 8 ⊕ Fin 8) :=
      [Sum.inl 7, Sum.inr 0, Sum.inl 0, Sum.inr 2, Sum.inl 2, Sum.inr 1, Sum.inl 1, Sum.inr 7,
       Sum.inl 3, Sum.inr 3, Sum.inl 4, Sum.inr 4, Sum.inl 5, Sum.inr 5, Sum.inl 6, Sum.inr 6]
    refine ⟨idxL.map e, List.Nodup.map he (by decide), ?_, by rfl⟩
    simp only [idxL, e, biu_even7_embed, List.map_cons, List.map_nil, List.isChain_cons_cons,
      List.isChain_singleton, and_true, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 8).1 = 3 by rfl, show (4 : Fin 8).1 = 4 by rfl, show (5 : Fin 8).1 = 5 by rfl,
      show (6 : Fin 8).1 = 6 by rfl, show (7 : Fin 8).1 = 7 by rfl,
      show (0 : ℕ) < 7 by omega, show (1 : ℕ) < 7 by omega, show (2 : ℕ) < 7 by omega,
      show (3 : ℕ) < 7 by omega, show (4 : ℕ) < 7 by omega, show (5 : ℕ) < 7 by omega,
      show (6 : ℕ) < 7 by omega, show ¬((7 : ℕ) < 7) by omega, ↓reduceDIte]
    exact ⟨biu_bipAdj_SI hxStarS (P.hus _) hxStar_u0,
      biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hfg ⟨0, by omega⟩).symm,
      biu_bipAdj_SI (P.hxs _) (P.hus _) hx0_u2,
      biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hfg ⟨2, by omega⟩).symm,
      biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hgf 1 (by omega)).symm,
      biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hfg ⟨1, by omega⟩).symm,
      biu_bipAdj_SI (P.hxs _) huStarI huStar_x1.symm,
      biu_bipAdj_IS huStarI (P.hxs _) huStar_x3,
      biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨3, by omega⟩),
      biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf 3 (by omega)),
      biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨4, by omega⟩),
      biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf 4 (by omega)),
      biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨5, by omega⟩),
      biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf 5 (by omega)),
      biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨6, by omega⟩)⟩
  · have hx0_u3 : G.Adj (P.xs ⟨0, by omega⟩) (P.us ⟨3, by omega⟩) := ha ▸ hx0_ua1
    have huStar_x4 : G.Adj uStar (P.xs ⟨4, by omega⟩) := by
      have : (⟨a₁.1 + 1, by omega⟩ : Fin 7) = ⟨4, by omega⟩ := Fin.ext (by simp [ha])
      exact this ▸ huStar_xa1p1
    let idxL : List (Fin 8 ⊕ Fin 8) :=
      [Sum.inl 7, Sum.inr 0, Sum.inl 0, Sum.inr 3, Sum.inl 3, Sum.inr 2, Sum.inl 2, Sum.inr 1,
       Sum.inl 1, Sum.inr 7, Sum.inl 4, Sum.inr 4, Sum.inl 5, Sum.inr 5, Sum.inl 6, Sum.inr 6]
    refine ⟨idxL.map e, List.Nodup.map he (by decide), ?_, by rfl⟩
    simp only [idxL, e, biu_even7_embed, List.map_cons, List.map_nil, List.isChain_cons_cons,
      List.isChain_singleton, and_true, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 8).1 = 3 by rfl, show (4 : Fin 8).1 = 4 by rfl, show (5 : Fin 8).1 = 5 by rfl,
      show (6 : Fin 8).1 = 6 by rfl, show (7 : Fin 8).1 = 7 by rfl,
      show (0 : ℕ) < 7 by omega, show (1 : ℕ) < 7 by omega, show (2 : ℕ) < 7 by omega,
      show (3 : ℕ) < 7 by omega, show (4 : ℕ) < 7 by omega, show (5 : ℕ) < 7 by omega,
      show (6 : ℕ) < 7 by omega, show ¬((7 : ℕ) < 7) by omega, ↓reduceDIte]
    exact ⟨biu_bipAdj_SI hxStarS (P.hus _) hxStar_u0,
      biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hfg ⟨0, by omega⟩).symm,
      biu_bipAdj_SI (P.hxs _) (P.hus _) hx0_u3,
      biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hfg ⟨3, by omega⟩).symm,
      biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hgf 2 (by omega)).symm,
      biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hfg ⟨2, by omega⟩).symm,
      biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hgf 1 (by omega)).symm,
      biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hfg ⟨1, by omega⟩).symm,
      biu_bipAdj_SI (P.hxs _) huStarI huStar_x1.symm,
      biu_bipAdj_IS huStarI (P.hxs _) huStar_x4,
      biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨4, by omega⟩),
      biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf 4 (by omega)),
      biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨5, by omega⟩),
      biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf 5 (by omega)),
      biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨6, by omega⟩)⟩

omit [Fintype α] in
/-- Maximal even alternating path dichotomy: `p = 7` and `N_I(x₀)` partitions `Fin 7` with `N_S(u₆)`. -/
private lemma biu_k4_m8_lp_even_split {G : SimpleGraph α} {S I : Finset α} {p : ℕ}
    (hdisj : Disjoint S I)
    (hdegI : open scoped Classical in ∀ u ∈ I, 4 ≤ (S.filter (G.Adj u)).card)
    (hdegS_ge3 : open scoped Classical in ∀ x ∈ S, 3 ≤ (I.filter (G.Adj x)).card)
    (hHall : open scoped Classical in ∀ X ⊆ S, 2 ≤ X.card → X.card < 8 →
      X.card + 1 ≤ (I.filter (fun u => ∃ x ∈ X, G.Adj x u)).card)
    (hp1 : 1 ≤ p) (hp7 : p ≤ 7) (Q : EvenAltPath G S I p)
    (hmax : ∀ L : List α, L.Nodup → L.IsChain (BipAdj G S I) → L.length ≤ 2 * p) :
    (∀ u ∈ I, G.Adj (Q.xs ⟨0, by omega⟩) u → ∃ j : Fin p, Q.us j = u) ∧
    (∀ x ∈ S, G.Adj (Q.us ⟨p - 1, by omega⟩) x → ∃ j : Fin p, Q.xs j = x) ∧
    (∀ j : Fin p, ¬(G.Adj (Q.xs ⟨0, by omega⟩) (Q.us j) ∧ G.Adj (Q.us ⟨p - 1, by omega⟩) (Q.xs j))) ∧
    p = 7 ∧
    (∀ j : Fin p, G.Adj (Q.xs ⟨0, by omega⟩) (Q.us j) ↔ ¬G.Adj (Q.us ⟨p - 1, by omega⟩) (Q.xs j)) := by
  classical
  have hN0 : ∀ u ∈ I, G.Adj (Q.xs ⟨0, by omega⟩) u → ∃ j : Fin p, Q.us j = u := by
    intro u huI hadj
    by_contra hnot; push Not at hnot
    obtain ⟨L, hnd, hch, hlen⟩ := biu_even_prepend hdisj hp1 Q huI hnot hadj.symm
    have := hmax L hnd hch; omega
  have hNm : ∀ x ∈ S, G.Adj (Q.us ⟨p - 1, by omega⟩) x → ∃ j : Fin p, Q.xs j = x := by
    intro x hxS hadj
    by_contra hnot; push Not at hnot
    obtain ⟨L, hnd, hch, hlen⟩ := biu_even_append hdisj hp1 Q hxS hnot hadj
    have := hmax L hnd hch; omega
  have hno_cross : ∀ j : Fin p, ¬(G.Adj (Q.xs ⟨0, by omega⟩) (Q.us j) ∧ G.Adj (Q.us ⟨p - 1, by omega⟩) (Q.xs j)) := by
    intro j ⟨h1, h2⟩
    obtain ⟨L, hnd, hch, hlen⟩ := biu_even_cycle_contra hdisj hp1 hp7 hdegS_ge3 hHall Q (Or.inr ⟨j, h1, h2⟩)
    have := hmax L hnd hch; omega
  let AQ : Finset (Fin p) := Finset.univ.filter (fun j => G.Adj (Q.xs ⟨0, by omega⟩) (Q.us j))
  let CQ : Finset (Fin p) := Finset.univ.filter (fun j => G.Adj (Q.us ⟨p - 1, by omega⟩) (Q.xs j))
  have hAQ_ge3 : 3 ≤ AQ.card := by
    have hcard : AQ.card = (I.filter (G.Adj (Q.xs ⟨0, by omega⟩))).card := by
      refine Finset.card_bij (fun j _ => Q.us j)
        (fun j hj => Finset.mem_filter.mpr ⟨Q.hus j, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ _ _ h => Q.hus_inj h)
        (fun u hu => by
          obtain ⟨j, rfl⟩ := hN0 u (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hu).2
          exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩, rfl⟩)
    have := hdegS_ge3 _ (Q.hxs ⟨0, by omega⟩); omega
  have hCQ_ge4 : 4 ≤ CQ.card := by
    have hcard : CQ.card = (S.filter (G.Adj (Q.us ⟨p - 1, by omega⟩))).card := by
      refine Finset.card_bij (fun j _ => Q.xs j)
        (fun j hj => Finset.mem_filter.mpr ⟨Q.hxs j, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ _ _ h => Q.hxs_inj h)
        (fun x hx => by
          obtain ⟨j, rfl⟩ := hNm x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
          exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩, rfl⟩)
    have := hdegI _ (Q.hus ⟨p - 1, by omega⟩); omega
  have hdisjAC : Disjoint AQ CQ := Finset.disjoint_left.mpr (fun j hjA hjC =>
    hno_cross j ⟨(Finset.mem_filter.mp hjA).2, (Finset.mem_filter.mp hjC).2⟩)
  have hunion_le : (AQ ∪ CQ).card ≤ p := by
    calc (AQ ∪ CQ).card ≤ (Finset.univ : Finset (Fin p)).card := Finset.card_le_univ _
      _ = p := Fintype.card_fin p
  rw [Finset.card_union_of_disjoint hdisjAC] at hunion_le
  have hp_eq7 : p = 7 := by omega
  have hunion_eq : AQ ∪ CQ = Finset.univ := Finset.eq_univ_of_card _ (by
    rw [Finset.card_union_of_disjoint hdisjAC, Fintype.card_fin]; omega)
  refine ⟨hN0, hNm, hno_cross, hp_eq7, fun j => ⟨fun hA hC => hno_cross j ⟨hA, hC⟩, fun hNC => ?_⟩⟩
  have hj_mem : j ∈ AQ ∪ CQ := hunion_eq.symm ▸ Finset.mem_univ j
  rcases Finset.mem_union.mp hj_mem with hjA | hjC
  · exact (Finset.mem_filter.mp hjA).2
  · exact (hNC (Finset.mem_filter.mp hjC).2).elim

omit [Fintype α] in
/-- Subcase 1a of `biu_k4_m8_lp_even`: `G.Adj xStar uStar`. -/
private lemma biu_k4_m8_lp_even_case1a {G : SimpleGraph α} {S I : Finset α}
    (hdisj : Disjoint S I)
    (hdegI : open scoped Classical in ∀ u ∈ I, 4 ≤ (S.filter (G.Adj u)).card)
    (hdegS_ge3 : open scoped Classical in ∀ x ∈ S, 3 ≤ (I.filter (G.Adj x)).card)
    (P : EvenAltPath G S I 7)
    (hmax : ∀ L : List α, L.Nodup → L.IsChain (BipAdj G S I) → L.length ≤ 14)
    {xStar uStar : α} (hxStarS : xStar ∈ S) (huStarI : uStar ∈ I)
    (hxStar_out : ∀ i : Fin 7, P.xs i ≠ xStar) (huStar_out : ∀ i : Fin 7, P.us i ≠ uStar)
    (hS_part : ∀ x ∈ S, x = xStar ∨ ∃ i : Fin 7, P.xs i = x)
    (hI_part : ∀ u ∈ I, u = uStar ∨ ∃ i : Fin 7, P.us i = u)
    {A C : Finset (Fin 7)}
    (hA_def : ∀ j : Fin 7, j ∈ A ↔ G.Adj (P.xs ⟨0, by omega⟩) (P.us j))
    (hC_def : ∀ j : Fin 7, j ∈ C ↔ G.Adj (P.us ⟨6, by omega⟩) (P.xs j))
    (h0A : (⟨0, by omega⟩ : Fin 7) ∈ A) (h6C : (⟨6, by omega⟩ : Fin 7) ∈ C)
    (hAC_compl : ∀ j : Fin 7, j ∈ A ↔ j ∉ C) (hAc3 : A.card = 3) (hCc4 : C.card = 4)
    (huStar_noA : ∀ j ∈ A, ¬G.Adj uStar (P.xs j))
    (hxStar_noC : ∀ k ∈ C, ¬G.Adj xStar (P.us k))
    (hPj_nb : ∀ j ∈ A, 1 ≤ j.1 →
      (¬G.Adj (P.xs j) uStar) ∧
      ∀ s : Fin 7, G.Adj (P.xs j) (P.us s) ↔
        (s = j ∨ (∃ hs : s.1 < j.1, (⟨s.1 + 1, by omega⟩ : Fin 7) ∈ A) ∨ (j.1 < s.1 ∧ s ∈ A)))
    {a₁ a₂ : Fin 7} (ha₁A : a₁ ∈ A) (ha₂A : a₂ ∈ A)
    (ha1_1 : 1 ≤ a₁.1) (ha12 : a₁.1 < a₂.1) (ha2_5 : a₂.1 ≤ 5)
    (hAeq : A = {⟨0, by omega⟩, a₁, a₂}) (hxu_star : G.Adj xStar uStar) :
    False := by
  classical
  let e := biu_even7_embed P xStar uStar
  have he := biu_even7_embed_inj hdisj P hxStarS huStarI hxStar_out huStar_out
  have hA_er_c : (A.erase ⟨0, by omega⟩).card = 2 := by rw [Finset.card_erase_of_mem h0A, hAc3]
  have hnxStar_u0 : ¬G.Adj xStar (P.us ⟨0, by omega⟩) := by
    intro hadj
    let idxL : List (Fin 8 ⊕ Fin 8) :=
      [Sum.inr 7, Sum.inl 7, Sum.inr 0, Sum.inl 1, Sum.inr 1, Sum.inl 2, Sum.inr 2, Sum.inl 3,
       Sum.inr 3, Sum.inl 4, Sum.inr 4, Sum.inl 5, Sum.inr 5, Sum.inl 6, Sum.inr 6]
    have hnd : (idxL.map e).Nodup := List.Nodup.map he (by decide)
    have hch : (idxL.map e).IsChain (BipAdj G S I) := by
      simp only [idxL, e, biu_even7_embed, List.map_cons, List.map_nil, List.isChain_cons_cons,
        List.isChain_singleton, and_true, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 8).1 = 3 by rfl, show (4 : Fin 8).1 = 4 by rfl, show (5 : Fin 8).1 = 5 by rfl,
        show (6 : Fin 8).1 = 6 by rfl, show (7 : Fin 8).1 = 7 by rfl,
        show (0 : ℕ) < 7 by omega, show (1 : ℕ) < 7 by omega, show (2 : ℕ) < 7 by omega,
        show (3 : ℕ) < 7 by omega, show (4 : ℕ) < 7 by omega, show (5 : ℕ) < 7 by omega,
        show (6 : ℕ) < 7 by omega, show ¬((7 : ℕ) < 7) by omega, ↓reduceDIte]
      exact ⟨biu_bipAdj_IS huStarI hxStarS hxu_star.symm,
        biu_bipAdj_SI hxStarS (P.hus _) hadj,
        biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf 0 (by omega)),
        biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨1, by omega⟩),
        biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf 1 (by omega)),
        biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨2, by omega⟩),
        biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf 2 (by omega)),
        biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨3, by omega⟩),
        biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf 3 (by omega)),
        biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨4, by omega⟩),
        biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf 4 (by omega)),
        biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨5, by omega⟩),
        biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf 5 (by omega)),
        biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨6, by omega⟩)⟩
    have := hmax (idxL.map e) hnd hch
    simp only [idxL, List.length_map, List.length_cons, List.length_nil] at this; omega
  have hnuStar_x6 : ¬G.Adj uStar (P.xs ⟨6, by omega⟩) := by
    intro hadj
    let idxL : List (Fin 8 ⊕ Fin 8) :=
      [Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1, Sum.inl 2, Sum.inr 2, Sum.inl 3, Sum.inr 3,
       Sum.inl 4, Sum.inr 4, Sum.inl 5, Sum.inr 5, Sum.inl 6, Sum.inr 7, Sum.inl 7]
    have hnd : (idxL.map e).Nodup := List.Nodup.map he (by decide)
    have hch : (idxL.map e).IsChain (BipAdj G S I) := by
      simp only [idxL, e, biu_even7_embed, List.map_cons, List.map_nil, List.isChain_cons_cons,
        List.isChain_singleton, and_true, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 8).1 = 3 by rfl, show (4 : Fin 8).1 = 4 by rfl, show (5 : Fin 8).1 = 5 by rfl,
        show (6 : Fin 8).1 = 6 by rfl, show (7 : Fin 8).1 = 7 by rfl,
        show (0 : ℕ) < 7 by omega, show (1 : ℕ) < 7 by omega, show (2 : ℕ) < 7 by omega,
        show (3 : ℕ) < 7 by omega, show (4 : ℕ) < 7 by omega, show (5 : ℕ) < 7 by omega,
        show (6 : ℕ) < 7 by omega, show ¬((7 : ℕ) < 7) by omega, ↓reduceDIte]
      exact ⟨biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨0, by omega⟩),
        biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf 0 (by omega)),
        biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨1, by omega⟩),
        biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf 1 (by omega)),
        biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨2, by omega⟩),
        biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf 2 (by omega)),
        biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨3, by omega⟩),
        biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf 3 (by omega)),
        biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨4, by omega⟩),
        biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf 4 (by omega)),
        biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨5, by omega⟩),
        biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf 5 (by omega)),
        biu_bipAdj_SI (P.hxs _) huStarI hadj.symm,
        biu_bipAdj_IS huStarI hxStarS hxu_star.symm⟩
    have := hmax (idxL.map e) hnd hch
    simp only [idxL, List.length_map, List.length_cons, List.length_nil] at this; omega
  have hxStar_A : ∀ j ∈ A.erase ⟨0, by omega⟩, G.Adj xStar (P.us j) := by
    have hsub : I.filter (G.Adj xStar) ⊆ insert uStar ((A.erase ⟨0, by omega⟩).image P.us) := by
      intro u hu
      have huI := (Finset.mem_filter.mp hu).1
      have hxu := (Finset.mem_filter.mp hu).2
      rcases hI_part u huI with rfl | ⟨j, rfl⟩
      · exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, ?_, rfl⟩)
        have hjA : j ∈ A := by
          by_contra hNA; exact hxStar_noC j (by by_contra hNC; exact hNA ((hAC_compl j).mpr hNC)) hxu
        exact Finset.mem_erase.mpr ⟨fun h => hnxStar_u0 (h ▸ hxu), hjA⟩
    have hcard_rhs : (insert uStar ((A.erase ⟨0, by omega⟩).image P.us)).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_image_le.trans (by omega)) 1)
    have hdeg3 := hdegS_ge3 xStar hxStarS
    have heq : I.filter (G.Adj xStar) = insert uStar ((A.erase ⟨0, by omega⟩).image P.us) :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    intro j hj
    exact (Finset.mem_filter.mp (heq.symm ▸ Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨j, hj, rfl⟩))).2
  have huStar_C : ∀ k ∈ C.erase ⟨6, by omega⟩, G.Adj uStar (P.xs k) := by
    have hsub : S.filter (G.Adj uStar) ⊆ insert xStar ((C.erase ⟨6, by omega⟩).image P.xs) := by
      intro x hx
      have hxS := (Finset.mem_filter.mp hx).1
      have hux := (Finset.mem_filter.mp hx).2
      rcases hS_part x hxS with rfl | ⟨k, rfl⟩
      · exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k, ?_, rfl⟩)
        have hkC : k ∈ C := by by_contra hNC; exact huStar_noA k ((hAC_compl k).mpr hNC) hux
        exact Finset.mem_erase.mpr ⟨fun h => hnuStar_x6 (h ▸ hux), hkC⟩
    have hC_er_c : (C.erase ⟨6, by omega⟩).card = 3 := by rw [Finset.card_erase_of_mem h6C, hCc4]
    have hcard_rhs : (insert xStar ((C.erase ⟨6, by omega⟩).image P.xs)).card ≤ 4 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_image_le.trans (by omega)) 1)
    have hdeg4 := hdegI uStar huStarI
    have heq : S.filter (G.Adj uStar) = insert xStar ((C.erase ⟨6, by omega⟩).image P.xs) :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    intro k hk
    exact (Finset.mem_filter.mp (heq.symm ▸ Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨k, hk, rfl⟩))).2
  have hno_step : ∀ j ∈ A.erase ⟨0, by omega⟩, ∀ (hj5 : j.1 ≤ 5),
      (⟨j.1 + 1, by omega⟩ : Fin 7) ∉ C.erase ⟨6, by omega⟩ := by
    intro j hjA hj5 hj1C
    have hj1 : 1 ≤ j.1 := by
      have hne : j.1 ≠ 0 := fun h => Finset.ne_of_mem_erase hjA (Fin.ext h); omega
    obtain ⟨L, hnd, hch, hlen⟩ := biu_even7_insert_pair hdisj P hxStarS huStarI
      hxStar_out huStar_out hxu_star hj1 hj5 (hxStar_A j hjA) (huStar_C _ hj1C)
    have := hmax L hnd hch; omega
  have ha₂_eq5 : a₂ = ⟨5, by omega⟩ := by
    have h1 := hno_step a₂ (Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, ha₂A⟩) ha2_5
    by_contra hne5
    have hlt5 : a₂.1 < 5 := by have : a₂.1 ≠ 5 := fun h => hne5 (Fin.ext h); omega
    have hnotA : (⟨a₂.1 + 1, by omega⟩ : Fin 7) ∉ A := by
      rw [hAeq]; simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h | h) <;> (have := congrArg Fin.val h; dsimp at this; omega)
    have hinC : (⟨a₂.1 + 1, by omega⟩ : Fin 7) ∈ C := by
      by_contra hNC; exact hnotA ((hAC_compl _).mpr hNC)
    exact h1 (Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, hinC⟩)
  have ha₁_eq4 : a₁ = ⟨4, by omega⟩ := by
    have h1 := hno_step a₁ (Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, ha₁A⟩) (by omega)
    by_contra hne4
    have hlt4 : a₁.1 < 4 := by
      have : a₁.1 ≠ 4 := fun h => hne4 (Fin.ext h)
      have : a₂.1 = 5 := congrArg Fin.val ha₂_eq5; omega
    have hnotA : (⟨a₁.1 + 1, by omega⟩ : Fin 7) ∉ A := by
      rw [hAeq, ha₂_eq5]; simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h | h) <;> (have := congrArg Fin.val h; dsimp at this; omega)
    have hinC : (⟨a₁.1 + 1, by omega⟩ : Fin 7) ∈ C := by
      by_contra hNC; exact hnotA ((hAC_compl _).mpr hNC)
    exact h1 (Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, hinC⟩)
  have h4A : (⟨4, by omega⟩ : Fin 7) ∈ A := ha₁_eq4 ▸ ha₁A
  have h5A : (⟨5, by omega⟩ : Fin 7) ∈ A := ha₂_eq5 ▸ ha₂A
  rw [ha₁_eq4, ha₂_eq5] at hAeq
  have h1C : (⟨1, by omega⟩ : Fin 7) ∈ C := by
    by_contra hNC
    have h1A := (hAC_compl ⟨1, by omega⟩).mpr hNC
    rw [hAeq] at h1A; simp [Fin.ext_iff] at h1A
  have h3C : (⟨3, by omega⟩ : Fin 7) ∈ C := by
    by_contra hNC
    have h3A := (hAC_compl ⟨3, by omega⟩).mpr hNC
    rw [hAeq] at h3A; simp [Fin.ext_iff] at h3A
  have hx0u4 : G.Adj (P.xs ⟨0, by omega⟩) (P.us ⟨4, by omega⟩) := (hA_def ⟨4, by omega⟩).mp h4A
  have hxStar_u4 : G.Adj xStar (P.us ⟨4, by omega⟩) := hxStar_A ⟨4, by omega⟩ (Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], h4A⟩)
  have huStar_x1 : G.Adj uStar (P.xs ⟨1, by omega⟩) := huStar_C ⟨1, by omega⟩ (Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], h1C⟩)
  have hu6x3 : G.Adj (P.us ⟨6, by omega⟩) (P.xs ⟨3, by omega⟩) := (hC_def ⟨3, by omega⟩).mp h3C
  have hx5u3 : G.Adj (P.xs ⟨5, by omega⟩) (P.us ⟨3, by omega⟩) :=
    ((hPj_nb ⟨5, by omega⟩ h5A (by omega)).2 ⟨3, by omega⟩).mpr (Or.inr (Or.inl ⟨show (3 : ℕ) < 5 by omega, h4A⟩))
  let idxL : List (Fin 8 ⊕ Fin 8) :=
    [Sum.inr 0, Sum.inl 0, Sum.inr 4, Sum.inl 7, Sum.inr 7, Sum.inl 1, Sum.inr 1, Sum.inl 2,
     Sum.inr 2, Sum.inl 3, Sum.inr 6, Sum.inl 6, Sum.inr 5, Sum.inl 5, Sum.inr 3, Sum.inl 4]
  have hLnd : (idxL.map e).Nodup := List.Nodup.map he (by decide)
  have hLch : (idxL.map e).IsChain (BipAdj G S I) := by
    simp only [idxL, e, biu_even7_embed, List.map_cons, List.map_nil, List.isChain_cons_cons,
      List.isChain_singleton, and_true, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 8).1 = 3 by rfl, show (4 : Fin 8).1 = 4 by rfl, show (5 : Fin 8).1 = 5 by rfl,
      show (6 : Fin 8).1 = 6 by rfl, show (7 : Fin 8).1 = 7 by rfl,
      show (0 : ℕ) < 7 by omega, show (1 : ℕ) < 7 by omega, show (2 : ℕ) < 7 by omega,
      show (3 : ℕ) < 7 by omega, show (4 : ℕ) < 7 by omega, show (5 : ℕ) < 7 by omega,
      show (6 : ℕ) < 7 by omega, show ¬((7 : ℕ) < 7) by omega, ↓reduceDIte]
    exact ⟨biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hfg ⟨0, by omega⟩).symm,
      biu_bipAdj_SI (P.hxs _) (P.hus _) hx0u4,
      biu_bipAdj_IS (P.hus _) hxStarS hxStar_u4.symm,
      biu_bipAdj_SI hxStarS huStarI hxu_star,
      biu_bipAdj_IS huStarI (P.hxs _) huStar_x1,
      biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨1, by omega⟩),
      biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf 1 (by omega)),
      biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨2, by omega⟩),
      biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf 2 (by omega)),
      biu_bipAdj_SI (P.hxs _) (P.hus _) hu6x3.symm,
      biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hfg ⟨6, by omega⟩).symm,
      biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hgf 5 (by omega)).symm,
      biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hfg ⟨5, by omega⟩).symm,
      biu_bipAdj_SI (P.hxs _) (P.hus _) hx5u3,
      biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf 3 (by omega))⟩
  have := hmax (idxL.map e) hLnd hLch
  simp only [idxL, List.length_map, List.length_cons, List.length_nil] at this; omega

omit [Fintype α] in
/-- Subcase 1b of `biu_k4_m8_lp_even`: `¬G.Adj xStar uStar`. -/
private lemma biu_k4_m8_lp_even_case1b {G : SimpleGraph α} {S I : Finset α}
    (hdisj : Disjoint S I)
    (hdegI : open scoped Classical in ∀ u ∈ I, 4 ≤ (S.filter (G.Adj u)).card)
    (hdegS_ge3 : open scoped Classical in ∀ x ∈ S, 3 ≤ (I.filter (G.Adj x)).card)
    (hHall : open scoped Classical in ∀ X ⊆ S, 2 ≤ X.card → X.card < 8 →
      X.card + 1 ≤ (I.filter (fun u => ∃ x ∈ X, G.Adj x u)).card)
    (P : EvenAltPath G S I 7)
    (hmax : ∀ L : List α, L.Nodup → L.IsChain (BipAdj G S I) → L.length ≤ 14)
    {xStar uStar : α} (hxStarS : xStar ∈ S) (huStarI : uStar ∈ I)
    (hxStar_out : ∀ i : Fin 7, P.xs i ≠ xStar) (huStar_out : ∀ i : Fin 7, P.us i ≠ uStar)
    (hS_part : ∀ x ∈ S, x = xStar ∨ ∃ i : Fin 7, P.xs i = x)
    (hI_part : ∀ u ∈ I, u = uStar ∨ ∃ i : Fin 7, P.us i = u)
    (hP_N0 : ∀ u ∈ I, G.Adj (P.xs ⟨0, by omega⟩) u → ∃ j : Fin 7, P.us j = u)
    {A C : Finset (Fin 7)}
    (hA_def : ∀ j : Fin 7, j ∈ A ↔ G.Adj (P.xs ⟨0, by omega⟩) (P.us j))
    (h0A : (⟨0, by omega⟩ : Fin 7) ∈ A)
    (hAC_compl : ∀ j : Fin 7, j ∈ A ↔ j ∉ C) (hAc3 : A.card = 3) (hCc4 : C.card = 4)
    (huStar_noA : ∀ j ∈ A, ¬G.Adj uStar (P.xs j))
    (hxStar_noC : ∀ k ∈ C, ¬G.Adj xStar (P.us k))
    (hPj_nb : ∀ j ∈ A, 1 ≤ j.1 →
      (¬G.Adj (P.xs j) uStar) ∧
      ∀ s : Fin 7, G.Adj (P.xs j) (P.us s) ↔
        (s = j ∨ (∃ hs : s.1 < j.1, (⟨s.1 + 1, by omega⟩ : Fin 7) ∈ A) ∨ (j.1 < s.1 ∧ s ∈ A)))
    {a₁ a₂ : Fin 7} (ha₁A : a₁ ∈ A) (ha₂A : a₂ ∈ A)
    (ha1_1 : 1 ≤ a₁.1) (ha12 : a₁.1 < a₂.1) (ha2_5 : a₂.1 ≤ 5)
    (hAeq : A = {⟨0, by omega⟩, a₁, a₂}) (hxu_star : ¬G.Adj xStar uStar) :
    False := by
  classical
  have hxStar_A : ∀ j ∈ A, G.Adj xStar (P.us j) := by
    have hsub : I.filter (G.Adj xStar) ⊆ A.image P.us := by
      intro u hu
      have huI := (Finset.mem_filter.mp hu).1
      have hxu := (Finset.mem_filter.mp hu).2
      rcases hI_part u huI with rfl | ⟨j, rfl⟩
      · exact (hxu_star hxu).elim
      · refine Finset.mem_image.mpr ⟨j, ?_, rfl⟩
        by_contra hNA; exact hxStar_noC j (by by_contra hNC; exact hNA ((hAC_compl j).mpr hNC)) hxu
    have hcard_rhs : (A.image P.us).card = 3 := by rw [Finset.card_image_of_injective _ P.hus_inj, hAc3]
    have hdeg3 := hdegS_ge3 xStar hxStarS
    have heq : I.filter (G.Adj xStar) = A.image P.us := Finset.eq_of_subset_of_card_le hsub (by omega)
    intro j hj
    exact (Finset.mem_filter.mp (heq.symm ▸ Finset.mem_image.mpr ⟨j, hj, rfl⟩)).2
  have huStar_C : ∀ k ∈ C, G.Adj uStar (P.xs k) := by
    have hsub : S.filter (G.Adj uStar) ⊆ C.image P.xs := by
      intro x hx
      have hxS := (Finset.mem_filter.mp hx).1
      have hux := (Finset.mem_filter.mp hx).2
      rcases hS_part x hxS with rfl | ⟨k, rfl⟩
      · exact (hxu_star hux.symm).elim
      · refine Finset.mem_image.mpr ⟨k, ?_, rfl⟩
        by_contra hNC; exact huStar_noA k ((hAC_compl k).mpr hNC) hux
    have hcard_rhs : (C.image P.xs).card = 4 := by rw [Finset.card_image_of_injective _ P.hxs_inj, hCc4]
    have hdeg4 := hdegI uStar huStarI
    have heq : S.filter (G.Adj uStar) = C.image P.xs := Finset.eq_of_subset_of_card_le hsub (by omega)
    intro k hk
    exact (Finset.mem_filter.mp (heq.symm ▸ Finset.mem_image.mpr ⟨k, hk, rfl⟩)).2
  let Xlow : Finset α := insert xStar (A.image P.xs)
  have hXlow_sub : Xlow ⊆ S := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxA
    · exact hxStarS
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxA; exact P.hxs j
  have hxStar_not_Aim : xStar ∉ A.image P.xs := fun h => by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h; exact hxStar_out j hj
  have hXlow_c : Xlow.card = 4 := by
    rw [Finset.card_insert_of_notMem hxStar_not_Aim, Finset.card_image_of_injective _ P.hxs_inj, hAc3]
  have hHlow := hHall Xlow hXlow_sub (by omega) (by omega)
  let Ulow : Finset α := {P.us ⟨0, by omega⟩, P.us a₁, P.us a₂,
    P.us ⟨a₁.1 - 1, by omega⟩, P.us ⟨a₂.1 - 1, by omega⟩}
  have hN_sub : I.filter (fun u => ∃ x ∈ Xlow, G.Adj x u) ⊆ Ulow := by
    intro u hu
    have huI := (Finset.mem_filter.mp hu).1
    obtain ⟨x, hxX, hxu⟩ := (Finset.mem_filter.mp hu).2
    rcases Finset.mem_insert.mp hxX with rfl | hxA
    · rcases hI_part u huI with rfl | ⟨s, rfl⟩
      · exact (hxu_star hxu).elim
      · have hsA : s ∈ A := by
          by_contra hNA; exact hxStar_noC s (by by_contra hNC; exact hNA ((hAC_compl s).mpr hNC)) hxu
        rw [hAeq] at hsA; simp only [Finset.mem_insert, Finset.mem_singleton] at hsA
        simp only [Ulow, Finset.mem_insert, Finset.mem_singleton]
        rcases hsA with hs0 | hs1 | hs2
        · left; rw [hs0]
        · right; left; rw [hs1]
        · right; right; left; rw [hs2]
    · obtain ⟨j, hjA, rfl⟩ := Finset.mem_image.mp hxA
      rw [hAeq] at hjA; simp only [Finset.mem_insert, Finset.mem_singleton] at hjA
      rcases hjA with hj0 | hj1 | hj2
      · rw [hj0] at hxu
        obtain ⟨s, rfl⟩ := hP_N0 u huI hxu
        have hsA : s ∈ A := (hA_def s).mpr hxu
        rw [hAeq] at hsA; simp only [Finset.mem_insert, Finset.mem_singleton] at hsA
        simp only [Ulow, Finset.mem_insert, Finset.mem_singleton]
        rcases hsA with hs0 | hs1 | hs2
        · left; rw [hs0]
        · right; left; rw [hs1]
        · right; right; left; rw [hs2]
      · rw [hj1] at hxu
        rcases hI_part u huI with rfl | ⟨s, rfl⟩
        · exact ((hPj_nb a₁ ha₁A ha1_1).1 hxu).elim
        · have hs := ((hPj_nb a₁ ha₁A ha1_1).2 s).mp hxu
          simp only [Ulow, Finset.mem_insert, Finset.mem_singleton]
          rcases hs with hseq | ⟨hlt, hs1A⟩ | ⟨_, hsA⟩
          · right; left; rw [hseq]
          · rw [hAeq] at hs1A; simp only [Finset.mem_insert, Finset.mem_singleton] at hs1A
            rcases hs1A with h0 | h1 | h2
            · have := congrArg Fin.val h0; dsimp at this; omega
            · right; right; right; left; congr 1
              exact Fin.ext (by have := congrArg Fin.val h1; dsimp at this ⊢; omega)
            · have := congrArg Fin.val h2; dsimp at this; omega
          · rw [hAeq] at hsA; simp only [Finset.mem_insert, Finset.mem_singleton] at hsA
            rcases hsA with hs0 | hs1 | hs2
            · left; rw [hs0]
            · right; left; rw [hs1]
            · right; right; left; rw [hs2]
      · rw [hj2] at hxu
        rcases hI_part u huI with rfl | ⟨s, rfl⟩
        · exact ((hPj_nb a₂ ha₂A (by omega)).1 hxu).elim
        · have hs := ((hPj_nb a₂ ha₂A (by omega)).2 s).mp hxu
          simp only [Ulow, Finset.mem_insert, Finset.mem_singleton]
          rcases hs with hseq | ⟨hlt, hs1A⟩ | ⟨_, hsA⟩
          · right; right; left; rw [hseq]
          · rw [hAeq] at hs1A; simp only [Finset.mem_insert, Finset.mem_singleton] at hs1A
            rcases hs1A with h0 | h1 | h2
            · have := congrArg Fin.val h0; dsimp at this; omega
            · right; right; right; left; congr 1
              exact Fin.ext (by have := congrArg Fin.val h1; dsimp at this ⊢; omega)
            · right; right; right; right; congr 1
              exact Fin.ext (by have := congrArg Fin.val h2; dsimp at this ⊢; omega)
          · rw [hAeq] at hsA; simp only [Finset.mem_insert, Finset.mem_singleton] at hsA
            rcases hsA with hs0 | hs1 | hs2
            · left; rw [hs0]
            · right; left; rw [hs1]
            · right; right; left; rw [hs2]
  have hUlow_ge5 : 5 ≤ Ulow.card := by have := Finset.card_le_card hN_sub; omega
  have ha1_ge2 : 2 ≤ a₁.1 := by
    by_contra hlt2
    have hsub : Ulow ⊆ {P.us ⟨0, by omega⟩, P.us a₁, P.us a₂, P.us ⟨a₂.1 - 1, by omega⟩} := by
      intro u hu; simp only [Ulow, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
      rcases hu with h0 | h1 | h2 | h3 | h4
      · left; exact h0
      · right; left; exact h1
      · right; right; left; exact h2
      · left; rw [h3]; congr 1; exact Fin.ext (by dsimp; omega)
      · right; right; right; exact h4
    have hle4 : ({P.us ⟨0, by omega⟩, P.us a₁, P.us a₂, P.us ⟨a₂.1 - 1, by omega⟩} : Finset α).card ≤ 4 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)) 1)
    have := (Finset.card_le_card hsub).trans hle4; omega
  have ha12_gap : a₁.1 + 2 ≤ a₂.1 := by
    by_contra hlt
    have hsub : Ulow ⊆ {P.us ⟨0, by omega⟩, P.us a₁, P.us a₂, P.us ⟨a₁.1 - 1, by omega⟩} := by
      intro u hu; simp only [Ulow, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
      rcases hu with h0 | h1 | h2 | h3 | h4
      · left; exact h0
      · right; left; exact h1
      · right; right; left; exact h2
      · right; right; right; exact h3
      · right; left; rw [h4]; congr 1; exact Fin.ext (by dsimp; omega)
    have hle4 : ({P.us ⟨0, by omega⟩, P.us a₁, P.us a₂, P.us ⟨a₁.1 - 1, by omega⟩} : Finset α).card ≤ 4 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)) 1)
    have := (Finset.card_le_card hsub).trans hle4; omega
  have h1C : (⟨1, by omega⟩ : Fin 7) ∈ C := by
    by_contra hNC
    have h1A := (hAC_compl ⟨1, by omega⟩).mpr hNC
    rw [hAeq] at h1A; simp only [Finset.mem_insert, Finset.mem_singleton] at h1A
    rcases h1A with h | h | h <;> (have := congrArg Fin.val h; dsimp at this; omega)
  have ha1p1C : (⟨a₁.1 + 1, by omega⟩ : Fin 7) ∈ C := by
    by_contra hNC
    have hA := (hAC_compl ⟨a₁.1 + 1, by omega⟩).mpr hNC
    rw [hAeq] at hA; simp only [Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with h | h | h <;> (have := congrArg Fin.val h; dsimp at this; omega)
  obtain ⟨L, hnd, hch, hlen⟩ := biu_even7_case1b_path hdisj P hxStarS huStarI
    hxStar_out huStar_out ha1_ge2 (by omega)
    (hxStar_A ⟨0, by omega⟩ h0A) ((hA_def a₁).mp ha₁A)
    (huStar_C ⟨1, by omega⟩ h1C) (huStar_C ⟨a₁.1 + 1, by omega⟩ ha1p1C)
  have := hmax L hnd hch; omega

omit [Fintype α] in
/-- Unified Case 1 of Longest-Path Bipartite Dirac (`|P| = 2p ≤ 14`, arbitrary `|S_{≤ 3}|`). -/
private lemma biu_k4_m8_lp_even {G : SimpleGraph α} {S I : Finset α} {p : ℕ}
    (hdisj : Disjoint S I) (hSc : S.card = 8) (hIc : I.card = 8)
    (hdegI : open scoped Classical in ∀ u ∈ I, 4 ≤ (S.filter (G.Adj u)).card)
    (hdegS_ge3 : open scoped Classical in ∀ x ∈ S, 3 ≤ (I.filter (G.Adj x)).card)
    (hHall : open scoped Classical in ∀ X ⊆ S, 2 ≤ X.card → X.card < 8 →
      X.card + 1 ≤ (I.filter (fun u => ∃ x ∈ X, G.Adj x u)).card)
    (hp1 : 1 ≤ p) (hp7 : p ≤ 7) (P : EvenAltPath G S I p)
    (hmax : ∀ L : List α, L.Nodup → L.IsChain (BipAdj G S I) → L.length ≤ 2 * p) :
    False := by
  classical
  have heven_split := fun Q => biu_k4_m8_lp_even_split hdisj hdegI hdegS_ge3 hHall hp1 hp7 Q hmax
  obtain ⟨hP_N0, hP_Nm, _, rfl, hP_iff⟩ := heven_split P
  let Xim := Finset.univ.image P.xs
  let Uim := Finset.univ.image P.us
  have hXim_sub : Xim ⊆ S := fun x hx => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact P.hxs i
  have hUim_sub : Uim ⊆ I := fun u hu => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu; exact P.hus i
  have hXim_c : Xim.card = 7 := by rw [Finset.card_image_of_injective _ P.hxs_inj, Finset.card_fin]
  have hUim_c : Uim.card = 7 := by rw [Finset.card_image_of_injective _ P.hus_inj, Finset.card_fin]
  obtain ⟨xStar, hxStar_eq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_sdiff_of_subset hXim_sub, hSc, hXim_c] : (S \ Xim).card = 1)
  obtain ⟨uStar, huStar_eq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_sdiff_of_subset hUim_sub, hIc, hUim_c] : (I \ Uim).card = 1)
  have hxStar_mem : xStar ∈ S \ Xim := hxStar_eq.symm ▸ Finset.mem_singleton_self xStar
  have huStar_mem : uStar ∈ I \ Uim := huStar_eq.symm ▸ Finset.mem_singleton_self uStar
  have hxStarS : xStar ∈ S := (Finset.mem_sdiff.mp hxStar_mem).1
  have huStarI : uStar ∈ I := (Finset.mem_sdiff.mp huStar_mem).1
  have hxStar_out : ∀ i : Fin 7, P.xs i ≠ xStar := fun i h =>
    (Finset.mem_sdiff.mp hxStar_mem).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩)
  have huStar_out : ∀ i : Fin 7, P.us i ≠ uStar := fun i h =>
    (Finset.mem_sdiff.mp huStar_mem).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩)
  have hS_part : ∀ x ∈ S, x = xStar ∨ ∃ i : Fin 7, P.xs i = x := fun x hx =>
    if hxX : x ∈ Xim then let ⟨i, _, hi⟩ := Finset.mem_image.mp hxX; Or.inr ⟨i, hi⟩
    else Or.inl (Finset.mem_singleton.mp (hxStar_eq ▸ Finset.mem_sdiff.mpr ⟨hx, hxX⟩))
  have hI_part : ∀ u ∈ I, u = uStar ∨ ∃ i : Fin 7, P.us i = u := fun u hu =>
    if huU : u ∈ Uim then let ⟨i, _, hi⟩ := Finset.mem_image.mp huU; Or.inr ⟨i, hi⟩
    else Or.inl (Finset.mem_singleton.mp (huStar_eq ▸ Finset.mem_sdiff.mpr ⟨hu, huU⟩))
  let A : Finset (Fin 7) := Finset.univ.filter (fun j => G.Adj (P.xs ⟨0, by omega⟩) (P.us j))
  let C : Finset (Fin 7) := Finset.univ.filter (fun j => G.Adj (P.us ⟨6, by omega⟩) (P.xs j))
  have hA_def : ∀ j : Fin 7, j ∈ A ↔ G.Adj (P.xs ⟨0, by omega⟩) (P.us j) := fun j => by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
  have hC_def : ∀ j : Fin 7, j ∈ C ↔ G.Adj (P.us ⟨6, by omega⟩) (P.xs j) := fun j => by
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
  have h0A : (⟨0, by omega⟩ : Fin 7) ∈ A := (hA_def _).mpr (P.hfg ⟨0, by omega⟩)
  have h6C : (⟨6, by omega⟩ : Fin 7) ∈ C := (hC_def _).mpr (P.hfg ⟨6, by omega⟩).symm
  have hAC_compl : ∀ j : Fin 7, j ∈ A ↔ j ∉ C := fun j => by
    rw [hA_def, hC_def]; exact hP_iff j
  have hAC_disj : Disjoint A C := Finset.disjoint_left.mpr (fun j h1 h2 => (hAC_compl j).mp h1 h2)
  have hAC_univ : A ∪ C = Finset.univ := by
    ext j; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases hj : j ∈ C
    · exact Or.inr hj
    · exact Or.inl ((hAC_compl j).mpr hj)
  have hAc3 : A.card = 3 := by
    have hun := Finset.card_union_of_disjoint hAC_disj
    rw [hAC_univ, Finset.card_fin] at hun
    have hA3 : 3 ≤ A.card := by
      have hcard : A.card = (I.filter (G.Adj (P.xs ⟨0, by omega⟩))).card := by
        refine Finset.card_bij (fun j _ => P.us j)
          (fun j hj => Finset.mem_filter.mpr ⟨P.hus j, (hA_def j).mp hj⟩)
          (fun _ _ _ _ h => P.hus_inj h)
          (fun u hu => by
            obtain ⟨j, rfl⟩ := hP_N0 u (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hu).2
            exact ⟨j, (hA_def j).mpr (Finset.mem_filter.mp hu).2, rfl⟩)
      have := hdegS_ge3 _ (P.hxs ⟨0, by omega⟩); omega
    have hC4 : 4 ≤ C.card := by
      have hcard : C.card = (S.filter (G.Adj (P.us ⟨6, by omega⟩))).card := by
        refine Finset.card_bij (fun j _ => P.xs j)
          (fun j hj => Finset.mem_filter.mpr ⟨P.hxs j, (hC_def j).mp hj⟩)
          (fun _ _ _ _ h => P.hxs_inj h)
          (fun x hx => by
            obtain ⟨j, rfl⟩ := hP_Nm x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
            exact ⟨j, (hC_def j).mpr (Finset.mem_filter.mp hx).2, rfl⟩)
      have := hdegI _ (P.hus ⟨6, by omega⟩); omega
    omega
  have hCc4 : C.card = 4 := by
    have hun := Finset.card_union_of_disjoint hAC_disj
    rw [hAC_univ, Finset.card_fin] at hun; omega
  have huStar_noA : ∀ j ∈ A, ¬G.Adj uStar (P.xs j) := by
    intro j hjA hadj
    by_cases hj0 : j.1 = 0
    · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
      obtain ⟨L, hnd, hch, hlen⟩ := biu_even_prepend hdisj (by omega) P huStarI huStar_out (hj_eq ▸ hadj)
      have := hmax L hnd hch; omega
    · let Pj := biu_even_prefix_rev P j (by omega) ((hA_def j).mp hjA)
      have hPj0 : Pj.xs ⟨0, by omega⟩ = P.xs j := by
        simp only [Pj, biu_even_prefix_rev, Nat.zero_le, ↓reduceDIte, Nat.sub_zero]
      have hPj_out : ∀ r, Pj.us r ≠ uStar := fun r => by
        dsimp [Pj, biu_even_prefix_rev]; split_ifs <;> exact huStar_out _
      obtain ⟨L, hnd, hch, hlen⟩ := biu_even_prepend hdisj (by omega) Pj huStarI hPj_out (hPj0.symm ▸ hadj)
      have := hmax L hnd hch; omega
  have hxStar_noC : ∀ k ∈ C, ¬G.Adj xStar (P.us k) := by
    intro k hkC hadj
    by_cases hk6 : k.1 = 6
    · have hk_eq : k = ⟨6, by omega⟩ := Fin.ext hk6
      obtain ⟨L, hnd, hch, hlen⟩ := biu_even_append hdisj (by omega) P hxStarS hxStar_out (hk_eq ▸ hadj.symm)
      have := hmax L hnd hch; omega
    · let Pk := biu_even_suffix_rev P k (by omega) ((hC_def k).mp hkC)
      have hPk6 : Pk.us ⟨6, by omega⟩ = P.us k := by
        dsimp [Pk, biu_even_suffix_rev]
        simp only [show ¬(6 < k.1) by omega, ↓reduceDIte]
        congr 1; exact Fin.ext (by dsimp; omega)
      have hPk_out : ∀ r, Pk.xs r ≠ xStar := fun r => by
        dsimp [Pk, biu_even_suffix_rev]; split_ifs <;> exact hxStar_out _
      obtain ⟨L, hnd, hch, hlen⟩ := biu_even_append hdisj (by omega) Pk hxStarS hPk_out (hPk6.symm ▸ hadj.symm)
      have := hmax L hnd hch; omega
  have hPj_nb : ∀ j ∈ A, 1 ≤ j.1 →
      (¬G.Adj (P.xs j) uStar) ∧
      ∀ s : Fin 7, G.Adj (P.xs j) (P.us s) ↔
        (s = j ∨ (∃ hs : s.1 < j.1, (⟨s.1 + 1, by omega⟩ : Fin 7) ∈ A) ∨ (j.1 < s.1 ∧ s ∈ A)) := by
    intro j hjA hj1
    let Pj := biu_even_prefix_rev P j hj1 ((hA_def j).mp hjA)
    have hPj0 : Pj.xs ⟨0, by omega⟩ = P.xs j := by
      simp only [Pj, biu_even_prefix_rev, Nat.zero_le, ↓reduceDIte, Nat.sub_zero]
    have hPj6 : Pj.us ⟨6, by omega⟩ = P.us ⟨6, by omega⟩ := by
      have hjlt6 : j.1 < 6 := by
        by_contra hge
        have hj6 : j = ⟨6, by omega⟩ := Fin.ext (by dsimp; omega)
        exact (hAC_compl j).mp hjA (hj6 ▸ h6C)
      simp only [Pj, biu_even_prefix_rev, show ¬(6 < j.1) by omega, ↓reduceDIte]
    refine ⟨fun h => huStar_noA j hjA h.symm, fun s => ?_⟩
    by_cases hsj : s.1 < j.1
    · let r : Fin 7 := ⟨j.1 - 1 - s.1, by omega⟩
      have husr : Pj.us r = P.us s := by
        simp only [Pj, biu_even_prefix_rev, r, show j.1 - 1 - s.1 < j.1 by omega, ↓reduceDIte]
        exact congrArg P.us (Fin.ext (by dsimp; omega))
      have hxsr : Pj.xs r = P.xs ⟨s.1 + 1, by omega⟩ := by
        simp only [Pj, biu_even_prefix_rev, r, show j.1 - 1 - s.1 ≤ j.1 by omega, ↓reduceDIte]
        exact congrArg P.xs (Fin.ext (by dsimp; omega))
      have hiff := (heven_split Pj).2.2.2.2 r
      rw [hPj0, husr, hPj6, hxsr] at hiff
      rw [hiff, ← (hP_iff ⟨s.1 + 1, by omega⟩), ← hA_def]
      exact ⟨fun h => Or.inr (Or.inl ⟨hsj, h⟩), fun h => by rcases h with rfl | ⟨_, h⟩ | ⟨hlt, _⟩ <;> [omega; exact h; omega]⟩
    · by_cases hseq : s = j
      · subst hseq; exact ⟨fun _ => Or.inl rfl, fun _ => P.hfg s⟩
      · have hjlt : j.1 < s.1 := by have : s.1 ≠ j.1 := fun h => hseq (Fin.ext h); omega
        have huss : Pj.us s = P.us s := by simp only [Pj, biu_even_prefix_rev, hsj, ↓reduceDIte]
        have hxss : Pj.xs s = P.xs s := by simp only [Pj, biu_even_prefix_rev, show ¬(s.1 ≤ j.1) by omega, ↓reduceDIte]
        have hiff := (heven_split Pj).2.2.2.2 s
        rw [hPj0, huss, hPj6, hxss] at hiff
        rw [hiff, ← (hP_iff s), ← hA_def]
        exact ⟨fun h => Or.inr (Or.inr ⟨hjlt, h⟩), fun h => by rcases h with rfl | ⟨hlt, _⟩ | ⟨_, h⟩ <;> [omega; omega; exact h]⟩
  have hA_er_c : (A.erase ⟨0, by omega⟩).card = 2 := by rw [Finset.card_erase_of_mem h0A, hAc3]
  obtain ⟨p1, hp1_er, p2, hp2_er, hp12⟩ := Finset.one_lt_card.mp (by omega : 1 < (A.erase ⟨0, by omega⟩).card)
  have hex_ord : ∃ a₁ a₂ : Fin 7, a₁ ∈ A ∧ a₂ ∈ A ∧ 1 ≤ a₁.1 ∧ a₁.1 < a₂.1 ∧ a₂.1 ≤ 5 ∧
      A = {⟨0, by omega⟩, a₁, a₂} := by
    have h1A := Finset.mem_of_mem_erase hp1_er
    have h2A := Finset.mem_of_mem_erase hp2_er
    have h1ne0 : p1 ≠ ⟨0, by omega⟩ := Finset.ne_of_mem_erase hp1_er
    have h2ne0 : p2 ≠ ⟨0, by omega⟩ := Finset.ne_of_mem_erase hp2_er
    have h1ne0v : p1.1 ≠ 0 := fun h => h1ne0 (Fin.ext h)
    have h2ne0v : p2.1 ≠ 0 := fun h => h2ne0 (Fin.ext h)
    have h1ne6 : p1.1 ≠ 6 := fun h => (hAC_compl p1).mp h1A ((Fin.ext h : p1 = ⟨6, by omega⟩) ▸ h6C)
    have h2ne6 : p2.1 ≠ 6 := fun h => (hAC_compl p2).mp h2A ((Fin.ext h : p2 = ⟨6, by omega⟩) ▸ h6C)
    have hne_val : p1.1 ≠ p2.1 := fun h => hp12 (Fin.ext h)
    by_cases hlt : p1.1 < p2.1
    · refine ⟨p1, p2, h1A, h2A, by omega, hlt, by omega, ?_⟩
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl <;> assumption
      · have h0not : (⟨0, by omega⟩ : Fin 7) ∉ ({p1, p2} : Finset (Fin 7)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (h | h); exact h1ne0 h.symm; exact h2ne0 h.symm
        rw [Finset.card_insert_of_notMem h0not, Finset.card_pair hp12, hAc3]
    · refine ⟨p2, p1, h2A, h1A, by omega, by omega, by omega, ?_⟩
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl <;> assumption
      · have h0not : (⟨0, by omega⟩ : Fin 7) ∉ ({p2, p1} : Finset (Fin 7)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (h | h); exact h2ne0 h.symm; exact h1ne0 h.symm
        rw [Finset.card_insert_of_notMem h0not, Finset.card_pair hp12.symm, hAc3]
  obtain ⟨a₁, a₂, ha₁A, ha₂A, ha1_1, ha12, ha2_5, hAeq⟩ := hex_ord
  by_cases hxu_star : G.Adj xStar uStar
  · exact biu_k4_m8_lp_even_case1a hdisj hdegI hdegS_ge3 P hmax hxStarS huStarI hxStar_out huStar_out
      hS_part hI_part hA_def hC_def h0A h6C hAC_compl hAc3 hCc4 huStar_noA hxStar_noC hPj_nb
      ha₁A ha₂A ha1_1 ha12 ha2_5 hAeq hxu_star
  · exact biu_k4_m8_lp_even_case1b hdisj hdegI hdegS_ge3 hHall P hmax hxStarS huStarI hxStar_out huStar_out
      hS_part hI_part hP_N0 hA_def h0A hAC_compl hAc3 hCc4 huStar_noA hxStar_noC hPj_nb
      ha₁A ha₂A ha1_1 ha12 ha2_5 hAeq hxu_star

/-! #### Section 3b: Longest-Path Bipartite Dirac — Case 2 (`|P| = 2p + 1 ≤ 15`, ends in `S`) -/

omit [Fintype α] [DecidableEq α] in
private lemma biu_oddS_prepend {G : SimpleGraph α} {S I : Finset α} {p : ℕ}
    (hdisj : Disjoint S I) (P : OddSAltPath G S I p)
    {u : α} (huI : u ∈ I) (hu_out : ∀ i : Fin p, P.us i ≠ u)
    (hadj : G.Adj u (P.xs ⟨0, by omega⟩)) :
    ∃ L : List α, L.Nodup ∧ L.IsChain (BipAdj G S I) ∧ L.length = 2 * p + 2 := by
  let seq : Fin (2 * p + 2) → α := fun i =>
    if _ : i.1 = 0 then u
    else if _ : i.1 % 2 = 1 then P.xs ⟨(i.1 - 1) / 2, by omega⟩
    else P.us ⟨(i.1 - 1) / 2, by omega⟩
  refine biu_altPath_of_fn seq (fun i j hij => ?_) (fun i hi => ?_)
  · by_cases hi0 : i.1 = 0 <;> by_cases hj0 : j.1 = 0
    · exact Fin.ext (by omega)
    · simp only [seq, hi0, hj0, ↓reduceDIte] at hij
      by_cases hj1 : j.1 % 2 = 1
      · simp only [hj1, ↓reduceDIte] at hij
        exact (Finset.disjoint_left.mp hdisj (P.hxs _) (hij ▸ huI)).elim
      · simp only [hj1, ↓reduceDIte] at hij
        exact (hu_out _ hij.symm).elim
    · simp only [seq, hi0, hj0, ↓reduceDIte] at hij
      by_cases hi1 : i.1 % 2 = 1
      · simp only [hi1, ↓reduceDIte] at hij
        exact (Finset.disjoint_left.mp hdisj (P.hxs _) (hij.symm ▸ huI)).elim
      · simp only [hi1, ↓reduceDIte] at hij
        exact (hu_out _ hij).elim
    · simp only [seq, hi0, hj0, ↓reduceDIte] at hij
      by_cases hi1 : i.1 % 2 = 1 <;> by_cases hj1 : j.1 % 2 = 1
      · simp only [hi1, hj1, ↓reduceDIte] at hij
        have := congrArg Fin.val (P.hxs_inj hij); dsimp at this; exact Fin.ext (by omega)
      · simp only [hi1, hj1, ↓reduceDIte] at hij
        exact (Finset.disjoint_left.mp hdisj (P.hxs _) (hij ▸ P.hus _)).elim
      · simp only [hi1, hj1, ↓reduceDIte] at hij
        exact (Finset.disjoint_left.mp hdisj (P.hxs _) (hij.symm ▸ P.hus _)).elim
      · simp only [hi1, hj1, ↓reduceDIte] at hij
        have := congrArg Fin.val (P.hus_inj hij); dsimp at this; exact Fin.ext (by omega)
  · by_cases hi0 : i = 0
    · subst hi0
      simp only [seq, ↓reduceDIte, show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) % 2 = 1 by omega]
      exact biu_bipAdj_IS huI (P.hxs _) hadj
    · by_cases hi1 : i % 2 = 1
      · simp only [seq, hi0, hi1, show i + 1 ≠ 0 by omega, show (i + 1) % 2 ≠ 1 by omega, ↓reduceDIte]
        have hfin : (⟨(i + 1 - 1) / 2, by omega⟩ : Fin p) = ⟨(i - 1) / 2, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hfin]
        exact biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨(i - 1) / 2, by omega⟩)
      · simp only [seq, hi0, hi1, show i + 1 ≠ 0 by omega, show (i + 1) % 2 = 1 by omega, ↓reduceDIte]
        have hfin : (⟨(i + 1 - 1) / 2, by omega⟩ : Fin (p + 1)) = ⟨(i - 1) / 2 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hfin]
        exact biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf ⟨(i - 1) / 2, by omega⟩)

/-- Reversing an `OddSAltPath`. -/
private def biu_oddS_rev {G : SimpleGraph α} {S I : Finset α} {p : ℕ}
    (P : OddSAltPath G S I p) : OddSAltPath G S I p where
  xs i := P.xs ⟨p - i.1, by omega⟩
  us i := P.us ⟨p - 1 - i.1, by omega⟩
  hxs _ := P.hxs _
  hus _ := P.hus _
  hxs_inj i j h := by have := congrArg Fin.val (P.hxs_inj h); dsimp at this; exact Fin.ext (by omega)
  hus_inj i j h := by have := congrArg Fin.val (P.hus_inj h); dsimp at this; exact Fin.ext (by omega)
  hfg i := by
    have h1 : (⟨p - i.1, by omega⟩ : Fin (p + 1)) = ⟨(p - 1 - i.1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [h1]; exact (P.hgf ⟨p - 1 - i.1, by omega⟩).symm
  hgf i := by
    have h1 : (⟨p - (i.1 + 1), by omega⟩ : Fin (p + 1)) = ⟨p - 1 - i.1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [h1]; exact (P.hfg ⟨p - 1 - i.1, by omega⟩).symm

omit [Fintype α] [DecidableEq α] in
private lemma biu_oddS_append {G : SimpleGraph α} {S I : Finset α} {p : ℕ}
    (hdisj : Disjoint S I) (P : OddSAltPath G S I p)
    {u : α} (huI : u ∈ I) (hu_out : ∀ i : Fin p, P.us i ≠ u)
    (hadj : G.Adj (P.xs ⟨p, by omega⟩) u) :
    ∃ L : List α, L.Nodup ∧ L.IsChain (BipAdj G S I) ∧ L.length = 2 * p + 2 := by
  have hout : ∀ i : Fin p, (biu_oddS_rev P).us i ≠ u := fun i => hu_out _
  have h0 : (biu_oddS_rev P).xs ⟨0, by omega⟩ = P.xs ⟨p, by omega⟩ := congrArg P.xs (Fin.ext (by simp))
  exact biu_oddS_prepend hdisj (biu_oddS_rev P) huI hout (h0.symm ▸ hadj.symm)

/-- Prefix reversal of `OddSAltPath` at `r : Fin p` (`1 ≤ r`) via chord `P.xs 0 ~ P.us r`. -/
private def biu_oddS_prefix_rev {G : SimpleGraph α} {S I : Finset α} {p : ℕ}
    (P : OddSAltPath G S I p) (r : Fin p) (_hr : 1 ≤ r.1)
    (hadj : G.Adj (P.xs ⟨0, by omega⟩) (P.us r)) : OddSAltPath G S I p where
  xs i := if _ : i.1 ≤ r.1 then P.xs ⟨r.1 - i.1, by omega⟩ else P.xs i
  us i := if _ : i.1 < r.1 then P.us ⟨r.1 - 1 - i.1, by omega⟩ else P.us i
  hxs i := by split_ifs <;> exact P.hxs _
  hus i := by split_ifs <;> exact P.hus _
  hxs_inj i j h := by
    by_cases hi : i.1 ≤ r.1 <;> by_cases hj : j.1 ≤ r.1
    · simp only [hi, hj, ↓reduceDIte] at h
      have := congrArg Fin.val (P.hxs_inj h); dsimp at this; exact Fin.ext (by omega)
    · simp only [hi, hj, ↓reduceDIte] at h
      have := congrArg Fin.val (P.hxs_inj h); dsimp at this; omega
    · simp only [hi, hj, ↓reduceDIte] at h
      have := congrArg Fin.val (P.hxs_inj h); dsimp at this; omega
    · simp only [hi, hj, ↓reduceDIte] at h
      exact P.hxs_inj h
  hus_inj i j h := by
    by_cases hi : i.1 < r.1 <;> by_cases hj : j.1 < r.1
    · simp only [hi, hj, ↓reduceDIte] at h
      have := congrArg Fin.val (P.hus_inj h); dsimp at this; exact Fin.ext (by omega)
    · simp only [hi, hj, ↓reduceDIte] at h
      have := congrArg Fin.val (P.hus_inj h); dsimp at this; omega
    · simp only [hi, hj, ↓reduceDIte] at h
      have := congrArg Fin.val (P.hus_inj h); dsimp at this; omega
    · simp only [hi, hj, ↓reduceDIte] at h
      exact P.hus_inj h
  hfg i := by
    by_cases hilt : i.1 < r.1
    · simp only [hilt, show i.1 ≤ r.1 by omega, ↓reduceDIte]
      have h1 : (⟨r.1 - i.1, by omega⟩ : Fin (p + 1)) = ⟨(r.1 - 1 - i.1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [h1]; exact (P.hgf ⟨r.1 - 1 - i.1, by omega⟩).symm
    · by_cases hieq : i.1 = r.1
      · simp only [hilt, show i.1 ≤ r.1 by omega, ↓reduceDIte]
        have h1 : (⟨r.1 - i.1, by omega⟩ : Fin (p + 1)) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
        have h2 : i = r := Fin.ext hieq
        rw [h1, h2]; exact hadj
      · simp only [hilt, show ¬(i.1 ≤ r.1) by omega, ↓reduceDIte]
        exact P.hfg i
  hgf i := by
    by_cases hilt : i.1 < r.1
    · simp only [hilt, show i.1 + 1 ≤ r.1 by omega, ↓reduceDIte]
      have h1 : (⟨r.1 - (i.1 + 1), by omega⟩ : Fin (p + 1)) = ⟨r.1 - 1 - i.1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [h1]; exact (P.hfg ⟨r.1 - 1 - i.1, by omega⟩).symm
    · simp only [hilt, show ¬(i.1 + 1 ≤ r.1) by omega, ↓reduceDIte]
      exact P.hgf i

omit [Fintype α] in
/-- Maximal `OddSAltPath` dichotomy: `deg_I(xs 0) = 3`, `uStar` hits all of `S \ P` and exactly `Fin p \ B`. -/
private lemma biu_k4_m8_lp_oddS_split {G : SimpleGraph α} {S I : Finset α} {p : ℕ}
    (hdisj : Disjoint S I) (hSc : S.card = 8) (hIc : I.card = 8)
    (hdegI : open scoped Classical in ∀ u ∈ I, 4 ≤ (S.filter (G.Adj u)).card)
    (hdegS_ge3 : open scoped Classical in ∀ x ∈ S, 3 ≤ (I.filter (G.Adj x)).card)
    (hp7 : p ≤ 7) (Q : OddSAltPath G S I p)
    (hmax : ∀ L : List α, L.Nodup → L.IsChain (BipAdj G S I) → L.length ≤ 2 * p + 1) :
    open scoped Classical in
    (∀ u ∈ I, G.Adj (Q.xs ⟨0, by omega⟩) u → ∃ j : Fin p, Q.us j = u) ∧
    (I.filter (G.Adj (Q.xs ⟨0, by omega⟩))).card = 3 ∧
    3 ≤ p ∧
    ∀ u ∈ I, (∀ j : Fin p, Q.us j ≠ u) →
      (¬G.Adj u (Q.xs ⟨p, by omega⟩)) ∧
      (∀ x ∈ S, (∀ i : Fin (p + 1), Q.xs i ≠ x) → G.Adj u x) ∧
      (∀ j : Fin p, G.Adj u (Q.xs ⟨j.1, by omega⟩) ↔ ¬G.Adj (Q.xs ⟨0, by omega⟩) (Q.us j)) := by
  classical
  let Xim := Finset.univ.image Q.xs
  let Uim := Finset.univ.image Q.us
  have hXim_sub : Xim ⊆ S := fun x hx => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact Q.hxs i
  have hUim_sub : Uim ⊆ I := fun u hu => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu; exact Q.hus i
  have hXim_c : Xim.card = p + 1 := by rw [Finset.card_image_of_injective _ Q.hxs_inj, Finset.card_fin]
  have hUim_c : Uim.card = p := by rw [Finset.card_image_of_injective _ Q.hus_inj, Finset.card_fin]
  have hN0 : ∀ u ∈ I, G.Adj (Q.xs ⟨0, by omega⟩) u → ∃ j : Fin p, Q.us j = u := by
    intro u huI hadj
    by_contra hnot; push Not at hnot
    obtain ⟨L, hnd, hch, hlen⟩ := biu_oddS_prepend hdisj Q huI hnot hadj.symm
    have := hmax L hnd hch; omega
  let BQ : Finset (Fin p) := Finset.univ.filter (fun j => G.Adj (Q.xs ⟨0, by omega⟩) (Q.us j))
  have hBQ_card : BQ.card = (I.filter (G.Adj (Q.xs ⟨0, by omega⟩))).card := by
    refine Finset.card_bij (fun j _ => Q.us j)
      (fun j hj => Finset.mem_filter.mpr ⟨Q.hus j, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h => Q.hus_inj h)
      (fun u hu => by
        obtain ⟨j, rfl⟩ := hN0 u (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hu).2
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩, rfl⟩)
  have hBQ_ge3 : 3 ≤ BQ.card := by have := hdegS_ge3 _ (Q.hxs ⟨0, by omega⟩); omega
  have hp3 : 3 ≤ p := by
    have : BQ.card ≤ p := (Finset.card_le_univ _).trans (by simp)
    omega
  have hu_prop : ∀ u ∈ I, (∀ j : Fin p, Q.us j ≠ u) →
      BQ.card = 3 ∧
      (¬G.Adj u (Q.xs ⟨p, by omega⟩)) ∧
      (∀ x ∈ S, (∀ i : Fin (p + 1), Q.xs i ≠ x) → G.Adj u x) ∧
      (∀ j : Fin p, G.Adj u (Q.xs ⟨j.1, by omega⟩) ↔ ¬G.Adj (Q.xs ⟨0, by omega⟩) (Q.us j)) := by
    intro u huI hu_out
    have hno_end : ¬G.Adj u (Q.xs ⟨p, by omega⟩) := by
      intro hadj
      obtain ⟨L, hnd, hch, hlen⟩ := biu_oddS_append hdisj Q huI hu_out hadj.symm
      have := hmax L hnd hch; omega
    have hno_cross : ∀ j : Fin p, ¬(G.Adj (Q.xs ⟨0, by omega⟩) (Q.us j) ∧ G.Adj u (Q.xs ⟨j.1, by omega⟩)) := by
      intro j ⟨h1, h2⟩
      by_cases hj0 : j.1 = 0
      · have hj_eq : (⟨j.1, by omega⟩ : Fin (p + 1)) = ⟨0, by omega⟩ := Fin.ext hj0
        obtain ⟨L, hnd, hch, hlen⟩ := biu_oddS_prepend hdisj Q huI hu_out (hj_eq ▸ h2)
        have := hmax L hnd hch; omega
      · let Qj := biu_oddS_prefix_rev Q j (by omega) h1
        have hQj0 : Qj.xs ⟨0, by omega⟩ = Q.xs ⟨j.1, by omega⟩ := by
          simp only [Qj, biu_oddS_prefix_rev, Nat.zero_le, ↓reduceDIte, Nat.sub_zero]
        have hQj_out : ∀ r, Qj.us r ≠ u := fun r => by
          dsimp [Qj, biu_oddS_prefix_rev]; split_ifs <;> exact hu_out _
        obtain ⟨L, hnd, hch, hlen⟩ := biu_oddS_prepend hdisj Qj huI hQj_out (hQj0.symm ▸ h2)
        have := hmax L hnd hch; omega
    let AQ : Finset (Fin p) := Finset.univ.filter (fun j => G.Adj u (Q.xs ⟨j.1, by omega⟩))
    have hdisjBA : Disjoint BQ AQ := Finset.disjoint_left.mpr (fun j h1 h2 =>
      hno_cross j ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩)
    have hNu_sub : S.filter (G.Adj u) ⊆ (S \ Xim) ∪ AQ.image (fun j : Fin p => Q.xs ⟨j.1, by omega⟩) := by
      intro x hx
      have hxS := (Finset.mem_filter.mp hx).1
      have hux := (Finset.mem_filter.mp hx).2
      by_cases hxX : x ∈ Xim
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxX
        have hip : i.1 < p := by
          by_contra hge
          have hi_eq : i = ⟨p, by omega⟩ := Fin.ext (by dsimp; omega)
          exact hno_end (hi_eq ▸ hux)
        exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨⟨i.1, hip⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hux⟩, rfl⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxS, hxX⟩)
    have hSX_c : (S \ Xim).card = 7 - p := by rw [Finset.card_sdiff_of_subset hXim_sub, hSc, hXim_c]; omega
    have hdisj_rhs : Disjoint (S \ Xim) (AQ.image (fun j : Fin p => Q.xs ⟨j.1, by omega⟩)) :=
      Finset.disjoint_left.mpr (fun x h1 h2 => by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h2
        exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_image.mpr ⟨⟨j.1, by omega⟩, Finset.mem_univ _, rfl⟩))
    have hAQ_im_c : (AQ.image (fun j : Fin p => Q.xs ⟨j.1, by omega⟩)).card = AQ.card :=
      Finset.card_image_of_injective _ (fun a b h => by
        have := congrArg Fin.val (Q.hxs_inj h); dsimp at this; exact Fin.ext this)
    have hrhs_c : ((S \ Xim) ∪ AQ.image (fun j : Fin p => Q.xs ⟨j.1, by omega⟩)).card = (7 - p) + AQ.card := by
      rw [Finset.card_union_of_disjoint hdisj_rhs, hSX_c, hAQ_im_c]
    have hdeg4 := hdegI u huI
    have hle_rhs : 4 ≤ (7 - p) + AQ.card := hdeg4.trans ((Finset.card_le_card hNu_sub).trans (by omega))
    have hBA_le : BQ.card + AQ.card ≤ p := by
      rw [← Finset.card_union_of_disjoint hdisjBA]
      exact (Finset.card_le_univ _).trans (by simp)
    have hBQ3 : BQ.card = 3 := by omega
    have hAQ_c : AQ.card = p - 3 := by omega
    have hNu_eq : S.filter (G.Adj u) = (S \ Xim) ∪ AQ.image (fun j : Fin p => Q.xs ⟨j.1, by omega⟩) :=
      Finset.eq_of_subset_of_card_le hNu_sub (by omega)
    have hBA_univ : BQ ∪ AQ = Finset.univ := Finset.eq_univ_of_card _ (by
      rw [Finset.card_union_of_disjoint hdisjBA, Fintype.card_fin]; omega)
    refine ⟨hBQ3, hno_end, fun x hxS hx_out => ?_, fun j => ⟨fun hA hB => hno_cross j ⟨hB, hA⟩, fun hNB => ?_⟩⟩
    · have hx_mem : x ∈ S \ Xim := Finset.mem_sdiff.mpr ⟨hxS, fun h => by
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h; exact hx_out i hi⟩
      exact (Finset.mem_filter.mp (hNu_eq.symm ▸ Finset.mem_union_left _ hx_mem)).2
    · have hj_mem : j ∈ BQ ∪ AQ := hBA_univ.symm ▸ Finset.mem_univ j
      rcases Finset.mem_union.mp hj_mem with hjB | hjA
      · exact (hNB (Finset.mem_filter.mp hjB).2).elim
      · exact (Finset.mem_filter.mp hjA).2
  have hIU_pos : 0 < (I \ Uim).card := by rw [Finset.card_sdiff_of_subset hUim_sub, hIc, hUim_c]; omega
  obtain ⟨u0, hu0⟩ := Finset.card_pos.mp hIU_pos
  have hu0_out : ∀ j : Fin p, Q.us j ≠ u0 := fun j h =>
    (Finset.mem_sdiff.mp hu0).2 (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h⟩)
  have hBQ3 := (hu_prop u0 (Finset.mem_sdiff.mp hu0).1 hu0_out).1
  exact ⟨hN0, by omega, hp3, fun u huI hu_out => (hu_prop u huI hu_out).2⟩

omit [Fintype α] [DecidableEq α] in
/-- For `OddSAltPath` (`p ≤ 6`), an outside adjacent pair `(xStar, uStar)` forbids `xStar` from hitting
`us 0`, `us (p-1)`, `us k` (if `uStar ~ xs k`), and `us k` (if `uStar ~ xs (k+1)`). -/
private lemma biu_oddS_xStar_forbid {G : SimpleGraph α} {S I : Finset α} {p : ℕ}
    (hdisj : Disjoint S I) (hp3 : 3 ≤ p) (P : OddSAltPath G S I p)
    (hmax : ∀ L : List α, L.Nodup → L.IsChain (BipAdj G S I) → L.length ≤ 2 * p + 1)
    {xStar uStar : α} (hxStarS : xStar ∈ S) (huStarI : uStar ∈ I)
    (hxStar_out : ∀ i : Fin (p + 1), P.xs i ≠ xStar) (huStar_out : ∀ i : Fin p, P.us i ≠ uStar)
    (hxu : G.Adj xStar uStar) :
    (¬G.Adj xStar (P.us ⟨0, by omega⟩)) ∧
    (¬G.Adj xStar (P.us ⟨p - 1, by omega⟩)) ∧
    (∀ k : Fin p, G.Adj uStar (P.xs ⟨k.1, by omega⟩) → ¬G.Adj xStar (P.us k)) ∧
    (∀ k : Fin p, G.Adj uStar (P.xs ⟨k.1 + 1, by omega⟩) → ¬G.Adj xStar (P.us k)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hadj
    let seq : Fin (2 * p + 2) → α := fun i =>
      if _ : i.1 = 0 then uStar
      else if _ : i.1 = 1 then xStar
      else if _ : i.1 % 2 = 0 then P.us ⟨(i.1 - 2) / 2, by omega⟩
      else P.xs ⟨(i.1 - 2) / 2 + 1, by omega⟩
    suffices ∃ L : List α, L.Nodup ∧ L.IsChain (BipAdj G S I) ∧ L.length = 2 * p + 2 by
      obtain ⟨L, hnd, hch, hlen⟩ := this; have := hmax L hnd hch; omega
    refine biu_altPath_of_fn (G := G) (S := S) (I := I) seq (fun i j hij => ?_) (fun i hi => ?_)
    · by_cases hi0 : i.1 = 0 <;> by_cases hj0 : j.1 = 0
      · exact Fin.ext (by omega)
      · simp only [seq, hi0, hj0, ↓reduceDIte] at hij
        by_cases hj1 : j.1 = 1
        · simp only [hj1, ↓reduceDIte] at hij
          exact (Finset.disjoint_left.mp hdisj hxStarS (hij ▸ huStarI)).elim
        · simp only [hj1, ↓reduceDIte] at hij
          by_cases hje : j.1 % 2 = 0
          · simp only [hje, ↓reduceDIte] at hij; exact (huStar_out _ hij.symm).elim
          · simp only [hje, ↓reduceDIte] at hij; exact (Finset.disjoint_left.mp hdisj (P.hxs _) (hij ▸ huStarI)).elim
      · simp only [seq, hi0, hj0, ↓reduceDIte] at hij
        by_cases hi1 : i.1 = 1
        · simp only [hi1, ↓reduceDIte] at hij
          exact (Finset.disjoint_left.mp hdisj hxStarS (hij.symm ▸ huStarI)).elim
        · simp only [hi1, ↓reduceDIte] at hij
          by_cases hie : i.1 % 2 = 0
          · simp only [hie, ↓reduceDIte] at hij; exact (huStar_out _ hij).elim
          · simp only [hie, ↓reduceDIte] at hij; exact (Finset.disjoint_left.mp hdisj (P.hxs _) (hij.symm ▸ huStarI)).elim
      · simp only [seq, hi0, hj0, ↓reduceDIte] at hij
        by_cases hi1 : i.1 = 1 <;> by_cases hj1 : j.1 = 1
        · exact Fin.ext (by omega)
        · simp only [hi1, hj1, ↓reduceDIte] at hij
          by_cases hje : j.1 % 2 = 0
          · simp only [hje, ↓reduceDIte] at hij; exact (Finset.disjoint_left.mp hdisj hxStarS (hij.symm ▸ P.hus _)).elim
          · simp only [hje, ↓reduceDIte] at hij; exact (hxStar_out _ hij.symm).elim
        · simp only [hi1, hj1, ↓reduceDIte] at hij
          by_cases hie : i.1 % 2 = 0
          · simp only [hie, ↓reduceDIte] at hij; exact (Finset.disjoint_left.mp hdisj hxStarS (hij ▸ P.hus _)).elim
          · simp only [hie, ↓reduceDIte] at hij; exact (hxStar_out _ hij).elim
        · simp only [hi1, hj1, ↓reduceDIte] at hij
          by_cases hie : i.1 % 2 = 0 <;> by_cases hje : j.1 % 2 = 0
          · simp only [hie, hje, ↓reduceDIte] at hij
            have := congrArg Fin.val (P.hus_inj hij); dsimp at this; exact Fin.ext (by omega)
          · simp only [hie, hje, ↓reduceDIte] at hij
            exact (Finset.disjoint_left.mp hdisj (P.hxs _) (hij.symm ▸ P.hus _)).elim
          · simp only [hie, hje, ↓reduceDIte] at hij
            exact (Finset.disjoint_left.mp hdisj (P.hxs _) (hij ▸ P.hus _)).elim
          · simp only [hie, hje, ↓reduceDIte] at hij
            have := congrArg Fin.val (P.hxs_inj hij); dsimp at this; exact Fin.ext (by omega)
    · by_cases hi0 : i = 0
      · subst hi0; simp only [seq, ↓reduceDIte, show (1 : ℕ) ≠ 0 by omega]
        exact biu_bipAdj_IS huStarI hxStarS hxu.symm
      · by_cases hi1 : i = 1
        · subst hi1
          simp only [seq, show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega,
            show (2 : ℕ) ≠ 1 by omega, show (2 : ℕ) % 2 = 0 by omega, ↓reduceDIte]
          exact biu_bipAdj_SI hxStarS (P.hus _) hadj
        · by_cases hie : i % 2 = 0
          · simp only [seq, hi0, hi1, hie, show i + 1 ≠ 0 by omega, show i + 1 ≠ 1 by omega,
              show (i + 1) % 2 ≠ 0 by omega, ↓reduceDIte]
            have hfin : (⟨(i + 1 - 2) / 2 + 1, by omega⟩ : Fin (p + 1)) = ⟨(i - 2) / 2 + 1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hfin]; exact biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf ⟨(i - 2) / 2, by omega⟩)
          · simp only [seq, hi0, hi1, hie, show i + 1 ≠ 0 by omega, show i + 1 ≠ 1 by omega,
              show (i + 1) % 2 = 0 by omega, ↓reduceDIte]
            have hfin : (⟨(i - 2) / 2 + 1, by omega⟩ : Fin (p + 1)) = ⟨(i + 1 - 2) / 2, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hfin]; exact biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨(i + 1 - 2) / 2, by omega⟩)
  · intro hadj
    let Q := biu_oddS_rev P
    have hq0 : Q.us ⟨0, by omega⟩ = P.us ⟨p - 1, by omega⟩ := congrArg P.us (Fin.ext (by simp))
    let seq : Fin (2 * p + 2) → α := fun i =>
      if _ : i.1 = 0 then uStar
      else if _ : i.1 = 1 then xStar
      else if _ : i.1 % 2 = 0 then Q.us ⟨(i.1 - 2) / 2, by omega⟩
      else Q.xs ⟨(i.1 - 2) / 2 + 1, by omega⟩
    have hqx : ∀ i, Q.xs i ≠ xStar := fun _ => hxStar_out _
    have hqu : ∀ i, Q.us i ≠ uStar := fun _ => huStar_out _
    suffices ∃ L : List α, L.Nodup ∧ L.IsChain (BipAdj G S I) ∧ L.length = 2 * p + 2 by
      obtain ⟨L, hnd, hch, hlen⟩ := this; have := hmax L hnd hch; omega
    refine biu_altPath_of_fn (G := G) (S := S) (I := I) seq (fun i j hij => ?_) (fun i hi => ?_)
    · by_cases hi0 : i.1 = 0 <;> by_cases hj0 : j.1 = 0
      · exact Fin.ext (by omega)
      · simp only [seq, hi0, hj0, ↓reduceDIte] at hij
        by_cases hj1 : j.1 = 1
        · simp only [hj1, ↓reduceDIte] at hij
          exact (Finset.disjoint_left.mp hdisj hxStarS (hij ▸ huStarI)).elim
        · simp only [hj1, ↓reduceDIte] at hij
          by_cases hje : j.1 % 2 = 0
          · simp only [hje, ↓reduceDIte] at hij; exact (hqu _ hij.symm).elim
          · simp only [hje, ↓reduceDIte] at hij; exact (Finset.disjoint_left.mp hdisj (Q.hxs _) (hij ▸ huStarI)).elim
      · simp only [seq, hi0, hj0, ↓reduceDIte] at hij
        by_cases hi1 : i.1 = 1
        · simp only [hi1, ↓reduceDIte] at hij
          exact (Finset.disjoint_left.mp hdisj hxStarS (hij.symm ▸ huStarI)).elim
        · simp only [hi1, ↓reduceDIte] at hij
          by_cases hie : i.1 % 2 = 0
          · simp only [hie, ↓reduceDIte] at hij; exact (hqu _ hij).elim
          · simp only [hie, ↓reduceDIte] at hij; exact (Finset.disjoint_left.mp hdisj (Q.hxs _) (hij.symm ▸ huStarI)).elim
      · simp only [seq, hi0, hj0, ↓reduceDIte] at hij
        by_cases hi1 : i.1 = 1 <;> by_cases hj1 : j.1 = 1
        · exact Fin.ext (by omega)
        · simp only [hi1, hj1, ↓reduceDIte] at hij
          by_cases hje : j.1 % 2 = 0
          · simp only [hje, ↓reduceDIte] at hij; exact (Finset.disjoint_left.mp hdisj hxStarS (hij.symm ▸ Q.hus _)).elim
          · simp only [hje, ↓reduceDIte] at hij; exact (hqx _ hij.symm).elim
        · simp only [hi1, hj1, ↓reduceDIte] at hij
          by_cases hie : i.1 % 2 = 0
          · simp only [hie, ↓reduceDIte] at hij; exact (Finset.disjoint_left.mp hdisj hxStarS (hij ▸ Q.hus _)).elim
          · simp only [hie, ↓reduceDIte] at hij; exact (hqx _ hij).elim
        · simp only [hi1, hj1, ↓reduceDIte] at hij
          by_cases hie : i.1 % 2 = 0 <;> by_cases hje : j.1 % 2 = 0
          · simp only [hie, hje, ↓reduceDIte] at hij
            have := congrArg Fin.val (Q.hus_inj hij); dsimp at this; exact Fin.ext (by omega)
          · simp only [hie, hje, ↓reduceDIte] at hij
            exact (Finset.disjoint_left.mp hdisj (Q.hxs _) (hij.symm ▸ Q.hus _)).elim
          · simp only [hie, hje, ↓reduceDIte] at hij
            exact (Finset.disjoint_left.mp hdisj (Q.hxs _) (hij ▸ Q.hus _)).elim
          · simp only [hie, hje, ↓reduceDIte] at hij
            have := congrArg Fin.val (Q.hxs_inj hij); dsimp at this; exact Fin.ext (by omega)
    · by_cases hi0 : i = 0
      · subst hi0; simp only [seq, ↓reduceDIte, show (1 : ℕ) ≠ 0 by omega]
        exact biu_bipAdj_IS huStarI hxStarS hxu.symm
      · by_cases hi1 : i = 1
        · subst hi1
          simp only [seq, show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega,
            show (2 : ℕ) ≠ 1 by omega, show (2 : ℕ) % 2 = 0 by omega, ↓reduceDIte]
          exact biu_bipAdj_SI hxStarS (Q.hus _) (hq0.symm ▸ hadj)
        · by_cases hie : i % 2 = 0
          · simp only [seq, hi0, hi1, hie, show i + 1 ≠ 0 by omega, show i + 1 ≠ 1 by omega,
              show (i + 1) % 2 ≠ 0 by omega, ↓reduceDIte]
            have hfin : (⟨(i + 1 - 2) / 2 + 1, by omega⟩ : Fin (p + 1)) = ⟨(i - 2) / 2 + 1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hfin]; exact biu_bipAdj_IS (Q.hus _) (Q.hxs _) (Q.hgf ⟨(i - 2) / 2, by omega⟩)
          · simp only [seq, hi0, hi1, hie, show i + 1 ≠ 0 by omega, show i + 1 ≠ 1 by omega,
              show (i + 1) % 2 = 0 by omega, ↓reduceDIte]
            have hfin : (⟨(i - 2) / 2 + 1, by omega⟩ : Fin (p + 1)) = ⟨(i + 1 - 2) / 2, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [hfin]; exact biu_bipAdj_SI (Q.hxs _) (Q.hus _) (Q.hfg ⟨(i + 1 - 2) / 2, by omega⟩)
  · intro k huk hxk
    -- Insert `[uStar, xStar]` between `xs k` and `us k` (gives length `2 * p + 3`)
    let seq : Fin (2 * p + 3) → α := fun i =>
      if _ : i.1 ≤ 2 * k.1 then
        if _ : i.1 % 2 = 0 then P.xs ⟨i.1 / 2, by omega⟩ else P.us ⟨i.1 / 2, by omega⟩
      else if _ : i.1 = 2 * k.1 + 1 then uStar
      else if _ : i.1 = 2 * k.1 + 2 then xStar
      else if _ : i.1 % 2 = 1 then P.us ⟨(i.1 - 3) / 2, by omega⟩
      else P.xs ⟨(i.1 - 2) / 2, by omega⟩
    suffices ∃ L : List α, L.Nodup ∧ L.IsChain (BipAdj G S I) ∧ L.length = 2 * p + 3 by
      obtain ⟨L, hnd, hch, hlen⟩ := this; have := hmax L hnd hch; omega
    refine biu_altPath_of_fn (G := G) (S := S) (I := I) seq (fun i j hij => ?_) (fun i hi => ?_)
    · by_cases hi1 : i.1 ≤ 2 * k.1 <;> by_cases hj1 : j.1 ≤ 2 * k.1
      · simp only [seq, hi1, hj1, ↓reduceDIte] at hij
        by_cases hie : i.1 % 2 = 0 <;> by_cases hje : j.1 % 2 = 0
        · simp only [hie, hje, ↓reduceDIte] at hij
          have := congrArg Fin.val (P.hxs_inj hij); dsimp at this; exact Fin.ext (by omega)
        · simp only [hie, hje, ↓reduceDIte] at hij
          exact (Finset.disjoint_left.mp hdisj (P.hxs _) (hij ▸ P.hus _)).elim
        · simp only [hie, hje, ↓reduceDIte] at hij
          exact (Finset.disjoint_left.mp hdisj (P.hxs _) (hij.symm ▸ P.hus _)).elim
        · simp only [hie, hje, ↓reduceDIte] at hij
          have := congrArg Fin.val (P.hus_inj hij); dsimp at this; exact Fin.ext (by omega)
      · simp only [seq, hi1, hj1, ↓reduceDIte] at hij
        by_cases hie : i.1 % 2 = 0 <;> simp only [hie, ↓reduceDIte] at hij
        · by_cases hj2 : j.1 = 2 * k.1 + 1
          · simp only [hj2, ↓reduceDIte] at hij; exact (Finset.disjoint_left.mp hdisj (P.hxs _) (hij ▸ huStarI)).elim
          · by_cases hj3 : j.1 = 2 * k.1 + 2
            · simp only [hj2, ↓reduceDIte] at hij; simp only [hj3, ↓reduceDIte] at hij; exact (hxStar_out _ hij).elim
            · simp only [hj2, hj3, ↓reduceDIte] at hij
              by_cases hjo : j.1 % 2 = 1
              · simp only [hjo, ↓reduceDIte] at hij; exact (Finset.disjoint_left.mp hdisj (P.hxs _) (hij ▸ P.hus _)).elim
              · simp only [hjo, ↓reduceDIte] at hij
                have := congrArg Fin.val (P.hxs_inj hij); dsimp at this; omega
        · by_cases hj2 : j.1 = 2 * k.1 + 1
          · simp only [hj2, ↓reduceDIte] at hij; exact (huStar_out _ hij).elim
          · by_cases hj3 : j.1 = 2 * k.1 + 2
            · simp only [hj2, ↓reduceDIte] at hij; simp only [hj3, ↓reduceDIte] at hij; exact (Finset.disjoint_left.mp hdisj hxStarS (hij.symm ▸ P.hus _)).elim
            · simp only [hj2, hj3, ↓reduceDIte] at hij
              by_cases hjo : j.1 % 2 = 1
              · simp only [hjo, ↓reduceDIte] at hij
                have := congrArg Fin.val (P.hus_inj hij); dsimp at this; omega
              · simp only [hjo, ↓reduceDIte] at hij; exact (Finset.disjoint_left.mp hdisj (P.hxs _) (hij.symm ▸ P.hus _)).elim
      · simp only [seq, hi1, hj1, ↓reduceDIte] at hij
        by_cases hje : j.1 % 2 = 0 <;> simp only [hje, ↓reduceDIte] at hij
        · by_cases hi2 : i.1 = 2 * k.1 + 1
          · simp only [hi2, ↓reduceDIte] at hij; exact (Finset.disjoint_left.mp hdisj (P.hxs _) (hij.symm ▸ huStarI)).elim
          · by_cases hi3 : i.1 = 2 * k.1 + 2
            · simp only [hi2, ↓reduceDIte] at hij; simp only [hi3, ↓reduceDIte] at hij; exact (hxStar_out _ hij.symm).elim
            · simp only [hi2, hi3, ↓reduceDIte] at hij
              by_cases hio : i.1 % 2 = 1
              · simp only [hio, ↓reduceDIte] at hij; exact (Finset.disjoint_left.mp hdisj (P.hxs _) (hij.symm ▸ P.hus _)).elim
              · simp only [hio, ↓reduceDIte] at hij
                have := congrArg Fin.val (P.hxs_inj hij); dsimp at this; omega
        · by_cases hi2 : i.1 = 2 * k.1 + 1
          · simp only [hi2, ↓reduceDIte] at hij; exact (huStar_out _ hij.symm).elim
          · by_cases hi3 : i.1 = 2 * k.1 + 2
            · simp only [hi2, ↓reduceDIte] at hij; simp only [hi3, ↓reduceDIte] at hij; exact (Finset.disjoint_left.mp hdisj hxStarS (hij ▸ P.hus _)).elim
            · simp only [hi2, hi3, ↓reduceDIte] at hij
              by_cases hio : i.1 % 2 = 1
              · simp only [hio, ↓reduceDIte] at hij
                have := congrArg Fin.val (P.hus_inj hij); dsimp at this; omega
              · simp only [hio, ↓reduceDIte] at hij; exact (Finset.disjoint_left.mp hdisj (P.hxs _) (hij ▸ P.hus _)).elim
      · simp only [seq, hi1, hj1, ↓reduceDIte] at hij
        by_cases hi2 : i.1 = 2 * k.1 + 1 <;> by_cases hj2 : j.1 = 2 * k.1 + 1
        · exact Fin.ext (by omega)
        · simp only [hi2, hj2, ↓reduceDIte] at hij
          by_cases hj3 : j.1 = 2 * k.1 + 2
          · simp only [hj3, ↓reduceDIte] at hij; exact (Finset.disjoint_left.mp hdisj hxStarS (hij ▸ huStarI)).elim
          · simp only [hj3, ↓reduceDIte] at hij
            by_cases hjo : j.1 % 2 = 1
            · simp only [hjo, ↓reduceDIte] at hij; exact (huStar_out _ hij.symm).elim
            · simp only [hjo, ↓reduceDIte] at hij; exact (Finset.disjoint_left.mp hdisj (P.hxs _) (hij ▸ huStarI)).elim
        · simp only [hi2, hj2, ↓reduceDIte] at hij
          by_cases hi3 : i.1 = 2 * k.1 + 2
          · simp only [hi3, ↓reduceDIte] at hij; exact (Finset.disjoint_left.mp hdisj hxStarS (hij.symm ▸ huStarI)).elim
          · simp only [hi3, ↓reduceDIte] at hij
            by_cases hio : i.1 % 2 = 1
            · simp only [hio, ↓reduceDIte] at hij; exact (huStar_out _ hij).elim
            · simp only [hio, ↓reduceDIte] at hij; exact (Finset.disjoint_left.mp hdisj (P.hxs _) (hij.symm ▸ huStarI)).elim
        · simp only [hi2, hj2, ↓reduceDIte] at hij
          by_cases hi3 : i.1 = 2 * k.1 + 2 <;> by_cases hj3 : j.1 = 2 * k.1 + 2
          · exact Fin.ext (by omega)
          · simp only [hi3, hj3, ↓reduceDIte] at hij
            by_cases hjo : j.1 % 2 = 1
            · simp only [hjo, ↓reduceDIte] at hij; exact (Finset.disjoint_left.mp hdisj hxStarS (hij.symm ▸ P.hus _)).elim
            · simp only [hjo, ↓reduceDIte] at hij; exact (hxStar_out _ hij.symm).elim
          · simp only [hi3, hj3, ↓reduceDIte] at hij
            by_cases hio : i.1 % 2 = 1
            · simp only [hio, ↓reduceDIte] at hij; exact (Finset.disjoint_left.mp hdisj hxStarS (hij ▸ P.hus _)).elim
            · simp only [hio, ↓reduceDIte] at hij; exact (hxStar_out _ hij).elim
          · simp only [hi3, hj3, ↓reduceDIte] at hij
            by_cases hio : i.1 % 2 = 1 <;> by_cases hjo : j.1 % 2 = 1
            · simp only [hio, hjo, ↓reduceDIte] at hij
              have := congrArg Fin.val (P.hus_inj hij); dsimp at this; exact Fin.ext (by omega)
            · simp only [hio, hjo, ↓reduceDIte] at hij
              exact (Finset.disjoint_left.mp hdisj (P.hxs _) (hij.symm ▸ P.hus _)).elim
            · simp only [hio, hjo, ↓reduceDIte] at hij
              exact (Finset.disjoint_left.mp hdisj (P.hxs _) (hij ▸ P.hus _)).elim
            · simp only [hio, hjo, ↓reduceDIte] at hij
              have := congrArg Fin.val (P.hxs_inj hij); dsimp at this; exact Fin.ext (by omega)
    · by_cases hilt : i < 2 * k.1
      · simp only [seq, show i ≤ 2 * k.1 by omega, show i + 1 ≤ 2 * k.1 by omega, ↓reduceDIte]
        by_cases hie : i % 2 = 0
        · simp only [hie, show (i + 1) % 2 ≠ 0 by omega, ↓reduceDIte]
          have hfin : (⟨(i + 1) / 2, by omega⟩ : Fin p) = ⟨i / 2, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hfin]; exact biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨i / 2, by omega⟩)
        · simp only [hie, show (i + 1) % 2 = 0 by omega, ↓reduceDIte]
          have hfin : (⟨(i + 1) / 2, by omega⟩ : Fin (p + 1)) = ⟨i / 2 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hfin]; exact biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf ⟨i / 2, by omega⟩)
      · by_cases hi_eq : i = 2 * k.1
        · subst hi_eq
          simp only [seq, le_refl, show (2 * k.1) % 2 = 0 by omega,
            show ¬(2 * k.1 + 1 ≤ 2 * k.1) by omega, ↓reduceDIte]
          have hfin : (⟨(2 * k.1) / 2, by omega⟩ : Fin (p + 1)) = ⟨k.1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hfin]; exact biu_bipAdj_SI (P.hxs _) huStarI huk.symm
        · by_cases hi_1 : i = 2 * k.1 + 1
          · subst hi_1
            simp only [seq, show ¬(2 * k.1 + 1 ≤ 2 * k.1) by omega,
              show ¬(2 * k.1 + 1 + 1 ≤ 2 * k.1) by omega,
              show 2 * k.1 + 1 + 1 ≠ 2 * k.1 + 1 by omega,
              show 2 * k.1 + 1 + 1 = 2 * k.1 + 2 by omega, ↓reduceDIte]
            exact biu_bipAdj_IS huStarI hxStarS hxu.symm
          · by_cases hi_2 : i = 2 * k.1 + 2
            · subst hi_2
              simp only [seq, show ¬(2 * k.1 + 2 ≤ 2 * k.1) by omega,
                show 2 * k.1 + 2 ≠ 2 * k.1 + 1 by omega,
                show ¬(2 * k.1 + 2 + 1 ≤ 2 * k.1) by omega,
                show 2 * k.1 + 2 + 1 ≠ 2 * k.1 + 1 by omega,
                show 2 * k.1 + 2 + 1 ≠ 2 * k.1 + 2 by omega,
                show (2 * k.1 + 2 + 1) % 2 = 1 by omega, ↓reduceDIte]
              have hfin : (⟨(2 * k.1 + 2 + 1 - 3) / 2, by omega⟩ : Fin p) = k := Fin.ext (by dsimp; omega)
              rw [hfin]; exact biu_bipAdj_SI hxStarS (P.hus _) hxk
            · simp only [seq, show ¬(i ≤ 2 * k.1) by omega, show i ≠ 2 * k.1 + 1 by omega,
                show i ≠ 2 * k.1 + 2 by omega, show ¬(i + 1 ≤ 2 * k.1) by omega,
                show i + 1 ≠ 2 * k.1 + 1 by omega, show i + 1 ≠ 2 * k.1 + 2 by omega, ↓reduceDIte]
              by_cases hio : i % 2 = 1
              · simp only [hio, show (i + 1) % 2 ≠ 1 by omega, ↓reduceDIte]
                have hfin : (⟨(i + 1 - 2) / 2, by omega⟩ : Fin (p + 1)) = ⟨(i - 3) / 2 + 1, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [hfin]; exact biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf ⟨(i - 3) / 2, by omega⟩)
              · simp only [hio, show (i + 1) % 2 = 1 by omega, ↓reduceDIte]
                have hfin : (⟨(i - 2) / 2, by omega⟩ : Fin (p + 1)) = ⟨(i + 1 - 3) / 2, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [hfin]; exact biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨(i + 1 - 3) / 2, by omega⟩)
  · intro k huk hxk
    -- Insert `[xStar, uStar]` between `us k` and `xs (k + 1)` (gives length `2 * p + 3`)
    let seq : Fin (2 * p + 3) → α := fun i =>
      if _ : i.1 ≤ 2 * k.1 + 1 then
        if _ : i.1 % 2 = 0 then P.xs ⟨i.1 / 2, by omega⟩ else P.us ⟨i.1 / 2, by omega⟩
      else if _ : i.1 = 2 * k.1 + 2 then xStar
      else if _ : i.1 = 2 * k.1 + 3 then uStar
      else if _ : i.1 % 2 = 0 then P.xs ⟨(i.1 - 2) / 2, by omega⟩
      else P.us ⟨(i.1 - 3) / 2, by omega⟩
    suffices ∃ L : List α, L.Nodup ∧ L.IsChain (BipAdj G S I) ∧ L.length = 2 * p + 3 by
      obtain ⟨L, hnd, hch, hlen⟩ := this; have := hmax L hnd hch; omega
    refine biu_altPath_of_fn (G := G) (S := S) (I := I) seq (fun i j hij => ?_) (fun i hi => ?_)
    · by_cases hi1 : i.1 ≤ 2 * k.1 + 1 <;> by_cases hj1 : j.1 ≤ 2 * k.1 + 1
      · simp only [seq, hi1, hj1, ↓reduceDIte] at hij
        by_cases hie : i.1 % 2 = 0 <;> by_cases hje : j.1 % 2 = 0
        · simp only [hie, hje, ↓reduceDIte] at hij
          have := congrArg Fin.val (P.hxs_inj hij); dsimp at this; exact Fin.ext (by omega)
        · simp only [hie, hje, ↓reduceDIte] at hij
          exact (Finset.disjoint_left.mp hdisj (P.hxs _) (hij ▸ P.hus _)).elim
        · simp only [hie, hje, ↓reduceDIte] at hij
          exact (Finset.disjoint_left.mp hdisj (P.hxs _) (hij.symm ▸ P.hus _)).elim
        · simp only [hie, hje, ↓reduceDIte] at hij
          have := congrArg Fin.val (P.hus_inj hij); dsimp at this; exact Fin.ext (by omega)
      · simp only [seq, hi1, hj1, ↓reduceDIte] at hij
        by_cases hie : i.1 % 2 = 0 <;> simp only [hie, ↓reduceDIte] at hij
        · by_cases hj2 : j.1 = 2 * k.1 + 2
          · simp only [hj2, ↓reduceDIte] at hij; exact (hxStar_out _ hij).elim
          · by_cases hj3 : j.1 = 2 * k.1 + 3
            · simp only [hj2, ↓reduceDIte] at hij; simp only [hj3, ↓reduceDIte] at hij; exact (Finset.disjoint_left.mp hdisj (P.hxs _) (hij ▸ huStarI)).elim
            · simp only [hj2, hj3, ↓reduceDIte] at hij
              by_cases hje : j.1 % 2 = 0
              · simp only [hje, ↓reduceDIte] at hij
                have := congrArg Fin.val (P.hxs_inj hij); dsimp at this; omega
              · simp only [hje, ↓reduceDIte] at hij; exact (Finset.disjoint_left.mp hdisj (P.hxs _) (hij ▸ P.hus _)).elim
        · by_cases hj2 : j.1 = 2 * k.1 + 2
          · simp only [hj2, ↓reduceDIte] at hij; exact (Finset.disjoint_left.mp hdisj hxStarS (hij.symm ▸ P.hus _)).elim
          · by_cases hj3 : j.1 = 2 * k.1 + 3
            · simp only [hj2, ↓reduceDIte] at hij; simp only [hj3, ↓reduceDIte] at hij; exact (huStar_out _ hij).elim
            · simp only [hj2, hj3, ↓reduceDIte] at hij
              by_cases hje : j.1 % 2 = 0
              · simp only [hje, ↓reduceDIte] at hij; exact (Finset.disjoint_left.mp hdisj (P.hxs _) (hij.symm ▸ P.hus _)).elim
              · simp only [hje, ↓reduceDIte] at hij
                have := congrArg Fin.val (P.hus_inj hij); dsimp at this; omega
      · simp only [seq, hi1, hj1, ↓reduceDIte] at hij
        by_cases hje : j.1 % 2 = 0 <;> simp only [hje, ↓reduceDIte] at hij
        · by_cases hi2 : i.1 = 2 * k.1 + 2
          · simp only [hi2, ↓reduceDIte] at hij; exact (hxStar_out _ hij.symm).elim
          · by_cases hi3 : i.1 = 2 * k.1 + 3
            · simp only [hi2, ↓reduceDIte] at hij; simp only [hi3, ↓reduceDIte] at hij; exact (Finset.disjoint_left.mp hdisj (P.hxs _) (hij.symm ▸ huStarI)).elim
            · simp only [hi2, hi3, ↓reduceDIte] at hij
              by_cases hie : i.1 % 2 = 0
              · simp only [hie, ↓reduceDIte] at hij
                have := congrArg Fin.val (P.hxs_inj hij); dsimp at this; omega
              · simp only [hie, ↓reduceDIte] at hij; exact (Finset.disjoint_left.mp hdisj (P.hxs _) (hij.symm ▸ P.hus _)).elim
        · by_cases hi2 : i.1 = 2 * k.1 + 2
          · simp only [hi2, ↓reduceDIte] at hij; exact (Finset.disjoint_left.mp hdisj hxStarS (hij ▸ P.hus _)).elim
          · by_cases hi3 : i.1 = 2 * k.1 + 3
            · simp only [hi2, ↓reduceDIte] at hij; simp only [hi3, ↓reduceDIte] at hij; exact (huStar_out _ hij.symm).elim
            · simp only [hi2, hi3, ↓reduceDIte] at hij
              by_cases hie : i.1 % 2 = 0
              · simp only [hie, ↓reduceDIte] at hij; exact (Finset.disjoint_left.mp hdisj (P.hxs _) (hij ▸ P.hus _)).elim
              · simp only [hie, ↓reduceDIte] at hij
                have := congrArg Fin.val (P.hus_inj hij); dsimp at this; omega
      · simp only [seq, hi1, hj1, ↓reduceDIte] at hij
        by_cases hi2 : i.1 = 2 * k.1 + 2 <;> by_cases hj2 : j.1 = 2 * k.1 + 2
        · exact Fin.ext (by omega)
        · simp only [hi2, hj2, ↓reduceDIte] at hij
          by_cases hj3 : j.1 = 2 * k.1 + 3
          · simp only [hj3, ↓reduceDIte] at hij; exact (Finset.disjoint_left.mp hdisj hxStarS (hij.symm ▸ huStarI)).elim
          · simp only [hj3, ↓reduceDIte] at hij
            by_cases hje : j.1 % 2 = 0
            · simp only [hje, ↓reduceDIte] at hij; exact (hxStar_out _ hij.symm).elim
            · simp only [hje, ↓reduceDIte] at hij; exact (Finset.disjoint_left.mp hdisj hxStarS (hij.symm ▸ P.hus _)).elim
        · simp only [hi2, hj2, ↓reduceDIte] at hij
          by_cases hi3 : i.1 = 2 * k.1 + 3
          · simp only [hi3, ↓reduceDIte] at hij; exact (Finset.disjoint_left.mp hdisj hxStarS (hij ▸ huStarI)).elim
          · simp only [hi3, ↓reduceDIte] at hij
            by_cases hie : i.1 % 2 = 0
            · simp only [hie, ↓reduceDIte] at hij; exact (hxStar_out _ hij).elim
            · simp only [hie, ↓reduceDIte] at hij; exact (Finset.disjoint_left.mp hdisj hxStarS (hij ▸ P.hus _)).elim
        · simp only [hi2, hj2, ↓reduceDIte] at hij
          by_cases hi3 : i.1 = 2 * k.1 + 3 <;> by_cases hj3 : j.1 = 2 * k.1 + 3
          · exact Fin.ext (by omega)
          · simp only [hi3, hj3, ↓reduceDIte] at hij
            by_cases hje : j.1 % 2 = 0
            · simp only [hje, ↓reduceDIte] at hij; exact (Finset.disjoint_left.mp hdisj (P.hxs _) (hij ▸ huStarI)).elim
            · simp only [hje, ↓reduceDIte] at hij; exact (huStar_out _ hij.symm).elim
          · simp only [hi3, hj3, ↓reduceDIte] at hij
            by_cases hie : i.1 % 2 = 0
            · simp only [hie, ↓reduceDIte] at hij; exact (Finset.disjoint_left.mp hdisj (P.hxs _) (hij.symm ▸ huStarI)).elim
            · simp only [hie, ↓reduceDIte] at hij; exact (huStar_out _ hij).elim
          · simp only [hi3, hj3, ↓reduceDIte] at hij
            by_cases hie : i.1 % 2 = 0 <;> by_cases hje : j.1 % 2 = 0
            · simp only [hie, hje, ↓reduceDIte] at hij
              have := congrArg Fin.val (P.hxs_inj hij); dsimp at this; exact Fin.ext (by omega)
            · simp only [hie, hje, ↓reduceDIte] at hij
              exact (Finset.disjoint_left.mp hdisj (P.hxs _) (hij ▸ P.hus _)).elim
            · simp only [hie, hje, ↓reduceDIte] at hij
              exact (Finset.disjoint_left.mp hdisj (P.hxs _) (hij.symm ▸ P.hus _)).elim
            · simp only [hie, hje, ↓reduceDIte] at hij
              have := congrArg Fin.val (P.hus_inj hij); dsimp at this; exact Fin.ext (by omega)
    · by_cases hilt : i < 2 * k.1 + 1
      · simp only [seq, show i ≤ 2 * k.1 + 1 by omega, show i + 1 ≤ 2 * k.1 + 1 by omega, ↓reduceDIte]
        by_cases hie : i % 2 = 0
        · simp only [hie, show (i + 1) % 2 ≠ 0 by omega, ↓reduceDIte]
          have hfin : (⟨(i + 1) / 2, by omega⟩ : Fin p) = ⟨i / 2, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hfin]; exact biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨i / 2, by omega⟩)
        · simp only [hie, show (i + 1) % 2 = 0 by omega, ↓reduceDIte]
          have hfin : (⟨(i + 1) / 2, by omega⟩ : Fin (p + 1)) = ⟨i / 2 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hfin]; exact biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf ⟨i / 2, by omega⟩)
      · by_cases hi_eq : i = 2 * k.1 + 1
        · subst hi_eq
          simp only [seq, le_refl, show (2 * k.1 + 1) % 2 ≠ 0 by omega,
            show ¬(2 * k.1 + 1 + 1 ≤ 2 * k.1 + 1) by omega,
            show 2 * k.1 + 1 + 1 = 2 * k.1 + 2 by omega, ↓reduceDIte]
          have hfin : (⟨(2 * k.1 + 1) / 2, by omega⟩ : Fin p) = k := Fin.ext (by dsimp; omega)
          rw [hfin]; exact biu_bipAdj_IS (P.hus _) hxStarS hxk.symm
        · by_cases hi_2 : i = 2 * k.1 + 2
          · subst hi_2
            simp only [seq, show ¬(2 * k.1 + 2 ≤ 2 * k.1 + 1) by omega,
              show ¬(2 * k.1 + 2 + 1 ≤ 2 * k.1 + 1) by omega,
              show 2 * k.1 + 2 + 1 ≠ 2 * k.1 + 2 by omega,
              show 2 * k.1 + 2 + 1 = 2 * k.1 + 3 by omega, ↓reduceDIte]
            exact biu_bipAdj_SI hxStarS huStarI hxu
          · by_cases hi_3 : i = 2 * k.1 + 3
            · subst hi_3
              simp only [seq, show ¬(2 * k.1 + 3 ≤ 2 * k.1 + 1) by omega,
                show 2 * k.1 + 3 ≠ 2 * k.1 + 2 by omega,
                show ¬(2 * k.1 + 3 + 1 ≤ 2 * k.1 + 1) by omega,
                show 2 * k.1 + 3 + 1 ≠ 2 * k.1 + 2 by omega,
                show 2 * k.1 + 3 + 1 ≠ 2 * k.1 + 3 by omega,
                show (2 * k.1 + 3 + 1) % 2 = 0 by omega, ↓reduceDIte]
              have hfin : (⟨(2 * k.1 + 3 + 1 - 2) / 2, by omega⟩ : Fin (p + 1)) = ⟨k.1 + 1, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hfin]; exact biu_bipAdj_IS huStarI (P.hxs _) huk
            · simp only [seq, show ¬(i ≤ 2 * k.1 + 1) by omega, show i ≠ 2 * k.1 + 2 by omega,
                show i ≠ 2 * k.1 + 3 by omega, show ¬(i + 1 ≤ 2 * k.1 + 1) by omega,
                show i + 1 ≠ 2 * k.1 + 2 by omega, show i + 1 ≠ 2 * k.1 + 3 by omega, ↓reduceDIte]
              by_cases hie : i % 2 = 0
              · simp only [hie, show (i + 1) % 2 ≠ 0 by omega, ↓reduceDIte]
                have hfin : (⟨(i - 2) / 2, by omega⟩ : Fin (p + 1)) = ⟨(i + 1 - 3) / 2, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [hfin]; exact biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨(i + 1 - 3) / 2, by omega⟩)
              · simp only [hie, show (i + 1) % 2 = 0 by omega, ↓reduceDIte]
                have hfin : (⟨(i + 1 - 2) / 2, by omega⟩ : Fin (p + 1)) = ⟨(i - 3) / 2 + 1, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [hfin]; exact biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf ⟨(i - 3) / 2, by omega⟩)

/-- Embedding `Fin 8 ⊕ Fin 8 → α` for `OddSAltPath` of length `15` (`p = 7`) plus `uStar`. -/
private def biu_oddS7_embed {G : SimpleGraph α} {S I : Finset α}
    (Q : OddSAltPath G S I 7) (uStar : α) : Fin 8 ⊕ Fin 8 → α
  | Sum.inl i => Q.xs i
  | Sum.inr i => if hi : i.1 < 7 then Q.us ⟨i.1, hi⟩ else uStar

omit [Fintype α] [DecidableEq α] in
private lemma biu_oddS7_embed_inj {G : SimpleGraph α} {S I : Finset α}
    (hdisj : Disjoint S I) (Q : OddSAltPath G S I 7) {uStar : α}
    (huStarI : uStar ∈ I) (huStar_out : ∀ i : Fin 7, Q.us i ≠ uStar) :
    Function.Injective (biu_oddS7_embed Q uStar) := by
  intro a b hab
  cases a with
  | inl i =>
    cases b with
    | inl j => exact congrArg Sum.inl (Q.hxs_inj hab)
    | inr j =>
      simp only [biu_oddS7_embed] at hab
      split_ifs at hab
      · exact (Finset.disjoint_left.mp hdisj (Q.hxs i) (hab ▸ Q.hus _)).elim
      · exact (Finset.disjoint_left.mp hdisj (Q.hxs i) (hab ▸ huStarI)).elim
  | inr i =>
    cases b with
    | inl j =>
      simp only [biu_oddS7_embed] at hab
      split_ifs at hab
      · exact (Finset.disjoint_left.mp hdisj (Q.hxs j) (hab.symm ▸ Q.hus _)).elim
      · exact (Finset.disjoint_left.mp hdisj (Q.hxs j) (hab.symm ▸ huStarI)).elim
    | inr j =>
      simp only [biu_oddS7_embed] at hab
      by_cases hi : i.1 < 7 <;> by_cases hj : j.1 < 7
      · simp only [hi, hj, ↓reduceDIte] at hab
        have := congrArg Fin.val (Q.hus_inj hab); dsimp at this; exact congrArg Sum.inr (Fin.ext this)
      · simp only [hi, hj, ↓reduceDIte] at hab; exact (huStar_out _ hab).elim
      · simp only [hi, hj, ↓reduceDIte] at hab; exact (huStar_out _ hab.symm).elim
      · exact congrArg Sum.inr (Fin.ext (by omega))

omit [Fintype α] [DecidableEq α] in
/-- For `OddSAltPath` with `p = 7`, any `2 ≤ r < a ≤ 5` with `uStar ~ xs (r-1)`, `uStar ~ xs (a+1)`,
and `xs 7 ~ us (r-1)` yields a 16-vertex alternating path. -/
private lemma biu_oddS7_stitch {G : SimpleGraph α} {S I : Finset α}
    (hdisj : Disjoint S I) (Q : OddSAltPath G S I 7) {uStar : α}
    (huStarI : uStar ∈ I) (huStar_out : ∀ i : Fin 7, Q.us i ≠ uStar)
    {r a : Fin 7} (hr2 : 2 ≤ r.1) (hra : r.1 < a.1) (ha5 : a.1 ≤ 5)
    (h1 : G.Adj uStar (Q.xs ⟨r.1 - 1, by omega⟩))
    (h2 : G.Adj uStar (Q.xs ⟨a.1 + 1, by omega⟩))
    (h3 : G.Adj (Q.xs ⟨7, by omega⟩) (Q.us ⟨r.1 - 1, by omega⟩)) :
    ∃ L : List α, L.Nodup ∧ L.IsChain (BipAdj G S I) ∧ L.length = 16 := by
  let e := biu_oddS7_embed Q uStar
  have he := biu_oddS7_embed_inj hdisj Q huStarI huStar_out
  have hr_cases : r.1 = 2 ∨ r.1 = 3 ∨ r.1 = 4 := by omega
  rcases hr_cases with hr | hr | hr
  · have h1' : G.Adj uStar (Q.xs ⟨1, by omega⟩) := (Fin.ext (by dsimp; omega) : (⟨r.1 - 1, by omega⟩ : Fin 8) = ⟨1, by omega⟩) ▸ h1
    have h3' : G.Adj (Q.xs ⟨7, by omega⟩) (Q.us ⟨1, by omega⟩) := (Fin.ext (by dsimp; omega) : (⟨r.1 - 1, by omega⟩ : Fin 7) = ⟨1, by omega⟩) ▸ h3
    have ha_cases : a.1 = 3 ∨ a.1 = 4 ∨ a.1 = 5 := by omega
    rcases ha_cases with ha | ha | ha
    · have h2' : G.Adj uStar (Q.xs ⟨4, by omega⟩) := (Fin.ext (by dsimp; omega) : (⟨a.1 + 1, by omega⟩ : Fin 8) = ⟨4, by omega⟩) ▸ h2
      let idxL : List (Fin 8 ⊕ Fin 8) :=
        [Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 7, Sum.inl 4, Sum.inr 4, Sum.inl 5, Sum.inr 5,
         Sum.inl 6, Sum.inr 6, Sum.inl 7, Sum.inr 1, Sum.inl 2, Sum.inr 2, Sum.inl 3, Sum.inr 3]
      refine ⟨idxL.map e, List.Nodup.map he (by decide), ?_, by rfl⟩
      simp only [idxL, e, biu_oddS7_embed, List.map_cons, List.map_nil, List.isChain_cons_cons,
        List.isChain_singleton, and_true, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 8).1 = 3 by rfl, show (4 : Fin 8).1 = 4 by rfl, show (5 : Fin 8).1 = 5 by rfl,
        show (6 : Fin 8).1 = 6 by rfl, show (7 : Fin 8).1 = 7 by rfl,
        show (0 : ℕ) < 7 by omega, show (1 : ℕ) < 7 by omega, show (2 : ℕ) < 7 by omega,
        show (3 : ℕ) < 7 by omega, show (4 : ℕ) < 7 by omega, show (5 : ℕ) < 7 by omega,
        show (6 : ℕ) < 7 by omega, show ¬((7 : ℕ) < 7) by omega, ↓reduceDIte]
      exact ⟨biu_bipAdj_SI (Q.hxs _) (Q.hus _) (Q.hfg ⟨0, by omega⟩),
        biu_bipAdj_IS (Q.hus _) (Q.hxs _) (Q.hgf ⟨0, by omega⟩),
        biu_bipAdj_SI (Q.hxs _) huStarI h1'.symm,
        biu_bipAdj_IS huStarI (Q.hxs _) h2',
        biu_bipAdj_SI (Q.hxs _) (Q.hus _) (Q.hfg ⟨4, by omega⟩),
        biu_bipAdj_IS (Q.hus _) (Q.hxs _) (Q.hgf ⟨4, by omega⟩),
        biu_bipAdj_SI (Q.hxs _) (Q.hus _) (Q.hfg ⟨5, by omega⟩),
        biu_bipAdj_IS (Q.hus _) (Q.hxs _) (Q.hgf ⟨5, by omega⟩),
        biu_bipAdj_SI (Q.hxs _) (Q.hus _) (Q.hfg ⟨6, by omega⟩),
        biu_bipAdj_IS (Q.hus _) (Q.hxs _) (Q.hgf ⟨6, by omega⟩),
        biu_bipAdj_SI (Q.hxs _) (Q.hus _) h3',
        biu_bipAdj_IS (Q.hus _) (Q.hxs _) (Q.hgf ⟨1, by omega⟩),
        biu_bipAdj_SI (Q.hxs _) (Q.hus _) (Q.hfg ⟨2, by omega⟩),
        biu_bipAdj_IS (Q.hus _) (Q.hxs _) (Q.hgf ⟨2, by omega⟩),
        biu_bipAdj_SI (Q.hxs _) (Q.hus _) (Q.hfg ⟨3, by omega⟩)⟩
    · have h2' : G.Adj uStar (Q.xs ⟨5, by omega⟩) := (Fin.ext (by dsimp; omega) : (⟨a.1 + 1, by omega⟩ : Fin 8) = ⟨5, by omega⟩) ▸ h2
      let idxL : List (Fin 8 ⊕ Fin 8) :=
        [Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 7, Sum.inl 5, Sum.inr 5, Sum.inl 6, Sum.inr 6,
         Sum.inl 7, Sum.inr 1, Sum.inl 2, Sum.inr 2, Sum.inl 3, Sum.inr 3, Sum.inl 4, Sum.inr 4]
      refine ⟨idxL.map e, List.Nodup.map he (by decide), ?_, by rfl⟩
      simp only [idxL, e, biu_oddS7_embed, List.map_cons, List.map_nil, List.isChain_cons_cons,
        List.isChain_singleton, and_true, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 8).1 = 3 by rfl, show (4 : Fin 8).1 = 4 by rfl, show (5 : Fin 8).1 = 5 by rfl,
        show (6 : Fin 8).1 = 6 by rfl, show (7 : Fin 8).1 = 7 by rfl,
        show (0 : ℕ) < 7 by omega, show (1 : ℕ) < 7 by omega, show (2 : ℕ) < 7 by omega,
        show (3 : ℕ) < 7 by omega, show (4 : ℕ) < 7 by omega, show (5 : ℕ) < 7 by omega,
        show (6 : ℕ) < 7 by omega, show ¬((7 : ℕ) < 7) by omega, ↓reduceDIte]
      exact ⟨biu_bipAdj_SI (Q.hxs _) (Q.hus _) (Q.hfg ⟨0, by omega⟩),
        biu_bipAdj_IS (Q.hus _) (Q.hxs _) (Q.hgf ⟨0, by omega⟩),
        biu_bipAdj_SI (Q.hxs _) huStarI h1'.symm,
        biu_bipAdj_IS huStarI (Q.hxs _) h2',
        biu_bipAdj_SI (Q.hxs _) (Q.hus _) (Q.hfg ⟨5, by omega⟩),
        biu_bipAdj_IS (Q.hus _) (Q.hxs _) (Q.hgf ⟨5, by omega⟩),
        biu_bipAdj_SI (Q.hxs _) (Q.hus _) (Q.hfg ⟨6, by omega⟩),
        biu_bipAdj_IS (Q.hus _) (Q.hxs _) (Q.hgf ⟨6, by omega⟩),
        biu_bipAdj_SI (Q.hxs _) (Q.hus _) h3',
        biu_bipAdj_IS (Q.hus _) (Q.hxs _) (Q.hgf ⟨1, by omega⟩),
        biu_bipAdj_SI (Q.hxs _) (Q.hus _) (Q.hfg ⟨2, by omega⟩),
        biu_bipAdj_IS (Q.hus _) (Q.hxs _) (Q.hgf ⟨2, by omega⟩),
        biu_bipAdj_SI (Q.hxs _) (Q.hus _) (Q.hfg ⟨3, by omega⟩),
        biu_bipAdj_IS (Q.hus _) (Q.hxs _) (Q.hgf ⟨3, by omega⟩),
        biu_bipAdj_SI (Q.hxs _) (Q.hus _) (Q.hfg ⟨4, by omega⟩)⟩
    · have h2' : G.Adj uStar (Q.xs ⟨6, by omega⟩) := (Fin.ext (by dsimp; omega) : (⟨a.1 + 1, by omega⟩ : Fin 8) = ⟨6, by omega⟩) ▸ h2
      let idxL : List (Fin 8 ⊕ Fin 8) :=
        [Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 7, Sum.inl 6, Sum.inr 6, Sum.inl 7, Sum.inr 1,
         Sum.inl 2, Sum.inr 2, Sum.inl 3, Sum.inr 3, Sum.inl 4, Sum.inr 4, Sum.inl 5, Sum.inr 5]
      refine ⟨idxL.map e, List.Nodup.map he (by decide), ?_, by rfl⟩
      simp only [idxL, e, biu_oddS7_embed, List.map_cons, List.map_nil, List.isChain_cons_cons,
        List.isChain_singleton, and_true, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 8).1 = 3 by rfl, show (4 : Fin 8).1 = 4 by rfl, show (5 : Fin 8).1 = 5 by rfl,
        show (6 : Fin 8).1 = 6 by rfl, show (7 : Fin 8).1 = 7 by rfl,
        show (0 : ℕ) < 7 by omega, show (1 : ℕ) < 7 by omega, show (2 : ℕ) < 7 by omega,
        show (3 : ℕ) < 7 by omega, show (4 : ℕ) < 7 by omega, show (5 : ℕ) < 7 by omega,
        show (6 : ℕ) < 7 by omega, show ¬((7 : ℕ) < 7) by omega, ↓reduceDIte]
      exact ⟨biu_bipAdj_SI (Q.hxs _) (Q.hus _) (Q.hfg ⟨0, by omega⟩),
        biu_bipAdj_IS (Q.hus _) (Q.hxs _) (Q.hgf ⟨0, by omega⟩),
        biu_bipAdj_SI (Q.hxs _) huStarI h1'.symm,
        biu_bipAdj_IS huStarI (Q.hxs _) h2',
        biu_bipAdj_SI (Q.hxs _) (Q.hus _) (Q.hfg ⟨6, by omega⟩),
        biu_bipAdj_IS (Q.hus _) (Q.hxs _) (Q.hgf ⟨6, by omega⟩),
        biu_bipAdj_SI (Q.hxs _) (Q.hus _) h3',
        biu_bipAdj_IS (Q.hus _) (Q.hxs _) (Q.hgf ⟨1, by omega⟩),
        biu_bipAdj_SI (Q.hxs _) (Q.hus _) (Q.hfg ⟨2, by omega⟩),
        biu_bipAdj_IS (Q.hus _) (Q.hxs _) (Q.hgf ⟨2, by omega⟩),
        biu_bipAdj_SI (Q.hxs _) (Q.hus _) (Q.hfg ⟨3, by omega⟩),
        biu_bipAdj_IS (Q.hus _) (Q.hxs _) (Q.hgf ⟨3, by omega⟩),
        biu_bipAdj_SI (Q.hxs _) (Q.hus _) (Q.hfg ⟨4, by omega⟩),
        biu_bipAdj_IS (Q.hus _) (Q.hxs _) (Q.hgf ⟨4, by omega⟩),
        biu_bipAdj_SI (Q.hxs _) (Q.hus _) (Q.hfg ⟨5, by omega⟩)⟩
  · have h1' : G.Adj uStar (Q.xs ⟨2, by omega⟩) := (Fin.ext (by dsimp; omega) : (⟨r.1 - 1, by omega⟩ : Fin 8) = ⟨2, by omega⟩) ▸ h1
    have h3' : G.Adj (Q.xs ⟨7, by omega⟩) (Q.us ⟨2, by omega⟩) := (Fin.ext (by dsimp; omega) : (⟨r.1 - 1, by omega⟩ : Fin 7) = ⟨2, by omega⟩) ▸ h3
    have ha_cases : a.1 = 4 ∨ a.1 = 5 := by omega
    rcases ha_cases with ha | ha
    · have h2' : G.Adj uStar (Q.xs ⟨5, by omega⟩) := (Fin.ext (by dsimp; omega) : (⟨a.1 + 1, by omega⟩ : Fin 8) = ⟨5, by omega⟩) ▸ h2
      let idxL : List (Fin 8 ⊕ Fin 8) :=
        [Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1, Sum.inl 2, Sum.inr 7, Sum.inl 5, Sum.inr 5,
         Sum.inl 6, Sum.inr 6, Sum.inl 7, Sum.inr 2, Sum.inl 3, Sum.inr 3, Sum.inl 4, Sum.inr 4]
      refine ⟨idxL.map e, List.Nodup.map he (by decide), ?_, by rfl⟩
      simp only [idxL, e, biu_oddS7_embed, List.map_cons, List.map_nil, List.isChain_cons_cons,
        List.isChain_singleton, and_true, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 8).1 = 3 by rfl, show (4 : Fin 8).1 = 4 by rfl, show (5 : Fin 8).1 = 5 by rfl,
        show (6 : Fin 8).1 = 6 by rfl, show (7 : Fin 8).1 = 7 by rfl,
        show (0 : ℕ) < 7 by omega, show (1 : ℕ) < 7 by omega, show (2 : ℕ) < 7 by omega,
        show (3 : ℕ) < 7 by omega, show (4 : ℕ) < 7 by omega, show (5 : ℕ) < 7 by omega,
        show (6 : ℕ) < 7 by omega, show ¬((7 : ℕ) < 7) by omega, ↓reduceDIte]
      exact ⟨biu_bipAdj_SI (Q.hxs _) (Q.hus _) (Q.hfg ⟨0, by omega⟩),
        biu_bipAdj_IS (Q.hus _) (Q.hxs _) (Q.hgf ⟨0, by omega⟩),
        biu_bipAdj_SI (Q.hxs _) (Q.hus _) (Q.hfg ⟨1, by omega⟩),
        biu_bipAdj_IS (Q.hus _) (Q.hxs _) (Q.hgf ⟨1, by omega⟩),
        biu_bipAdj_SI (Q.hxs _) huStarI h1'.symm,
        biu_bipAdj_IS huStarI (Q.hxs _) h2',
        biu_bipAdj_SI (Q.hxs _) (Q.hus _) (Q.hfg ⟨5, by omega⟩),
        biu_bipAdj_IS (Q.hus _) (Q.hxs _) (Q.hgf ⟨5, by omega⟩),
        biu_bipAdj_SI (Q.hxs _) (Q.hus _) (Q.hfg ⟨6, by omega⟩),
        biu_bipAdj_IS (Q.hus _) (Q.hxs _) (Q.hgf ⟨6, by omega⟩),
        biu_bipAdj_SI (Q.hxs _) (Q.hus _) h3',
        biu_bipAdj_IS (Q.hus _) (Q.hxs _) (Q.hgf ⟨2, by omega⟩),
        biu_bipAdj_SI (Q.hxs _) (Q.hus _) (Q.hfg ⟨3, by omega⟩),
        biu_bipAdj_IS (Q.hus _) (Q.hxs _) (Q.hgf ⟨3, by omega⟩),
        biu_bipAdj_SI (Q.hxs _) (Q.hus _) (Q.hfg ⟨4, by omega⟩)⟩
    · have h2' : G.Adj uStar (Q.xs ⟨6, by omega⟩) := (Fin.ext (by dsimp; omega) : (⟨a.1 + 1, by omega⟩ : Fin 8) = ⟨6, by omega⟩) ▸ h2
      let idxL : List (Fin 8 ⊕ Fin 8) :=
        [Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1, Sum.inl 2, Sum.inr 7, Sum.inl 6, Sum.inr 6,
         Sum.inl 7, Sum.inr 2, Sum.inl 3, Sum.inr 3, Sum.inl 4, Sum.inr 4, Sum.inl 5, Sum.inr 5]
      refine ⟨idxL.map e, List.Nodup.map he (by decide), ?_, by rfl⟩
      simp only [idxL, e, biu_oddS7_embed, List.map_cons, List.map_nil, List.isChain_cons_cons,
        List.isChain_singleton, and_true, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 8).1 = 3 by rfl, show (4 : Fin 8).1 = 4 by rfl, show (5 : Fin 8).1 = 5 by rfl,
        show (6 : Fin 8).1 = 6 by rfl, show (7 : Fin 8).1 = 7 by rfl,
        show (0 : ℕ) < 7 by omega, show (1 : ℕ) < 7 by omega, show (2 : ℕ) < 7 by omega,
        show (3 : ℕ) < 7 by omega, show (4 : ℕ) < 7 by omega, show (5 : ℕ) < 7 by omega,
        show (6 : ℕ) < 7 by omega, show ¬((7 : ℕ) < 7) by omega, ↓reduceDIte]
      exact ⟨biu_bipAdj_SI (Q.hxs _) (Q.hus _) (Q.hfg ⟨0, by omega⟩),
        biu_bipAdj_IS (Q.hus _) (Q.hxs _) (Q.hgf ⟨0, by omega⟩),
        biu_bipAdj_SI (Q.hxs _) (Q.hus _) (Q.hfg ⟨1, by omega⟩),
        biu_bipAdj_IS (Q.hus _) (Q.hxs _) (Q.hgf ⟨1, by omega⟩),
        biu_bipAdj_SI (Q.hxs _) huStarI h1'.symm,
        biu_bipAdj_IS huStarI (Q.hxs _) h2',
        biu_bipAdj_SI (Q.hxs _) (Q.hus _) (Q.hfg ⟨6, by omega⟩),
        biu_bipAdj_IS (Q.hus _) (Q.hxs _) (Q.hgf ⟨6, by omega⟩),
        biu_bipAdj_SI (Q.hxs _) (Q.hus _) h3',
        biu_bipAdj_IS (Q.hus _) (Q.hxs _) (Q.hgf ⟨2, by omega⟩),
        biu_bipAdj_SI (Q.hxs _) (Q.hus _) (Q.hfg ⟨3, by omega⟩),
        biu_bipAdj_IS (Q.hus _) (Q.hxs _) (Q.hgf ⟨3, by omega⟩),
        biu_bipAdj_SI (Q.hxs _) (Q.hus _) (Q.hfg ⟨4, by omega⟩),
        biu_bipAdj_IS (Q.hus _) (Q.hxs _) (Q.hgf ⟨4, by omega⟩),
        biu_bipAdj_SI (Q.hxs _) (Q.hus _) (Q.hfg ⟨5, by omega⟩)⟩
  · have h1' : G.Adj uStar (Q.xs ⟨3, by omega⟩) := (Fin.ext (by dsimp; omega) : (⟨r.1 - 1, by omega⟩ : Fin 8) = ⟨3, by omega⟩) ▸ h1
    have h2' : G.Adj uStar (Q.xs ⟨6, by omega⟩) := (Fin.ext (by dsimp; omega) : (⟨a.1 + 1, by omega⟩ : Fin 8) = ⟨6, by omega⟩) ▸ h2
    have h3' : G.Adj (Q.xs ⟨7, by omega⟩) (Q.us ⟨3, by omega⟩) := (Fin.ext (by dsimp; omega) : (⟨r.1 - 1, by omega⟩ : Fin 7) = ⟨3, by omega⟩) ▸ h3
    let idxL : List (Fin 8 ⊕ Fin 8) :=
      [Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1, Sum.inl 2, Sum.inr 2, Sum.inl 3, Sum.inr 7,
       Sum.inl 6, Sum.inr 6, Sum.inl 7, Sum.inr 3, Sum.inl 4, Sum.inr 4, Sum.inl 5, Sum.inr 5]
    refine ⟨idxL.map e, List.Nodup.map he (by decide), ?_, by rfl⟩
    simp only [idxL, e, biu_oddS7_embed, List.map_cons, List.map_nil, List.isChain_cons_cons,
      List.isChain_singleton, and_true, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 8).1 = 3 by rfl, show (4 : Fin 8).1 = 4 by rfl, show (5 : Fin 8).1 = 5 by rfl,
      show (6 : Fin 8).1 = 6 by rfl, show (7 : Fin 8).1 = 7 by rfl,
      show (0 : ℕ) < 7 by omega, show (1 : ℕ) < 7 by omega, show (2 : ℕ) < 7 by omega,
      show (3 : ℕ) < 7 by omega, show (4 : ℕ) < 7 by omega, show (5 : ℕ) < 7 by omega,
      show (6 : ℕ) < 7 by omega, show ¬((7 : ℕ) < 7) by omega, ↓reduceDIte]
    exact ⟨biu_bipAdj_SI (Q.hxs _) (Q.hus _) (Q.hfg ⟨0, by omega⟩),
      biu_bipAdj_IS (Q.hus _) (Q.hxs _) (Q.hgf ⟨0, by omega⟩),
      biu_bipAdj_SI (Q.hxs _) (Q.hus _) (Q.hfg ⟨1, by omega⟩),
      biu_bipAdj_IS (Q.hus _) (Q.hxs _) (Q.hgf ⟨1, by omega⟩),
      biu_bipAdj_SI (Q.hxs _) (Q.hus _) (Q.hfg ⟨2, by omega⟩),
      biu_bipAdj_IS (Q.hus _) (Q.hxs _) (Q.hgf ⟨2, by omega⟩),
      biu_bipAdj_SI (Q.hxs _) huStarI h1'.symm,
      biu_bipAdj_IS huStarI (Q.hxs _) h2',
      biu_bipAdj_SI (Q.hxs _) (Q.hus _) (Q.hfg ⟨6, by omega⟩),
      biu_bipAdj_IS (Q.hus _) (Q.hxs _) (Q.hgf ⟨6, by omega⟩),
      biu_bipAdj_SI (Q.hxs _) (Q.hus _) h3',
      biu_bipAdj_IS (Q.hus _) (Q.hxs _) (Q.hgf ⟨3, by omega⟩),
      biu_bipAdj_SI (Q.hxs _) (Q.hus _) (Q.hfg ⟨4, by omega⟩),
      biu_bipAdj_IS (Q.hus _) (Q.hxs _) (Q.hgf ⟨4, by omega⟩),
      biu_bipAdj_SI (Q.hxs _) (Q.hus _) (Q.hfg ⟨5, by omega⟩)⟩

omit [Fintype α] in
/-- Unified Case 2 of Longest-Path Bipartite Dirac (`|P| = 2p + 1 ≤ 15`, ends in `S`). -/
private lemma biu_k4_m8_lp_oddS {G : SimpleGraph α} {S I : Finset α} {p : ℕ}
    (hdisj : Disjoint S I) (hSc : S.card = 8) (hIc : I.card = 8)
    (hdegI : open scoped Classical in ∀ u ∈ I, 4 ≤ (S.filter (G.Adj u)).card)
    (hdegS_ge3 : open scoped Classical in ∀ x ∈ S, 3 ≤ (I.filter (G.Adj x)).card)
    (hdegS_le5 : open scoped Classical in ∀ x ∈ S, (I.filter (G.Adj x)).card ≤ 5)
    (hHall : open scoped Classical in ∀ X ⊆ S, 2 ≤ X.card → X.card < 8 →
      X.card + 1 ≤ (I.filter (fun u => ∃ x ∈ X, G.Adj x u)).card)
    (hp7 : p ≤ 7) (P : OddSAltPath G S I p)
    (hmax : ∀ L : List α, L.Nodup → L.IsChain (BipAdj G S I) → L.length ≤ 2 * p + 1) :
    False := by
  classical
  have hsplit := fun Q => biu_k4_m8_lp_oddS_split hdisj hSc hIc hdegI hdegS_ge3 hp7 Q hmax
  obtain ⟨hP_N0, hdeg_x0, hp3, hP_out⟩ := hsplit P
  let Xim := Finset.univ.image P.xs
  let Uim := Finset.univ.image P.us
  have hXim_sub : Xim ⊆ S := fun x hx => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact P.hxs i
  have hUim_sub : Uim ⊆ I := fun u hu => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu; exact P.hus i
  have hXim_c : Xim.card = p + 1 := by rw [Finset.card_image_of_injective _ P.hxs_inj, Finset.card_fin]
  have hUim_c : Uim.card = p := by rw [Finset.card_image_of_injective _ P.hus_inj, Finset.card_fin]
  have hIU_pos : 0 < (I \ Uim).card := by rw [Finset.card_sdiff_of_subset hUim_sub, hIc, hUim_c]; omega
  obtain ⟨uStar, huStar_mem⟩ := Finset.card_pos.mp hIU_pos
  have huStarI : uStar ∈ I := (Finset.mem_sdiff.mp huStar_mem).1
  have huStar_out : ∀ j : Fin p, P.us j ≠ uStar := fun j h =>
    (Finset.mem_sdiff.mp huStar_mem).2 (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h⟩)
  obtain ⟨huStar_nend, huStar_allOut, huStar_iff⟩ := hP_out uStar huStarI huStar_out
  let B : Finset (Fin p) := Finset.univ.filter (fun j => G.Adj (P.xs ⟨0, by omega⟩) (P.us j))
  have hB_def : ∀ j : Fin p, j ∈ B ↔ G.Adj (P.xs ⟨0, by omega⟩) (P.us j) := fun j => by
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
  have h0B : (⟨0, by omega⟩ : Fin p) ∈ B := (hB_def _).mpr (P.hfg ⟨0, by omega⟩)
  have hBc3 : B.card = 3 := by
    have hcard : B.card = (I.filter (G.Adj (P.xs ⟨0, by omega⟩))).card := by
      refine Finset.card_bij (fun j _ => P.us j)
        (fun j hj => Finset.mem_filter.mpr ⟨P.hus j, (hB_def j).mp hj⟩)
        (fun _ _ _ _ h => P.hus_inj h)
        (fun u hu => by
          obtain ⟨j, rfl⟩ := hP_N0 u (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hu).2
          exact ⟨j, (hB_def j).mpr (Finset.mem_filter.mp hu).2, rfl⟩)
    omega
  have hB_er_c : (B.erase ⟨0, by omega⟩).card = 2 := by rw [Finset.card_erase_of_mem h0B, hBc3]
  obtain ⟨q1, hq1_er, q2, hq2_er, hq12⟩ := Finset.one_lt_card.mp (by omega : 1 < (B.erase ⟨0, by omega⟩).card)
  have hex_r : ∃ r₁ r₂ : Fin p, r₁ ∈ B ∧ r₂ ∈ B ∧ 1 ≤ r₁.1 ∧ r₁.1 < r₂.1 ∧
      B = {⟨0, by omega⟩, r₁, r₂} := by
    have h1B := Finset.mem_of_mem_erase hq1_er
    have h2B := Finset.mem_of_mem_erase hq2_er
    have h1ne0 := Finset.ne_of_mem_erase hq1_er
    have h2ne0 := Finset.ne_of_mem_erase hq2_er
    have h1v : q1.1 ≠ 0 := fun h => h1ne0 (Fin.ext h)
    have h2v : q2.1 ≠ 0 := fun h => h2ne0 (Fin.ext h)
    have hne : q1.1 ≠ q2.1 := fun h => hq12 (Fin.ext h)
    by_cases hlt : q1.1 < q2.1
    · refine ⟨q1, q2, h1B, h2B, by omega, hlt, (Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
      · intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl <;> assumption
      · have h0not : (⟨0, by omega⟩ : Fin p) ∉ ({q1, q2} : Finset (Fin p)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (h | h); exact h1ne0 h.symm; exact h2ne0 h.symm
        rw [Finset.card_insert_of_notMem h0not, Finset.card_pair hq12, hBc3]
    · refine ⟨q2, q1, h2B, h1B, by omega, by omega, (Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
      · intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl <;> assumption
      · have h0not : (⟨0, by omega⟩ : Fin p) ∉ ({q2, q1} : Finset (Fin p)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (h | h); exact h2ne0 h.symm; exact h1ne0 h.symm
        rw [Finset.card_insert_of_notMem h0not, Finset.card_pair hq12.symm, hBc3]
  obtain ⟨r₁, r₂, hr₁B, hr₂B, hr1_1, hr12, hBeq⟩ := hex_r
  let Pr1 := biu_oddS_prefix_rev P r₁ hr1_1 ((hB_def r₁).mp hr₁B)
  let Pr2 := biu_oddS_prefix_rev P r₂ (by omega) ((hB_def r₂).mp hr₂B)
  let Prev := biu_oddS_rev P
  have hPr1_0 : Pr1.xs ⟨0, by omega⟩ = P.xs ⟨r₁.1, by omega⟩ := by
    simp only [Pr1, biu_oddS_prefix_rev, Nat.zero_le, ↓reduceDIte, Nat.sub_zero]
  have hPr2_0 : Pr2.xs ⟨0, by omega⟩ = P.xs ⟨r₂.1, by omega⟩ := by
    simp only [Pr2, biu_oddS_prefix_rev, Nat.zero_le, ↓reduceDIte, Nat.sub_zero]
  have hPrev_0 : Prev.xs ⟨0, by omega⟩ = P.xs ⟨p, by omega⟩ := congrArg P.xs (Fin.ext (by simp))
  have hdeg_xr1 : (I.filter (G.Adj (P.xs ⟨r₁.1, by omega⟩))).card = 3 := hPr1_0 ▸ (hsplit Pr1).2.1
  have hdeg_xr2 : (I.filter (G.Adj (P.xs ⟨r₂.1, by omega⟩))).card = 3 := hPr2_0 ▸ (hsplit Pr2).2.1
  have hdeg_xp : (I.filter (G.Adj (P.xs ⟨p, by omega⟩))).card = 3 := hPrev_0 ▸ (hsplit Prev).2.1
  let X4 : Finset α := {P.xs ⟨0, by omega⟩, P.xs ⟨r₁.1, by omega⟩, P.xs ⟨r₂.1, by omega⟩, P.xs ⟨p, by omega⟩}
  have hX4_sub : X4 ⊆ S := by
    intro x hx; simp only [X4, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact P.hxs _
  have h01 : P.xs ⟨0, by omega⟩ ≠ P.xs ⟨r₁.1, by omega⟩ := fun h => by have := congrArg Fin.val (P.hxs_inj h); dsimp at this; omega
  have h02 : P.xs ⟨0, by omega⟩ ≠ P.xs ⟨r₂.1, by omega⟩ := fun h => by have := congrArg Fin.val (P.hxs_inj h); dsimp at this; omega
  have h0p : P.xs ⟨0, by omega⟩ ≠ P.xs ⟨p, by omega⟩ := fun h => by have := congrArg Fin.val (P.hxs_inj h); dsimp at this; omega
  have h12 : P.xs ⟨r₁.1, by omega⟩ ≠ P.xs ⟨r₂.1, by omega⟩ := fun h => by have := congrArg Fin.val (P.hxs_inj h); dsimp at this; omega
  have h1p : P.xs ⟨r₁.1, by omega⟩ ≠ P.xs ⟨p, by omega⟩ := fun h => by have := congrArg Fin.val (P.hxs_inj h); dsimp at this; omega
  have h2p : P.xs ⟨r₂.1, by omega⟩ ≠ P.xs ⟨p, by omega⟩ := fun h => by have := congrArg Fin.val (P.hxs_inj h); dsimp at this; omega
  have h0_not : P.xs ⟨0, by omega⟩ ∉ ({P.xs ⟨r₁.1, by omega⟩, P.xs ⟨r₂.1, by omega⟩, P.xs ⟨p, by omega⟩} : Finset α) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h); exact h01 h; exact h02 h; exact h0p h
  have h1_not : P.xs ⟨r₁.1, by omega⟩ ∉ ({P.xs ⟨r₂.1, by omega⟩, P.xs ⟨p, by omega⟩} : Finset α) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h); exact h12 h; exact h1p h
  have hX4_c : X4.card = 4 := by
    show (insert (P.xs ⟨0, by omega⟩) (insert (P.xs ⟨r₁.1, by omega⟩) {P.xs ⟨r₂.1, by omega⟩, P.xs ⟨p, by omega⟩}) : Finset α).card = 4
    rw [Finset.card_insert_of_notMem h0_not, Finset.card_insert_of_notMem h1_not, Finset.card_pair h2p]
  have hH4 := hHall X4 hX4_sub (by omega) (by omega)
  have hX4_in_Uim : I.filter (fun u => ∃ x ∈ X4, G.Adj x u) ⊆ Uim := by
    intro u hu
    have huI := (Finset.mem_filter.mp hu).1
    obtain ⟨x, hx4, hxu⟩ := (Finset.mem_filter.mp hu).2
    simp only [X4, Finset.mem_insert, Finset.mem_singleton] at hx4
    rcases hx4 with rfl | rfl | rfl | rfl
    · obtain ⟨j, rfl⟩ := hP_N0 u huI hxu; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
    · obtain ⟨j, hj⟩ := (hsplit Pr1).1 u huI (hPr1_0.symm ▸ hxu)
      rw [← hj]; dsimp [Pr1, biu_oddS_prefix_rev]; split_ifs <;> exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
    · obtain ⟨j, hj⟩ := (hsplit Pr2).1 u huI (hPr2_0.symm ▸ hxu)
      rw [← hj]; dsimp [Pr2, biu_oddS_prefix_rev]; split_ifs <;> exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
    · obtain ⟨j, hj⟩ := (hsplit Prev).1 u huI (hPrev_0.symm ▸ hxu)
      rw [← hj]; exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
  by_cases hp4 : p ≤ 4
  · have := Finset.card_le_card hX4_in_Uim; omega
  by_cases hp6 : p ≤ 6
  · -- Cases `p = 5` and `p = 6`: every `y ∈ S \ X4` has `deg_I(y) = 5`, contradicting `biu_oddS_xStar_forbid`
    have hsum_ge32 : 32 ≤ ∑ x ∈ S, (I.filter (G.Adj x)).card := by
      rw [biu_sum_deg_eq]
      have h1 : ∑ _u ∈ I, (4 : ℕ) ≤ ∑ u ∈ I, (S.filter (G.Adj u)).card := Finset.sum_le_sum (fun u hu => hdegI u hu)
      simp only [Finset.sum_const, smul_eq_mul, hIc] at h1; omega
    have hsum_X4 : ∑ x ∈ X4, (I.filter (G.Adj x)).card = 12 := by
      show ∑ x ∈ (insert (P.xs ⟨0, by omega⟩) (insert (P.xs ⟨r₁.1, by omega⟩)
        {P.xs ⟨r₂.1, by omega⟩, P.xs ⟨p, by omega⟩}) : Finset α), (I.filter (G.Adj x)).card = 12
      rw [Finset.sum_insert h0_not, Finset.sum_insert h1_not, Finset.sum_pair h2p,
        hdeg_x0, hdeg_xr1, hdeg_xr2, hdeg_xp]
      rfl
    have hall5 : ∀ y ∈ S \ X4, (I.filter (G.Adj y)).card = 5 := by
      have hsplit_sum := Finset.sum_sdiff hX4_sub (f := fun x => (I.filter (G.Adj x)).card)
      have hSX4_c : (S \ X4).card = 4 := by rw [Finset.card_sdiff_of_subset hX4_sub, hSc, hX4_c]
      intro y hy
      by_contra hne5
      have hlt5 : (I.filter (G.Adj y)).card ≤ 4 := by
        have := hdegS_le5 y (Finset.mem_sdiff.mp hy).1; omega
      have hsum_le : ∑ x ∈ S \ X4, (I.filter (G.Adj x)).card ≤ 19 := by
        rw [← Finset.add_sum_erase _ _ hy]
        have hrest : ∑ x ∈ (S \ X4).erase y, (I.filter (G.Adj x)).card ≤ ∑ _x ∈ (S \ X4).erase y, (5 : ℕ) :=
          Finset.sum_le_sum (fun x hx => hdegS_le5 x (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hx)).1)
        simp only [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hy, hSX4_c] at hrest; omega
      omega
    have hSX_pos : 0 < (S \ Xim).card := by rw [Finset.card_sdiff_of_subset hXim_sub, hSc, hXim_c]; omega
    obtain ⟨xStar, hxStar_mem⟩ := Finset.card_pos.mp hSX_pos
    have hxStarS : xStar ∈ S := (Finset.mem_sdiff.mp hxStar_mem).1
    have hxStar_out : ∀ i : Fin (p + 1), P.xs i ≠ xStar := fun i h =>
      (Finset.mem_sdiff.mp hxStar_mem).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩)
    have hxStar_not_X4 : xStar ∉ X4 := by
      simp only [X4, Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h | h | h) <;> exact hxStar_out _ h.symm
    have hdeg_xStar : (I.filter (G.Adj xStar)).card = 5 := hall5 xStar (Finset.mem_sdiff.mpr ⟨hxStarS, hxStar_not_X4⟩)
    have hxu : G.Adj xStar uStar := (huStar_allOut xStar hxStarS hxStar_out).symm
    obtain ⟨hn0, hnpm1, hnk, hnk1⟩ := biu_oddS_xStar_forbid hdisj hp3 P hmax hxStarS huStarI hxStar_out huStar_out hxu
    let A : Finset (Fin p) := Finset.univ.filter (fun j => j ∉ B)
    have hAc : A.card = p - 3 := by
      have hdisjAB : Disjoint A B := Finset.disjoint_left.mpr (fun j h1 h2 => (Finset.mem_filter.mp h1).2 h2)
      have hun : A ∪ B = Finset.univ := by
        ext j; simp only [Finset.mem_union, Finset.mem_univ, iff_true, A, Finset.mem_filter, true_and]
        exact em' (j ∈ B)
      have := Finset.card_union_of_disjoint hdisjAB
      rw [hun, Finset.card_fin, hBc3] at this; omega
    let Forb : Finset (Fin p) := Finset.univ.filter (fun k => ¬G.Adj xStar (P.us k))
    have h0F : (⟨0, by omega⟩ : Fin p) ∈ Forb := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn0⟩
    have hpm1F : (⟨p - 1, by omega⟩ : Fin p) ∈ Forb := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnpm1⟩
    have hAF : A ⊆ Forb := fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hnk k ((huStar_iff k).mpr (fun h => (Finset.mem_filter.mp hk).2 ((hB_def k).mpr h)))⟩
    have hstepF : ∀ (k : Fin p) (hk : k.1 + 1 < p), (⟨k.1 + 1, hk⟩ : Fin p) ∈ A → k ∈ Forb := fun k hk hA =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hnk1 k ((huStar_iff ⟨k.1 + 1, hk⟩).mpr (fun h => (Finset.mem_filter.mp hA).2 ((hB_def _).mpr h)))⟩
    have hForb_ge4 : 4 ≤ Forb.card := by
      have h0nA : (⟨0, by omega⟩ : Fin p) ∉ A := fun h => (Finset.mem_filter.mp h).2 h0B
      by_cases hp5 : p = 6
      · have hsub : insert (⟨0, by omega⟩ : Fin p) A ⊆ Forb := Finset.insert_subset h0F hAF
        have := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem h0nA, hAc] at this; omega
      · have hp_eq5 : p = 5 := by omega
        by_cases h4A : (⟨4, by omega⟩ : Fin p) ∈ A
        · by_cases h3A : (⟨3, by omega⟩ : Fin p) ∈ A
          · have h2F : (⟨2, by omega⟩ : Fin p) ∈ Forb := hstepF ⟨2, by omega⟩ (show (⟨2, by omega⟩ : Fin p).1 + 1 < p by dsimp; omega) h3A
            have h3F : (⟨3, by omega⟩ : Fin p) ∈ Forb := hAF h3A
            have h4F : (⟨4, by omega⟩ : Fin p) ∈ Forb := hAF h4A
            have hsub : ({⟨0, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩} : Finset (Fin p)) ⊆ Forb := by
              intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
              rcases hj with rfl | rfl | rfl | rfl <;> assumption
            have hc4 : ({⟨0, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩} : Finset (Fin p)).card = 4 := by
              rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
                  Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
                  Finset.card_pair (by simp [Fin.ext_iff])]
            exact hc4 ▸ Finset.card_le_card hsub
          · have h3F : (⟨3, by omega⟩ : Fin p) ∈ Forb := hstepF ⟨3, by omega⟩ (show (⟨3, by omega⟩ : Fin p).1 + 1 < p by dsimp; omega) h4A
            have hsub : insert (⟨0, by omega⟩ : Fin p) (insert (⟨3, by omega⟩ : Fin p) A) ⊆ Forb :=
              Finset.insert_subset h0F (Finset.insert_subset h3F hAF)
            have h0n : (⟨0, by omega⟩ : Fin p) ∉ insert (⟨3, by omega⟩ : Fin p) A := by
              simp only [Finset.mem_insert]; rintro (h | h)
              · have := congrArg Fin.val h; dsimp at this; omega
              · exact h0nA h
            have := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem h0n, Finset.card_insert_of_notMem h3A, hAc] at this; omega
        · have hsub : insert (⟨0, by omega⟩ : Fin p) (insert (⟨4, by omega⟩ : Fin p) A) ⊆ Forb :=
            Finset.insert_subset h0F (Finset.insert_subset ((Fin.ext (by dsimp; omega) : (⟨p - 1, by omega⟩ : Fin p) = ⟨4, by omega⟩) ▸ hpm1F) hAF)
          have h0n : (⟨0, by omega⟩ : Fin p) ∉ insert (⟨4, by omega⟩ : Fin p) A := by
            simp only [Finset.mem_insert]; rintro (h | h)
            · have := congrArg Fin.val h; dsimp at this; omega
            · exact h0nA h
          have := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem h0n, Finset.card_insert_of_notMem h4A, hAc] at this; omega
    have hNx_sub : I.filter (G.Adj xStar) ⊆ (I \ Uim) ∪ (Finset.univ \ Forb).image P.us := by
      intro u hu
      have huI := (Finset.mem_filter.mp hu).1
      have hxu' := (Finset.mem_filter.mp hu).2
      by_cases huU : u ∈ Uim
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp huU
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩)
        intro hkF; exact (Finset.mem_filter.mp hkF).2 hxu'
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨huI, huU⟩)
    have hle : (I.filter (G.Adj xStar)).card ≤ (I \ Uim).card + (Finset.univ \ Forb).card :=
      (Finset.card_le_card hNx_sub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _))
    have hIU_c : (I \ Uim).card = 8 - p := by rw [Finset.card_sdiff_of_subset hUim_sub, hIc, hUim_c]
    have hcompl_c : (Finset.univ \ Forb).card = p - Forb.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin]
    omega
  · -- Case `p = 7`: exact `N_I(X4)` yields `a ∈ {1..5}` and 16-path via `biu_oddS7_stitch` on `P` or `Prev`
    have hp_eq7 : p = 7 := by omega
    subst hp_eq7
    have huStar_Pr1 : ∀ j : Fin 7, Pr1.us j ≠ uStar := fun j => by
      dsimp [Pr1, biu_oddS_prefix_rev]; split_ifs <;> exact huStar_out _
    have huStar_Pr2 : ∀ j : Fin 7, Pr2.us j ≠ uStar := fun j => by
      dsimp [Pr2, biu_oddS_prefix_rev]; split_ifs <;> exact huStar_out _
    have huStar_Prev : ∀ j : Fin 7, Prev.us j ≠ uStar := fun j => huStar_out _
    have hPr1_iff := (hsplit Pr1).2.2.2 uStar huStarI huStar_Pr1 |>.2.2
    have hPr2_iff := (hsplit Pr2).2.2.2 uStar huStarI huStar_Pr2 |>.2.2
    have hPrev_iff := (hsplit Prev).2.2.2 uStar huStarI huStar_Prev |>.2.2
    have hxp_ur : ∀ r ∈ ({r₁, r₂} : Finset (Fin 7)), G.Adj (P.xs ⟨7, by omega⟩) (P.us ⟨r.1 - 1, by omega⟩) := by
      intro r hr
      have hr1 : 1 ≤ r.1 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl <;> omega
      have hrB : r ∈ B := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl <;> assumption
      let j : Fin 7 := ⟨7 - r.1, by omega⟩
      have hju : Prev.us j = P.us ⟨r.1 - 1, by omega⟩ := congrArg P.us (Fin.ext (by dsimp [Prev, biu_oddS_rev, j]; omega))
      have hjx : Prev.xs ⟨j.1, by omega⟩ = P.xs ⟨r.1, by omega⟩ := congrArg P.xs (Fin.ext (by dsimp [Prev, biu_oddS_rev, j]; omega))
      have hiff := hPrev_iff j
      rw [hPrev_0, hju, hjx] at hiff
      by_contra hna
      have hu_adj : G.Adj uStar (P.xs ⟨r.1, by omega⟩) := hiff.mpr hna
      exact (huStar_iff r).mp hu_adj ((hB_def r).mp hrB)
    let J : Finset (Fin 7) := {⟨0, by omega⟩, ⟨r₁.1 - 1, by omega⟩, r₁, ⟨r₂.1 - 1, by omega⟩, r₂, ⟨6, by omega⟩}
    have hN4_sub_J : I.filter (fun u => ∃ x ∈ X4, G.Adj x u) ⊆ J.image P.us := by
      intro u hu
      have huI := (Finset.mem_filter.mp hu).1
      obtain ⟨x, hx4, hxu⟩ := (Finset.mem_filter.mp hu).2
      have huU : u ∈ Uim := hX4_in_Uim hu
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp huU
      refine Finset.mem_image.mpr ⟨s, ?_, rfl⟩
      simp only [J, Finset.mem_insert, Finset.mem_singleton]
      simp only [X4, Finset.mem_insert, Finset.mem_singleton] at hx4
      rcases hx4 with rfl | rfl | rfl | rfl
      · have hsB : s ∈ B := (hB_def s).mpr hxu
        rw [hBeq] at hsB; simp only [Finset.mem_insert, Finset.mem_singleton] at hsB
        rcases hsB with h | h | h
        · left; exact h
        · right; right; left; exact h
        · right; right; right; right; left; exact h
      · by_cases hsr1 : s.1 < r₁.1
        · let j : Fin 7 := ⟨r₁.1 - 1 - s.1, by omega⟩
          have hju : Pr1.us j = P.us s := by
            simp only [Pr1, biu_oddS_prefix_rev, j, show r₁.1 - 1 - s.1 < r₁.1 by omega, ↓reduceDIte]
            exact congrArg P.us (Fin.ext (by dsimp; omega))
          have hjx : Pr1.xs ⟨j.1, by omega⟩ = P.xs ⟨s.1 + 1, by omega⟩ := by
            simp only [Pr1, biu_oddS_prefix_rev, j, show r₁.1 - 1 - s.1 ≤ r₁.1 by omega, ↓reduceDIte]
            exact congrArg P.xs (Fin.ext (by dsimp; omega))
          have hna : ¬G.Adj uStar (P.xs ⟨s.1 + 1, by omega⟩) := by
            have := hPr1_iff j; rw [hPr1_0, hju, hjx] at this; exact fun h => this.mp h hxu
          have hs1B : (⟨s.1 + 1, by omega⟩ : Fin 7) ∈ B := by
            by_contra hnb; exact hna ((huStar_iff ⟨s.1 + 1, by omega⟩).mpr (fun h => hnb ((hB_def _).mpr h)))
          rw [hBeq] at hs1B; simp only [Finset.mem_insert, Finset.mem_singleton] at hs1B
          rcases hs1B with h0 | h1 | h2
          · have := congrArg Fin.val h0; dsimp at this; omega
          · right; left; exact Fin.ext (by have := congrArg Fin.val h1; dsimp at this ⊢; omega)
          · have := congrArg Fin.val h2; dsimp at this; omega
        · have hju : Pr1.us s = P.us s := by simp only [Pr1, biu_oddS_prefix_rev, hsr1, ↓reduceDIte]
          by_cases hseq : s = r₁
          · right; right; left; exact hseq
          · have hjx : Pr1.xs ⟨s.1, by omega⟩ = P.xs ⟨s.1, by omega⟩ := by
              have : s.1 ≠ r₁.1 := fun h => hseq (Fin.ext h)
              simp only [Pr1, biu_oddS_prefix_rev, show ¬(s.1 ≤ r₁.1) by omega, ↓reduceDIte]
            have hna : ¬G.Adj uStar (P.xs ⟨s.1, by omega⟩) := by
              have := hPr1_iff s; rw [hPr1_0, hju, hjx] at this; exact fun h => this.mp h hxu
            have hsB : s ∈ B := by
              by_contra hnb; exact hna ((huStar_iff s).mpr (fun h => hnb ((hB_def _).mpr h)))
            rw [hBeq] at hsB; simp only [Finset.mem_insert, Finset.mem_singleton] at hsB
            rcases hsB with h0 | h1 | h2
            · left; exact h0
            · right; right; left; exact h1
            · right; right; right; right; left; exact h2
      · by_cases hsr2 : s.1 < r₂.1
        · let j : Fin 7 := ⟨r₂.1 - 1 - s.1, by omega⟩
          have hju : Pr2.us j = P.us s := by
            simp only [Pr2, biu_oddS_prefix_rev, j, show r₂.1 - 1 - s.1 < r₂.1 by omega, ↓reduceDIte]
            exact congrArg P.us (Fin.ext (by dsimp; omega))
          have hjx : Pr2.xs ⟨j.1, by omega⟩ = P.xs ⟨s.1 + 1, by omega⟩ := by
            simp only [Pr2, biu_oddS_prefix_rev, j, show r₂.1 - 1 - s.1 ≤ r₂.1 by omega, ↓reduceDIte]
            exact congrArg P.xs (Fin.ext (by dsimp; omega))
          have hna : ¬G.Adj uStar (P.xs ⟨s.1 + 1, by omega⟩) := by
            have := hPr2_iff j; rw [hPr2_0, hju, hjx] at this; exact fun h => this.mp h hxu
          have hs1B : (⟨s.1 + 1, by omega⟩ : Fin 7) ∈ B := by
            by_contra hnb; exact hna ((huStar_iff ⟨s.1 + 1, by omega⟩).mpr (fun h => hnb ((hB_def _).mpr h)))
          rw [hBeq] at hs1B; simp only [Finset.mem_insert, Finset.mem_singleton] at hs1B
          rcases hs1B with h0 | h1 | h2
          · have := congrArg Fin.val h0; dsimp at this; omega
          · right; left; exact Fin.ext (by have := congrArg Fin.val h1; dsimp at this ⊢; omega)
          · right; right; right; left; exact Fin.ext (by have := congrArg Fin.val h2; dsimp at this ⊢; omega)
        · have hju : Pr2.us s = P.us s := by simp only [Pr2, biu_oddS_prefix_rev, hsr2, ↓reduceDIte]
          by_cases hseq : s = r₂
          · right; right; right; right; left; exact hseq
          · have hjx : Pr2.xs ⟨s.1, by omega⟩ = P.xs ⟨s.1, by omega⟩ := by
              have : s.1 ≠ r₂.1 := fun h => hseq (Fin.ext h)
              simp only [Pr2, biu_oddS_prefix_rev, show ¬(s.1 ≤ r₂.1) by omega, ↓reduceDIte]
            have hna : ¬G.Adj uStar (P.xs ⟨s.1, by omega⟩) := by
              have := hPr2_iff s; rw [hPr2_0, hju, hjx] at this; exact fun h => this.mp h hxu
            have hsB : s ∈ B := by
              by_contra hnb; exact hna ((huStar_iff s).mpr (fun h => hnb ((hB_def _).mpr h)))
            rw [hBeq] at hsB; simp only [Finset.mem_insert, Finset.mem_singleton] at hsB
            rcases hsB with h0 | h1 | h2
            · left; exact h0
            · right; right; left; exact h1
            · right; right; right; right; left; exact h2
      · by_cases hs6 : s.1 = 6
        · right; right; right; right; right; exact Fin.ext hs6
        · let j : Fin 7 := ⟨6 - s.1, by omega⟩
          have hju : Prev.us j = P.us s := congrArg P.us (Fin.ext (by dsimp [Prev, biu_oddS_rev, j]; omega))
          have hjx : Prev.xs ⟨j.1, by omega⟩ = P.xs ⟨s.1 + 1, by omega⟩ :=
            congrArg P.xs (Fin.ext (by dsimp [Prev, biu_oddS_rev, j]; omega))
          have hna : ¬G.Adj uStar (P.xs ⟨s.1 + 1, by omega⟩) := by
            have := hPrev_iff j; rw [hPrev_0, hju, hjx] at this; exact fun h => this.mp h hxu
          have hs1B : (⟨s.1 + 1, by omega⟩ : Fin 7) ∈ B := by
            by_contra hnb; exact hna ((huStar_iff ⟨s.1 + 1, by omega⟩).mpr (fun h => hnb ((hB_def _).mpr h)))
          rw [hBeq] at hs1B; simp only [Finset.mem_insert, Finset.mem_singleton] at hs1B
          rcases hs1B with h0 | h1 | h2
          · have := congrArg Fin.val h0; dsimp at this; omega
          · right; left; exact Fin.ext (by have := congrArg Fin.val h1; dsimp at this ⊢; omega)
          · right; right; right; left; exact Fin.ext (by have := congrArg Fin.val h2; dsimp at this ⊢; omega)
    have hJc_ge5 : 5 ≤ J.card := by
      have := (Finset.card_le_card hN4_sub_J).trans Finset.card_image_le; omega
    have hJc_le6 : J.card ≤ 6 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
          ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)) 1)) 1)) 1)
    have hcompl_pos : 0 < (Finset.univ \ J).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin]; omega
    obtain ⟨a, ha_mem⟩ := Finset.card_pos.mp hcompl_pos
    have ha_notJ : a ∉ J := (Finset.mem_sdiff.mp ha_mem).2
    have ha_ne0 : a.1 ≠ 0 := fun h => ha_notJ (by simp only [J, Finset.mem_insert, Finset.mem_singleton]; left; exact Fin.ext h)
    have ha_ne6 : a.1 ≠ 6 := fun h => ha_notJ (by simp only [J, Finset.mem_insert, Finset.mem_singleton]; right; right; right; right; right; exact Fin.ext h)
    have ha_ne_r1 : a.1 ≠ r₁.1 := fun h => ha_notJ (by simp only [J, Finset.mem_insert, Finset.mem_singleton]; right; right; left; exact Fin.ext h)
    have ha_ne_r2 : a.1 ≠ r₂.1 := fun h => ha_notJ (by simp only [J, Finset.mem_insert, Finset.mem_singleton]; right; right; right; right; left; exact Fin.ext h)
    have ha_ne_r1m : a.1 ≠ r₁.1 - 1 := fun h => ha_notJ (by simp only [J, Finset.mem_insert, Finset.mem_singleton]; right; left; exact Fin.ext h)
    have ha_ne_r2m : a.1 ≠ r₂.1 - 1 := fun h => ha_notJ (by simp only [J, Finset.mem_insert, Finset.mem_singleton]; right; right; right; left; exact Fin.ext h)
    have hnot_12 : ¬(r₁.1 = 1 ∧ r₂.1 = 2) := by
      rintro ⟨h1, h2⟩
      have hsub : J ⊆ {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨6, by omega⟩} := by
        intro s hs; simp only [J, Finset.mem_insert, Finset.mem_singleton] at hs ⊢
        rcases hs with h | h | h | h | h | h
        · left; exact h
        · left; rw [h]; exact Fin.ext (by dsimp; omega)
        · right; left; rw [h]; exact Fin.ext (by dsimp; omega)
        · right; left; rw [h]; exact Fin.ext (by dsimp; omega)
        · right; right; left; rw [h]; exact Fin.ext (by dsimp; omega)
        · right; right; right; exact h
      have hle4 : ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨6, by omega⟩} : Finset (Fin 7)).card ≤ 4 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans
          (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)) 1)
      have := (Finset.card_le_card hsub).trans hle4; omega
    have hnot_16 : ¬(r₁.1 = 1 ∧ r₂.1 = 6) := by
      rintro ⟨h1, h2⟩
      have hsub : J ⊆ {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩} := by
        intro s hs; simp only [J, Finset.mem_insert, Finset.mem_singleton] at hs ⊢
        rcases hs with h | h | h | h | h | h
        · left; exact h
        · left; rw [h]; exact Fin.ext (by dsimp; omega)
        · right; left; rw [h]; exact Fin.ext (by dsimp; omega)
        · right; right; left; rw [h]; exact Fin.ext (by dsimp; omega)
        · right; right; right; rw [h]; exact Fin.ext (by dsimp; omega)
        · right; right; right; exact h
      have hle4 : ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩} : Finset (Fin 7)).card ≤ 4 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans
          (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)) 1)
      have := (Finset.card_le_card hsub).trans hle4; omega
    have hnot_56 : ¬(r₁.1 = 5 ∧ r₂.1 = 6) := by
      rintro ⟨h1, h2⟩
      have hsub : J ⊆ {⟨0, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩} := by
        intro s hs; simp only [J, Finset.mem_insert, Finset.mem_singleton] at hs ⊢
        rcases hs with h | h | h | h | h | h
        · left; exact h
        · right; left; rw [h]; exact Fin.ext (by dsimp; omega)
        · right; right; left; rw [h]; exact Fin.ext (by dsimp; omega)
        · right; right; left; rw [h]; exact Fin.ext (by dsimp; omega)
        · right; right; right; rw [h]; exact Fin.ext (by dsimp; omega)
        · right; right; right; exact h
      have hle4 : ({⟨0, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩} : Finset (Fin 7)).card ≤ 4 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans
          (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)) 1)
      have := (Finset.card_le_card hsub).trans hle4; omega
    have huStar_of_notB : ∀ j : Fin 7, j.1 ≠ 0 → j.1 ≠ r₁.1 → j.1 ≠ r₂.1 → G.Adj uStar (P.xs ⟨j.1, by omega⟩) := by
      intro j h0 h1 h2
      refine (huStar_iff j).mpr (fun hadj => ?_)
      have hjB : j ∈ B := (hB_def j).mpr hadj
      rw [hBeq] at hjB; simp only [Finset.mem_insert, Finset.mem_singleton] at hjB
      rcases hjB with h | h | h
      · exact h0 (congrArg Fin.val h)
      · exact h1 (congrArg Fin.val h)
      · exact h2 (congrArg Fin.val h)
    by_cases hc1 : 2 ≤ r₁.1 ∧ r₁.1 < a.1
    · obtain ⟨L, hnd, hch, hlen⟩ := biu_oddS7_stitch hdisj P huStarI huStar_out
        hc1.1 hc1.2 (by omega)
        (huStar_of_notB ⟨r₁.1 - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega))
        (huStar_of_notB ⟨a.1 + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega))
        (hxp_ur r₁ (Finset.mem_insert_self _ _))
      have := hmax L hnd hch; omega
    · by_cases hc2 : r₁.1 = 1 ∧ 3 ≤ r₂.1 ∧ r₂.1 < a.1
      · obtain ⟨L, hnd, hch, hlen⟩ := biu_oddS7_stitch hdisj P huStarI huStar_out
          (by omega : 2 ≤ r₂.1) hc2.2.2 (by omega)
          (huStar_of_notB ⟨r₂.1 - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega))
          (huStar_of_notB ⟨a.1 + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega))
          (hxp_ur r₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        have := hmax L hnd hch; omega
      · by_cases hc3 : r₂.1 ≤ 5 ∧ a.1 < r₂.1
        · let r' : Fin 7 := ⟨7 - r₂.1, by omega⟩
          let a' : Fin 7 := ⟨6 - a.1, by omega⟩
          have h1 : G.Adj uStar (Prev.xs ⟨r'.1 - 1, by omega⟩) := by
            have hidx : Prev.xs ⟨r'.1 - 1, by omega⟩ = P.xs ⟨r₂.1 + 1, by omega⟩ :=
              congrArg P.xs (Fin.ext (by dsimp [Prev, biu_oddS_rev, r']; omega))
            rw [hidx]; exact huStar_of_notB ⟨r₂.1 + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
          have h2 : G.Adj uStar (Prev.xs ⟨a'.1 + 1, by omega⟩) := by
            have hidx : Prev.xs ⟨a'.1 + 1, by omega⟩ = P.xs ⟨a.1, by omega⟩ :=
              congrArg P.xs (Fin.ext (by dsimp [Prev, biu_oddS_rev, a']; omega))
            rw [hidx]; exact huStar_of_notB a ha_ne0 ha_ne_r1 ha_ne_r2
          have h3 : G.Adj (Prev.xs ⟨7, by omega⟩) (Prev.us ⟨r'.1 - 1, by omega⟩) := by
            have hx : Prev.xs ⟨7, by omega⟩ = P.xs ⟨0, by omega⟩ :=
              congrArg P.xs (Fin.ext (by simp))
            have hu : Prev.us ⟨r'.1 - 1, by omega⟩ = P.us r₂ :=
              congrArg P.us (Fin.ext (by dsimp [Prev, biu_oddS_rev, r']; omega))
            rw [hx, hu]; exact (hB_def r₂).mp hr₂B
          obtain ⟨L, hnd, hch, hlen⟩ := biu_oddS7_stitch hdisj Prev huStarI huStar_Prev
            (by dsimp [r']; omega) (by dsimp [r', a']; omega) (by dsimp [a']; omega) h1 h2 h3
          have := hmax L hnd hch; omega
        · -- Remaining case: `r₂ = 6`, `r₁ ∈ {3, 4}`, `a < r₁` → `Prev` with `r' = 7 - r₁, a' = 6 - a`
          have hr2_6 : r₂.1 = 6 := by omega
          have hr1_ge3 : 3 ≤ r₁.1 := by omega
          have hr1_le4 : r₁.1 ≤ 4 := by omega
          have ha_lt_r1 : a.1 < r₁.1 := by omega
          let r' : Fin 7 := ⟨7 - r₁.1, by omega⟩
          let a' : Fin 7 := ⟨6 - a.1, by omega⟩
          have h1 : G.Adj uStar (Prev.xs ⟨r'.1 - 1, by omega⟩) := by
            have hidx : Prev.xs ⟨r'.1 - 1, by omega⟩ = P.xs ⟨r₁.1 + 1, by omega⟩ :=
              congrArg P.xs (Fin.ext (by dsimp [Prev, biu_oddS_rev, r']; omega))
            rw [hidx]; exact huStar_of_notB ⟨r₁.1 + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
          have h2 : G.Adj uStar (Prev.xs ⟨a'.1 + 1, by omega⟩) := by
            have hidx : Prev.xs ⟨a'.1 + 1, by omega⟩ = P.xs ⟨a.1, by omega⟩ :=
              congrArg P.xs (Fin.ext (by dsimp [Prev, biu_oddS_rev, a']; omega))
            rw [hidx]; exact huStar_of_notB a ha_ne0 ha_ne_r1 ha_ne_r2
          have h3 : G.Adj (Prev.xs ⟨7, by omega⟩) (Prev.us ⟨r'.1 - 1, by omega⟩) := by
            have hx : Prev.xs ⟨7, by omega⟩ = P.xs ⟨0, by omega⟩ :=
              congrArg P.xs (Fin.ext (by simp))
            have hu : Prev.us ⟨r'.1 - 1, by omega⟩ = P.us r₁ :=
              congrArg P.us (Fin.ext (by dsimp [Prev, biu_oddS_rev, r']; omega))
            rw [hx, hu]; exact (hB_def r₁).mp hr₁B
          obtain ⟨L, hnd, hch, hlen⟩ := biu_oddS7_stitch hdisj Prev huStarI huStar_Prev
            (by dsimp [r']; omega) (by dsimp [r', a']; omega) (by dsimp [a']; omega) h1 h2 h3
          have := hmax L hnd hch; omega

/-! #### Section 3c: Longest-Path Bipartite Dirac — Case 3 (`|P| = 2p + 1 ≤ 15`, ends in `I`) and Assembly -/

omit [Fintype α] [DecidableEq α] in
private lemma biu_oddI_prepend {G : SimpleGraph α} {S I : Finset α} {p : ℕ}
    (hdisj : Disjoint S I) (P : OddIAltPath G S I p)
    {x : α} (hxS : x ∈ S) (hx_out : ∀ i : Fin p, P.xs i ≠ x)
    (hadj : G.Adj x (P.us ⟨0, by omega⟩)) :
    ∃ L : List α, L.Nodup ∧ L.IsChain (BipAdj G S I) ∧ L.length = 2 * p + 2 := by
  let seq : Fin (2 * p + 2) → α := fun i =>
    if _ : i.1 = 0 then x
    else if _ : i.1 % 2 = 1 then P.us ⟨(i.1 - 1) / 2, by omega⟩
    else P.xs ⟨(i.1 - 1) / 2, by omega⟩
  refine biu_altPath_of_fn seq (fun i j hij => ?_) (fun i hi => ?_)
  · by_cases hi0 : i.1 = 0 <;> by_cases hj0 : j.1 = 0
    · exact Fin.ext (by omega)
    · simp only [seq, hi0, hj0, ↓reduceDIte] at hij
      by_cases hj1 : j.1 % 2 = 1
      · simp only [hj1, ↓reduceDIte] at hij
        exact (Finset.disjoint_left.mp hdisj hxS (hij.symm ▸ P.hus _)).elim
      · simp only [hj1, ↓reduceDIte] at hij
        exact (hx_out _ hij.symm).elim
    · simp only [seq, hi0, hj0, ↓reduceDIte] at hij
      by_cases hi1 : i.1 % 2 = 1
      · simp only [hi1, ↓reduceDIte] at hij
        exact (Finset.disjoint_left.mp hdisj hxS (hij ▸ P.hus _)).elim
      · simp only [hi1, ↓reduceDIte] at hij
        exact (hx_out _ hij).elim
    · simp only [seq, hi0, hj0, ↓reduceDIte] at hij
      by_cases hi1 : i.1 % 2 = 1 <;> by_cases hj1 : j.1 % 2 = 1
      · simp only [hi1, hj1, ↓reduceDIte] at hij
        have := congrArg Fin.val (P.hus_inj hij); dsimp at this; exact Fin.ext (by omega)
      · simp only [hi1, hj1, ↓reduceDIte] at hij
        exact (Finset.disjoint_left.mp hdisj (P.hxs _) (hij.symm ▸ P.hus _)).elim
      · simp only [hi1, hj1, ↓reduceDIte] at hij
        exact (Finset.disjoint_left.mp hdisj (P.hxs _) (hij ▸ P.hus _)).elim
      · simp only [hi1, hj1, ↓reduceDIte] at hij
        have := congrArg Fin.val (P.hxs_inj hij); dsimp at this; exact Fin.ext (by omega)
  · by_cases hi0 : i = 0
    · subst hi0
      simp only [seq, ↓reduceDIte, show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) % 2 = 1 by omega]
      exact biu_bipAdj_SI hxS (P.hus _) hadj
    · by_cases hi1 : i % 2 = 1
      · simp only [seq, hi0, hi1, show i + 1 ≠ 0 by omega, show (i + 1) % 2 ≠ 1 by omega, ↓reduceDIte]
        have hfin : (⟨(i + 1 - 1) / 2, by omega⟩ : Fin p) = ⟨(i - 1) / 2, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hfin]
        exact biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hfg ⟨(i - 1) / 2, by omega⟩)
      · simp only [seq, hi0, hi1, show i + 1 ≠ 0 by omega, show (i + 1) % 2 = 1 by omega, ↓reduceDIte]
        have hfin : (⟨(i + 1 - 1) / 2, by omega⟩ : Fin (p + 1)) = ⟨(i - 1) / 2 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hfin]
        exact biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hgf ⟨(i - 1) / 2, by omega⟩)

/-- Reversing an `OddIAltPath`. -/
private def biu_oddI_rev {G : SimpleGraph α} {S I : Finset α} {p : ℕ}
    (P : OddIAltPath G S I p) : OddIAltPath G S I p where
  us i := P.us ⟨p - i.1, by omega⟩
  xs i := P.xs ⟨p - 1 - i.1, by omega⟩
  hus _ := P.hus _
  hxs _ := P.hxs _
  hus_inj i j h := by have := congrArg Fin.val (P.hus_inj h); dsimp at this; exact Fin.ext (by omega)
  hxs_inj i j h := by have := congrArg Fin.val (P.hxs_inj h); dsimp at this; exact Fin.ext (by omega)
  hfg i := by
    have h1 : (⟨p - i.1, by omega⟩ : Fin (p + 1)) = ⟨(p - 1 - i.1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [h1]; exact (P.hgf ⟨p - 1 - i.1, by omega⟩).symm
  hgf i := by
    have h1 : (⟨p - (i.1 + 1), by omega⟩ : Fin (p + 1)) = ⟨p - 1 - i.1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [h1]; exact (P.hfg ⟨p - 1 - i.1, by omega⟩).symm

omit [Fintype α] [DecidableEq α] in
private lemma biu_oddI_append {G : SimpleGraph α} {S I : Finset α} {p : ℕ}
    (hdisj : Disjoint S I) (P : OddIAltPath G S I p)
    {x : α} (hxS : x ∈ S) (hx_out : ∀ i : Fin p, P.xs i ≠ x)
    (hadj : G.Adj (P.us ⟨p, by omega⟩) x) :
    ∃ L : List α, L.Nodup ∧ L.IsChain (BipAdj G S I) ∧ L.length = 2 * p + 2 := by
  have hout : ∀ i : Fin p, (biu_oddI_rev P).xs i ≠ x := fun i => hx_out _
  have h0 : (biu_oddI_rev P).us ⟨0, by omega⟩ = P.us ⟨p, by omega⟩ := congrArg P.us (Fin.ext (by simp))
  exact biu_oddI_prepend hdisj (biu_oddI_rev P) hxS hout (h0.symm ▸ hadj.symm)

/-- Prefix reversal of `OddIAltPath` at `r : Fin p` (`1 ≤ r`) via chord `P.us 0 ~ P.xs r`. -/
private def biu_oddI_prefix_rev {G : SimpleGraph α} {S I : Finset α} {p : ℕ}
    (P : OddIAltPath G S I p) (r : Fin p) (_hr : 1 ≤ r.1)
    (hadj : G.Adj (P.us ⟨0, by omega⟩) (P.xs r)) : OddIAltPath G S I p where
  us i := if _ : i.1 ≤ r.1 then P.us ⟨r.1 - i.1, by omega⟩ else P.us i
  xs i := if _ : i.1 < r.1 then P.xs ⟨r.1 - 1 - i.1, by omega⟩ else P.xs i
  hus i := by split_ifs <;> exact P.hus _
  hxs i := by split_ifs <;> exact P.hxs _
  hus_inj i j h := by
    by_cases hi : i.1 ≤ r.1 <;> by_cases hj : j.1 ≤ r.1
    · simp only [hi, hj, ↓reduceDIte] at h
      have := congrArg Fin.val (P.hus_inj h); dsimp at this; exact Fin.ext (by omega)
    · simp only [hi, hj, ↓reduceDIte] at h
      have := congrArg Fin.val (P.hus_inj h); dsimp at this; omega
    · simp only [hi, hj, ↓reduceDIte] at h
      have := congrArg Fin.val (P.hus_inj h); dsimp at this; omega
    · simp only [hi, hj, ↓reduceDIte] at h
      exact P.hus_inj h
  hxs_inj i j h := by
    by_cases hi : i.1 < r.1 <;> by_cases hj : j.1 < r.1
    · simp only [hi, hj, ↓reduceDIte] at h
      have := congrArg Fin.val (P.hxs_inj h); dsimp at this; exact Fin.ext (by omega)
    · simp only [hi, hj, ↓reduceDIte] at h
      have := congrArg Fin.val (P.hxs_inj h); dsimp at this; omega
    · simp only [hi, hj, ↓reduceDIte] at h
      have := congrArg Fin.val (P.hxs_inj h); dsimp at this; omega
    · simp only [hi, hj, ↓reduceDIte] at h
      exact P.hxs_inj h
  hfg i := by
    by_cases hilt : i.1 < r.1
    · simp only [hilt, show i.1 ≤ r.1 by omega, ↓reduceDIte]
      have h1 : (⟨r.1 - i.1, by omega⟩ : Fin (p + 1)) = ⟨(r.1 - 1 - i.1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [h1]; exact (P.hgf ⟨r.1 - 1 - i.1, by omega⟩).symm
    · by_cases hieq : i.1 = r.1
      · simp only [hilt, show i.1 ≤ r.1 by omega, ↓reduceDIte]
        have h1 : (⟨r.1 - i.1, by omega⟩ : Fin (p + 1)) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
        have h2 : i = r := Fin.ext hieq
        rw [h1, h2]; exact hadj
      · simp only [hilt, show ¬(i.1 ≤ r.1) by omega, ↓reduceDIte]
        exact P.hfg i
  hgf i := by
    by_cases hilt : i.1 < r.1
    · simp only [hilt, show i.1 + 1 ≤ r.1 by omega, ↓reduceDIte]
      have h1 : (⟨r.1 - (i.1 + 1), by omega⟩ : Fin (p + 1)) = ⟨r.1 - 1 - i.1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [h1]; exact (P.hfg ⟨r.1 - 1 - i.1, by omega⟩).symm
    · simp only [hilt, show ¬(i.1 + 1 ≤ r.1) by omega, ↓reduceDIte]
      exact P.hgf i

omit [Fintype α] in
/-- Maximal `OddIAltPath` dichotomy: `4 ≤ p`, `deg_S(us 0) = 4`, and every outside `x ∈ S \ P`
hits all of `I \ P` and exactly `{us j | us 0 ≁ xs j}`. -/
private lemma biu_k4_m8_lp_oddI_split {G : SimpleGraph α} {S I : Finset α} {p : ℕ}
    (hdisj : Disjoint S I) (_hSc : S.card = 8) (hIc : I.card = 8)
    (hdegI : open scoped Classical in ∀ u ∈ I, 4 ≤ (S.filter (G.Adj u)).card)
    (hdegS_ge3 : open scoped Classical in ∀ x ∈ S, 3 ≤ (I.filter (G.Adj x)).card)
    (hp7 : p ≤ 7) (Q : OddIAltPath G S I p)
    (hmax : ∀ L : List α, L.Nodup → L.IsChain (BipAdj G S I) → L.length ≤ 2 * p + 1) :
    (∀ x ∈ S, G.Adj (Q.us ⟨0, by omega⟩) x → ∃ j : Fin p, Q.xs j = x) ∧
    4 ≤ p ∧
    ∀ x ∈ S, (∀ j : Fin p, Q.xs j ≠ x) →
      (¬G.Adj x (Q.us ⟨p, by omega⟩)) ∧
      (∀ u ∈ I, (∀ i : Fin (p + 1), Q.us i ≠ u) → G.Adj x u) ∧
      (∀ j : Fin p, G.Adj x (Q.us ⟨j.1, by omega⟩) ↔ ¬G.Adj (Q.us ⟨0, by omega⟩) (Q.xs j)) := by
  classical
  let Xim := Finset.univ.image Q.xs
  let Uim := Finset.univ.image Q.us
  have hXim_sub : Xim ⊆ S := fun x hx => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact Q.hxs i
  have hUim_sub : Uim ⊆ I := fun u hu => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu; exact Q.hus i
  have hXim_c : Xim.card = p := by rw [Finset.card_image_of_injective _ Q.hxs_inj, Finset.card_fin]
  have hUim_c : Uim.card = p + 1 := by rw [Finset.card_image_of_injective _ Q.hus_inj, Finset.card_fin]
  have hN0 : ∀ x ∈ S, G.Adj (Q.us ⟨0, by omega⟩) x → ∃ j : Fin p, Q.xs j = x := by
    intro x hxS hadj
    by_contra hnot; push Not at hnot
    obtain ⟨L, hnd, hch, hlen⟩ := biu_oddI_prepend hdisj Q hxS hnot hadj.symm
    have := hmax L hnd hch; omega
  let CQ : Finset (Fin p) := Finset.univ.filter (fun j => G.Adj (Q.us ⟨0, by omega⟩) (Q.xs j))
  have hCQ_card : CQ.card = (S.filter (G.Adj (Q.us ⟨0, by omega⟩))).card := by
    refine Finset.card_bij (fun j _ => Q.xs j)
      (fun j hj => Finset.mem_filter.mpr ⟨Q.hxs j, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h => Q.hxs_inj h)
      (fun x hx => by
        obtain ⟨j, rfl⟩ := hN0 x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩, rfl⟩)
  have hCQ_ge4 : 4 ≤ CQ.card := by have := hdegI _ (Q.hus ⟨0, by omega⟩); omega
  have hp4 : 4 ≤ p := by
    have : CQ.card ≤ p := (Finset.card_le_univ _).trans (by simp)
    omega
  refine ⟨hN0, hp4, fun x hxS hx_out => ?_⟩
  have hno_end : ¬G.Adj x (Q.us ⟨p, by omega⟩) := by
    intro hadj
    obtain ⟨L, hnd, hch, hlen⟩ := biu_oddI_append hdisj Q hxS hx_out hadj.symm
    have := hmax L hnd hch; omega
  have hno_cross : ∀ j : Fin p, ¬(G.Adj (Q.us ⟨0, by omega⟩) (Q.xs j) ∧ G.Adj x (Q.us ⟨j.1, by omega⟩)) := by
    intro j ⟨h1, h2⟩
    by_cases hj0 : j.1 = 0
    · have hj_eq : (⟨j.1, by omega⟩ : Fin (p + 1)) = ⟨0, by omega⟩ := Fin.ext hj0
      obtain ⟨L, hnd, hch, hlen⟩ := biu_oddI_prepend hdisj Q hxS hx_out (hj_eq ▸ h2)
      have := hmax L hnd hch; omega
    · let Qj := biu_oddI_prefix_rev Q j (by omega) h1
      have hQj0 : Qj.us ⟨0, by omega⟩ = Q.us ⟨j.1, by omega⟩ := by
        simp only [Qj, biu_oddI_prefix_rev, Nat.zero_le, ↓reduceDIte, Nat.sub_zero]
      have hQj_out : ∀ r, Qj.xs r ≠ x := fun r => by
        dsimp [Qj, biu_oddI_prefix_rev]; split_ifs <;> exact hx_out _
      obtain ⟨L, hnd, hch, hlen⟩ := biu_oddI_prepend hdisj Qj hxS hQj_out (hQj0.symm ▸ h2)
      have := hmax L hnd hch; omega
  let AQ : Finset (Fin p) := Finset.univ.filter (fun j => G.Adj x (Q.us ⟨j.1, by omega⟩))
  have hdisjCA : Disjoint CQ AQ := Finset.disjoint_left.mpr (fun j h1 h2 =>
    hno_cross j ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩)
  have hNx_sub : I.filter (G.Adj x) ⊆ (I \ Uim) ∪ AQ.image (fun j : Fin p => Q.us ⟨j.1, by omega⟩) := by
    intro u hu
    have huI := (Finset.mem_filter.mp hu).1
    have hxu := (Finset.mem_filter.mp hu).2
    by_cases huU : u ∈ Uim
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp huU
      have hip : i.1 < p := by
        by_contra hge
        have hi_eq : i = ⟨p, by omega⟩ := Fin.ext (by dsimp; omega)
        exact hno_end (hi_eq ▸ hxu)
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨⟨i.1, hip⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxu⟩, rfl⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨huI, huU⟩)
  have hIU_c : (I \ Uim).card = 7 - p := by rw [Finset.card_sdiff_of_subset hUim_sub, hIc, hUim_c]; omega
  have hdisj_rhs : Disjoint (I \ Uim) (AQ.image (fun j : Fin p => Q.us ⟨j.1, by omega⟩)) :=
    Finset.disjoint_left.mpr (fun u h1 h2 => by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h2
      exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_image.mpr ⟨⟨j.1, by omega⟩, Finset.mem_univ _, rfl⟩))
  have hAQ_im_c : (AQ.image (fun j : Fin p => Q.us ⟨j.1, by omega⟩)).card = AQ.card :=
    Finset.card_image_of_injective _ (fun a b h => by
      have := congrArg Fin.val (Q.hus_inj h); dsimp at this; exact Fin.ext this)
  have hrhs_c : ((I \ Uim) ∪ AQ.image (fun j : Fin p => Q.us ⟨j.1, by omega⟩)).card = (7 - p) + AQ.card := by
    rw [Finset.card_union_of_disjoint hdisj_rhs, hIU_c, hAQ_im_c]
  have hdeg3 := hdegS_ge3 x hxS
  have hle_rhs : 3 ≤ (7 - p) + AQ.card := hdeg3.trans ((Finset.card_le_card hNx_sub).trans (by omega))
  have hCA_le : CQ.card + AQ.card ≤ p := by
    rw [← Finset.card_union_of_disjoint hdisjCA]
    exact (Finset.card_le_univ _).trans (by simp)
  have hNx_eq : I.filter (G.Adj x) = (I \ Uim) ∪ AQ.image (fun j : Fin p => Q.us ⟨j.1, by omega⟩) :=
    Finset.eq_of_subset_of_card_le hNx_sub (by omega)
  have hCA_univ : CQ ∪ AQ = Finset.univ := Finset.eq_univ_of_card _ (by
    rw [Finset.card_union_of_disjoint hdisjCA, Fintype.card_fin]; omega)
  refine ⟨hno_end, fun u huI hu_out => ?_, fun j => ⟨fun hA hC => hno_cross j ⟨hC, hA⟩, fun hNC => ?_⟩⟩
  · have hu_mem : u ∈ I \ Uim := Finset.mem_sdiff.mpr ⟨huI, fun h => by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h; exact hu_out i hi⟩
    exact (Finset.mem_filter.mp (hNx_eq.symm ▸ Finset.mem_union_left _ hu_mem)).2
  · have hj_mem : j ∈ CQ ∪ AQ := hCA_univ.symm ▸ Finset.mem_univ j
    rcases Finset.mem_union.mp hj_mem with hjC | hjA
    · exact (hNC (Finset.mem_filter.mp hjC).2).elim
    · exact (Finset.mem_filter.mp hjA).2

/-- Embedding `Fin 8 ⊕ Fin 8 → α` for `OddIAltPath` of length `13` (`p = 6`) plus `x1, x2, uStar`. -/
private def biu_oddI6_embed {G : SimpleGraph α} {S I : Finset α}
    (P : OddIAltPath G S I 6) (x1 x2 uStar : α) : Fin 8 ⊕ Fin 8 → α
  | Sum.inl i => if hi : i.1 < 6 then P.xs ⟨i.1, hi⟩ else if i.1 = 6 then x1 else x2
  | Sum.inr i => if hi : i.1 < 7 then P.us ⟨i.1, hi⟩ else uStar

omit [Fintype α] [DecidableEq α] in
private lemma biu_oddI6_embed_inj {G : SimpleGraph α} {S I : Finset α}
    (hdisj : Disjoint S I) (P : OddIAltPath G S I 6) {x1 x2 uStar : α}
    (hx1S : x1 ∈ S) (hx2S : x2 ∈ S) (huStarI : uStar ∈ I) (hx12 : x1 ≠ x2)
    (hx1_out : ∀ i : Fin 6, P.xs i ≠ x1) (hx2_out : ∀ i : Fin 6, P.xs i ≠ x2)
    (huStar_out : ∀ i : Fin 7, P.us i ≠ uStar) :
    Function.Injective (biu_oddI6_embed P x1 x2 uStar) := by
  intro a b hab
  cases a with
  | inl i =>
    cases b with
    | inl j =>
      simp only [biu_oddI6_embed] at hab
      by_cases hi : i.1 < 6 <;> by_cases hj : j.1 < 6
      · simp only [hi, hj, ↓reduceDIte] at hab
        have := congrArg Fin.val (P.hxs_inj hab); dsimp at this; exact congrArg Sum.inl (Fin.ext this)
      · simp only [hi, hj, ↓reduceDIte] at hab
        split_ifs at hab
        · exact (hx1_out _ hab).elim
        · exact (hx2_out _ hab).elim
      · simp only [hi, hj, ↓reduceDIte] at hab
        split_ifs at hab
        · exact (hx1_out _ hab.symm).elim
        · exact (hx2_out _ hab.symm).elim
      · simp only [hi, hj, ↓reduceDIte] at hab
        by_cases hi6 : i.1 = 6 <;> by_cases hj6 : j.1 = 6
        · exact congrArg Sum.inl (Fin.ext (by omega))
        · simp only [hi6, hj6, ↓reduceIte] at hab; exact (hx12 hab).elim
        · simp only [hi6, hj6, ↓reduceIte] at hab; exact (hx12 hab.symm).elim
        · exact congrArg Sum.inl (Fin.ext (by omega))
    | inr j =>
      simp only [biu_oddI6_embed] at hab
      have hl : (if hi : i.1 < 6 then P.xs ⟨i.1, hi⟩ else if i.1 = 6 then x1 else x2) ∈ S := by
        split_ifs <;> first | exact P.hxs _ | exact hx1S | exact hx2S
      have hr : (if hj : j.1 < 7 then P.us ⟨j.1, hj⟩ else uStar) ∈ I := by
        split_ifs <;> first | exact P.hus _ | exact huStarI
      exact (Finset.disjoint_left.mp hdisj hl (hab ▸ hr)).elim
  | inr i =>
    cases b with
    | inl j =>
      simp only [biu_oddI6_embed] at hab
      have hl : (if hi : i.1 < 7 then P.us ⟨i.1, hi⟩ else uStar) ∈ I := by
        split_ifs <;> first | exact P.hus _ | exact huStarI
      have hr : (if hj : j.1 < 6 then P.xs ⟨j.1, hj⟩ else if j.1 = 6 then x1 else x2) ∈ S := by
        split_ifs <;> first | exact P.hxs _ | exact hx1S | exact hx2S
      exact (Finset.disjoint_left.mp hdisj hr (hab.symm ▸ hl)).elim
    | inr j =>
      simp only [biu_oddI6_embed] at hab
      by_cases hi : i.1 < 7 <;> by_cases hj : j.1 < 7
      · simp only [hi, hj, ↓reduceDIte] at hab
        have := congrArg Fin.val (P.hus_inj hab); dsimp at this; exact congrArg Sum.inr (Fin.ext this)
      · simp only [hi, hj, ↓reduceDIte] at hab; exact (huStar_out _ hab).elim
      · simp only [hi, hj, ↓reduceDIte] at hab; exact (huStar_out _ hab.symm).elim
      · exact congrArg Sum.inr (Fin.ext (by omega))

omit [Fintype α] [DecidableEq α] in
/-- Case `p = 6` of `biu_k4_m8_lp_oddI`: solved directly by 6 explicit 16-paths. -/
private lemma biu_k4_m8_lp_oddI_p6 {G : SimpleGraph α} {S I : Finset α}
    (hdisj : Disjoint S I) (P : OddIAltPath G S I 6)
    (hmax : ∀ L : List α, L.Nodup → L.IsChain (BipAdj G S I) → L.length ≤ 13)
    {x1 x2 uStar : α} (hx1S : x1 ∈ S) (hx2S : x2 ∈ S) (huStarI : uStar ∈ I) (hx12 : x1 ≠ x2)
    (hx1_out : ∀ i : Fin 6, P.xs i ≠ x1) (hx2_out : ∀ i : Fin 6, P.xs i ≠ x2)
    (huStar_out : ∀ i : Fin 7, P.us i ≠ uStar)
    (hx1u : G.Adj x1 uStar) (hx2u : G.Adj x2 uStar)
    {A : Finset (Fin 6)} (hAc : A.card = 2) (h0nA : (⟨0, by omega⟩ : Fin 6) ∉ A)
    (hx1_A : ∀ j : Fin 6, j ∈ A → G.Adj x1 (P.us ⟨j.1, by omega⟩))
    (hu0_nA : ∀ i : Fin 6, i ∉ A → G.Adj (P.us ⟨0, by omega⟩) (P.xs i))
    (hu6_nA : ∀ (i : Fin 6) (_hi : i.1 < 5), (⟨i.1 + 1, by omega⟩ : Fin 6) ∉ A → G.Adj (P.us ⟨6, by omega⟩) (P.xs i)) :
    False := by
  let e := biu_oddI6_embed P x1 x2 uStar
  have he := biu_oddI6_embed_inj hdisj P hx1S hx2S huStarI hx12 hx1_out hx2_out huStar_out
  have h6cases :
      ((⟨1, by omega⟩ : Fin 6) ∈ A ∧ (⟨2, by omega⟩ : Fin 6) ∉ A) ∨
      ((⟨1, by omega⟩ : Fin 6) ∈ A ∧ (⟨2, by omega⟩ : Fin 6) ∈ A) ∨
      ((⟨1, by omega⟩ : Fin 6) ∉ A ∧ (⟨2, by omega⟩ : Fin 6) ∈ A) ∨
      ((⟨5, by omega⟩ : Fin 6) ∈ A ∧ (⟨4, by omega⟩ : Fin 6) ∉ A) ∨
      ((⟨5, by omega⟩ : Fin 6) ∈ A ∧ (⟨4, by omega⟩ : Fin 6) ∈ A) ∨
      ((⟨5, by omega⟩ : Fin 6) ∉ A ∧ (⟨4, by omega⟩ : Fin 6) ∈ A) := by
    by_cases h1 : (⟨1, by omega⟩ : Fin 6) ∈ A
    · by_cases h2 : (⟨2, by omega⟩ : Fin 6) ∈ A
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact Or.inl ⟨h1, h2⟩
    · by_cases h2 : (⟨2, by omega⟩ : Fin 6) ∈ A
      · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
      · by_cases h5 : (⟨5, by omega⟩ : Fin 6) ∈ A
        · by_cases h4 : (⟨4, by omega⟩ : Fin 6) ∈ A
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h5, h4⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h5, h4⟩)))
        · by_cases h4 : (⟨4, by omega⟩ : Fin 6) ∈ A
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h5, h4⟩))))
          · exfalso
            have hsub : A ⊆ {⟨3, by omega⟩} := by
              intro j hj; rw [Finset.mem_singleton]
              have hne0 : j.1 ≠ 0 := fun h => h0nA ((Fin.ext h : j = ⟨0, by omega⟩) ▸ hj)
              have hne1 : j.1 ≠ 1 := fun h => h1 ((Fin.ext h : j = ⟨1, by omega⟩) ▸ hj)
              have hne2 : j.1 ≠ 2 := fun h => h2 ((Fin.ext h : j = ⟨2, by omega⟩) ▸ hj)
              have hne4 : j.1 ≠ 4 := fun h => h4 ((Fin.ext h : j = ⟨4, by omega⟩) ▸ hj)
              have hne5 : j.1 ≠ 5 := fun h => h5 ((Fin.ext h : j = ⟨5, by omega⟩) ▸ hj)
              exact Fin.ext (by dsimp; omega)
            have := Finset.card_le_card hsub; simp only [Finset.card_singleton] at this; omega
  rcases h6cases with ⟨h1, hn2⟩ | ⟨h1, h2⟩ | ⟨hn1, h2⟩ | ⟨h5, hn4⟩ | ⟨h5, h4⟩ | ⟨hn5, h4⟩
  · let idxL : List (Fin 8 ⊕ Fin 8) :=
      [Sum.inl 7, Sum.inr 7, Sum.inl 6, Sum.inr 1, Sum.inl 0, Sum.inr 0, Sum.inl 2, Sum.inr 2,
       Sum.inl 1, Sum.inr 6, Sum.inl 5, Sum.inr 5, Sum.inl 4, Sum.inr 4, Sum.inl 3, Sum.inr 3]
    have hnd : (idxL.map e).Nodup := List.Nodup.map he (by decide)
    have hch : (idxL.map e).IsChain (BipAdj G S I) := by
      simp only [idxL, e, biu_oddI6_embed, List.map_cons, List.map_nil, List.isChain_cons_cons,
        List.isChain_singleton, and_true, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 8).1 = 3 by rfl, show (4 : Fin 8).1 = 4 by rfl, show (5 : Fin 8).1 = 5 by rfl,
        show (6 : Fin 8).1 = 6 by rfl, show (7 : Fin 8).1 = 7 by rfl,
        show (0 : ℕ) < 6 by omega, show (1 : ℕ) < 6 by omega, show (2 : ℕ) < 6 by omega,
        show (3 : ℕ) < 6 by omega, show (4 : ℕ) < 6 by omega, show (5 : ℕ) < 6 by omega,
        show ¬((6 : ℕ) < 6) by omega, show ¬((7 : ℕ) < 6) by omega,
        show (0 : ℕ) < 7 by omega, show (1 : ℕ) < 7 by omega, show (2 : ℕ) < 7 by omega,
        show (3 : ℕ) < 7 by omega, show (4 : ℕ) < 7 by omega, show (5 : ℕ) < 7 by omega,
        show (6 : ℕ) < 7 by omega, show ¬((7 : ℕ) < 7) by omega,
        show (7 : ℕ) ≠ 6 by omega, ↓reduceDIte, ↓reduceIte]
      exact ⟨biu_bipAdj_SI hx2S huStarI hx2u,
        biu_bipAdj_IS huStarI hx1S hx1u.symm,
        biu_bipAdj_SI hx1S (P.hus _) (hx1_A ⟨1, by omega⟩ h1),
        biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf ⟨0, by omega⟩).symm,
        biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨0, by omega⟩).symm,
        biu_bipAdj_IS (P.hus _) (P.hxs _) (hu0_nA ⟨2, by omega⟩ hn2),
        biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨2, by omega⟩).symm,
        biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf ⟨1, by omega⟩).symm,
        biu_bipAdj_SI (P.hxs _) (P.hus _) (hu6_nA ⟨1, by omega⟩ (by dsimp; omega) hn2).symm,
        biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf ⟨5, by omega⟩).symm,
        biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨5, by omega⟩).symm,
        biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf ⟨4, by omega⟩).symm,
        biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨4, by omega⟩).symm,
        biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf ⟨3, by omega⟩).symm,
        biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨3, by omega⟩).symm⟩
    have := hmax (idxL.map e) hnd hch; simp only [idxL, List.length_map, List.length_cons, List.length_nil] at this; omega
  · have hAeq : A = {⟨1, by omega⟩, ⟨2, by omega⟩} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl <;> assumption
      · rw [Finset.card_pair (by simp [Fin.ext_iff]), hAc]
    have hn3 : (⟨3, by omega⟩ : Fin 6) ∉ A := by rw [hAeq]; simp [Fin.ext_iff]
    have hn4 : (⟨4, by omega⟩ : Fin 6) ∉ A := by rw [hAeq]; simp [Fin.ext_iff]
    let idxL : List (Fin 8 ⊕ Fin 8) :=
      [Sum.inr 5, Sum.inl 5, Sum.inr 6, Sum.inl 2, Sum.inr 3, Sum.inl 3, Sum.inr 4, Sum.inl 4,
       Sum.inr 0, Sum.inl 0, Sum.inr 1, Sum.inl 1, Sum.inr 2, Sum.inl 6, Sum.inr 7, Sum.inl 7]
    have hnd : (idxL.map e).Nodup := List.Nodup.map he (by decide)
    have hch : (idxL.map e).IsChain (BipAdj G S I) := by
      simp only [idxL, e, biu_oddI6_embed, List.map_cons, List.map_nil, List.isChain_cons_cons,
        List.isChain_singleton, and_true, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 8).1 = 3 by rfl, show (4 : Fin 8).1 = 4 by rfl, show (5 : Fin 8).1 = 5 by rfl,
        show (6 : Fin 8).1 = 6 by rfl, show (7 : Fin 8).1 = 7 by rfl,
        show (0 : ℕ) < 6 by omega, show (1 : ℕ) < 6 by omega, show (2 : ℕ) < 6 by omega,
        show (3 : ℕ) < 6 by omega, show (4 : ℕ) < 6 by omega, show (5 : ℕ) < 6 by omega,
        show ¬((6 : ℕ) < 6) by omega, show ¬((7 : ℕ) < 6) by omega,
        show (0 : ℕ) < 7 by omega, show (1 : ℕ) < 7 by omega, show (2 : ℕ) < 7 by omega,
        show (3 : ℕ) < 7 by omega, show (4 : ℕ) < 7 by omega, show (5 : ℕ) < 7 by omega,
        show (6 : ℕ) < 7 by omega, show ¬((7 : ℕ) < 7) by omega,
        show (7 : ℕ) ≠ 6 by omega, ↓reduceDIte, ↓reduceIte]
      exact ⟨biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hfg ⟨5, by omega⟩),
        biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hgf ⟨5, by omega⟩),
        biu_bipAdj_IS (P.hus _) (P.hxs _) (hu6_nA ⟨2, by omega⟩ (by dsimp; omega) hn3),
        biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hgf ⟨2, by omega⟩),
        biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hfg ⟨3, by omega⟩),
        biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hgf ⟨3, by omega⟩),
        biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hfg ⟨4, by omega⟩),
        biu_bipAdj_SI (P.hxs _) (P.hus _) (hu0_nA ⟨4, by omega⟩ hn4).symm,
        biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hfg ⟨0, by omega⟩),
        biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hgf ⟨0, by omega⟩),
        biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hfg ⟨1, by omega⟩),
        biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hgf ⟨1, by omega⟩),
        biu_bipAdj_IS (P.hus _) hx1S (hx1_A ⟨2, by omega⟩ h2).symm,
        biu_bipAdj_SI hx1S huStarI hx1u,
        biu_bipAdj_IS huStarI hx2S hx2u.symm⟩
    have := hmax (idxL.map e) hnd hch; simp only [idxL, List.length_map, List.length_cons, List.length_nil] at this; omega
  · let idxL : List (Fin 8 ⊕ Fin 8) :=
      [Sum.inr 1, Sum.inl 1, Sum.inr 0, Sum.inl 0, Sum.inr 6, Sum.inl 5, Sum.inr 5, Sum.inl 4,
       Sum.inr 4, Sum.inl 3, Sum.inr 3, Sum.inl 2, Sum.inr 2, Sum.inl 6, Sum.inr 7, Sum.inl 7]
    have hnd : (idxL.map e).Nodup := List.Nodup.map he (by decide)
    have hch : (idxL.map e).IsChain (BipAdj G S I) := by
      simp only [idxL, e, biu_oddI6_embed, List.map_cons, List.map_nil, List.isChain_cons_cons,
        List.isChain_singleton, and_true, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 8).1 = 3 by rfl, show (4 : Fin 8).1 = 4 by rfl, show (5 : Fin 8).1 = 5 by rfl,
        show (6 : Fin 8).1 = 6 by rfl, show (7 : Fin 8).1 = 7 by rfl,
        show (0 : ℕ) < 6 by omega, show (1 : ℕ) < 6 by omega, show (2 : ℕ) < 6 by omega,
        show (3 : ℕ) < 6 by omega, show (4 : ℕ) < 6 by omega, show (5 : ℕ) < 6 by omega,
        show ¬((6 : ℕ) < 6) by omega, show ¬((7 : ℕ) < 6) by omega,
        show (0 : ℕ) < 7 by omega, show (1 : ℕ) < 7 by omega, show (2 : ℕ) < 7 by omega,
        show (3 : ℕ) < 7 by omega, show (4 : ℕ) < 7 by omega, show (5 : ℕ) < 7 by omega,
        show (6 : ℕ) < 7 by omega, show ¬((7 : ℕ) < 7) by omega,
        show (7 : ℕ) ≠ 6 by omega, ↓reduceDIte, ↓reduceIte]
      exact ⟨biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hfg ⟨1, by omega⟩),
        biu_bipAdj_SI (P.hxs _) (P.hus _) (hu0_nA ⟨1, by omega⟩ hn1).symm,
        biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hfg ⟨0, by omega⟩),
        biu_bipAdj_SI (P.hxs _) (P.hus _) (hu6_nA ⟨0, by omega⟩ (by dsimp; omega) hn1).symm,
        biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf ⟨5, by omega⟩).symm,
        biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨5, by omega⟩).symm,
        biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf ⟨4, by omega⟩).symm,
        biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨4, by omega⟩).symm,
        biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf ⟨3, by omega⟩).symm,
        biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨3, by omega⟩).symm,
        biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf ⟨2, by omega⟩).symm,
        biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨2, by omega⟩).symm,
        biu_bipAdj_IS (P.hus _) hx1S (hx1_A ⟨2, by omega⟩ h2).symm,
        biu_bipAdj_SI hx1S huStarI hx1u,
        biu_bipAdj_IS huStarI hx2S hx2u.symm⟩
    have := hmax (idxL.map e) hnd hch; simp only [idxL, List.length_map, List.length_cons, List.length_nil] at this; omega
  · let idxL : List (Fin 8 ⊕ Fin 8) :=
      [Sum.inl 7, Sum.inr 7, Sum.inl 6, Sum.inr 5, Sum.inl 5, Sum.inr 6, Sum.inl 3, Sum.inr 4,
       Sum.inl 4, Sum.inr 0, Sum.inl 0, Sum.inr 1, Sum.inl 1, Sum.inr 2, Sum.inl 2, Sum.inr 3]
    have hnd : (idxL.map e).Nodup := List.Nodup.map he (by decide)
    have hch : (idxL.map e).IsChain (BipAdj G S I) := by
      simp only [idxL, e, biu_oddI6_embed, List.map_cons, List.map_nil, List.isChain_cons_cons,
        List.isChain_singleton, and_true, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 8).1 = 3 by rfl, show (4 : Fin 8).1 = 4 by rfl, show (5 : Fin 8).1 = 5 by rfl,
        show (6 : Fin 8).1 = 6 by rfl, show (7 : Fin 8).1 = 7 by rfl,
        show (0 : ℕ) < 6 by omega, show (1 : ℕ) < 6 by omega, show (2 : ℕ) < 6 by omega,
        show (3 : ℕ) < 6 by omega, show (4 : ℕ) < 6 by omega, show (5 : ℕ) < 6 by omega,
        show ¬((6 : ℕ) < 6) by omega, show ¬((7 : ℕ) < 6) by omega,
        show (0 : ℕ) < 7 by omega, show (1 : ℕ) < 7 by omega, show (2 : ℕ) < 7 by omega,
        show (3 : ℕ) < 7 by omega, show (4 : ℕ) < 7 by omega, show (5 : ℕ) < 7 by omega,
        show (6 : ℕ) < 7 by omega, show ¬((7 : ℕ) < 7) by omega,
        show (7 : ℕ) ≠ 6 by omega, ↓reduceDIte, ↓reduceIte]
      exact ⟨biu_bipAdj_SI hx2S huStarI hx2u,
        biu_bipAdj_IS huStarI hx1S hx1u.symm,
        biu_bipAdj_SI hx1S (P.hus _) (hx1_A ⟨5, by omega⟩ h5),
        biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hfg ⟨5, by omega⟩),
        biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hgf ⟨5, by omega⟩),
        biu_bipAdj_IS (P.hus _) (P.hxs _) (hu6_nA ⟨3, by omega⟩ (by dsimp; omega) hn4),
        biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hgf ⟨3, by omega⟩),
        biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hfg ⟨4, by omega⟩),
        biu_bipAdj_SI (P.hxs _) (P.hus _) (hu0_nA ⟨4, by omega⟩ hn4).symm,
        biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hfg ⟨0, by omega⟩),
        biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hgf ⟨0, by omega⟩),
        biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hfg ⟨1, by omega⟩),
        biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hgf ⟨1, by omega⟩),
        biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hfg ⟨2, by omega⟩),
        biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hgf ⟨2, by omega⟩)⟩
    have := hmax (idxL.map e) hnd hch; simp only [idxL, List.length_map, List.length_cons, List.length_nil] at this; omega
  · have hAeq : A = {⟨4, by omega⟩, ⟨5, by omega⟩} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl <;> assumption
      · rw [Finset.card_pair (by simp [Fin.ext_iff]), hAc]
    have hn2 : (⟨2, by omega⟩ : Fin 6) ∉ A := by rw [hAeq]; simp [Fin.ext_iff]
    have hn3 : (⟨3, by omega⟩ : Fin 6) ∉ A := by rw [hAeq]; simp [Fin.ext_iff]
    let idxL : List (Fin 8 ⊕ Fin 8) :=
      [Sum.inr 1, Sum.inl 0, Sum.inr 0, Sum.inl 3, Sum.inr 3, Sum.inl 2, Sum.inr 2, Sum.inl 1,
       Sum.inr 6, Sum.inl 5, Sum.inr 5, Sum.inl 4, Sum.inr 4, Sum.inl 6, Sum.inr 7, Sum.inl 7]
    have hnd : (idxL.map e).Nodup := List.Nodup.map he (by decide)
    have hch : (idxL.map e).IsChain (BipAdj G S I) := by
      simp only [idxL, e, biu_oddI6_embed, List.map_cons, List.map_nil, List.isChain_cons_cons,
        List.isChain_singleton, and_true, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 8).1 = 3 by rfl, show (4 : Fin 8).1 = 4 by rfl, show (5 : Fin 8).1 = 5 by rfl,
        show (6 : Fin 8).1 = 6 by rfl, show (7 : Fin 8).1 = 7 by rfl,
        show (0 : ℕ) < 6 by omega, show (1 : ℕ) < 6 by omega, show (2 : ℕ) < 6 by omega,
        show (3 : ℕ) < 6 by omega, show (4 : ℕ) < 6 by omega, show (5 : ℕ) < 6 by omega,
        show ¬((6 : ℕ) < 6) by omega, show ¬((7 : ℕ) < 6) by omega,
        show (0 : ℕ) < 7 by omega, show (1 : ℕ) < 7 by omega, show (2 : ℕ) < 7 by omega,
        show (3 : ℕ) < 7 by omega, show (4 : ℕ) < 7 by omega, show (5 : ℕ) < 7 by omega,
        show (6 : ℕ) < 7 by omega, show ¬((7 : ℕ) < 7) by omega,
        show (7 : ℕ) ≠ 6 by omega, ↓reduceDIte, ↓reduceIte]
      exact ⟨biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf ⟨0, by omega⟩).symm,
        biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨0, by omega⟩).symm,
        biu_bipAdj_IS (P.hus _) (P.hxs _) (hu0_nA ⟨3, by omega⟩ hn3),
        biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨3, by omega⟩).symm,
        biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf ⟨2, by omega⟩).symm,
        biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨2, by omega⟩).symm,
        biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf ⟨1, by omega⟩).symm,
        biu_bipAdj_SI (P.hxs _) (P.hus _) (hu6_nA ⟨1, by omega⟩ (by dsimp; omega) hn2).symm,
        biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf ⟨5, by omega⟩).symm,
        biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨5, by omega⟩).symm,
        biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf ⟨4, by omega⟩).symm,
        biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨4, by omega⟩).symm,
        biu_bipAdj_IS (P.hus _) hx1S (hx1_A ⟨4, by omega⟩ h4).symm,
        biu_bipAdj_SI hx1S huStarI hx1u,
        biu_bipAdj_IS huStarI hx2S hx2u.symm⟩
    have := hmax (idxL.map e) hnd hch; simp only [idxL, List.length_map, List.length_cons, List.length_nil] at this; omega
  · let idxL : List (Fin 8 ⊕ Fin 8) :=
      [Sum.inr 5, Sum.inl 4, Sum.inr 6, Sum.inl 5, Sum.inr 0, Sum.inl 0, Sum.inr 1, Sum.inl 1,
       Sum.inr 2, Sum.inl 2, Sum.inr 3, Sum.inl 3, Sum.inr 4, Sum.inl 6, Sum.inr 7, Sum.inl 7]
    have hnd : (idxL.map e).Nodup := List.Nodup.map he (by decide)
    have hch : (idxL.map e).IsChain (BipAdj G S I) := by
      simp only [idxL, e, biu_oddI6_embed, List.map_cons, List.map_nil, List.isChain_cons_cons,
        List.isChain_singleton, and_true, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 8).1 = 3 by rfl, show (4 : Fin 8).1 = 4 by rfl, show (5 : Fin 8).1 = 5 by rfl,
        show (6 : Fin 8).1 = 6 by rfl, show (7 : Fin 8).1 = 7 by rfl,
        show (0 : ℕ) < 6 by omega, show (1 : ℕ) < 6 by omega, show (2 : ℕ) < 6 by omega,
        show (3 : ℕ) < 6 by omega, show (4 : ℕ) < 6 by omega, show (5 : ℕ) < 6 by omega,
        show ¬((6 : ℕ) < 6) by omega, show ¬((7 : ℕ) < 6) by omega,
        show (0 : ℕ) < 7 by omega, show (1 : ℕ) < 7 by omega, show (2 : ℕ) < 7 by omega,
        show (3 : ℕ) < 7 by omega, show (4 : ℕ) < 7 by omega, show (5 : ℕ) < 7 by omega,
        show (6 : ℕ) < 7 by omega, show ¬((7 : ℕ) < 7) by omega,
        show (7 : ℕ) ≠ 6 by omega, ↓reduceDIte, ↓reduceIte]
      exact ⟨biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf ⟨4, by omega⟩).symm,
        biu_bipAdj_SI (P.hxs _) (P.hus _) (hu6_nA ⟨4, by omega⟩ (by dsimp; omega) hn5).symm,
        biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf ⟨5, by omega⟩).symm,
        biu_bipAdj_SI (P.hxs _) (P.hus _) (hu0_nA ⟨5, by omega⟩ hn5).symm,
        biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hfg ⟨0, by omega⟩),
        biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hgf ⟨0, by omega⟩),
        biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hfg ⟨1, by omega⟩),
        biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hgf ⟨1, by omega⟩),
        biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hfg ⟨2, by omega⟩),
        biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hgf ⟨2, by omega⟩),
        biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hfg ⟨3, by omega⟩),
        biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hgf ⟨3, by omega⟩),
        biu_bipAdj_IS (P.hus _) hx1S (hx1_A ⟨4, by omega⟩ h4).symm,
        biu_bipAdj_SI hx1S huStarI hx1u,
        biu_bipAdj_IS huStarI hx2S hx2u.symm⟩
    have := hmax (idxL.map e) hnd hch; simp only [idxL, List.length_map, List.length_cons, List.length_nil] at this; omega

/-- Embedding `Fin 8 ⊕ Fin 8 → α` for `OddIAltPath` of length `15` (`p = 7`) plus `xStar`. -/
private def biu_oddI7_embed {G : SimpleGraph α} {S I : Finset α}
    (P : OddIAltPath G S I 7) (xStar : α) : Fin 8 ⊕ Fin 8 → α
  | Sum.inl i => if hi : i.1 < 7 then P.xs ⟨i.1, hi⟩ else xStar
  | Sum.inr i => P.us i

omit [Fintype α] [DecidableEq α] in
private lemma biu_oddI7_embed_inj {G : SimpleGraph α} {S I : Finset α}
    (hdisj : Disjoint S I) (P : OddIAltPath G S I 7) {xStar : α}
    (hxStarS : xStar ∈ S) (hxStar_out : ∀ i : Fin 7, P.xs i ≠ xStar) :
    Function.Injective (biu_oddI7_embed P xStar) := by
  intro a b hab
  cases a with
  | inl i =>
    cases b with
    | inl j =>
      simp only [biu_oddI7_embed] at hab
      by_cases hi : i.1 < 7 <;> by_cases hj : j.1 < 7
      · simp only [hi, hj, ↓reduceDIte] at hab
        have := congrArg Fin.val (P.hxs_inj hab); dsimp at this; exact congrArg Sum.inl (Fin.ext this)
      · simp only [hi, hj, ↓reduceDIte] at hab; exact (hxStar_out _ hab).elim
      · simp only [hi, hj, ↓reduceDIte] at hab; exact (hxStar_out _ hab.symm).elim
      · exact congrArg Sum.inl (Fin.ext (by omega))
    | inr j =>
      simp only [biu_oddI7_embed] at hab
      split_ifs at hab
      · exact (Finset.disjoint_left.mp hdisj (P.hxs _) (hab ▸ P.hus j)).elim
      · exact (Finset.disjoint_left.mp hdisj hxStarS (hab ▸ P.hus j)).elim
  | inr i =>
    cases b with
    | inl j =>
      simp only [biu_oddI7_embed] at hab
      split_ifs at hab
      · exact (Finset.disjoint_left.mp hdisj (P.hxs _) (hab.symm ▸ P.hus i)).elim
      · exact (Finset.disjoint_left.mp hdisj hxStarS (hab.symm ▸ P.hus i)).elim
    | inr j => exact congrArg Sum.inr (P.hus_inj hab)

omit [Fintype α] [DecidableEq α] in
/-- Subcase `j ∈ {1..5}` with `xStar ~ us j`, `us 0 ~ xs 6`, `us 7 ~ xs j` yields a 16-path. -/
private lemma biu_oddI7_not6_path {G : SimpleGraph α} {S I : Finset α}
    (hdisj : Disjoint S I) (Q : OddIAltPath G S I 7) {xStar : α}
    (hxStarS : xStar ∈ S) (hxStar_out : ∀ i : Fin 7, Q.xs i ≠ xStar)
    {j : Fin 7} (hj1 : 1 ≤ j.1) (hj5 : j.1 ≤ 5)
    (hxj : G.Adj xStar (Q.us ⟨j.1, by omega⟩))
    (hu0x6 : G.Adj (Q.us ⟨0, by omega⟩) (Q.xs ⟨6, by omega⟩))
    (hu7xj : G.Adj (Q.us ⟨7, by omega⟩) (Q.xs j)) :
    ∃ L : List α, L.Nodup ∧ L.IsChain (BipAdj G S I) ∧ L.length = 16 := by
  let e := biu_oddI7_embed Q xStar
  have he := biu_oddI7_embed_inj hdisj Q hxStarS hxStar_out
  have hj_cases : j.1 = 1 ∨ j.1 = 2 ∨ j.1 = 3 ∨ j.1 = 4 ∨ j.1 = 5 := by omega
  rcases hj_cases with hj | hj | hj | hj | hj
  · have hxj' : G.Adj xStar (Q.us ⟨1, by omega⟩) := (Fin.ext (by dsimp; omega) : (⟨j.1, by omega⟩ : Fin 8) = ⟨1, by omega⟩) ▸ hxj
    have hu7' : G.Adj (Q.us ⟨7, by omega⟩) (Q.xs ⟨1, by omega⟩) := (Fin.ext hj : j = ⟨1, by omega⟩) ▸ hu7xj
    let idxL : List (Fin 8 ⊕ Fin 8) :=
      [Sum.inl 7, Sum.inr 1, Sum.inl 0, Sum.inr 0, Sum.inl 6, Sum.inr 6, Sum.inl 5, Sum.inr 5,
       Sum.inl 4, Sum.inr 4, Sum.inl 3, Sum.inr 3, Sum.inl 2, Sum.inr 2, Sum.inl 1, Sum.inr 7]
    refine ⟨idxL.map e, List.Nodup.map he (by decide), ?_, by rfl⟩
    simp only [idxL, e, biu_oddI7_embed, List.map_cons, List.map_nil, List.isChain_cons_cons,
      List.isChain_singleton, and_true, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 8).1 = 3 by rfl, show (4 : Fin 8).1 = 4 by rfl, show (5 : Fin 8).1 = 5 by rfl,
      show (6 : Fin 8).1 = 6 by rfl, show (7 : Fin 8).1 = 7 by rfl,
      show (0 : ℕ) < 7 by omega, show (1 : ℕ) < 7 by omega, show (2 : ℕ) < 7 by omega,
      show (3 : ℕ) < 7 by omega, show (4 : ℕ) < 7 by omega, show (5 : ℕ) < 7 by omega,
      show (6 : ℕ) < 7 by omega, show ¬((7 : ℕ) < 7) by omega, ↓reduceDIte]
    exact ⟨biu_bipAdj_SI hxStarS (Q.hus _) hxj',
      biu_bipAdj_IS (Q.hus _) (Q.hxs _) (Q.hgf ⟨0, by omega⟩).symm,
      biu_bipAdj_SI (Q.hxs _) (Q.hus _) (Q.hfg ⟨0, by omega⟩).symm,
      biu_bipAdj_IS (Q.hus _) (Q.hxs _) hu0x6,
      biu_bipAdj_SI (Q.hxs _) (Q.hus _) (Q.hfg ⟨6, by omega⟩).symm,
      biu_bipAdj_IS (Q.hus _) (Q.hxs _) (Q.hgf ⟨5, by omega⟩).symm,
      biu_bipAdj_SI (Q.hxs _) (Q.hus _) (Q.hfg ⟨5, by omega⟩).symm,
      biu_bipAdj_IS (Q.hus _) (Q.hxs _) (Q.hgf ⟨4, by omega⟩).symm,
      biu_bipAdj_SI (Q.hxs _) (Q.hus _) (Q.hfg ⟨4, by omega⟩).symm,
      biu_bipAdj_IS (Q.hus _) (Q.hxs _) (Q.hgf ⟨3, by omega⟩).symm,
      biu_bipAdj_SI (Q.hxs _) (Q.hus _) (Q.hfg ⟨3, by omega⟩).symm,
      biu_bipAdj_IS (Q.hus _) (Q.hxs _) (Q.hgf ⟨2, by omega⟩).symm,
      biu_bipAdj_SI (Q.hxs _) (Q.hus _) (Q.hfg ⟨2, by omega⟩).symm,
      biu_bipAdj_IS (Q.hus _) (Q.hxs _) (Q.hgf ⟨1, by omega⟩).symm,
      biu_bipAdj_SI (Q.hxs _) (Q.hus _) hu7'.symm⟩
  · have hxj' : G.Adj xStar (Q.us ⟨2, by omega⟩) := (Fin.ext (by dsimp; omega) : (⟨j.1, by omega⟩ : Fin 8) = ⟨2, by omega⟩) ▸ hxj
    have hu7' : G.Adj (Q.us ⟨7, by omega⟩) (Q.xs ⟨2, by omega⟩) := (Fin.ext hj : j = ⟨2, by omega⟩) ▸ hu7xj
    let idxL : List (Fin 8 ⊕ Fin 8) :=
      [Sum.inl 7, Sum.inr 2, Sum.inl 1, Sum.inr 1, Sum.inl 0, Sum.inr 0, Sum.inl 6, Sum.inr 6,
       Sum.inl 5, Sum.inr 5, Sum.inl 4, Sum.inr 4, Sum.inl 3, Sum.inr 3, Sum.inl 2, Sum.inr 7]
    refine ⟨idxL.map e, List.Nodup.map he (by decide), ?_, by rfl⟩
    simp only [idxL, e, biu_oddI7_embed, List.map_cons, List.map_nil, List.isChain_cons_cons,
      List.isChain_singleton, and_true, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 8).1 = 3 by rfl, show (4 : Fin 8).1 = 4 by rfl, show (5 : Fin 8).1 = 5 by rfl,
      show (6 : Fin 8).1 = 6 by rfl, show (7 : Fin 8).1 = 7 by rfl,
      show (0 : ℕ) < 7 by omega, show (1 : ℕ) < 7 by omega, show (2 : ℕ) < 7 by omega,
      show (3 : ℕ) < 7 by omega, show (4 : ℕ) < 7 by omega, show (5 : ℕ) < 7 by omega,
      show (6 : ℕ) < 7 by omega, show ¬((7 : ℕ) < 7) by omega, ↓reduceDIte]
    exact ⟨biu_bipAdj_SI hxStarS (Q.hus _) hxj',
      biu_bipAdj_IS (Q.hus _) (Q.hxs _) (Q.hgf ⟨1, by omega⟩).symm,
      biu_bipAdj_SI (Q.hxs _) (Q.hus _) (Q.hfg ⟨1, by omega⟩).symm,
      biu_bipAdj_IS (Q.hus _) (Q.hxs _) (Q.hgf ⟨0, by omega⟩).symm,
      biu_bipAdj_SI (Q.hxs _) (Q.hus _) (Q.hfg ⟨0, by omega⟩).symm,
      biu_bipAdj_IS (Q.hus _) (Q.hxs _) hu0x6,
      biu_bipAdj_SI (Q.hxs _) (Q.hus _) (Q.hfg ⟨6, by omega⟩).symm,
      biu_bipAdj_IS (Q.hus _) (Q.hxs _) (Q.hgf ⟨5, by omega⟩).symm,
      biu_bipAdj_SI (Q.hxs _) (Q.hus _) (Q.hfg ⟨5, by omega⟩).symm,
      biu_bipAdj_IS (Q.hus _) (Q.hxs _) (Q.hgf ⟨4, by omega⟩).symm,
      biu_bipAdj_SI (Q.hxs _) (Q.hus _) (Q.hfg ⟨4, by omega⟩).symm,
      biu_bipAdj_IS (Q.hus _) (Q.hxs _) (Q.hgf ⟨3, by omega⟩).symm,
      biu_bipAdj_SI (Q.hxs _) (Q.hus _) (Q.hfg ⟨3, by omega⟩).symm,
      biu_bipAdj_IS (Q.hus _) (Q.hxs _) (Q.hgf ⟨2, by omega⟩).symm,
      biu_bipAdj_SI (Q.hxs _) (Q.hus _) hu7'.symm⟩
  · have hxj' : G.Adj xStar (Q.us ⟨3, by omega⟩) := (Fin.ext (by dsimp; omega) : (⟨j.1, by omega⟩ : Fin 8) = ⟨3, by omega⟩) ▸ hxj
    have hu7' : G.Adj (Q.us ⟨7, by omega⟩) (Q.xs ⟨3, by omega⟩) := (Fin.ext hj : j = ⟨3, by omega⟩) ▸ hu7xj
    let idxL : List (Fin 8 ⊕ Fin 8) :=
      [Sum.inl 7, Sum.inr 3, Sum.inl 2, Sum.inr 2, Sum.inl 1, Sum.inr 1, Sum.inl 0, Sum.inr 0,
       Sum.inl 6, Sum.inr 6, Sum.inl 5, Sum.inr 5, Sum.inl 4, Sum.inr 4, Sum.inl 3, Sum.inr 7]
    refine ⟨idxL.map e, List.Nodup.map he (by decide), ?_, by rfl⟩
    simp only [idxL, e, biu_oddI7_embed, List.map_cons, List.map_nil, List.isChain_cons_cons,
      List.isChain_singleton, and_true, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 8).1 = 3 by rfl, show (4 : Fin 8).1 = 4 by rfl, show (5 : Fin 8).1 = 5 by rfl,
      show (6 : Fin 8).1 = 6 by rfl, show (7 : Fin 8).1 = 7 by rfl,
      show (0 : ℕ) < 7 by omega, show (1 : ℕ) < 7 by omega, show (2 : ℕ) < 7 by omega,
      show (3 : ℕ) < 7 by omega, show (4 : ℕ) < 7 by omega, show (5 : ℕ) < 7 by omega,
      show (6 : ℕ) < 7 by omega, show ¬((7 : ℕ) < 7) by omega, ↓reduceDIte]
    exact ⟨biu_bipAdj_SI hxStarS (Q.hus _) hxj',
      biu_bipAdj_IS (Q.hus _) (Q.hxs _) (Q.hgf ⟨2, by omega⟩).symm,
      biu_bipAdj_SI (Q.hxs _) (Q.hus _) (Q.hfg ⟨2, by omega⟩).symm,
      biu_bipAdj_IS (Q.hus _) (Q.hxs _) (Q.hgf ⟨1, by omega⟩).symm,
      biu_bipAdj_SI (Q.hxs _) (Q.hus _) (Q.hfg ⟨1, by omega⟩).symm,
      biu_bipAdj_IS (Q.hus _) (Q.hxs _) (Q.hgf ⟨0, by omega⟩).symm,
      biu_bipAdj_SI (Q.hxs _) (Q.hus _) (Q.hfg ⟨0, by omega⟩).symm,
      biu_bipAdj_IS (Q.hus _) (Q.hxs _) hu0x6,
      biu_bipAdj_SI (Q.hxs _) (Q.hus _) (Q.hfg ⟨6, by omega⟩).symm,
      biu_bipAdj_IS (Q.hus _) (Q.hxs _) (Q.hgf ⟨5, by omega⟩).symm,
      biu_bipAdj_SI (Q.hxs _) (Q.hus _) (Q.hfg ⟨5, by omega⟩).symm,
      biu_bipAdj_IS (Q.hus _) (Q.hxs _) (Q.hgf ⟨4, by omega⟩).symm,
      biu_bipAdj_SI (Q.hxs _) (Q.hus _) (Q.hfg ⟨4, by omega⟩).symm,
      biu_bipAdj_IS (Q.hus _) (Q.hxs _) (Q.hgf ⟨3, by omega⟩).symm,
      biu_bipAdj_SI (Q.hxs _) (Q.hus _) hu7'.symm⟩
  · have hxj' : G.Adj xStar (Q.us ⟨4, by omega⟩) := (Fin.ext (by dsimp; omega) : (⟨j.1, by omega⟩ : Fin 8) = ⟨4, by omega⟩) ▸ hxj
    have hu7' : G.Adj (Q.us ⟨7, by omega⟩) (Q.xs ⟨4, by omega⟩) := (Fin.ext hj : j = ⟨4, by omega⟩) ▸ hu7xj
    let idxL : List (Fin 8 ⊕ Fin 8) :=
      [Sum.inl 7, Sum.inr 4, Sum.inl 3, Sum.inr 3, Sum.inl 2, Sum.inr 2, Sum.inl 1, Sum.inr 1,
       Sum.inl 0, Sum.inr 0, Sum.inl 6, Sum.inr 6, Sum.inl 5, Sum.inr 5, Sum.inl 4, Sum.inr 7]
    refine ⟨idxL.map e, List.Nodup.map he (by decide), ?_, by rfl⟩
    simp only [idxL, e, biu_oddI7_embed, List.map_cons, List.map_nil, List.isChain_cons_cons,
      List.isChain_singleton, and_true, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 8).1 = 3 by rfl, show (4 : Fin 8).1 = 4 by rfl, show (5 : Fin 8).1 = 5 by rfl,
      show (6 : Fin 8).1 = 6 by rfl, show (7 : Fin 8).1 = 7 by rfl,
      show (0 : ℕ) < 7 by omega, show (1 : ℕ) < 7 by omega, show (2 : ℕ) < 7 by omega,
      show (3 : ℕ) < 7 by omega, show (4 : ℕ) < 7 by omega, show (5 : ℕ) < 7 by omega,
      show (6 : ℕ) < 7 by omega, show ¬((7 : ℕ) < 7) by omega, ↓reduceDIte]
    exact ⟨biu_bipAdj_SI hxStarS (Q.hus _) hxj',
      biu_bipAdj_IS (Q.hus _) (Q.hxs _) (Q.hgf ⟨3, by omega⟩).symm,
      biu_bipAdj_SI (Q.hxs _) (Q.hus _) (Q.hfg ⟨3, by omega⟩).symm,
      biu_bipAdj_IS (Q.hus _) (Q.hxs _) (Q.hgf ⟨2, by omega⟩).symm,
      biu_bipAdj_SI (Q.hxs _) (Q.hus _) (Q.hfg ⟨2, by omega⟩).symm,
      biu_bipAdj_IS (Q.hus _) (Q.hxs _) (Q.hgf ⟨1, by omega⟩).symm,
      biu_bipAdj_SI (Q.hxs _) (Q.hus _) (Q.hfg ⟨1, by omega⟩).symm,
      biu_bipAdj_IS (Q.hus _) (Q.hxs _) (Q.hgf ⟨0, by omega⟩).symm,
      biu_bipAdj_SI (Q.hxs _) (Q.hus _) (Q.hfg ⟨0, by omega⟩).symm,
      biu_bipAdj_IS (Q.hus _) (Q.hxs _) hu0x6,
      biu_bipAdj_SI (Q.hxs _) (Q.hus _) (Q.hfg ⟨6, by omega⟩).symm,
      biu_bipAdj_IS (Q.hus _) (Q.hxs _) (Q.hgf ⟨5, by omega⟩).symm,
      biu_bipAdj_SI (Q.hxs _) (Q.hus _) (Q.hfg ⟨5, by omega⟩).symm,
      biu_bipAdj_IS (Q.hus _) (Q.hxs _) (Q.hgf ⟨4, by omega⟩).symm,
      biu_bipAdj_SI (Q.hxs _) (Q.hus _) hu7'.symm⟩
  · have hxj' : G.Adj xStar (Q.us ⟨5, by omega⟩) := (Fin.ext (by dsimp; omega) : (⟨j.1, by omega⟩ : Fin 8) = ⟨5, by omega⟩) ▸ hxj
    have hu7' : G.Adj (Q.us ⟨7, by omega⟩) (Q.xs ⟨5, by omega⟩) := (Fin.ext hj : j = ⟨5, by omega⟩) ▸ hu7xj
    let idxL : List (Fin 8 ⊕ Fin 8) :=
      [Sum.inl 7, Sum.inr 5, Sum.inl 4, Sum.inr 4, Sum.inl 3, Sum.inr 3, Sum.inl 2, Sum.inr 2,
       Sum.inl 1, Sum.inr 1, Sum.inl 0, Sum.inr 0, Sum.inl 6, Sum.inr 6, Sum.inl 5, Sum.inr 7]
    refine ⟨idxL.map e, List.Nodup.map he (by decide), ?_, by rfl⟩
    simp only [idxL, e, biu_oddI7_embed, List.map_cons, List.map_nil, List.isChain_cons_cons,
      List.isChain_singleton, and_true, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 8).1 = 3 by rfl, show (4 : Fin 8).1 = 4 by rfl, show (5 : Fin 8).1 = 5 by rfl,
      show (6 : Fin 8).1 = 6 by rfl, show (7 : Fin 8).1 = 7 by rfl,
      show (0 : ℕ) < 7 by omega, show (1 : ℕ) < 7 by omega, show (2 : ℕ) < 7 by omega,
      show (3 : ℕ) < 7 by omega, show (4 : ℕ) < 7 by omega, show (5 : ℕ) < 7 by omega,
      show (6 : ℕ) < 7 by omega, show ¬((7 : ℕ) < 7) by omega, ↓reduceDIte]
    exact ⟨biu_bipAdj_SI hxStarS (Q.hus _) hxj',
      biu_bipAdj_IS (Q.hus _) (Q.hxs _) (Q.hgf ⟨4, by omega⟩).symm,
      biu_bipAdj_SI (Q.hxs _) (Q.hus _) (Q.hfg ⟨4, by omega⟩).symm,
      biu_bipAdj_IS (Q.hus _) (Q.hxs _) (Q.hgf ⟨3, by omega⟩).symm,
      biu_bipAdj_SI (Q.hxs _) (Q.hus _) (Q.hfg ⟨3, by omega⟩).symm,
      biu_bipAdj_IS (Q.hus _) (Q.hxs _) (Q.hgf ⟨2, by omega⟩).symm,
      biu_bipAdj_SI (Q.hxs _) (Q.hus _) (Q.hfg ⟨2, by omega⟩).symm,
      biu_bipAdj_IS (Q.hus _) (Q.hxs _) (Q.hgf ⟨1, by omega⟩).symm,
      biu_bipAdj_SI (Q.hxs _) (Q.hus _) (Q.hfg ⟨1, by omega⟩).symm,
      biu_bipAdj_IS (Q.hus _) (Q.hxs _) (Q.hgf ⟨0, by omega⟩).symm,
      biu_bipAdj_SI (Q.hxs _) (Q.hus _) (Q.hfg ⟨0, by omega⟩).symm,
      biu_bipAdj_IS (Q.hus _) (Q.hxs _) hu0x6,
      biu_bipAdj_SI (Q.hxs _) (Q.hus _) (Q.hfg ⟨6, by omega⟩).symm,
      biu_bipAdj_IS (Q.hus _) (Q.hxs _) (Q.hgf ⟨5, by omega⟩).symm,
      biu_bipAdj_SI (Q.hxs _) (Q.hus _) hu7'.symm⟩

omit [Fintype α] [DecidableEq α] in
/-- Case `p = 7` of `biu_k4_m8_lp_oddI`: `6 ∉ A`, `1 ∉ A` (by reversal), and `A = {1, r, 6}` (`r ∈ {2..5}`). -/
private lemma biu_k4_m8_lp_oddI_p7 {G : SimpleGraph α} {S I : Finset α}
    (hdisj : Disjoint S I) (P : OddIAltPath G S I 7)
    (hmax : ∀ L : List α, L.Nodup → L.IsChain (BipAdj G S I) → L.length ≤ 15)
    {xStar : α} (hxStarS : xStar ∈ S) (hxStar_out : ∀ i : Fin 7, P.xs i ≠ xStar)
    {A : Finset (Fin 7)} (hAc : A.card = 3) (h0nA : (⟨0, by omega⟩ : Fin 7) ∉ A)
    (hx_A : ∀ j : Fin 7, j ∈ A → G.Adj xStar (P.us ⟨j.1, by omega⟩))
    (hu0_nA : ∀ i : Fin 7, i ∉ A → G.Adj (P.us ⟨0, by omega⟩) (P.xs i))
    (hu7_nA : ∀ (i : Fin 7) (_hi : i.1 < 6), (⟨i.1 + 1, by omega⟩ : Fin 7) ∉ A → G.Adj (P.us ⟨7, by omega⟩) (P.xs i)) :
    False := by
  by_cases h6A : (⟨6, by omega⟩ : Fin 7) ∉ A
  · have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    let j := A.max' hAne
    have hjA : j ∈ A := Finset.max'_mem A hAne
    have hj_ne0 : j.1 ≠ 0 := fun h => h0nA ((Fin.ext h : j = ⟨0, by omega⟩) ▸ hjA)
    have hj_ne6 : j.1 ≠ 6 := fun h => h6A ((Fin.ext h : j = ⟨6, by omega⟩) ▸ hjA)
    have hj1_notA : (⟨j.1 + 1, by omega⟩ : Fin 7) ∉ A := fun h => by
      have hle := Finset.le_max' A _ h
      exact absurd hle (not_le.mpr (show j.1 < j.1 + 1 by omega))
    obtain ⟨L, hnd, hch, hlen⟩ := biu_oddI7_not6_path hdisj P hxStarS hxStar_out
      (by omega) (by omega) (hx_A j hjA) (hu0_nA ⟨6, by omega⟩ h6A) (hu7_nA j (by omega) hj1_notA)
    have := hmax L hnd hch; omega
  · push Not at h6A
    by_cases h1A : (⟨1, by omega⟩ : Fin 7) ∉ A
    · -- Symmetric via `Q = biu_oddI_rev P`: `j' = 7 - min A ∈ {1..5}`
      let Q := biu_oddI_rev P
      have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
      let m := A.min' hAne
      have hmA : m ∈ A := Finset.min'_mem A hAne
      have hm_ne0 : m.1 ≠ 0 := fun h => h0nA ((Fin.ext h : m = ⟨0, by omega⟩) ▸ hmA)
      have hm_ne1 : m.1 ≠ 1 := fun h => h1A ((Fin.ext h : m = ⟨1, by omega⟩) ▸ hmA)
      have hm_lt6 : m.1 < 6 := by
        by_contra hge
        have hsub : A ⊆ {⟨6, by omega⟩} := by
          intro k hk; rw [Finset.mem_singleton]
          have := Finset.min'_le A k hk; exact Fin.ext (by dsimp; omega)
        have := Finset.card_le_card hsub; simp only [Finset.card_singleton] at this; omega
      let j' : Fin 7 := ⟨7 - m.1, by omega⟩
      have hm_sub1_notA : (⟨m.1 - 1, by omega⟩ : Fin 7) ∉ A := fun h => by
        have hle := Finset.min'_le A _ h
        exact absurd hle (not_le.mpr (show m.1 - 1 < m.1 by omega))
      have hxj' : G.Adj xStar (Q.us ⟨j'.1, by omega⟩) := by
        have hq : Q.us ⟨j'.1, by omega⟩ = P.us ⟨m.1, by omega⟩ :=
          congrArg P.us (Fin.ext (by dsimp [Q, biu_oddI_rev, j']; omega))
        rw [hq]; exact hx_A m hmA
      have hq06 : G.Adj (Q.us ⟨0, by omega⟩) (Q.xs ⟨6, by omega⟩) := by
        have hq0 : Q.us ⟨0, by omega⟩ = P.us ⟨7, by omega⟩ := congrArg P.us (Fin.ext (by simp))
        have hq6 : Q.xs ⟨6, by omega⟩ = P.xs ⟨0, by omega⟩ := congrArg P.xs (Fin.ext (by simp))
        rw [hq0, hq6]; exact hu7_nA ⟨0, by omega⟩ (by dsimp; omega) h1A
      have hq7j : G.Adj (Q.us ⟨7, by omega⟩) (Q.xs j') := by
        have hq7 : Q.us ⟨7, by omega⟩ = P.us ⟨0, by omega⟩ := congrArg P.us (Fin.ext (by simp))
        have hqj : Q.xs j' = P.xs ⟨m.1 - 1, by omega⟩ :=
          congrArg P.xs (Fin.ext (by dsimp [Q, biu_oddI_rev, j']; omega))
        rw [hq7, hqj]; exact hu0_nA ⟨m.1 - 1, by omega⟩ hm_sub1_notA
      obtain ⟨L, hnd, hch, hlen⟩ := biu_oddI7_not6_path hdisj Q hxStarS (fun _ => hxStar_out _)
        (by dsimp [j']; omega) (by dsimp [j']; omega) hxj' hq06 hq7j
      have := hmax L hnd hch; omega
    · push Not at h1A
      have h1ne6 : (⟨1, by omega⟩ : Fin 7) ≠ ⟨6, by omega⟩ := by simp [Fin.ext_iff]
      have her_c : ((A.erase ⟨1, by omega⟩).erase ⟨6, by omega⟩).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h1ne6.symm, h6A⟩),
            Finset.card_erase_of_mem h1A, hAc]
      obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp her_c
      have hr_mem : r ∈ (A.erase ⟨1, by omega⟩).erase ⟨6, by omega⟩ := hr_eq.symm ▸ Finset.mem_singleton_self r
      have hr_ne6 : r.1 ≠ 6 := fun h => Finset.ne_of_mem_erase hr_mem (Fin.ext h)
      have hr_ne1 : r.1 ≠ 1 := fun h => Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr_mem) (Fin.ext h)
      have hrA : r ∈ A := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr_mem)
      have hr_ne0 : r.1 ≠ 0 := fun h => h0nA ((Fin.ext h : r = ⟨0, by omega⟩) ▸ hrA)
      have hAeq : A = {⟨1, by omega⟩, r, ⟨6, by omega⟩} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl | rfl <;> assumption
        · have h1n : (⟨1, by omega⟩ : Fin 7) ∉ ({r, ⟨6, by omega⟩} : Finset (Fin 7)) := by
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rintro (h | h) <;> (have := congrArg Fin.val h; dsimp at this; omega)
          have hr6 : r ≠ ⟨6, by omega⟩ := fun h => hr_ne6 (congrArg Fin.val h)
          rw [Finset.card_insert_of_notMem h1n, Finset.card_pair hr6, hAc]
      let e := biu_oddI7_embed P xStar
      have he := biu_oddI7_embed_inj hdisj P hxStarS hxStar_out
      have hr_cases : r.1 = 2 ∨ r.1 = 3 ∨ r.1 = 4 ∨ r.1 = 5 := by omega
      rcases hr_cases with hr | hr | hr | hr
      · have hr2 : r = ⟨2, by omega⟩ := Fin.ext hr
        rw [hr2] at hAeq hrA
        have hn3 : (⟨3, by omega⟩ : Fin 7) ∉ A := by rw [hAeq]; simp [Fin.ext_iff]
        have hn5 : (⟨5, by omega⟩ : Fin 7) ∉ A := by rw [hAeq]; simp [Fin.ext_iff]
        let idxL : List (Fin 8 ⊕ Fin 8) :=
          [Sum.inr 7, Sum.inl 2, Sum.inr 3, Sum.inl 3, Sum.inr 4, Sum.inl 4, Sum.inr 5, Sum.inl 5,
           Sum.inr 0, Sum.inl 0, Sum.inr 1, Sum.inl 1, Sum.inr 2, Sum.inl 7, Sum.inr 6, Sum.inl 6]
        have hnd : (idxL.map e).Nodup := List.Nodup.map he (by decide)
        have hch : (idxL.map e).IsChain (BipAdj G S I) := by
          simp only [idxL, e, biu_oddI7_embed, List.map_cons, List.map_nil, List.isChain_cons_cons,
            List.isChain_singleton, and_true, Fin.val_zero, Fin.val_one, Fin.val_two,
            show (3 : Fin 8).1 = 3 by rfl, show (4 : Fin 8).1 = 4 by rfl, show (5 : Fin 8).1 = 5 by rfl,
            show (6 : Fin 8).1 = 6 by rfl, show (7 : Fin 8).1 = 7 by rfl,
            show (0 : ℕ) < 7 by omega, show (1 : ℕ) < 7 by omega, show (2 : ℕ) < 7 by omega,
            show (3 : ℕ) < 7 by omega, show (4 : ℕ) < 7 by omega, show (5 : ℕ) < 7 by omega,
            show (6 : ℕ) < 7 by omega, show ¬((7 : ℕ) < 7) by omega, ↓reduceDIte]
          exact ⟨biu_bipAdj_IS (P.hus _) (P.hxs _) (hu7_nA ⟨2, by omega⟩ (by dsimp; omega) hn3),
            biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hgf ⟨2, by omega⟩),
            biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hfg ⟨3, by omega⟩),
            biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hgf ⟨3, by omega⟩),
            biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hfg ⟨4, by omega⟩),
            biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hgf ⟨4, by omega⟩),
            biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hfg ⟨5, by omega⟩),
            biu_bipAdj_SI (P.hxs _) (P.hus _) (hu0_nA ⟨5, by omega⟩ hn5).symm,
            biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hfg ⟨0, by omega⟩),
            biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hgf ⟨0, by omega⟩),
            biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hfg ⟨1, by omega⟩),
            biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hgf ⟨1, by omega⟩),
            biu_bipAdj_IS (P.hus _) hxStarS (hx_A ⟨2, by omega⟩ hrA).symm,
            biu_bipAdj_SI hxStarS (P.hus _) (hx_A ⟨6, by omega⟩ h6A),
            biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hfg ⟨6, by omega⟩)⟩
        have := hmax (idxL.map e) hnd hch; simp only [idxL, List.length_map, List.length_cons, List.length_nil] at this; omega
      · have hr3 : r = ⟨3, by omega⟩ := Fin.ext hr
        rw [hr3] at hAeq hrA
        have hn4 : (⟨4, by omega⟩ : Fin 7) ∉ A := by rw [hAeq]; simp [Fin.ext_iff]
        have hn5 : (⟨5, by omega⟩ : Fin 7) ∉ A := by rw [hAeq]; simp [Fin.ext_iff]
        let idxL : List (Fin 8 ⊕ Fin 8) :=
          [Sum.inr 7, Sum.inl 3, Sum.inr 4, Sum.inl 4, Sum.inr 5, Sum.inl 5, Sum.inr 0, Sum.inl 0,
           Sum.inr 1, Sum.inl 1, Sum.inr 2, Sum.inl 2, Sum.inr 3, Sum.inl 7, Sum.inr 6, Sum.inl 6]
        have hnd : (idxL.map e).Nodup := List.Nodup.map he (by decide)
        have hch : (idxL.map e).IsChain (BipAdj G S I) := by
          simp only [idxL, e, biu_oddI7_embed, List.map_cons, List.map_nil, List.isChain_cons_cons,
            List.isChain_singleton, and_true, Fin.val_zero, Fin.val_one, Fin.val_two,
            show (3 : Fin 8).1 = 3 by rfl, show (4 : Fin 8).1 = 4 by rfl, show (5 : Fin 8).1 = 5 by rfl,
            show (6 : Fin 8).1 = 6 by rfl, show (7 : Fin 8).1 = 7 by rfl,
            show (0 : ℕ) < 7 by omega, show (1 : ℕ) < 7 by omega, show (2 : ℕ) < 7 by omega,
            show (3 : ℕ) < 7 by omega, show (4 : ℕ) < 7 by omega, show (5 : ℕ) < 7 by omega,
            show (6 : ℕ) < 7 by omega, show ¬((7 : ℕ) < 7) by omega, ↓reduceDIte]
          exact ⟨biu_bipAdj_IS (P.hus _) (P.hxs _) (hu7_nA ⟨3, by omega⟩ (by dsimp; omega) hn4),
            biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hgf ⟨3, by omega⟩),
            biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hfg ⟨4, by omega⟩),
            biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hgf ⟨4, by omega⟩),
            biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hfg ⟨5, by omega⟩),
            biu_bipAdj_SI (P.hxs _) (P.hus _) (hu0_nA ⟨5, by omega⟩ hn5).symm,
            biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hfg ⟨0, by omega⟩),
            biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hgf ⟨0, by omega⟩),
            biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hfg ⟨1, by omega⟩),
            biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hgf ⟨1, by omega⟩),
            biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hfg ⟨2, by omega⟩),
            biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hgf ⟨2, by omega⟩),
            biu_bipAdj_IS (P.hus _) hxStarS (hx_A ⟨3, by omega⟩ hrA).symm,
            biu_bipAdj_SI hxStarS (P.hus _) (hx_A ⟨6, by omega⟩ h6A),
            biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hfg ⟨6, by omega⟩)⟩
        have := hmax (idxL.map e) hnd hch; simp only [idxL, List.length_map, List.length_cons, List.length_nil] at this; omega
      · have hr4 : r = ⟨4, by omega⟩ := Fin.ext hr
        rw [hr4] at hAeq hrA
        have hn5 : (⟨5, by omega⟩ : Fin 7) ∉ A := by rw [hAeq]; simp [Fin.ext_iff]
        let idxL : List (Fin 8 ⊕ Fin 8) :=
          [Sum.inr 7, Sum.inl 4, Sum.inr 5, Sum.inl 5, Sum.inr 0, Sum.inl 0, Sum.inr 1, Sum.inl 1,
           Sum.inr 2, Sum.inl 2, Sum.inr 3, Sum.inl 3, Sum.inr 4, Sum.inl 7, Sum.inr 6, Sum.inl 6]
        have hnd : (idxL.map e).Nodup := List.Nodup.map he (by decide)
        have hch : (idxL.map e).IsChain (BipAdj G S I) := by
          simp only [idxL, e, biu_oddI7_embed, List.map_cons, List.map_nil, List.isChain_cons_cons,
            List.isChain_singleton, and_true, Fin.val_zero, Fin.val_one, Fin.val_two,
            show (3 : Fin 8).1 = 3 by rfl, show (4 : Fin 8).1 = 4 by rfl, show (5 : Fin 8).1 = 5 by rfl,
            show (6 : Fin 8).1 = 6 by rfl, show (7 : Fin 8).1 = 7 by rfl,
            show (0 : ℕ) < 7 by omega, show (1 : ℕ) < 7 by omega, show (2 : ℕ) < 7 by omega,
            show (3 : ℕ) < 7 by omega, show (4 : ℕ) < 7 by omega, show (5 : ℕ) < 7 by omega,
            show (6 : ℕ) < 7 by omega, show ¬((7 : ℕ) < 7) by omega, ↓reduceDIte]
          exact ⟨biu_bipAdj_IS (P.hus _) (P.hxs _) (hu7_nA ⟨4, by omega⟩ (by dsimp; omega) hn5),
            biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hgf ⟨4, by omega⟩),
            biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hfg ⟨5, by omega⟩),
            biu_bipAdj_SI (P.hxs _) (P.hus _) (hu0_nA ⟨5, by omega⟩ hn5).symm,
            biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hfg ⟨0, by omega⟩),
            biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hgf ⟨0, by omega⟩),
            biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hfg ⟨1, by omega⟩),
            biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hgf ⟨1, by omega⟩),
            biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hfg ⟨2, by omega⟩),
            biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hgf ⟨2, by omega⟩),
            biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hfg ⟨3, by omega⟩),
            biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hgf ⟨3, by omega⟩),
            biu_bipAdj_IS (P.hus _) hxStarS (hx_A ⟨4, by omega⟩ hrA).symm,
            biu_bipAdj_SI hxStarS (P.hus _) (hx_A ⟨6, by omega⟩ h6A),
            biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hfg ⟨6, by omega⟩)⟩
        have := hmax (idxL.map e) hnd hch; simp only [idxL, List.length_map, List.length_cons, List.length_nil] at this; omega
      · have hr5 : r = ⟨5, by omega⟩ := Fin.ext hr
        rw [hr5] at hAeq hrA
        have hn2 : (⟨2, by omega⟩ : Fin 7) ∉ A := by rw [hAeq]; simp [Fin.ext_iff]
        have hn4 : (⟨4, by omega⟩ : Fin 7) ∉ A := by rw [hAeq]; simp [Fin.ext_iff]
        let idxL : List (Fin 8 ⊕ Fin 8) :=
          [Sum.inr 0, Sum.inl 4, Sum.inr 4, Sum.inl 3, Sum.inr 3, Sum.inl 2, Sum.inr 2, Sum.inl 1,
           Sum.inr 7, Sum.inl 6, Sum.inr 6, Sum.inl 5, Sum.inr 5, Sum.inl 7, Sum.inr 1, Sum.inl 0]
        have hnd : (idxL.map e).Nodup := List.Nodup.map he (by decide)
        have hch : (idxL.map e).IsChain (BipAdj G S I) := by
          simp only [idxL, e, biu_oddI7_embed, List.map_cons, List.map_nil, List.isChain_cons_cons,
            List.isChain_singleton, and_true, Fin.val_zero, Fin.val_one, Fin.val_two,
            show (3 : Fin 8).1 = 3 by rfl, show (4 : Fin 8).1 = 4 by rfl, show (5 : Fin 8).1 = 5 by rfl,
            show (6 : Fin 8).1 = 6 by rfl, show (7 : Fin 8).1 = 7 by rfl,
            show (0 : ℕ) < 7 by omega, show (1 : ℕ) < 7 by omega, show (2 : ℕ) < 7 by omega,
            show (3 : ℕ) < 7 by omega, show (4 : ℕ) < 7 by omega, show (5 : ℕ) < 7 by omega,
            show (6 : ℕ) < 7 by omega, show ¬((7 : ℕ) < 7) by omega, ↓reduceDIte]
          exact ⟨biu_bipAdj_IS (P.hus _) (P.hxs _) (hu0_nA ⟨4, by omega⟩ hn4),
            biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨4, by omega⟩).symm,
            biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf ⟨3, by omega⟩).symm,
            biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨3, by omega⟩).symm,
            biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf ⟨2, by omega⟩).symm,
            biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨2, by omega⟩).symm,
            biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf ⟨1, by omega⟩).symm,
            biu_bipAdj_SI (P.hxs _) (P.hus _) (hu7_nA ⟨1, by omega⟩ (by dsimp; omega) hn2).symm,
            biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf ⟨6, by omega⟩).symm,
            biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨6, by omega⟩).symm,
            biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf ⟨5, by omega⟩).symm,
            biu_bipAdj_SI (P.hxs _) (P.hus _) (P.hfg ⟨5, by omega⟩).symm,
            biu_bipAdj_IS (P.hus _) hxStarS (hx_A ⟨5, by omega⟩ hrA).symm,
            biu_bipAdj_SI hxStarS (P.hus _) (hx_A ⟨1, by omega⟩ h1A),
            biu_bipAdj_IS (P.hus _) (P.hxs _) (P.hgf ⟨0, by omega⟩).symm⟩
        have := hmax (idxL.map e) hnd hch; simp only [idxL, List.length_map, List.length_cons, List.length_nil] at this; omega

omit [Fintype α] in
/-- Unified Case 3 of Longest-Path Bipartite Dirac (`|P| = 2p + 1 ≤ 15`, ends in `I`). -/
private lemma biu_k4_m8_lp_oddI {G : SimpleGraph α} {S I : Finset α} {p : ℕ}
    (hdisj : Disjoint S I) (hSc : S.card = 8) (hIc : I.card = 8)
    (hdegI : open scoped Classical in ∀ u ∈ I, 4 ≤ (S.filter (G.Adj u)).card)
    (hdegS_ge3 : open scoped Classical in ∀ x ∈ S, 3 ≤ (I.filter (G.Adj x)).card)
    (hHall : open scoped Classical in ∀ X ⊆ S, 2 ≤ X.card → X.card < 8 →
      X.card + 1 ≤ (I.filter (fun u => ∃ x ∈ X, G.Adj x u)).card)
    (hp7 : p ≤ 7) (P : OddIAltPath G S I p)
    (hmax : ∀ L : List α, L.Nodup → L.IsChain (BipAdj G S I) → L.length ≤ 2 * p + 1) :
    False := by
  classical
  have hsplit := fun Q => biu_k4_m8_lp_oddI_split hdisj hSc hIc hdegI hdegS_ge3 hp7 Q hmax
  obtain ⟨hP_N0, hp4, hP_out⟩ := hsplit P
  let Xim := Finset.univ.image P.xs
  let Uim := Finset.univ.image P.us
  have hXim_sub : Xim ⊆ S := fun x hx => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact P.hxs i
  have hUim_sub : Uim ⊆ I := fun u hu => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu; exact P.hus i
  have hXim_c : Xim.card = p := by rw [Finset.card_image_of_injective _ P.hxs_inj, Finset.card_fin]
  have hUim_c : Uim.card = p + 1 := by rw [Finset.card_image_of_injective _ P.hus_inj, Finset.card_fin]
  have hSX_c : (S \ Xim).card = 8 - p := by rw [Finset.card_sdiff_of_subset hXim_sub, hSc, hXim_c]
  have hIU_c : (I \ Uim).card = 7 - p := by rw [Finset.card_sdiff_of_subset hUim_sub, hIc, hUim_c]; omega
  let A : Finset (Fin p) := Finset.univ.filter (fun j => ¬G.Adj (P.us ⟨0, by omega⟩) (P.xs j))
  have hA_def : ∀ j : Fin p, j ∈ A ↔ ¬G.Adj (P.us ⟨0, by omega⟩) (P.xs j) := fun j => by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
  have h0nA : (⟨0, by omega⟩ : Fin p) ∉ A := fun h => (hA_def _).mp h (P.hfg ⟨0, by omega⟩)
  have hAc : A.card = p - 4 := by
    let C0 : Finset (Fin p) := Finset.univ.filter (fun j => G.Adj (P.us ⟨0, by omega⟩) (P.xs j))
    have hdisjCA : Disjoint C0 A := Finset.disjoint_left.mpr (fun j h1 h2 => (hA_def j).mp h2 (Finset.mem_filter.mp h1).2)
    have hun : C0 ∪ A = Finset.univ := by
      ext j; simp only [Finset.mem_union, Finset.mem_univ, iff_true, C0, A, Finset.mem_filter, true_and]
      exact em _
    have hC0_ge4 : 4 ≤ C0.card := by
      have hcard : C0.card = (S.filter (G.Adj (P.us ⟨0, by omega⟩))).card := by
        refine Finset.card_bij (fun j _ => P.xs j)
          (fun j hj => Finset.mem_filter.mpr ⟨P.hxs j, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ _ _ h => P.hxs_inj h)
          (fun x hx => by
            obtain ⟨j, rfl⟩ := hP_N0 x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
            exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩, rfl⟩)
      have := hdegI _ (P.hus ⟨0, by omega⟩); omega
    obtain ⟨x0, hx0_mem⟩ := Finset.card_pos.mp (by omega : 0 < (S \ Xim).card)
    have hx0_out : ∀ j : Fin p, P.xs j ≠ x0 := fun j h =>
      (Finset.mem_sdiff.mp hx0_mem).2 (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h⟩)
    obtain ⟨hx0_nend, _, hx0_iff⟩ := hP_out x0 (Finset.mem_sdiff.mp hx0_mem).1 hx0_out
    have hA_ge : p - 4 ≤ A.card := by
      have hsub : I.filter (G.Adj x0) ⊆ (I \ Uim) ∪ A.image (fun j : Fin p => P.us ⟨j.1, by omega⟩) := by
        intro u hu
        have huI := (Finset.mem_filter.mp hu).1
        have hxu := (Finset.mem_filter.mp hu).2
        by_cases huU : u ∈ Uim
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp huU
          have hip : i.1 < p := by
            by_contra hge; exact hx0_nend ((Fin.ext (by dsimp; omega) : i = ⟨p, by omega⟩) ▸ hxu)
          exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨⟨i.1, hip⟩, (hA_def _).mpr ((hx0_iff ⟨i.1, hip⟩).mp hxu), rfl⟩)
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨huI, huU⟩)
      have hle := (hdegS_ge3 x0 (Finset.mem_sdiff.mp hx0_mem).1).trans
        ((Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_left Finset.card_image_le _)))
      omega
    have hsum := Finset.card_union_of_disjoint hdisjCA
    rw [hun, Finset.card_fin] at hsum; omega
  have hN_out_sub : I.filter (fun u => ∃ x ∈ S \ Xim, G.Adj x u) ⊆
      (I \ Uim) ∪ A.image (fun j : Fin p => P.us ⟨j.1, by omega⟩) := by
    intro u hu
    have huI := (Finset.mem_filter.mp hu).1
    obtain ⟨x, hx_mem, hxu⟩ := (Finset.mem_filter.mp hu).2
    have hx_out : ∀ j : Fin p, P.xs j ≠ x := fun j h =>
      (Finset.mem_sdiff.mp hx_mem).2 (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h⟩)
    obtain ⟨hx_nend, _, hx_iff⟩ := hP_out x (Finset.mem_sdiff.mp hx_mem).1 hx_out
    by_cases huU : u ∈ Uim
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp huU
      have hip : i.1 < p := by
        by_contra hge; exact hx_nend ((Fin.ext (by dsimp; omega) : i = ⟨p, by omega⟩) ▸ hxu)
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨⟨i.1, hip⟩, (hA_def _).mpr ((hx_iff ⟨i.1, hip⟩).mp hxu), rfl⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨huI, huU⟩)
  by_cases hp5 : p ≤ 5
  · have hH := hHall (S \ Xim) Finset.sdiff_subset (by omega) (by omega)
    have hle := (Finset.card_le_card hN_out_sub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _))
    omega
  have huend_nA : ∀ (x : α), x ∈ S → (∀ j : Fin p, P.xs j ≠ x) →
      ∀ (i : Fin p) (_hi : i.1 + 1 < p), (⟨i.1 + 1, by omega⟩ : Fin p) ∉ A → G.Adj (P.us ⟨p, by omega⟩) (P.xs i) := by
    intro x hxS hx_out i hi hnotA
    let Prev := biu_oddI_rev P
    have hPrev_out : ∀ j : Fin p, Prev.xs j ≠ x := fun _ => hx_out _
    have hiff := (hsplit Prev).2.2 x hxS hPrev_out |>.2.2 ⟨p - 1 - i.1, by omega⟩
    have hqu : Prev.us ⟨0, by omega⟩ = P.us ⟨p, by omega⟩ := congrArg P.us (Fin.ext (by simp))
    have hqx : Prev.xs ⟨p - 1 - i.1, by omega⟩ = P.xs i := congrArg P.xs (Fin.ext (by dsimp [Prev, biu_oddI_rev]; omega))
    have hqu2 : Prev.us ⟨p - 1 - i.1, by omega⟩ = P.us ⟨i.1 + 1, by omega⟩ :=
      congrArg P.us (Fin.ext (by dsimp [Prev, biu_oddI_rev]; omega))
    rw [hqu, hqx, hqu2] at hiff
    by_contra hna
    have hx_adj : G.Adj x (P.us ⟨i.1 + 1, by omega⟩) := hiff.mpr hna
    exact hnotA ((hA_def _).mpr (((hP_out x hxS hx_out).2.2 ⟨i.1 + 1, by omega⟩).mp hx_adj))
  by_cases hp6 : p = 6
  · subst hp6
    obtain ⟨x1, hx1_mem, x2, hx2_mem, hx12⟩ := Finset.one_lt_card.mp (by omega : 1 < (S \ Xim).card)
    obtain ⟨uStar, huStar_mem⟩ := Finset.card_pos.mp (by omega : 0 < (I \ Uim).card)
    have hx1S := (Finset.mem_sdiff.mp hx1_mem).1
    have hx2S := (Finset.mem_sdiff.mp hx2_mem).1
    have huStarI := (Finset.mem_sdiff.mp huStar_mem).1
    have hx1_out : ∀ i : Fin 6, P.xs i ≠ x1 := fun i h =>
      (Finset.mem_sdiff.mp hx1_mem).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩)
    have hx2_out : ∀ i : Fin 6, P.xs i ≠ x2 := fun i h =>
      (Finset.mem_sdiff.mp hx2_mem).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩)
    have huStar_out : ∀ i : Fin 7, P.us i ≠ uStar := fun i h =>
      (Finset.mem_sdiff.mp huStar_mem).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩)
    exact biu_k4_m8_lp_oddI_p6 hdisj P hmax hx1S hx2S huStarI hx12 hx1_out hx2_out huStar_out
      ((hP_out x1 hx1S hx1_out).2.1 uStar huStarI huStar_out)
      ((hP_out x2 hx2S hx2_out).2.1 uStar huStarI huStar_out)
      (by omega) h0nA
      (fun j hjA => ((hP_out x1 hx1S hx1_out).2.2 j).mpr ((hA_def j).mp hjA))
      (fun i hi => by by_contra hna; exact hi ((hA_def i).mpr hna))
      (fun i hi hnotA => huend_nA x1 hx1S hx1_out i (by omega) hnotA)
  · have hp_eq7 : p = 7 := by omega
    subst hp_eq7
    obtain ⟨xStar, hxStar_mem⟩ := Finset.card_pos.mp (by omega : 0 < (S \ Xim).card)
    have hxStarS := (Finset.mem_sdiff.mp hxStar_mem).1
    have hxStar_out : ∀ i : Fin 7, P.xs i ≠ xStar := fun i h =>
      (Finset.mem_sdiff.mp hxStar_mem).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩)
    exact biu_k4_m8_lp_oddI_p7 hdisj P hmax hxStarS hxStar_out (by omega) h0nA
      (fun j hjA => ((hP_out xStar hxStarS hxStar_out).2.2 j).mpr ((hA_def j).mp hjA))
      (fun i hi => by by_contra hna; exact hi ((hA_def i).mpr hna))
      (fun i hi hnotA => huend_nA xStar hxStarS hxStar_out i (by omega) hnotA)

omit [Fintype α] [DecidableEq α] in
/-- Parity invariant for any `BipAdj`-chain starting in `S` (or `I`). -/
private lemma biu_bipAdj_chain_parity {G : SimpleGraph α} {S I : Finset α}
    (hdisj : Disjoint S I) :
    ∀ (L : List α), L.IsChain (BipAdj G S I) →
      (∀ (h0 : 0 < L.length), L[0] ∈ S →
        ∀ (i : ℕ) (hi : i < L.length), (i % 2 = 0 → L[i] ∈ S) ∧ (i % 2 = 1 → L[i] ∈ I)) ∧
      (∀ (h0 : 0 < L.length), L[0] ∈ I →
        ∀ (i : ℕ) (hi : i < L.length), (i % 2 = 0 → L[i] ∈ I) ∧ (i % 2 = 1 → L[i] ∈ S)) := by
  intro L hch
  refine ⟨fun h0 hS0 i hi => ?_, fun h0 hI0 i hi => ?_⟩
  · induction i with
    | zero => exact ⟨fun _ => hS0, fun h => by omega⟩
    | succ k ih =>
      have hprev := ih (by omega)
      have hstep : BipAdj G S I L[k] L[k + 1] := (List.isChain_iff_getElem.mp hch) k hi
      by_cases hk : k % 2 = 0
      · have hkS : L[k] ∈ S := hprev.1 hk
        have hk1I : L[k + 1] ∈ I := hstep.2.elim (fun h => h.2)
          (fun h => (Finset.disjoint_left.mp hdisj hkS h.1).elim)
        exact ⟨fun h => by omega, fun _ => hk1I⟩
      · have hkI : L[k] ∈ I := hprev.2 (by omega)
        have hk1S : L[k + 1] ∈ S := hstep.2.elim
          (fun h => (Finset.disjoint_left.mp hdisj h.1 hkI).elim) (fun h => h.2)
        exact ⟨fun _ => hk1S, fun h => by omega⟩
  · induction i with
    | zero => exact ⟨fun _ => hI0, fun h => by omega⟩
    | succ k ih =>
      have hprev := ih (by omega)
      have hstep : BipAdj G S I L[k] L[k + 1] := (List.isChain_iff_getElem.mp hch) k hi
      by_cases hk : k % 2 = 0
      · have hkI : L[k] ∈ I := hprev.1 hk
        have hk1S : L[k + 1] ∈ S := hstep.2.elim
          (fun h => (Finset.disjoint_left.mp hdisj h.1 hkI).elim) (fun h => h.2)
        exact ⟨fun h => by omega, fun _ => hk1S⟩
      · have hkS : L[k] ∈ S := hprev.2 (by omega)
        have hk1I : L[k + 1] ∈ I := hstep.2.elim (fun h => h.2)
          (fun h => (Finset.disjoint_left.mp hdisj hkS h.1).elim)
        exact ⟨fun _ => hk1I, fun h => by omega⟩

/-- **Longest-Path Bipartite Dirac for `(κ = 4, |I| = 8)`**:
if every `x ∈ S` has `3 ≤ deg_I(x) ≤ 5`, every `u ∈ I` has `4 ≤ deg_S(u)`, and strict Hall holds
on `S`, then `G` unconditionally has a Hamiltonian path (for arbitrary `|S_{≤ 3}|`). -/
private lemma biu_k4_m8_minDegS_ge3 [Nonempty α]
    {G : SimpleGraph α} {S I : Finset α}
    (hdisj : Disjoint S I) (hcov : S ∪ I = Finset.univ)
    (hSc : S.card = 8) (hIc : I.card = 8)
    (hdegI : open scoped Classical in ∀ u ∈ I, 4 ≤ (S.filter (G.Adj u)).card)
    (hdegS_ge3 : open scoped Classical in ∀ x ∈ S, 3 ≤ (I.filter (G.Adj x)).card)
    (hdegS_le5 : open scoped Classical in ∀ x ∈ S, (I.filter (G.Adj x)).card ≤ 5)
    (hHall : open scoped Classical in ∀ X ⊆ S, 2 ≤ X.card → X.card < 8 →
      X.card + 1 ≤ (I.filter (fun u => ∃ x ∈ X, G.Adj x u)).card) :
    HasHamiltonianPath G := by
  classical
  have hcard16 : Fintype.card α = 16 := by
    have := Finset.card_union_of_disjoint hdisj; rw [hcov, Finset.card_univ] at this; omega
  have hlen_le16 : ∀ L : List α, L.Nodup → L.IsChain (BipAdj G S I) → L.length ≤ 16 := by
    intro L hnd _
    calc L.length = L.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      _ ≤ (Finset.univ : Finset α).card := Finset.card_le_univ _
      _ = 16 := by rw [Finset.card_univ, hcard16]
  have hex_ub : ∃ N : ℕ, ∀ L : List α, L.Nodup → L.IsChain (BipAdj G S I) → L.length ≤ N := ⟨16, hlen_le16⟩
  let M := Nat.find hex_ub
  have hM_max : ∀ L : List α, L.Nodup → L.IsChain (BipAdj G S I) → L.length ≤ M := Nat.find_spec hex_ub
  have hM_le16 : M ≤ 16 := Nat.find_min' hex_ub hlen_le16
  have hM_ge2 : 2 ≤ M := by
    obtain ⟨x0, hx0S⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    obtain ⟨u0, hu0⟩ := Finset.card_pos.mp (by have := hdegS_ge3 x0 hx0S; omega : 0 < (I.filter (G.Adj x0)).card)
    have hxu := (Finset.mem_filter.mp hu0).2
    have hne : x0 ≠ u0 := fun h => Finset.disjoint_left.mp hdisj hx0S (h ▸ (Finset.mem_filter.mp hu0).1)
    have hnd : ([x0, u0] : List α).Nodup := by simp [hne]
    have hch : ([x0, u0] : List α).IsChain (BipAdj G S I) := by
      simp [biu_bipAdj_SI hx0S (Finset.mem_filter.mp hu0).1 hxu]
    exact hM_max [x0, u0] hnd hch
  have hex_M : ∃ L : List α, L.Nodup ∧ L.IsChain (BipAdj G S I) ∧ L.length = M := by
    have hnot := Nat.find_min hex_ub (show M - 1 < M by omega)
    push Not at hnot
    obtain ⟨L, hnd, hch, hgt⟩ := hnot
    exact ⟨L, hnd, hch, by have := hM_max L hnd hch; omega⟩
  obtain ⟨L, hLnd, hLch, hLlen⟩ := hex_M
  by_cases hM16 : M = 16
  · exact biu_hamPath_of_altPath16 hdisj hcov hSc hIc hLnd hLch (by omega)
  exfalso
  have hM15 : M ≤ 15 := by omega
  have hL0_mem : L[0]'(by omega) ∈ S ∨ L[0]'(by omega) ∈ I := by
    have h1 := (List.isChain_iff_getElem.mp hLch) 0 (by omega)
    exact h1.2.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  by_cases hMev : M % 2 = 0
  · let p := M / 2
    have hMp : M = 2 * p := by omega
    have hL' : ∃ (L' : List α) (hlen' : L'.length = 2 * p), L'.Nodup ∧ L'.IsChain (BipAdj G S I) ∧ L'[0]'(by omega) ∈ S := by
      rcases hL0_mem with hS0 | hI0
      · exact ⟨L, by omega, hLnd, hLch, hS0⟩
      · refine ⟨L.reverse, by simp [hLlen, hMp], List.nodup_reverse.mpr hLnd, biu_isChain_bipAdj_reverse hLch, ?_⟩
        rw [List.getElem_reverse]
        exact ((biu_bipAdj_chain_parity hdisj L hLch).2 (by omega) hI0 (L.length - 1 - 0) (by omega)).2 (by omega)
    obtain ⟨L', hlen', hnd', hch', hS0'⟩ := hL'
    have hpar := (biu_bipAdj_chain_parity hdisj L' hch').1 (by omega) hS0'
    let P : EvenAltPath G S I p :=
      { xs := fun i => L'[2 * i.1]'(by omega)
        us := fun i => L'[2 * i.1 + 1]'(by omega)
        hxs := fun i => (hpar (2 * i.1) (by omega)).1 (by omega)
        hus := fun i => (hpar (2 * i.1 + 1) (by omega)).2 (by omega)
        hxs_inj := fun i j h => by
          have := List.nodup_iff_injective_getElem.mp hnd' (a₁ := ⟨2 * i.1, by omega⟩) (a₂ := ⟨2 * j.1, by omega⟩) h
          have := congrArg Fin.val this; dsimp at this; exact Fin.ext (by omega)
        hus_inj := fun i j h => by
          have := List.nodup_iff_injective_getElem.mp hnd' (a₁ := ⟨2 * i.1 + 1, by omega⟩) (a₂ := ⟨2 * j.1 + 1, by omega⟩) h
          have := congrArg Fin.val this; dsimp at this; exact Fin.ext (by omega)
        hfg := fun i => ((List.isChain_iff_getElem.mp hch') (2 * i.1) (by omega)).1
        hgf := fun i hi => ((List.isChain_iff_getElem.mp hch') (2 * i + 1) (by omega)).1 }
    exact biu_k4_m8_lp_even hdisj hSc hIc hdegI hdegS_ge3 hHall (by omega) (by omega) P
      (fun L'' h1 h2 => by have := hM_max L'' h1 h2; omega)
  · let p := M / 2
    have hMp : M = 2 * p + 1 := by omega
    rcases hL0_mem with hS0 | hI0
    · have hpar := (biu_bipAdj_chain_parity hdisj L hLch).1 (by omega) hS0
      let P : OddSAltPath G S I p :=
        { xs := fun i => L[2 * i.1]'(by omega)
          us := fun i => L[2 * i.1 + 1]'(by omega)
          hxs := fun i => (hpar (2 * i.1) (by omega)).1 (by omega)
          hus := fun i => (hpar (2 * i.1 + 1) (by omega)).2 (by omega)
          hxs_inj := fun i j h => by
            have := List.nodup_iff_injective_getElem.mp hLnd (a₁ := ⟨2 * i.1, by omega⟩) (a₂ := ⟨2 * j.1, by omega⟩) h
            have := congrArg Fin.val this; dsimp at this; exact Fin.ext (by omega)
          hus_inj := fun i j h => by
            have := List.nodup_iff_injective_getElem.mp hLnd (a₁ := ⟨2 * i.1 + 1, by omega⟩) (a₂ := ⟨2 * j.1 + 1, by omega⟩) h
            have := congrArg Fin.val this; dsimp at this; exact Fin.ext (by omega)
          hfg := fun i => ((List.isChain_iff_getElem.mp hLch) (2 * i.1) (by omega)).1
          hgf := fun i => ((List.isChain_iff_getElem.mp hLch) (2 * i.1 + 1) (by omega)).1 }
      exact biu_k4_m8_lp_oddS hdisj hSc hIc hdegI hdegS_ge3 hdegS_le5 hHall (by omega) P
        (fun L'' h1 h2 => by have := hM_max L'' h1 h2; omega)
    · have hpar := (biu_bipAdj_chain_parity hdisj L hLch).2 (by omega) hI0
      let P : OddIAltPath G S I p :=
        { us := fun i => L[2 * i.1]'(by omega)
          xs := fun i => L[2 * i.1 + 1]'(by omega)
          hus := fun i => (hpar (2 * i.1) (by omega)).1 (by omega)
          hxs := fun i => (hpar (2 * i.1 + 1) (by omega)).2 (by omega)
          hus_inj := fun i j h => by
            have := List.nodup_iff_injective_getElem.mp hLnd (a₁ := ⟨2 * i.1, by omega⟩) (a₂ := ⟨2 * j.1, by omega⟩) h
            have := congrArg Fin.val this; dsimp at this; exact Fin.ext (by omega)
          hxs_inj := fun i j h => by
            have := List.nodup_iff_injective_getElem.mp hLnd (a₁ := ⟨2 * i.1 + 1, by omega⟩) (a₂ := ⟨2 * j.1 + 1, by omega⟩) h
            have := congrArg Fin.val this; dsimp at this; exact Fin.ext (by omega)
          hfg := fun i => ((List.isChain_iff_getElem.mp hLch) (2 * i.1) (by omega)).1
          hgf := fun i => ((List.isChain_iff_getElem.mp hLch) (2 * i.1 + 1) (by omega)).1 }
      exact biu_k4_m8_lp_oddI hdisj hSc hIc hdegI hdegS_ge3 hHall (by omega) P
        (fun L'' h1 h2 => by have := hM_max L'' h1 h2; omega)

/-! ### Section 4: Low-Degree Cases of `(κ = 4, |I| = 8)` and `wow199_traceable_of_balanced_indep_k4_m8` -/

/-- Universal 1-peel Bondy–Chvátal criterion for `(κ = 4, |I| = 8)`. -/
private lemma biu_k4_m8_peel1_ok [Nonempty α]
    {G : SimpleGraph α} {S I : Finset α}
    (hdisj : Disjoint S I) (hcov : S ∪ I = Finset.univ)
    (hSc : S.card = 8) (hIc : I.card = 8)
    (hdegI : open scoped Classical in ∀ u ∈ I, 4 ≤ (S.filter (G.Adj u)).card)
    {x₁ u₁ : α} (hx₁ : x₁ ∈ S) (hu₁ : u₁ ∈ I) (h1 : G.Adj x₁ u₁)
    (hI_le3 : open scoped Classical in
      ((I \ {u₁}).filter (fun u => ((S \ {x₁}).filter (G.Adj u)).card ≤ 3)).card ≤ 1)
    (hS_ge2 : open scoped Classical in ∀ y ∈ S \ {x₁}, 2 ≤ ((I \ {u₁}).filter (G.Adj y)).card)
    (hS_le2 : open scoped Classical in
      ((S \ {x₁}).filter (fun y => ((I \ {u₁}).filter (G.Adj y)).card ≤ 2)).card ≤ 1)
    (hS_le3 : open scoped Classical in
      ((S \ {x₁}).filter (fun y => ((I \ {u₁}).filter (G.Adj y)).card ≤ 3)).card ≤ 2) :
    HasHamiltonianPath G := by
  classical
  have hlink : ∃ y ∈ S \ {x₁}, G.Adj u₁ y := by
    have hge := biu_card_filter_sdiff_ge (G := G) S {x₁} u₁
    rw [Finset.card_singleton] at hge
    have h4 := hdegI u₁ hu₁
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < ((S \ {x₁}).filter (G.Adj u₁)).card)
    exact ⟨y, (Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2⟩
  refine biu_hamPath_of_peel1 hdisj hcov hSc hIc (by omega) hx₁ hu₁ h1 hlink ?_
  intro r q hr hq hrq ⟨hS_bad, hI_bad⟩
  have hI_ge3 : ∀ u ∈ I \ {u₁}, 3 ≤ ((S \ {x₁}).filter (G.Adj u)).card := fun u hu => by
    have hge := biu_card_filter_sdiff_ge (G := G) S {x₁} u
    rw [Finset.card_singleton] at hge
    have := hdegI u (Finset.mem_sdiff.mp hu).1; omega
  by_cases hq2 : q ≤ 2
  · have hzero : ((I \ {u₁}).filter (fun u => ((S \ {x₁}).filter (G.Adj u)).card ≤ q)).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (fun u hu => by have := hI_ge3 u hu; omega))
    omega
  · by_cases hq3 : q = 3
    · subst hq3; omega
    · have hq4 : 4 ≤ q := by omega
      by_cases hr1 : r ≤ 1
      · have hzero : ((S \ {x₁}).filter (fun y => ((I \ {u₁}).filter (G.Adj y)).card ≤ r)).card = 0 :=
          Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (fun y hy => by have := hS_ge2 y hy; omega))
        omega
      · by_cases hr2 : r = 2
        · subst hr2; omega
        · have hr3 : r = 3 := by omega
          subst hr3; omega

/-- Universal 2-peel Bondy–Chvátal criterion for `(κ = 4, |I| = 8)`. -/
private lemma biu_k4_m8_peel2_ok [Nonempty α]
    {G : SimpleGraph α} {S I : Finset α}
    (hdisj : Disjoint S I) (hcov : S ∪ I = Finset.univ)
    (hSc : S.card = 8) (hIc : I.card = 8)
    (hdegI : open scoped Classical in ∀ u ∈ I, 4 ≤ (S.filter (G.Adj u)).card)
    {x₁ x₂ u₁ u₂ : α} (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S) (hx12 : x₁ ≠ x₂)
    (hu₁ : u₁ ∈ I) (hu₂ : u₂ ∈ I) (hu12 : u₁ ≠ u₂)
    (h1 : G.Adj x₁ u₁) (h2 : G.Adj x₂ u₁) (h3 : G.Adj x₂ u₂)
    (hI_le2 : open scoped Classical in
      ((I \ {u₁, u₂}).filter (fun u => ((S \ {x₁, x₂}).filter (G.Adj u)).card ≤ 2)).card ≤ 1)
    (hI_le3 : open scoped Classical in
      ((I \ {u₁, u₂}).filter (fun u => ((S \ {x₁, x₂}).filter (G.Adj u)).card ≤ 3)).card ≤ 2)
    (hS_ge2 : open scoped Classical in ∀ y ∈ S \ {x₁, x₂}, 2 ≤ ((I \ {u₁, u₂}).filter (G.Adj y)).card)
    (hS_le2 : open scoped Classical in
      ((S \ {x₁, x₂}).filter (fun y => ((I \ {u₁, u₂}).filter (G.Adj y)).card ≤ 2)).card ≤ 1) :
    HasHamiltonianPath G := by
  classical
  have hlink : ∃ y ∈ S \ {x₁, x₂}, G.Adj u₂ y := by
    have hge := biu_card_filter_sdiff_ge (G := G) S {x₁, x₂} u₂
    rw [Finset.card_pair hx12] at hge
    have h4 := hdegI u₂ hu₂
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < ((S \ {x₁, x₂}).filter (G.Adj u₂)).card)
    exact ⟨y, (Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2⟩
  refine biu_hamPath_of_peel2 hdisj hcov hSc hIc (by omega) hx₁ hx₂ hx12 hu₁ hu₂ hu12 h1 h2 h3 hlink ?_
  intro r q hr hq hrq ⟨hS_bad, hI_bad⟩
  have hI_ge2 : ∀ u ∈ I \ {u₁, u₂}, 2 ≤ ((S \ {x₁, x₂}).filter (G.Adj u)).card := fun u hu => by
    have hge := biu_card_filter_sdiff_ge (G := G) S {x₁, x₂} u
    rw [Finset.card_pair hx12] at hge
    have := hdegI u (Finset.mem_sdiff.mp hu).1; omega
  by_cases hq1 : q ≤ 1
  · have hzero : ((I \ {u₁, u₂}).filter (fun u => ((S \ {x₁, x₂}).filter (G.Adj u)).card ≤ q)).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (fun u hu => by have := hI_ge2 u hu; omega))
    omega
  · by_cases hq2 : q = 2
    · subst hq2; omega
    · by_cases hq3 : q = 3
      · subst hq3; omega
      · have hq4 : 4 ≤ q := by omega
        by_cases hr1 : r ≤ 1
        · have hzero : ((S \ {x₁, x₂}).filter (fun y => ((I \ {u₁, u₂}).filter (G.Adj y)).card ≤ r)).card = 0 :=
            Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (fun y hy => by have := hS_ge2 y hy; omega))
          omega
        · have hr2 : r = 2 := by omega
          subst hr2; omega

/-- Universal 3-peel Bondy–Chvátal criterion for `(κ = 4, |I| = 8)`. -/
private lemma biu_k4_m8_peel3_ok [Nonempty α]
    {G : SimpleGraph α} {S I : Finset α}
    (hdisj : Disjoint S I) (hcov : S ∪ I = Finset.univ)
    (hSc : S.card = 8) (hIc : I.card = 8)
    (hdegI : open scoped Classical in ∀ u ∈ I, 4 ≤ (S.filter (G.Adj u)).card)
    {x₁ x₂ x₃ u₁ u₂ u₃ : α}
    (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S) (hx₃ : x₃ ∈ S)
    (hx12 : x₁ ≠ x₂) (hx13 : x₁ ≠ x₃) (hx23 : x₂ ≠ x₃)
    (hu₁ : u₁ ∈ I) (hu₂ : u₂ ∈ I) (hu₃ : u₃ ∈ I)
    (hu12 : u₁ ≠ u₂) (hu13 : u₁ ≠ u₃) (hu23 : u₂ ≠ u₃)
    (h1 : G.Adj x₁ u₁) (h2 : G.Adj x₂ u₁) (h3 : G.Adj x₂ u₂)
    (h4 : G.Adj x₃ u₂) (h5 : G.Adj x₃ u₃)
    (hI_ge2 : open scoped Classical in ∀ u ∈ I \ {u₁, u₂, u₃}, 2 ≤ ((S \ {x₁, x₂, x₃}).filter (G.Adj u)).card)
    (hI_le3 : open scoped Classical in
      ((I \ {u₁, u₂, u₃}).filter (fun u => ((S \ {x₁, x₂, x₃}).filter (G.Adj u)).card ≤ 3)).card ≤ 1)
    (hS_ge2 : open scoped Classical in ∀ y ∈ S \ {x₁, x₂, x₃}, 2 ≤ ((I \ {u₁, u₂, u₃}).filter (G.Adj y)).card) :
    HasHamiltonianPath G := by
  classical
  have hlink : ∃ y ∈ S \ {x₁, x₂, x₃}, G.Adj u₃ y := by
    have hge := biu_card_filter_sdiff_ge (G := G) S {x₁, x₂, x₃} u₃
    rw [Finset.card_insert_of_notMem (by simp [hx12, hx13]), Finset.card_pair hx23] at hge
    have h4' := hdegI u₃ hu₃
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < ((S \ {x₁, x₂, x₃}).filter (G.Adj u₃)).card)
    exact ⟨y, (Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2⟩
  refine biu_hamPath_of_peel3 hdisj hcov hSc hIc (by omega)
    hx₁ hx₂ hx₃ hx12 hx13 hx23 hu₁ hu₂ hu₃ hu12 hu13 hu23 h1 h2 h3 h4 h5 hlink ?_
  intro r q hr hq hrq ⟨hS_bad, hI_bad⟩
  by_cases hq1 : q ≤ 1
  · have hzero : ((I \ {u₁, u₂, u₃}).filter (fun u => ((S \ {x₁, x₂, x₃}).filter (G.Adj u)).card ≤ q)).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (fun u hu => by have := hI_ge2 u hu; omega))
    omega
  · by_cases hq3 : q ≤ 3
    · have hmono : ((I \ {u₁, u₂, u₃}).filter (fun u => ((S \ {x₁, x₂, x₃}).filter (G.Adj u)).card ≤ q)).card ≤ 1 :=
        (Finset.card_le_card (fun u hu => Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hu).1, le_trans (Finset.mem_filter.mp hu).2 hq3⟩)).trans hI_le3
      omega
    · have hq4 : q = 4 := by omega
      have hzero : ((S \ {x₁, x₂, x₃}).filter (fun y => ((I \ {u₁, u₂, u₃}).filter (G.Adj y)).card ≤ r)).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (fun y hy => by have := hS_ge2 y hy; omega))
      omega

omit [Fintype α] in
private lemma biu_sdiff_pair_eq_fst (A : Finset α) (a b : α) : A \ {a, b} = (A \ {a}) \ {b} := by
  rw [Finset.pair_comm]; exact biu_sdiff_pair_eq A b a

omit [Fintype α] in
private lemma biu_card_filter_sdiff_singleton {G : SimpleGraph α} (A : Finset α)
    {u : α} (hu : u ∈ A) (x : α) :
    open scoped Classical in
    ((A \ {u}).filter (G.Adj x)).card + (if G.Adj x u then 1 else 0) = (A.filter (G.Adj x)).card := by
  classical
  have h := biu_card_filter_sdiff_add (G := G) (Finset.singleton_subset_iff.mpr hu) x
  have hs : (({u} : Finset α).filter (G.Adj x)).card = if G.Adj x u then 1 else 0 := by
    split_ifs with hadj
    · simp [Finset.filter_singleton, hadj]
    · simp [Finset.filter_singleton, hadj]
  omega

omit [Fintype α] in
/-- Helper: bound `((I \ {u₁, u₂}).filter (fun u => ((S \ {x₁, x₂}).filter (G.Adj u)).card ≤ 3)).card`
when `N_I(x₁) ⊆ {u₁, u₂}`. -/
private lemma biu_k4_m8_deg_sdiff2_I {G : SimpleGraph α} {S I : Finset α}
    (hdegI : open scoped Classical in ∀ u ∈ I, 4 ≤ (S.filter (G.Adj u)).card)
    {x₁ x₂ u₁ u₂ : α} (_hx12 : x₁ ≠ x₂) (_hu12 : u₁ ≠ u₂)
    (hx₁_sub : ∀ u ∈ I \ {u₁, u₂}, ¬G.Adj x₁ u) :
    open scoped Classical in
    (∀ u ∈ I \ {u₁, u₂}, 3 ≤ ((S \ {x₁, x₂}).filter (G.Adj u)).card) ∧
    ((I \ {u₁, u₂}).filter (fun u => ((S \ {x₁, x₂}).filter (G.Adj u)).card ≤ 3)).card ≤
      ((I \ {u₁, u₂}).filter (G.Adj x₂)).card := by
  classical
  have hge3 : ∀ u ∈ I \ {u₁, u₂}, 3 ≤ ((S \ {x₁, x₂}).filter (G.Adj u)).card := by
    intro u hu
    have h1 := biu_sdiff_pair_eq_fst S x₁ x₂
    have h2 := biu_card_filter_sdiff_ge (G := G) (S \ {x₁}) {x₂} u
    rw [Finset.card_singleton, biu_card_filter_sdiff_eq_of_not_adj S {x₁} u
      (fun b hb h => hx₁_sub u hu ((Finset.mem_singleton.mp hb ▸ h).symm)), ← h1] at h2
    have := hdegI u (Finset.mem_sdiff.mp hu).1; omega
  refine ⟨hge3, Finset.card_le_card (fun u hu => ?_)⟩
  have huI' := (Finset.mem_filter.mp hu).1
  have hle3 := (Finset.mem_filter.mp hu).2
  refine Finset.mem_filter.mpr ⟨huI', ?_⟩
  by_contra hna
  have heq := biu_card_filter_sdiff_eq_of_not_adj S {x₁, x₂} u (fun b hb h => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl
    · exact hx₁_sub u huI' h.symm
    · exact hna h.symm)
  have := hdegI u (Finset.mem_sdiff.mp huI').1; omega

omit [Fintype α] in
/-- Helper: same bound when `N_I(x₁) \ {u₁, u₂} ⊆ {u_ext}`. -/
private lemma biu_k4_m8_deg_sdiff2_I_ext {G : SimpleGraph α} {S I : Finset α}
    (hdegI : open scoped Classical in ∀ u ∈ I, 4 ≤ (S.filter (G.Adj u)).card)
    {x₁ x₂ u₁ u₂ u_ext : α} (_hx12 : x₁ ≠ x₂)
    (hx₁_sub : ∀ u ∈ I \ {u₁, u₂}, G.Adj x₁ u → u = u_ext) :
    open scoped Classical in
    ((I \ {u₁, u₂}).filter (fun u => ((S \ {x₁, x₂}).filter (G.Adj u)).card ≤ 2)).card ≤ 1 ∧
    ((I \ {u₁, u₂}).filter (fun u => ((S \ {x₁, x₂}).filter (G.Adj u)).card ≤ 3)).card ≤
      (insert u_ext ((I \ {u₁, u₂}).filter (G.Adj x₂))).card := by
  classical
  refine ⟨?_, Finset.card_le_card (fun u hu => ?_)⟩
  · have hsub : (I \ {u₁, u₂}).filter (fun u => ((S \ {x₁, x₂}).filter (G.Adj u)).card ≤ 2) ⊆ {u_ext} := by
      intro u hu
      rw [Finset.mem_singleton]
      have huI' := (Finset.mem_filter.mp hu).1
      have hle2 := (Finset.mem_filter.mp hu).2
      by_contra hne
      have h1 := biu_sdiff_pair_eq_fst S x₁ x₂
      have h2 := biu_card_filter_sdiff_ge (G := G) (S \ {x₁}) {x₂} u
      rw [Finset.card_singleton, biu_card_filter_sdiff_eq_of_not_adj S {x₁} u
        (fun b hb h => hne (hx₁_sub u huI' (Finset.mem_singleton.mp hb ▸ h).symm)), ← h1] at h2
      have := hdegI u (Finset.mem_sdiff.mp huI').1; omega
    exact (Finset.card_le_card hsub).trans (by simp)
  · have huI' := (Finset.mem_filter.mp hu).1
    have hle3 := (Finset.mem_filter.mp hu).2
    by_cases heq : u = u_ext
    · exact Finset.mem_insert.mpr (Or.inl heq)
    · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨huI', ?_⟩)
      by_contra hna
      have hfull := biu_card_filter_sdiff_eq_of_not_adj S {x₁, x₂} u (fun b hb h => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl
        · exact heq (hx₁_sub u huI' h.symm)
        · exact hna h.symm)
      have := hdegI u (Finset.mem_sdiff.mp huI').1; omega

omit [Fintype α] in
/-- Helper: bound `((I \ {u₁, u₂, u₃}).filter (fun u => ((S \ {x₁, x₂, x₃}).filter (G.Adj u)).card ≤ 3)).card ≤ 1`
and `∀ u ∈ I''', 2 ≤ deg_{S'''}(u)` when every `u ∈ I''' \ {u_bad}` misses all three `{x₁, x₂, x₃}` and `u_bad`
misses at least one of `{x₁, x₂, x₃}`. -/
private lemma biu_k4_m8_deg_sdiff3_I_both {G : SimpleGraph α} {S I : Finset α}
    (hdegI : open scoped Classical in ∀ u ∈ I, 4 ≤ (S.filter (G.Adj u)).card)
    {x₁ x₂ x₃ u₁ u₂ u₃ u_bad : α}
    (hmiss_one : ∃ x_m ∈ ({x₁, x₂, x₃} : Finset α), ¬G.Adj x_m u_bad)
    (hmiss_all : ∀ u ∈ I \ {u₁, u₂, u₃}, u ≠ u_bad → ¬G.Adj x₁ u ∧ ¬G.Adj x₂ u ∧ ¬G.Adj x₃ u) :
    open scoped Classical in
    (∀ u ∈ I \ {u₁, u₂, u₃}, 2 ≤ ((S \ {x₁, x₂, x₃}).filter (G.Adj u)).card) ∧
    ((I \ {u₁, u₂, u₃}).filter (fun u => ((S \ {x₁, x₂, x₃}).filter (G.Adj u)).card ≤ 3)).card ≤ 1 := by
  classical
  have hge4 : ∀ u ∈ I \ {u₁, u₂, u₃}, u ≠ u_bad → 4 ≤ ((S \ {x₁, x₂, x₃}).filter (G.Adj u)).card := by
    intro u hu hne
    have h3 := hmiss_all u hu hne
    have heq := biu_card_filter_sdiff_eq_of_not_adj S {x₁, x₂, x₃} u (fun b hb h => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl
      · exact h3.1 h.symm
      · exact h3.2.1 h.symm
      · exact h3.2.2 h.symm)
    have := hdegI u (Finset.mem_sdiff.mp hu).1; omega
  refine ⟨fun u hu => ?_, ?_⟩
  · by_cases hne : u = u_bad
    · subst hne
      obtain ⟨xm, hxm_mem, hxm_na⟩ := hmiss_one
      have hsub : S \ {x₁, x₂, x₃} = (S \ {xm}) \ (({x₁, x₂, x₃} : Finset α).erase xm) := by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_erase]
        constructor
        · rintro ⟨hzS, hz3⟩; exact ⟨⟨hzS, fun h => hz3 (h ▸ hxm_mem)⟩, fun h => hz3 h.2⟩
        · rintro ⟨⟨hzS, hzm⟩, hze⟩; exact ⟨hzS, fun hz3 => hze ⟨fun h => hzm h, hz3⟩⟩
      have hcard_er : (({x₁, x₂, x₃} : Finset α).erase xm).card ≤ 2 := by
        have hle3 : ({x₁, x₂, x₃} : Finset α).card ≤ 3 :=
          (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
        rw [Finset.card_erase_of_mem hxm_mem]; omega
      have h2 := biu_card_filter_sdiff_ge (G := G) (S \ {xm}) (({x₁, x₂, x₃} : Finset α).erase xm) u
      rw [biu_card_filter_sdiff_eq_of_not_adj S {xm} u
        (fun b hb h => hxm_na (Finset.mem_singleton.mp hb ▸ h).symm), ← hsub] at h2
      have := hdegI u (Finset.mem_sdiff.mp hu).1; omega
    · have := hge4 u hu hne; omega
  · have hsub : (I \ {u₁, u₂, u₃}).filter (fun u => ((S \ {x₁, x₂, x₃}).filter (G.Adj u)).card ≤ 3) ⊆ {u_bad} := by
      intro u hu; rw [Finset.mem_singleton]
      by_contra hne
      have := hge4 u (Finset.mem_filter.mp hu).1 hne
      have := (Finset.mem_filter.mp hu).2; omega
    exact (Finset.card_le_card hsub).trans (by simp)

/-- Case 1 of `(κ = 4, |I| = 8)`: `∃ x₀ ∈ S, deg_I(x₀) = 1`. -/
private lemma biu_k4_m8_case1 [Nonempty α]
    {G : SimpleGraph α} {S I : Finset α}
    (hdisj : Disjoint S I) (hcov : S ∪ I = Finset.univ)
    (hSc : S.card = 8) (hIc : I.card = 8)
    (hdegI : open scoped Classical in ∀ u ∈ I, 4 ≤ (S.filter (G.Adj u)).card)
    (hdef : open scoped Classical in ∑ x ∈ S, (5 - (I.filter (G.Adj x)).card) ≤ 8)
    (hHall : open scoped Classical in ∀ X ⊆ S, 2 ≤ X.card → X.card < 8 →
      X.card + 1 ≤ (I.filter (fun u => ∃ x ∈ X, G.Adj x u)).card)
    {x₀ : α} (hx₀S : x₀ ∈ S) (hx₀d : open scoped Classical in (I.filter (G.Adj x₀)).card = 1) :
    HasHamiltonianPath G := by
  classical
  obtain ⟨u₀, hu₀_eq⟩ := Finset.card_eq_one.mp hx₀d
  have hu₀_mem : u₀ ∈ I.filter (G.Adj x₀) := hu₀_eq.symm ▸ Finset.mem_singleton_self u₀
  have hu₀I : u₀ ∈ I := (Finset.mem_filter.mp hu₀_mem).1
  have hx₀u₀ : G.Adj x₀ u₀ := (Finset.mem_filter.mp hu₀_mem).2
  have hx₀_only : ∀ u ∈ I \ {u₀}, ¬G.Adj x₀ u := fun u hu h => by
    have hm : u ∈ ({u₀} : Finset α) := hu₀_eq ▸ Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu).1, h⟩
    exact (Finset.mem_sdiff.mp hu).2 hm
  have hS'_ge2 : ∀ y ∈ S \ {x₀}, 2 ≤ ((I \ {u₀}).filter (G.Adj y)).card := by
    intro y hy
    have hyS := (Finset.mem_sdiff.mp hy).1
    have hyne : y ≠ x₀ := fun h => (Finset.mem_sdiff.mp hy).2 (Finset.mem_singleton.mpr h)
    have hH := hHall {x₀, y} (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
      (by rw [Finset.card_pair hyne.symm]) (by rw [Finset.card_pair hyne.symm]; omega)
    rw [Finset.card_pair hyne.symm] at hH
    have hsub : I.filter (fun u => ∃ x ∈ ({x₀, y} : Finset α), G.Adj x u) ⊆
        insert u₀ ((I \ {u₀}).filter (G.Adj y)) := by
      intro u hu
      have huI := (Finset.mem_filter.mp hu).1
      obtain ⟨x, hx, hxu⟩ := (Finset.mem_filter.mp hu).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      by_cases hu0 : u = u₀
      · exact Finset.mem_insert.mpr (Or.inl hu0)
      · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨huI, by simp [hu0]⟩, ?_⟩)
        rcases hx with rfl | rfl
        · exact (hx₀_only u (Finset.mem_sdiff.mpr ⟨huI, by simp [hu0]⟩) hxu).elim
        · exact hxu
    have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _); omega
  have hdef' : ∑ y ∈ S \ {x₀}, (5 - (I.filter (G.Adj y)).card) ≤ 4 := by
    have hs := Finset.add_sum_erase S (fun x => 5 - (I.filter (G.Adj x)).card) hx₀S
    rw [← Finset.sdiff_singleton_eq_erase] at hs; omega
  have hI'_le3 : ((I \ {u₀}).filter (fun u => ((S \ {x₀}).filter (G.Adj u)).card ≤ 3)).card = 0 := by
    refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (fun u hu => ?_))
    have heq := biu_card_filter_sdiff_eq_of_not_adj S {x₀} u
      (fun b hb h => hx₀_only u hu (Finset.mem_singleton.mp hb ▸ h).symm)
    have := hdegI u (Finset.mem_sdiff.mp hu).1; omega
  have hS'_def : ∀ y ∈ S \ {x₀},
      (((I \ {u₀}).filter (G.Adj y)).card = 2 → 2 ≤ 5 - (I.filter (G.Adj y)).card) ∧
      (((I \ {u₀}).filter (G.Adj y)).card ≤ 3 → 1 ≤ 5 - (I.filter (G.Adj y)).card) := by
    intro y _
    have hadd := biu_card_filter_sdiff_singleton (G := G) I hu₀I y
    constructor <;> intro h <;> split_ifs at hadd <;> omega
  let S2 := (S \ {x₀}).filter (fun y => ((I \ {u₀}).filter (G.Adj y)).card ≤ 2)
  let S3 := (S \ {x₀}).filter (fun y => ((I \ {u₀}).filter (G.Adj y)).card ≤ 3)
  by_cases h1ok : S2.card ≤ 1 ∧ S3.card ≤ 2
  · exact biu_k4_m8_peel1_ok hdisj hcov hSc hIc hdegI hx₀S hu₀I hx₀u₀ (by omega) hS'_ge2 h1ok.1 h1ok.2
  have hS3_le4 : S3.card ≤ 4 := by
    have h1 : S3.card = ∑ _y ∈ S3, (1 : ℕ) := by simp
    have h2 : ∑ _y ∈ S3, (1 : ℕ) ≤ ∑ y ∈ S3, (5 - (I.filter (G.Adj y)).card) :=
      Finset.sum_le_sum (fun y hy => (hS'_def y (Finset.mem_filter.mp hy).1).2 (Finset.mem_filter.mp hy).2)
    have h3 : ∑ y ∈ S3, (5 - (I.filter (G.Adj y)).card) ≤ ∑ y ∈ S \ {x₀}, (5 - (I.filter (G.Adj y)).card) :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    omega
  have hpeel2_from : ∀ (x₁ u₁ : α), x₁ ∈ S \ {x₀} → u₁ ∈ I \ {u₀} → G.Adj x₁ u₀ → G.Adj x₁ u₁ →
      ((I \ {u₀, u₁}).filter (G.Adj x₁)).card ≤ 2 →
      ((S \ {x₀, x₁}).filter (fun y => ((I \ {u₀, u₁}).filter (G.Adj y)).card ≤ 2)).card ≤ 1 →
      (∀ y ∈ S \ {x₀, x₁}, 2 ≤ ((I \ {u₀, u₁}).filter (G.Adj y)).card) →
      HasHamiltonianPath G := by
    intro x₁ u₁ hx₁' hu₁' hx₁u₀ hx₁u₁ hx₁_rem hS''2 hS''ge2
    have hx₁S := (Finset.mem_sdiff.mp hx₁').1
    have hx01 : x₀ ≠ x₁ := fun h => (Finset.mem_sdiff.mp hx₁').2 (Finset.mem_singleton.mpr h.symm)
    have hu₁I := (Finset.mem_sdiff.mp hu₁').1
    have hu01 : u₀ ≠ u₁ := fun h => (Finset.mem_sdiff.mp hu₁').2 (Finset.mem_singleton.mpr h.symm)
    have hI'' := biu_k4_m8_deg_sdiff2_I (G := G) hdegI hx01 hu01 (fun u hu =>
      hx₀_only u (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hu).1,
        fun h => (Finset.mem_sdiff.mp hu).2 (Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp h)))⟩))
    have hI''_le2 : ((I \ {u₀, u₁}).filter (fun u => ((S \ {x₀, x₁}).filter (G.Adj u)).card ≤ 2)).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (fun u hu => by have := hI''.1 u hu; omega))
    exact biu_k4_m8_peel2_ok hdisj hcov hSc hIc hdegI hx₀S hx₁S hx01 hu₀I hu₁I hu01 hx₀u₀ hx₁u₀ hx₁u₁
      (by omega) (by have := hI''.2; omega) hS''ge2 hS''2
  by_cases hS2_ge2 : 2 ≤ S2.card
  · -- Subcase 1a: `|S2| ≥ 2` → `S2 = {x₁, x₂}` both `deg_I = 3, ~ u₀`, all other 5 have `deg_I = 5`
    obtain ⟨x₁, hx₁_2, x₂, hx₂_2, hx12⟩ := Finset.one_lt_card.mp (by omega : 1 < S2.card)
    have hx₁' := (Finset.mem_filter.mp hx₁_2).1; have hx₂' := (Finset.mem_filter.mp hx₂_2).1
    have hx₁d' : ((I \ {u₀}).filter (G.Adj x₁)).card = 2 := by
      have := hS'_ge2 x₁ hx₁'; have := (Finset.mem_filter.mp hx₁_2).2; omega
    have hx₂d' : ((I \ {u₀}).filter (G.Adj x₂)).card = 2 := by
      have := hS'_ge2 x₂ hx₂'; have := (Finset.mem_filter.mp hx₂_2).2; omega
    have hpair_sub : ({x₁, x₂} : Finset α) ⊆ S \ {x₀} := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
    have hsum12 : (5 - (I.filter (G.Adj x₁)).card) + (5 - (I.filter (G.Adj x₂)).card) = 4 := by
      have h1 := (hS'_def x₁ hx₁').1 hx₁d'; have h2 := (hS'_def x₂ hx₂').1 hx₂d'
      have hle := Finset.sum_le_sum_of_subset (f := fun y => 5 - (I.filter (G.Adj y)).card) hpair_sub
      rw [Finset.sum_pair hx12] at hle; omega
    have hx₁_deg : (I.filter (G.Adj x₁)).card = 3 := by have := (hS'_def x₁ hx₁').1 hx₁d'; have := (hS'_def x₂ hx₂').1 hx₂d'; omega
    have hx₂_deg : (I.filter (G.Adj x₂)).card = 3 := by have := (hS'_def x₁ hx₁').1 hx₁d'; have := (hS'_def x₂ hx₂').1 hx₂d'; omega
    have hx₁u₀ : G.Adj x₁ u₀ := by
      have hadd := biu_card_filter_sdiff_singleton (G := G) I hu₀I x₁; split_ifs at hadd with h; exact h; omega
    have hrest5 : ∀ y ∈ S \ {x₀}, y ≠ x₁ → y ≠ x₂ → 5 ≤ (I.filter (G.Adj y)).card := by
      intro y hy hne1 hne2
      have hsub : insert y ({x₁, x₂} : Finset α) ⊆ S \ {x₀} := Finset.insert_subset hy hpair_sub
      have hle := Finset.sum_le_sum_of_subset (f := fun z => 5 - (I.filter (G.Adj z)).card) hsub
      rw [Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_pair hx12] at hle
      omega
    -- By `hHall {x₀, x₁, x₂}`, `N_{I'}(x₁) ≠ N_{I'}(x₂)`, so `∃ u₁ ∈ N_{I'}(x₁) \ N_{I'}(x₂)`.
    have h01 : x₀ ≠ x₁ := fun h => (Finset.mem_sdiff.mp hx₁').2 (Finset.mem_singleton.mpr h.symm)
    have h02 : x₀ ≠ x₂ := fun h => (Finset.mem_sdiff.mp hx₂').2 (Finset.mem_singleton.mpr h.symm)
    have hX3_c : ({x₀, x₁, x₂} : Finset α).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair hx12]
    have hH3 := hHall {x₀, x₁, x₂} (by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl; exact hx₀S; exact (Finset.mem_sdiff.mp hx₁').1; exact (Finset.mem_sdiff.mp hx₂').1)
      (by omega) (by omega)
    have hdiff_pos : 0 < (((I \ {u₀}).filter (G.Adj x₁)) \ ((I \ {u₀}).filter (G.Adj x₂))).card := by
      by_contra h0
      have hsub12 : (I \ {u₀}).filter (G.Adj x₁) ⊆ (I \ {u₀}).filter (G.Adj x₂) :=
        Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (by omega))
      have hNsub : I.filter (fun u => ∃ x ∈ ({x₀, x₁, x₂} : Finset α), G.Adj x u) ⊆
          insert u₀ ((I \ {u₀}).filter (G.Adj x₂)) := by
        intro u hu
        have huI := (Finset.mem_filter.mp hu).1
        obtain ⟨x, hx, hxu⟩ := (Finset.mem_filter.mp hu).2
        by_cases hu0 : u = u₀
        · exact Finset.mem_insert.mpr (Or.inl hu0)
        · refine Finset.mem_insert_of_mem ?_
          have hu' : u ∈ I \ {u₀} := Finset.mem_sdiff.mpr ⟨huI, by simp [hu0]⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact (hx₀_only u hu' hxu).elim
          · exact hsub12 (Finset.mem_filter.mpr ⟨hu', hxu⟩)
          · exact Finset.mem_filter.mpr ⟨hu', hxu⟩
      have hle := (Finset.card_le_card hNsub).trans (Finset.card_insert_le _ _); omega
    obtain ⟨u₁, hu₁_diff⟩ := Finset.card_pos.mp hdiff_pos
    have hu₁' := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu₁_diff).1).1
    have hx₁u₁ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu₁_diff).1).2
    have hnx₂u₁ : ¬G.Adj x₂ u₁ := fun h => (Finset.mem_sdiff.mp hu₁_diff).2 (Finset.mem_filter.mpr ⟨hu₁', h⟩)
    refine hpeel2_from x₁ u₁ hx₁' hu₁' hx₁u₀ hx₁u₁ ?_ ?_ ?_
    · have h1 := biu_sdiff_pair_eq_fst I u₀ u₁
      have h2 := biu_card_filter_sdiff_singleton (G := G) (I \ {u₀}) hu₁' x₁
      simp only [hx₁u₁, ↓reduceIte, ← h1] at h2; omega
    · have hsub : (S \ {x₀, x₁}).filter (fun y => ((I \ {u₀, u₁}).filter (G.Adj y)).card ≤ 2) ⊆ {x₂} := by
        intro y hy; rw [Finset.mem_singleton]
        by_contra hne2
        have hy'' := (Finset.mem_filter.mp hy).1
        have hy' : y ∈ S \ {x₀} := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy'').1,
          fun h => (Finset.mem_sdiff.mp hy'').2 (Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp h)))⟩
        have hne1 : y ≠ x₁ := fun h => (Finset.mem_sdiff.mp hy'').2 (by simp [h])
        have h5 := hrest5 y hy' hne1 hne2
        have hu01 : u₀ ≠ u₁ := fun h => (Finset.mem_sdiff.mp hu₁').2 (Finset.mem_singleton.mpr h.symm)
        have hge := biu_card_filter_sdiff_ge (G := G) I {u₀, u₁} y
        rw [Finset.card_pair hu01] at hge
        have := (Finset.mem_filter.mp hy).2; omega
      exact (Finset.card_le_card hsub).trans (by simp)
    · intro y hy
      by_cases hy2 : y = x₂
      · rw [hy2, biu_sdiff_pair_eq_fst I u₀ u₁, biu_card_filter_sdiff_eq_of_not_adj (I \ {u₀}) {u₁} x₂
          (fun b hb h => hnx₂u₁ (Finset.mem_singleton.mp hb ▸ h))]; omega
      · have hy' : y ∈ S \ {x₀} := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy).1,
          fun h => (Finset.mem_sdiff.mp hy).2 (Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp h)))⟩
        have hne1 : y ≠ x₁ := fun h => (Finset.mem_sdiff.mp hy).2 (by simp [h])
        have h5 := hrest5 y hy' hne1 hy2
        have hu01 : u₀ ≠ u₁ := fun h => (Finset.mem_sdiff.mp hu₁').2 (Finset.mem_singleton.mpr h.symm)
        have hge := biu_card_filter_sdiff_ge (G := G) I {u₀, u₁} y
        rw [Finset.card_pair hu01] at hge; omega
  · -- Subcase 1b: `|S2| ≤ 1`, `3 ≤ |S3| ≤ 4`
    have hS3_ge3 : 3 ≤ S3.card := by omega
    have hS3_sub : S3 ⊆ S \ {x₀} := Finset.filter_subset _ _
    have hS3_S : S3 ⊆ S := hS3_sub.trans Finset.sdiff_subset
    have hx₀_not_S3 : x₀ ∉ S3 := fun h => (Finset.mem_sdiff.mp (hS3_sub h)).2 (Finset.mem_singleton_self _)
    have hH_S3 := hHall (insert x₀ S3) (Finset.insert_subset hx₀S hS3_S)
      (by rw [Finset.card_insert_of_notMem hx₀_not_S3]; omega)
      (by rw [Finset.card_insert_of_notMem hx₀_not_S3]; omega)
    rw [Finset.card_insert_of_notMem hx₀_not_S3] at hH_S3
    let U3 := (I \ {u₀}).filter (fun u => ∃ x ∈ S3, G.Adj x u)
    have hU3_ge : S3.card + 1 ≤ U3.card := by
      have hsub : I.filter (fun u => ∃ x ∈ insert x₀ S3, G.Adj x u) ⊆ insert u₀ U3 := by
        intro u hu
        have huI := (Finset.mem_filter.mp hu).1
        obtain ⟨x, hx, hxu⟩ := (Finset.mem_filter.mp hu).2
        by_cases hu0 : u = u₀
        · exact Finset.mem_insert.mpr (Or.inl hu0)
        · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨huI, by simp [hu0]⟩, ?_⟩)
          rcases Finset.mem_insert.mp hx with rfl | hx3
          · exact (hx₀_only u (Finset.mem_sdiff.mpr ⟨huI, by simp [hu0]⟩) hxu).elim
          · exact ⟨x, hx3, hxu⟩
      have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _); omega
    have hnotS3_ge4 : ∀ y ∈ S \ {x₀}, y ∉ S3 → 4 ≤ ((I \ {u₀}).filter (G.Adj y)).card := by
      intro y hy hn3; by_contra hlt; exact hn3 (Finset.mem_filter.mpr ⟨hy, by omega⟩)
    by_cases hS3_4 : S3.card = 4
    · -- `|S3| = 4`: every `y ∈ S3` has `deg_I = 4, deg_{I'} = 3, ~ u₀`; `|U3| ≥ 5`, `∑ = 12 < 3 * 5`
      have hsum_S3 : ∑ y ∈ S3, (5 - (I.filter (G.Adj y)).card) = 4 := by
        have h1 : 4 ≤ ∑ y ∈ S3, (5 - (I.filter (G.Adj y)).card) := by
          calc 4 = ∑ _y ∈ S3, (1 : ℕ) := by simp [hS3_4]
            _ ≤ ∑ y ∈ S3, (5 - (I.filter (G.Adj y)).card) :=
              Finset.sum_le_sum (fun y hy => (hS'_def y (hS3_sub hy)).2 (Finset.mem_filter.mp hy).2)
        have h2 : ∑ y ∈ S3, (5 - (I.filter (G.Adj y)).card) ≤ 4 :=
          (Finset.sum_le_sum_of_subset hS3_sub).trans hdef'
        omega
      have hall_S3 : ∀ y ∈ S3, ((I \ {u₀}).filter (G.Adj y)).card = 3 ∧ G.Adj y u₀ := by
        intro y hy
        have hdef1 : 5 - (I.filter (G.Adj y)).card = 1 := by
          have h1 := (hS'_def y (hS3_sub hy)).2 (Finset.mem_filter.mp hy).2
          have hs := Finset.add_sum_erase S3 (fun z => 5 - (I.filter (G.Adj z)).card) hy
          have hrest : 3 ≤ ∑ z ∈ S3.erase y, (5 - (I.filter (G.Adj z)).card) := by
            calc 3 = ∑ _z ∈ S3.erase y, (1 : ℕ) := by simp [Finset.card_erase_of_mem hy, hS3_4]
              _ ≤ _ := Finset.sum_le_sum (fun z hz => (hS'_def z (hS3_sub (Finset.mem_of_mem_erase hz))).2
                (Finset.mem_filter.mp (Finset.mem_of_mem_erase hz)).2)
          omega
        have hadd := biu_card_filter_sdiff_singleton (G := G) I hu₀I y
        have hle3 := (Finset.mem_filter.mp hy).2
        split_ifs at hadd with h
        · exact ⟨by omega, h⟩
        · omega
      have hsum_U3 : ∑ u ∈ U3, (S3.filter (G.Adj u)).card < 3 * U3.card := by
        rw [← biu_sum_deg_eq S3 U3]
        have heq : ∑ y ∈ S3, (U3.filter (G.Adj y)).card = ∑ y ∈ S3, ((I \ {u₀}).filter (G.Adj y)).card := by
          refine Finset.sum_congr rfl (fun y hy => congrArg Finset.card ?_)
          ext u; simp only [U3, Finset.mem_filter]
          exact ⟨fun ⟨⟨hu, _⟩, h⟩ => ⟨hu, h⟩, fun ⟨hu, h⟩ => ⟨⟨hu, y, hy, h⟩, h⟩⟩
        rw [heq]
        have h12 : ∑ y ∈ S3, ((I \ {u₀}).filter (G.Adj y)).card = 12 := by
          calc ∑ y ∈ S3, ((I \ {u₀}).filter (G.Adj y)).card = ∑ _y ∈ S3, (3 : ℕ) :=
                Finset.sum_congr rfl (fun y hy => (hall_S3 y hy).1)
            _ = 12 := by simp [hS3_4]
        omega
      obtain ⟨u₁, hu₁_U3, hu₁_lt3⟩ := biu_exists_lt_of_sum_lt hsum_U3
      have hu₁' := (Finset.mem_filter.mp hu₁_U3).1
      obtain ⟨x₁, hx₁_S3, hx₁u₁⟩ := (Finset.mem_filter.mp hu₁_U3).2
      refine hpeel2_from x₁ u₁ (hS3_sub hx₁_S3) hu₁' (hall_S3 x₁ hx₁_S3).2 hx₁u₁ ?_ ?_ ?_
      · rw [biu_sdiff_pair_eq_fst I u₀ u₁]
        have hadd := biu_card_filter_sdiff_singleton (G := G) (I \ {u₀}) hu₁' x₁
        simp only [hx₁u₁, ↓reduceIte] at hadd; have := (hall_S3 x₁ hx₁_S3).1; omega
      · have hsub : (S \ {x₀, x₁}).filter (fun y => ((I \ {u₀, u₁}).filter (G.Adj y)).card ≤ 2) ⊆
            (S3.filter (G.Adj u₁)).erase x₁ := by
          intro y hy
          have hy'' := (Finset.mem_filter.mp hy).1
          have hle2 := (Finset.mem_filter.mp hy).2
          have hy' : y ∈ S \ {x₀} := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy'').1,
            fun h => (Finset.mem_sdiff.mp hy'').2 (Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp h)))⟩
          have hne1 : y ≠ x₁ := fun h => (Finset.mem_sdiff.mp hy'').2 (by simp [h])
          have hadd := biu_card_filter_sdiff_singleton (G := G) (I \ {u₀}) hu₁' y
          rw [← biu_sdiff_pair_eq_fst I u₀ u₁] at hadd
          have hy3 : y ∈ S3 := by
            by_contra hn3; have := hnotS3_ge4 y hy' hn3; split_ifs at hadd <;> omega
          have hyu1 : G.Adj u₁ y := by
            have := (hall_S3 y hy3).1; split_ifs at hadd with h; exact h.symm; omega
          exact Finset.mem_erase.mpr ⟨hne1, Finset.mem_filter.mpr ⟨hy3, hyu1⟩⟩
        have hx1_in : x₁ ∈ S3.filter (G.Adj u₁) := Finset.mem_filter.mpr ⟨hx₁_S3, hx₁u₁.symm⟩
        have := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hx1_in] at this; omega
      · intro y hy
        have hy' : y ∈ S \ {x₀} := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy).1,
          fun h => (Finset.mem_sdiff.mp hy).2 (Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp h)))⟩
        have hadd := biu_card_filter_sdiff_singleton (G := G) (I \ {u₀}) hu₁' y
        rw [← biu_sdiff_pair_eq_fst I u₀ u₁] at hadd
        by_cases hy3 : y ∈ S3
        · have := (hall_S3 y hy3).1; split_ifs at hadd <;> omega
        · have := hnotS3_ge4 y hy' hy3; split_ifs at hadd <;> omega
    · -- `|S3| = 3`: split on `S2.Nonempty` (unique `xb` with `deg_{I'} = 2`) vs `S2 = ∅` (all 3 have `deg_{I'} = 3`)
      have hS3_3 : S3.card = 3 := by omega
      by_cases hS2_ne : S2.Nonempty
      · -- Unique `x_b ∈ S2` (`deg_{I'} = 2, ~ u₀`), other 2 `x_a, x_c ∈ S3 \ {x_b}` have `deg_{I'} = 3, ~ u₀`!
        obtain ⟨xb, hxb2⟩ := hS2_ne
        have hxb' := (Finset.mem_filter.mp hxb2).1
        have hxb3 : xb ∈ S3 := Finset.mem_filter.mpr ⟨hxb', by have := (Finset.mem_filter.mp hxb2).2; omega⟩
        have hxb_d' : ((I \ {u₀}).filter (G.Adj xb)).card = 2 := by
          have := hS'_ge2 xb hxb'; have := (Finset.mem_filter.mp hxb2).2; omega
        have hS2_eq : S2 = {xb} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hxb2, fun y hy => by
          by_contra hne
          have h1 := Finset.card_le_card (show ({xb, y} : Finset α) ⊆ S2 by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
          rw [Finset.card_pair (Ne.symm hne)] at h1; omega⟩
        have hxb_def2 : 5 - (I.filter (G.Adj xb)).card = 2 := by
          have h1 := (hS'_def xb hxb').1 hxb_d'
          have hs := Finset.add_sum_erase S3 (fun z => 5 - (I.filter (G.Adj z)).card) hxb3
          have hle := (Finset.sum_le_sum_of_subset hS3_sub).trans hdef'
          have hrest : 2 ≤ ∑ z ∈ S3.erase xb, (5 - (I.filter (G.Adj z)).card) := by
            calc 2 = ∑ _z ∈ S3.erase xb, (1 : ℕ) := by simp [Finset.card_erase_of_mem hxb3, hS3_3]
              _ ≤ _ := Finset.sum_le_sum (fun z hz => (hS'_def z (hS3_sub (Finset.mem_of_mem_erase hz))).2
                (Finset.mem_filter.mp (Finset.mem_of_mem_erase hz)).2)
          omega
        have hxbu₀ : G.Adj xb u₀ := by
          have hadd := biu_card_filter_sdiff_singleton (G := G) I hu₀I xb; split_ifs at hadd with h; exact h; omega
        have hother_S3 : ∀ y ∈ S3.erase xb, ((I \ {u₀}).filter (G.Adj y)).card = 3 ∧ G.Adj y u₀ := by
          intro y hy
          have hy3 := Finset.mem_of_mem_erase hy
          have hyne : y ≠ xb := Finset.ne_of_mem_erase hy
          have hy_ge3 : 3 ≤ ((I \ {u₀}).filter (G.Adj y)).card := by
            by_contra hlt
            have hy2 : y ∈ S2 := Finset.mem_filter.mpr ⟨hS3_sub hy3, by omega⟩
            rw [hS2_eq, Finset.mem_singleton] at hy2; exact hyne hy2
          have hy_d3 : ((I \ {u₀}).filter (G.Adj y)).card = 3 := by have := (Finset.mem_filter.mp hy3).2; omega
          have hdef1 : 5 - (I.filter (G.Adj y)).card = 1 := by
            have hs1 := Finset.add_sum_erase S3 (fun z => 5 - (I.filter (G.Adj z)).card) hxb3
            have hs2 := Finset.add_sum_erase (S3.erase xb) (fun z => 5 - (I.filter (G.Adj z)).card) hy
            have hle := (Finset.sum_le_sum_of_subset hS3_sub).trans hdef'
            have h1 := (hS'_def y (hS3_sub hy3)).2 (Finset.mem_filter.mp hy3).2
            have hrest : 1 ≤ ∑ z ∈ (S3.erase xb).erase y, (5 - (I.filter (G.Adj z)).card) := by
              calc 1 = ∑ _z ∈ (S3.erase xb).erase y, (1 : ℕ) := by
                    simp [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hxb3, hS3_3]
                _ ≤ _ := Finset.sum_le_sum (fun z hz =>
                  (hS'_def z (hS3_sub (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)))).2
                    (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz))).2)
            omega
          have hadd := biu_card_filter_sdiff_singleton (G := G) I hu₀I y
          split_ifs at hadd with h; exact ⟨hy_d3, h⟩; omega
        by_cases hex_u1 : ∃ u₁ ∈ (I \ {u₀}).filter (G.Adj xb), (S3.filter (G.Adj u₁)).card ≤ 2
        · obtain ⟨u₁, hu₁_f, hu₁_le2⟩ := hex_u1
          have hu₁' := (Finset.mem_filter.mp hu₁_f).1
          have hxbu₁ := (Finset.mem_filter.mp hu₁_f).2
          refine hpeel2_from xb u₁ hxb' hu₁' hxbu₀ hxbu₁ ?_ ?_ ?_
          · rw [biu_sdiff_pair_eq_fst I u₀ u₁]
            have hadd := biu_card_filter_sdiff_singleton (G := G) (I \ {u₀}) hu₁' xb
            simp only [hxbu₁, ↓reduceIte] at hadd; omega
          · have hsub : (S \ {x₀, xb}).filter (fun y => ((I \ {u₀, u₁}).filter (G.Adj y)).card ≤ 2) ⊆
                (S3.filter (G.Adj u₁)).erase xb := by
              intro y hy
              have hy'' := (Finset.mem_filter.mp hy).1
              have hle2 := (Finset.mem_filter.mp hy).2
              have hy' : y ∈ S \ {x₀} := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy'').1,
                fun h => (Finset.mem_sdiff.mp hy'').2 (Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp h)))⟩
              have hne : y ≠ xb := fun h => (Finset.mem_sdiff.mp hy'').2 (by simp [h])
              have hadd := biu_card_filter_sdiff_singleton (G := G) (I \ {u₀}) hu₁' y
              rw [← biu_sdiff_pair_eq_fst I u₀ u₁] at hadd
              have hy3 : y ∈ S3 := by
                by_contra hn3; have := hnotS3_ge4 y hy' hn3; split_ifs at hadd <;> omega
              have hyu1 : G.Adj u₁ y := by
                have := (hother_S3 y (Finset.mem_erase.mpr ⟨hne, hy3⟩)).1; split_ifs at hadd with h; exact h.symm; omega
              exact Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨hy3, hyu1⟩⟩
            have hxb_in : xb ∈ S3.filter (G.Adj u₁) := Finset.mem_filter.mpr ⟨hxb3, hxbu₁.symm⟩
            have := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hxb_in] at this; omega
          · intro y hy
            have hy' : y ∈ S \ {x₀} := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy).1,
              fun h => (Finset.mem_sdiff.mp hy).2 (Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp h)))⟩
            have hne : y ≠ xb := fun h => (Finset.mem_sdiff.mp hy).2 (by simp [h])
            have hadd := biu_card_filter_sdiff_singleton (G := G) (I \ {u₀}) hu₁' y
            rw [← biu_sdiff_pair_eq_fst I u₀ u₁] at hadd
            by_cases hy3 : y ∈ S3
            · have := (hother_S3 y (Finset.mem_erase.mpr ⟨hne, hy3⟩)).1; split_ifs at hadd <;> omega
            · have := hnotS3_ge4 y hy' hy3; split_ifs at hadd <;> omega
        · -- Both `u ∈ N_{I'}(xb)` hit BOTH `xa, xc ∈ S3.erase xb`; since `|U3| ≥ 4`, `xa` and `xc` have distinct 3rd neighbors!
          push Not at hex_u1
          obtain ⟨xa, hxa_er, xc, hxc_er, hxac⟩ := Finset.one_lt_card.mp (by rw [Finset.card_erase_of_mem hxb3, hS3_3]; omega : 1 < (S3.erase xb).card)
          have hS3_eq : S3 = {xb, xa, xc} := by
            refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
            · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl; exact hxb3; exact Finset.mem_of_mem_erase hxa_er; exact Finset.mem_of_mem_erase hxc_er
            · rw [Finset.card_insert_of_notMem (by simp [Finset.ne_of_mem_erase hxa_er |>.symm,
                Finset.ne_of_mem_erase hxc_er |>.symm]), Finset.card_pair hxac, hS3_3]
          have hxb_sub : ∀ y ∈ ({xa, xc} : Finset α), (I \ {u₀}).filter (G.Adj xb) ⊆ (I \ {u₀}).filter (G.Adj y) := by
            intro y hy u hu
            have h3 : (S3.filter (G.Adj u)).card = 3 := by
              have h1 := hex_u1 u hu
              have h2 := Finset.card_le_card (Finset.filter_subset (G.Adj u) S3); omega
            have heq := Finset.eq_of_subset_of_card_le (Finset.filter_subset (G.Adj u) S3) (by omega)
            have hy3 : y ∈ S3 := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with rfl | rfl; exact Finset.mem_of_mem_erase hxa_er; exact Finset.mem_of_mem_erase hxc_er
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp (heq.symm ▸ hy3)).2.symm⟩
          have hxa_c : (((I \ {u₀}).filter (G.Adj xa)) \ ((I \ {u₀}).filter (G.Adj xb))).card = 1 := by
            rw [Finset.card_sdiff_of_subset (hxb_sub xa (Finset.mem_insert_self _ _)),
                (hother_S3 xa hxa_er).1, hxb_d']
          have hxc_c : (((I \ {u₀}).filter (G.Adj xc)) \ ((I \ {u₀}).filter (G.Adj xb))).card = 1 := by
            rw [Finset.card_sdiff_of_subset (hxb_sub xc (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))),
                (hother_S3 xc hxc_er).1, hxb_d']
          obtain ⟨u₁, hu₁_eq⟩ := Finset.card_eq_one.mp hxa_c
          obtain ⟨u₂, hu₂_eq⟩ := Finset.card_eq_one.mp hxc_c
          have hu₁_mem := hu₁_eq.symm ▸ Finset.mem_singleton_self u₁
          have hu₂_mem := hu₂_eq.symm ▸ Finset.mem_singleton_self u₂
          have hu₁' := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu₁_mem).1).1
          have hxau₁ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu₁_mem).1).2
          have hnxbu₁ : ¬G.Adj xb u₁ := fun h => (Finset.mem_sdiff.mp hu₁_mem).2 (Finset.mem_filter.mpr ⟨hu₁', h⟩)
          have hnxbu₂ : ¬G.Adj xb u₂ := fun h => (Finset.mem_sdiff.mp hu₂_mem).2
            (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hu₂_mem).1).1, h⟩)
          have hu12 : u₁ ≠ u₂ := by
            intro heq; subst heq
            have hU3_sub : U3 ⊆ insert u₁ ((I \ {u₀}).filter (G.Adj xb)) := by
              intro u hu
              have hu' := (Finset.mem_filter.mp hu).1
              obtain ⟨x, hx3, hxu⟩ := (Finset.mem_filter.mp hu).2
              by_cases hxb_u : G.Adj xb u
              · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hu', hxb_u⟩)
              · refine Finset.mem_insert.mpr (Or.inl ?_)
                rw [hS3_eq] at hx3; simp only [Finset.mem_insert, Finset.mem_singleton] at hx3
                rcases hx3 with rfl | rfl | rfl
                · exact (hxb_u hxu).elim
                · exact Finset.mem_singleton.mp (hu₁_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hu', hxu⟩, fun h => hxb_u (Finset.mem_filter.mp h).2⟩)
                · exact Finset.mem_singleton.mp (hu₂_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hu', hxu⟩, fun h => hxb_u (Finset.mem_filter.mp h).2⟩)
            have hle := (Finset.card_le_card hU3_sub).trans (Finset.card_insert_le _ _); omega
          have hnxcu₁ : ¬G.Adj xc u₁ := fun h => hu12 (Finset.mem_singleton.mp (hu₂_eq ▸
            Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hu₁', h⟩, fun h2 => hnxbu₁ (Finset.mem_filter.mp h2).2⟩))
          -- Peel `[x₀, u₀, xa, u₁]`!
          refine hpeel2_from xa u₁ (hS3_sub (Finset.mem_of_mem_erase hxa_er)) hu₁' (hother_S3 xa hxa_er).2 hxau₁ ?_ ?_ ?_
          · rw [biu_sdiff_pair_eq_fst I u₀ u₁]
            have hadd := biu_card_filter_sdiff_singleton (G := G) (I \ {u₀}) hu₁' xa
            simp only [hxau₁, ↓reduceIte] at hadd; have := (hother_S3 xa hxa_er).1; omega
          · have hsub : (S \ {x₀, xa}).filter (fun y => ((I \ {u₀, u₁}).filter (G.Adj y)).card ≤ 2) ⊆ {xb} := by
              intro y hy; rw [Finset.mem_singleton]
              by_contra hneb
              have hy'' := (Finset.mem_filter.mp hy).1
              have hle2 := (Finset.mem_filter.mp hy).2
              have hy' : y ∈ S \ {x₀} := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy'').1,
                fun h => (Finset.mem_sdiff.mp hy'').2 (Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp h)))⟩
              have hnea : y ≠ xa := fun h => (Finset.mem_sdiff.mp hy'').2 (by simp [h])
              have hadd := biu_card_filter_sdiff_singleton (G := G) (I \ {u₀}) hu₁' y
              rw [← biu_sdiff_pair_eq_fst I u₀ u₁] at hadd
              by_cases hy3 : y ∈ S3
              · rw [hS3_eq] at hy3; simp only [Finset.mem_insert, Finset.mem_singleton] at hy3
                rcases hy3 with rfl | rfl | rfl
                · exact hneb rfl
                · exact hnea rfl
                · simp only [hnxcu₁, ↓reduceIte] at hadd; have := (hother_S3 y hxc_er).1; omega
              · have := hnotS3_ge4 y hy' hy3; split_ifs at hadd <;> omega
            exact (Finset.card_le_card hsub).trans (by simp)
          · intro y hy
            have hy' : y ∈ S \ {x₀} := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy).1,
              fun h => (Finset.mem_sdiff.mp hy).2 (Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp h)))⟩
            have hadd := biu_card_filter_sdiff_singleton (G := G) (I \ {u₀}) hu₁' y
            rw [← biu_sdiff_pair_eq_fst I u₀ u₁] at hadd
            by_cases hyb : y = xb
            · rw [hyb] at hadd ⊢; simp only [hnxbu₁, ↓reduceIte] at hadd; omega
            · have hy_ge3 : 3 ≤ ((I \ {u₀}).filter (G.Adj y)).card := by
                by_contra hlt
                have hy2 : y ∈ S2 := Finset.mem_filter.mpr ⟨hy', by omega⟩
                rw [hS2_eq, Finset.mem_singleton] at hy2; exact hyb hy2
              split_ifs at hadd <;> omega
      · -- `S2 = ∅`: all 3 in `S3` have `deg_{I'} = 3`, at least 2 touch `u₀` (else deficit ≥ 2+2+1=5 > 4)!
        have hS2_empty : ∀ y ∈ S \ {x₀}, 3 ≤ ((I \ {u₀}).filter (G.Adj y)).card := fun y hy => by
          by_contra hlt; exact hS2_ne ⟨y, Finset.mem_filter.mpr ⟨hy, by omega⟩⟩
        have hS3_d3 : ∀ y ∈ S3, ((I \ {u₀}).filter (G.Adj y)).card = 3 := fun y hy => by
          have := hS2_empty y (hS3_sub hy); have := (Finset.mem_filter.mp hy).2; omega
        let S3_u0 := S3.filter (fun y => G.Adj y u₀)
        have hS3_u0_ge2 : 2 ≤ S3_u0.card := by
          by_contra hlt
          have hmiss_ge2 : 2 ≤ (S3 \ S3_u0).card := by
            have h1 := Finset.card_sdiff_of_subset (Finset.filter_subset (fun y => G.Adj y u₀) S3)
            change (S3 \ S3_u0).card = S3.card - S3_u0.card at h1; omega
          have hdef_ge5 : 5 ≤ ∑ y ∈ S3, (5 - (I.filter (G.Adj y)).card) := by
            have h1 := Finset.sum_sdiff (Finset.filter_subset (fun y => G.Adj y u₀) S3)
              (f := fun y => 5 - (I.filter (G.Adj y)).card)
            change (∑ y ∈ S3 \ S3_u0, (5 - (I.filter (G.Adj y)).card)) +
              (∑ y ∈ S3_u0, (5 - (I.filter (G.Adj y)).card)) = ∑ y ∈ S3, (5 - (I.filter (G.Adj y)).card) at h1
            have ha : 2 * (S3 \ S3_u0).card ≤ ∑ y ∈ S3 \ S3_u0, (5 - (I.filter (G.Adj y)).card) := by
              calc 2 * (S3 \ S3_u0).card = ∑ _y ∈ S3 \ S3_u0, (2 : ℕ) := by simp [Nat.mul_comm]
                _ ≤ _ := Finset.sum_le_sum (fun y hy => by
                  have hy3 := (Finset.mem_sdiff.mp hy).1
                  have hna : ¬G.Adj y u₀ := fun h => (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨hy3, h⟩)
                  have hadd := biu_card_filter_sdiff_singleton (G := G) I hu₀I y
                  simp only [hna, ↓reduceIte, hS3_d3 y hy3] at hadd; omega)
            have hb : S3_u0.card ≤ ∑ y ∈ S3_u0, (5 - (I.filter (G.Adj y)).card) := by
              calc S3_u0.card = ∑ _y ∈ S3_u0, (1 : ℕ) := by simp
                _ ≤ _ := Finset.sum_le_sum (fun y hy => (hS'_def y (hS3_sub (Finset.mem_filter.mp hy).1)).2
                  (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2)
            have hc : (S3 \ S3_u0).card + S3_u0.card = 3 := by
              have hcard := Finset.card_sdiff_of_subset (Finset.filter_subset (fun y => G.Adj y u₀) S3)
              change (S3 \ S3_u0).card = S3.card - S3_u0.card at hcard
              have hle3 : S3_u0.card ≤ S3.card := Finset.card_le_card (Finset.filter_subset _ _)
              omega
            omega
          have hle := (Finset.sum_le_sum_of_subset hS3_sub).trans hdef'; omega
        have hex_pair : ∃ x₁ ∈ S3, G.Adj x₁ u₀ ∧ ∃ u₁ ∈ (I \ {u₀}).filter (G.Adj x₁), (S3.filter (G.Adj u₁)).card ≤ 2 := by
          by_contra hnone; push Not at hnone
          obtain ⟨xa, hxa_m⟩ := Finset.card_pos.mp (by omega : 0 < S3_u0.card)
          have hxa3 := (Finset.mem_filter.mp hxa_m).1
          have hxau0 := (Finset.mem_filter.mp hxa_m).2
          have hall_eq : ∀ z ∈ S3, (I \ {u₀}).filter (G.Adj z) = (I \ {u₀}).filter (G.Adj xa) := by
            intro z hz
            refine (Finset.eq_of_subset_of_card_le (fun u hu => ?_) (by rw [hS3_d3 z hz, hS3_d3 xa hxa3])).symm
            have h3 : (S3.filter (G.Adj u)).card = 3 := by
              have h1 := hnone xa hxa3 hxau0 u hu
              have h2 := Finset.card_le_card (Finset.filter_subset (G.Adj u) S3); omega
            have heq := Finset.eq_of_subset_of_card_le (Finset.filter_subset (G.Adj u) S3) (by omega)
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp (heq.symm ▸ hz)).2.symm⟩
          have hU3_sub : U3 ⊆ (I \ {u₀}).filter (G.Adj xa) := by
            intro u hu; obtain ⟨z, hz3, hzu⟩ := (Finset.mem_filter.mp hu).2
            exact hall_eq z hz3 ▸ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, hzu⟩
          have hle := Finset.card_le_card hU3_sub; rw [hS3_d3 xa hxa3] at hle; omega
        obtain ⟨x₁, hx₁_3, hx₁u₀, u₁, hu₁_f, hu₁_le2⟩ := hex_pair
        have hu₁' := (Finset.mem_filter.mp hu₁_f).1
        have hx₁u₁ := (Finset.mem_filter.mp hu₁_f).2
        refine hpeel2_from x₁ u₁ (hS3_sub hx₁_3) hu₁' hx₁u₀ hx₁u₁ ?_ ?_ ?_
        · rw [biu_sdiff_pair_eq_fst I u₀ u₁]
          have hadd := biu_card_filter_sdiff_singleton (G := G) (I \ {u₀}) hu₁' x₁
          simp only [hx₁u₁, ↓reduceIte, hS3_d3 x₁ hx₁_3] at hadd; omega
        · have hsub : (S \ {x₀, x₁}).filter (fun y => ((I \ {u₀, u₁}).filter (G.Adj y)).card ≤ 2) ⊆
              (S3.filter (G.Adj u₁)).erase x₁ := by
            intro y hy
            have hy'' := (Finset.mem_filter.mp hy).1
            have hle2 := (Finset.mem_filter.mp hy).2
            have hy' : y ∈ S \ {x₀} := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy'').1,
              fun h => (Finset.mem_sdiff.mp hy'').2 (Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp h)))⟩
            have hne1 : y ≠ x₁ := fun h => (Finset.mem_sdiff.mp hy'').2 (by simp [h])
            have hadd := biu_card_filter_sdiff_singleton (G := G) (I \ {u₀}) hu₁' y
            rw [← biu_sdiff_pair_eq_fst I u₀ u₁] at hadd
            have hy3 : y ∈ S3 := by
              by_contra hn3; have := hnotS3_ge4 y hy' hn3; split_ifs at hadd <;> omega
            have hyu1 : G.Adj u₁ y := by rw [hS3_d3 y hy3] at hadd; split_ifs at hadd with h; exact h.symm; omega
            exact Finset.mem_erase.mpr ⟨hne1, Finset.mem_filter.mpr ⟨hy3, hyu1⟩⟩
          have hx1_in : x₁ ∈ S3.filter (G.Adj u₁) := Finset.mem_filter.mpr ⟨hx₁_3, hx₁u₁.symm⟩
          have := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hx1_in] at this; omega
        · intro y hy
          have hy' : y ∈ S \ {x₀} := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy).1,
            fun h => (Finset.mem_sdiff.mp hy).2 (Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp h)))⟩
          have hadd := biu_card_filter_sdiff_singleton (G := G) (I \ {u₀}) hu₁' y
          rw [← biu_sdiff_pair_eq_fst I u₀ u₁] at hadd
          have := hS2_empty y hy'; split_ifs at hadd <;> omega

/-- Case 2A-i of `(κ = 4, |I| = 8)`: `∀ x ∈ S, 2 ≤ deg_I(x)`, `∃ x₁ ≠ x₂` with `deg_I = 2`,
and `N_I(x₁) ∩ N_I(x₂) ≠ ∅`. -/
private lemma biu_k4_m8_case2a_inter [Nonempty α]
    {G : SimpleGraph α} {S I : Finset α}
    (hdisj : Disjoint S I) (hcov : S ∪ I = Finset.univ)
    (hSc : S.card = 8) (hIc : I.card = 8)
    (hdegI : open scoped Classical in ∀ u ∈ I, 4 ≤ (S.filter (G.Adj u)).card)
    (_hdegS_ge2 : open scoped Classical in ∀ x ∈ S, 2 ≤ (I.filter (G.Adj x)).card)
    (hdef : open scoped Classical in ∑ x ∈ S, (5 - (I.filter (G.Adj x)).card) ≤ 8)
    (hHall : open scoped Classical in ∀ X ⊆ S, 2 ≤ X.card → X.card < 8 →
      X.card + 1 ≤ (I.filter (fun u => ∃ x ∈ X, G.Adj x u)).card)
    {x₁ x₂ u₁ : α} (hx₁S : x₁ ∈ S) (hx₂S : x₂ ∈ S) (hx12 : x₁ ≠ x₂)
    (hx₁d : open scoped Classical in (I.filter (G.Adj x₁)).card = 2)
    (hx₂d : open scoped Classical in (I.filter (G.Adj x₂)).card = 2)
    (hu₁I : u₁ ∈ I) (hx₁u₁ : G.Adj x₁ u₁) (hx₂u₁ : G.Adj x₂ u₁) :
    HasHamiltonianPath G := by
  classical
  have hu₁_1 : u₁ ∈ I.filter (G.Adj x₁) := Finset.mem_filter.mpr ⟨hu₁I, hx₁u₁⟩
  have hu₁_2 : u₁ ∈ I.filter (G.Adj x₂) := Finset.mem_filter.mpr ⟨hu₁I, hx₂u₁⟩
  obtain ⟨u₀, hu₀_eq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hu₁_1, hx₁d] : ((I.filter (G.Adj x₁)).erase u₁).card = 1)
  obtain ⟨u₂, hu₂_eq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hu₁_2, hx₂d] : ((I.filter (G.Adj x₂)).erase u₁).card = 1)
  have hu₀_er := hu₀_eq.symm ▸ Finset.mem_singleton_self u₀
  have hu₂_er := hu₂_eq.symm ▸ Finset.mem_singleton_self u₂
  have hu01 : u₀ ≠ u₁ := Finset.ne_of_mem_erase hu₀_er
  have hu21 : u₂ ≠ u₁ := Finset.ne_of_mem_erase hu₂_er
  have hu₀I := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu₀_er)).1
  have hu₂I := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu₂_er)).1
  have hx₁u₀ := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu₀_er)).2
  have hx₂u₂ := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu₂_er)).2
  have hx₁_eq : I.filter (G.Adj x₁) = {u₀, u₁} := by
    rw [← Finset.insert_erase hu₁_1, hu₀_eq, Finset.pair_comm]
  have hx₂_eq : I.filter (G.Adj x₂) = {u₁, u₂} := by
    rw [← Finset.insert_erase hu₁_2, hu₂_eq]
  have hu02 : u₀ ≠ u₂ := by
    intro heq; subst heq
    have hH := hHall {x₁, x₂} (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
      (by rw [Finset.card_pair hx12]) (by rw [Finset.card_pair hx12]; omega)
    rw [Finset.card_pair hx12] at hH
    have hsub : I.filter (fun u => ∃ x ∈ ({x₁, x₂} : Finset α), G.Adj x u) ⊆ {u₀, u₁} := by
      intro u hu; obtain ⟨x, hx, hxu⟩ := (Finset.mem_filter.mp hu).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hx₁_eq ▸ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, hxu⟩
      · have hm : u ∈ ({u₁, u₀} : Finset α) := hx₂_eq ▸ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, hxu⟩
        rwa [Finset.pair_comm] at hm
    have hle2 : ({u₀, u₁} : Finset α).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    have := (Finset.card_le_card hsub).trans hle2; omega
  have hdef' : ∑ y ∈ S \ {x₁, x₂}, (5 - (I.filter (G.Adj y)).card) ≤ 2 := by
    have h12 : ({x₁, x₂} : Finset α) ⊆ S := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
    have hs := Finset.sum_sdiff h12 (f := fun x => 5 - (I.filter (G.Adj x)).card)
    rw [Finset.sum_pair hx12, hx₁d, hx₂d] at hs; omega
  have hS'_ge3 : ∀ y ∈ S \ {x₁, x₂}, 3 ≤ (I.filter (G.Adj y)).card := fun y hy => by
    have hle := Finset.single_le_sum (f := fun z => 5 - (I.filter (G.Adj z)).card) (fun _ _ => Nat.zero_le _) hy
    omega
  have hpeel_12 : (∀ y ∈ S \ {x₁, x₂}, 2 ≤ ((I \ {u₁, u₂}).filter (G.Adj y)).card) →
      ((S \ {x₁, x₂}).filter (fun y => ((I \ {u₁, u₂}).filter (G.Adj y)).card ≤ 2)).card ≤ 1 →
      HasHamiltonianPath G := by
    intro hge2 hle1
    have hI_ext := biu_k4_m8_deg_sdiff2_I_ext (G := G) hdegI hx12 (u₁ := u₁) (u₂ := u₂) (u_ext := u₀) (fun u hu h => by
      have hm : u ∈ ({u₀, u₁} : Finset α) := hx₁_eq ▸ Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu).1, h⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl; rfl; exact ((Finset.mem_sdiff.mp hu).2 (by simp)).elim)
    have hx₂_rem : ((I \ {u₁, u₂}).filter (G.Adj x₂)).card = 0 := by
      refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (fun u hu h => ?_))
      have hm : u ∈ ({u₁, u₂} : Finset α) := hx₂_eq ▸ Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu).1, h⟩
      exact (Finset.mem_sdiff.mp hu).2 hm
    exact biu_k4_m8_peel2_ok hdisj hcov hSc hIc hdegI hx₁S hx₂S hx12 hu₁I hu₂I hu21.symm hx₁u₁ hx₂u₁ hx₂u₂
      hI_ext.1 (by have := hI_ext.2; rw [Finset.card_eq_zero.mp hx₂_rem] at this; simp at this; omega) hge2 hle1
  have hpeel_21 : (∀ y ∈ S \ {x₁, x₂}, 2 ≤ ((I \ {u₁, u₀}).filter (G.Adj y)).card) →
      ((S \ {x₁, x₂}).filter (fun y => ((I \ {u₁, u₀}).filter (G.Adj y)).card ≤ 2)).card ≤ 1 →
      HasHamiltonianPath G := by
    intro hge2 hle1
    have hS_comm : S \ {x₂, x₁} = S \ {x₁, x₂} := by rw [Finset.pair_comm]
    have hI_ext := biu_k4_m8_deg_sdiff2_I_ext (G := G) hdegI hx12.symm (u₁ := u₁) (u₂ := u₀) (u_ext := u₂) (fun u hu h => by
      have hm : u ∈ ({u₁, u₂} : Finset α) := hx₂_eq ▸ Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu).1, h⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl; exact ((Finset.mem_sdiff.mp hu).2 (by simp)).elim; rfl)
    have hx₁_rem : ((I \ {u₁, u₀}).filter (G.Adj x₁)).card = 0 := by
      refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (fun u hu h => ?_))
      have hm : u ∈ ({u₀, u₁} : Finset α) := hx₁_eq ▸ Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu).1, h⟩
      rw [Finset.pair_comm] at hm; exact (Finset.mem_sdiff.mp hu).2 hm
    exact biu_k4_m8_peel2_ok hdisj hcov hSc hIc hdegI hx₂S hx₁S hx12.symm hu₁I hu₀I hu01.symm hx₂u₁ hx₁u₁ hx₁u₀
      hI_ext.1 (by have := hI_ext.2; rw [Finset.card_eq_zero.mp hx₁_rem] at this; simp at this; omega)
      (hS_comm.symm ▸ hge2) (hS_comm.symm ▸ hle1)
  by_cases hex3 : ∃ yStar ∈ S \ {x₁, x₂}, (I.filter (G.Adj yStar)).card = 3
  · -- Unique `yStar` of `deg_I = 3`, all other 5 have `deg_I = 5`; `yStar` misses `u₀` or `u₂`!
    obtain ⟨yStar, hyStar', hyStar3⟩ := hex3
    have hrest5 : ∀ y ∈ S \ {x₁, x₂}, y ≠ yStar → 5 ≤ (I.filter (G.Adj y)).card := by
      intro y hy hne
      have hs := Finset.add_sum_erase (S \ {x₁, x₂}) (fun z => 5 - (I.filter (G.Adj z)).card) hyStar'
      have hle := Finset.single_le_sum (f := fun z => 5 - (I.filter (G.Adj z)).card) (fun _ _ => Nat.zero_le _)
        (Finset.mem_erase.mpr ⟨hne, hy⟩)
      omega
    have hnot_all3 : ¬(G.Adj yStar u₀ ∧ G.Adj yStar u₁ ∧ G.Adj yStar u₂) := by
      rintro ⟨hy0, hy1, hy2⟩
      have hyStarS := (Finset.mem_sdiff.mp hyStar').1
      have hne1 : yStar ≠ x₁ := fun h => (Finset.mem_sdiff.mp hyStar').2 (by simp [h])
      have hne2 : yStar ≠ x₂ := fun h => (Finset.mem_sdiff.mp hyStar').2 (by simp [h])
      have hX3c : ({x₁, x₂, yStar} : Finset α).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hx12, hne1.symm]), Finset.card_pair hne2.symm]
      have hH3 := hHall {x₁, x₂, yStar} (by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption)
        (by omega) (by omega)
      have heq : I.filter (G.Adj yStar) = {u₀, u₁, u₂} := by
        refine (Finset.eq_of_subset_of_card_le (fun w hw => ?_) ?_).symm
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hu₀I, hy0⟩
          · exact Finset.mem_filter.mpr ⟨hu₁I, hy1⟩
          · exact Finset.mem_filter.mpr ⟨hu₂I, hy2⟩
        · rw [Finset.card_insert_of_notMem (by simp [hu01, hu02]), Finset.card_pair hu21.symm, hyStar3]
      have hsub : I.filter (fun u => ∃ x ∈ ({x₁, x₂, yStar} : Finset α), G.Adj x u) ⊆ {u₀, u₁, u₂} := by
        intro u hu; obtain ⟨x, hx, hxu⟩ := (Finset.mem_filter.mp hu).2
        have huI := (Finset.mem_filter.mp hu).1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · have hm : u ∈ ({u₀, u₁} : Finset α) := hx₁_eq ▸ Finset.mem_filter.mpr ⟨huI, hxu⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; rcases hm with rfl | rfl <;> simp
        · have hm : u ∈ ({u₁, u₂} : Finset α) := hx₂_eq ▸ Finset.mem_filter.mpr ⟨huI, hxu⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; rcases hm with rfl | rfl <;> simp
        · exact heq ▸ Finset.mem_filter.mpr ⟨huI, hxu⟩
      have hle3 : ({u₀, u₁, u₂} : Finset α).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
      have := (Finset.card_le_card hsub).trans hle3; omega
    have hpeel_le1 : ∀ u_b : α, u₁ ≠ u_b →
        ((S \ {x₁, x₂}).filter (fun y => ((I \ {u₁, u_b}).filter (G.Adj y)).card ≤ 2)).card ≤ 1 := by
      intro u_b hne
      have hsub : (S \ {x₁, x₂}).filter (fun y => ((I \ {u₁, u_b}).filter (G.Adj y)).card ≤ 2) ⊆ {yStar} := by
        intro y hy; rw [Finset.mem_singleton]; by_contra hney
        have h5 := hrest5 y (Finset.mem_filter.mp hy).1 hney
        have hge := biu_card_filter_sdiff_ge (G := G) I {u₁, u_b} y; rw [Finset.card_pair hne] at hge
        have := (Finset.mem_filter.mp hy).2; omega
      exact (Finset.card_le_card hsub).trans (by simp)
    by_cases h12_miss : ¬G.Adj yStar u₁ ∨ ¬G.Adj yStar u₂
    · refine hpeel_12 (fun y hy => ?_) (hpeel_le1 u₂ hu21.symm)
      by_cases hyy : y = yStar
      · rw [hyy]
        rcases h12_miss with hna | hna
        · rw [biu_sdiff_pair_eq_fst I u₁ u₂]
          have hge := biu_card_filter_sdiff_ge (G := G) (I \ {u₁}) {u₂} yStar
          rw [Finset.card_singleton, biu_card_filter_sdiff_eq_of_not_adj I {u₁} yStar
            (fun b hb h => hna (Finset.mem_singleton.mp hb ▸ h))] at hge; omega
        · rw [biu_sdiff_pair_eq I u₁ u₂]
          have hge := biu_card_filter_sdiff_ge (G := G) (I \ {u₂}) {u₁} yStar
          rw [Finset.card_singleton, biu_card_filter_sdiff_eq_of_not_adj I {u₂} yStar
            (fun b hb h => hna (Finset.mem_singleton.mp hb ▸ h))] at hge; omega
      · have h5 := hrest5 y hy hyy
        have hge := biu_card_filter_sdiff_ge (G := G) I {u₁, u₂} y; rw [Finset.card_pair hu21.symm] at hge; omega
    · push Not at h12_miss
      have hna0 : ¬G.Adj yStar u₀ := fun h => hnot_all3 ⟨h, h12_miss.1, h12_miss.2⟩
      refine hpeel_21 (fun y hy => ?_) (hpeel_le1 u₀ hu01.symm)
      by_cases hyy : y = yStar
      · rw [hyy, biu_sdiff_pair_eq I u₁ u₀]
        have hge := biu_card_filter_sdiff_ge (G := G) (I \ {u₀}) {u₁} yStar
        rw [Finset.card_singleton, biu_card_filter_sdiff_eq_of_not_adj I {u₀} yStar
          (fun b hb h => hna0 (Finset.mem_singleton.mp hb ▸ h))] at hge; omega
      · have h5 := hrest5 y hy hyy
        have hge := biu_card_filter_sdiff_ge (G := G) I {u₁, u₀} y; rw [Finset.card_pair hu01.symm] at hge; omega
  · -- All `y ∈ S \ {x₁, x₂}` have `deg_I(y) ≥ 4`, at most 2 have `deg_I = 4`!
    have hS'_ge4 : ∀ y ∈ S \ {x₁, x₂}, 4 ≤ (I.filter (G.Adj y)).card := fun y hy => by
      have h3 := hS'_ge3 y hy; by_contra hlt; exact hex3 ⟨y, hy, by omega⟩
    let F := (S \ {x₁, x₂}).filter (fun y => (I.filter (G.Adj y)).card = 4)
    have hF_le2 : F.card ≤ 2 := by
      have h1 : F.card ≤ ∑ y ∈ F, (5 - (I.filter (G.Adj y)).card) := by
        calc F.card = ∑ _y ∈ F, (1 : ℕ) := by simp
          _ ≤ _ := Finset.sum_le_sum (fun y hy => by have := (Finset.mem_filter.mp hy).2; omega)
      have h2 := Finset.sum_le_sum_of_subset (f := fun y => 5 - (I.filter (G.Adj y)).card)
        (show F ⊆ S \ {x₁, x₂} from Finset.filter_subset _ _)
      omega
    have hS''_ge2 : ∀ u_a u_b : α, u_a ≠ u_b → ∀ y ∈ S \ {x₁, x₂}, 2 ≤ ((I \ {u_a, u_b}).filter (G.Adj y)).card := by
      intro u_a u_b hab y hy
      have hge := biu_card_filter_sdiff_ge (G := G) I {u_a, u_b} y
      rw [Finset.card_pair hab] at hge; have := hS'_ge4 y hy; omega
    by_cases h12_ok : ((S \ {x₁, x₂}).filter (fun y => ((I \ {u₁, u₂}).filter (G.Adj y)).card ≤ 2)).card ≤ 1
    · exact hpeel_12 (hS''_ge2 u₁ u₂ hu21.symm) h12_ok
    · by_cases h21_ok : ((S \ {x₁, x₂}).filter (fun y => ((I \ {u₁, u₀}).filter (G.Adj y)).card ≤ 2)).card ≤ 1
      · exact hpeel_21 (hS''_ge2 u₁ u₀ hu01.symm) h21_ok
      · -- Both fail ⇒ `F = {y₁, y₂}` both hit `{u₀, u₁, u₂}`! Their 4th neighbors `w₁ ≠ w₂` by `hHall`!
        have hbad_sub : ∀ u_b : α, u₁ ≠ u_b →
            (S \ {x₁, x₂}).filter (fun y => ((I \ {u₁, u_b}).filter (G.Adj y)).card ≤ 2) ⊆
              F.filter (fun y => G.Adj y u₁ ∧ G.Adj y u_b) := by
          intro u_b hne y hy
          have hy' := (Finset.mem_filter.mp hy).1
          have hle2 := (Finset.mem_filter.mp hy).2
          have h4 := hS'_ge4 y hy'
          have hge := biu_card_filter_sdiff_ge (G := G) I {u₁, u_b} y; rw [Finset.card_pair hne] at hge
          have hyF : y ∈ F := Finset.mem_filter.mpr ⟨hy', by omega⟩
          have hyu1 : G.Adj y u₁ := by
            by_contra hna
            have h1 := biu_sdiff_pair_eq_fst I u₁ u_b
            have h2 := biu_card_filter_sdiff_ge (G := G) (I \ {u₁}) {u_b} y
            rw [Finset.card_singleton, biu_card_filter_sdiff_eq_of_not_adj I {u₁} y
              (fun b hb h => hna (Finset.mem_singleton.mp hb ▸ h)), ← h1] at h2; omega
          have hyub : G.Adj y u_b := by
            by_contra hna
            have h1 := biu_sdiff_pair_eq I u₁ u_b
            have h2 := biu_card_filter_sdiff_ge (G := G) (I \ {u_b}) {u₁} y
            rw [Finset.card_singleton, biu_card_filter_sdiff_eq_of_not_adj I {u_b} y
              (fun b hb h => hna (Finset.mem_singleton.mp hb ▸ h)), ← h1] at h2; omega
          exact Finset.mem_filter.mpr ⟨hyF, hyu1, hyub⟩
        have hF2 : F.card = 2 := by
          have := (Finset.card_le_card (hbad_sub u₂ hu21.symm)).trans (Finset.card_le_card (Finset.filter_subset _ _))
          omega
        have hall_12 : ∀ y ∈ F, G.Adj y u₁ ∧ G.Adj y u₂ := fun y hy => by
          have hsub := hbad_sub u₂ hu21.symm
          have hle1 : 2 ≤ (F.filter (fun z => G.Adj z u₁ ∧ G.Adj z u₂)).card :=
            (show 2 ≤ _ by omega).trans (Finset.card_le_card hsub)
          have heq := Finset.eq_of_subset_of_card_le (Finset.filter_subset (fun z => G.Adj z u₁ ∧ G.Adj z u₂) F) (by omega)
          rw [← heq] at hy; exact (Finset.mem_filter.mp hy).2
        have hall_01 : ∀ y ∈ F, G.Adj y u₁ ∧ G.Adj y u₀ := fun y hy => by
          have hsub := hbad_sub u₀ hu01.symm
          have hle1 : 2 ≤ (F.filter (fun z => G.Adj z u₁ ∧ G.Adj z u₀)).card :=
            (show 2 ≤ _ by omega).trans (Finset.card_le_card hsub)
          have heq := Finset.eq_of_subset_of_card_le (Finset.filter_subset (fun z => G.Adj z u₁ ∧ G.Adj z u₀) F) (by omega)
          rw [← heq] at hy; exact (Finset.mem_filter.mp hy).2
        obtain ⟨y₁, hy₁F, y₂, hy₂F, hy12⟩ := Finset.one_lt_card.mp (by omega : 1 < F.card)
        have hFeq : F = {y₁, y₂} := (Finset.eq_of_subset_of_card_le (by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
          (by rw [Finset.card_pair hy12, hF2])).symm
        have hU012_sub : ∀ y ∈ F, ({u₀, u₁, u₂} : Finset α) ⊆ I.filter (G.Adj y) := by
          intro y hy u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hu₀I, (hall_01 y hy).2⟩
          · exact Finset.mem_filter.mpr ⟨hu₁I, (hall_01 y hy).1⟩
          · exact Finset.mem_filter.mpr ⟨hu₂I, (hall_12 y hy).2⟩
        have h012_c : ({u₀, u₁, u₂} : Finset α).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hu01, hu02]), Finset.card_pair hu21.symm]
        obtain ⟨w₁, hw₁_eq⟩ := Finset.card_eq_one.mp (by
          rw [Finset.card_sdiff_of_subset (hU012_sub y₁ hy₁F), (Finset.mem_filter.mp hy₁F).2, h012_c] :
            ((I.filter (G.Adj y₁)) \ {u₀, u₁, u₂}).card = 1)
        obtain ⟨w₂, hw₂_eq⟩ := Finset.card_eq_one.mp (by
          rw [Finset.card_sdiff_of_subset (hU012_sub y₂ hy₂F), (Finset.mem_filter.mp hy₂F).2, h012_c] :
            ((I.filter (G.Adj y₂)) \ {u₀, u₁, u₂}).card = 1)
        have hw₁_mem := hw₁_eq.symm ▸ Finset.mem_singleton_self w₁
        have hw₂_mem := hw₂_eq.symm ▸ Finset.mem_singleton_self w₂
        have hw₁I := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw₁_mem).1).1
        have hy₁w₁ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw₁_mem).1).2
        have hw₁_not : w₁ ∉ ({u₀, u₁, u₂} : Finset α) := (Finset.mem_sdiff.mp hw₁_mem).2
        have hw₁_ne1 : u₁ ≠ w₁ := fun h => hw₁_not (by simp [h])
        have hw₁_ne2 : u₂ ≠ w₁ := fun h => hw₁_not (by simp [h])
        have hy₁' := (Finset.mem_filter.mp hy₁F).1
        have hy₂' := (Finset.mem_filter.mp hy₂F).1
        have hy₁S := (Finset.mem_sdiff.mp hy₁').1; have hy₂S := (Finset.mem_sdiff.mp hy₂').1
        have hx1y1 : x₁ ≠ y₁ := fun h => (Finset.mem_sdiff.mp hy₁').2 (by simp [h])
        have hx2y1 : x₂ ≠ y₁ := fun h => (Finset.mem_sdiff.mp hy₁').2 (by simp [h])
        have hx1y2 : x₁ ≠ y₂ := fun h => (Finset.mem_sdiff.mp hy₂').2 (by simp [h])
        have hx2y2 : x₂ ≠ y₂ := fun h => (Finset.mem_sdiff.mp hy₂').2 (by simp [h])
        have hy₁_eq : I.filter (G.Adj y₁) = insert w₁ {u₀, u₁, u₂} := by
          ext u; constructor
          · intro hu; by_cases h3 : u ∈ ({u₀, u₁, u₂} : Finset α)
            · exact Finset.mem_insert_of_mem h3
            · exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp (hw₁_eq ▸ Finset.mem_sdiff.mpr ⟨hu, h3⟩)))
          · intro hu; rcases Finset.mem_insert.mp hu with rfl | h3
            · exact (Finset.mem_sdiff.mp hw₁_mem).1
            · exact hU012_sub y₁ hy₁F h3
        have hy₂_eq : I.filter (G.Adj y₂) = insert w₂ {u₀, u₁, u₂} := by
          ext u; constructor
          · intro hu; by_cases h3 : u ∈ ({u₀, u₁, u₂} : Finset α)
            · exact Finset.mem_insert_of_mem h3
            · exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp (hw₂_eq ▸ Finset.mem_sdiff.mpr ⟨hu, h3⟩)))
          · intro hu; rcases Finset.mem_insert.mp hu with rfl | h3
            · exact (Finset.mem_sdiff.mp hw₂_mem).1
            · exact hU012_sub y₂ hy₂F h3
        have hw12 : w₁ ≠ w₂ := by
          intro heq; subst heq
          have hX4c : ({x₁, x₂, y₁, y₂} : Finset α).card = 4 := by
            rw [Finset.card_insert_of_notMem (by simp [hx12, hx1y1, hx1y2]),
                Finset.card_insert_of_notMem (by simp [hx2y1, hx2y2]), Finset.card_pair hy12]
          have hH4 := hHall {x₁, x₂, y₁, y₂} (by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl <;> assumption) (by omega) (by omega)
          have hsub : I.filter (fun u => ∃ x ∈ ({x₁, x₂, y₁, y₂} : Finset α), G.Adj x u) ⊆ insert w₁ {u₀, u₁, u₂} := by
            intro u hu; have huI := (Finset.mem_filter.mp hu).1
            obtain ⟨x, hx, hxu⟩ := (Finset.mem_filter.mp hu).2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl
            · have hm : u ∈ ({u₀, u₁} : Finset α) := hx₁_eq ▸ Finset.mem_filter.mpr ⟨huI, hxu⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; rcases hm with rfl | rfl <;> simp
            · have hm : u ∈ ({u₁, u₂} : Finset α) := hx₂_eq ▸ Finset.mem_filter.mpr ⟨huI, hxu⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; rcases hm with rfl | rfl <;> simp
            · exact hy₁_eq ▸ Finset.mem_filter.mpr ⟨huI, hxu⟩
            · exact hy₂_eq ▸ Finset.mem_filter.mpr ⟨huI, hxu⟩
          have hle4 : (insert w₁ ({u₀, u₁, u₂} : Finset α)).card ≤ 4 :=
            (Finset.card_insert_le _ _).trans (by omega)
          have := (Finset.card_le_card hsub).trans hle4; omega
        -- 3-peel `[x₁, u₁, x₂, u₂, y₁, w₁]`!
        have hI''' := biu_k4_m8_deg_sdiff3_I_both (G := G) hdegI
          (x₁ := x₁) (x₂ := x₂) (x₃ := y₁) (u₁ := u₁) (u₂ := u₂) (u₃ := w₁) (u_bad := u₀)
          ⟨x₂, by simp, fun h => by
            have hm : u₀ ∈ ({u₁, u₂} : Finset α) := hx₂_eq ▸ Finset.mem_filter.mpr ⟨hu₀I, h⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with h1 | h2; exact hu01 h1; exact hu02 h2⟩
          (fun u hu hne => by
            have huI := (Finset.mem_sdiff.mp hu).1; have huN := (Finset.mem_sdiff.mp hu).2
            refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
            · have hm : u ∈ ({u₀, u₁} : Finset α) := hx₁_eq ▸ Finset.mem_filter.mpr ⟨huI, h⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl | rfl; exact hne rfl; exact huN (by simp)
            · have hm : u ∈ ({u₁, u₂} : Finset α) := hx₂_eq ▸ Finset.mem_filter.mpr ⟨huI, h⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl | rfl <;> exact huN (by simp)
            · have hm : u ∈ insert w₁ ({u₀, u₁, u₂} : Finset α) := hy₁_eq ▸ Finset.mem_filter.mpr ⟨huI, h⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with rfl | rfl | rfl | rfl; exact huN (by simp); exact hne rfl; exact huN (by simp); exact huN (by simp))
        refine biu_k4_m8_peel3_ok hdisj hcov hSc hIc hdegI hx₁S hx₂S hy₁S hx12 hx1y1 hx2y1
          hu₁I hu₂I hw₁I hu21.symm hw₁_ne1 hw₁_ne2 hx₁u₁ hx₂u₁ hx₂u₂ (hall_12 y₁ hy₁F).2 hy₁w₁ hI'''.1 hI'''.2 ?_
        intro y hy
        by_cases hy2 : y = y₂
        · rw [hy2]
          have hnw1 : ¬G.Adj y₂ w₁ := fun h => by
            have hm : w₁ ∈ insert w₂ ({u₀, u₁, u₂} : Finset α) := hy₂_eq ▸ Finset.mem_filter.mpr ⟨hw₁I, h⟩
            rcases Finset.mem_insert.mp hm with h1 | h2; exact hw12 h1; exact hw₁_not h2
          have hge := biu_card_filter_sdiff_ge (G := G) (I \ {w₁}) {u₁, u₂} y₂
          rw [Finset.card_pair hu21.symm, biu_card_filter_sdiff_eq_of_not_adj I {w₁} y₂
            (fun b hb h => hnw1 (Finset.mem_singleton.mp hb ▸ h)), ← biu_sdiff_triple_eq3 I u₁ u₂ w₁] at hge
          have := (Finset.mem_filter.mp hy₂F).2; omega
        · have hy' : y ∈ S \ {x₁, x₂} := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy).1, fun h => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at h
            apply (Finset.mem_sdiff.mp hy).2; rcases h with rfl | rfl <;> simp⟩
          have hne1 : y ≠ y₁ := fun h => (Finset.mem_sdiff.mp hy).2 (by simp [h])
          have h5 : 5 ≤ (I.filter (G.Adj y)).card := by
            have h4 := hS'_ge4 y hy'; by_contra hlt
            have hyF : y ∈ F := Finset.mem_filter.mpr ⟨hy', by omega⟩
            rw [hFeq] at hyF; simp only [Finset.mem_insert, Finset.mem_singleton] at hyF
            rcases hyF with rfl | rfl; exact hne1 rfl; exact hy2 rfl
          have hge := biu_card_filter_sdiff_ge (G := G) I {u₁, u₂, w₁} y
          rw [Finset.card_insert_of_notMem (by simp [hu21.symm, hw₁_ne1]), Finset.card_pair hw₁_ne2] at hge; omega

/-- Case 2A-ii of `(κ = 4, |I| = 8)`: `∀ x ∈ S, 2 ≤ deg_I(x)`, `∃ x₁ ≠ x₂` with `deg_I = 2`,
and `Disjoint (N_I(x₁)) (N_I(x₂))` — solved uniformly by a single 1-peel! -/
private lemma biu_k4_m8_case2a_disj [Nonempty α]
    {G : SimpleGraph α} {S I : Finset α}
    (hdisj : Disjoint S I) (hcov : S ∪ I = Finset.univ)
    (hSc : S.card = 8) (hIc : I.card = 8)
    (hdegI : open scoped Classical in ∀ u ∈ I, 4 ≤ (S.filter (G.Adj u)).card)
    (_hdegS_ge2 : open scoped Classical in ∀ x ∈ S, 2 ≤ (I.filter (G.Adj x)).card)
    (hdef : open scoped Classical in ∑ x ∈ S, (5 - (I.filter (G.Adj x)).card) ≤ 8)
    (hHall : open scoped Classical in ∀ X ⊆ S, 2 ≤ X.card → X.card < 8 →
      X.card + 1 ≤ (I.filter (fun u => ∃ x ∈ X, G.Adj x u)).card)
    {x₁ x₂ : α} (hx₁S : x₁ ∈ S) (hx₂S : x₂ ∈ S) (hx12 : x₁ ≠ x₂)
    (hx₁d : open scoped Classical in (I.filter (G.Adj x₁)).card = 2)
    (hx₂d : open scoped Classical in (I.filter (G.Adj x₂)).card = 2)
    (hdisjN : open scoped Classical in Disjoint (I.filter (G.Adj x₁)) (I.filter (G.Adj x₂))) :
    HasHamiltonianPath G := by
  classical
  have hdef' : ∑ y ∈ S \ {x₁, x₂}, (5 - (I.filter (G.Adj y)).card) ≤ 2 := by
    have h12 : ({x₁, x₂} : Finset α) ⊆ S := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
    have hs := Finset.sum_sdiff h12 (f := fun x => 5 - (I.filter (G.Adj x)).card)
    rw [Finset.sum_pair hx12, hx₁d, hx₂d] at hs; omega
  have hS'_ge3 : ∀ y ∈ S \ {x₁, x₂}, 3 ≤ (I.filter (G.Adj y)).card := fun y hy => by
    have hle := Finset.single_le_sum (f := fun z => 5 - (I.filter (G.Adj z)).card) (fun _ _ => Nat.zero_le _) hy
    omega
  -- Helper: 1-peel `[x_a, u_a]` where `x_a ∈ {x₁, x₂}`, `u_a ∈ N_I(x_a)`, succeeds if `|S'_{≤ 2}| ≤ 1` and `|S'_{≤ 3}| ≤ 2`!
  have hpeel1_pair : ∀ (xa xb u : α),
      (xa = x₁ ∧ xb = x₂ ∨ xa = x₂ ∧ xb = x₁) → u ∈ I.filter (G.Adj xa) →
      ((S \ {x₁, x₂}).filter (fun y => ((I \ {u}).filter (G.Adj y)).card ≤ 2)).card = 0 →
      ((S \ {x₁, x₂}).filter (fun y => ((I \ {u}).filter (G.Adj y)).card ≤ 3)).card ≤ 1 →
      HasHamiltonianPath G := by
    intro xa xb u hab hu h0 h1
    have hxaS : xa ∈ S := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hxbS : xb ∈ S := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hxab : xa ≠ xb := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hx12; exact hx12.symm
    have hxad : (I.filter (G.Adj xa)).card = 2 := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hxbd : (I.filter (G.Adj xb)).card = 2 := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hnxbu : ¬G.Adj xb u := fun h => by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Finset.disjoint_left.mp hdisjN hu (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, h⟩)
      · exact Finset.disjoint_right.mp hdisjN hu (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, h⟩)
    have huI := (Finset.mem_filter.mp hu).1; have hxau := (Finset.mem_filter.mp hu).2
    have hpair_eq : ({x₁, x₂} : Finset α) = {xa, xb} := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; rfl; exact Finset.pair_comm _ _
    have hI_le3 : ((I \ {u}).filter (fun v => ((S \ {xa}).filter (G.Adj v)).card ≤ 3)).card ≤ 1 := by
      have hsub : (I \ {u}).filter (fun v => ((S \ {xa}).filter (G.Adj v)).card ≤ 3) ⊆ (I.filter (G.Adj xa)).erase u := by
        intro v hv
        have hv' := (Finset.mem_filter.mp hv).1; have hle3 := (Finset.mem_filter.mp hv).2
        have hvI := (Finset.mem_sdiff.mp hv').1
        have hvne : v ≠ u := fun h => (Finset.mem_sdiff.mp hv').2 (Finset.mem_singleton.mpr h)
        have hvxa : G.Adj xa v := by
          by_contra hna
          have heq := biu_card_filter_sdiff_eq_of_not_adj S {xa} v (fun b hb h => hna (Finset.mem_singleton.mp hb ▸ h).symm)
          have := hdegI v hvI; omega
        exact Finset.mem_erase.mpr ⟨hvne, Finset.mem_filter.mpr ⟨hvI, hvxa⟩⟩
      exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem hu, hxad])
    have hS_ge2 : ∀ y ∈ S \ {xa}, 2 ≤ ((I \ {u}).filter (G.Adj y)).card := by
      intro y hy
      by_cases hyb : y = xb
      · rw [hyb, biu_card_filter_sdiff_eq_of_not_adj I {u} xb (fun b hb h => hnxbu (Finset.mem_singleton.mp hb ▸ h))]; omega
      · have hy' : y ∈ S \ {x₁, x₂} := by
          rw [hpair_eq]; exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy).1, by
            simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h)
            · exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_singleton.mpr h)
            · exact hyb h⟩
        have hge := biu_card_filter_sdiff_ge (G := G) I {u} y; rw [Finset.card_singleton] at hge
        have := hS'_ge3 y hy'; omega
    have hS_le2 : ((S \ {xa}).filter (fun y => ((I \ {u}).filter (G.Adj y)).card ≤ 2)).card ≤ 1 := by
      have hsub : (S \ {xa}).filter (fun y => ((I \ {u}).filter (G.Adj y)).card ≤ 2) ⊆ {xb} := by
        intro y hy; rw [Finset.mem_singleton]; by_contra hyb
        have hy' : y ∈ S \ {x₁, x₂} := by
          rw [hpair_eq]; exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1).1, by
            simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h)
            · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1).2 (Finset.mem_singleton.mpr h)
            · exact hyb h⟩
        exact Finset.notMem_empty y ((Finset.card_eq_zero.mp h0) ▸ Finset.mem_filter.mpr ⟨hy', (Finset.mem_filter.mp hy).2⟩)
      exact (Finset.card_le_card hsub).trans (by simp)
    have hS_le3 : ((S \ {xa}).filter (fun y => ((I \ {u}).filter (G.Adj y)).card ≤ 3)).card ≤ 2 := by
      have hsub : (S \ {xa}).filter (fun y => ((I \ {u}).filter (G.Adj y)).card ≤ 3) ⊆
          insert xb ((S \ {x₁, x₂}).filter (fun y => ((I \ {u}).filter (G.Adj y)).card ≤ 3)) := by
        intro y hy
        by_cases hyb : y = xb
        · exact Finset.mem_insert.mpr (Or.inl hyb)
        · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨?_, (Finset.mem_filter.mp hy).2⟩)
          rw [hpair_eq]; exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1).1, by
            simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h)
            · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1).2 (Finset.mem_singleton.mpr h)
            · exact hyb h⟩
      exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by omega))
    exact biu_k4_m8_peel1_ok hdisj hcov hSc hIc hdegI hxaS huI hxau hI_le3 hS_ge2 hS_le2 hS_le3
  let U4 := (I.filter (G.Adj x₁)) ∪ (I.filter (G.Adj x₂))
  have hU4c : U4.card = 4 := by rw [Finset.card_union_of_disjoint hdisjN, hx₁d, hx₂d]
  by_cases hex3 : ∃ yStar ∈ S \ {x₁, x₂}, (I.filter (G.Adj yStar)).card = 3
  · obtain ⟨yStar, hyStar', hyStar3⟩ := hex3
    have hrest5 : ∀ y ∈ S \ {x₁, x₂}, y ≠ yStar → 5 ≤ (I.filter (G.Adj y)).card := by
      intro y hy hne
      have hs := Finset.add_sum_erase (S \ {x₁, x₂}) (fun z => 5 - (I.filter (G.Adj z)).card) hyStar'
      have hle := Finset.single_le_sum (f := fun z => 5 - (I.filter (G.Adj z)).card) (fun _ _ => Nat.zero_le _)
        (Finset.mem_erase.mpr ⟨hne, hy⟩)
      omega
    have hdiff_pos : 0 < (U4 \ I.filter (G.Adj yStar)).card := by
      have h1 := Finset.card_sdiff_add_card_inter U4 (I.filter (G.Adj yStar))
      have h2 := Finset.card_le_card (Finset.inter_subset_right (s₁ := U4) (s₂ := I.filter (G.Adj yStar)))
      omega
    obtain ⟨u, hu_diff⟩ := Finset.card_pos.mp hdiff_pos
    have huU4 := (Finset.mem_sdiff.mp hu_diff).1
    have hnu : ¬G.Adj yStar u := fun h => (Finset.mem_sdiff.mp hu_diff).2
      (Finset.mem_filter.mpr ⟨by rcases Finset.mem_union.mp huU4 with h1 | h2 <;> exact (Finset.mem_filter.mp ‹_›).1, h⟩)
    have h0 : ((S \ {x₁, x₂}).filter (fun y => ((I \ {u}).filter (G.Adj y)).card ≤ 2)).card = 0 := by
      refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (fun y hy => ?_))
      by_cases hyy : y = yStar
      · rw [hyy, biu_card_filter_sdiff_eq_of_not_adj I {u} yStar (fun b hb h => hnu (Finset.mem_singleton.mp hb ▸ h))]; omega
      · have hge := biu_card_filter_sdiff_ge (G := G) I {u} y; rw [Finset.card_singleton] at hge
        have := hrest5 y hy hyy; omega
    have h1 : ((S \ {x₁, x₂}).filter (fun y => ((I \ {u}).filter (G.Adj y)).card ≤ 3)).card ≤ 1 := by
      have hsub : (S \ {x₁, x₂}).filter (fun y => ((I \ {u}).filter (G.Adj y)).card ≤ 3) ⊆ {yStar} := by
        intro y hy; rw [Finset.mem_singleton]; by_contra hne
        have hge := biu_card_filter_sdiff_ge (G := G) I {u} y; rw [Finset.card_singleton] at hge
        have := hrest5 y (Finset.mem_filter.mp hy).1 hne; have := (Finset.mem_filter.mp hy).2; omega
      exact (Finset.card_le_card hsub).trans (by simp)
    rcases Finset.mem_union.mp huU4 with hu1 | hu2
    · exact hpeel1_pair x₁ x₂ u (Or.inl ⟨rfl, rfl⟩) hu1 h0 h1
    · exact hpeel1_pair x₂ x₁ u (Or.inr ⟨rfl, rfl⟩) hu2 h0 h1
  · -- All `y ∈ S \ {x₁, x₂}` have `deg_I(y) ≥ 4`, at most 2 have `deg_I = 4`!
    have hS'_ge4 : ∀ y ∈ S \ {x₁, x₂}, 4 ≤ (I.filter (G.Adj y)).card := fun y hy => by
      have h3 := hS'_ge3 y hy; by_contra hlt; exact hex3 ⟨y, hy, by omega⟩
    let F := (S \ {x₁, x₂}).filter (fun y => (I.filter (G.Adj y)).card = 4)
    have hF_le2 : F.card ≤ 2 := by
      have h1 : F.card ≤ ∑ y ∈ F, (5 - (I.filter (G.Adj y)).card) := by
        calc F.card = ∑ _y ∈ F, (1 : ℕ) := by simp
          _ ≤ _ := Finset.sum_le_sum (fun y hy => by have := (Finset.mem_filter.mp hy).2; omega)
      exact h1.trans ((Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans hdef')
    have hex_u : ∃ u ∈ U4, (F.filter (G.Adj u)).card ≤ 1 := by
      by_cases hF1 : F.card ≤ 1
      · obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < U4.card)
        exact ⟨u, hu, (Finset.card_le_card (Finset.filter_subset _ _)).trans hF1⟩
      · have hF2 : F.card = 2 := by omega
        obtain ⟨y₁, hy₁F, y₂, hy₂F, hy12⟩ := Finset.one_lt_card.mp (by omega : 1 < F.card)
        by_contra hnone; push Not at hnone
        have hall_U4 : ∀ u ∈ U4, G.Adj y₁ u ∧ G.Adj y₂ u := by
          intro u hu
          have h2 : (F.filter (G.Adj u)).card = 2 := by
            have := hnone u hu; have := Finset.card_le_card (Finset.filter_subset (G.Adj u) F); omega
          have heq := Finset.eq_of_subset_of_card_le (Finset.filter_subset (G.Adj u) F) (by omega)
          exact ⟨(Finset.mem_filter.mp (heq.symm ▸ hy₁F)).2.symm, (Finset.mem_filter.mp (heq.symm ▸ hy₂F)).2.symm⟩
        have hy₁' := (Finset.mem_filter.mp hy₁F).1; have hy₂' := (Finset.mem_filter.mp hy₂F).1
        have hx1y1 : x₁ ≠ y₁ := fun h => (Finset.mem_sdiff.mp hy₁').2 (by simp [h])
        have hx2y1 : x₂ ≠ y₁ := fun h => (Finset.mem_sdiff.mp hy₁').2 (by simp [h])
        have hx1y2 : x₁ ≠ y₂ := fun h => (Finset.mem_sdiff.mp hy₂').2 (by simp [h])
        have hx2y2 : x₂ ≠ y₂ := fun h => (Finset.mem_sdiff.mp hy₂').2 (by simp [h])
        have hX4c : ({x₁, x₂, y₁, y₂} : Finset α).card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [hx12, hx1y1, hx1y2]),
              Finset.card_insert_of_notMem (by simp [hx2y1, hx2y2]), Finset.card_pair hy12]
        have hH4 := hHall {x₁, x₂, y₁, y₂} (by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl; exact hx₁S; exact hx₂S
          exact (Finset.mem_sdiff.mp hy₁').1; exact (Finset.mem_sdiff.mp hy₂').1) (by omega) (by omega)
        have hU4_sub1 : U4 ⊆ I.filter (G.Adj y₁) := fun u hu => Finset.mem_filter.mpr
          ⟨by rcases Finset.mem_union.mp hu with h1 | h2 <;> exact (Finset.mem_filter.mp ‹_›).1, (hall_U4 u hu).1⟩
        have hU4_sub2 : U4 ⊆ I.filter (G.Adj y₂) := fun u hu => Finset.mem_filter.mpr
          ⟨by rcases Finset.mem_union.mp hu with h1 | h2 <;> exact (Finset.mem_filter.mp ‹_›).1, (hall_U4 u hu).2⟩
        have hy₁_eq : I.filter (G.Adj y₁) = U4 :=
          (Finset.eq_of_subset_of_card_le hU4_sub1 (by rw [(Finset.mem_filter.mp hy₁F).2, hU4c])).symm
        have hy₂_eq : I.filter (G.Adj y₂) = U4 :=
          (Finset.eq_of_subset_of_card_le hU4_sub2 (by rw [(Finset.mem_filter.mp hy₂F).2, hU4c])).symm
        have hNsub : I.filter (fun u => ∃ x ∈ ({x₁, x₂, y₁, y₂} : Finset α), G.Adj x u) ⊆ U4 := by
          intro u hu; have huI := (Finset.mem_filter.mp hu).1
          obtain ⟨x, hx, hxu⟩ := (Finset.mem_filter.mp hu).2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨huI, hxu⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huI, hxu⟩)
          · exact hy₁_eq ▸ Finset.mem_filter.mpr ⟨huI, hxu⟩
          · exact hy₂_eq ▸ Finset.mem_filter.mpr ⟨huI, hxu⟩
        have := Finset.card_le_card hNsub; omega
    obtain ⟨u, huU4, hu_le1⟩ := hex_u
    have h0 : ((S \ {x₁, x₂}).filter (fun y => ((I \ {u}).filter (G.Adj y)).card ≤ 2)).card = 0 := by
      refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (fun y hy => ?_))
      have hge := biu_card_filter_sdiff_ge (G := G) I {u} y; rw [Finset.card_singleton] at hge
      have := hS'_ge4 y hy; omega
    have h1 : ((S \ {x₁, x₂}).filter (fun y => ((I \ {u}).filter (G.Adj y)).card ≤ 3)).card ≤ 1 := by
      have hsub : (S \ {x₁, x₂}).filter (fun y => ((I \ {u}).filter (G.Adj y)).card ≤ 3) ⊆ F.filter (G.Adj u) := by
        intro y hy
        have hy' := (Finset.mem_filter.mp hy).1; have hle3 := (Finset.mem_filter.mp hy).2
        have h4 := hS'_ge4 y hy'
        have hge := biu_card_filter_sdiff_ge (G := G) I {u} y; rw [Finset.card_singleton] at hge
        have hyF : y ∈ F := Finset.mem_filter.mpr ⟨hy', by omega⟩
        have hyu : G.Adj u y := by
          by_contra hna
          rw [biu_card_filter_sdiff_eq_of_not_adj I {u} y (fun b hb h => hna (Finset.mem_singleton.mp hb ▸ h).symm)] at hle3
          omega
        exact Finset.mem_filter.mpr ⟨hyF, hyu⟩
      exact (Finset.card_le_card hsub).trans hu_le1
    rcases Finset.mem_union.mp huU4 with hu1 | hu2
    · exact hpeel1_pair x₁ x₂ u (Or.inl ⟨rfl, rfl⟩) hu1 h0 h1
    · exact hpeel1_pair x₂ x₁ u (Or.inr ⟨rfl, rfl⟩) hu2 h0 h1

omit [Fintype α] in
/-- Exact degree drop after removing two distinct vertices `{u₁, u₂} ⊆ A`. -/
private lemma biu_card_filter_sdiff_pair {G : SimpleGraph α} (A : Finset α)
    {u₁ u₂ : α} (hu₁ : u₁ ∈ A) (hu₂ : u₂ ∈ A) (hu12 : u₁ ≠ u₂) (y : α) :
    open scoped Classical in
    ((A \ {u₁, u₂}).filter (G.Adj y)).card + (if G.Adj y u₁ then 1 else 0) +
      (if G.Adj y u₂ then 1 else 0) = (A.filter (G.Adj y)).card := by
  classical
  have h1 := biu_card_filter_sdiff_singleton (G := G) A hu₁ y
  have hu₂' : u₂ ∈ A \ {u₁} := Finset.mem_sdiff.mpr ⟨hu₂, fun h => hu12 (Finset.mem_singleton.mp h).symm⟩
  have h2 := biu_card_filter_sdiff_singleton (G := G) (A \ {u₁}) hu₂' y
  rw [← biu_sdiff_pair_eq_fst A u₁ u₂] at h2
  omega

/-- Case 2B helper: peel `[x₁, u₁, x₂, u₂]` where `N_I(x₁) = {u₁, u₂}` and `deg_I(x₂) ≤ 4`. -/
private lemma biu_k4_m8_case2b_peel2_ub [Nonempty α]
    {G : SimpleGraph α} {S I : Finset α}
    (hdisj : Disjoint S I) (hcov : S ∪ I = Finset.univ)
    (hSc : S.card = 8) (hIc : I.card = 8)
    (hdegI : open scoped Classical in ∀ u ∈ I, 4 ≤ (S.filter (G.Adj u)).card)
    {x₁ x₂ u₁ u₂ : α} (hx₁S : x₁ ∈ S) (hx₂S : x₂ ∈ S) (hx12 : x₁ ≠ x₂)
    (hu₁I : u₁ ∈ I) (hu₂I : u₂ ∈ I) (hu12 : u₁ ≠ u₂)
    (hx₁_eq : open scoped Classical in I.filter (G.Adj x₁) = {u₁, u₂})
    (hx₂_le4 : open scoped Classical in (I.filter (G.Adj x₂)).card ≤ 4)
    (hx₁u₁ : G.Adj x₁ u₁) (hx₂u₁ : G.Adj x₂ u₁) (hx₂u₂ : G.Adj x₂ u₂)
    (hS''_ge2 : open scoped Classical in ∀ y ∈ S \ {x₁, x₂}, 2 ≤ ((I \ {u₁, u₂}).filter (G.Adj y)).card)
    (hS''_le2 : open scoped Classical in
      ((S \ {x₁, x₂}).filter (fun y => ((I \ {u₁, u₂}).filter (G.Adj y)).card ≤ 2)).card ≤ 1) :
    HasHamiltonianPath G := by
  classical
  have hI'' := biu_k4_m8_deg_sdiff2_I (G := G) hdegI hx12 hu12 (fun u hu h => by
    have hm : u ∈ ({u₁, u₂} : Finset α) := hx₁_eq ▸ Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu).1, h⟩
    exact (Finset.mem_sdiff.mp hu).2 hm)
  have hI''_le2 : ((I \ {u₁, u₂}).filter (fun u => ((S \ {x₁, x₂}).filter (G.Adj u)).card ≤ 2)).card = 0 :=
    Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (fun u hu => by have := hI''.1 u hu; omega))
  have hx₂_rem : ((I \ {u₁, u₂}).filter (G.Adj x₂)).card ≤ 2 := by
    have h := biu_card_filter_sdiff_pair (G := G) I hu₁I hu₂I hu12 x₂
    simp only [hx₂u₁, hx₂u₂, ↓reduceIte] at h; omega
  exact biu_k4_m8_peel2_ok hdisj hcov hSc hIc hdegI hx₁S hx₂S hx12 hu₁I hu₂I hu12
    hx₁u₁ hx₂u₁ hx₂u₂ (by omega) (hI''.2.trans hx₂_rem) hS''_ge2 hS''_le2

/-- Case 2B helper: peel `[x₁, u₁, x₂, w]` where `N_I(x₁) = {u₁, u₂}`, `w ∈ I \ {u₁, u₂}`,
and either `deg_I(x₂) = 3` or (`deg_I(x₂) = 4 ∧ x₂ ~ u₂`). -/
private lemma biu_k4_m8_case2b_peel2_w [Nonempty α]
    {G : SimpleGraph α} {S I : Finset α}
    (hdisj : Disjoint S I) (hcov : S ∪ I = Finset.univ)
    (hSc : S.card = 8) (hIc : I.card = 8)
    (hdegI : open scoped Classical in ∀ u ∈ I, 4 ≤ (S.filter (G.Adj u)).card)
    {x₁ x₂ u₁ u₂ w : α} (hx₁S : x₁ ∈ S) (hx₂S : x₂ ∈ S) (hx12 : x₁ ≠ x₂)
    (hu₁I : u₁ ∈ I) (hu₂I : u₂ ∈ I) (hwI : w ∈ I)
    (hu12 : u₁ ≠ u₂) (hu1w : u₁ ≠ w) (hu2w : u₂ ≠ w)
    (hx₁_eq : open scoped Classical in I.filter (G.Adj x₁) = {u₁, u₂})
    (hx₂_ok : open scoped Classical in
      (I.filter (G.Adj x₂)).card = 3 ∨ ((I.filter (G.Adj x₂)).card = 4 ∧ G.Adj x₂ u₂))
    (hx₁u₁ : G.Adj x₁ u₁) (hx₂u₁ : G.Adj x₂ u₁) (hx₂w : G.Adj x₂ w)
    (hS''_ge2 : open scoped Classical in ∀ y ∈ S \ {x₁, x₂}, 2 ≤ ((I \ {u₁, w}).filter (G.Adj y)).card)
    (hS''_le2 : open scoped Classical in
      ((S \ {x₁, x₂}).filter (fun y => ((I \ {u₁, w}).filter (G.Adj y)).card ≤ 2)).card ≤ 1) :
    HasHamiltonianPath G := by
  classical
  have hI'' := biu_k4_m8_deg_sdiff2_I_ext (G := G) hdegI hx12 (u₁ := u₁) (u₂ := w) (u_ext := u₂)
    (fun u hu h => by
      have hm : u ∈ ({u₁, u₂} : Finset α) := hx₁_eq ▸ Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu).1, h⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl; exact ((Finset.mem_sdiff.mp hu).2 (by simp)).elim; rfl)
  have hI''_le3 : (insert u₂ ((I \ {u₁, w}).filter (G.Adj x₂))).card ≤ 2 := by
    have hdrop := biu_card_filter_sdiff_pair (G := G) I hu₁I hwI hu1w x₂
    simp only [hx₂u₁, hx₂w, ↓reduceIte] at hdrop
    rcases hx₂_ok with h3 | ⟨h4, hx₂u₂⟩
    · exact (Finset.card_insert_le _ _).trans (by omega)
    · have hu₂_in : u₂ ∈ (I \ {u₁, w}).filter (G.Adj x₂) :=
        Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hu₂I, by simp [hu12.symm, hu2w]⟩, hx₂u₂⟩
      rw [Finset.insert_eq_of_mem hu₂_in]; omega
  exact biu_k4_m8_peel2_ok hdisj hcov hSc hIc hdegI hx₁S hx₂S hx12 hu₁I hwI hu1w
    hx₁u₁ hx₂u₁ hx₂w hI''.1 (hI''.2.trans hI''_le3) hS''_ge2 hS''_le2

/-- Case 2B-T0 (WLOG `|F₁| ≤ |F₂|`): `|T| = 0`, `|F| ≤ 5`, `3 ≤ |F₁| ≤ |F₂|`. -/
private lemma biu_k4_m8_case2b_T0_wlog [Nonempty α]
    {G : SimpleGraph α} {S I F : Finset α}
    (hdisj : Disjoint S I) (hcov : S ∪ I = Finset.univ)
    (hSc : S.card = 8) (hIc : I.card = 8)
    (hdegI : open scoped Classical in ∀ u ∈ I, 4 ≤ (S.filter (G.Adj u)).card)
    (hHall : open scoped Classical in ∀ X ⊆ S, 2 ≤ X.card → X.card < 8 →
      X.card + 1 ≤ (I.filter (fun u => ∃ x ∈ X, G.Adj x u)).card)
    {x₁ u₁ u₂ : α} (hx₁S : x₁ ∈ S) (hu₁I : u₁ ∈ I) (hu₂I : u₂ ∈ I) (hu12 : u₁ ≠ u₂)
    (hx₁u₁ : G.Adj x₁ u₁) (hx₁_eq : open scoped Classical in I.filter (G.Adj x₁) = {u₁, u₂})
    (hF_def : open scoped Classical in F = (S \ {x₁}).filter (fun y => (I.filter (G.Adj y)).card = 4))
    (hS'_ge4 : open scoped Classical in ∀ y ∈ S \ {x₁}, 4 ≤ (I.filter (G.Adj y)).card)
    (hF_le5 : F.card ≤ 5)
    (hF1_ge3 : open scoped Classical in 3 ≤ (F.filter (fun y => G.Adj y u₁)).card)
    (hF2_ge3 : open scoped Classical in 3 ≤ (F.filter (fun y => G.Adj y u₂)).card)
    (hF1_le_F2 : open scoped Classical in
      (F.filter (fun y => G.Adj y u₁)).card ≤ (F.filter (fun y => G.Adj y u₂)).card) :
    HasHamiltonianPath G := by
  classical
  let F₁ := F.filter (fun y => G.Adj y u₁)
  let F₂ := F.filter (fun y => G.Adj y u₂)
  let F₁₂ := F₁ ∩ F₂
  have hF1_ge3' : 3 ≤ F₁.card := hF1_ge3
  have hF2_ge3' : 3 ≤ F₂.card := hF2_ge3
  have hF1_le_F2' : F₁.card ≤ F₂.card := hF1_le_F2
  have hF_sub : F ⊆ S \ {x₁} := hF_def ▸ Finset.filter_subset _ _
  have hF_deg4 : ∀ y ∈ F, (I.filter (G.Adj y)).card = 4 := fun y hy => by rw [hF_def] at hy; exact (Finset.mem_filter.mp hy).2
  have hnotF_ge5 : ∀ y ∈ S \ {x₁}, y ∉ F → 5 ≤ (I.filter (G.Adj y)).card := fun y hy hn => by
    have h4 := hS'_ge4 y hy; by_contra hlt; exact hn (hF_def ▸ Finset.mem_filter.mpr ⟨hy, by omega⟩)
  have hF12_sum : F₁.card + F₂.card ≤ F.card + F₁₂.card := by
    have h1 := Finset.card_union_add_card_inter F₁ F₂
    change (F₁ ∪ F₂).card + F₁₂.card = F₁.card + F₂.card at h1
    have h2 : (F₁ ∪ F₂).card ≤ F.card :=
      Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    omega
  have hS''_ge2 : ∀ (x₂ w : α), u₁ ≠ w → ∀ y ∈ S \ {x₁, x₂}, 2 ≤ ((I \ {u₁, w}).filter (G.Adj y)).card := by
    intro x₂ w hu1w y hy
    have hy' : y ∈ S \ {x₁} := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy).1,
      fun h => (Finset.mem_sdiff.mp hy).2 (by simp [Finset.mem_singleton.mp h])⟩
    have hge := biu_card_filter_sdiff_ge (G := G) I {u₁, w} y
    rw [Finset.card_pair hu1w] at hge; have := hS'_ge4 y hy'; omega
  by_cases h12_le2 : F₁₂.card ≤ 2
  · obtain ⟨y₁, hy₁_12⟩ := Finset.card_pos.mp (by omega : 0 < F₁₂.card)
    have hy₁F1 := (Finset.mem_inter.mp hy₁_12).1; have hy₁F2 := (Finset.mem_inter.mp hy₁_12).2
    have hy₁F := (Finset.mem_filter.mp hy₁F1).1
    have hy₁' := hF_sub hy₁F
    have hy₁S := (Finset.mem_sdiff.mp hy₁').1
    have hx1y1 : x₁ ≠ y₁ := fun h => (Finset.mem_sdiff.mp hy₁').2 (Finset.mem_singleton.mpr h.symm)
    refine biu_k4_m8_case2b_peel2_ub hdisj hcov hSc hIc hdegI hx₁S hy₁S hx1y1 hu₁I hu₂I hu12
      hx₁_eq (by rw [hF_deg4 y₁ hy₁F]) hx₁u₁ (Finset.mem_filter.mp hy₁F1).2 (Finset.mem_filter.mp hy₁F2).2
      (hS''_ge2 y₁ u₂ hu12) ?_
    have hsub : (S \ {x₁, y₁}).filter (fun y => ((I \ {u₁, u₂}).filter (G.Adj y)).card ≤ 2) ⊆ F₁₂.erase y₁ := by
      intro y hy
      have hy'' := (Finset.mem_filter.mp hy).1; have hle2 := (Finset.mem_filter.mp hy).2
      have hy' : y ∈ S \ {x₁} := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy'').1,
        fun h => (Finset.mem_sdiff.mp hy'').2 (by simp [Finset.mem_singleton.mp h])⟩
      have hne1 : y ≠ y₁ := fun h => (Finset.mem_sdiff.mp hy'').2 (by simp [h])
      have hdrop := biu_card_filter_sdiff_pair (G := G) I hu₁I hu₂I hu12 y
      have hyF : y ∈ F := by by_contra hn; have := hnotF_ge5 y hy' hn; split_ifs at hdrop <;> omega
      rw [hF_deg4 y hyF] at hdrop
      have hyu1 : G.Adj y u₁ := by by_contra hn; simp only [hn, ↓reduceIte] at hdrop; split_ifs at hdrop <;> omega
      have hyu2 : G.Adj y u₂ := by by_contra hn; simp only [hyu1, hn, ↓reduceIte] at hdrop; omega
      exact Finset.mem_erase.mpr ⟨hne1, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hyF, hyu1⟩, Finset.mem_filter.mpr ⟨hyF, hyu2⟩⟩⟩
    exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem hy₁_12]; omega)
  · -- `3 ≤ |F₁₂|`, `|F₁| - |F₁₂| ≤ 1`!
    have h12_ge3 : 3 ≤ F₁₂.card := by omega
    have hF1_sub_F12 : F₁.card ≤ F₁₂.card + 1 := by omega
    have hF12_sub_S : F₁₂ ⊆ S := (Finset.inter_subset_left.trans (Finset.filter_subset _ _)).trans (hF_sub.trans Finset.sdiff_subset)
    have hx₁_not_F12 : x₁ ∉ F₁₂ := fun h => (Finset.mem_sdiff.mp (hF_sub (Finset.mem_filter.mp (Finset.mem_inter.mp h).1).1)).2 (Finset.mem_singleton_self _)
    have hF12_le5 : F₁₂.card ≤ 5 := (Finset.card_le_card (Finset.inter_subset_left.trans (Finset.filter_subset _ _))).trans hF_le5
    have hH12 := hHall (insert x₁ F₁₂) (Finset.insert_subset hx₁S hF12_sub_S)
      (by rw [Finset.card_insert_of_notMem hx₁_not_F12]; omega)
      (by rw [Finset.card_insert_of_notMem hx₁_not_F12]; omega)
    rw [Finset.card_insert_of_notMem hx₁_not_F12] at hH12
    let U₁₂ := (I \ {u₁, u₂}).filter (fun w => ∃ y ∈ F₁₂, G.Adj y w)
    have hU12_ge : F₁₂.card ≤ U₁₂.card := by
      have hsub : I.filter (fun u => ∃ x ∈ insert x₁ F₁₂, G.Adj x u) ⊆ {u₁, u₂} ∪ U₁₂ := by
        intro u hu; have huI := (Finset.mem_filter.mp hu).1
        obtain ⟨x, hx, hxu⟩ := (Finset.mem_filter.mp hu).2
        by_cases h12 : u ∈ ({u₁, u₂} : Finset α)
        · exact Finset.mem_union_left _ h12
        · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨huI, h12⟩, ?_⟩)
          rcases Finset.mem_insert.mp hx with rfl | hx12
          · exact (h12 (hx₁_eq ▸ Finset.mem_filter.mpr ⟨huI, hxu⟩)).elim
          · exact ⟨x, hx12, hxu⟩
      have hle := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by rw [Finset.card_pair hu12]))
      omega
    have hsum_F1_U12 : ∑ w ∈ U₁₂, (F₁.filter (G.Adj w)).card < 3 * U₁₂.card := by
      rw [← biu_sum_deg_eq F₁ U₁₂]
      have hF12_sub_F1 : F₁₂ ⊆ F₁ := Finset.inter_subset_left
      have hsplit := Finset.sum_sdiff hF12_sub_F1 (f := fun y => (U₁₂.filter (G.Adj y)).card)
      have hsum12 : ∑ y ∈ F₁₂, (U₁₂.filter (G.Adj y)).card = 2 * F₁₂.card := by
        calc ∑ y ∈ F₁₂, (U₁₂.filter (G.Adj y)).card = ∑ _y ∈ F₁₂, (2 : ℕ) := by
              refine Finset.sum_congr rfl (fun y hy => ?_)
              have heq : U₁₂.filter (G.Adj y) = (I \ {u₁, u₂}).filter (G.Adj y) := by
                ext w; simp only [U₁₂, Finset.mem_filter]
                exact ⟨fun ⟨⟨hw, _⟩, h⟩ => ⟨hw, h⟩, fun ⟨hw, h⟩ => ⟨⟨hw, y, hy, h⟩, h⟩⟩
              rw [heq]
              have hdrop := biu_card_filter_sdiff_pair (G := G) I hu₁I hu₂I hu12 y
              have hyF := (Finset.mem_filter.mp (Finset.mem_inter.mp hy).1).1
              have hy1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hy).1).2
              have hy2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hy).2).2
              simp only [hF_deg4 y hyF, hy1, hy2, ↓reduceIte] at hdrop; omega
          _ = 2 * F₁₂.card := by simp [Nat.mul_comm]
      by_cases hdiff0 : (F₁ \ F₁₂).card = 0
      · have hem : F₁ \ F₁₂ = ∅ := Finset.card_eq_zero.mp hdiff0
        rw [hem, Finset.sum_empty, zero_add] at hsplit; omega
      · -- `|F₁ \ F₁₂| = 1`, forcing `|F₁₂| = 3`, `|F₁| = 4`, unique `z₁ ∈ F₁ \ F₁₂`!
        have hdiff1 : (F₁ \ F₁₂).card = 1 := by
          rw [Finset.card_sdiff_of_subset hF12_sub_F1] at hdiff0 ⊢; omega
        have hF1_eq : F₁.card = F₁₂.card + 1 := by
          rw [Finset.card_sdiff_of_subset hF12_sub_F1] at hdiff1
          have := Finset.card_le_card hF12_sub_F1; omega
        obtain ⟨z₁, hz₁_eq⟩ := Finset.card_eq_one.mp hdiff1
        have hz₁_mem := hz₁_eq.symm ▸ Finset.mem_singleton_self z₁
        have hz₁F1 := (Finset.mem_sdiff.mp hz₁_mem).1
        have hz₁F := (Finset.mem_filter.mp hz₁F1).1
        have hz₁u1 := (Finset.mem_filter.mp hz₁F1).2
        have hz₁_nu2 : ¬G.Adj z₁ u₂ := fun h => (Finset.mem_sdiff.mp hz₁_mem).2
          (Finset.mem_inter.mpr ⟨hz₁F1, Finset.mem_filter.mpr ⟨hz₁F, h⟩⟩)
        have hsum_diff : ∑ y ∈ F₁ \ F₁₂, (U₁₂.filter (G.Adj y)).card = (U₁₂.filter (G.Adj z₁)).card := by
          rw [hz₁_eq, Finset.sum_singleton]
        have hz₁_le3 : (U₁₂.filter (G.Adj z₁)).card ≤ 3 := by
          have hsub : U₁₂.filter (G.Adj z₁) ⊆ (I \ {u₁, u₂}).filter (G.Adj z₁) :=
            fun w hw => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).1, (Finset.mem_filter.mp hw).2⟩
          have hdrop := biu_card_filter_sdiff_pair (G := G) I hu₁I hu₂I hu12 z₁
          simp only [hF_deg4 z₁ hz₁F, hz₁u1, hz₁_nu2, ↓reduceIte] at hdrop
          exact (Finset.card_le_card hsub).trans (by omega)
        by_cases hU_ge4 : F₁₂.card + 1 ≤ U₁₂.card
        · omega
        · -- `|U₁₂| = |F₁₂|`, so `(U₁₂.filter (G.Adj z₁)).card ≤ 2` by `hHall (insert x₁ F₁)`!
          have hz₁_le2 : (U₁₂.filter (G.Adj z₁)).card ≤ 2 := by
            by_contra hgt
            have h3 : (U₁₂.filter (G.Adj z₁)).card = 3 := by omega
            have hdrop := biu_card_filter_sdiff_pair (G := G) I hu₁I hu₂I hu12 z₁
            simp only [hF_deg4 z₁ hz₁F, hz₁u1, hz₁_nu2, ↓reduceIte] at hdrop
            have hsub : U₁₂.filter (G.Adj z₁) ⊆ (I \ {u₁, u₂}).filter (G.Adj z₁) :=
              fun w hw => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).1, (Finset.mem_filter.mp hw).2⟩
            have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
            have hF1_sub_S : F₁ ⊆ S := (Finset.filter_subset _ _).trans (hF_sub.trans Finset.sdiff_subset)
            have hx₁_not_F1 : x₁ ∉ F₁ := fun h => (Finset.mem_sdiff.mp (hF_sub (Finset.mem_filter.mp h).1)).2 (Finset.mem_singleton_self _)
            have hF1_le5 : F₁.card ≤ 5 := (Finset.card_le_card (Finset.filter_subset _ _)).trans hF_le5
            have hH1 := hHall (insert x₁ F₁) (Finset.insert_subset hx₁S hF1_sub_S)
              (by rw [Finset.card_insert_of_notMem hx₁_not_F1]; omega)
              (by rw [Finset.card_insert_of_notMem hx₁_not_F1]; omega)
            rw [Finset.card_insert_of_notMem hx₁_not_F1] at hH1
            have hNsub : I.filter (fun u => ∃ x ∈ insert x₁ F₁, G.Adj x u) ⊆ {u₁, u₂} ∪ U₁₂ := by
              intro u hu; have huI := (Finset.mem_filter.mp hu).1
              obtain ⟨x, hx, hxu⟩ := (Finset.mem_filter.mp hu).2
              by_cases h12 : u ∈ ({u₁, u₂} : Finset α)
              · exact Finset.mem_union_left _ h12
              · refine Finset.mem_union_right _ ?_
                rcases Finset.mem_insert.mp hx with rfl | hxF1
                · exact (h12 (hx₁_eq ▸ Finset.mem_filter.mpr ⟨huI, hxu⟩)).elim
                · by_cases hx12 : x ∈ F₁₂
                  · exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨huI, h12⟩, x, hx12, hxu⟩
                  · have hxz : x = z₁ := Finset.mem_singleton.mp (hz₁_eq ▸ Finset.mem_sdiff.mpr ⟨hxF1, hx12⟩)
                    rw [hxz] at hxu
                    have hm : u ∈ U₁₂.filter (G.Adj z₁) := heq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨huI, h12⟩, hxu⟩
                    exact (Finset.mem_filter.mp hm).1
            have hle := (Finset.card_le_card hNsub).trans ((Finset.card_union_le _ _).trans (by rw [Finset.card_pair hu12]))
            omega
          omega
    obtain ⟨w, hw_U12, hw_lt3⟩ := biu_exists_lt_of_sum_lt hsum_F1_U12
    have hw' := (Finset.mem_filter.mp hw_U12).1
    have hwI := (Finset.mem_sdiff.mp hw').1
    have hu1w : u₁ ≠ w := fun h => (Finset.mem_sdiff.mp hw').2 (by simp [h])
    have hu2w : u₂ ≠ w := fun h => (Finset.mem_sdiff.mp hw').2 (by simp [h])
    obtain ⟨y₁, hy₁_12, hy₁w⟩ := (Finset.mem_filter.mp hw_U12).2
    have hy₁F1 := (Finset.mem_inter.mp hy₁_12).1; have hy₁F2 := (Finset.mem_inter.mp hy₁_12).2
    have hy₁F := (Finset.mem_filter.mp hy₁F1).1
    have hy₁' := hF_sub hy₁F; have hy₁S := (Finset.mem_sdiff.mp hy₁').1
    have hx1y1 : x₁ ≠ y₁ := fun h => (Finset.mem_sdiff.mp hy₁').2 (Finset.mem_singleton.mpr h.symm)
    refine biu_k4_m8_case2b_peel2_w hdisj hcov hSc hIc hdegI hx₁S hy₁S hx1y1 hu₁I hu₂I hwI
      hu12 hu1w hu2w hx₁_eq (Or.inr ⟨hF_deg4 y₁ hy₁F, (Finset.mem_filter.mp hy₁F2).2⟩)
      hx₁u₁ (Finset.mem_filter.mp hy₁F1).2 hy₁w (hS''_ge2 y₁ w hu1w) ?_
    have hsub : (S \ {x₁, y₁}).filter (fun y => ((I \ {u₁, w}).filter (G.Adj y)).card ≤ 2) ⊆ (F₁.filter (G.Adj w)).erase y₁ := by
      intro y hy
      have hy'' := (Finset.mem_filter.mp hy).1; have hle2 := (Finset.mem_filter.mp hy).2
      have hy' : y ∈ S \ {x₁} := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy'').1,
        fun h => (Finset.mem_sdiff.mp hy'').2 (by simp [Finset.mem_singleton.mp h])⟩
      have hne1 : y ≠ y₁ := fun h => (Finset.mem_sdiff.mp hy'').2 (by simp [h])
      have hdrop := biu_card_filter_sdiff_pair (G := G) I hu₁I hwI hu1w y
      have hyF : y ∈ F := by by_contra hn; have := hnotF_ge5 y hy' hn; split_ifs at hdrop <;> omega
      rw [hF_deg4 y hyF] at hdrop
      have hyu1 : G.Adj y u₁ := by by_contra hn; simp only [hn, ↓reduceIte] at hdrop; split_ifs at hdrop <;> omega
      have hyw : G.Adj y w := by by_contra hn; simp only [hyu1, hn, ↓reduceIte] at hdrop; omega
      exact Finset.mem_erase.mpr ⟨hne1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hyF, hyu1⟩, hyw.symm⟩⟩
    have hy1_in : y₁ ∈ F₁.filter (G.Adj w) := Finset.mem_filter.mpr ⟨hy₁F1, hy₁w.symm⟩
    exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem hy1_in]; omega)

/-- Case 2B-T1 (WLOG `|F₁| ≤ |F₂|`): `|T| = 1` (`T = {y₀}`), `|F| ≤ 3`, `2 ≤ |F₁| ≤ |F₂|`. -/
private lemma biu_k4_m8_case2b_T1_wlog [Nonempty α]
    {G : SimpleGraph α} {S I F : Finset α}
    (hdisj : Disjoint S I) (hcov : S ∪ I = Finset.univ)
    (hSc : S.card = 8) (hIc : I.card = 8)
    (hdegI : open scoped Classical in ∀ u ∈ I, 4 ≤ (S.filter (G.Adj u)).card)
    (hHall : open scoped Classical in ∀ X ⊆ S, 2 ≤ X.card → X.card < 8 →
      X.card + 1 ≤ (I.filter (fun u => ∃ x ∈ X, G.Adj x u)).card)
    {x₁ y₀ u₁ u₂ : α} (hx₁S : x₁ ∈ S) (hy₀' : y₀ ∈ S \ {x₁})
    (hu₁I : u₁ ∈ I) (hu₂I : u₂ ∈ I) (hu12 : u₁ ≠ u₂)
    (hx₁u₁ : G.Adj x₁ u₁) (hx₁_eq : open scoped Classical in I.filter (G.Adj x₁) = {u₁, u₂})
    (hy₀_d3 : open scoped Classical in (I.filter (G.Adj y₀)).card = 3)
    (hF_def : open scoped Classical in F = (S \ {x₁}).filter (fun y => (I.filter (G.Adj y)).card = 4))
    (hS'_ge4_ne : open scoped Classical in ∀ y ∈ S \ {x₁}, y ≠ y₀ → 4 ≤ (I.filter (G.Adj y)).card)
    (hF_le3 : F.card ≤ 3)
    (hF1_ge2 : open scoped Classical in 2 ≤ (F.filter (fun y => G.Adj y u₁)).card)
    (hF2_ge2 : open scoped Classical in 2 ≤ (F.filter (fun y => G.Adj y u₂)).card)
    (hF1_le_F2 : open scoped Classical in
      (F.filter (fun y => G.Adj y u₁)).card ≤ (F.filter (fun y => G.Adj y u₂)).card) :
    HasHamiltonianPath G := by
  classical
  let F₁ := F.filter (fun y => G.Adj y u₁)
  let F₂ := F.filter (fun y => G.Adj y u₂)
  let F₁₂ := F₁ ∩ F₂
  have hF1_ge2' : 2 ≤ F₁.card := hF1_ge2
  have hF2_ge2' : 2 ≤ F₂.card := hF2_ge2
  have hF1_le_F2' : F₁.card ≤ F₂.card := hF1_le_F2
  have hF_sub : F ⊆ S \ {x₁} := hF_def ▸ Finset.filter_subset _ _
  have hF_deg4 : ∀ y ∈ F, (I.filter (G.Adj y)).card = 4 := fun y hy => by rw [hF_def] at hy; exact (Finset.mem_filter.mp hy).2
  have hnotFT_ge5 : ∀ y ∈ S \ {x₁}, y ≠ y₀ → y ∉ F → 5 ≤ (I.filter (G.Adj y)).card := fun y hy hne hn => by
    have h4 := hS'_ge4_ne y hy hne; by_contra hlt; exact hn (hF_def ▸ Finset.mem_filter.mpr ⟨hy, by omega⟩)
  have hy₀S := (Finset.mem_sdiff.mp hy₀').1
  have hx1y0 : x₁ ≠ y₀ := fun h => (Finset.mem_sdiff.mp hy₀').2 (Finset.mem_singleton.mpr h.symm)
  have hy₀_notF : y₀ ∉ F := fun h => by have := hF_deg4 y₀ h; omega
  have hF12_sum : F₁.card + F₂.card ≤ F.card + F₁₂.card := by
    have h1 := Finset.card_union_add_card_inter F₁ F₂
    change (F₁ ∪ F₂).card + F₁₂.card = F₁.card + F₂.card at h1
    have h2 : (F₁ ∪ F₂).card ≤ F.card :=
      Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    omega
  have hS''_ge2_of_y0 : ∀ (x₂ u_a u_b : α), u_a ∈ I → u_b ∈ I → u_a ≠ u_b →
      (x₂ = y₀ ∨ ¬(G.Adj y₀ u_a ∧ G.Adj y₀ u_b)) →
      ∀ y ∈ S \ {x₁, x₂}, 2 ≤ ((I \ {u_a, u_b}).filter (G.Adj y)).card := by
    intro x₂ u_a u_b hua hub huab hsafe y hy
    have hy' : y ∈ S \ {x₁} := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy).1,
      fun h => (Finset.mem_sdiff.mp hy).2 (by simp [Finset.mem_singleton.mp h])⟩
    have hdrop := biu_card_filter_sdiff_pair (G := G) I hua hub huab y
    by_cases hy0 : y = y₀
    · rw [hy0] at hdrop ⊢
      rcases hsafe with rfl | hna
      · exact ((Finset.mem_sdiff.mp hy).2 (by simp [hy0])).elim
      · rw [hy₀_d3] at hdrop; split_ifs at hdrop with h1 h2; exact (hna ⟨h1, h2⟩).elim; omega; omega; omega
    · have h4 := hS'_ge4_ne y hy' hy0; split_ifs at hdrop <;> omega
  by_cases h12_eq1 : F₁₂.card = 1
  · -- Subcase `|F₁₂| = 1`: `F₁₂ = {z₁}`, `|F₁| = |F₂| = 2`, `|F| = 3`!
    obtain ⟨z₁, hz₁_eq⟩ := Finset.card_eq_one.mp h12_eq1
    have hz₁_12 := hz₁_eq.symm ▸ Finset.mem_singleton_self z₁
    have hz₁F1 := (Finset.mem_inter.mp hz₁_12).1; have hz₁F2 := (Finset.mem_inter.mp hz₁_12).2
    have hz₁F := (Finset.mem_filter.mp hz₁F1).1
    have hz₁' := hF_sub hz₁F; have hz₁S := (Finset.mem_sdiff.mp hz₁').1
    have hx1z1 : x₁ ≠ z₁ := fun h => (Finset.mem_sdiff.mp hz₁').2 (Finset.mem_singleton.mpr h.symm)
    have hy0z1 : y₀ ≠ z₁ := fun h => hy₀_notF (h ▸ hz₁F)
    by_cases hy0_both : G.Adj y₀ u₁ ∧ G.Adj y₀ u₂
    · -- `N_I(y₀) = {u₁, u₂, u_a}`!
      have h12_sub_y0 : ({u₁, u₂} : Finset α) ⊆ I.filter (G.Adj y₀) := by
        intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl; exact Finset.mem_filter.mpr ⟨hu₁I, hy0_both.1⟩; exact Finset.mem_filter.mpr ⟨hu₂I, hy0_both.2⟩
      obtain ⟨u_a, hua_eq⟩ := Finset.card_eq_one.mp (by
        rw [Finset.card_sdiff_of_subset h12_sub_y0, hy₀_d3, Finset.card_pair hu12] :
          ((I.filter (G.Adj y₀)) \ {u₁, u₂}).card = 1)
      have hua_mem := hua_eq.symm ▸ Finset.mem_singleton_self u_a
      have huaI := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hua_mem).1).1
      have hy₀ua := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hua_mem).1).2
      have hu1a : u₁ ≠ u_a := fun h => (Finset.mem_sdiff.mp hua_mem).2 (by simp [h])
      have hu2a : u₂ ≠ u_a := fun h => (Finset.mem_sdiff.mp hua_mem).2 (by simp [h])
      have hy₀_eq : I.filter (G.Adj y₀) = {u₁, u₂, u_a} := by
        ext u; constructor
        · intro hu; by_cases h12 : u ∈ ({u₁, u₂} : Finset α)
          · simp only [Finset.mem_insert, Finset.mem_singleton] at h12 ⊢; rcases h12 with rfl | rfl <;> simp
          · have h3 : u = u_a := Finset.mem_singleton.mp (hua_eq ▸ Finset.mem_sdiff.mpr ⟨hu, h12⟩); simp [h3]
        · intro hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hu₁I, hy0_both.1⟩
          · exact Finset.mem_filter.mpr ⟨hu₂I, hy0_both.2⟩
          · exact Finset.mem_filter.mpr ⟨huaI, hy₀ua⟩
      by_cases hz1_ua : G.Adj z₁ u_a
      · -- `N_I(z₁) = {u₁, u₂, u_a, w}` → 3-peel `[x₁, u₁, y₀, u₂, z₁, w]`!
        have h3_sub_z1 : ({u₁, u₂, u_a} : Finset α) ⊆ I.filter (G.Adj z₁) := by
          intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hu₁I, (Finset.mem_filter.mp hz₁F1).2⟩
          · exact Finset.mem_filter.mpr ⟨hu₂I, (Finset.mem_filter.mp hz₁F2).2⟩
          · exact Finset.mem_filter.mpr ⟨huaI, hz1_ua⟩
        have h3c : ({u₁, u₂, u_a} : Finset α).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hu12, hu1a]), Finset.card_pair hu2a]
        obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp (by
          rw [Finset.card_sdiff_of_subset h3_sub_z1, hF_deg4 z₁ hz₁F, h3c] :
            ((I.filter (G.Adj z₁)) \ {u₁, u₂, u_a}).card = 1)
        have hw_mem := hw_eq.symm ▸ Finset.mem_singleton_self w
        have hwI := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw_mem).1).1
        have hz₁w := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw_mem).1).2
        have hu1w : u₁ ≠ w := fun h => (Finset.mem_sdiff.mp hw_mem).2 (by simp [h])
        have hu2w : u₂ ≠ w := fun h => (Finset.mem_sdiff.mp hw_mem).2 (by simp [h])
        have huaw : u_a ≠ w := fun h => (Finset.mem_sdiff.mp hw_mem).2 (by simp [h])
        have hz₁_eq_I : I.filter (G.Adj z₁) = insert w {u₁, u₂, u_a} := by
          ext u; constructor
          · intro hu; by_cases h3 : u ∈ ({u₁, u₂, u_a} : Finset α)
            · exact Finset.mem_insert_of_mem h3
            · exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp (hw_eq ▸ Finset.mem_sdiff.mpr ⟨hu, h3⟩)))
          · intro hu; rcases Finset.mem_insert.mp hu with rfl | h3
            · exact (Finset.mem_sdiff.mp hw_mem).1
            · exact h3_sub_z1 h3
        have hI''' := biu_k4_m8_deg_sdiff3_I_both (G := G) hdegI
          (x₁ := x₁) (x₂ := y₀) (x₃ := z₁) (u₁ := u₁) (u₂ := u₂) (u₃ := w) (u_bad := u_a)
          ⟨x₁, by simp, fun h => by
            have hm : u_a ∈ ({u₁, u₂} : Finset α) := hx₁_eq ▸ Finset.mem_filter.mpr ⟨huaI, h⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with h1 | h2; exact hu1a h1.symm; exact hu2a h2.symm⟩
          (fun u hu hne => by
            have huI := (Finset.mem_sdiff.mp hu).1; have huN := (Finset.mem_sdiff.mp hu).2
            refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
            · have hm : u ∈ ({u₁, u₂} : Finset α) := hx₁_eq ▸ Finset.mem_filter.mpr ⟨huI, h⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl | rfl <;> exact huN (by simp)
            · have hm : u ∈ ({u₁, u₂, u_a} : Finset α) := hy₀_eq ▸ Finset.mem_filter.mpr ⟨huI, h⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with rfl | rfl | rfl; exact huN (by simp); exact huN (by simp); exact hne rfl
            · have hm : u ∈ insert w ({u₁, u₂, u_a} : Finset α) := hz₁_eq_I ▸ Finset.mem_filter.mpr ⟨huI, h⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with rfl | rfl | rfl | rfl; exact huN (by simp); exact huN (by simp); exact huN (by simp); exact hne rfl)
        refine biu_k4_m8_peel3_ok hdisj hcov hSc hIc hdegI hx₁S hy₀S hz₁S hx1y0 hx1z1 hy0z1
          hu₁I hu₂I hwI hu12 hu1w hu2w hx₁u₁ hy0_both.1 hy0_both.2 (Finset.mem_filter.mp hz₁F2).2 hz₁w hI'''.1 hI'''.2 ?_
        intro y hy
        have hy' : y ∈ S \ {x₁} := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy).1,
          fun h => (Finset.mem_sdiff.mp hy).2 (by simp [Finset.mem_singleton.mp h])⟩
        have hney0 : y ≠ y₀ := fun h => (Finset.mem_sdiff.mp hy).2 (by simp [h])
        have hnez1 : y ≠ z₁ := fun h => (Finset.mem_sdiff.mp hy).2 (by simp [h])
        by_cases hyF : y ∈ F
        · have hnot_both : ¬(G.Adj y u₁ ∧ G.Adj y u₂) := fun ⟨h1, h2⟩ => by
            have hy12 : y ∈ F₁₂ := Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hyF, h1⟩, Finset.mem_filter.mpr ⟨hyF, h2⟩⟩
            rw [hz₁_eq, Finset.mem_singleton] at hy12; exact hnez1 hy12
          rcases not_and_or.mp hnot_both with hna1 | hna2
          · have hge := biu_card_filter_sdiff_ge (G := G) (I \ {u₁}) {u₂, w} y
            rw [Finset.card_pair hu2w, biu_card_filter_sdiff_eq_of_not_adj I {u₁} y
              (fun b hb h => hna1 (Finset.mem_singleton.mp hb ▸ h)), ← biu_sdiff_triple_eq1 I u₁ u₂ w,
              hF_deg4 y hyF] at hge; omega
          · have htr : I \ {u₁, u₂, w} = (I \ {u₂}) \ {u₁, w} := by
              ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]; tauto
            have hge := biu_card_filter_sdiff_ge (G := G) (I \ {u₂}) {u₁, w} y
            rw [Finset.card_pair hu1w, biu_card_filter_sdiff_eq_of_not_adj I {u₂} y
              (fun b hb h => hna2 (Finset.mem_singleton.mp hb ▸ h)), ← htr, hF_deg4 y hyF] at hge; omega
        · have h5 := hnotFT_ge5 y hy' hney0 hyF
          have hge := biu_card_filter_sdiff_ge (G := G) I {u₁, u₂, w} y
          rw [Finset.card_insert_of_notMem (by simp [hu12, hu1w]), Finset.card_pair hu2w] at hge; omega
      · -- `z₁ ≁ u_a` → 2-peel `[x₁, u₁, y₀, u_a]` (`|F₁ ∩ N(u_a)| ≤ |F₁ \ {z₁}| = 1`)!
        refine biu_k4_m8_case2b_peel2_w hdisj hcov hSc hIc hdegI hx₁S hy₀S hx1y0 hu₁I hu₂I huaI
          hu12 hu1a hu2a hx₁_eq (Or.inl hy₀_d3) hx₁u₁ hy0_both.1 hy₀ua
          (hS''_ge2_of_y0 y₀ u₁ u_a hu₁I huaI hu1a (Or.inl rfl)) ?_
        have hsub : (S \ {x₁, y₀}).filter (fun y => ((I \ {u₁, u_a}).filter (G.Adj y)).card ≤ 2) ⊆ F₁.erase z₁ := by
          intro y hy
          have hy'' := (Finset.mem_filter.mp hy).1; have hle2 := (Finset.mem_filter.mp hy).2
          have hy' : y ∈ S \ {x₁} := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy'').1,
            fun h => (Finset.mem_sdiff.mp hy'').2 (by simp [Finset.mem_singleton.mp h])⟩
          have hney0 : y ≠ y₀ := fun h => (Finset.mem_sdiff.mp hy'').2 (by simp [h])
          have hdrop := biu_card_filter_sdiff_pair (G := G) I hu₁I huaI hu1a y
          have hyF : y ∈ F := by by_contra hn; have := hnotFT_ge5 y hy' hney0 hn; split_ifs at hdrop <;> omega
          rw [hF_deg4 y hyF] at hdrop
          have hyu1 : G.Adj y u₁ := by by_contra hn; simp only [hn, ↓reduceIte] at hdrop; split_ifs at hdrop <;> omega
          have hyua : G.Adj y u_a := by by_contra hn; simp only [hyu1, hn, ↓reduceIte] at hdrop; omega
          exact Finset.mem_erase.mpr ⟨fun h => hz1_ua (h ▸ hyua), Finset.mem_filter.mpr ⟨hyF, hyu1⟩⟩
        have hF1_eq2 : F₁.card = 2 := by omega
        exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem hz₁F1, hF1_eq2])
    · -- `¬(y₀ ~ u₁ ∧ y₀ ~ u₂)` → 2-peel `[x₁, u₁, z₁, u₂]`!
      refine biu_k4_m8_case2b_peel2_ub hdisj hcov hSc hIc hdegI hx₁S hz₁S hx1z1 hu₁I hu₂I hu12
        hx₁_eq (by rw [hF_deg4 z₁ hz₁F]) hx₁u₁ (Finset.mem_filter.mp hz₁F1).2 (Finset.mem_filter.mp hz₁F2).2
        (hS''_ge2_of_y0 z₁ u₁ u₂ hu₁I hu₂I hu12 (Or.inr hy0_both)) ?_
      have hsub : (S \ {x₁, z₁}).filter (fun y => ((I \ {u₁, u₂}).filter (G.Adj y)).card ≤ 2) ⊆ {y₀} := by
        intro y hy; rw [Finset.mem_singleton]; by_contra hney0
        have hy'' := (Finset.mem_filter.mp hy).1; have hle2 := (Finset.mem_filter.mp hy).2
        have hy' : y ∈ S \ {x₁} := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy'').1,
          fun h => (Finset.mem_sdiff.mp hy'').2 (by simp [Finset.mem_singleton.mp h])⟩
        have hnez1 : y ≠ z₁ := fun h => (Finset.mem_sdiff.mp hy'').2 (by simp [h])
        have hdrop := biu_card_filter_sdiff_pair (G := G) I hu₁I hu₂I hu12 y
        have hyF : y ∈ F := by by_contra hn; have := hnotFT_ge5 y hy' hney0 hn; split_ifs at hdrop <;> omega
        rw [hF_deg4 y hyF] at hdrop
        have hyu1 : G.Adj y u₁ := by by_contra hn; simp only [hn, ↓reduceIte] at hdrop; split_ifs at hdrop <;> omega
        have hyu2 : G.Adj y u₂ := by by_contra hn; simp only [hyu1, hn, ↓reduceIte] at hdrop; omega
        have hy12 : y ∈ F₁₂ := Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hyF, hyu1⟩, Finset.mem_filter.mpr ⟨hyF, hyu2⟩⟩
        rw [hz₁_eq, Finset.mem_singleton] at hy12; exact hnez1 hy12
      exact (Finset.card_le_card hsub).trans (by simp)
  · -- Subcase `|F₁₂| ≥ 2`: forces `F₁ = F₁₂` (`|F₁₂| ∈ {2, 3}`)!
    have h12_ge2 : 2 ≤ F₁₂.card := by omega
    have h12_le3 : F₁₂.card ≤ 3 := (Finset.card_le_card (Finset.inter_subset_left.trans (Finset.filter_subset _ _))).trans hF_le3
    have hF1_eq_F12 : F₁₂ = F₁ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have hF12_sub_S : F₁₂ ⊆ S := (Finset.inter_subset_left.trans (Finset.filter_subset _ _)).trans (hF_sub.trans Finset.sdiff_subset)
    have hx₁_not_F12 : x₁ ∉ F₁₂ := fun h => (Finset.mem_sdiff.mp (hF_sub (Finset.mem_filter.mp (Finset.mem_inter.mp h).1).1)).2 (Finset.mem_singleton_self _)
    have hy₀_not_F12 : y₀ ∉ F₁₂ := fun h => hy₀_notF (Finset.mem_filter.mp (Finset.mem_inter.mp h).1).1
    let U₁₂ := (I \ {u₁, u₂}).filter (fun w => ∃ z ∈ F₁₂, G.Adj z w)
    have hU12_ge : F₁₂.card ≤ U₁₂.card := by
      have hH12 := hHall (insert x₁ F₁₂) (Finset.insert_subset hx₁S hF12_sub_S)
        (by rw [Finset.card_insert_of_notMem hx₁_not_F12]; omega)
        (by rw [Finset.card_insert_of_notMem hx₁_not_F12]; omega)
      rw [Finset.card_insert_of_notMem hx₁_not_F12] at hH12
      have hsub : I.filter (fun u => ∃ x ∈ insert x₁ F₁₂, G.Adj x u) ⊆ {u₁, u₂} ∪ U₁₂ := by
        intro u hu; have huI := (Finset.mem_filter.mp hu).1
        obtain ⟨x, hx, hxu⟩ := (Finset.mem_filter.mp hu).2
        by_cases h12 : u ∈ ({u₁, u₂} : Finset α)
        · exact Finset.mem_union_left _ h12
        · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨huI, h12⟩, ?_⟩)
          rcases Finset.mem_insert.mp hx with rfl | hx12
          · exact (h12 (hx₁_eq ▸ Finset.mem_filter.mpr ⟨huI, hxu⟩)).elim
          · exact ⟨x, hx12, hxu⟩
      have hle := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by rw [Finset.card_pair hu12]))
      omega
    have hH_all := hHall (insert x₁ (insert y₀ F₁₂))
      (Finset.insert_subset hx₁S (Finset.insert_subset hy₀S hF12_sub_S))
      (by rw [Finset.card_insert_of_notMem (by simp [hx1y0, hx₁_not_F12]), Finset.card_insert_of_notMem hy₀_not_F12]; omega)
      (by rw [Finset.card_insert_of_notMem (by simp [hx1y0, hx₁_not_F12]), Finset.card_insert_of_notMem hy₀_not_F12]; omega)
    rw [Finset.card_insert_of_notMem (by simp [hx1y0, hx₁_not_F12]), Finset.card_insert_of_notMem hy₀_not_F12] at hH_all
    have hdeg_F12_U12 : ∀ z ∈ F₁₂, (U₁₂.filter (G.Adj z)).card = 2 := by
      intro z hz
      have heq : U₁₂.filter (G.Adj z) = (I \ {u₁, u₂}).filter (G.Adj z) := by
        ext w; simp only [U₁₂, Finset.mem_filter]
        exact ⟨fun ⟨⟨hw, _⟩, h⟩ => ⟨hw, h⟩, fun ⟨hw, h⟩ => ⟨⟨hw, z, hz, h⟩, h⟩⟩
      rw [heq]
      have hdrop := biu_card_filter_sdiff_pair (G := G) I hu₁I hu₂I hu12 z
      have hzF := (Finset.mem_filter.mp (Finset.mem_inter.mp hz).1).1
      have hz1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hz).1).2
      have hz2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hz).2).2
      simp only [hF_deg4 z hzF, hz1, hz2, ↓reduceIte] at hdrop; omega
    -- Helper: peel `[x₁, u₁, z₁, w]` for `z₁ ∈ F₁₂`, `w ∈ U₁₂` when `y₀ ≁ w` (if `y₀ ~ u₁`) and `|F₁₂ ∩ N(w)| = 1`
    have hpeel_z1_w : ∀ (z₁ w : α), z₁ ∈ F₁₂ → w ∈ I \ {u₁, u₂} → G.Adj z₁ w →
        ¬(G.Adj y₀ u₁ ∧ G.Adj y₀ w) →
        ((insert y₀ F₁₂).filter (fun y => (y = y₀ ∧ (G.Adj y₀ u₁ ∨ G.Adj y₀ w)) ∨ (y ∈ F₁₂ ∧ G.Adj y w))).card ≤ 2 →
        HasHamiltonianPath G := by
      intro z₁ w hz₁_12 hw' hz₁w hy0_not_both hbad_le2
      have hwI := (Finset.mem_sdiff.mp hw').1
      have hu1w : u₁ ≠ w := fun h => (Finset.mem_sdiff.mp hw').2 (by simp [h])
      have hu2w : u₂ ≠ w := fun h => (Finset.mem_sdiff.mp hw').2 (by simp [h])
      have hz₁F1 := (Finset.mem_inter.mp hz₁_12).1; have hz₁F2 := (Finset.mem_inter.mp hz₁_12).2
      have hz₁F := (Finset.mem_filter.mp hz₁F1).1
      have hz₁' := hF_sub hz₁F; have hz₁S := (Finset.mem_sdiff.mp hz₁').1
      have hx1z1 : x₁ ≠ z₁ := fun h => (Finset.mem_sdiff.mp hz₁').2 (Finset.mem_singleton.mpr h.symm)
      refine biu_k4_m8_case2b_peel2_w hdisj hcov hSc hIc hdegI hx₁S hz₁S hx1z1 hu₁I hu₂I hwI
        hu12 hu1w hu2w hx₁_eq (Or.inr ⟨hF_deg4 z₁ hz₁F, (Finset.mem_filter.mp hz₁F2).2⟩)
        hx₁u₁ (Finset.mem_filter.mp hz₁F1).2 hz₁w
        (hS''_ge2_of_y0 z₁ u₁ w hu₁I hwI hu1w (Or.inr hy0_not_both)) ?_
      have hsub : (S \ {x₁, z₁}).filter (fun y => ((I \ {u₁, w}).filter (G.Adj y)).card ≤ 2) ⊆
          ((insert y₀ F₁₂).filter (fun y => (y = y₀ ∧ (G.Adj y₀ u₁ ∨ G.Adj y₀ w)) ∨ (y ∈ F₁₂ ∧ G.Adj y w))).erase z₁ := by
        intro y hy
        have hy'' := (Finset.mem_filter.mp hy).1; have hle2 := (Finset.mem_filter.mp hy).2
        have hy' : y ∈ S \ {x₁} := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy'').1,
          fun h => (Finset.mem_sdiff.mp hy'').2 (by simp [Finset.mem_singleton.mp h])⟩
        have hnez1 : y ≠ z₁ := fun h => (Finset.mem_sdiff.mp hy'').2 (by simp [h])
        have hdrop := biu_card_filter_sdiff_pair (G := G) I hu₁I hwI hu1w y
        refine Finset.mem_erase.mpr ⟨hnez1, Finset.mem_filter.mpr ?_⟩
        by_cases hy0 : y = y₀
        · rw [hy0] at hle2 hdrop ⊢; rw [hy₀_d3] at hdrop
          refine ⟨Finset.mem_insert_self _ _, Or.inl ⟨rfl, ?_⟩⟩
          by_contra h; push Not at h; simp only [h.1, h.2, ↓reduceIte] at hdrop; omega
        · have hyF : y ∈ F := by by_contra hn; have := hnotFT_ge5 y hy' hy0 hn; split_ifs at hdrop <;> omega
          rw [hF_deg4 y hyF] at hdrop
          have hyu1 : G.Adj y u₁ := by by_contra hn; simp only [hn, ↓reduceIte] at hdrop; split_ifs at hdrop <;> omega
          have hyw : G.Adj y w := by by_contra hn; simp only [hyu1, hn, ↓reduceIte] at hdrop; omega
          have hy12 : y ∈ F₁₂ := hF1_eq_F12.symm ▸ Finset.mem_filter.mpr ⟨hyF, hyu1⟩
          exact ⟨Finset.mem_insert_of_mem hy12, Or.inr ⟨hy12, hyw⟩⟩
      have hz1_in : z₁ ∈ (insert y₀ F₁₂).filter (fun y => (y = y₀ ∧ (G.Adj y₀ u₁ ∨ G.Adj y₀ w)) ∨ (y ∈ F₁₂ ∧ G.Adj y w)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hz₁_12, Or.inr ⟨hz₁_12, hz₁w⟩⟩
      exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem hz1_in]; omega)
    by_cases hy0_u1 : G.Adj y₀ u₁
    · -- `y₀ ~ u₁`: split on `y₀ ~ u₂` vs `y₀ ≁ u₂`
      by_cases hy0_u2 : G.Adj y₀ u₂
      · -- `N_I(y₀) = {u₁, u₂, u_a}`!
        have h12_sub_y0 : ({u₁, u₂} : Finset α) ⊆ I.filter (G.Adj y₀) := by
          intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl; exact Finset.mem_filter.mpr ⟨hu₁I, hy0_u1⟩; exact Finset.mem_filter.mpr ⟨hu₂I, hy0_u2⟩
        obtain ⟨u_a, hua_eq⟩ := Finset.card_eq_one.mp (by
          rw [Finset.card_sdiff_of_subset h12_sub_y0, hy₀_d3, Finset.card_pair hu12] :
            ((I.filter (G.Adj y₀)) \ {u₁, u₂}).card = 1)
        have hua_mem := hua_eq.symm ▸ Finset.mem_singleton_self u_a
        have huaI := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hua_mem).1).1
        have hy₀ua := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hua_mem).1).2
        have hu1a : u₁ ≠ u_a := fun h => (Finset.mem_sdiff.mp hua_mem).2 (by simp [h])
        have hu2a : u₂ ≠ u_a := fun h => (Finset.mem_sdiff.mp hua_mem).2 (by simp [h])
        have hy₀_eq : I.filter (G.Adj y₀) = {u₁, u₂, u_a} := by
          ext u; constructor
          · intro hu; by_cases h12 : u ∈ ({u₁, u₂} : Finset α)
            · simp only [Finset.mem_insert, Finset.mem_singleton] at h12 ⊢; rcases h12 with rfl | rfl <;> simp
            · have h3 : u = u_a := Finset.mem_singleton.mp (hua_eq ▸ Finset.mem_sdiff.mpr ⟨hu, h12⟩); simp [h3]
          · intro hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl
            · exact Finset.mem_filter.mpr ⟨hu₁I, hy0_u1⟩
            · exact Finset.mem_filter.mpr ⟨hu₂I, hy0_u2⟩
            · exact Finset.mem_filter.mpr ⟨huaI, hy₀ua⟩
        by_cases hua_le1 : (F₁₂.filter (G.Adj u_a)).card ≤ 1
        · -- 2-peel `[x₁, u₁, y₀, u_a]`!
          refine biu_k4_m8_case2b_peel2_w hdisj hcov hSc hIc hdegI hx₁S hy₀S hx1y0 hu₁I hu₂I huaI
            hu12 hu1a hu2a hx₁_eq (Or.inl hy₀_d3) hx₁u₁ hy0_u1 hy₀ua
            (hS''_ge2_of_y0 y₀ u₁ u_a hu₁I huaI hu1a (Or.inl rfl)) ?_
          have hsub : (S \ {x₁, y₀}).filter (fun y => ((I \ {u₁, u_a}).filter (G.Adj y)).card ≤ 2) ⊆ F₁₂.filter (G.Adj u_a) := by
            intro y hy
            have hy'' := (Finset.mem_filter.mp hy).1; have hle2 := (Finset.mem_filter.mp hy).2
            have hy' : y ∈ S \ {x₁} := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy'').1,
              fun h => (Finset.mem_sdiff.mp hy'').2 (by simp [Finset.mem_singleton.mp h])⟩
            have hney0 : y ≠ y₀ := fun h => (Finset.mem_sdiff.mp hy'').2 (by simp [h])
            have hdrop := biu_card_filter_sdiff_pair (G := G) I hu₁I huaI hu1a y
            have hyF : y ∈ F := by by_contra hn; have := hnotFT_ge5 y hy' hney0 hn; split_ifs at hdrop <;> omega
            rw [hF_deg4 y hyF] at hdrop
            have hyu1 : G.Adj y u₁ := by by_contra hn; simp only [hn, ↓reduceIte] at hdrop; split_ifs at hdrop <;> omega
            have hyua : G.Adj y u_a := by by_contra hn; simp only [hyu1, hn, ↓reduceIte] at hdrop; omega
            exact Finset.mem_filter.mpr ⟨hF1_eq_F12.symm ▸ Finset.mem_filter.mpr ⟨hyF, hyu1⟩, hyua.symm⟩
          exact (Finset.card_le_card hsub).trans hua_le1
        · -- `|F₁₂ ∩ N(u_a)| ≥ 2`: double-count on `U' := U₁₂.erase u_a` (`|U'| ≥ |F₁₂|`)!
          let U' := U₁₂.erase u_a
          have hU'_ge : F₁₂.card ≤ U'.card := by
            have hsub : I.filter (fun u => ∃ x ∈ insert x₁ (insert y₀ F₁₂), G.Adj x u) ⊆ {u₁, u₂, u_a} ∪ U' := by
              intro u hu; have huI := (Finset.mem_filter.mp hu).1
              obtain ⟨x, hx, hxu⟩ := (Finset.mem_filter.mp hu).2
              by_cases h3 : u ∈ ({u₁, u₂, u_a} : Finset α)
              · exact Finset.mem_union_left _ h3
              · refine Finset.mem_union_right _ ?_
                have hnea : u ≠ u_a := fun h => h3 (by simp [h])
                have hn12 : u ∉ ({u₁, u₂} : Finset α) := fun h => h3 (by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢; rcases h with rfl | rfl <;> simp)
                rcases Finset.mem_insert.mp hx with rfl | hx2
                · exact (hn12 (hx₁_eq ▸ Finset.mem_filter.mpr ⟨huI, hxu⟩)).elim
                · rcases Finset.mem_insert.mp hx2 with rfl | hx12
                  · exact (h3 (hy₀_eq ▸ Finset.mem_filter.mpr ⟨huI, hxu⟩)).elim
                  · exact Finset.mem_erase.mpr ⟨hnea, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨huI, hn12⟩, x, hx12, hxu⟩⟩
            have h3c : ({u₁, u₂, u_a} : Finset α).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [hu12, hu1a]), Finset.card_pair hu2a]
            have hle := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by rw [h3c]))
            omega
          have hsum_U' : ∑ w ∈ U', (F₁₂.filter (G.Adj w)).card < 2 * U'.card := by
            have hua_in : u_a ∈ U₁₂ := by
              obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (F₁₂.filter (G.Adj u_a)).card)
              exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨huaI, by simp [hu1a.symm, hu2a.symm]⟩,
                z, (Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2.symm⟩
            have h1 := Finset.add_sum_erase U₁₂ (fun w => (F₁₂.filter (G.Adj w)).card) hua_in
            change (F₁₂.filter (G.Adj u_a)).card + ∑ w ∈ U', (F₁₂.filter (G.Adj w)).card =
              ∑ w ∈ U₁₂, (F₁₂.filter (G.Adj w)).card at h1
            have htot : ∑ w ∈ U₁₂, (F₁₂.filter (G.Adj w)).card = 2 * F₁₂.card := by
              rw [← biu_sum_deg_eq F₁₂ U₁₂]
              calc ∑ z ∈ F₁₂, (U₁₂.filter (G.Adj z)).card = ∑ _z ∈ F₁₂, (2 : ℕ) := Finset.sum_congr rfl hdeg_F12_U12
                _ = 2 * F₁₂.card := by simp [Nat.mul_comm]
            omega
          obtain ⟨w, hw_U', hw_lt2⟩ := biu_exists_lt_of_sum_lt hsum_U'
          have hw_U12 := Finset.mem_of_mem_erase hw_U'
          have hw_nea : w ≠ u_a := Finset.ne_of_mem_erase hw_U'
          have hw' := (Finset.mem_filter.mp hw_U12).1
          obtain ⟨z₁, hz₁_12, hz₁w⟩ := (Finset.mem_filter.mp hw_U12).2
          have hny0w : ¬G.Adj y₀ w := fun h => by
            have hm : w ∈ ({u₁, u₂, u_a} : Finset α) := hy₀_eq ▸ Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hw').1, h⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl | rfl
            · exact (Finset.mem_sdiff.mp hw').2 (by simp)
            · exact (Finset.mem_sdiff.mp hw').2 (by simp)
            · exact hw_nea rfl
          refine hpeel_z1_w z₁ w hz₁_12 hw' hz₁w (fun h => hny0w h.2) ?_
          have hsub : (insert y₀ F₁₂).filter (fun y => (y = y₀ ∧ (G.Adj y₀ u₁ ∨ G.Adj y₀ w)) ∨ (y ∈ F₁₂ ∧ G.Adj y w)) ⊆
              insert y₀ (F₁₂.filter (G.Adj w)) := by
            intro y hy; rcases (Finset.mem_filter.mp hy).2 with ⟨rfl, _⟩ | ⟨hy12, hyw⟩
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hy12, hyw.symm⟩)
          exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by omega))
      · -- `y₀ ~ u₁ ∧ y₀ ≁ u₂`: `N_I(y₀) = {u₁, u_a, u_b}`!
        have hu1_in_y0 : u₁ ∈ I.filter (G.Adj y₀) := Finset.mem_filter.mpr ⟨hu₁I, hy0_u1⟩
        obtain ⟨u_a, hua_er, u_b, hub_er, huab⟩ := Finset.one_lt_card.mp (by
          rw [Finset.card_erase_of_mem hu1_in_y0, hy₀_d3]; omega : 1 < ((I.filter (G.Adj y₀)).erase u₁).card)
        have huaI := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hua_er)).1
        have hubI := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hub_er)).1
        have hy₀ua := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hua_er)).2
        have hy₀ub := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hub_er)).2
        have hu1a : u₁ ≠ u_a := (Finset.ne_of_mem_erase hua_er).symm
        have hu1b : u₁ ≠ u_b := (Finset.ne_of_mem_erase hub_er).symm
        have hu2a : u₂ ≠ u_a := fun h => hy0_u2 (h ▸ hy₀ua)
        have hu2b : u₂ ≠ u_b := fun h => hy0_u2 (h ▸ hy₀ub)
        have hy₀_eq : I.filter (G.Adj y₀) = {u₁, u_a, u_b} := by
          refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
          · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl; exact hu1_in_y0; exact Finset.mem_of_mem_erase hua_er; exact Finset.mem_of_mem_erase hub_er
          · rw [Finset.card_insert_of_notMem (by simp [hu1a, hu1b]), Finset.card_pair huab, hy₀_d3]
        have htry_y0 : ∀ (v : α), v ∈ I → u₁ ≠ v → u₂ ≠ v → G.Adj y₀ v → (F₁₂.filter (G.Adj v)).card ≤ 1 →
            HasHamiltonianPath G := by
          intro v hvI hu1v hu2v hy0v hv_le1
          refine biu_k4_m8_case2b_peel2_w hdisj hcov hSc hIc hdegI hx₁S hy₀S hx1y0 hu₁I hu₂I hvI
            hu12 hu1v hu2v hx₁_eq (Or.inl hy₀_d3) hx₁u₁ hy0_u1 hy0v
            (hS''_ge2_of_y0 y₀ u₁ v hu₁I hvI hu1v (Or.inl rfl)) ?_
          have hsub : (S \ {x₁, y₀}).filter (fun y => ((I \ {u₁, v}).filter (G.Adj y)).card ≤ 2) ⊆ F₁₂.filter (G.Adj v) := by
            intro y hy
            have hy'' := (Finset.mem_filter.mp hy).1; have hle2 := (Finset.mem_filter.mp hy).2
            have hy' : y ∈ S \ {x₁} := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy'').1,
              fun h => (Finset.mem_sdiff.mp hy'').2 (by simp [Finset.mem_singleton.mp h])⟩
            have hney0 : y ≠ y₀ := fun h => (Finset.mem_sdiff.mp hy'').2 (by simp [h])
            have hdrop := biu_card_filter_sdiff_pair (G := G) I hu₁I hvI hu1v y
            have hyF : y ∈ F := by by_contra hn; have := hnotFT_ge5 y hy' hney0 hn; split_ifs at hdrop <;> omega
            rw [hF_deg4 y hyF] at hdrop
            have hyu1 : G.Adj y u₁ := by by_contra hn; simp only [hn, ↓reduceIte] at hdrop; split_ifs at hdrop <;> omega
            have hyv : G.Adj y v := by by_contra hn; simp only [hyu1, hn, ↓reduceIte] at hdrop; omega
            exact Finset.mem_filter.mpr ⟨hF1_eq_F12.symm ▸ Finset.mem_filter.mpr ⟨hyF, hyu1⟩, hyv.symm⟩
          exact (Finset.card_le_card hsub).trans hv_le1
        by_cases ha_le1 : (F₁₂.filter (G.Adj u_a)).card ≤ 1
        · exact htry_y0 u_a huaI hu1a hu2a hy₀ua ha_le1
        · by_cases hb_le1 : (F₁₂.filter (G.Adj u_b)).card ≤ 1
          · exact htry_y0 u_b hubI hu1b hu2b hy₀ub hb_le1
          · -- Both `|F₁₂ ∩ N(u_a)| ≥ 2` and `|F₁₂ ∩ N(u_b)| ≥ 2`: double-count on `U' := U₁₂ \ {u_a, u_b}`!
            let U' := U₁₂ \ {u_a, u_b}
            have hU'_ge : F₁₂.card - 1 ≤ U'.card := by
              have hsub : I.filter (fun u => ∃ x ∈ insert x₁ (insert y₀ F₁₂), G.Adj x u) ⊆ {u₁, u₂, u_a, u_b} ∪ U' := by
                intro u hu; have huI := (Finset.mem_filter.mp hu).1
                obtain ⟨x, hx, hxu⟩ := (Finset.mem_filter.mp hu).2
                by_cases h4 : u ∈ ({u₁, u₂, u_a, u_b} : Finset α)
                · exact Finset.mem_union_left _ h4
                · refine Finset.mem_union_right _ ?_
                  have hn12 : u ∉ ({u₁, u₂} : Finset α) := fun h => h4 (by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢; rcases h with rfl | rfl <;> simp)
                  have hnab : u ∉ ({u_a, u_b} : Finset α) := fun h => h4 (by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢; rcases h with rfl | rfl <;> simp)
                  rcases Finset.mem_insert.mp hx with rfl | hx2
                  · exact (hn12 (hx₁_eq ▸ Finset.mem_filter.mpr ⟨huI, hxu⟩)).elim
                  · rcases Finset.mem_insert.mp hx2 with rfl | hx12
                    · have hm : u ∈ ({u₁, u_a, u_b} : Finset α) := hy₀_eq ▸ Finset.mem_filter.mpr ⟨huI, hxu⟩
                      exact (h4 (by simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; rcases hm with rfl | rfl | rfl <;> simp)).elim
                    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨huI, hn12⟩, x, hx12, hxu⟩, hnab⟩
              have h4c : ({u₁, u₂, u_a, u_b} : Finset α).card ≤ 4 :=
                (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans
                  (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)) 1)
              have hle := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right h4c _))
              omega
            have huab_sub : ({u_a, u_b} : Finset α) ⊆ U₁₂ := by
              intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with hv | hv
              · rw [hv]; obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (F₁₂.filter (G.Adj u_a)).card)
                exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨huaI, by simp [hu1a.symm, hu2a.symm]⟩,
                  z, (Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2.symm⟩
              · rw [hv]; obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (F₁₂.filter (G.Adj u_b)).card)
                exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hubI, by simp [hu1b.symm, hu2b.symm]⟩,
                  z, (Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2.symm⟩
            have hsum_U' : ∑ w ∈ U', (F₁₂.filter (G.Adj w)).card < 2 * U'.card := by
              have h1 := Finset.sum_sdiff huab_sub (f := fun w => (F₁₂.filter (G.Adj w)).card)
              change (∑ w ∈ U', (F₁₂.filter (G.Adj w)).card) +
                (∑ w ∈ ({u_a, u_b} : Finset α), (F₁₂.filter (G.Adj w)).card) =
                ∑ w ∈ U₁₂, (F₁₂.filter (G.Adj w)).card at h1
              rw [Finset.sum_pair huab] at h1
              have htot : ∑ w ∈ U₁₂, (F₁₂.filter (G.Adj w)).card = 2 * F₁₂.card := by
                rw [← biu_sum_deg_eq F₁₂ U₁₂]
                calc ∑ z ∈ F₁₂, (U₁₂.filter (G.Adj z)).card = ∑ _z ∈ F₁₂, (2 : ℕ) := Finset.sum_congr rfl hdeg_F12_U12
                  _ = 2 * F₁₂.card := by simp [Nat.mul_comm]
              omega
            obtain ⟨w, hw_U', hw_lt2⟩ := biu_exists_lt_of_sum_lt hsum_U'
            have hw_U12 := (Finset.mem_sdiff.mp hw_U').1
            have hw_nab := (Finset.mem_sdiff.mp hw_U').2
            have hw' := (Finset.mem_filter.mp hw_U12).1
            obtain ⟨z₁, hz₁_12, hz₁w⟩ := (Finset.mem_filter.mp hw_U12).2
            have hny0w : ¬G.Adj y₀ w := fun h => by
              have hm : w ∈ ({u₁, u_a, u_b} : Finset α) := hy₀_eq ▸ Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hw').1, h⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with rfl | rfl | rfl
              · exact (Finset.mem_sdiff.mp hw').2 (by simp)
              · exact hw_nab (by simp)
              · exact hw_nab (by simp)
            refine hpeel_z1_w z₁ w hz₁_12 hw' hz₁w (fun h => hny0w h.2) ?_
            have hsub : (insert y₀ F₁₂).filter (fun y => (y = y₀ ∧ (G.Adj y₀ u₁ ∨ G.Adj y₀ w)) ∨ (y ∈ F₁₂ ∧ G.Adj y w)) ⊆
                insert y₀ (F₁₂.filter (G.Adj w)) := by
              intro y hy; rcases (Finset.mem_filter.mp hy).2 with ⟨rfl, _⟩ | ⟨hy12, hyw⟩
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hy12, hyw.symm⟩)
            exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by omega))
    · -- `y₀ ≁ u₁`: try `∃ w ∈ U₁₂` with `|(insert y₀ F₁₂) ∩ N(w)| ≤ 2`, else `|F₁₂| = |U₁₂| = 2`, `y₀ ≁ u₂` → peel `[x₁, u₁, z₁, u₂]`!
      by_cases hex_w : ∃ w ∈ U₁₂, ((insert y₀ F₁₂).filter (G.Adj w)).card ≤ 2
      · obtain ⟨w, hw_U12, hw_le2⟩ := hex_w
        have hw' := (Finset.mem_filter.mp hw_U12).1
        obtain ⟨z₁, hz₁_12, hz₁w⟩ := (Finset.mem_filter.mp hw_U12).2
        refine hpeel_z1_w z₁ w hz₁_12 hw' hz₁w (fun h => hy0_u1 h.1) ?_
        have hsub : (insert y₀ F₁₂).filter (fun y => (y = y₀ ∧ (G.Adj y₀ u₁ ∨ G.Adj y₀ w)) ∨ (y ∈ F₁₂ ∧ G.Adj y w)) ⊆
            (insert y₀ F₁₂).filter (G.Adj w) := by
          intro y hy; rcases (Finset.mem_filter.mp hy).2 with ⟨rfl, h1 | h2⟩ | ⟨hy12, hyw⟩
          · exact (hy0_u1 h1).elim
          · exact Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, h2.symm⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hy12, hyw.symm⟩
        exact (Finset.card_le_card hsub).trans hw_le2
      · push Not at hex_w
        have hsum_ge : 3 * U₁₂.card ≤ ∑ w ∈ U₁₂, ((insert y₀ F₁₂).filter (G.Adj w)).card := by
          calc 3 * U₁₂.card = ∑ _w ∈ U₁₂, (3 : ℕ) := by simp [Nat.mul_comm]
            _ ≤ _ := Finset.sum_le_sum (fun w hw => hex_w w hw)
        have hsum_eq : ∑ w ∈ U₁₂, ((insert y₀ F₁₂).filter (G.Adj w)).card =
            (U₁₂.filter (G.Adj y₀)).card + 2 * F₁₂.card := by
          rw [← biu_sum_deg_eq (insert y₀ F₁₂) U₁₂, Finset.sum_insert hy₀_not_F12]
          congr 1
          calc ∑ z ∈ F₁₂, (U₁₂.filter (G.Adj z)).card = ∑ _z ∈ F₁₂, (2 : ℕ) := Finset.sum_congr rfl hdeg_F12_U12
            _ = 2 * F₁₂.card := by simp [Nat.mul_comm]
        have hy0_U12_le3 : (U₁₂.filter (G.Adj y₀)).card ≤ 3 := by
          have hsub : U₁₂.filter (G.Adj y₀) ⊆ I.filter (G.Adj y₀) :=
            fun w hw => Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).1).1, (Finset.mem_filter.mp hw).2⟩
          exact (Finset.card_le_card hsub).trans (by omega)
        have hU12_eq_F12 : U₁₂.card = F₁₂.card := by omega
        -- Cannot have `I.filter (G.Adj y₀) ⊆ insert u₂ U₁₂` (contradicts `hH_all`)!
        have hnot_sub : ¬(I.filter (G.Adj y₀) ⊆ insert u₂ U₁₂) := by
          intro hsub_y0
          have hNsub : I.filter (fun u => ∃ x ∈ insert x₁ (insert y₀ F₁₂), G.Adj x u) ⊆ {u₁, u₂} ∪ U₁₂ := by
            intro u hu; have huI := (Finset.mem_filter.mp hu).1
            obtain ⟨x, hx, hxu⟩ := (Finset.mem_filter.mp hu).2
            by_cases h12 : u ∈ ({u₁, u₂} : Finset α)
            · exact Finset.mem_union_left _ h12
            · refine Finset.mem_union_right _ ?_
              rcases Finset.mem_insert.mp hx with rfl | hx2
              · exact (h12 (hx₁_eq ▸ Finset.mem_filter.mpr ⟨huI, hxu⟩)).elim
              · rcases Finset.mem_insert.mp hx2 with rfl | hx12
                · rcases Finset.mem_insert.mp (hsub_y0 (Finset.mem_filter.mpr ⟨huI, hxu⟩)) with rfl | huU
                  · exact (h12 (by simp)).elim
                  · exact huU
                · exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨huI, h12⟩, x, hx12, hxu⟩
          have hle := (Finset.card_le_card hNsub).trans ((Finset.card_union_le _ _).trans (by rw [Finset.card_pair hu12]))
          omega
        have hF12_eq2 : F₁₂.card = 2 := by
          by_contra hne2
          have h3 : F₁₂.card = 3 := by omega
          have hy0_3 : (U₁₂.filter (G.Adj y₀)).card = 3 := by omega
          have hsub : U₁₂.filter (G.Adj y₀) ⊆ I.filter (G.Adj y₀) :=
            fun w hw => Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).1).1, (Finset.mem_filter.mp hw).2⟩
          have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
          exact hnot_sub (heq ▸ fun w hw => Finset.mem_insert_of_mem (Finset.mem_filter.mp hw).1)
        have hny0_u2 : ¬G.Adj y₀ u₂ := by
          intro hy0u2
          have hsub : insert u₂ (U₁₂.filter (G.Adj y₀)) ⊆ I.filter (G.Adj y₀) :=
            Finset.insert_subset (Finset.mem_filter.mpr ⟨hu₂I, hy0u2⟩)
              (fun w hw => Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).1).1, (Finset.mem_filter.mp hw).2⟩)
          have hu2_not : u₂ ∉ U₁₂.filter (G.Adj y₀) := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1).2 (by simp)
          have hge3 : 3 ≤ (insert u₂ (U₁₂.filter (G.Adj y₀))).card := by
            rw [Finset.card_insert_of_notMem hu2_not]; omega
          have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
          exact hnot_sub (heq ▸ fun w hw => by
            rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_filter.mp hw').1)
        -- Now `y₀ ≁ u₁` AND `y₀ ≁ u₂` and `|F₁₂| = 2`: 2-peel `[x₁, u₁, z₁, u₂]`!
        obtain ⟨z₁, hz₁_12⟩ := Finset.card_pos.mp (by omega : 0 < F₁₂.card)
        have hz₁F1 := (Finset.mem_inter.mp hz₁_12).1; have hz₁F2 := (Finset.mem_inter.mp hz₁_12).2
        have hz₁F := (Finset.mem_filter.mp hz₁F1).1
        have hz₁' := hF_sub hz₁F; have hz₁S := (Finset.mem_sdiff.mp hz₁').1
        have hx1z1 : x₁ ≠ z₁ := fun h => (Finset.mem_sdiff.mp hz₁').2 (Finset.mem_singleton.mpr h.symm)
        refine biu_k4_m8_case2b_peel2_ub hdisj hcov hSc hIc hdegI hx₁S hz₁S hx1z1 hu₁I hu₂I hu12
          hx₁_eq (by rw [hF_deg4 z₁ hz₁F]) hx₁u₁ (Finset.mem_filter.mp hz₁F1).2 (Finset.mem_filter.mp hz₁F2).2
          (hS''_ge2_of_y0 z₁ u₁ u₂ hu₁I hu₂I hu12 (Or.inr (fun h => hy0_u1 h.1))) ?_
        have hsub : (S \ {x₁, z₁}).filter (fun y => ((I \ {u₁, u₂}).filter (G.Adj y)).card ≤ 2) ⊆ F₁₂.erase z₁ := by
          intro y hy
          have hy'' := (Finset.mem_filter.mp hy).1; have hle2 := (Finset.mem_filter.mp hy).2
          have hy' : y ∈ S \ {x₁} := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy'').1,
            fun h => (Finset.mem_sdiff.mp hy'').2 (by simp [Finset.mem_singleton.mp h])⟩
          have hnez1 : y ≠ z₁ := fun h => (Finset.mem_sdiff.mp hy'').2 (by simp [h])
          have hdrop := biu_card_filter_sdiff_pair (G := G) I hu₁I hu₂I hu12 y
          have hney0 : y ≠ y₀ := fun h => by
            rw [h] at hle2 hdrop; simp only [hy₀_d3, hy0_u1, hny0_u2, ↓reduceIte] at hdrop; omega
          have hyF : y ∈ F := by by_contra hn; have := hnotFT_ge5 y hy' hney0 hn; split_ifs at hdrop <;> omega
          rw [hF_deg4 y hyF] at hdrop
          have hyu1 : G.Adj y u₁ := by split_ifs at hdrop with h1 h2; exact h1; omega; omega; omega
          exact Finset.mem_erase.mpr ⟨hnez1, hF1_eq_F12.symm ▸ Finset.mem_filter.mpr ⟨hyF, hyu1⟩⟩
        exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem hz₁_12, hF12_eq2])

/-- Case 2B-T2 Subcase 1 (WLOG `y₁, y₂ ~ u₂`): `T = {y₁, y₂}`, `|F| ≤ 1`, and 1-peel `[x₁, u₁]` failed. -/
private lemma biu_k4_m8_case2b_T2_both [Nonempty α]
    {G : SimpleGraph α} {S I F : Finset α}
    (hdisj : Disjoint S I) (hcov : S ∪ I = Finset.univ)
    (hSc : S.card = 8) (hIc : I.card = 8)
    (hdegI : open scoped Classical in ∀ u ∈ I, 4 ≤ (S.filter (G.Adj u)).card)
    (hHall : open scoped Classical in ∀ X ⊆ S, 2 ≤ X.card → X.card < 8 →
      X.card + 1 ≤ (I.filter (fun u => ∃ x ∈ X, G.Adj x u)).card)
    {x₁ y₁ y₂ u₁ u₂ : α} (hx₁S : x₁ ∈ S) (hy₁' : y₁ ∈ S \ {x₁}) (hy₂' : y₂ ∈ S \ {x₁}) (hy12 : y₁ ≠ y₂)
    (hu₁I : u₁ ∈ I) (hu₂I : u₂ ∈ I) (hu12 : u₁ ≠ u₂)
    (hx₁u₁ : G.Adj x₁ u₁) (hx₁u₂ : G.Adj x₁ u₂)
    (hx₁_eq : open scoped Classical in I.filter (G.Adj x₁) = {u₁, u₂})
    (hy₁_d3 : open scoped Classical in (I.filter (G.Adj y₁)).card = 3)
    (hy₂_d3 : open scoped Classical in (I.filter (G.Adj y₂)).card = 3)
    (hy₁u₂ : G.Adj y₁ u₂) (hy₂u₂ : G.Adj y₂ u₂)
    (hF_def : open scoped Classical in F = (S \ {x₁}).filter (fun y => (I.filter (G.Adj y)).card = 4))
    (hS'_ge4_ne : open scoped Classical in ∀ y ∈ S \ {x₁}, y ≠ y₁ → y ≠ y₂ → 4 ≤ (I.filter (G.Adj y)).card)
    (hF_le1 : F.card ≤ 1)
    (hu1_fail : open scoped Classical in
      (G.Adj y₁ u₁ ∧ G.Adj y₂ u₁) ∨ 1 ≤ (F.filter (fun y => G.Adj y u₁)).card) :
    HasHamiltonianPath G := by
  classical
  have hF_sub : F ⊆ S \ {x₁} := hF_def ▸ Finset.filter_subset _ _
  have hF_deg4 : ∀ y ∈ F, (I.filter (G.Adj y)).card = 4 := fun y hy => by rw [hF_def] at hy; exact (Finset.mem_filter.mp hy).2
  have hnotFT_ge5 : ∀ y ∈ S \ {x₁}, y ≠ y₁ → y ≠ y₂ → y ∉ F → 5 ≤ (I.filter (G.Adj y)).card := fun y hy h1 h2 hn => by
    have h4 := hS'_ge4_ne y hy h1 h2; by_contra hlt; exact hn (hF_def ▸ Finset.mem_filter.mpr ⟨hy, by omega⟩)
  have hy₁S := (Finset.mem_sdiff.mp hy₁').1; have hy₂S := (Finset.mem_sdiff.mp hy₂').1
  have hx1y1 : x₁ ≠ y₁ := fun h => (Finset.mem_sdiff.mp hy₁').2 (Finset.mem_singleton.mpr h.symm)
  have hx1y2 : x₁ ≠ y₂ := fun h => (Finset.mem_sdiff.mp hy₂').2 (Finset.mem_singleton.mpr h.symm)
  have hx₁_eq_comm : I.filter (G.Adj x₁) = {u₂, u₁} := by rw [hx₁_eq, Finset.pair_comm]
  have hS''_ge2_of_T : ∀ (x₂ u_a u_b : α), u_a ∈ I → u_b ∈ I → u_a ≠ u_b →
      (x₂ = y₁ ∨ ¬(G.Adj y₁ u_a ∧ G.Adj y₁ u_b)) →
      (x₂ = y₂ ∨ ¬(G.Adj y₂ u_a ∧ G.Adj y₂ u_b)) →
      ∀ y ∈ S \ {x₁, x₂}, 2 ≤ ((I \ {u_a, u_b}).filter (G.Adj y)).card := by
    intro x₂ u_a u_b hua hub huab h1 h2 y hy
    have hy' : y ∈ S \ {x₁} := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy).1,
      fun h => (Finset.mem_sdiff.mp hy).2 (by simp [Finset.mem_singleton.mp h])⟩
    have hdrop := biu_card_filter_sdiff_pair (G := G) I hua hub huab y
    by_cases h_y1 : y = y₁
    · rw [h_y1] at hdrop ⊢
      rcases h1 with rfl | hna
      · exact ((Finset.mem_sdiff.mp hy).2 (by simp [h_y1])).elim
      · rw [hy₁_d3] at hdrop; split_ifs at hdrop with ha hb; exact (hna ⟨ha, hb⟩).elim; omega; omega; omega
    · by_cases h_y2 : y = y₂
      · rw [h_y2] at hdrop ⊢
        rcases h2 with rfl | hna
        · exact ((Finset.mem_sdiff.mp hy).2 (by simp [h_y2])).elim
        · rw [hy₂_d3] at hdrop; split_ifs at hdrop with ha hb; exact (hna ⟨ha, hb⟩).elim; omega; omega; omega
      · have h4 := hS'_ge4_ne y hy' h_y1 h_y2; split_ifs at hdrop <;> omega
  by_cases heqN : I.filter (G.Adj y₁) = I.filter (G.Adj y₂)
  · -- `N_I(y₁) = N_I(y₂) = {u₂, u_a, u_b}`: `u₁ ∉ {u_a, u_b}`, 3-peel `[x₁, u₂, y₁, u_a, y₂, u_b]`!
    have hu2_in : u₂ ∈ I.filter (G.Adj y₁) := Finset.mem_filter.mpr ⟨hu₂I, hy₁u₂⟩
    obtain ⟨u_a, hua_er, u_b, hub_er, huab⟩ := Finset.one_lt_card.mp (by
      rw [Finset.card_erase_of_mem hu2_in, hy₁_d3]; omega : 1 < ((I.filter (G.Adj y₁)).erase u₂).card)
    have huaI := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hua_er)).1
    have hubI := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hub_er)).1
    have hy₁ua := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hua_er)).2
    have hy₁ub := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hub_er)).2
    have hy₂ua : G.Adj y₂ u_a := (Finset.mem_filter.mp (heqN ▸ Finset.mem_of_mem_erase hua_er)).2
    have hy₂ub : G.Adj y₂ u_b := (Finset.mem_filter.mp (heqN ▸ Finset.mem_of_mem_erase hub_er)).2
    have hu2a : u₂ ≠ u_a := (Finset.ne_of_mem_erase hua_er).symm
    have hu2b : u₂ ≠ u_b := (Finset.ne_of_mem_erase hub_er).symm
    have hy₁_eq : I.filter (G.Adj y₁) = {u₂, u_a, u_b} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl; exact hu2_in; exact Finset.mem_of_mem_erase hua_er; exact Finset.mem_of_mem_erase hub_er
      · rw [Finset.card_insert_of_notMem (by simp [hu2a, hu2b]), Finset.card_pair huab, hy₁_d3]
    have hnu1_y1 : ¬G.Adj y₁ u₁ := by
      intro hy1u1
      have hX3c : ({x₁, y₁, y₂} : Finset α).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hx1y1, hx1y2]), Finset.card_pair hy12]
      have hH3 := hHall {x₁, y₁, y₂} (by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption)
        (by omega) (by omega)
      have hsub : I.filter (fun u => ∃ x ∈ ({x₁, y₁, y₂} : Finset α), G.Adj x u) ⊆ {u₂, u_a, u_b} := by
        intro u hu; have huI := (Finset.mem_filter.mp hu).1
        obtain ⟨x, hx, hxu⟩ := (Finset.mem_filter.mp hu).2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · have hm : u ∈ ({u₁, u₂} : Finset α) := hx₁_eq ▸ Finset.mem_filter.mpr ⟨huI, hxu⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl
          · exact hy₁_eq ▸ Finset.mem_filter.mpr ⟨hu₁I, hy1u1⟩
          · exact Finset.mem_insert_self _ _
        · exact hy₁_eq ▸ Finset.mem_filter.mpr ⟨huI, hxu⟩
        · exact hy₁_eq ▸ (heqN ▸ Finset.mem_filter.mpr ⟨huI, hxu⟩)
      have hle3 : ({u₂, u_a, u_b} : Finset α).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
      have := (Finset.card_le_card hsub).trans hle3; omega
    have hnu1_y2 : ¬G.Adj y₂ u₁ := fun h => hnu1_y1 (Finset.mem_filter.mp (heqN.symm ▸ Finset.mem_filter.mpr ⟨hu₁I, h⟩)).2
    have hI''' := biu_k4_m8_deg_sdiff3_I_both (G := G) hdegI
      (x₁ := x₁) (x₂ := y₁) (x₃ := y₂) (u₁ := u₂) (u₂ := u_a) (u₃ := u_b) (u_bad := u₁)
      ⟨y₁, by simp, hnu1_y1⟩
      (fun u hu hne => by
        have huI := (Finset.mem_sdiff.mp hu).1; have huN := (Finset.mem_sdiff.mp hu).2
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
        · have hm : u ∈ ({u₁, u₂} : Finset α) := hx₁_eq ▸ Finset.mem_filter.mpr ⟨huI, h⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl | rfl; exact hne rfl; exact huN (by simp)
        · exact huN (hy₁_eq ▸ Finset.mem_filter.mpr ⟨huI, h⟩)
        · exact huN (hy₁_eq ▸ (heqN ▸ Finset.mem_filter.mpr ⟨huI, h⟩)))
    refine biu_k4_m8_peel3_ok hdisj hcov hSc hIc hdegI hx₁S hy₁S hy₂S hx1y1 hx1y2 hy12
      hu₂I huaI hubI hu2a hu2b huab hx₁u₂ hy₁u₂ hy₁ua hy₂ua hy₂ub hI'''.1 hI'''.2 ?_
    intro y hy
    have hy' : y ∈ S \ {x₁} := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy).1,
      fun h => (Finset.mem_sdiff.mp hy).2 (by simp [Finset.mem_singleton.mp h])⟩
    have hney1 : y ≠ y₁ := fun h => (Finset.mem_sdiff.mp hy).2 (by simp [h])
    have hney2 : y ≠ y₂ := fun h => (Finset.mem_sdiff.mp hy).2 (by simp [h])
    by_cases hyF : y ∈ F
    · -- `F = {y}`! By `hu1_fail` (since `y₁ ≁ u₁`), `y ~ u₁`! Hence `¬(y ~ u₂ ∧ y ~ u_a ∧ y ~ u_b)` by `hHall`!
      have hyu1 : G.Adj y u₁ := by
        rcases hu1_fail with ⟨h1, _⟩ | hF1
        · exact (hnu1_y1 h1).elim
        · obtain ⟨z, hz⟩ := Finset.card_pos.mp hF1
          have hFeq : F = {y} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hyF, fun w hw => by
            by_contra hne
            have h2 := Finset.card_le_card (show ({y, w} : Finset α) ⊆ F by
              intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl <;> assumption)
            rw [Finset.card_pair (Ne.symm hne)] at h2; omega⟩
          have hzy : z = y := Finset.mem_singleton.mp (hFeq ▸ (Finset.mem_filter.mp hz).1)
          exact hzy ▸ (Finset.mem_filter.mp hz).2
      have hnot3 : ¬(G.Adj y u₂ ∧ G.Adj y u_a ∧ G.Adj y u_b) := by
        rintro ⟨hy2, hya, hyb⟩
        have hX4c : ({x₁, y₁, y₂, y} : Finset α).card = 4 := by
          have hyS := (Finset.mem_sdiff.mp hy').1
          have hx1y : x₁ ≠ y := fun h => (Finset.mem_sdiff.mp hy').2 (Finset.mem_singleton.mpr h.symm)
          rw [Finset.card_insert_of_notMem (by simp [hx1y1, hx1y2, hx1y]),
              Finset.card_insert_of_notMem (by simp [hy12, hney1.symm]), Finset.card_pair hney2.symm]
        have hH4 := hHall {x₁, y₁, y₂, y} (by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl; exact hx₁S; exact hy₁S; exact hy₂S; exact (Finset.mem_sdiff.mp hy').1)
          (by omega) (by omega)
        have hu1_not : u₁ ∉ ({u₂, u_a, u_b} : Finset α) := fun h => hnu1_y1 (Finset.mem_filter.mp (hy₁_eq.symm ▸ h)).2
        have hy_eq : I.filter (G.Adj y) = insert u₁ {u₂, u_a, u_b} := by
          refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
          · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl | rfl
            · exact Finset.mem_filter.mpr ⟨hu₁I, hyu1⟩
            · exact Finset.mem_filter.mpr ⟨hu₂I, hy2⟩
            · exact Finset.mem_filter.mpr ⟨huaI, hya⟩
            · exact Finset.mem_filter.mpr ⟨hubI, hyb⟩
          · rw [Finset.card_insert_of_notMem hu1_not, Finset.card_insert_of_notMem (by simp [hu2a, hu2b]),
                Finset.card_pair huab, hF_deg4 y hyF]
        have hsub : I.filter (fun u => ∃ x ∈ ({x₁, y₁, y₂, y} : Finset α), G.Adj x u) ⊆ insert u₁ {u₂, u_a, u_b} := by
          intro u hu; have huI := (Finset.mem_filter.mp hu).1
          obtain ⟨x, hx, hxu⟩ := (Finset.mem_filter.mp hu).2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · have hm : u ∈ ({u₁, u₂} : Finset α) := hx₁_eq ▸ Finset.mem_filter.mpr ⟨huI, hxu⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; rcases hm with rfl | rfl <;> simp
          · exact Finset.mem_insert_of_mem (hy₁_eq ▸ Finset.mem_filter.mpr ⟨huI, hxu⟩)
          · exact Finset.mem_insert_of_mem (hy₁_eq ▸ (heqN ▸ Finset.mem_filter.mpr ⟨huI, hxu⟩))
          · exact hy_eq ▸ Finset.mem_filter.mpr ⟨huI, hxu⟩
        have hle4 : (insert u₁ ({u₂, u_a, u_b} : Finset α)).card ≤ 4 :=
          (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans
            (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)) 1)
        have := (Finset.card_le_card hsub).trans hle4; omega
      have hmiss3 : ¬G.Adj y u₂ ∨ ¬G.Adj y u_a ∨ ¬G.Adj y u_b := by
        by_contra h; push Not at h; exact hnot3 h
      rcases hmiss3 with hna | hna | hna
      · have hge := biu_card_filter_sdiff_ge (G := G) (I \ {u₂}) {u_a, u_b} y
        rw [Finset.card_pair huab, biu_card_filter_sdiff_eq_of_not_adj I {u₂} y
          (fun b hb h => hna (Finset.mem_singleton.mp hb ▸ h)), ← biu_sdiff_triple_eq1 I u₂ u_a u_b,
          hF_deg4 y hyF] at hge; omega
      · have htr : I \ {u₂, u_a, u_b} = (I \ {u_a}) \ {u₂, u_b} := by
          ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]; tauto
        have hge := biu_card_filter_sdiff_ge (G := G) (I \ {u_a}) {u₂, u_b} y
        rw [Finset.card_pair hu2b, biu_card_filter_sdiff_eq_of_not_adj I {u_a} y
          (fun b hb h => hna (Finset.mem_singleton.mp hb ▸ h)), ← htr, hF_deg4 y hyF] at hge; omega
      · have hge := biu_card_filter_sdiff_ge (G := G) (I \ {u_b}) {u₂, u_a} y
        rw [Finset.card_pair hu2a, biu_card_filter_sdiff_eq_of_not_adj I {u_b} y
          (fun b hb h => hna (Finset.mem_singleton.mp hb ▸ h)), ← biu_sdiff_triple_eq3 I u₂ u_a u_b,
          hF_deg4 y hyF] at hge; omega
    · have h5 := hnotFT_ge5 y hy' hney1 hney2 hyF
      have hge := biu_card_filter_sdiff_ge (G := G) I {u₂, u_a, u_b} y
      rw [Finset.card_insert_of_notMem (by simp [hu2a, hu2b]), Finset.card_pair huab] at hge; omega
  · -- `N_I(y₁) ≠ N_I(y₂)`: pick `u_a ∈ N_I(y₁) \ N_I(y₂)` and `u_b ∈ N_I(y₂) \ N_I(y₁)`!
    have hdiff1 : 0 < ((I.filter (G.Adj y₁)) \ (I.filter (G.Adj y₂))).card := by
      by_contra h0
      have hsub := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (by omega : ((I.filter (G.Adj y₁)) \ (I.filter (G.Adj y₂))).card = 0))
      exact heqN (Finset.eq_of_subset_of_card_le hsub (by omega))
    have hdiff2 : 0 < ((I.filter (G.Adj y₂)) \ (I.filter (G.Adj y₁))).card := by
      by_contra h0
      have hsub := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (by omega : ((I.filter (G.Adj y₂)) \ (I.filter (G.Adj y₁))).card = 0))
      exact heqN (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    obtain ⟨u_a, hua_d⟩ := Finset.card_pos.mp hdiff1
    obtain ⟨u_b, hub_d⟩ := Finset.card_pos.mp hdiff2
    have huaI := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hua_d).1).1
    have hy₁ua := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hua_d).1).2
    have hny₂ua : ¬G.Adj y₂ u_a := fun h => (Finset.mem_sdiff.mp hua_d).2 (Finset.mem_filter.mpr ⟨huaI, h⟩)
    have hubI := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hub_d).1).1
    have hy₂ub := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hub_d).1).2
    have hny₁ub : ¬G.Adj y₁ u_b := fun h => (Finset.mem_sdiff.mp hub_d).2 (Finset.mem_filter.mpr ⟨hubI, h⟩)
    have hu2a : u₂ ≠ u_a := fun h => hny₂ua (h ▸ hy₂u₂)
    have hu2b : u₂ ≠ u_b := fun h => hny₁ub (h ▸ hy₁u₂)
    have huab : u_a ≠ u_b := fun h => hny₁ub (h ▸ hy₁ua)
    -- Helper: 2-peel `[x₁, u_p, x₂, w]` where `{u_p, u_q} = {u₁, u₂}` (covers both `w = u_q` and `w ≠ u_q`)
    have htry_peel2_y1_ua : (∀ z ∈ F, ¬(G.Adj z u₂ ∧ G.Adj z u_a)) → HasHamiltonianPath G := by
      intro hnoF
      by_cases hua1 : u_a = u₁
      · rw [hua1] at hy₁ua hny₂ua hnoF
        refine biu_k4_m8_case2b_peel2_ub hdisj hcov hSc hIc hdegI hx₁S hy₁S hx1y1 hu₂I hu₁I hu12.symm
          hx₁_eq_comm (by omega) hx₁u₂ hy₁u₂ hy₁ua
          (hS''_ge2_of_T y₁ u₂ u₁ hu₂I hu₁I hu12.symm (Or.inl rfl) (Or.inr (fun h => hny₂ua h.2))) ?_
        have hsub : (S \ {x₁, y₁}).filter (fun y => ((I \ {u₂, u₁}).filter (G.Adj y)).card ≤ 2) ⊆ {y₂} := by
          intro y hy; rw [Finset.mem_singleton]; by_contra hney2
          have hy'' := (Finset.mem_filter.mp hy).1; have hle2 := (Finset.mem_filter.mp hy).2
          have hy' : y ∈ S \ {x₁} := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy'').1,
            fun h => (Finset.mem_sdiff.mp hy'').2 (by simp [Finset.mem_singleton.mp h])⟩
          have hney1 : y ≠ y₁ := fun h => (Finset.mem_sdiff.mp hy'').2 (by simp [h])
          have hdrop := biu_card_filter_sdiff_pair (G := G) I hu₂I hu₁I hu12.symm y
          have hyF : y ∈ F := by by_contra hn; have := hnotFT_ge5 y hy' hney1 hney2 hn; split_ifs at hdrop <;> omega
          rw [hF_deg4 y hyF] at hdrop
          exact hnoF y hyF (by split_ifs at hdrop with h1 h2; exact ⟨h1, h2⟩; omega; omega; omega)
        exact (Finset.card_le_card hsub).trans (by simp)
      · refine biu_k4_m8_case2b_peel2_w hdisj hcov hSc hIc hdegI hx₁S hy₁S hx1y1 hu₂I hu₁I huaI
          hu12.symm hu2a (Ne.symm hua1) hx₁_eq_comm (Or.inl hy₁_d3) hx₁u₂ hy₁u₂ hy₁ua
          (hS''_ge2_of_T y₁ u₂ u_a hu₂I huaI hu2a (Or.inl rfl) (Or.inr (fun h => hny₂ua h.2))) ?_
        have hsub : (S \ {x₁, y₁}).filter (fun y => ((I \ {u₂, u_a}).filter (G.Adj y)).card ≤ 2) ⊆ {y₂} := by
          intro y hy; rw [Finset.mem_singleton]; by_contra hney2
          have hy'' := (Finset.mem_filter.mp hy).1; have hle2 := (Finset.mem_filter.mp hy).2
          have hy' : y ∈ S \ {x₁} := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy'').1,
            fun h => (Finset.mem_sdiff.mp hy'').2 (by simp [Finset.mem_singleton.mp h])⟩
          have hney1 : y ≠ y₁ := fun h => (Finset.mem_sdiff.mp hy'').2 (by simp [h])
          have hdrop := biu_card_filter_sdiff_pair (G := G) I hu₂I huaI hu2a y
          have hyF : y ∈ F := by by_contra hn; have := hnotFT_ge5 y hy' hney1 hney2 hn; split_ifs at hdrop <;> omega
          rw [hF_deg4 y hyF] at hdrop
          exact hnoF y hyF (by split_ifs at hdrop with h1 h2; exact ⟨h1, h2⟩; omega; omega; omega)
        exact (Finset.card_le_card hsub).trans (by simp)
    have htry_peel2_y2_ub : (∀ z ∈ F, ¬(G.Adj z u₂ ∧ G.Adj z u_b)) → HasHamiltonianPath G := by
      intro hnoF
      by_cases hub1 : u_b = u₁
      · rw [hub1] at hy₂ub hny₁ub hnoF
        refine biu_k4_m8_case2b_peel2_ub hdisj hcov hSc hIc hdegI hx₁S hy₂S hx1y2 hu₂I hu₁I hu12.symm
          hx₁_eq_comm (by omega) hx₁u₂ hy₂u₂ hy₂ub
          (hS''_ge2_of_T y₂ u₂ u₁ hu₂I hu₁I hu12.symm (Or.inr (fun h => hny₁ub h.2)) (Or.inl rfl)) ?_
        have hsub : (S \ {x₁, y₂}).filter (fun y => ((I \ {u₂, u₁}).filter (G.Adj y)).card ≤ 2) ⊆ {y₁} := by
          intro y hy; rw [Finset.mem_singleton]; by_contra hney1
          have hy'' := (Finset.mem_filter.mp hy).1; have hle2 := (Finset.mem_filter.mp hy).2
          have hy' : y ∈ S \ {x₁} := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy'').1,
            fun h => (Finset.mem_sdiff.mp hy'').2 (by simp [Finset.mem_singleton.mp h])⟩
          have hney2 : y ≠ y₂ := fun h => (Finset.mem_sdiff.mp hy'').2 (by simp [h])
          have hdrop := biu_card_filter_sdiff_pair (G := G) I hu₂I hu₁I hu12.symm y
          have hyF : y ∈ F := by by_contra hn; have := hnotFT_ge5 y hy' hney1 hney2 hn; split_ifs at hdrop <;> omega
          rw [hF_deg4 y hyF] at hdrop
          exact hnoF y hyF (by split_ifs at hdrop with h1 h2; exact ⟨h1, h2⟩; omega; omega; omega)
        exact (Finset.card_le_card hsub).trans (by simp)
      · refine biu_k4_m8_case2b_peel2_w hdisj hcov hSc hIc hdegI hx₁S hy₂S hx1y2 hu₂I hu₁I hubI
          hu12.symm hu2b (Ne.symm hub1) hx₁_eq_comm (Or.inl hy₂_d3) hx₁u₂ hy₂u₂ hy₂ub
          (hS''_ge2_of_T y₂ u₂ u_b hu₂I hubI hu2b (Or.inr (fun h => hny₁ub h.2)) (Or.inl rfl)) ?_
        have hsub : (S \ {x₁, y₂}).filter (fun y => ((I \ {u₂, u_b}).filter (G.Adj y)).card ≤ 2) ⊆ {y₁} := by
          intro y hy; rw [Finset.mem_singleton]; by_contra hney1
          have hy'' := (Finset.mem_filter.mp hy).1; have hle2 := (Finset.mem_filter.mp hy).2
          have hy' : y ∈ S \ {x₁} := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy'').1,
            fun h => (Finset.mem_sdiff.mp hy'').2 (by simp [Finset.mem_singleton.mp h])⟩
          have hney2 : y ≠ y₂ := fun h => (Finset.mem_sdiff.mp hy'').2 (by simp [h])
          have hdrop := biu_card_filter_sdiff_pair (G := G) I hu₂I hubI hu2b y
          have hyF : y ∈ F := by by_contra hn; have := hnotFT_ge5 y hy' hney1 hney2 hn; split_ifs at hdrop <;> omega
          rw [hF_deg4 y hyF] at hdrop
          exact hnoF y hyF (by split_ifs at hdrop with h1 h2; exact ⟨h1, h2⟩; omega; omega; omega)
        exact (Finset.card_le_card hsub).trans (by simp)
    by_cases h1 : ∀ z ∈ F, ¬(G.Adj z u₂ ∧ G.Adj z u_a)
    · exact htry_peel2_y1_ua h1
    by_cases h2 : ∀ z ∈ F, ¬(G.Adj z u₂ ∧ G.Adj z u_b)
    · exact htry_peel2_y2_ub h2
    -- Both failed ⇒ unique `z ∈ F` (`F = {z}`) with `z ~ u₂, u_a, u_b`!
    push Not at h1 h2
    obtain ⟨z, hzF, hzu2, hzua⟩ := h1
    obtain ⟨z', hz'F, _, hz'ub⟩ := h2
    have hFeq : F = {z} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hzF, fun w hw => by
      by_contra hne
      have hle := Finset.card_le_card (show ({z, w} : Finset α) ⊆ F by
        intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl <;> assumption)
      rw [Finset.card_pair (Ne.symm hne)] at hle; omega⟩
    have hzz' : z' = z := Finset.mem_singleton.mp (hFeq ▸ hz'F)
    have hzub : G.Adj z u_b := hzz' ▸ hz'ub
    have hz' := hF_sub hzF; have hzS := (Finset.mem_sdiff.mp hz').1
    have hx1z : x₁ ≠ z := fun h => (Finset.mem_sdiff.mp hz').2 (Finset.mem_singleton.mpr h.symm)
    have hy1z : y₁ ≠ z := fun h => by have := hF_deg4 z hzF; rw [← h, hy₁_d3] at this; omega
    have hy2z : y₂ ≠ z := fun h => by have := hF_deg4 z hzF; rw [← h, hy₂_d3] at this; omega
    have hX4c : ({x₁, y₁, y₂, z} : Finset α).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hx1y1, hx1y2, hx1z]),
          Finset.card_insert_of_notMem (by simp [hy12, hy1z]), Finset.card_pair hy2z]
    have hH4 := hHall {x₁, y₁, y₂, z} (by
      intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> assumption) (by omega) (by omega)
    -- Subcase A: `u₁ = u_a` (or `u₁ = u_b`), solved via `[x₁, u₁, y_i, v_i]` + `hHall`!
    have hcase_eq_u1 : ∀ (ya yb uc : α),
        (ya = y₁ ∧ yb = y₂ ∧ uc = u_b ∨ ya = y₂ ∧ yb = y₁ ∧ uc = u_a) →
        G.Adj ya u₁ → ¬G.Adj yb u₁ → G.Adj z u₁ → G.Adj z uc → G.Adj yb uc → ¬G.Adj ya uc →
        HasHamiltonianPath G := by
      intro ya yb uc hsym hyau1 hnybu1 hzu1 hzuc hybuc hnyauc
      have hyaS : ya ∈ S := by rcases hsym with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> assumption
      have hya_d3 : (I.filter (G.Adj ya)).card = 3 := by rcases hsym with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> assumption
      have hyb_d3 : (I.filter (G.Adj yb)).card = 3 := by rcases hsym with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> assumption
      have hyau2 : G.Adj ya u₂ := by rcases hsym with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> assumption
      have hybu2 : G.Adj yb u₂ := by rcases hsym with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> assumption
      have hx1ya : x₁ ≠ ya := by rcases hsym with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> assumption
      have hucI : uc ∈ I := by rcases hsym with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> assumption
      have hu1c : u₁ ≠ uc := fun h => hnyauc (h ▸ hyau1)
      have hu2c : u₂ ≠ uc := fun h => hnyauc (h ▸ hyau2)
      have h12_sub_ya : ({u₁, u₂} : Finset α) ⊆ I.filter (G.Adj ya) := by
        intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl; exact Finset.mem_filter.mpr ⟨hu₁I, hyau1⟩; exact Finset.mem_filter.mpr ⟨hu₂I, hyau2⟩
      obtain ⟨v₁, hv₁_eq⟩ := Finset.card_eq_one.mp (by
        rw [Finset.card_sdiff_of_subset h12_sub_ya, hya_d3, Finset.card_pair hu12] :
          ((I.filter (G.Adj ya)) \ {u₁, u₂}).card = 1)
      have hv₁_mem := hv₁_eq.symm ▸ Finset.mem_singleton_self v₁
      have hv₁I := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv₁_mem).1).1
      have hyav1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv₁_mem).1).2
      have hu1v1 : u₁ ≠ v₁ := fun h => (Finset.mem_sdiff.mp hv₁_mem).2 (by simp [h])
      have hu2v1 : u₂ ≠ v₁ := fun h => (Finset.mem_sdiff.mp hv₁_mem).2 (by simp [h])
      have hcv1 : uc ≠ v₁ := fun h => hnyauc (h ▸ hyav1)
      have hnot_both_v1 : ¬(G.Adj yb v₁ ∧ G.Adj z v₁) := by
        rintro ⟨hybv1, hzv1⟩
        have hya_eq : I.filter (G.Adj ya) = {u₁, u₂, v₁} := by
          refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
          · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl
            · exact Finset.mem_filter.mpr ⟨hu₁I, hyau1⟩
            · exact Finset.mem_filter.mpr ⟨hu₂I, hyau2⟩
            · exact Finset.mem_filter.mpr ⟨hv₁I, hyav1⟩
          · rw [Finset.card_insert_of_notMem (by simp [hu12, hu1v1]), Finset.card_pair hu2v1, hya_d3]
        have hyb_eq : I.filter (G.Adj yb) = {u₂, uc, v₁} := by
          refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
          · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl
            · exact Finset.mem_filter.mpr ⟨hu₂I, hybu2⟩
            · exact Finset.mem_filter.mpr ⟨hucI, hybuc⟩
            · exact Finset.mem_filter.mpr ⟨hv₁I, hybv1⟩
          · rw [Finset.card_insert_of_notMem (by simp [hu2c, hu2v1]), Finset.card_pair hcv1, hyb_d3]
        have hz_eq : I.filter (G.Adj z) = {u₁, u₂, uc, v₁} := by
          refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
          · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl | rfl
            · exact Finset.mem_filter.mpr ⟨hu₁I, hzu1⟩
            · exact Finset.mem_filter.mpr ⟨hu₂I, hzu2⟩
            · exact Finset.mem_filter.mpr ⟨hucI, hzuc⟩
            · exact Finset.mem_filter.mpr ⟨hv₁I, hzv1⟩
          · rw [Finset.card_insert_of_notMem (by simp [hu12, hu1c, hu1v1]),
                Finset.card_insert_of_notMem (by simp [hu2c, hu2v1]), Finset.card_pair hcv1, hF_deg4 z hzF]
        have hNsub : I.filter (fun u => ∃ x ∈ ({x₁, y₁, y₂, z} : Finset α), G.Adj x u) ⊆ {u₁, u₂, uc, v₁} := by
          intro u hu; have huI := (Finset.mem_filter.mp hu).1
          obtain ⟨x, hx, hxu⟩ := (Finset.mem_filter.mp hu).2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · have hm : u ∈ ({u₁, u₂} : Finset α) := hx₁_eq ▸ Finset.mem_filter.mpr ⟨huI, hxu⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; rcases hm with rfl | rfl <;> simp
          · rcases hsym with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
            · have hm : u ∈ ({u₁, u₂, v₁} : Finset α) := hya_eq ▸ Finset.mem_filter.mpr ⟨huI, hxu⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; rcases hm with rfl | rfl | rfl <;> simp
            · have hm : u ∈ ({u₂, uc, v₁} : Finset α) := hyb_eq ▸ Finset.mem_filter.mpr ⟨huI, hxu⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; rcases hm with rfl | rfl | rfl <;> simp
          · rcases hsym with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
            · have hm : u ∈ ({u₂, uc, v₁} : Finset α) := hyb_eq ▸ Finset.mem_filter.mpr ⟨huI, hxu⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; rcases hm with rfl | rfl | rfl <;> simp
            · have hm : u ∈ ({u₁, u₂, v₁} : Finset α) := hya_eq ▸ Finset.mem_filter.mpr ⟨huI, hxu⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; rcases hm with rfl | rfl | rfl <;> simp
          · exact hz_eq ▸ Finset.mem_filter.mpr ⟨huI, hxu⟩
        have hle4 : ({u₁, u₂, uc, v₁} : Finset α).card ≤ 4 :=
          (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans
            (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)) 1)
        have := (Finset.card_le_card hNsub).trans hle4; omega
      refine biu_k4_m8_case2b_peel2_w hdisj hcov hSc hIc hdegI hx₁S hyaS hx1ya hu₁I hu₂I hv₁I
        hu12 hu1v1 hu2v1 hx₁_eq (Or.inl hya_d3) hx₁u₁ hyau1 hyav1
        (hS''_ge2_of_T ya u₁ v₁ hu₁I hv₁I hu1v1
          (by rcases hsym with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩; exact Or.inl rfl; exact Or.inr (fun h => hnybu1 h.1))
          (by rcases hsym with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩; exact Or.inr (fun h => hnybu1 h.1); exact Or.inl rfl)) ?_
      have hbad_le1 : ((S \ {x₁, ya}).filter (fun y => ((I \ {u₁, v₁}).filter (G.Adj y)).card ≤ 2)).card ≤ 1 := by
        rcases not_and_or.mp hnot_both_v1 with hnybv1 | hnzv1
        · have hsub : (S \ {x₁, ya}).filter (fun y => ((I \ {u₁, v₁}).filter (G.Adj y)).card ≤ 2) ⊆ {z} := by
            intro y hy; rw [Finset.mem_singleton]; by_contra hnez
            have hy'' := (Finset.mem_filter.mp hy).1; have hle2 := (Finset.mem_filter.mp hy).2
            have hy' : y ∈ S \ {x₁} := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy'').1,
              fun h => (Finset.mem_sdiff.mp hy'').2 (by simp [Finset.mem_singleton.mp h])⟩
            have hneya : y ≠ ya := fun h => (Finset.mem_sdiff.mp hy'').2 (by simp [h])
            have hdrop := biu_card_filter_sdiff_pair (G := G) I hu₁I hv₁I hu1v1 y
            by_cases hyb : y = yb
            · rw [hyb] at hle2 hdrop; simp only [hyb_d3, hnybu1, hnybv1, ↓reduceIte] at hdrop; omega
            · have hy_notF : y ∉ F := fun h => hnez (Finset.mem_singleton.mp (hFeq ▸ h))
              have h5 : 5 ≤ (I.filter (G.Adj y)).card := by
                rcases hsym with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
                · exact hnotFT_ge5 y hy' hneya hyb hy_notF
                · exact hnotFT_ge5 y hy' hyb hneya hy_notF
              split_ifs at hdrop <;> omega
          exact (Finset.card_le_card hsub).trans (by simp)
        · have hsub : (S \ {x₁, ya}).filter (fun y => ((I \ {u₁, v₁}).filter (G.Adj y)).card ≤ 2) ⊆ {yb} := by
            intro y hy; rw [Finset.mem_singleton]; by_contra hneyb
            have hy'' := (Finset.mem_filter.mp hy).1; have hle2 := (Finset.mem_filter.mp hy).2
            have hy' : y ∈ S \ {x₁} := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy'').1,
              fun h => (Finset.mem_sdiff.mp hy'').2 (by simp [Finset.mem_singleton.mp h])⟩
            have hneya : y ≠ ya := fun h => (Finset.mem_sdiff.mp hy'').2 (by simp [h])
            have hdrop := biu_card_filter_sdiff_pair (G := G) I hu₁I hv₁I hu1v1 y
            by_cases hyz : y = z
            · rw [hyz] at hle2 hdrop; simp only [hF_deg4 z hzF, hzu1, hnzv1, ↓reduceIte] at hdrop; omega
            · have hy_notF : y ∉ F := fun h => hyz (Finset.mem_singleton.mp (hFeq ▸ h))
              have h5 : 5 ≤ (I.filter (G.Adj y)).card := by
                rcases hsym with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
                · exact hnotFT_ge5 y hy' hneya hneyb hy_notF
                · exact hnotFT_ge5 y hy' hneyb hneya hy_notF
              split_ifs at hdrop <;> omega
          exact (Finset.card_le_card hsub).trans (by simp)
      exact hbad_le1
    by_cases hu1a : u₁ = u_a
    · subst hu1a; exact hcase_eq_u1 y₁ y₂ u_b (Or.inl ⟨rfl, rfl, rfl⟩) hy₁ua hny₂ua hzua hzub hy₂ub hny₁ub
    by_cases hu1b : u₁ = u_b
    · subst hu1b; exact hcase_eq_u1 y₂ y₁ u_a (Or.inr ⟨rfl, rfl, rfl⟩) hy₂ub hny₁ub hzub hzua hy₁ua hny₂ua
    -- Subcase B: `u₁ ∉ {u_a, u_b}`!
    by_cases hzu1 : G.Adj z u₁
    · -- `N_I(z) = {u₁, u₂, u_a, u_b}`!
      have hz_eq : I.filter (G.Adj z) = {u₁, u₂, u_a, u_b} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hu₁I, hzu1⟩
          · exact Finset.mem_filter.mpr ⟨hu₂I, hzu2⟩
          · exact Finset.mem_filter.mpr ⟨huaI, hzua⟩
          · exact Finset.mem_filter.mpr ⟨hubI, hzub⟩
        · rw [Finset.card_insert_of_notMem (by simp [hu12, hu1a, hu1b]),
              Finset.card_insert_of_notMem (by simp [hu2a, hu2b]), Finset.card_pair huab, hF_deg4 z hzF]
      by_cases hy1u1 : G.Adj y₁ u₁
      · by_cases hy2u1 : G.Adj y₂ u₁
        · -- `y₁, y₂ ~ u₁` ⇒ `N_I({x₁, y₁, y₂, z}) = {u₁, u₂, u_a, u_b}` (`card = 4 < 5`), contradicts `hHall`!
          have hy1_eq : I.filter (G.Adj y₁) = {u₁, u₂, u_a} := by
            refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
            · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl | rfl
              · exact Finset.mem_filter.mpr ⟨hu₁I, hy1u1⟩
              · exact Finset.mem_filter.mpr ⟨hu₂I, hy₁u₂⟩
              · exact Finset.mem_filter.mpr ⟨huaI, hy₁ua⟩
            · rw [Finset.card_insert_of_notMem (by simp [hu12, hu1a]), Finset.card_pair hu2a, hy₁_d3]
          have hy2_eq : I.filter (G.Adj y₂) = {u₁, u₂, u_b} := by
            refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
            · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl | rfl
              · exact Finset.mem_filter.mpr ⟨hu₁I, hy2u1⟩
              · exact Finset.mem_filter.mpr ⟨hu₂I, hy₂u₂⟩
              · exact Finset.mem_filter.mpr ⟨hubI, hy₂ub⟩
            · rw [Finset.card_insert_of_notMem (by simp [hu12, hu1b]), Finset.card_pair hu2b, hy₂_d3]
          have hNsub : I.filter (fun u => ∃ x ∈ ({x₁, y₁, y₂, z} : Finset α), G.Adj x u) ⊆ {u₁, u₂, u_a, u_b} := by
            intro u hu; have huI := (Finset.mem_filter.mp hu).1
            obtain ⟨x, hx, hxu⟩ := (Finset.mem_filter.mp hu).2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl
            · have hm : u ∈ ({u₁, u₂} : Finset α) := hx₁_eq ▸ Finset.mem_filter.mpr ⟨huI, hxu⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; rcases hm with rfl | rfl <;> simp
            · have hm : u ∈ ({u₁, u₂, u_a} : Finset α) := hy1_eq ▸ Finset.mem_filter.mpr ⟨huI, hxu⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; rcases hm with rfl | rfl | rfl <;> simp
            · have hm : u ∈ ({u₁, u₂, u_b} : Finset α) := hy2_eq ▸ Finset.mem_filter.mpr ⟨huI, hxu⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; rcases hm with rfl | rfl | rfl <;> simp
            · exact hz_eq ▸ Finset.mem_filter.mpr ⟨huI, hxu⟩
          have hle4 : ({u₁, u₂, u_a, u_b} : Finset α).card ≤ 4 :=
            (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans
              (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)) 1)
          have := (Finset.card_le_card hNsub).trans hle4; omega
        · -- `y₁ ~ u₁ ∧ y₂ ≁ u₁`: 2-peel `[x₁, u₁, y₁, u_a]` (`S''_{≤ 2} = {z}`)!
          refine biu_k4_m8_case2b_peel2_w hdisj hcov hSc hIc hdegI hx₁S hy₁S hx1y1 hu₁I hu₂I huaI
            hu12 hu1a hu2a hx₁_eq (Or.inl hy₁_d3) hx₁u₁ hy1u1 hy₁ua
            (hS''_ge2_of_T y₁ u₁ u_a hu₁I huaI hu1a (Or.inl rfl) (Or.inr (fun h => hy2u1 h.1))) ?_
          have hsub : (S \ {x₁, y₁}).filter (fun y => ((I \ {u₁, u_a}).filter (G.Adj y)).card ≤ 2) ⊆ {z} := by
            intro y hy; rw [Finset.mem_singleton]; by_contra hnez
            have hy'' := (Finset.mem_filter.mp hy).1; have hle2 := (Finset.mem_filter.mp hy).2
            have hy' : y ∈ S \ {x₁} := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy'').1,
              fun h => (Finset.mem_sdiff.mp hy'').2 (by simp [Finset.mem_singleton.mp h])⟩
            have hney1 : y ≠ y₁ := fun h => (Finset.mem_sdiff.mp hy'').2 (by simp [h])
            have hdrop := biu_card_filter_sdiff_pair (G := G) I hu₁I huaI hu1a y
            by_cases hy2 : y = y₂
            · rw [hy2] at hle2 hdrop; simp only [hy₂_d3, hy2u1, hny₂ua, ↓reduceIte] at hdrop; omega
            · have hy_notF : y ∉ F := fun h => hnez (Finset.mem_singleton.mp (hFeq ▸ h))
              have h5 := hnotFT_ge5 y hy' hney1 hy2 hy_notF; split_ifs at hdrop <;> omega
          exact (Finset.card_le_card hsub).trans (by simp)
      · by_cases hy2u1 : G.Adj y₂ u₁
        · -- `y₁ ≁ u₁ ∧ y₂ ~ u₁`: 2-peel `[x₁, u₁, y₂, u_b]` (`S''_{≤ 2} = {z}`)!
          refine biu_k4_m8_case2b_peel2_w hdisj hcov hSc hIc hdegI hx₁S hy₂S hx1y2 hu₁I hu₂I hubI
            hu12 hu1b hu2b hx₁_eq (Or.inl hy₂_d3) hx₁u₁ hy2u1 hy₂ub
            (hS''_ge2_of_T y₂ u₁ u_b hu₁I hubI hu1b (Or.inr (fun h => hy1u1 h.1)) (Or.inl rfl)) ?_
          have hsub : (S \ {x₁, y₂}).filter (fun y => ((I \ {u₁, u_b}).filter (G.Adj y)).card ≤ 2) ⊆ {z} := by
            intro y hy; rw [Finset.mem_singleton]; by_contra hnez
            have hy'' := (Finset.mem_filter.mp hy).1; have hle2 := (Finset.mem_filter.mp hy).2
            have hy' : y ∈ S \ {x₁} := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy'').1,
              fun h => (Finset.mem_sdiff.mp hy'').2 (by simp [Finset.mem_singleton.mp h])⟩
            have hney2 : y ≠ y₂ := fun h => (Finset.mem_sdiff.mp hy'').2 (by simp [h])
            have hdrop := biu_card_filter_sdiff_pair (G := G) I hu₁I hubI hu1b y
            by_cases hy1 : y = y₁
            · rw [hy1] at hle2 hdrop; simp only [hy₁_d3, hy1u1, hny₁ub, ↓reduceIte] at hdrop; omega
            · have hy_notF : y ∉ F := fun h => hnez (Finset.mem_singleton.mp (hFeq ▸ h))
              have h5 := hnotFT_ge5 y hy' hy1 hney2 hy_notF; split_ifs at hdrop <;> omega
          exact (Finset.card_le_card hsub).trans (by simp)
        · -- `y₁ ≁ u₁ ∧ y₂ ≁ u₁`: 2-peel `[x₁, u₁, z, u_a]` (`S''_{≤ 2} = {y₁}`)!
          refine biu_k4_m8_case2b_peel2_w hdisj hcov hSc hIc hdegI hx₁S hzS hx1z hu₁I hu₂I huaI
            hu12 hu1a hu2a hx₁_eq (Or.inr ⟨hF_deg4 z hzF, hzu2⟩) hx₁u₁ hzu1 hzua
            (hS''_ge2_of_T z u₁ u_a hu₁I huaI hu1a (Or.inr (fun h => hy1u1 h.1)) (Or.inr (fun h => hy2u1 h.1))) ?_
          have hsub : (S \ {x₁, z}).filter (fun y => ((I \ {u₁, u_a}).filter (G.Adj y)).card ≤ 2) ⊆ {y₁} := by
            intro y hy; rw [Finset.mem_singleton]; by_contra hney1
            have hy'' := (Finset.mem_filter.mp hy).1; have hle2 := (Finset.mem_filter.mp hy).2
            have hy' : y ∈ S \ {x₁} := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy'').1,
              fun h => (Finset.mem_sdiff.mp hy'').2 (by simp [Finset.mem_singleton.mp h])⟩
            have hnez : y ≠ z := fun h => (Finset.mem_sdiff.mp hy'').2 (by simp [h])
            have hdrop := biu_card_filter_sdiff_pair (G := G) I hu₁I huaI hu1a y
            by_cases hy2 : y = y₂
            · rw [hy2] at hle2 hdrop; simp only [hy₂_d3, hy2u1, hny₂ua, ↓reduceIte] at hdrop; omega
            · have hy_notF : y ∉ F := fun h => hnez (Finset.mem_singleton.mp (hFeq ▸ h))
              have h5 := hnotFT_ge5 y hy' hney1 hy2 hy_notF; split_ifs at hdrop <;> omega
          exact (Finset.card_le_card hsub).trans (by simp)
    · -- `z ≁ u₁`: by `hu1_fail`, `y₁ ~ u₁ ∧ y₂ ~ u₁`; 2-peel `[x₁, u₁, y₁, u_a]` (`S''_{≤ 2} = {y₂}`)!
      have h12_u1 : G.Adj y₁ u₁ ∧ G.Adj y₂ u₁ := by
        rcases hu1_fail with h | hF1
        · exact h
        · obtain ⟨w, hw⟩ := Finset.card_pos.mp hF1
          have hwz : w = z := Finset.mem_singleton.mp (hFeq ▸ (Finset.mem_filter.mp hw).1)
          exact (hzu1 (hwz ▸ (Finset.mem_filter.mp hw).2)).elim
      refine biu_k4_m8_case2b_peel2_w hdisj hcov hSc hIc hdegI hx₁S hy₁S hx1y1 hu₁I hu₂I huaI
        hu12 hu1a hu2a hx₁_eq (Or.inl hy₁_d3) hx₁u₁ h12_u1.1 hy₁ua
        (hS''_ge2_of_T y₁ u₁ u_a hu₁I huaI hu1a (Or.inl rfl) (Or.inr (fun h => hny₂ua h.2))) ?_
      have hsub : (S \ {x₁, y₁}).filter (fun y => ((I \ {u₁, u_a}).filter (G.Adj y)).card ≤ 2) ⊆ {y₂} := by
        intro y hy; rw [Finset.mem_singleton]; by_contra hney2
        have hy'' := (Finset.mem_filter.mp hy).1; have hle2 := (Finset.mem_filter.mp hy).2
        have hy' : y ∈ S \ {x₁} := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy'').1,
          fun h => (Finset.mem_sdiff.mp hy'').2 (by simp [Finset.mem_singleton.mp h])⟩
        have hney1 : y ≠ y₁ := fun h => (Finset.mem_sdiff.mp hy'').2 (by simp [h])
        have hdrop := biu_card_filter_sdiff_pair (G := G) I hu₁I huaI hu1a y
        by_cases hyz : y = z
        · rw [hyz] at hle2 hdrop; simp only [hF_deg4 z hzF, hzu1, hzua, ↓reduceIte] at hdrop; omega
        · have hy_notF : y ∉ F := fun h => hyz (Finset.mem_singleton.mp (hFeq ▸ h))
          have h5 := hnotFT_ge5 y hy' hney1 hney2 hy_notF; split_ifs at hdrop <;> omega
      exact (Finset.card_le_card hsub).trans (by simp)

/-- Case 2B-T2 Subcase 2a: one of `y₁, y₂` (`ya`) hits BOTH `u₁, u₂`, so `yb` hits neither. -/
private lemma biu_k4_m8_case2b_T2_neither_one_both [Nonempty α]
    {G : SimpleGraph α} {S I F : Finset α}
    (hdisj : Disjoint S I) (hcov : S ∪ I = Finset.univ)
    (hSc : S.card = 8) (hIc : I.card = 8)
    (hdegI : open scoped Classical in ∀ u ∈ I, 4 ≤ (S.filter (G.Adj u)).card)
    {x₁ ya yb z u₁ u₂ : α} (hx₁S : x₁ ∈ S) (hyaS : ya ∈ S) (hzS : z ∈ S)
    (hx1ya : x₁ ≠ ya) (hx1z : x₁ ≠ z) (hyaz : ya ≠ z)
    (hFeq : F = {z})
    (hu₁I : u₁ ∈ I) (hu₂I : u₂ ∈ I) (hu12 : u₁ ≠ u₂)
    (hx₁u₁ : G.Adj x₁ u₁) (hzu1 : G.Adj z u₁) (hzu2 : G.Adj z u₂)
    (hx₁_eq : open scoped Classical in I.filter (G.Adj x₁) = {u₁, u₂})
    (hya_d3 : open scoped Classical in (I.filter (G.Adj ya)).card = 3)
    (hyb_d3 : open scoped Classical in (I.filter (G.Adj yb)).card = 3)
    (hyau1 : G.Adj ya u₁) (hyau2 : G.Adj ya u₂)
    (hnybu1 : ¬G.Adj yb u₁) (hnybu2 : ¬G.Adj yb u₂)
    (hz_d4 : open scoped Classical in (I.filter (G.Adj z)).card = 4)
    (hnotFT_ge5 : open scoped Classical in ∀ y ∈ S \ {x₁}, y ≠ ya → y ≠ yb → y ∉ F → 5 ≤ (I.filter (G.Adj y)).card)
    (hS'_ge4_ne : open scoped Classical in ∀ y ∈ S \ {x₁}, y ≠ ya → y ≠ yb → 4 ≤ (I.filter (G.Adj y)).card) :
    HasHamiltonianPath G := by
  classical
  have h12_sub_ya : ({u₁, u₂} : Finset α) ⊆ I.filter (G.Adj ya) := by
    intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl; exact Finset.mem_filter.mpr ⟨hu₁I, hyau1⟩; exact Finset.mem_filter.mpr ⟨hu₂I, hyau2⟩
  obtain ⟨u_a, hua_eq⟩ := Finset.card_eq_one.mp (by
    rw [Finset.card_sdiff_of_subset h12_sub_ya, hya_d3, Finset.card_pair hu12] :
      ((I.filter (G.Adj ya)) \ {u₁, u₂}).card = 1)
  have hua_mem := hua_eq.symm ▸ Finset.mem_singleton_self u_a
  have huaI := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hua_mem).1).1
  have hyaua := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hua_mem).1).2
  have hu1a : u₁ ≠ u_a := fun h => (Finset.mem_sdiff.mp hua_mem).2 (by simp [h])
  have hu2a : u₂ ≠ u_a := fun h => (Finset.mem_sdiff.mp hua_mem).2 (by simp [h])
  have hya_eq : I.filter (G.Adj ya) = {u₁, u₂, u_a} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hu₁I, hyau1⟩
      · exact Finset.mem_filter.mpr ⟨hu₂I, hyau2⟩
      · exact Finset.mem_filter.mpr ⟨huaI, hyaua⟩
    · rw [Finset.card_insert_of_notMem (by simp [hu12, hu1a]), Finset.card_pair hu2a, hya_d3]
  by_cases hzua : G.Adj z u_a
  · -- `N_I(z) = {u₁, u₂, u_a, w}` → 3-peel `[x₁, u₁, ya, u₂, z, w]`!
    have h3_sub_z : ({u₁, u₂, u_a} : Finset α) ⊆ I.filter (G.Adj z) := by
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hu₁I, hzu1⟩
      · exact Finset.mem_filter.mpr ⟨hu₂I, hzu2⟩
      · exact Finset.mem_filter.mpr ⟨huaI, hzua⟩
    have h3c : ({u₁, u₂, u_a} : Finset α).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hu12, hu1a]), Finset.card_pair hu2a]
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp (by
      rw [Finset.card_sdiff_of_subset h3_sub_z, hz_d4, h3c] :
        ((I.filter (G.Adj z)) \ {u₁, u₂, u_a}).card = 1)
    have hw_mem := hw_eq.symm ▸ Finset.mem_singleton_self w
    have hwI := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw_mem).1).1
    have hzw := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw_mem).1).2
    have hu1w : u₁ ≠ w := fun h => (Finset.mem_sdiff.mp hw_mem).2 (by simp [h])
    have hu2w : u₂ ≠ w := fun h => (Finset.mem_sdiff.mp hw_mem).2 (by simp [h])
    have hz_eq : I.filter (G.Adj z) = insert w {u₁, u₂, u_a} := by
      ext u; constructor
      · intro hu; by_cases h3 : u ∈ ({u₁, u₂, u_a} : Finset α)
        · exact Finset.mem_insert_of_mem h3
        · exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp (hw_eq ▸ Finset.mem_sdiff.mpr ⟨hu, h3⟩)))
      · intro hu; rcases Finset.mem_insert.mp hu with rfl | h3
        · exact (Finset.mem_sdiff.mp hw_mem).1
        · exact h3_sub_z h3
    have hI''' := biu_k4_m8_deg_sdiff3_I_both (G := G) hdegI
      (x₁ := x₁) (x₂ := ya) (x₃ := z) (u₁ := u₁) (u₂ := u₂) (u₃ := w) (u_bad := u_a)
      ⟨x₁, by simp, fun h => by
        have hm : u_a ∈ ({u₁, u₂} : Finset α) := hx₁_eq ▸ Finset.mem_filter.mpr ⟨huaI, h⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with h1 | h2; exact hu1a h1.symm; exact hu2a h2.symm⟩
      (fun u hu hne => by
        have huI := (Finset.mem_sdiff.mp hu).1; have huN := (Finset.mem_sdiff.mp hu).2
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
        · have hm : u ∈ ({u₁, u₂} : Finset α) := hx₁_eq ▸ Finset.mem_filter.mpr ⟨huI, h⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl | rfl <;> exact huN (by simp)
        · have hm : u ∈ ({u₁, u₂, u_a} : Finset α) := hya_eq ▸ Finset.mem_filter.mpr ⟨huI, h⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl; exact huN (by simp); exact huN (by simp); exact hne rfl
        · have hm : u ∈ insert w ({u₁, u₂, u_a} : Finset α) := hz_eq ▸ Finset.mem_filter.mpr ⟨huI, h⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl | rfl; exact huN (by simp); exact huN (by simp); exact huN (by simp); exact hne rfl)
    refine biu_k4_m8_peel3_ok hdisj hcov hSc hIc hdegI hx₁S hyaS hzS hx1ya hx1z hyaz
      hu₁I hu₂I hwI hu12 hu1w hu2w hx₁u₁ hyau1 hyau2 hzu2 hzw hI'''.1 hI'''.2 ?_
    intro y hy
    by_cases hyb : y = yb
    · rw [hyb]
      have htr : I \ {u₁, u₂, w} = (I \ {u₁, u₂}) \ {w} := by
        ext q; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, h4⟩, fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩⟩
      have hge := biu_card_filter_sdiff_ge (G := G) (I \ {u₁, u₂}) {w} yb
      rw [Finset.card_singleton, biu_card_filter_sdiff_eq_of_not_adj I {u₁, u₂} yb (fun b hb h => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb; rcases hb with rfl | rfl; exact hnybu1 h; exact hnybu2 h),
        ← htr] at hge
      omega
    · have hy' : y ∈ S \ {x₁} := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy).1,
        fun h => (Finset.mem_sdiff.mp hy).2 (by simp [Finset.mem_singleton.mp h])⟩
      have hneya : y ≠ ya := fun h => (Finset.mem_sdiff.mp hy).2 (by simp [h])
      have hnez : y ≠ z := fun h => (Finset.mem_sdiff.mp hy).2 (by simp [h])
      have hy_notF : y ∉ F := fun h => hnez (Finset.mem_singleton.mp (hFeq ▸ h))
      have h5 := hnotFT_ge5 y hy' hneya hyb hy_notF
      have hge := biu_card_filter_sdiff_ge (G := G) I {u₁, u₂, w} y
      rw [Finset.card_insert_of_notMem (by simp [hu12, hu1w]), Finset.card_pair hu2w] at hge; omega
  · -- `z ≁ u_a` → 2-peel `[x₁, u₁, ya, u_a]` (`S''_{≤ 2} ⊆ {yb}`)!
    refine biu_k4_m8_case2b_peel2_w hdisj hcov hSc hIc hdegI hx₁S hyaS hx1ya hu₁I hu₂I huaI
      hu12 hu1a hu2a hx₁_eq (Or.inl hya_d3) hx₁u₁ hyau1 hyaua ?_ ?_
    · intro y hy
      have hy' : y ∈ S \ {x₁} := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy).1,
        fun h => (Finset.mem_sdiff.mp hy).2 (by simp [Finset.mem_singleton.mp h])⟩
      have hneya : y ≠ ya := fun h => (Finset.mem_sdiff.mp hy).2 (by simp [h])
      have hdrop := biu_card_filter_sdiff_pair (G := G) I hu₁I huaI hu1a y
      by_cases hyb : y = yb
      · rw [hyb] at hdrop ⊢; simp only [hyb_d3, hnybu1, ↓reduceIte] at hdrop; split_ifs at hdrop <;> omega
      · have h4 := hS'_ge4_ne y hy' hneya hyb; split_ifs at hdrop <;> omega
    · have hsub : (S \ {x₁, ya}).filter (fun y => ((I \ {u₁, u_a}).filter (G.Adj y)).card ≤ 2) ⊆ {yb} := by
        intro y hy; rw [Finset.mem_singleton]; by_contra hneyb
        have hy'' := (Finset.mem_filter.mp hy).1; have hle2 := (Finset.mem_filter.mp hy).2
        have hy' : y ∈ S \ {x₁} := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy'').1,
          fun h => (Finset.mem_sdiff.mp hy'').2 (by simp [Finset.mem_singleton.mp h])⟩
        have hneya : y ≠ ya := fun h => (Finset.mem_sdiff.mp hy'').2 (by simp [h])
        have hdrop := biu_card_filter_sdiff_pair (G := G) I hu₁I huaI hu1a y
        by_cases hyz : y = z
        · rw [hyz] at hle2 hdrop; simp only [hz_d4, hzu1, hzua, ↓reduceIte] at hdrop; omega
        · have hy_notF : y ∉ F := fun h => hyz (Finset.mem_singleton.mp (hFeq ▸ h))
          have h5 := hnotFT_ge5 y hy' hneya hneyb hy_notF
          split_ifs at hdrop <;> omega
      exact (Finset.card_le_card hsub).trans (by simp)

/-- Case 2B-T2 Subcase 2b: diagonal case `ya ~ u₁, ya ≁ u₂, yb ≁ u₁, yb ~ u₂` with `F = {z}` (`z ~ u₁, u₂`). -/
private lemma biu_k4_m8_case2b_T2_neither_diag [Nonempty α]
    {G : SimpleGraph α} {S I F : Finset α}
    (hdisj : Disjoint S I) (hcov : S ∪ I = Finset.univ)
    (hSc : S.card = 8) (hIc : I.card = 8)
    (hdegI : open scoped Classical in ∀ u ∈ I, 4 ≤ (S.filter (G.Adj u)).card)
    (hHall : open scoped Classical in ∀ X ⊆ S, 2 ≤ X.card → X.card < 8 →
      X.card + 1 ≤ (I.filter (fun u => ∃ x ∈ X, G.Adj x u)).card)
    {x₁ ya yb z u₁ u₂ : α} (hx₁S : x₁ ∈ S) (hyaS : ya ∈ S) (hybS : yb ∈ S) (hzS : z ∈ S)
    (hx1ya : x₁ ≠ ya) (hx1yb : x₁ ≠ yb) (hx1z : x₁ ≠ z) (hyab : ya ≠ yb) (hyaz : ya ≠ z) (hybz : yb ≠ z)
    (hFeq : F = {z})
    (hu₁I : u₁ ∈ I) (hu₂I : u₂ ∈ I) (hu12 : u₁ ≠ u₂)
    (hx₁u₁ : G.Adj x₁ u₁) (hzu1 : G.Adj z u₁) (hzu2 : G.Adj z u₂)
    (hx₁_eq : open scoped Classical in I.filter (G.Adj x₁) = {u₁, u₂})
    (hya_d3 : open scoped Classical in (I.filter (G.Adj ya)).card = 3)
    (hyb_d3 : open scoped Classical in (I.filter (G.Adj yb)).card = 3)
    (hz_d4 : open scoped Classical in (I.filter (G.Adj z)).card = 4)
    (hyau1 : G.Adj ya u₁) (hnyau2 : ¬G.Adj ya u₂) (hnybu1 : ¬G.Adj yb u₁) (hybu2 : G.Adj yb u₂)
    (hnotFT_ge5 : open scoped Classical in ∀ y ∈ S \ {x₁}, y ≠ ya → y ≠ yb → y ∉ F → 5 ≤ (I.filter (G.Adj y)).card)
    (hS'_ge4_ne : open scoped Classical in ∀ y ∈ S \ {x₁}, y ≠ ya → y ≠ yb → 4 ≤ (I.filter (G.Adj y)).card) :
    HasHamiltonianPath G := by
  classical
  have hu1_in : u₁ ∈ I.filter (G.Adj ya) := Finset.mem_filter.mpr ⟨hu₁I, hyau1⟩
  obtain ⟨v₁, hv₁_er, v₂, hv₂_er, hv12⟩ := Finset.one_lt_card.mp (by
    rw [Finset.card_erase_of_mem hu1_in, hya_d3]; omega : 1 < ((I.filter (G.Adj ya)).erase u₁).card)
  have hv₁I := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv₁_er)).1
  have hv₂I := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv₂_er)).1
  have hyav1 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv₁_er)).2
  have hyav2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv₂_er)).2
  have hu1v1 : u₁ ≠ v₁ := (Finset.ne_of_mem_erase hv₁_er).symm
  have hu1v2 : u₁ ≠ v₂ := (Finset.ne_of_mem_erase hv₂_er).symm
  have hu2v1 : u₂ ≠ v₁ := fun h => hnyau2 (h ▸ hyav1)
  have hu2v2 : u₂ ≠ v₂ := fun h => hnyau2 (h ▸ hyav2)
  have htry_v : ∀ (v : α), v ∈ I → u₁ ≠ v → u₂ ≠ v → G.Adj ya v → ¬(G.Adj yb v ∧ G.Adj z v) →
      HasHamiltonianPath G := by
    intro v hvI hu1v hu2v hyav hnot_both
    refine biu_k4_m8_case2b_peel2_w hdisj hcov hSc hIc hdegI hx₁S hyaS hx1ya hu₁I hu₂I hvI
      hu12 hu1v hu2v hx₁_eq (Or.inl hya_d3) hx₁u₁ hyau1 hyav ?_ ?_
    · intro y hy
      have hy' : y ∈ S \ {x₁} := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy).1,
        fun h => (Finset.mem_sdiff.mp hy).2 (by simp [Finset.mem_singleton.mp h])⟩
      have hneya : y ≠ ya := fun h => (Finset.mem_sdiff.mp hy).2 (by simp [h])
      have hdrop := biu_card_filter_sdiff_pair (G := G) I hu₁I hvI hu1v y
      by_cases hyb : y = yb
      · rw [hyb] at hdrop ⊢; simp only [hyb_d3, hnybu1, ↓reduceIte] at hdrop; split_ifs at hdrop <;> omega
      · have h4 := hS'_ge4_ne y hy' hneya hyb; split_ifs at hdrop <;> omega
    · rcases not_and_or.mp hnot_both with hnybv | hnzv
      · have hsub : (S \ {x₁, ya}).filter (fun y => ((I \ {u₁, v}).filter (G.Adj y)).card ≤ 2) ⊆ {z} := by
          intro y hy; rw [Finset.mem_singleton]; by_contra hnez
          have hy'' := (Finset.mem_filter.mp hy).1; have hle2 := (Finset.mem_filter.mp hy).2
          have hy' : y ∈ S \ {x₁} := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy'').1,
            fun h => (Finset.mem_sdiff.mp hy'').2 (by simp [Finset.mem_singleton.mp h])⟩
          have hneya : y ≠ ya := fun h => (Finset.mem_sdiff.mp hy'').2 (by simp [h])
          have hdrop := biu_card_filter_sdiff_pair (G := G) I hu₁I hvI hu1v y
          by_cases hyb : y = yb
          · rw [hyb] at hle2 hdrop; simp only [hyb_d3, hnybu1, hnybv, ↓reduceIte] at hdrop; omega
          · have hy_notF : y ∉ F := fun h => hnez (Finset.mem_singleton.mp (hFeq ▸ h))
            have h5 := hnotFT_ge5 y hy' hneya hyb hy_notF; split_ifs at hdrop <;> omega
        exact (Finset.card_le_card hsub).trans (by simp)
      · have hsub : (S \ {x₁, ya}).filter (fun y => ((I \ {u₁, v}).filter (G.Adj y)).card ≤ 2) ⊆ {yb} := by
          intro y hy; rw [Finset.mem_singleton]; by_contra hneyb
          have hy'' := (Finset.mem_filter.mp hy).1; have hle2 := (Finset.mem_filter.mp hy).2
          have hy' : y ∈ S \ {x₁} := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy'').1,
            fun h => (Finset.mem_sdiff.mp hy'').2 (by simp [Finset.mem_singleton.mp h])⟩
          have hneya : y ≠ ya := fun h => (Finset.mem_sdiff.mp hy'').2 (by simp [h])
          have hdrop := biu_card_filter_sdiff_pair (G := G) I hu₁I hvI hu1v y
          by_cases hyz : y = z
          · rw [hyz] at hle2 hdrop; simp only [hz_d4, hzu1, hnzv, ↓reduceIte] at hdrop; omega
          · have hy_notF : y ∉ F := fun h => hyz (Finset.mem_singleton.mp (hFeq ▸ h))
            have h5 := hnotFT_ge5 y hy' hneya hneyb hy_notF; split_ifs at hdrop <;> omega
        exact (Finset.card_le_card hsub).trans (by simp)
  by_cases hv1_ok : ¬(G.Adj yb v₁ ∧ G.Adj z v₁)
  · exact htry_v v₁ hv₁I hu1v1 hu2v1 hyav1 hv1_ok
  by_cases hv2_ok : ¬(G.Adj yb v₂ ∧ G.Adj z v₂)
  · exact htry_v v₂ hv₂I hu1v2 hu2v2 hyav2 hv2_ok
  push Not at hv1_ok hv2_ok
  exfalso
  have hX4c : ({x₁, ya, yb, z} : Finset α).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hx1ya, hx1yb, hx1z]),
        Finset.card_insert_of_notMem (by simp [hyab, hyaz]), Finset.card_pair hybz]
  have hH4 := hHall {x₁, ya, yb, z} (by
    intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> assumption) (by omega) (by omega)
  have hya_eq : I.filter (G.Adj ya) = {u₁, v₁, v₂} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl; exact hu1_in; exact Finset.mem_of_mem_erase hv₁_er; exact Finset.mem_of_mem_erase hv₂_er
    · rw [Finset.card_insert_of_notMem (by simp [hu1v1, hu1v2]), Finset.card_pair hv12, hya_d3]
  have hyb_eq : I.filter (G.Adj yb) = {u₂, v₁, v₂} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hu₂I, hybu2⟩
      · exact Finset.mem_filter.mpr ⟨hv₁I, hv1_ok.1⟩
      · exact Finset.mem_filter.mpr ⟨hv₂I, hv2_ok.1⟩
    · rw [Finset.card_insert_of_notMem (by simp [hu2v1, hu2v2]), Finset.card_pair hv12, hyb_d3]
  have hz_eq : I.filter (G.Adj z) = {u₁, u₂, v₁, v₂} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hu₁I, hzu1⟩
      · exact Finset.mem_filter.mpr ⟨hu₂I, hzu2⟩
      · exact Finset.mem_filter.mpr ⟨hv₁I, hv1_ok.2⟩
      · exact Finset.mem_filter.mpr ⟨hv₂I, hv2_ok.2⟩
    · rw [Finset.card_insert_of_notMem (by simp [hu12, hu1v1, hu1v2]),
          Finset.card_insert_of_notMem (by simp [hu2v1, hu2v2]), Finset.card_pair hv12, hz_d4]
  have hNsub : I.filter (fun u => ∃ x ∈ ({x₁, ya, yb, z} : Finset α), G.Adj x u) ⊆ {u₁, u₂, v₁, v₂} := by
    intro u hu; have huI := (Finset.mem_filter.mp hu).1
    obtain ⟨x, hx, hxu⟩ := (Finset.mem_filter.mp hu).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have hm : u ∈ ({u₁, u₂} : Finset α) := hx₁_eq ▸ Finset.mem_filter.mpr ⟨huI, hxu⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; rcases hm with rfl | rfl <;> simp
    · have hm : u ∈ ({u₁, v₁, v₂} : Finset α) := hya_eq ▸ Finset.mem_filter.mpr ⟨huI, hxu⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; rcases hm with rfl | rfl | rfl <;> simp
    · have hm : u ∈ ({u₂, v₁, v₂} : Finset α) := hyb_eq ▸ Finset.mem_filter.mpr ⟨huI, hxu⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; rcases hm with rfl | rfl | rfl <;> simp
    · exact hz_eq ▸ Finset.mem_filter.mpr ⟨huI, hxu⟩
  have hle4 : ({u₁, u₂, v₁, v₂} : Finset α).card ≤ 4 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)) 1)
  have := (Finset.card_le_card hNsub).trans hle4; omega

/-- Case 2B-T2 Subcase 2: `T = {y₁, y₂}`, `|F| ≤ 1`, neither `u₁` nor `u₂` touches both `y₁, y₂`,
and BOTH 1-peels `[x₁, u₁]` and `[x₁, u₂]` failed (so `F = {z}` with `z ~ u₁, u₂`). -/
private lemma biu_k4_m8_case2b_T2_neither [Nonempty α]
    {G : SimpleGraph α} {S I F : Finset α}
    (hdisj : Disjoint S I) (hcov : S ∪ I = Finset.univ)
    (hSc : S.card = 8) (hIc : I.card = 8)
    (hdegI : open scoped Classical in ∀ u ∈ I, 4 ≤ (S.filter (G.Adj u)).card)
    (hHall : open scoped Classical in ∀ X ⊆ S, 2 ≤ X.card → X.card < 8 →
      X.card + 1 ≤ (I.filter (fun u => ∃ x ∈ X, G.Adj x u)).card)
    {x₁ y₁ y₂ z u₁ u₂ : α} (hx₁S : x₁ ∈ S) (hy₁' : y₁ ∈ S \ {x₁}) (hy₂' : y₂ ∈ S \ {x₁}) (hy12 : y₁ ≠ y₂)
    (hzF : z ∈ F) (hFeq : F = {z})
    (hu₁I : u₁ ∈ I) (hu₂I : u₂ ∈ I) (hu12 : u₁ ≠ u₂)
    (hx₁u₁ : G.Adj x₁ u₁) (hzu1 : G.Adj z u₁) (hzu2 : G.Adj z u₂)
    (hx₁_eq : open scoped Classical in I.filter (G.Adj x₁) = {u₁, u₂})
    (hy₁_d3 : open scoped Classical in (I.filter (G.Adj y₁)).card = 3)
    (hy₂_d3 : open scoped Classical in (I.filter (G.Adj y₂)).card = 3)
    (hnot_u1 : ¬(G.Adj y₁ u₁ ∧ G.Adj y₂ u₁)) (hnot_u2 : ¬(G.Adj y₁ u₂ ∧ G.Adj y₂ u₂))
    (hF_def : open scoped Classical in F = (S \ {x₁}).filter (fun y => (I.filter (G.Adj y)).card = 4))
    (hS'_ge4_ne : open scoped Classical in ∀ y ∈ S \ {x₁}, y ≠ y₁ → y ≠ y₂ → 4 ≤ (I.filter (G.Adj y)).card) :
    HasHamiltonianPath G := by
  classical
  have hF_sub : F ⊆ S \ {x₁} := hF_def ▸ Finset.filter_subset _ _
  have hF_deg4 : ∀ y ∈ F, (I.filter (G.Adj y)).card = 4 := fun y hy => by rw [hF_def] at hy; exact (Finset.mem_filter.mp hy).2
  have hz_d4 : (I.filter (G.Adj z)).card = 4 := hF_deg4 z hzF
  have hnotFT_ge5 : ∀ y ∈ S \ {x₁}, y ≠ y₁ → y ≠ y₂ → y ∉ F → 5 ≤ (I.filter (G.Adj y)).card := fun y hy h1 h2 hn => by
    have h4 := hS'_ge4_ne y hy h1 h2; by_contra hlt; exact hn (hF_def ▸ Finset.mem_filter.mpr ⟨hy, by omega⟩)
  have hy₁S := (Finset.mem_sdiff.mp hy₁').1; have hy₂S := (Finset.mem_sdiff.mp hy₂').1
  have hz' := hF_sub hzF; have hzS := (Finset.mem_sdiff.mp hz').1
  have hx1y1 : x₁ ≠ y₁ := fun h => (Finset.mem_sdiff.mp hy₁').2 (Finset.mem_singleton.mpr h.symm)
  have hx1y2 : x₁ ≠ y₂ := fun h => (Finset.mem_sdiff.mp hy₂').2 (Finset.mem_singleton.mpr h.symm)
  have hx1z : x₁ ≠ z := fun h => (Finset.mem_sdiff.mp hz').2 (Finset.mem_singleton.mpr h.symm)
  have hy1z : y₁ ≠ z := fun h => by rw [← h, hy₁_d3] at hz_d4; omega
  have hy2z : y₂ ≠ z := fun h => by rw [← h, hy₂_d3] at hz_d4; omega
  by_cases hy1_both : G.Adj y₁ u₁ ∧ G.Adj y₁ u₂
  · exact biu_k4_m8_case2b_T2_neither_one_both hdisj hcov hSc hIc hdegI hx₁S hy₁S hzS
      hx1y1 hx1z hy1z hFeq hu₁I hu₂I hu12 hx₁u₁ hzu1 hzu2 hx₁_eq hy₁_d3 hy₂_d3
      hy1_both.1 hy1_both.2 (fun h => hnot_u1 ⟨hy1_both.1, h⟩) (fun h => hnot_u2 ⟨hy1_both.2, h⟩)
      hz_d4 hnotFT_ge5 hS'_ge4_ne
  by_cases hy2_both : G.Adj y₂ u₁ ∧ G.Adj y₂ u₂
  · exact biu_k4_m8_case2b_T2_neither_one_both hdisj hcov hSc hIc hdegI hx₁S hy₂S hzS
      hx1y2 hx1z hy2z hFeq hu₁I hu₂I hu12 hx₁u₁ hzu1 hzu2 hx₁_eq hy₂_d3 hy₁_d3
      hy2_both.1 hy2_both.2 (fun h => hnot_u1 ⟨h, hy2_both.1⟩) (fun h => hnot_u2 ⟨h, hy2_both.2⟩)
      hz_d4 (fun y hy h2 h1 hn => hnotFT_ge5 y hy h1 h2 hn) (fun y hy h2 h1 => hS'_ge4_ne y hy h1 h2)
  -- Neither `y₁` nor `y₂` hits both `u₁, u₂`! Try 2-peel `[x₁, u₁, z, u₂]`!
  by_cases h12_miss : ¬(G.Adj y₁ u₁ ∨ G.Adj y₁ u₂) ∨ ¬(G.Adj y₂ u₁ ∨ G.Adj y₂ u₂)
  · refine biu_k4_m8_case2b_peel2_ub hdisj hcov hSc hIc hdegI hx₁S hzS hx1z hu₁I hu₂I hu12
      hx₁_eq (by rw [hz_d4]) hx₁u₁ hzu1 hzu2 ?_ ?_
    · intro y hy
      have hy' : y ∈ S \ {x₁} := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy).1,
        fun h => (Finset.mem_sdiff.mp hy).2 (by simp [Finset.mem_singleton.mp h])⟩
      have hdrop := biu_card_filter_sdiff_pair (G := G) I hu₁I hu₂I hu12 y
      by_cases hy1 : y = y₁
      · rw [hy1] at hdrop ⊢; rw [hy₁_d3] at hdrop
        split_ifs at hdrop with ha hb; exact (hy1_both ⟨ha, hb⟩).elim; omega; omega; omega
      · by_cases hy2 : y = y₂
        · rw [hy2] at hdrop ⊢; rw [hy₂_d3] at hdrop
          split_ifs at hdrop with ha hb; exact (hy2_both ⟨ha, hb⟩).elim; omega; omega; omega
        · have h4 := hS'_ge4_ne y hy' hy1 hy2; split_ifs at hdrop <;> omega
    · rcases h12_miss with hm1 | hm2
      · have hsub : (S \ {x₁, z}).filter (fun y => ((I \ {u₁, u₂}).filter (G.Adj y)).card ≤ 2) ⊆ {y₂} := by
          intro y hy; rw [Finset.mem_singleton]; by_contra hney2
          have hy'' := (Finset.mem_filter.mp hy).1; have hle2 := (Finset.mem_filter.mp hy).2
          have hy' : y ∈ S \ {x₁} := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy'').1,
            fun h => (Finset.mem_sdiff.mp hy'').2 (by simp [Finset.mem_singleton.mp h])⟩
          have hnez : y ≠ z := fun h => (Finset.mem_sdiff.mp hy'').2 (by simp [h])
          have hdrop := biu_card_filter_sdiff_pair (G := G) I hu₁I hu₂I hu12 y
          by_cases hy1 : y = y₁
          · rw [hy1] at hle2 hdrop; push Not at hm1; simp only [hy₁_d3, hm1.1, hm1.2, ↓reduceIte] at hdrop; omega
          · have hy_notF : y ∉ F := fun h => hnez (Finset.mem_singleton.mp (hFeq ▸ h))
            have h5 := hnotFT_ge5 y hy' hy1 hney2 hy_notF; split_ifs at hdrop <;> omega
        exact (Finset.card_le_card hsub).trans (by simp)
      · have hsub : (S \ {x₁, z}).filter (fun y => ((I \ {u₁, u₂}).filter (G.Adj y)).card ≤ 2) ⊆ {y₁} := by
          intro y hy; rw [Finset.mem_singleton]; by_contra hney1
          have hy'' := (Finset.mem_filter.mp hy).1; have hle2 := (Finset.mem_filter.mp hy).2
          have hy' : y ∈ S \ {x₁} := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hy'').1,
            fun h => (Finset.mem_sdiff.mp hy'').2 (by simp [Finset.mem_singleton.mp h])⟩
          have hnez : y ≠ z := fun h => (Finset.mem_sdiff.mp hy'').2 (by simp [h])
          have hdrop := biu_card_filter_sdiff_pair (G := G) I hu₁I hu₂I hu12 y
          by_cases hy2 : y = y₂
          · rw [hy2] at hle2 hdrop; push Not at hm2; simp only [hy₂_d3, hm2.1, hm2.2, ↓reduceIte] at hdrop; omega
          · have hy_notF : y ∉ F := fun h => hnez (Finset.mem_singleton.mp (hFeq ▸ h))
            have h5 := hnotFT_ge5 y hy' hney1 hy2 hy_notF; split_ifs at hdrop <;> omega
        exact (Finset.card_le_card hsub).trans (by simp)
  · -- Diagonal case: one of `{y₁, y₂}` hits `u₁` only, the other hits `u₂` only!
    push Not at h12_miss
    rcases h12_miss.1 with hy1u1 | hy1u2
    · have hny1u2 : ¬G.Adj y₁ u₂ := fun h => hy1_both ⟨hy1u1, h⟩
      have hny2u1 : ¬G.Adj y₂ u₁ := fun h => hnot_u1 ⟨hy1u1, h⟩
      have hy2u2 : G.Adj y₂ u₂ := h12_miss.2.elim (fun h => (hny2u1 h).elim) id
      exact biu_k4_m8_case2b_T2_neither_diag hdisj hcov hSc hIc hdegI hHall
        hx₁S hy₁S hy₂S hzS hx1y1 hx1y2 hx1z hy12 hy1z hy2z hFeq hu₁I hu₂I hu12
        hx₁u₁ hzu1 hzu2 hx₁_eq hy₁_d3 hy₂_d3 hz_d4 hy1u1 hny1u2 hny2u1 hy2u2 hnotFT_ge5 hS'_ge4_ne
    · have hny1u1 : ¬G.Adj y₁ u₁ := fun h => hy1_both ⟨h, hy1u2⟩
      have hny2u2 : ¬G.Adj y₂ u₂ := fun h => hnot_u2 ⟨hy1u2, h⟩
      have hy2u1 : G.Adj y₂ u₁ := h12_miss.2.elim id (fun h => (hny2u2 h).elim)
      exact biu_k4_m8_case2b_T2_neither_diag hdisj hcov hSc hIc hdegI hHall
        hx₁S hy₂S hy₁S hzS hx1y2 hx1y1 hx1z hy12.symm hy2z hy1z hFeq hu₁I hu₂I hu12
        hx₁u₁ hzu1 hzu2 hx₁_eq hy₂_d3 hy₁_d3 hz_d4 hy2u1 hny2u2 hny1u1 hy1u2
        (fun y hy h2 h1 hn => hnotFT_ge5 y hy h1 h2 hn) (fun y hy h2 h1 => hS'_ge4_ne y hy h1 h2)

/-- Case 2B of `(κ = 4, |I| = 8)`: `∀ x ∈ S, 2 ≤ deg_I(x)` and UNIQUE `x₁ ∈ S` with `deg_I(x₁) = 2`. -/
private lemma biu_k4_m8_case2b [Nonempty α]
    {G : SimpleGraph α} {S I : Finset α}
    (hdisj : Disjoint S I) (hcov : S ∪ I = Finset.univ)
    (hSc : S.card = 8) (hIc : I.card = 8)
    (hdegI : open scoped Classical in ∀ u ∈ I, 4 ≤ (S.filter (G.Adj u)).card)
    (hdef : open scoped Classical in ∑ x ∈ S, (5 - (I.filter (G.Adj x)).card) ≤ 8)
    (hHall : open scoped Classical in ∀ X ⊆ S, 2 ≤ X.card → X.card < 8 →
      X.card + 1 ≤ (I.filter (fun u => ∃ x ∈ X, G.Adj x u)).card)
    {x₁ : α} (hx₁S : x₁ ∈ S)
    (hx₁d : open scoped Classical in (I.filter (G.Adj x₁)).card = 2)
    (hrest_ge3 : open scoped Classical in ∀ y ∈ S \ {x₁}, 3 ≤ (I.filter (G.Adj y)).card) :
    HasHamiltonianPath G := by
  classical
  obtain ⟨u₁, hu₁_f, u₂, hu₂_f, hu12⟩ := Finset.one_lt_card.mp (by omega : 1 < (I.filter (G.Adj x₁)).card)
  have hu₁I := (Finset.mem_filter.mp hu₁_f).1; have hu₂I := (Finset.mem_filter.mp hu₂_f).1
  have hx₁u₁ := (Finset.mem_filter.mp hu₁_f).2; have hx₁u₂ := (Finset.mem_filter.mp hu₂_f).2
  have hx₁_eq : I.filter (G.Adj x₁) = {u₁, u₂} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption
    · rw [Finset.card_pair hu12, hx₁d]
  let T := (S \ {x₁}).filter (fun y => (I.filter (G.Adj y)).card = 3)
  let F := (S \ {x₁}).filter (fun y => (I.filter (G.Adj y)).card = 4)
  have hdef' : ∑ y ∈ S \ {x₁}, (5 - (I.filter (G.Adj y)).card) ≤ 5 := by
    have hs := Finset.add_sum_erase S (fun x => 5 - (I.filter (G.Adj x)).card) hx₁S
    rw [← Finset.sdiff_singleton_eq_erase, hx₁d] at hs; omega
  have hdisjTF : Disjoint T F := Finset.disjoint_left.mpr (fun y h1 h2 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega)
  have h2T_F : 2 * T.card + F.card ≤ 5 := by
    have hsub : T ∪ F ⊆ S \ {x₁} := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hsum := (Finset.sum_le_sum_of_subset (f := fun y => 5 - (I.filter (G.Adj y)).card) hsub).trans hdef'
    rw [Finset.sum_union hdisjTF] at hsum
    have hT : ∑ y ∈ T, (5 - (I.filter (G.Adj y)).card) = 2 * T.card := by
      calc ∑ y ∈ T, (5 - (I.filter (G.Adj y)).card) = ∑ _y ∈ T, (2 : ℕ) :=
            Finset.sum_congr rfl (fun y hy => by have := (Finset.mem_filter.mp hy).2; omega)
        _ = 2 * T.card := by simp [Nat.mul_comm]
    have hF : ∑ y ∈ F, (5 - (I.filter (G.Adj y)).card) = F.card := by
      calc ∑ y ∈ F, (5 - (I.filter (G.Adj y)).card) = ∑ _y ∈ F, (1 : ℕ) :=
            Finset.sum_congr rfl (fun y hy => by have := (Finset.mem_filter.mp hy).2; omega)
        _ = F.card := by simp
    omega
  -- Helper: try 1-peel `[x₁, u]` (`u ∈ {u₁, u₂}`)
  have htry_peel1 : ∀ (u : α), u ∈ I → G.Adj x₁ u →
      (T.filter (fun y => G.Adj y u)).card ≤ 1 →
      T.card + (F.filter (fun y => G.Adj y u)).card ≤ 2 → HasHamiltonianPath G := by
    intro u huI hx₁u hT1 hTF2
    have hI_le3 : ((I \ {u}).filter (fun v => ((S \ {x₁}).filter (G.Adj v)).card ≤ 3)).card ≤ 1 := by
      have hsub : (I \ {u}).filter (fun v => ((S \ {x₁}).filter (G.Adj v)).card ≤ 3) ⊆ (I.filter (G.Adj x₁)).erase u := by
        intro v hv
        have hv' := (Finset.mem_filter.mp hv).1; have hle3 := (Finset.mem_filter.mp hv).2
        have hvI := (Finset.mem_sdiff.mp hv').1
        have hvne : v ≠ u := fun h => (Finset.mem_sdiff.mp hv').2 (Finset.mem_singleton.mpr h)
        have hvx1 : G.Adj x₁ v := by
          by_contra hna
          have heq := biu_card_filter_sdiff_eq_of_not_adj S {x₁} v (fun b hb h => hna (Finset.mem_singleton.mp hb ▸ h).symm)
          have := hdegI v hvI; omega
        exact Finset.mem_erase.mpr ⟨hvne, Finset.mem_filter.mpr ⟨hvI, hvx1⟩⟩
      exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨huI, hx₁u⟩), hx₁d])
    have hS_ge2 : ∀ y ∈ S \ {x₁}, 2 ≤ ((I \ {u}).filter (G.Adj y)).card := fun y hy => by
      have hge := biu_card_filter_sdiff_ge (G := G) I {u} y; rw [Finset.card_singleton] at hge
      have := hrest_ge3 y hy; omega
    have hS_le2 : ((S \ {x₁}).filter (fun y => ((I \ {u}).filter (G.Adj y)).card ≤ 2)).card ≤ 1 := by
      have hsub : (S \ {x₁}).filter (fun y => ((I \ {u}).filter (G.Adj y)).card ≤ 2) ⊆ T.filter (fun y => G.Adj y u) := by
        intro y hy
        have hy' := (Finset.mem_filter.mp hy).1; have hle2 := (Finset.mem_filter.mp hy).2
        have h3 := hrest_ge3 y hy'
        have hadd := biu_card_filter_sdiff_singleton (G := G) I huI y
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hy', ?_⟩, ?_⟩
        · split_ifs at hadd <;> omega
        · split_ifs at hadd with h; exact h; omega
      exact (Finset.card_le_card hsub).trans hT1
    have hS_le3 : ((S \ {x₁}).filter (fun y => ((I \ {u}).filter (G.Adj y)).card ≤ 3)).card ≤ 2 := by
      have hsub : (S \ {x₁}).filter (fun y => ((I \ {u}).filter (G.Adj y)).card ≤ 3) ⊆ T ∪ F.filter (fun y => G.Adj y u) := by
        intro y hy
        have hy' := (Finset.mem_filter.mp hy).1; have hle3 := (Finset.mem_filter.mp hy).2
        have h3 := hrest_ge3 y hy'
        have hadd := biu_card_filter_sdiff_singleton (G := G) I huI y
        by_cases hdy3 : (I.filter (G.Adj y)).card = 3
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hy', hdy3⟩)
        · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hy', ?_⟩, ?_⟩)
          · split_ifs at hadd <;> omega
          · split_ifs at hadd with h; exact h; omega
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans hTF2)
    exact biu_k4_m8_peel1_ok hdisj hcov hSc hIc hdegI hx₁S huI hx₁u hI_le3 hS_ge2 hS_le2 hS_le3
  by_cases h1_ok : (T.filter (fun y => G.Adj y u₁)).card ≤ 1 ∧ T.card + (F.filter (fun y => G.Adj y u₁)).card ≤ 2
  · exact htry_peel1 u₁ hu₁I hx₁u₁ h1_ok.1 h1_ok.2
  by_cases h2_ok : (T.filter (fun y => G.Adj y u₂)).card ≤ 1 ∧ T.card + (F.filter (fun y => G.Adj y u₂)).card ≤ 2
  · exact htry_peel1 u₂ hu₂I hx₁u₂ h2_ok.1 h2_ok.2
  -- Dispatch on `T.card ∈ {0, 1, 2}`!
  have hT_cases : T.card = 0 ∨ T.card = 1 ∨ T.card = 2 := by omega
  rcases hT_cases with hT0 | hT1 | hT2
  · -- `|T| = 0`: WLOG `|F₁| ≤ |F₂|`
    have hS'_ge4 : ∀ y ∈ S \ {x₁}, 4 ≤ (I.filter (G.Adj y)).card := fun y hy => by
      have h3 := hrest_ge3 y hy; by_contra hlt
      exact Finset.notMem_empty y ((Finset.card_eq_zero.mp hT0) ▸ Finset.mem_filter.mpr ⟨hy, by omega⟩)
    have hT1_le1 : (T.filter (fun y => G.Adj y u₁)).card ≤ 1 := (Finset.card_le_card (Finset.filter_subset _ _)).trans (by omega)
    have hT2_le1 : (T.filter (fun y => G.Adj y u₂)).card ≤ 1 := (Finset.card_le_card (Finset.filter_subset _ _)).trans (by omega)
    have hF1_ge3 : 3 ≤ (F.filter (fun y => G.Adj y u₁)).card := by omega
    have hF2_ge3 : 3 ≤ (F.filter (fun y => G.Adj y u₂)).card := by omega
    by_cases hle : (F.filter (fun y => G.Adj y u₁)).card ≤ (F.filter (fun y => G.Adj y u₂)).card
    · exact biu_k4_m8_case2b_T0_wlog (F := F) hdisj hcov hSc hIc hdegI hHall hx₁S hu₁I hu₂I hu12 hx₁u₁ hx₁_eq
        rfl hS'_ge4 (by omega) hF1_ge3 hF2_ge3 hle
    · exact biu_k4_m8_case2b_T0_wlog (F := F) hdisj hcov hSc hIc hdegI hHall hx₁S hu₂I hu₁I hu12.symm hx₁u₂
        (by rw [hx₁_eq, Finset.pair_comm]) rfl hS'_ge4 (by omega) hF2_ge3 hF1_ge3 (by omega)
  · -- `|T| = 1`: `T = {y₀}`, WLOG `|F₁| ≤ |F₂|`
    obtain ⟨y₀, hy₀_eq⟩ := Finset.card_eq_one.mp hT1
    have hy₀T := hy₀_eq.symm ▸ Finset.mem_singleton_self y₀
    have hy₀' := (Finset.mem_filter.mp hy₀T).1
    have hy₀_d3 := (Finset.mem_filter.mp hy₀T).2
    have hS'_ge4_ne : ∀ y ∈ S \ {x₁}, y ≠ y₀ → 4 ≤ (I.filter (G.Adj y)).card := fun y hy hne => by
      have h3 := hrest_ge3 y hy; by_contra hlt
      have hyT : y ∈ T := Finset.mem_filter.mpr ⟨hy, by omega⟩
      rw [hy₀_eq, Finset.mem_singleton] at hyT; exact hne hyT
    have hT1_le1 : (T.filter (fun y => G.Adj y u₁)).card ≤ 1 := (Finset.card_le_card (Finset.filter_subset _ _)).trans (by omega)
    have hT2_le1 : (T.filter (fun y => G.Adj y u₂)).card ≤ 1 := (Finset.card_le_card (Finset.filter_subset _ _)).trans (by omega)
    have hF1_ge2 : 2 ≤ (F.filter (fun y => G.Adj y u₁)).card := by omega
    have hF2_ge2 : 2 ≤ (F.filter (fun y => G.Adj y u₂)).card := by omega
    by_cases hle : (F.filter (fun y => G.Adj y u₁)).card ≤ (F.filter (fun y => G.Adj y u₂)).card
    · exact biu_k4_m8_case2b_T1_wlog (F := F) hdisj hcov hSc hIc hdegI hHall hx₁S hy₀' hu₁I hu₂I hu12 hx₁u₁ hx₁_eq
        hy₀_d3 rfl hS'_ge4_ne (by omega) hF1_ge2 hF2_ge2 hle
    · exact biu_k4_m8_case2b_T1_wlog (F := F) hdisj hcov hSc hIc hdegI hHall hx₁S hy₀' hu₂I hu₁I hu12.symm hx₁u₂
        (by rw [hx₁_eq, Finset.pair_comm]) hy₀_d3 rfl hS'_ge4_ne (by omega) hF2_ge2 hF1_ge2 (by omega)
  · -- `|T| = 2`: `T = {y₁, y₂}`, `|F| ≤ 1`!
    obtain ⟨y₁, hy₁T, y₂, hy₂T, hy12⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
    have hTeq : T = {y₁, y₂} := (Finset.eq_of_subset_of_card_le (by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
      (by rw [Finset.card_pair hy12, hT2])).symm
    have hy₁' := (Finset.mem_filter.mp hy₁T).1; have hy₂' := (Finset.mem_filter.mp hy₂T).1
    have hy₁_d3 := (Finset.mem_filter.mp hy₁T).2; have hy₂_d3 := (Finset.mem_filter.mp hy₂T).2
    have hS'_ge4_ne : ∀ y ∈ S \ {x₁}, y ≠ y₁ → y ≠ y₂ → 4 ≤ (I.filter (G.Adj y)).card := fun y hy h1 h2 => by
      have h3 := hrest_ge3 y hy; by_contra hlt
      have hyT : y ∈ T := Finset.mem_filter.mpr ⟨hy, by omega⟩
      rw [hTeq] at hyT; simp only [Finset.mem_insert, Finset.mem_singleton] at hyT
      rcases hyT with rfl | rfl; exact h1 rfl; exact h2 rfl
    have hfail_iff : ∀ u : α, ¬((T.filter (fun y => G.Adj y u)).card ≤ 1 ∧ T.card + (F.filter (fun y => G.Adj y u)).card ≤ 2) →
        (G.Adj y₁ u ∧ G.Adj y₂ u) ∨ 1 ≤ (F.filter (fun y => G.Adj y u)).card := by
      intro u hfail
      by_cases hF1 : 1 ≤ (F.filter (fun y => G.Adj y u)).card
      · exact Or.inr hF1
      · left
        have hT_ge2 : 2 ≤ (T.filter (fun y => G.Adj y u)).card := by omega
        have heq := Finset.eq_of_subset_of_card_le (Finset.filter_subset (fun y => G.Adj y u) T) (by omega)
        have h1 : y₁ ∈ T.filter (fun y => G.Adj y u) := heq.symm ▸ hy₁T
        have h2 : y₂ ∈ T.filter (fun y => G.Adj y u) := heq.symm ▸ hy₂T
        exact ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
    have hu1_fail := hfail_iff u₁ h1_ok
    have hu2_fail := hfail_iff u₂ h2_ok
    by_cases hboth2 : G.Adj y₁ u₂ ∧ G.Adj y₂ u₂
    · exact biu_k4_m8_case2b_T2_both (F := F) hdisj hcov hSc hIc hdegI hHall hx₁S hy₁' hy₂' hy12
        hu₁I hu₂I hu12 hx₁u₁ hx₁u₂ hx₁_eq hy₁_d3 hy₂_d3 hboth2.1 hboth2.2 rfl hS'_ge4_ne (by omega) hu1_fail
    · by_cases hboth1 : G.Adj y₁ u₁ ∧ G.Adj y₂ u₁
      · exact biu_k4_m8_case2b_T2_both (F := F) hdisj hcov hSc hIc hdegI hHall hx₁S hy₁' hy₂' hy12
          hu₂I hu₁I hu12.symm hx₁u₂ hx₁u₁ (by rw [hx₁_eq, Finset.pair_comm]) hy₁_d3 hy₂_d3
          hboth1.1 hboth1.2 rfl hS'_ge4_ne (by omega) hu2_fail
      · -- Neither `u₁` nor `u₂` hits both `y₁, y₂` ⇒ `F = {z}` with `z ~ u₁, u₂`!
        have hF1_pos : 1 ≤ (F.filter (fun y => G.Adj y u₁)).card := hu1_fail.elim (fun h => (hboth1 h).elim) id
        have hF2_pos : 1 ≤ (F.filter (fun y => G.Adj y u₂)).card := hu2_fail.elim (fun h => (hboth2 h).elim) id
        obtain ⟨z, hz1⟩ := Finset.card_pos.mp hF1_pos
        obtain ⟨z', hz2⟩ := Finset.card_pos.mp hF2_pos
        have hzF := (Finset.mem_filter.mp hz1).1; have hzu1 := (Finset.mem_filter.mp hz1).2
        have hFeq : F = {z} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hzF, fun w hw => by
          by_contra hne
          have hle := Finset.card_le_card (show ({z, w} : Finset α) ⊆ F by
            intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl <;> assumption)
          rw [Finset.card_pair (Ne.symm hne)] at hle; omega⟩
        have hzz' : z' = z := Finset.mem_singleton.mp (hFeq ▸ (Finset.mem_filter.mp hz2).1)
        have hzu2 : G.Adj z u₂ := hzz' ▸ (Finset.mem_filter.mp hz2).2
        exact biu_k4_m8_case2b_T2_neither hdisj hcov hSc hIc hdegI hHall hx₁S hy₁' hy₂' hy12
          hzF hFeq hu₁I hu₂I hu12 hx₁u₁ hzu1 hzu2 hx₁_eq hy₁_d3 hy₂_d3 hboth1 hboth2 rfl hS'_ge4_ne

/-- Master dispatch for `(κ = 4, |I| = 8)` (order 16). -/
private lemma biu_balanced_indep_k4_m8 [Nonempty α]
    {G : SimpleGraph α} {S I : Finset α}
    (hdisj : Disjoint S I) (hcov : S ∪ I = Finset.univ)
    (hSc : S.card = 8) (hIc : I.card = 8)
    (hdegI : open scoped Classical in ∀ u ∈ I, 4 ≤ (S.filter (G.Adj u)).card)
    (hdegS_ub : open scoped Classical in ∀ x ∈ S, (I.filter (G.Adj x)).card ≤ 5)
    (hdegS_lb : open scoped Classical in ∀ x ∈ S, 1 ≤ (I.filter (G.Adj x)).card)
    (hdef : open scoped Classical in ∑ x ∈ S, (5 - (I.filter (G.Adj x)).card) ≤ 8)
    (hHall : open scoped Classical in ∀ X ⊆ S, 2 ≤ X.card → X.card < 8 →
      X.card + 1 ≤ (I.filter (fun u => ∃ x ∈ X, G.Adj x u)).card) :
    HasHamiltonianPath G := by
  classical
  by_cases hex1 : ∃ x₀ ∈ S, (I.filter (G.Adj x₀)).card = 1
  · obtain ⟨x₀, hx₀S, hx₀d⟩ := hex1
    exact biu_k4_m8_case1 hdisj hcov hSc hIc hdegI hdef hHall hx₀S hx₀d
  · have hdegS_ge2 : ∀ x ∈ S, 2 ≤ (I.filter (G.Adj x)).card := fun x hx => by
      have h1 := hdegS_lb x hx; by_contra hlt; exact hex1 ⟨x, hx, by omega⟩
    by_cases hex2 : ∃ x₁ ∈ S, (I.filter (G.Adj x₁)).card = 2
    · obtain ⟨x₁, hx₁S, hx₁d⟩ := hex2
      by_cases hex2' : ∃ x₂ ∈ S \ {x₁}, (I.filter (G.Adj x₂)).card = 2
      · obtain ⟨x₂, hx₂', hx₂d⟩ := hex2'
        have hx₂S := (Finset.mem_sdiff.mp hx₂').1
        have hx12 : x₁ ≠ x₂ := fun h => (Finset.mem_sdiff.mp hx₂').2 (Finset.mem_singleton.mpr h.symm)
        by_cases hdisjN : Disjoint (I.filter (G.Adj x₁)) (I.filter (G.Adj x₂))
        · exact biu_k4_m8_case2a_disj hdisj hcov hSc hIc hdegI hdegS_ge2 hdef hHall hx₁S hx₂S hx12 hx₁d hx₂d hdisjN
        · rw [Finset.not_disjoint_iff] at hdisjN
          obtain ⟨u₁, hu₁_1, hu₁_2⟩ := hdisjN
          exact biu_k4_m8_case2a_inter hdisj hcov hSc hIc hdegI hdegS_ge2 hdef hHall hx₁S hx₂S hx12 hx₁d hx₂d
            (Finset.mem_filter.mp hu₁_1).1 (Finset.mem_filter.mp hu₁_1).2 (Finset.mem_filter.mp hu₁_2).2
      · have hrest_ge3 : ∀ y ∈ S \ {x₁}, 3 ≤ (I.filter (G.Adj y)).card := fun y hy => by
          have h2 := hdegS_ge2 y (Finset.mem_sdiff.mp hy).1; by_contra hlt; exact hex2' ⟨y, hy, by omega⟩
        exact biu_k4_m8_case2b hdisj hcov hSc hIc hdegI hdef hHall hx₁S hx₁d hrest_ge3
    · have hdegS_ge3 : ∀ x ∈ S, 3 ≤ (I.filter (G.Adj x)).card := fun x hx => by
        have h2 := hdegS_ge2 x hx; by_contra hlt; exact hex2 ⟨x, hx, by omega⟩
      exact biu_k4_m8_minDegS_ge3 hdisj hcov hSc hIc hdegI hdegS_ge3 hdegS_ub hHall

/-- **BALANCED INDEPENDENT SET TRACEABILITY AT `(κ = 4, |I| = 8)` (ORDER 16)**:
For every connected WOWII #199 graph `G` (`|V| = 16`, `κ(G) = 4`) with an independent set `I`
of size `8` (and completely arbitrary induced subgraph on `V \ I`), `G` has a Hamiltonian path! -/
theorem wow199_traceable_of_balanced_indep_k4_m8 [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hk4 : vertexConnectivity G = 4)
    (I : Finset α) (hIind : G.IsIndepSet (I : Set α))
    (hbal : 2 * I.card = Fintype.card α) (hI8 : I.card = 8) :
    HasHamiltonianPath G := by
  classical
  obtain ⟨hdisj, hcov, hSc, hdegI, hdegS_ub, hdegS_lb, hdef, hHall⟩ :=
    biu_balanced_invariants G hconn hκ I hIind hbal (by omega) (by omega)
  rw [hk4] at hdegI hdegS_ub hdef
  rw [hI8] at hSc hdef hHall
  exact biu_balanced_indep_k4_m8 hdisj hcov hSc hI8 hdegI hdegS_ub hdegS_lb hdef hHall

/-! ### Section 5: Unified All-`κ` Balanced-Partition Theorem & Order-Threshold Transfers -/

/-- **UNIFIED ALL-`κ` EXTENDED BALANCED-PARTITION TRACEABILITY (`wow199_traceable_of_balanced_indep_extended`)**:
Combines `wow199_traceable_of_balanced_indep` with the Stage 6 breakthroughs at `(κ = 4, |I| = 8)`
and `(κ = 5, |I| = 9)`: every connected WOWII #199 graph with a balanced independent set `I`
(`2 * |I| = |V|`) and `κ ≤ 3 ∨ (κ = 4 ∧ |I| ≤ 8) ∨ (κ = 5 ∧ |I| ≤ 9) ∨ (6 ≤ κ ∧ |I| ≤ 2κ - 2)`
has a Hamiltonian path! -/
theorem wow199_traceable_of_balanced_indep_extended [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (I : Finset α) (hIind : G.IsIndepSet (I : Set α))
    (hbal : 2 * I.card = Fintype.card α)
    (hbound : vertexConnectivity G ≤ 3 ∨
      (vertexConnectivity G = 4 ∧ I.card ≤ 8) ∨
      (vertexConnectivity G = 5 ∧ I.card ≤ 9) ∨
      (6 ≤ vertexConnectivity G ∧ I.card ≤ 2 * vertexConnectivity G - 2)) :
    HasHamiltonianPath G := by
  rcases hbound with hk3 | ⟨hk4, hI8⟩ | ⟨hk5, hI9⟩ | ⟨hk6, hIhi⟩
  · exact wow199_traceable_of_balanced_indep G hconn hκ I hIind hbal (Or.inl hk3)
  · by_cases hI7 : I.card ≤ 7
    · exact wow199_traceable_of_balanced_indep G hconn hκ I hIind hbal (Or.inr (Or.inl ⟨hk4, hI7⟩))
    · exact wow199_traceable_of_balanced_indep_k4_m8 G hconn hκ hk4 I hIind hbal (by omega)
  · by_cases hI8 : I.card ≤ 8
    · exact wow199_traceable_of_balanced_indep G hconn hκ I hIind hbal (Or.inr (Or.inr ⟨by omega, by omega⟩))
    · exact wow199_traceable_of_balanced_indep_k5_m9 G hconn hκ hk5 I hIind hbal (by omega)
  · exact wow199_traceable_of_balanced_indep G hconn hκ I hIind hbal (Or.inr (Or.inr ⟨by omega, hIhi⟩))

/-- **ALL-`κ` ORDER-THRESHOLD TRANSFER `|V| ≤ 2κ + 7` FROM `α ≤ κ + 3`**:
For every `κ(G) ≥ 1`, any connected WOWII #199 graph with `|V| ≤ 2κ + 7` reduces cleanly to
the `α(G) ≤ κ + 3` regime via `wow199_traceable_of_card_le_two_kappa_add_six`, `universal_toughness`,
and `wow199_traceable_of_tight_scattering_one`. -/
theorem wow199_traceable_of_card_le_two_kappa_add_seven_of_alpha_le_add_three [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hcard : Fintype.card α ≤ 2 * vertexConnectivity G + 7)
    (halpha3 : (∀ I : Finset α, G.IsIndepSet (I : Set α) → I.card ≤ vertexConnectivity G + 3) →
      HasHamiltonianPath G) :
    HasHamiltonianPath G := by
  classical
  set k := vertexConnectivity G
  by_cases hk3 : k ≤ 3
  · exact biu_k_le_3_traceable G hconn hκ hk3
  · by_cases hle6 : Fintype.card α ≤ 2 * k + 6
    · exact wow199_traceable_of_card_le_two_kappa_add_six G hconn hκ hle6
    · by_cases hα : ∀ I : Finset α, G.IsIndepSet (I : Set α) → I.card ≤ k + 3
      · exact halpha3 hα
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
              by_contra hznotI; exact z.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hznotI⟩)
            exact (hIind hu₁ hzI (G.ne_of_adj huz) huz).elim
        have hcardI_le : I.card ≤ Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent := by
          change I.card ≤ Nat.card H.ConnectedComponent
          rw [Nat.card_eq_fintype_card, ← Fintype.card_coe I]
          exact Fintype.card_le_of_injective f hf_inj
        have hScard : S.card + I.card = Fintype.card α := by
          rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
            Finset.sdiff_union_of_subset (Finset.subset_univ I), Finset.card_univ]
        exact wow199_traceable_of_tight_scattering_one G hconn hκ I hIind (by omega) (by omega)

/-- **ALL-`κ` ORDER-THRESHOLD TRANSFER `|V| ≤ 2κ + 8` FROM `α ≤ κ + 3`**:
For every `κ(G) ≥ 1`, any connected WOWII #199 graph with `|V| ≤ 2κ + 8` reduces cleanly to
the `α(G) ≤ κ + 3` regime via the `+7` transfer, `universal_toughness`, and
`wow199_traceable_of_balanced_indep_extended`. -/
theorem wow199_traceable_of_card_le_two_kappa_add_eight_of_alpha_le_add_three [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hcard : Fintype.card α ≤ 2 * vertexConnectivity G + 8)
    (halpha3 : (∀ I : Finset α, G.IsIndepSet (I : Set α) → I.card ≤ vertexConnectivity G + 3) →
      HasHamiltonianPath G) :
    HasHamiltonianPath G := by
  classical
  set k := vertexConnectivity G
  by_cases hk3 : k ≤ 3
  · exact biu_k_le_3_traceable G hconn hκ hk3
  · by_cases hle7 : Fintype.card α ≤ 2 * k + 7
    · exact wow199_traceable_of_card_le_two_kappa_add_seven_of_alpha_le_add_three G hconn hκ hle7 halpha3
    · by_cases hα : ∀ I : Finset α, G.IsIndepSet (I : Set α) → I.card ≤ k + 3
      · exact halpha3 hα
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
              by_contra hznotI; exact z.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hznotI⟩)
            exact (hIind hu₁ hzI (G.ne_of_adj huz) huz).elim
        have hcardI_le : I.card ≤ Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent := by
          change I.card ≤ Nat.card H.ConnectedComponent
          rw [Nat.card_eq_fintype_card, ← Fintype.card_coe I]
          exact Fintype.card_le_of_injective f hf_inj
        have hScard : S.card + I.card = Fintype.card α := by
          rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
            Finset.sdiff_union_of_subset (Finset.subset_univ I), Finset.card_univ]
        have hIeq : I.card = k + 4 := by omega
        have hbal : 2 * I.card = Fintype.card α := by omega
        have hbound : k ≤ 3 ∨ (k = 4 ∧ I.card ≤ 8) ∨ (k = 5 ∧ I.card ≤ 9) ∨ (6 ≤ k ∧ I.card ≤ 2 * k - 2) := by
          by_cases hk4 : k = 4
          · exact Or.inr (Or.inl ⟨hk4, by omega⟩)
          · by_cases hk5 : k = 5
            · exact Or.inr (Or.inr (Or.inl ⟨hk5, by omega⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
        exact wow199_traceable_of_balanced_indep_extended G hconn hκ I hIind hbal hbound

end BalancedIndepUpgrades

end WOW199
