/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import WOW199.Defs
public import WOW199.SplitTraceable
public import WOW199.WoodallHopping

/-!
# Infinite All-`κ` Family of Non-Hamiltonian WOWII #199 Split Graphs (`κ ≥ 4`)

For every integer `k ≥ 4`, this file constructs an explicit connected split graph
`G_k = openNonHamSplitGraph k = (K_k, I_k)` on `3 * k + 3` vertices with:
- `|K_k| = 2 * k` (exact lower edge of the open clique regime `|K| ≥ 2κ`),
- `|I_k| = k + 3` (strictly above the Bigalke–Jung threshold `α ≤ κ + 2`),
- `vertexConnectivity G_k = k`,
- `largestInducedTreeSize G_k = k + 2` (exact WOWII Conjecture 199 equality `tree(G) - 2 = κ(G)`),
- `HasHamiltonianPath G_k` (traceable — indeed covered by `split_wow199_of_card_indep_le_kappa_add_three`),
- **`¬ G_k.IsHamiltonian`** (non-Hamiltonian!).

This proves that WOWII Conjecture 199 on split graphs is sharp for traceability and **cannot**
be strengthened to Hamiltonicity, even inside the open regime `|K| ≥ 2κ` and `α ≥ κ + 3`.
-/

@[expose] public section

namespace WOW199

open SimpleGraph

/-- Vertex type `Fin (2 * k) ⊕ Fin (k + 3)` of the open-regime non-Hamiltonian WOWII #199 split
graph `openNonHamSplitGraph k`. -/
abbrev OpenNonHamV (k : ℕ) := Fin (2 * k) ⊕ Fin (k + 3)

/-- Bipartite adjacency between clique vertex `i : Fin (2 * k)` and independent vertex
`j : Fin (k + 3)`:
- `j.val = k + 2` (`u*`) is adjacent to ALL of `K`,
- `j.val < k + 2` (`W`) is adjacent to `i` iff `i.val < k + 2`, `j.val ≠ i.val`, and
  `j.val ≠ (i.val + 1) % (k + 2)`. -/
def openNonHamBip (k : ℕ) (i : Fin (2 * k)) (j : Fin (k + 3)) : Prop :=
  j.val = k + 2 ∨ (i.val < k + 2 ∧ j.val < k + 2 ∧ j.val ≠ i.val ∧ j.val ≠ (i.val + 1) % (k + 2))

instance (k : ℕ) : DecidableRel (openNonHamBip k) := fun i j => by
  unfold openNonHamBip; infer_instance

/-- Explicit open-regime non-Hamiltonian WOWII #199 split graph `G_k` (`k ≥ 4`). -/
def openNonHamSplitGraph (k : ℕ) : SimpleGraph (OpenNonHamV k) where
  Adj u v := match u, v with
    | Sum.inl i₁, Sum.inl i₂ => i₁ ≠ i₂
    | Sum.inl i, Sum.inr j => openNonHamBip k i j
    | Sum.inr j, Sum.inl i => openNonHamBip k i j
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun u v h => by cases u <;> cases v <;> first | exact h.symm | exact h⟩
  loopless := ⟨fun u h => by cases u with | inl i => exact h rfl | inr _ => exact h⟩

/-- Clique `K` and independent set `I` of `openNonHamSplitGraph k`. -/
def openNonHamK (k : ℕ) : Finset (OpenNonHamV k) := Finset.univ.image Sum.inl
def openNonHamI (k : ℕ) : Finset (OpenNonHamV k) := Finset.univ.image Sum.inr

lemma openNonHamSplitGraph_isSplit (k : ℕ) :
    IsSplitGraph (openNonHamSplitGraph k) (openNonHamK k) (openNonHamI k) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro v hvK hvI
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hvK
    obtain ⟨_, _, h⟩ := Finset.mem_image.mp hvI
    exact Sum.inr_ne_inl h
  · ext v
    simp only [openNonHamK, openNonHamI, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and, iff_true]
    cases v with
    | inl i => exact Or.inl ⟨i, rfl⟩
    | inr j => exact Or.inr ⟨j, rfl⟩
  · intro a ha b hb hab
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp hb
    exact fun h => hab (congrArg Sum.inl h)
  · intro a ha b hb _
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hb
    exact id

lemma openNonHamK_card (k : ℕ) : (openNonHamK k).card = 2 * k := by
  simp [openNonHamK, Finset.card_image_of_injective _ Sum.inl_injective]

lemma openNonHamI_card (k : ℕ) : (openNonHamI k).card = k + 3 := by
  simp [openNonHamI, Finset.card_image_of_injective _ Sum.inr_injective]

/-- Exact neighborhood size in `K` for every `j : Fin (k + 3)` when `4 ≤ k`. -/
private lemma openNonHam_col_deg {k : ℕ} (hk4 : 4 ≤ k) (j : Fin (k + 3)) :
    open scoped Classical in
    ((openNonHamK k).filter ((openNonHamSplitGraph k).Adj (Sum.inr j))).card =
      if j.val = k + 2 then 2 * k else k := by
  classical
  have hbij : ((openNonHamK k).filter ((openNonHamSplitGraph k).Adj (Sum.inr j))).card =
      (Finset.univ.filter (fun i : Fin (2 * k) => openNonHamBip k i j)).card := by
    refine Finset.card_bij (fun x _ => match x with | Sum.inl i => i | Sum.inr _ => ⟨0, by omega⟩)
      (fun x hx => ?_) (fun a ha b hb hab => ?_) (fun i hi => ?_)
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hx).2⟩
    · obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ha).1
      obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hb).1
      exact congrArg Sum.inl hab
    · exact ⟨Sum.inl i, Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, (Finset.mem_filter.mp hi).2⟩, rfl⟩
  rw [hbij]
  split_ifs with hj
  · have heq : Finset.univ.filter (fun i : Fin (2 * k) => openNonHamBip k i j) = Finset.univ := by
      ext i; simp [openNonHamBip, hj]
    rw [heq, Finset.card_univ, Fintype.card_fin]
  · have hjlt : j.val < k + 2 := by omega
    -- Those `i : Fin (2 * k)` with `i.val < k + 2` minus the 2 forbidden indices `i₁ = j.val` and
    -- `i₂ = (j.val + k + 1) % (k + 2)`!
    let Xfin : Finset (Fin (2 * k)) := Finset.univ.filter (fun i => i.val < k + 2)
    have hXcard : Xfin.card = k + 2 := by
      refine Finset.card_bij (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin (k + 2)))
        (fun i hi => Finset.mem_univ _)
        (fun a ha b hb hab => Fin.ext (Fin.mk.inj hab))
        (fun m _ => ⟨⟨m.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.isLt⟩, rfl⟩)
        |>.trans (by simp)
    let f1 : Fin (2 * k) := ⟨j.val, by omega⟩
    let f2 : Fin (2 * k) := ⟨(j.val + k + 1) % (k + 2), by have := Nat.mod_lt (j.val + k + 1) (by omega : 0 < k + 2); omega⟩
    have hf1X : f1 ∈ Xfin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjlt⟩
    have hf2X : f2 ∈ Xfin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.mod_lt _ (by omega)⟩
    have hf12 : f1 ≠ f2 := by
      intro h
      have hv : j.val = (j.val + k + 1) % (k + 2) := congrArg Fin.val h
      by_cases h0 : j.val = 0
      · rw [h0] at hv; simp only [Nat.zero_add] at hv
        rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
      · have hmod : (j.val + k + 1) % (k + 2) = j.val - 1 := by
          rw [show j.val + k + 1 = (j.val - 1) + (k + 2) by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        omega
    have heq : Finset.univ.filter (fun i : Fin (2 * k) => openNonHamBip k i j) =
        (Xfin.erase f1).erase f2 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, openNonHamBip, hj, false_or,
        Finset.mem_erase, Xfin, f1, f2]
      constructor
      · rintro ⟨hi, _, hne1, hne2⟩
        refine ⟨?_, ?_, hi⟩
        · intro heq2; apply hne2
          have hval : i.val = (j.val + k + 1) % (k + 2) := congrArg Fin.val heq2
          rw [hval, Nat.mod_add_mod, show j.val + k + 1 + 1 = j.val + (k + 2) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hjlt]
        · intro heq1; exact hne1 (congrArg Fin.val heq1).symm
      · rintro ⟨hne2, hne1, hi⟩
        refine ⟨hi, hjlt, fun h => hne1 (Fin.ext h.symm), fun h => hne2 (Fin.ext ?_)⟩
        have h1 : (j.val + k + 1) % (k + 2) = ((i.val + 1) % (k + 2) + k + 1) % (k + 2) := by
          rw [h]
        rw [Nat.add_assoc ((i.val + 1) % (k + 2)) k 1, Nat.mod_add_mod, ← Nat.add_assoc,
          show i.val + 1 + k + 1 = i.val + (k + 2) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hi] at h1
        exact h1.symm
    rw [heq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hf12.symm, hf2X⟩),
      Finset.card_erase_of_mem hf1X, hXcard]
    omega

/-- Exact neighborhood size in `I` for every `i : Fin (2 * k)` when `4 ≤ k`. -/
private lemma openNonHam_row_deg {k : ℕ} (hk4 : 4 ≤ k) (i : Fin (2 * k)) :
    open scoped Classical in
    ((openNonHamI k).filter ((openNonHamSplitGraph k).Adj (Sum.inl i))).card =
      if i.val < k + 2 then k + 1 else 1 := by
  classical
  have hbij : ((openNonHamI k).filter ((openNonHamSplitGraph k).Adj (Sum.inl i))).card =
      (Finset.univ.filter (fun j : Fin (k + 3) => openNonHamBip k i j)).card := by
    refine Finset.card_bij (fun x _ => match x with | Sum.inr j => j | Sum.inl _ => ⟨0, by omega⟩)
      (fun x hx => ?_) (fun a ha b hb hab => ?_) (fun j hj => ?_)
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hx).2⟩
    · obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ha).1
      obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hb).1
      exact congrArg Sum.inr hab
    · exact ⟨Sum.inr j, Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, (Finset.mem_filter.mp hj).2⟩, rfl⟩
  rw [hbij]
  split_ifs with hi
  · let g1 : Fin (k + 3) := ⟨i.val, by omega⟩
    let g2 : Fin (k + 3) := ⟨(i.val + 1) % (k + 2), by have := Nat.mod_lt (i.val + 1) (by omega : 0 < k + 2); omega⟩
    have hg12 : g1 ≠ g2 := by
      intro h
      have hv : i.val = (i.val + 1) % (k + 2) := congrArg Fin.val h
      by_cases h1 : i.val + 1 < k + 2
      · rw [Nat.mod_eq_of_lt h1] at hv; omega
      · rw [show i.val + 1 = k + 2 by omega, Nat.mod_self] at hv; omega
    have heq : Finset.univ.filter (fun j : Fin (k + 3) => openNonHamBip k i j) =
        ((Finset.univ : Finset (Fin (k + 3))).erase g1).erase g2 := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, openNonHamBip, hi,
        Finset.mem_erase, g1, g2]
      constructor
      · rintro (hj_last | ⟨_, hne1, hne2⟩)
        · refine ⟨fun h => ?_, fun h => ?_⟩
          · have : (i.val + 1) % (k + 2) = k + 2 := (congrArg Fin.val h).symm.trans hj_last
            have := Nat.mod_lt (i.val + 1) (by omega : 0 < k + 2); omega
          · have : i.val = k + 2 := (congrArg Fin.val h).symm.trans hj_last; omega
        · exact ⟨fun h => hne2 (congrArg Fin.val h), fun h => hne1 (congrArg Fin.val h)⟩
      · rintro ⟨hne2, hne1⟩
        by_cases hj_last : j.val = k + 2
        · exact Or.inl hj_last
        · exact Or.inr ⟨by omega, fun h => hne1 (Fin.ext h), fun h => hne2 (Fin.ext h)⟩
    rw [heq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hg12.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  · let ustar : Fin (k + 3) := ⟨k + 2, by omega⟩
    have heq : Finset.univ.filter (fun j : Fin (k + 3) => openNonHamBip k i j) = {ustar} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, openNonHamBip, hi, false_and, or_false,
        Finset.mem_singleton, ustar]
      exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    rw [heq, Finset.card_singleton]

/-- `openNonHamSplitGraph k` is connected with exact vertex connectivity `k` (`4 ≤ k`). -/
theorem openNonHamSplitGraph_connected_and_kappa {k : ℕ} (hk4 : 4 ≤ k) :
    (openNonHamSplitGraph k).Connected ∧ vertexConnectivity (openNonHamSplitGraph k) = k := by
  classical
  have hS := openNonHamSplitGraph_isSplit k
  have hKcard := openNonHamK_card k
  have hIcard := openNonHamI_card k
  have : Nontrivial (OpenNonHamV k) := Fintype.one_lt_card_iff_nontrivial.mp (by
    simp [OpenNonHamV]; omega)
  have hdeg : ∀ u ∈ openNonHamI k,
      k ≤ ((openNonHamK k).filter ((openNonHamSplitGraph k).Adj u)).card := by
    intro u hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
    rw [openNonHam_col_deg hk4 j]
    split_ifs <;> omega
  -- Prove connectivity and `k ≤ κ` directly via cutset connectivity!
  have hconn_cut : ∀ S : Finset (OpenNonHamV k), S.card < k →
      ((openNonHamSplitGraph k).induce ((S : Set (OpenNonHamV k))ᶜ)).Connected := by
    intro S hSlt
    have hKrem : ((openNonHamK k) \ S).Nonempty := by
      rw [← Finset.card_pos]
      have := Finset.le_card_sdiff S (openNonHamK k); omega
    obtain ⟨x₀, hx₀⟩ := hKrem
    have hx₀K : x₀ ∈ openNonHamK k := (Finset.mem_sdiff.mp hx₀).1
    have hx₀S : x₀ ∉ S := (Finset.mem_sdiff.mp hx₀).2
    have : Nonempty ↥((S : Set (OpenNonHamV k))ᶜ) := ⟨⟨x₀, hx₀S⟩⟩
    refine ⟨fun a b => ?_⟩
    have hreach : ∀ v : ↥((S : Set (OpenNonHamV k))ᶜ),
        ((openNonHamSplitGraph k).induce ((S : Set (OpenNonHamV k))ᶜ)).Reachable ⟨x₀, hx₀S⟩ v := by
      intro v
      rcases hS.mem_K_or_I v.1 with hvK | hvI
      · by_cases hveq : v.1 = x₀
        · have h : (⟨x₀, hx₀S⟩ : ↥((S : Set (OpenNonHamV k))ᶜ)) = v := Subtype.ext hveq.symm
          exact h ▸ SimpleGraph.Reachable.refl _
        · exact SimpleGraph.Adj.reachable (hS.clique hx₀K hvK (Ne.symm hveq))
      · have hnb : (((openNonHamK k).filter ((openNonHamSplitGraph k).Adj v.1)) \ S).Nonempty := by
          rw [← Finset.card_pos]
          have h1 := hdeg v.1 hvI
          have h2 := Finset.le_card_sdiff S ((openNonHamK k).filter ((openNonHamSplitGraph k).Adj v.1))
          omega
        obtain ⟨y, hy⟩ := hnb
        have hyK : y ∈ openNonHamK k := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).1
        have hvy := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).2
        have hyS : y ∉ S := (Finset.mem_sdiff.mp hy).2
        have hxy : ((openNonHamSplitGraph k).induce ((S : Set (OpenNonHamV k))ᶜ)).Reachable
            ⟨x₀, hx₀S⟩ ⟨y, hyS⟩ := by
          by_cases hyeq : y = x₀
          · have h : (⟨x₀, hx₀S⟩ : ↥((S : Set (OpenNonHamV k))ᶜ)) = ⟨y, hyS⟩ := Subtype.ext hyeq.symm
            exact h ▸ SimpleGraph.Reachable.refl _
          · exact SimpleGraph.Adj.reachable (hS.clique hx₀K hyK (Ne.symm hyeq))
        exact hxy.trans (SimpleGraph.Adj.reachable hvy.symm)
    exact (hreach a).symm.trans (hreach b)
  have hconn : (openNonHamSplitGraph k).Connected := by
    have h0 := hconn_cut ∅ (by simp; omega)
    rw [Finset.coe_empty, Set.compl_empty] at h0
    exact (openNonHamSplitGraph k).induceUnivIso.connected_iff.mp h0
  have hκ_ge : k ≤ vertexConnectivity (openNonHamSplitGraph k) := by
    refine card_le_vertexConnectivity_of_forall_connected (by simp [OpenNonHamV]; omega) hconn_cut
  have hκ_le : vertexConnectivity (openNonHamSplitGraph k) ≤ k := by
    let u0 : OpenNonHamV k := Sum.inr ⟨0, by omega⟩
    have hu0I : u0 ∈ openNonHamI k := Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
    have hle := split_vertexConnectivity_le_deg hS (by omega) hu0I
    have hdeg0 := openNonHam_col_deg hk4 ⟨0, by omega⟩
    have hne : (0 : ℕ) ≠ k + 2 := by omega
    simp only [hne, ↓reduceIte] at hdeg0
    dsimp only [u0] at hle
    omega
  exact ⟨hconn, by omega⟩

/-- Helper: an acyclic graph contains no triangle `a - b - c - a`. -/
private lemma not_triangle_of_isAcyclic {V : Type*} {H : SimpleGraph V} (hA : H.IsAcyclic)
    {a b c : V} (hab : H.Adj a b) (hbc : H.Adj b c) (hca : H.Adj c a) : False := by
  have h3 : (Walk.cons hab (Walk.cons hbc (Walk.cons hca Walk.nil))).IsCycle := by
    refine ⟨⟨?_, by simp⟩, ?_⟩
    · rw [Walk.isTrail_def]
      simp [hab.ne, hab.ne.symm, hbc.ne, hca.ne, hca.ne.symm]
    · simp [hab.ne.symm, hbc.ne, hca.ne]
  exact hA _ h3

/-- Exact largest induced tree size of `openNonHamSplitGraph k` is `k + 2` (`4 ≤ k`). -/
theorem openNonHamSplitGraph_tree {k : ℕ} (hk4 : 4 ≤ k) :
    largestInducedTreeSize (openNonHamSplitGraph k) = k + 2 := by
  classical
  set G := openNonHamSplitGraph k
  have hS := openNonHamSplitGraph_isSplit k
  -- Lower bound `k + 2 ≤ tree(G)`: star centered at `Sum.inl 0`!
  have hlb : k + 2 ≤ largestInducedTreeSize G := by
    let c : OpenNonHamV k := Sum.inl ⟨0, by omega⟩
    let L : Finset (OpenNonHamV k) := (openNonHamI k).filter (G.Adj c)
    have hLcard : L.card = k + 1 := by
      have h := openNonHam_row_deg hk4 ⟨0, by omega⟩
      have hlt : (0 : ℕ) < k + 2 := by omega
      simp only [hlt, ↓reduceIte] at h
      exact h
    have hle := card_add_one_le_largestInducedTreeSize_of_star (G := G) c L
      (fun v hv => (Finset.mem_filter.mp hv).2)
      (hS.indep.mono (by intro v hv; exact (Finset.mem_filter.mp hv).1))
    omega
  -- Upper bound `tree(G) ≤ k + 2`: every induced tree `T` has `|T ∩ K| ≤ 2`!
  have hub : largestInducedTreeSize G ≤ k + 2 := by
    unfold largestInducedTreeSize
    by_cases hne : {n : ℕ | ∃ s : Finset (OpenNonHamV k), s.card = n ∧
        (G.induce (s : Set (OpenNonHamV k))).IsTree}.Nonempty
    swap
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]; simp
    refine csSup_le hne (fun n hn => ?_)
    obtain ⟨T, rfl, hT⟩ := hn
    let TK := T ∩ openNonHamK k
    let TI := T ∩ openNonHamI k
    have hTpart : T.card = TK.card + TI.card := by
      have hdisj : Disjoint TK TI := hS.disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
      have hun : TK ∪ TI = T := by
        ext v; simp only [TK, TI, Finset.mem_union, Finset.mem_inter]
        exact ⟨fun h => h.elim And.left And.left, fun hv => (hS.mem_K_or_I v).imp (And.intro hv) (And.intro hv)⟩
      rw [← hun, Finset.card_union_of_disjoint hdisj]
    -- `TK.card ≤ 2` (3 vertices of clique `K` would form a triangle inside `T`, impossible in a tree!).
    have hTK_le2 : TK.card ≤ 2 := by
      by_contra hgt
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < TK.card)
      obtain ⟨c, hc⟩ := Finset.card_pos.mp (by
        have h1 : ((TK.erase a).erase b).card = TK.card - 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb⟩),
            Finset.card_erase_of_mem ha]
          omega
        omega : 0 < ((TK.erase a).erase b).card)
      have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
      have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
      have hcTK : c ∈ TK := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2
      have haT : a ∈ T := (Finset.mem_inter.mp ha).1
      have hbT : b ∈ T := (Finset.mem_inter.mp hb).1
      have hcT : c ∈ T := (Finset.mem_inter.mp hcTK).1
      have hab_adj : (G.induce (T : Set (OpenNonHamV k))).Adj ⟨a, haT⟩ ⟨b, hbT⟩ :=
        hS.clique (Finset.mem_inter.mp ha).2 (Finset.mem_inter.mp hb).2 hab
      have hbc_adj : (G.induce (T : Set (OpenNonHamV k))).Adj ⟨b, hbT⟩ ⟨c, hcT⟩ :=
        hS.clique (Finset.mem_inter.mp hb).2 (Finset.mem_inter.mp hcTK).2 hcb.symm
      have hca_adj : (G.induce (T : Set (OpenNonHamV k))).Adj ⟨c, hcT⟩ ⟨a, haT⟩ :=
        hS.clique (Finset.mem_inter.mp hcTK).2 (Finset.mem_inter.mp ha).2 hca
      exact not_triangle_of_isAcyclic hT.isAcyclic hab_adj hbc_adj hca_adj
    -- Case split on `TK.card ∈ {0, 1, 2}`:
    by_cases hTK0 : TK.card = 0
    · -- `T ⊆ I`: independent + connected => `T.card ≤ 1`!
      have hTI_le1 : TI.card ≤ 1 := by
        by_contra hgt
        obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < TI.card)
        obtain ⟨p⟩ := hT.connected ⟨u, (Finset.mem_inter.mp hu).1⟩ ⟨v, (Finset.mem_inter.mp hv).1⟩
        cases p with
        | nil => exact huv rfl
        | @cons _ w _ huw _ =>
          have huw' : G.Adj u w.1 := huw
          have hwI : w.1 ∈ openNonHamI k := by
            rcases hS.mem_K_or_I w.1 with hwK | hwI
            · exact absurd (Finset.card_pos.mpr ⟨w.1, show w.1 ∈ TK from Finset.mem_inter.mpr ⟨w.2, hwK⟩⟩) (by omega)
            · exact hwI
          exact hS.indep (Finset.mem_inter.mp hu).2 hwI huw'.ne huw'
      omega
    · by_cases hTK1 : TK.card = 1
      · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hTK1
        have hxTK : x ∈ TK := hx ▸ Finset.mem_singleton_self x
        have hxT : x ∈ T := (Finset.mem_inter.mp hxTK).1
        have hxK : x ∈ openNonHamK k := (Finset.mem_inter.mp hxTK).2
        -- Every `u ∈ TI` must be adjacent to `x`!
        have hTI_sub : TI ⊆ (openNonHamI k).filter (G.Adj x) := by
          intro u hu
          have huT : u ∈ T := (Finset.mem_inter.mp hu).1
          have huI : u ∈ openNonHamI k := (Finset.mem_inter.mp hu).2
          refine Finset.mem_filter.mpr ⟨huI, ?_⟩
          obtain ⟨p⟩ := hT.connected ⟨u, huT⟩ ⟨x, hxT⟩
          cases p with
          | nil => exact (hS.not_mem_I_of_mem_K hxK huI).elim
          | @cons _ w _ huw _ =>
            have huw' : G.Adj u w.1 := huw
            rcases hS.mem_K_or_I w.1 with hwK | hwI
            · have hw_eq : w.1 = x := Finset.mem_singleton.mp (hx ▸ Finset.mem_inter.mpr ⟨w.2, hwK⟩)
              exact (hw_eq ▸ huw').symm
            · exact (hS.indep huI hwI huw'.ne huw').elim
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxK
        have hdeg : ((openNonHamI k).filter (G.Adj (Sum.inl i))).card =
            if i.val < k + 2 then k + 1 else 1 := openNonHam_row_deg hk4 i
        have hle := Finset.card_le_card hTI_sub
        split_ifs at hdeg <;> omega
      · -- `TK.card = 2`: say `TK = {x, y}` (`x ≠ y`).
        have hTK2 : TK.card = 2 := by omega
        obtain ⟨x, y, hxy, hTKeq⟩ := Finset.card_eq_two.mp hTK2
        have hxTK : x ∈ TK := hTKeq ▸ Finset.mem_insert_self x {y}
        have hyTK : y ∈ TK := hTKeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
        have hxT : x ∈ T := (Finset.mem_inter.mp hxTK).1
        have hyT : y ∈ T := (Finset.mem_inter.mp hyTK).1
        have hxK : x ∈ openNonHamK k := (Finset.mem_inter.mp hxTK).2
        have hyK : y ∈ openNonHamK k := (Finset.mem_inter.mp hyTK).2
        -- Every `u ∈ TI` lies in `(N_I(x) \ N_I(y)) ∪ (N_I(y) \ N_I(x))`!
        have hTI_sub : TI ⊆ ((openNonHamI k).filter (G.Adj x) \ (openNonHamI k).filter (G.Adj y)) ∪
            ((openNonHamI k).filter (G.Adj y) \ (openNonHamI k).filter (G.Adj x)) := by
          intro u hu
          have huT : u ∈ T := (Finset.mem_inter.mp hu).1
          have huI : u ∈ openNonHamI k := (Finset.mem_inter.mp hu).2
          have hnot_both : ¬(G.Adj x u ∧ G.Adj y u) := by
            rintro ⟨hxu, hyu⟩
            have hxy_ind : (G.induce (T : Set (OpenNonHamV k))).Adj ⟨x, hxT⟩ ⟨y, hyT⟩ :=
              hS.clique hxK hyK hxy
            have hyu_ind : (G.induce (T : Set (OpenNonHamV k))).Adj ⟨y, hyT⟩ ⟨u, huT⟩ := hyu
            have hux_ind : (G.induce (T : Set (OpenNonHamV k))).Adj ⟨u, huT⟩ ⟨x, hxT⟩ := hxu.symm
            exact not_triangle_of_isAcyclic hT.isAcyclic hxy_ind hyu_ind hux_ind
          have hex_adj : G.Adj x u ∨ G.Adj y u := by
            obtain ⟨p⟩ := hT.connected ⟨u, huT⟩ ⟨x, hxT⟩
            cases p with
            | nil => exact (hS.not_mem_I_of_mem_K hxK huI).elim
            | @cons _ w _ huw _ =>
              have huw' : G.Adj u w.1 := huw
              rcases hS.mem_K_or_I w.1 with hwK | hwI
              · have hwTK : w.1 ∈ ({x, y} : Finset _) := hTKeq ▸ Finset.mem_inter.mpr ⟨w.2, hwK⟩
                simp only [Finset.mem_insert, Finset.mem_singleton] at hwTK
                rcases hwTK with rfl | rfl
                · exact Or.inl huw'.symm
                · exact Or.inr huw'.symm
              · exact (hS.indep huI hwI huw'.ne huw').elim
          rcases hex_adj with hxu | hyu
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
              ⟨Finset.mem_filter.mpr ⟨huI, hxu⟩, fun h => hnot_both ⟨hxu, (Finset.mem_filter.mp h).2⟩⟩)
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
              ⟨Finset.mem_filter.mpr ⟨huI, hyu⟩, fun h => hnot_both ⟨(Finset.mem_filter.mp h).2, hyu⟩⟩)
        -- Bound symmetric difference `|N_I(x) \ N_I(y)| + |N_I(y) \ N_I(x)| ≤ k`!
        obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hxK
        obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp hyK
        have hsd_le : (((openNonHamI k).filter (G.Adj (Sum.inl i₁))) \
              ((openNonHamI k).filter (G.Adj (Sum.inl i₂)))).card +
            (((openNonHamI k).filter (G.Adj (Sum.inl i₂))) \
              ((openNonHamI k).filter (G.Adj (Sum.inl i₁)))).card ≤ k := by
          let ustar : OpenNonHamV k := Sum.inr ⟨k + 2, by omega⟩
          have hustarI : ustar ∈ openNonHamI k := Finset.mem_image.mpr ⟨⟨k + 2, by omega⟩, Finset.mem_univ _, rfl⟩
          have hustar1 : ustar ∈ (openNonHamI k).filter (G.Adj (Sum.inl i₁)) :=
            Finset.mem_filter.mpr ⟨hustarI, Or.inl rfl⟩
          have hustar2 : ustar ∈ (openNonHamI k).filter (G.Adj (Sum.inl i₂)) :=
            Finset.mem_filter.mpr ⟨hustarI, Or.inl rfl⟩
          by_cases h1 : i₁.val < k + 2 <;> by_cases h2 : i₂.val < k + 2
          · -- Both in `X`: each misses only 2 elements of `I`, so each sdiff has size `≤ 2`!
            have hle1 : (((openNonHamI k).filter (G.Adj (Sum.inl i₁))) \
                ((openNonHamI k).filter (G.Adj (Sum.inl i₂)))).card ≤ 2 := by
              have hsub : ((openNonHamI k).filter (G.Adj (Sum.inl i₁))) \
                  ((openNonHamI k).filter (G.Adj (Sum.inl i₂))) ⊆
                  (openNonHamI k) \ ((openNonHamI k).filter (G.Adj (Sum.inl i₂))) :=
                Finset.sdiff_subset_sdiff (Finset.filter_subset _ _) Finset.Subset.rfl
              have hle := Finset.card_le_card hsub
              rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), openNonHamI_card,
                openNonHam_row_deg hk4 i₂] at hle
              simp only [h2, ↓reduceIte] at hle
              omega
            have hle2 : (((openNonHamI k).filter (G.Adj (Sum.inl i₂))) \
                ((openNonHamI k).filter (G.Adj (Sum.inl i₁)))).card ≤ 2 := by
              have hsub : ((openNonHamI k).filter (G.Adj (Sum.inl i₂))) \
                  ((openNonHamI k).filter (G.Adj (Sum.inl i₁))) ⊆
                  (openNonHamI k) \ ((openNonHamI k).filter (G.Adj (Sum.inl i₁))) :=
                Finset.sdiff_subset_sdiff (Finset.filter_subset _ _) Finset.Subset.rfl
              have hle := Finset.card_le_card hsub
              rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), openNonHamI_card,
                openNonHam_row_deg hk4 i₁] at hle
              simp only [h1, ↓reduceIte] at hle
              omega
            omega
          · -- `i₁ ∈ X`, `i₂ ∈ P`: `N_I(i₂) = {u*} ⊆ N_I(i₁)`!
            have h2eq : (openNonHamI k).filter (G.Adj (Sum.inl i₂)) = {ustar} := by
              obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (by rw [openNonHam_row_deg hk4 i₂]; simp only [h2, ↓reduceIte])
              have hz' := hz ▸ hustar2
              rw [hz, Finset.mem_singleton.mp hz']
            have h12 : (((openNonHamI k).filter (G.Adj (Sum.inl i₁))) \
                ((openNonHamI k).filter (G.Adj (Sum.inl i₂)))).card = k := by
              rw [h2eq, Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hustar1,
                openNonHam_row_deg hk4 i₁]
              simp only [h1, ↓reduceIte]; omega
            have h21 : (((openNonHamI k).filter (G.Adj (Sum.inl i₂))) \
                ((openNonHamI k).filter (G.Adj (Sum.inl i₁)))).card = 0 := by
              rw [h2eq, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset, Finset.singleton_subset_iff]
              exact hustar1
            omega
          · -- `i₁ ∈ P`, `i₂ ∈ X`: symmetric!
            have h1eq : (openNonHamI k).filter (G.Adj (Sum.inl i₁)) = {ustar} := by
              obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (by rw [openNonHam_row_deg hk4 i₁]; simp only [h1, ↓reduceIte])
              have hz' := hz ▸ hustar1
              rw [hz, Finset.mem_singleton.mp hz']
            have h21 : (((openNonHamI k).filter (G.Adj (Sum.inl i₂))) \
                ((openNonHamI k).filter (G.Adj (Sum.inl i₁)))).card = k := by
              rw [h1eq, Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hustar2,
                openNonHam_row_deg hk4 i₂]
              simp only [h2, ↓reduceIte]; omega
            have h12 : (((openNonHamI k).filter (G.Adj (Sum.inl i₁))) \
                ((openNonHamI k).filter (G.Adj (Sum.inl i₂)))).card = 0 := by
              rw [h1eq, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset, Finset.singleton_subset_iff]
              exact hustar2
            omega
          · -- Both in `P`: `N_I(i₁) = {u*} = N_I(i₂)`!
            have h1eq : (openNonHamI k).filter (G.Adj (Sum.inl i₁)) = {ustar} := by
              obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (by rw [openNonHam_row_deg hk4 i₁]; simp only [h1, ↓reduceIte])
              have hz1 : ustar = z := Finset.mem_singleton.mp (hz ▸ hustar1)
              rw [hz, hz1]
            have h2eq : (openNonHamI k).filter (G.Adj (Sum.inl i₂)) = {ustar} := by
              obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (by rw [openNonHam_row_deg hk4 i₂]; simp only [h2, ↓reduceIte])
              have hz2 : ustar = z := Finset.mem_singleton.mp (hz ▸ hustar2)
              rw [hz, hz2]
            rw [h1eq, h2eq]; simp
        have hTI_le := le_trans (Finset.card_le_card hTI_sub) (Finset.card_union_le _ _)
        omega
  omega

/-- `openNonHamSplitGraph k` IS **traceable** (`HasHamiltonianPath`) for every `k ≥ 4`:
explicitly constructed as `[p₀, u*, p₁, ..., p_{k-3}] ++ [x₀, w₃, x₁, w₄, ..., x_{k+1}, w₂]`! -/
theorem openNonHamSplitGraph_traceable {k : ℕ} (hk4 : 4 ≤ k) :
    HasHamiltonianPath (openNonHamSplitGraph k) := by
  set G := openNonHamSplitGraph k
  let p0 : OpenNonHamV k := Sum.inl ⟨k + 2, by omega⟩
  let ustar : OpenNonHamV k := Sum.inr ⟨k + 2, by omega⟩
  let prem : List (OpenNonHamV k) :=
    (List.finRange (k - 3)).map (fun t => Sum.inl ⟨k + 3 + t.val, by omega⟩)
  let altPair : ℕ → List (OpenNonHamV k) := fun t =>
    [Sum.inl ⟨t % (k + 2), by have := Nat.mod_lt t (by omega : 0 < k + 2); omega⟩,
     Sum.inr ⟨(t + 3) % (k + 2), by have := Nat.mod_lt (t + 3) (by omega : 0 < k + 2); omega⟩]
  let alt : List (OpenNonHamV k) := (List.range (k + 2)).flatMap altPair
  let H : List (OpenNonHamV k) := [p0, ustar] ++ prem ++ alt
  -- Check `H.length = 3 * k + 3 = Fintype.card (OpenNonHamV k)` and coverage (hence `Nodup`!).
  have hHlen : H.length = Fintype.card (OpenNonHamV k) := by
    simp only [H, prem, alt, altPair, List.length_append, List.length_cons, List.length_nil,
      List.length_map, List.length_finRange, List.length_range, List.length_flatMap,
      List.map_const', List.sum_replicate, smul_eq_mul,
      OpenNonHamV, Fintype.card_sum, Fintype.card_fin]
    omega
  have hHcov : ∀ v : OpenNonHamV k, v ∈ H := by
    intro v
    simp only [H, prem, alt, altPair, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_finRange, true_and, List.mem_range, List.mem_flatMap]
    cases v with
    | inl i =>
      by_cases hi : i.val < k + 2
      · exact Or.inr ⟨i.val, hi, Or.inl (congrArg Sum.inl (Fin.ext (Nat.mod_eq_of_lt hi).symm))⟩
      · by_cases hi0 : i.val = k + 2
        · exact Or.inl (Or.inl (Or.inl (congrArg Sum.inl (Fin.ext hi0))))
        · refine Or.inl (Or.inr ⟨⟨i.val - (k + 3), by omega⟩, congrArg Sum.inl (Fin.ext (by dsimp; omega))⟩)
    | inr j =>
      by_cases hj : j.val = k + 2
      · exact Or.inl (Or.inl (Or.inr (congrArg Sum.inr (Fin.ext hj))))
      · have hjlt : j.val < k + 2 := by omega
        let t := (j.val + k - 1) % (k + 2)
        have htlt : t < k + 2 := Nat.mod_lt _ (by omega)
        refine Or.inr ⟨t, htlt, Or.inr (congrArg Sum.inr (Fin.ext ?_))⟩
        simp only [t, Nat.mod_add_mod]
        rw [show j.val + k - 1 + 3 = j.val + (k + 2) by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hjlt]
  have hHnd : H.Nodup := by
    have huniv : H.toFinset = Finset.univ := by ext v; simp [hHcov v]
    have hlen_d : H.dedup.length = H.length := by
      rw [← List.card_toFinset, huniv, Finset.card_univ, hHlen]
    exact ((List.dedup_sublist H).eq_of_length hlen_d) ▸ List.nodup_dedup H
  -- Verify `H.IsChain G.Adj`!
  have halt_ch : ∀ m : ℕ, m ≤ k + 2 →
      let A := (List.range m).flatMap altPair
      A.IsChain G.Adj ∧ (∀ hA : A ≠ [], 0 < m → A.head hA = Sum.inl ⟨0, by omega⟩) := by
    intro m
    induction m with
    | zero => intro _; exact ⟨List.isChain_nil, fun h => (h rfl).elim⟩
    | succ m ih =>
      intro hm
      obtain ⟨ih_ch, ih_hd⟩ := ih (by omega)
      have hA_eq : (List.range (m + 1)).flatMap altPair =
          (List.range m).flatMap altPair ++ altPair m := by
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      have hpair_adj : G.Adj
          (Sum.inl ⟨m % (k + 2), by have := Nat.mod_lt m (by omega : 0 < k + 2); omega⟩)
          (Sum.inr ⟨(m + 3) % (k + 2), by have := Nat.mod_lt (m + 3) (by omega : 0 < k + 2); omega⟩) := by
        have hmmod : m % (k + 2) = m := Nat.mod_eq_of_lt (by omega)
        refine Or.inr ⟨by dsimp only; rw [hmmod]; omega, Nat.mod_lt _ (by omega), ?_, ?_⟩
        · intro heq
          dsimp only at heq
          rw [hmmod] at heq
          by_cases h1 : m + 3 < k + 2
          · rw [Nat.mod_eq_of_lt h1] at heq; omega
          · rw [show m + 3 = (m + 3 - (k + 2)) + (k + 2) by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)] at heq; omega
        · intro heq
          dsimp only at heq
          rw [hmmod] at heq
          by_cases h1 : m + 3 < k + 2
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega)] at heq; omega
          · by_cases h2 : m + 1 < k + 2
            · rw [show m + 3 = (m + 3 - (k + 2)) + (k + 2) by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at heq; omega
            · rw [show m + 1 = k + 2 by omega, Nat.mod_self,
                show m + 3 = 2 + (k + 2) by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)] at heq; omega
      have hpair_ch : (altPair m).IsChain G.Adj := by
        simp [altPair, hpair_adj]
      rw [hA_eq]
      cases m with
      | zero =>
        simp only [List.range_zero, List.flatMap_nil, List.nil_append]
        exact ⟨hpair_ch, fun _ _ => congrArg Sum.inl (Fin.ext (Nat.zero_mod (k + 2)))⟩
      | succ m' =>
        have hprev_ne : (List.range (m' + 1)).flatMap altPair ≠ [] := by
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
          exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
        have hprev_last : ((List.range (m' + 1)).flatMap altPair).getLast hprev_ne =
            Sum.inr ⟨(m' + 3) % (k + 2), by have := Nat.mod_lt (m' + 3) (by omega : 0 < k + 2); omega⟩ := by
          have h1 : (List.range (m' + 1)).flatMap altPair =
              (List.range m').flatMap altPair ++ altPair m' := by
            rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
          have hne_rhs : altPair m' ≠ [] := List.cons_ne_nil _ _
          calc ((List.range (m' + 1)).flatMap altPair).getLast hprev_ne
              = ((List.range m').flatMap altPair ++ altPair m').getLast (h1 ▸ hprev_ne) := by congr 1
            _ = (altPair m').getLast hne_rhs := List.getLast_append_of_ne_nil _ hne_rhs
            _ = _ := rfl
        have hbridge : G.Adj
            (Sum.inr ⟨(m' + 3) % (k + 2), by have := Nat.mod_lt (m' + 3) (by omega : 0 < k + 2); omega⟩)
            (Sum.inl ⟨(m' + 1) % (k + 2), by have := Nat.mod_lt (m' + 1) (by omega : 0 < k + 2); omega⟩) := by
          have hm1mod : (m' + 1) % (k + 2) = m' + 1 := Nat.mod_eq_of_lt (by omega)
          refine Or.inr ⟨by dsimp only; rw [hm1mod]; omega, Nat.mod_lt _ (by omega), ?_, ?_⟩
          · intro heq
            dsimp only at heq
            rw [hm1mod] at heq
            by_cases h1 : m' + 3 < k + 2
            · rw [Nat.mod_eq_of_lt h1] at heq; omega
            · rw [show m' + 3 = (m' + 3 - (k + 2)) + (k + 2) by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)] at heq; omega
          · intro heq
            dsimp only at heq
            rw [hm1mod] at heq
            by_cases h1 : m' + 3 < k + 2
            · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega)] at heq; omega
            · by_cases h2 : m' + 2 < k + 2
              · rw [show m' + 3 = (m' + 3 - (k + 2)) + (k + 2) by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at heq; omega
              · rw [show m' + 2 = k + 2 by omega, Nat.mod_self,
                  show m' + 3 = 1 + (k + 2) by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega)] at heq; omega
        refine ⟨?_, fun hne _ => by rw [List.head_append_of_ne_nil hprev_ne]; exact ih_hd hprev_ne (by omega)⟩
        refine List.isChain_append.mpr ⟨ih_ch, hpair_ch, fun x hx y hy => ?_⟩
        rw [Option.mem_def, List.getLast?_eq_some_getLast hprev_ne] at hx
        have hxeq : x = Sum.inr ⟨(m' + 3) % (k + 2), by have := Nat.mod_lt (m' + 3) (by omega : 0 < k + 2); omega⟩ :=
          (Option.some.inj hx).symm.trans hprev_last
        have hyeq : y = Sum.inl ⟨(m' + 1) % (k + 2), by have := Nat.mod_lt (m' + 1) (by omega : 0 < k + 2); omega⟩ :=
          (Option.some.inj hy).symm
        rw [hxeq, hyeq]; exact hbridge
  obtain ⟨halt_isCh, halt_hd⟩ := halt_ch (k + 2) le_rfl
  have halt_ne : alt ≠ [] := by
    intro h0
    have : alt.length = 0 := by simp [h0]
    simp only [alt, altPair, List.length_flatMap, List.length_cons, List.length_nil, List.map_const',
      List.sum_replicate, smul_eq_mul, List.length_range] at this
    omega
  have hprem_ch : prem.IsChain G.Adj := by
    refine List.isChain_iff_getElem.mpr (fun i hi => ?_)
    simp only [prem, List.getElem_map, List.getElem_finRange]
    exact fun h => by have := congrArg Fin.val h; dsimp at this; omega
  have h12_ch : ([p0, ustar] ++ prem).IsChain G.Adj := by
    have hp0u : G.Adj p0 ustar := Or.inl rfl
    refine List.isChain_append.mpr ⟨by simp [hp0u], hprem_ch, fun x hx y hy => ?_⟩
    have hxeq : x = ustar := (Option.some.inj hx).symm
    obtain ⟨t, _, hyeq⟩ := List.mem_map.mp (List.mem_of_head? hy)
    rw [hxeq, ← hyeq]
    exact Or.inl rfl
  have hHch : H.IsChain G.Adj := by
    refine List.isChain_append.mpr ⟨h12_ch, halt_isCh, fun x hx y hy => ?_⟩
    have hyeq : y = Sum.inl ⟨0, by omega⟩ := by
      rw [Option.mem_def, List.head?_eq_some_head halt_ne] at hy
      exact (Option.some.inj hy).symm.trans (halt_hd halt_ne (by omega))
    rw [hyeq]
    have hxmem := List.mem_of_getLast? hx
    rcases List.mem_append.mp hxmem with hx12 | hxpr
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx12
      rcases hx12 with rfl | rfl
      · exact fun h => by have := congrArg Fin.val h; dsimp [p0] at this; omega
      · exact Or.inl rfl
    · obtain ⟨t, _, rfl⟩ := List.mem_map.mp hxpr
      exact fun h => by have := congrArg Fin.val h; dsimp at this; omega
  have : Nonempty (OpenNonHamV k) := ⟨p0⟩
  exact hasHamiltonianPath_of_chain H hHnd hHch hHcov

/-- **`openNonHamSplitGraph k` is NOT Hamiltonian** for every `k ≥ 4`:
every vertex in `W` (`k + 2` vertices) only has neighbors in `X` (`k + 2` vertices), forcing every
vertex of `X` to have BOTH its cycle neighbors in `W`, disconnecting `X ∪ W` from `u*` and `P`! -/
theorem openNonHamSplitGraph_not_hamiltonian {k : ℕ} (hk4 : 4 ≤ k) :
    ¬ (openNonHamSplitGraph k).IsHamiltonian := by
  classical
  set G := openNonHamSplitGraph k
  intro hham
  have hcard_ne1 : Fintype.card (OpenNonHamV k) ≠ 1 := by
    simp [OpenNonHamV, Fintype.card_sum, Fintype.card_fin]; omega
  obtain ⟨a, p, hp⟩ := hham hcard_ne1
  let C : List (OpenNonHamV k) := p.tail.support
  have hCnd : C.Nodup := hp.isPath_tail.support_nodup
  have hCch : C.IsChain G.Adj := p.tail.isChain_adj_support
  have hCcov : ∀ v : OpenNonHamV k, v ∈ C := hp.isHamiltonian_tail.mem_support
  have hClen : C.length = 3 * k + 3 := by
    have hto : C.toFinset = Finset.univ := by ext v; simp [hCcov v]
    rw [← List.toFinset_card_of_nodup hCnd, hto, Finset.card_univ]
    simp only [OpenNonHamV, Fintype.card_sum, Fintype.card_fin]; omega
  have hCne : C ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hCcl : ∀ h : C ≠ [], G.Adj (C.getLast h) (C.head h) := by
    intro h
    -- `p` is a nonempty closed walk from `a` to `a`: `p = Walk.cons hadj p.tail`, so
    -- `p.tail.support.getLast = a` and `p.tail.support.head` is adjacent to `a`!
    cases hp_eq : p with
    | nil => exact (hp.not_nil (by simp [hp_eq])).elim
    | @cons _ b _ hab q =>
      have hC_eq : C = q.support := by simp [C, hp_eq]
      have hlast : C.getLast h = a := by simp [hC_eq, Walk.getLast_support]
      have hhead : C.head h = b := by simp [hC_eq, Walk.head_support]
      rw [hlast, hhead]; exact hab
  have hC : IsSimpleCycle G C := ⟨by omega, hCnd, hCch, hCcl⟩
  -- Define `X` and `W` (`|X| = |W| = k + 2`).
  let X : Finset (OpenNonHamV k) :=
    (Finset.univ.filter (fun i : Fin (2 * k) => i.val < k + 2)).image Sum.inl
  let W : Finset (OpenNonHamV k) :=
    (Finset.univ.filter (fun j : Fin (k + 3) => j.val < k + 2)).image Sum.inr
  have hXcard : X.card = k + 2 := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective]
    refine (Finset.card_bij (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin (k + 2)))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
      (fun m _ => ⟨⟨m.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.isLt⟩, rfl⟩)).trans
      (by simp)
  have hWcard : W.card = k + 2 := by
    rw [Finset.card_image_of_injective _ Sum.inr_injective]
    refine (Finset.card_bij (fun j hj => (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin (k + 2)))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
      (fun m _ => ⟨⟨m.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.isLt⟩, rfl⟩)).trans
      (by simp)
  -- Every neighbor of any `w ∈ W` lies in `X`!
  have hW_nb : ∀ w ∈ W, ∀ x, G.Adj w x → x ∈ X := by
    intro w hw x hwx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
    have hjlt : j.val < k + 2 := (Finset.mem_filter.mp hj).2
    cases x with
    | inr _ => exact hwx.elim
    | inl i =>
      rcases hwx with h1 | ⟨hi, _, _, _⟩
      · omega
      · exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
  -- Therefore `W.image (cycSucc C) ⊆ X` AND `W.image (cycPred C) ⊆ X`!
  -- Since `cycSucc C` and `cycPred C` are bijections on `C` (all of `OpenNonHamV k`),
  -- `W.image (cycSucc C)` and `W.image (cycPred C)` BOTH have card `k + 2 = X.card`, so BOTH EQUAL `X`!!
  have hWsucc_eq : W.image (cycSucc C) = X := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
      exact hW_nb w hw _ (cycSucc_adj hC (hCcov w))
    · rw [hXcard, Finset.card_image_of_injOn (fun a _ b _ hab => by
        have := congrArg (cycPred C) hab
        rwa [cycPred_cycSucc hCnd (by omega) (hCcov a),
          cycPred_cycSucc hCnd (by omega) (hCcov b)] at this), hWcard]
  have hWpred_eq : W.image (cycPred C) = X := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
      exact hW_nb w hw _ (cycPred_adj hC (hCcov w)).symm
    · rw [hXcard, Finset.card_image_of_injOn (fun a _ b _ hab => by
        have := congrArg (cycSucc C) hab
        rwa [cycSucc_cycPred hCnd (by omega) (hCcov a),
          cycSucc_cycPred hCnd (by omega) (hCcov b)] at this), hWcard]
  -- Hence `cycSucc C` maps `X ∪ W` into `X ∪ W`!
  have hclosed_succ : ∀ v ∈ X ∪ W, cycSucc C v ∈ X ∪ W := by
    intro v hv
    rcases Finset.mem_union.mp hv with hvX | hvW
    · -- `v ∈ X = W.image (cycPred C)`, so `v = cycPred C w` for some `w ∈ W`, hence `cycSucc C v = w ∈ W`!
      obtain ⟨w, hwW, hvw⟩ := Finset.mem_image.mp (hWpred_eq.symm ▸ hvX)
      rw [← hvw, cycSucc_cycPred hCnd (by omega) (hCcov w)]
      exact Finset.mem_union_right X hwW
    · exact Finset.mem_union_left W (hWsucc_eq ▸ Finset.mem_image_of_mem (cycSucc C) hvW)
  -- By induction on `m : ℕ`, `C[(idx₀ + m) % C.length] ∈ X ∪ W` for EVERY `m`, starting from `Sum.inl 0 ∈ X`!
  let v0 : OpenNonHamV k := Sum.inl ⟨0, by omega⟩
  have hv0XW : v0 ∈ X ∪ W := Finset.mem_union_left W
    (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩)
  let i0 := C.idxOf v0
  have hi0 : i0 < C.length := List.idxOf_lt_length_of_mem (hCcov v0)
  have hwalk : ∀ m : ℕ, C[(i0 + m) % C.length]'(Nat.mod_lt _ (by omega)) ∈ X ∪ W := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.add_zero, Nat.mod_eq_of_lt hi0]
      rwa [List.getElem_idxOf hi0]
    | succ m ih =>
      have hstep := hclosed_succ _ ih
      rw [cycSucc_idx hCnd (by omega) (Nat.mod_lt _ (by omega))] at hstep
      have hmod : ((i0 + m) % C.length + 1) % C.length = (i0 + (m + 1)) % C.length := by
        rw [Nat.mod_add_mod, Nat.add_assoc]
      simpa only [hmod] using hstep
  -- Apply `hwalk` to `u* = Sum.inr ⟨k + 2, _⟩`, which is in `C` yet NOT in `X ∪ W`!
  let ustar : OpenNonHamV k := Sum.inr ⟨k + 2, by omega⟩
  let iu := C.idxOf ustar
  have hiu : iu < C.length := List.idxOf_lt_length_of_mem (hCcov ustar)
  let m := (iu + C.length - i0) % C.length
  have hmod_u : (i0 + m) % C.length = iu := by
    simp only [m, Nat.add_mod_mod]
    rw [show i0 + (iu + C.length - i0) = iu + C.length by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hiu]
  have huXW : ustar ∈ X ∪ W := by
    have h1 := hwalk m
    simp only [hmod_u] at h1
    rwa [List.getElem_idxOf hiu] at h1
  rcases Finset.mem_union.mp huXW with h1 | h2
  · obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h1
    exact Sum.inl_ne_inr heq
  · obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp h2
    have hjlt : j.val < k + 2 := (Finset.mem_filter.mp hj).2
    have hjeq : j.val = k + 2 := congrArg Fin.val (Sum.inr.inj heq)
    omega

/-- **Consolidated Open-Regime Sharpness Theorem (`k ≥ 4`)**:
For every `k ≥ 4`, `openNonHamSplitGraph k` is a connected split graph `(K, I)` with
`|K| = 2 * k`, `|I| = k + 3`, `κ(G) = k`, `tree(G) = k + 2` (exact WOWII #199 equality),
which IS traceable (`HasHamiltonianPath`) yet is **NOT Hamiltonian** (`¬ IsHamiltonian`). -/
theorem openNonHamSplitGraph_spec {k : ℕ} (hk4 : 4 ≤ k) :
    let G := openNonHamSplitGraph k
    IsSplitGraph G (openNonHamK k) (openNonHamI k) ∧
    (openNonHamK k).card = 2 * k ∧
    (openNonHamI k).card = k + 3 ∧
    G.Connected ∧
    vertexConnectivity G = k ∧
    largestInducedTreeSize G = k + 2 ∧
    HasHamiltonianPath G ∧
    ¬ G.IsHamiltonian :=
  ⟨openNonHamSplitGraph_isSplit k, openNonHamK_card k, openNonHamI_card k,
    (openNonHamSplitGraph_connected_and_kappa hk4).1,
    (openNonHamSplitGraph_connected_and_kappa hk4).2,
    openNonHamSplitGraph_tree hk4,
    openNonHamSplitGraph_traceable hk4,
    openNonHamSplitGraph_not_hamiltonian hk4⟩

end WOW199
