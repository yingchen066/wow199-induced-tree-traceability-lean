/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import WOW199.UniversalToughness
public import WOW199.BipartiteAndChordal

/-!
# Universal General-Graph Plotkin Bounds & All-`κ` Weighted Clique Blow-Up Resolutions

This module establishes two general-`κ` (`κ(G) ≥ 1`) theorems beyond split graphs:

1. **Universal Non-Clique & Clique-Separator Plotkin Theory (`WOW199/UniversalPlotkinAndBlowup.lean`, Section 1)**:
   For **every** finite connected graph `G` (`|V| ≥ 2`) satisfying WOWII Conjecture 199
   (`largestInducedTreeSize G - 2 ≤ vertexConnectivity G`) and **every** vertex subset `S : Finset α`:
   - `generalSeparator_plotkin_bound`:
     `|S| * (2 * c(G - S)) ≤ |S| * (|S| + 2 * κ(G) + 1) + disjNonAdjPairs G S`,
     where `disjNonAdjPairs G S` counts ordered non-adjacent pairs `(x, y) ∈ S × S` with
     `Disjoint (compNbhd G S x) (compNbhd G S y)`.
   - `cliqueSeparator_plotkin_bound` (*Asymptotic 2-Toughness on Every Clique Separator*):
     For **every** clique `K`, `2 * c(G - K) ≤ |K| + 2 * κ(G) + 1` (strictly sharpening
     `c(G - K) ≤ |K| + 1` to asymptotic toughness `2` across all general graphs and all `κ ≥ 1`!).
   - `generalSeparator_plotkin_nonEdge_bound` & `scattering_one_cut_missing_edges`:
     Every scattering-1 separator `S` (`c(G - S) = |S| + 1`) with `|S| ≥ 2 * κ(G)` must be
     non-clique with at least `|S| * (|S| + 1 - 2 * κ(G))` ordered disjoint-neighborhood non-edges.

2. **Weighted Clique Blow-Up Invariance & Complete All-`κ` Tree Clique-Blowup Chordal Resolution
   (Section 2)**:
   For any graph `H : SimpleGraph β` and positive vertex weights `w : β → ℕ` (`∀ v, 1 ≤ w v`),
   the weighted clique blow-up `cliqueBlowup H w` on `Σ v : β, Fin (w v)` replaces each vertex `v`
   by a clique of size `w v` with complete joins along edges of `H`:
   - `cliqueBlowup_tree_eq`: For every finite connected nontrivial `H` and positive `w`,
     `largestInducedTreeSize (cliqueBlowup H w) = largestInducedTreeSize H`.
   - `cliqueBlowup_hasHamiltonianPath_of_base`: Traceability lifts from `H` to `cliqueBlowup H w`.
   - `tree_cliqueBlowup_wow199_complete`: **Complete All-`κ` Resolution for Arbitrary-Diameter Tree
     Clique-Blowups (`T[w]`)** — for **every** finite tree `T` on `|V(T)| ≥ 2` vertices (arbitrary
     diameter, depth, and branching) and **every** positive weight function `w : V(T) → ℕ`, if
     `cliqueBlowup T w` satisfies `largestInducedTreeSize - 2 ≤ vertexConnectivity`, then
     `HasHamiltonianPath (cliqueBlowup T w)`.
-/

@[expose] public section

namespace WOW199

open SimpleGraph

/-! ### Section 1: Universal General-Graph & Clique-Separator Plotkin Bounds (All `κ ≥ 1`) -/

section UniversalPlotkin

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Number of ordered distinct non-adjacent pairs `(x, y) ∈ S × S` having disjoint component
neighborhoods in `G - S`. -/
noncomputable def disjNonAdjPairs (G : SimpleGraph α) (S : Finset α) : ℕ := by
  classical
  exact ((S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ ¬G.Adj p.1 p.2 ∧
    Disjoint (compNbhd G S p.1) (compNbhd G S p.2))).card

/-- Number of ordered distinct non-adjacent pairs `(x, y) ∈ S × S`. -/
noncomputable def nonAdjPairs (G : SimpleGraph α) (S : Finset α) : ℕ := by
  classical
  exact ((S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ ¬G.Adj p.1 p.2)).card

lemma disjNonAdjPairs_le_nonAdjPairs (G : SimpleGraph α) (S : Finset α) :
    disjNonAdjPairs G S ≤ nonAdjPairs G S := by
  classical
  unfold disjNonAdjPairs nonAdjPairs
  refine Finset.card_le_card (fun p hp => ?_)
  have h := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨h.1, h.2.1, h.2.2.1⟩

lemma disjNonAdjPairs_eq_zero_of_isClique {G : SimpleGraph α} {K : Finset α}
    (hK : G.IsClique (K : Set α)) :
    disjNonAdjPairs G K = 0 := by
  classical
  unfold disjNonAdjPairs
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp ⟨hne, hnadj, _⟩
  have hp1 : p.1 ∈ K := (Finset.mem_product.mp hp).1
  have hp2 : p.2 ∈ K := (Finset.mem_product.mp hp).2
  exact hnadj (hK hp1 hp2 hne)

/-- **Universal General-Graph Plotkin Inequality (`generalSeparator_plotkin_bound`)**:
For **every** finite connected graph `G` (`|V| ≥ 2`) satisfying WOWII Conjecture 199
(`largestInducedTreeSize G - 2 ≤ vertexConnectivity G`) and **every** vertex subset `S : Finset α`,
`|S| * (2 * c(G - S)) ≤ |S| * (|S| + 2 * κ(G) + 1) + disjNonAdjPairs G S`. -/
theorem generalSeparator_plotkin_bound [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (S : Finset α) :
    S.card * (2 * Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent) ≤
      S.card * (S.card + 2 * vertexConnectivity G + 1) + disjNonAdjPairs G S := by
  classical
  set k := vertexConnectivity G
  set s := S.card
  let H := G.induce ((S : Set α)ᶜ)
  let Comp := H.ConnectedComponent
  have hk1 : 1 ≤ k := one_le_vertexConnectivity_of_connected hconn
  have htree : largestInducedTreeSize G ≤ k + 2 := by omega
  set u := Nat.card Comp
  have hfinComp : Finite Comp := Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let _ : Fintype Comp := Fintype.ofFinite Comp
  have hcardComp : Fintype.card Comp = u := (Nat.card_eq_fintype_card (α := Comp)).symm
  by_cases hu : u ≤ 1
  · calc s * (2 * u) ≤ s * (s + 2 * k + 1) := Nat.mul_le_mul_left s (by omega)
      _ ≤ s * (s + 2 * k + 1) + disjNonAdjPairs G S := Nat.le_add_right _ _
  have hu2 : 2 ≤ u := by omega
  let N_S (C : Comp) : Finset α := S.filter (fun x => adjComp G S x C)
  let c (C : Comp) : ℕ := (N_S C).card
  let M (x : α) : Finset Comp := compNbhd G S x
  -- Step 1: Every component has `k ≤ c C ≤ s`, hence `1 ≤ k ≤ s`.
  have hc_le_s : ∀ C : Comp, c C ≤ s := fun C => Finset.card_le_card (Finset.filter_subset _ _)
  have hc_ge_k : ∀ C : Comp, k ≤ c C := by
    intro C
    have hnt : Nontrivial Comp := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨C', hC'ne⟩ := exists_ne C
    obtain ⟨v, hv⟩ := Quot.exists_rep C
    obtain ⟨v', hv'⟩ := Quot.exists_rep C'
    have hvC : H.connectedComponentMk v = C := hv
    have hv'C' : H.connectedComponentMk v' = C' := hv'
    let T : Finset α := N_S C
    have hTS : T ⊆ S := Finset.filter_subset _ S
    have hvT : v.1 ∈ ((T : Set α)ᶜ) := fun hmem => v.2 (hTS hmem)
    have hv'T : v'.1 ∈ ((T : Set α)ᶜ) := fun hmem => v'.2 (hTS hmem)
    have hnc : ¬(G.induce ((T : Set α)ᶜ)).Connected := by
      intro hconnT
      obtain ⟨p⟩ := hconnT ⟨v.1, hvT⟩ ⟨v'.1, hv'T⟩
      have hstay : ∀ {a b : ↥((T : Set α)ᶜ)},
          (G.induce ((T : Set α)ᶜ)).Walk a b →
          ∀ (ha : a.1 ∈ ((S : Set α)ᶜ)), H.connectedComponentMk ⟨a.1, ha⟩ = C →
          ∃ (hb : b.1 ∈ ((S : Set α)ᶜ)), H.connectedComponentMk ⟨b.1, hb⟩ = C := by
        intro a b q
        induction q with
        | nil => intro ha hCa; exact ⟨ha, hCa⟩
        | @cons a b' b hadj q' ih =>
          intro ha hCa
          have hb'S : b'.1 ∈ ((S : Set α)ᶜ) := by
            intro hb'inS
            exact b'.2 (Finset.mem_filter.mpr ⟨hb'inS, ⟨⟨a.1, ha⟩, hCa, hadj.symm⟩⟩)
          have hCb' : H.connectedComponentMk ⟨b'.1, hb'S⟩ = C := by
            rw [← hCa]
            exact SimpleGraph.ConnectedComponent.eq.mpr
              (show H.Adj ⟨a.1, ha⟩ ⟨b'.1, hb'S⟩ from hadj).reachable.symm
          exact ih hb'S hCb'
      obtain ⟨hv'S, hv'C⟩ := hstay p v.2 hvC
      have heq : (⟨v'.1, hv'S⟩ : ↥((S : Set α)ᶜ)) = v' := Subtype.ext rfl
      rw [heq, hv'C'] at hv'C
      exact hC'ne hv'C
    have hnot1 : ¬Fintype.card α ≤ 1 := by have := Fintype.one_lt_card (α := α); omega
    unfold k vertexConnectivity
    simp only [hnot1, ↓reduceIte]
    exact Nat.sInf_le ⟨T, rfl, Or.inl hnc⟩
  have hs_ge_k : k ≤ s := by
    obtain ⟨C₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card Comp)
    exact le_trans (hc_ge_k C₀) (hc_le_s C₀)
  -- Step 2: Every `x ∈ S` touches at most `k + 1` components of `G - S`.
  have hM_le : ∀ x ∈ S, (M x).card ≤ k + 1 := by
    intro x hx
    let rep : Comp → α := fun C =>
      if h : adjComp G S x C then h.choose.1 else x
    have hrep_spec : ∀ C ∈ M x, ∃ v : ↥((S : Set α)ᶜ), rep C = v.1 ∧
        H.connectedComponentMk v = C ∧ G.Adj x v.1 := by
      intro C hC
      have hadj : adjComp G S x C := mem_compNbhd.mp hC
      refine ⟨hadj.choose, by simp [rep, hadj], hadj.choose_spec.1, hadj.choose_spec.2⟩
    let L : Finset α := (M x).image rep
    have hrep_inj : Set.InjOn rep (M x : Set Comp) := by
      intro C₁ hC₁ C₂ hC₂ heq
      obtain ⟨v₁, hr₁, hmk₁, _⟩ := hrep_spec C₁ hC₁
      obtain ⟨v₂, hr₂, hmk₂, _⟩ := hrep_spec C₂ hC₂
      have hv_eq : v₁ = v₂ := Subtype.ext (hr₁.symm.trans (heq.trans hr₂))
      rw [← hmk₁, ← hmk₂, hv_eq]
    have hLcard : L.card = (M x).card := Finset.card_image_of_injOn hrep_inj
    have hx_notL : x ∉ L := by
      intro hxL
      obtain ⟨C, hC, hrx⟩ := Finset.mem_image.mp hxL
      obtain ⟨v, hr, _, _⟩ := hrep_spec C hC
      exact v.2 (hr.symm.trans hrx ▸ hx)
    have hLind : G.IsIndepSet (L : Set α) := by
      intro a ha b hb hab hadj
      obtain ⟨C₁, hC₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
      obtain ⟨C₂, hC₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
      obtain ⟨v₁, hr₁, hmk₁, _⟩ := hrep_spec C₁ hC₁
      obtain ⟨v₂, hr₂, hmk₂, _⟩ := hrep_spec C₂ hC₂
      have hCne : C₁ ≠ C₂ := fun h => hab (congrArg rep h)
      have hHadj : H.Adj v₁ v₂ := show G.Adj v₁.1 v₂.1 by rw [← hr₁, ← hr₂]; exact hadj
      exact hCne (hmk₁.symm.trans ((SimpleGraph.ConnectedComponent.eq.mpr hHadj.reachable).trans hmk₂))
    have hTstar : (G.induce ((insert x L : Finset α) : Set α)).IsTree := by
      have h1 := isTree_induce_union_leaves (isTree_induce_singleton G x)
        (Finset.mem_singleton_self x) (Finset.disjoint_singleton_right.mpr hx_notL)
        (fun v hv => by
          obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hv
          obtain ⟨w, hr, _, hxw⟩ := hrep_spec C hC
          rwa [hr])
        (fun _ _ w hw _ => Finset.mem_singleton.mp hw) hLind
      rwa [Finset.singleton_union] at h1
    have hle := card_le_largestInducedTreeSize hTstar
    rw [Finset.card_insert_of_notMem hx_notL, hLcard] at hle
    omega
  -- Step 3: Double counting `∑ C, c C = ∑ x ∈ S, (M x).card ≤ s * (k + 1)`.
  have hsum_edges : ∑ C : Comp, c C ≤ s * (k + 1) := by
    have heq : ∑ C : Comp, c C = ∑ x ∈ S, (M x).card := by
      calc ∑ C : Comp, c C
          = ∑ C : Comp, ∑ x ∈ S, (if adjComp G S x C then 1 else 0) :=
            Finset.sum_congr rfl (fun C _ => by dsimp only [c, N_S]; rw [Finset.card_filter])
        _ = ∑ x ∈ S, ∑ C : Comp, (if adjComp G S x C then 1 else 0) := Finset.sum_comm
        _ = ∑ x ∈ S, (M x).card := Finset.sum_congr rfl (fun x _ => by
            rw [← Finset.card_filter]
            exact congrArg Finset.card (Finset.ext fun C => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, M, Comp, H]
              exact mem_compNbhd.symm))
    rw [heq]
    calc ∑ x ∈ S, (M x).card ≤ ∑ _x ∈ S, (k + 1) := Finset.sum_le_sum (fun x hx => hM_le x hx)
      _ = s * (k + 1) := by simp [s]
  -- Step 4: Plotkin double-counting identity on `S × S`.
  have hsum_sdiff :
      ∑ x ∈ S, ∑ y ∈ S, (M x \ M y).card = ∑ C : Comp, c C * (s - c C) := by
    calc ∑ x ∈ S, ∑ y ∈ S, (M x \ M y).card
        = ∑ x ∈ S, ∑ y ∈ S, ∑ C : Comp, (if adjComp G S x C ∧ ¬adjComp G S y C then 1 else 0) := by
          refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
          rw [← Finset.card_filter]
          exact congrArg Finset.card (Finset.ext fun C => by
            simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, M, Comp, H]
            rw [mem_compNbhd, mem_compNbhd])
      _ = ∑ C : Comp, ∑ x ∈ S, ∑ y ∈ S, (if adjComp G S x C ∧ ¬adjComp G S y C then 1 else 0) := by
          trans (∑ x ∈ S, ∑ C : Comp, ∑ y ∈ S, (if adjComp G S x C ∧ ¬adjComp G S y C then 1 else 0))
          · exact Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
          · exact Finset.sum_comm
      _ = ∑ C : Comp, c C * (s - c C) := by
          refine Finset.sum_congr rfl (fun C _ => ?_)
          have hnot_card : (S.filter (fun y => ¬adjComp G S y C)).card = s - c C := by
            have hadd := Finset.card_filter_add_card_filter_not (s := S) (fun y => adjComp G S y C)
            change c C + (S.filter (fun y => ¬adjComp G S y C)).card = s at hadd
            omega
          calc ∑ x ∈ S, ∑ y ∈ S, (if adjComp G S x C ∧ ¬adjComp G S y C then 1 else 0)
              = ∑ x ∈ S, (if adjComp G S x C then (S.filter (fun y => ¬adjComp G S y C)).card else 0) := by
                refine Finset.sum_congr rfl (fun x _ => ?_)
                by_cases hxC : adjComp G S x C
                · simp [hxC, Finset.card_filter]
                · simp [hxC]
            _ = (S.filter (fun x => adjComp G S x C)).card *
                (S.filter (fun y => ¬adjComp G S y C)).card := by
                rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
            _ = c C * (s - c C) := by rw [hnot_card]
  have hplotkin_eq :
      2 * ∑ C : Comp, c C * (s - c C) =
      ∑ p ∈ S ×ˢ S, ((M p.1 \ M p.2).card + (M p.2 \ M p.1).card) := by
    rw [Finset.sum_product, ← hsum_sdiff]
    have hsymm : ∑ x ∈ S, ∑ y ∈ S, (M y \ M x).card = ∑ x ∈ S, ∑ y ∈ S, (M x \ M y).card :=
      Finset.sum_comm
    calc 2 * ∑ x ∈ S, ∑ y ∈ S, (M x \ M y).card
        = ∑ x ∈ S, ∑ y ∈ S, (M x \ M y).card + ∑ x ∈ S, ∑ y ∈ S, (M y \ M x).card := by
          rw [hsymm, two_mul]
      _ = ∑ x ∈ S, ∑ y ∈ S, ((M x \ M y).card + (M y \ M x).card) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun x _ => (Finset.sum_add_distrib).symm)
  -- Step 5: Upper bound each pair using `componentNeighborhood_bounds`.
  obtain ⟨hsymm_all, _, hdisj_bound⟩ := componentNeighborhood_bounds G hconn hk1 htree S hM_le
  let Bad := (S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ ¬G.Adj p.1 p.2 ∧ Disjoint (M p.1) (M p.2))
  have hBad_card : Bad.card = disjNonAdjPairs G S := by
    unfold disjNonAdjPairs
    exact congrArg Finset.card (Finset.filter_congr (fun _ _ => Iff.rfl))
  have hpair_ub : ∀ p ∈ S ×ˢ S,
      (M p.1 \ M p.2).card + (M p.2 \ M p.1).card ≤
      (if p.1 = p.2 then 0 else k) + (if p ∈ Bad then k else 0) := by
    intro p hp
    have hp1 : p.1 ∈ S := (Finset.mem_product.mp hp).1
    have hp2 : p.2 ∈ S := (Finset.mem_product.mp hp).2
    by_cases heq : p.1 = p.2
    · rw [heq]; simp
    · simp only [heq, ↓reduceIte]
      by_cases hstep : G.Adj p.1 p.2 ∨ (M p.1 ∩ M p.2).Nonempty
      · have hle : (M p.1 \ M p.2).card + (M p.2 \ M p.1).card ≤ k :=
          hsymm_all p.1 hp1 p.2 hp2 heq hstep
        omega
      · push Not at hstep
        have hdisj : Disjoint (M p.1) (M p.2) :=
          Finset.disjoint_iff_inter_eq_empty.mpr hstep.2
        have hmemBad : p ∈ Bad := Finset.mem_filter.mpr ⟨hp, heq, hstep.1, hdisj⟩
        simp only [hmemBad, ↓reduceIte]
        have hdb : (M p.1).card + (M p.2).card ≤ k - 1 + (k + 1) :=
          hdisj_bound p.1 hp1 p.2 hp2 heq hdisj
        have h1 : (M p.1 \ M p.2).card ≤ (M p.1).card := Finset.card_le_card Finset.sdiff_subset
        have h2 : (M p.2 \ M p.1).card ≤ (M p.2).card := Finset.card_le_card Finset.sdiff_subset
        omega
  have hupper : 2 * ∑ C : Comp, c C * (s - c C) ≤ (s * (s - 1) + disjNonAdjPairs G S) * k := by
    rw [hplotkin_eq]
    calc ∑ p ∈ S ×ˢ S, ((M p.1 \ M p.2).card + (M p.2 \ M p.1).card)
        ≤ ∑ p ∈ S ×ˢ S, ((if p.1 = p.2 then 0 else k) + (if p ∈ Bad then k else 0)) :=
          Finset.sum_le_sum hpair_ub
      _ = (∑ p ∈ S ×ˢ S, (if p.1 = p.2 then 0 else k)) +
          (∑ p ∈ S ×ˢ S, (if p ∈ Bad then k else 0)) := Finset.sum_add_distrib
      _ = s * (s - 1) * k + Bad.card * k := by
          congr 1
          · rw [Finset.sum_product]
            calc ∑ x ∈ S, ∑ y ∈ S, (if x = y then 0 else k)
                = ∑ x ∈ S, (s - 1) * k := by
                  refine Finset.sum_congr rfl (fun x hx => ?_)
                  rw [← Finset.add_sum_erase S (fun y => if x = y then 0 else k) hx]
                  simp only [↓reduceIte, zero_add]
                  calc ∑ y ∈ S.erase x, (if x = y then 0 else k)
                      = ∑ _y ∈ S.erase x, k := Finset.sum_congr rfl (fun y hy => by
                          simp [(Finset.ne_of_mem_erase hy).symm])
                    _ = (s - 1) * k := by simp [Finset.card_erase_of_mem hx, s]
              _ = s * (s - 1) * k := by simp [s, Nat.mul_assoc]
          · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
              Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.sum_const, smul_eq_mul]
      _ = (s * (s - 1) + disjNonAdjPairs G S) * k := by rw [hBad_card, Nat.add_mul]
  -- Step 6: Concavity lower bound `k * (s - c C) ≤ c C * (s - c C)`!
  have hlower : k * (u * s - ∑ C : Comp, c C) ≤ ∑ C : Comp, c C * (s - c C) := by
    have hsum_sub : ∑ C : Comp, (s - c C) = u * s - ∑ C : Comp, c C := by
      have hadd : (∑ C : Comp, (s - c C)) + (∑ C : Comp, c C) = u * s := by
        rw [← Finset.sum_add_distrib]
        calc ∑ C : Comp, ((s - c C) + c C)
            = ∑ _C : Comp, s := Finset.sum_congr rfl (fun C _ => Nat.sub_add_cancel (hc_le_s C))
          _ = u * s := by simp [hcardComp]
      omega
    rw [← hsum_sub, Finset.mul_sum]
    exact Finset.sum_le_sum (fun C _ => Nat.mul_le_mul_right (s - c C) (hc_ge_k C))
  -- Step 7: Cancel `k ≥ 1` and simplify!
  have hsum_le_us : ∑ C : Comp, c C ≤ u * s := by
    calc ∑ C : Comp, c C ≤ ∑ _C : Comp, s := Finset.sum_le_sum (fun C _ => hc_le_s C)
      _ = u * s := by simp [hcardComp]
  have hmul_k : (2 * (u * s - ∑ C : Comp, c C)) * k ≤ (s * (s - 1) + disjNonAdjPairs G S) * k := by
    calc (2 * (u * s - ∑ C : Comp, c C)) * k
        = 2 * (k * (u * s - ∑ C : Comp, c C)) := by ring
      _ ≤ 2 * ∑ C : Comp, c C * (s - c C) := Nat.mul_le_mul_left 2 hlower
      _ ≤ (s * (s - 1) + disjNonAdjPairs G S) * k := hupper
  have hcancel : 2 * (u * s - ∑ C : Comp, c C) ≤ s * (s - 1) + disjNonAdjPairs G S :=
    Nat.le_of_mul_le_mul_right hmul_k (by omega)
  have hs1 : 1 ≤ s := by omega
  have hstep : s * (s - 1) + 2 * (s * (k + 1)) = s * (s + 2 * k + 1) := by
    zify [hs1]; ring
  have hlhs_eq : s * (2 * u) = 2 * (u * s) := by ring
  rw [hlhs_eq]
  omega

/-- **Asymptotic 2-Toughness on Every Clique Separator (`cliqueSeparator_plotkin_bound`)**:
For **every** finite connected WOWII #199 graph `G` (`|V| ≥ 2`) and **every** clique `K`,
`2 * c(G - K) ≤ |K| + 2 * κ(G) + 1`. -/
theorem cliqueSeparator_plotkin_bound [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (K : Finset α) (hK : G.IsClique (K : Set α)) :
    2 * Nat.card (G.induce ((K : Set α)ᶜ)).ConnectedComponent ≤
      K.card + 2 * vertexConnectivity G + 1 := by
  have hk1 : 1 ≤ vertexConnectivity G := one_le_vertexConnectivity_of_connected hconn
  by_cases hK0 : K.card = 0
  · have hKemp : K = ∅ := Finset.card_eq_zero.mp hK0
    subst hKemp
    have hconn0 : (G.induce ((∅ : Finset α) : Set α)ᶜ).Connected := by
      have : Nonempty ↥(((∅ : Finset α) : Set α)ᶜ) := by
        obtain ⟨v⟩ := (inferInstance : Nonempty α)
        exact ⟨⟨v, by simp⟩⟩
      refine ⟨fun u v => ?_⟩
      obtain ⟨p⟩ := hconn.preconnected u.1 v.1
      have hlift : ∀ {a b : α} (w : G.Walk a b),
          (G.induce (((∅ : Finset α) : Set α)ᶜ)).Reachable ⟨a, by simp⟩ ⟨b, by simp⟩ := by
        intro a b w
        induction w with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons a₁ a₂ b₁ hadj _ ih =>
          exact (SimpleGraph.Adj.reachable (show (G.induce (((∅ : Finset α) : Set α)ᶜ)).Adj
            ⟨a₁, by simp⟩ ⟨a₂, by simp⟩ from hadj)).trans ih
      exact hlift p
    have hsub : Subsingleton (G.induce (((∅ : Finset α) : Set α)ᶜ)).ConnectedComponent :=
      ⟨fun c₁ c₂ => by
        obtain ⟨u, rfl⟩ := Quot.exists_rep c₁
        obtain ⟨v, rfl⟩ := Quot.exists_rep c₂
        exact SimpleGraph.ConnectedComponent.eq.mpr (hconn0.preconnected u v)⟩
    have h1 : Nat.card (G.induce (((∅ : Finset α) : Set α)ᶜ)).ConnectedComponent ≤ 1 := by
      have : Finite (G.induce (((∅ : Finset α) : Set α)ᶜ)).ConnectedComponent :=
        Finite.of_surjective _ Quot.exists_rep
      let _ : Fintype (G.induce (((∅ : Finset α) : Set α)ᶜ)).ConnectedComponent := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_le_one_iff_subsingleton.mpr hsub
    omega
  · have hbound := generalSeparator_plotkin_bound G hconn hκ K
    rw [disjNonAdjPairs_eq_zero_of_isClique hK, add_zero] at hbound
    exact Nat.le_of_mul_le_mul_left hbound (by omega)

/-- **Non-Clique Density Plotkin Bound (`generalSeparator_plotkin_nonEdge_bound`)**:
For **every** finite connected WOWII #199 graph `G` and **every** separator `S`,
`|S| * (2 * c(G - S)) ≤ |S| * (|S| + 2 * κ(G) + 1) + nonAdjPairs G S`. -/
theorem generalSeparator_plotkin_nonEdge_bound [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (S : Finset α) :
    S.card * (2 * Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent) ≤
      S.card * (S.card + 2 * vertexConnectivity G + 1) + nonAdjPairs G S :=
  (generalSeparator_plotkin_bound G hconn hκ S).trans
    (Nat.add_le_add_left (disjNonAdjPairs_le_nonAdjPairs G S) _)

/-- **Scattering-1 Non-Edge Forcing (`scattering_one_cut_missing_edges`)**:
Any scattering-1 separator `S` (`c(G - S) = |S| + 1`) in a WOWII #199 graph satisfies
`|S| * (|S| + 1) ≤ |S| * (2 * κ(G)) + disjNonAdjPairs G S` (forcing `|S| * (|S| + 1 - 2 * κ)`
ordered disjoint-neighborhood non-edges whenever `|S| ≥ 2 * κ`). -/
theorem scattering_one_cut_missing_edges [Nontrivial α]
    (G : SimpleGraph α) (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (S : Finset α)
    (hsc1 : Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent = S.card + 1) :
    S.card * (S.card + 1) ≤ S.card * (2 * vertexConnectivity G) + disjNonAdjPairs G S := by
  have h := generalSeparator_plotkin_bound G hconn hκ S
  rw [hsc1] at h
  have h1 : S.card * (2 * (S.card + 1)) = S.card * (S.card + 1) + S.card * (S.card + 1) := by ring
  have h2 : S.card * (S.card + 2 * vertexConnectivity G + 1) =
      S.card * (S.card + 1) + S.card * (2 * vertexConnectivity G) := by ring
  omega

end UniversalPlotkin

/-! ### Section 2: Weighted Clique Blow-Ups `H[w]` & All-`κ` Tree Clique-Blowup Chordal Resolution -/

section CliqueBlowup

variable {β : Type*} [Fintype β] [DecidableEq β]

/-- The **weighted clique blow-up** `cliqueBlowup H w` of `H : SimpleGraph β` with clique weights
`w : β → ℕ`, on vertex type `Σ v : β, Fin (w v)`: each vertex `v` expands to a clique of size `w v`
with complete joins along edges of `H`. -/
def cliqueBlowup (H : SimpleGraph β) (w : β → ℕ) : SimpleGraph (Σ v : β, Fin (w v)) where
  Adj a b := a ≠ b ∧ (a.1 = b.1 ∨ H.Adj a.1 b.1)
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.elim (fun h1 => Or.inl h1.symm) (fun h2 => Or.inr h2.symm)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- Exact induced-tree invariance under weighted clique blow-up: for every finite connected
nontrivial graph `H` and every positive weight function `w : β → ℕ`,
`largestInducedTreeSize (cliqueBlowup H w) = largestInducedTreeSize H`. -/
theorem cliqueBlowup_tree_eq [Nontrivial β]
    (H : SimpleGraph β) (hconn : H.Connected)
    (w : β → ℕ) (hw : ∀ v, 1 ≤ w v) :
    largestInducedTreeSize (cliqueBlowup H w) = largestInducedTreeSize H := by
  classical
  let G := cliqueBlowup H w
  have : Nonempty (Σ v : β, Fin (w v)) := by
    obtain ⟨v₀⟩ := (inferInstance : Nonempty β)
    exact ⟨⟨v₀, ⟨0, hw v₀⟩⟩⟩
  -- Part 1: `largestInducedTreeSize H ≤ largestInducedTreeSize G` via embedding `v ↦ ⟨v, 0⟩`.
  have hge : largestInducedTreeSize H ≤ largestInducedTreeSize G := by
    have hne : ({n : ℕ | ∃ s : Finset β, s.card = n ∧ (H.induce (s : Set β)).IsTree}).Nonempty := by
      obtain ⟨v₀⟩ := (inferInstance : Nonempty β)
      exact ⟨1, {v₀}, Finset.card_singleton v₀, isTree_induce_singleton H v₀⟩
    unfold largestInducedTreeSize
    refine csSup_le hne ?_
    rintro n ⟨S, rfl, hS⟩
    let emb : β → Σ v : β, Fin (w v) := fun v => ⟨v, ⟨0, hw v⟩⟩
    have hemb_inj : Function.Injective emb := fun a b h => congrArg Sigma.fst h
    let S' : Finset (Σ v : β, Fin (w v)) := S.image emb
    have hS'card : S'.card = S.card := Finset.card_image_of_injective S hemb_inj
    let iso : (H.induce (S : Set β)) ≃g (G.induce (S' : Set (Σ v : β, Fin (w v)))) := {
      toFun := fun x => ⟨emb x.1, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x.1, Finset.mem_coe.mp x.2, rfl⟩)⟩
      invFun := fun y => ⟨y.1.1, by
        obtain ⟨u, huS, hu_eq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp y.2)
        have hfst : u = y.1.1 := congrArg Sigma.fst hu_eq
        exact Finset.mem_coe.mpr (hfst ▸ huS)⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun y => by
        obtain ⟨u, _, hu_eq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp y.2)
        have hfst : u = y.1.1 := congrArg Sigma.fst hu_eq
        exact Subtype.ext (by change emb y.1.1 = y.1; rw [← hfst, hu_eq])
      map_rel_iff' := fun {a b} => by
        change (emb a.1 ≠ emb b.1 ∧ ((emb a.1).1 = (emb b.1).1 ∨ H.Adj (emb a.1).1 (emb b.1).1)) ↔ H.Adj a.1 b.1
        constructor
        · rintro ⟨hne, h1 | h2⟩
          · exact (hne (congrArg emb h1)).elim
          · exact h2
        · intro hadj
          exact ⟨fun h => H.ne_of_adj hadj (congrArg Sigma.fst h), Or.inr hadj⟩
    }
    have hS'tree : (G.induce (S' : Set (Σ v : β, Fin (w v)))).IsTree := by
      refine ⟨iso.connected_iff.mp hS.1, fun {u} p hp => ?_⟩
      exact hS.isAcyclic (p.map iso.symm.toHom) (hp.map iso.symm.injective)
    have hle := card_le_largestInducedTreeSize hS'tree
    rw [hS'card] at hle
    exact hle
  -- Part 2: `largestInducedTreeSize G ≤ largestInducedTreeSize H`.
  have hle : largestInducedTreeSize G ≤ largestInducedTreeSize H := by
    have hne : ({n : ℕ | ∃ s : Finset (Σ v : β, Fin (w v)), s.card = n ∧
        (G.induce (s : Set (Σ v : β, Fin (w v)))).IsTree}).Nonempty := by
      obtain ⟨p₀⟩ := (inferInstance : Nonempty (Σ v : β, Fin (w v)))
      exact ⟨1, {p₀}, Finset.card_singleton p₀, isTree_induce_singleton G p₀⟩
    unfold largestInducedTreeSize
    refine csSup_le hne ?_
    rintro n ⟨T, rfl, hT⟩
    change T.card ≤ largestInducedTreeSize H
    by_cases hT2 : T.card ≤ 2
    · -- Since `H` is connected and nontrivial, `H` has an edge, so `2 ≤ largestInducedTreeSize H`.
      obtain ⟨v₁, v₂, hv12⟩ := exists_pair_ne β
      obtain ⟨p⟩ := hconn.preconnected v₁ v₂
      cases p with
      | nil => exact (hv12 rfl).elim
      | @cons _ u _ hvu _ =>
        have hvu_ne : v₁ ≠ u := H.ne_of_adj hvu
        have hTedge : (H.induce (({v₁, u} : Finset β) : Set β)).IsTree := by
          have h1 := isTree_induce_of_chordless_chain (G := H) [v₁, u] (by simp)
            (by simp [hvu_ne]) (by simp [hvu]) (by intro i j hi hj hij; simp at hi hj; omega)
          have hEq : ([v₁, u].toFinset : Finset β) = {v₁, u} := by ext z; simp
          rwa [hEq] at h1
        have h2le := card_le_largestInducedTreeSize hTedge
        rw [Finset.card_pair hvu_ne] at h2le
        omega
    · -- `3 ≤ T.card`: true twins in any clique fiber would force a triangle in `G.induce T`!
      have hT3 : 3 ≤ T.card := by omega
      have hfst_inj : Set.InjOn Sigma.fst (T : Set (Σ v : β, Fin (w v))) := by
        intro a ha b hb hfst
        by_contra hab
        obtain ⟨c, hcT, hca, hcb⟩ : ∃ c ∈ T, c ≠ a ∧ c ≠ b := by
          have hpos : 0 < ((T.erase a).erase b).card := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hab, hb⟩),
              Finset.card_erase_of_mem ha]; omega
          obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
          exact ⟨c, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc),
            Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc), Finset.ne_of_mem_erase hc⟩
        -- Walk in `G.induce T` from `c` to `a`; extract a vertex `d ∈ T \ {a, b}` adjacent to `a` or `b`!
        obtain ⟨p⟩ := hT.1.preconnected ⟨c, hcT⟩ ⟨a, ha⟩
        have hfind : ∀ {x y : ↥(T : Set (Σ v : β, Fin (w v)))}
            (q : (G.induce (T : Set (Σ v : β, Fin (w v)))).Walk x y),
            (x.1 ≠ a ∧ x.1 ≠ b) → (y.1 = a ∨ y.1 = b) →
            ∃ d ∈ T, d ≠ a ∧ d ≠ b ∧ (G.Adj d a ∨ G.Adj d b) := by
          intro x y q
          induction q with
          | nil => intro hx hy; rcases hy with h | h; exact (hx.1 h).elim; exact (hx.2 h).elim
          | @cons x₁ x₂ y₁ hadj q' ih =>
            intro hx₁ hy₁
            by_cases hx₂ : x₂.1 = a ∨ x₂.1 = b
            · refine ⟨x₁.1, x₁.2, hx₁.1, hx₁.2, ?_⟩
              rcases hx₂ with h | h
              · exact Or.inl (h ▸ hadj)
              · exact Or.inr (h ▸ hadj)
            · push Not at hx₂
              exact ih hx₂ hy₁
        obtain ⟨d, hdT, hda, hdb, hd_adj⟩ := hfind p ⟨hca, hcb⟩ (Or.inl rfl)
        -- Since `a.1 = b.1`, `d` is adjacent to BOTH `a` and `b`!
        have hd_a : G.Adj d a := by
          rcases hd_adj with h | h
          · exact h
          · exact ⟨hda, by rw [hfst]; exact h.2⟩
        have hd_b : G.Adj d b := by
          rcases hd_adj with h | h
          · exact ⟨hdb, by rw [← hfst]; exact h.2⟩
          · exact h
        have hab_G : G.Adj a b := ⟨hab, Or.inl hfst⟩
        let va : ↥(T : Set (Σ v : β, Fin (w v))) := ⟨a, ha⟩
        let vb : ↥(T : Set (Σ v : β, Fin (w v))) := ⟨b, hb⟩
        let vd : ↥(T : Set (Σ v : β, Fin (w v))) := ⟨d, hdT⟩
        let cyc : (G.induce (T : Set (Σ v : β, Fin (w v)))).Walk va va :=
          Walk.cons (show (G.induce (T : Set (Σ v : β, Fin (w v)))).Adj va vb from hab_G)
            (Walk.cons (show (G.induce (T : Set (Σ v : β, Fin (w v)))).Adj vb vd from hd_b.symm)
              (Walk.cons (show (G.induce (T : Set (Σ v : β, Fin (w v)))).Adj vd va from hd_a) Walk.nil))
        have hcyc : cyc.IsCycle := by
          refine ⟨⟨?_, by simp [cyc]⟩, ?_⟩
          · rw [Walk.isTrail_def]
            simp only [cyc, Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
              List.not_mem_nil, or_false, Sym2.eq_iff, List.nodup_nil, and_true, va, vb, vd,
              Subtype.mk.injEq]
            have hab' : b ≠ a := Ne.symm hab
            have hda' : a ≠ d := Ne.symm hda
            have hdb' : b ≠ d := Ne.symm hdb
            tauto
          · simp only [cyc, Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
              List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true, va, vb, vd,
              Subtype.mk.injEq]
            have hab' : b ≠ a := Ne.symm hab
            have hda' : a ≠ d := Ne.symm hda
            have hdb' : b ≠ d := Ne.symm hdb
            tauto
        exact hT.isAcyclic cyc hcyc
      let S : Finset β := T.image Sigma.fst
      have hScard : S.card = T.card := Finset.card_image_of_injOn hfst_inj
      let invMap : ↥(S : Set β) → ↥(T : Set (Σ v : β, Fin (w v))) := fun u =>
        let h := Finset.mem_image.mp (Finset.mem_coe.mp u.2)
        ⟨h.choose, h.choose_spec.1⟩
      have hinv_fst : ∀ u : ↥(S : Set β), (invMap u).1.1 = u.1 := fun u =>
        (Finset.mem_image.mp (Finset.mem_coe.mp u.2)).choose_spec.2
      let iso : (G.induce (T : Set (Σ v : β, Fin (w v)))) ≃g (H.induce (S : Set β)) := {
        toFun := fun x => ⟨x.1.1, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x.1, Finset.mem_coe.mp x.2, rfl⟩)⟩
        invFun := invMap
        left_inv := fun x => Subtype.ext (hfst_inj (invMap _).2 x.2 (hinv_fst _))
        right_inv := fun u => Subtype.ext (hinv_fst u)
        map_rel_iff' := fun {x y} => by
          change H.Adj x.1.1 y.1.1 ↔ (x.1 ≠ y.1 ∧ (x.1.1 = y.1.1 ∨ H.Adj x.1.1 y.1.1))
          constructor
          · intro hadj
            exact ⟨fun h => H.ne_of_adj hadj (congrArg Sigma.fst h), Or.inr hadj⟩
          · rintro ⟨hne, h1 | h2⟩
            · exact (hne (hfst_inj x.2 y.2 h1)).elim
            · exact h2
      }
      have hStree : (H.induce (S : Set β)).IsTree := by
        refine ⟨iso.connected_iff.mp hT.1, fun {u} p hp => ?_⟩
        exact hT.isAcyclic (p.map iso.symm.toHom) (hp.map iso.symm.injective)
      have hleS := card_le_largestInducedTreeSize hStree
      rw [hScard] at hleS
      exact hleS
  exact le_antisymm hle hge

omit [Fintype β] [DecidableEq β] in
private lemma blowup_walk_isChain_support {γ : Type*} {G : SimpleGraph γ} :
    ∀ {u v : γ} (p : G.Walk u v), p.support.IsChain G.Adj
  | _, _, Walk.nil => List.IsChain.singleton _
  | _, _, @Walk.cons _ _ _ w _ hadj p' => by
    rw [Walk.support_cons]
    cases hp : p'.support with
    | nil => exact (p'.support_ne_nil hp).elim
    | cons b t =>
      have hb : b = w := by
        have := congrArg List.head? hp
        rw [List.head?_eq_some_head p'.support_ne_nil, p'.head_support] at this
        simp at this
        exact this.symm
      rw [List.isChain_cons_cons]
      refine ⟨hb ▸ hadj, hp ▸ blowup_walk_isChain_support p'⟩

omit [Fintype β] in
/-- Lifting traceability along a weighted clique blow-up: if `H` has a Hamiltonian path, then
`cliqueBlowup H w` has a Hamiltonian path for every positive weight function `w`. -/
theorem cliqueBlowup_hasHamiltonianPath_of_base
    (H : SimpleGraph β) (w : β → ℕ) (hw : ∀ v, 1 ≤ w v)
    (hham : HasHamiltonianPath H) :
    HasHamiltonianPath (cliqueBlowup H w) := by
  classical
  obtain ⟨a, b, p, hp⟩ := hham
  let L0 := p.support
  have hL0_nd : L0.Nodup := by
    rw [List.nodup_iff_count_le_one]; intro v; change p.support.count v ≤ 1; rw [hp v]
  have hL0_ch : L0.IsChain H.Adj := blowup_walk_isChain_support p
  have hL0_cov : ∀ v : β, v ∈ L0 := fun v => List.count_pos_iff.mp (by
    change 0 < p.support.count v; rw [hp v]; omega)
  let fiber (v : β) : List (Σ u : β, Fin (w u)) :=
    (List.finRange (w v)).map (fun i => ⟨v, i⟩)
  have hfib_ne : ∀ v, fiber v ≠ [] := by
    intro v h
    have := congrArg List.length h
    simp [fiber] at this
    have := hw v; omega
  have hfib_nd : ∀ v, (fiber v).Nodup := fun v =>
    (List.nodup_finRange (w v)).map (fun _ _ h => by cases h; rfl)
  have hfib_ch : ∀ v, (fiber v).IsChain (cliqueBlowup H w).Adj := by
    intro v
    rw [List.isChain_iff_getElem]
    intro i hi
    have hlen : (fiber v).length = w v := by simp [fiber]
    have h1 : (fiber v)[i]'(by omega) = ⟨v, ⟨i, by omega⟩⟩ := by simp [fiber]
    have h2 : (fiber v)[i + 1]'hi = ⟨v, ⟨i + 1, by omega⟩⟩ := by simp [fiber]
    rw [h1, h2]
    refine ⟨fun h => ?_, Or.inl rfl⟩
    have := congrArg (fun z : Σ u : β, Fin (w u) => z.2.1) h
    dsimp at this; omega
  have hfib_fst : ∀ v z, z ∈ fiber v → z.1 = v := by
    intro v z hz
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz
    rfl
  let L := L0.flatMap fiber
  have hL_nd : L.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun v _ => hfib_nd v, hL0_nd.imp (fun hne z hz1 hz2 =>
      hne ((hfib_fst _ _ hz1).symm.trans (hfib_fst _ _ hz2)))⟩
  have hL_cov : ∀ z : Σ u : β, Fin (w u), z ∈ L := by
    intro z
    rw [List.mem_flatMap]
    exact ⟨z.1, hL0_cov z.1, List.mem_map.mpr ⟨z.2, List.mem_finRange z.2, rfl⟩⟩
  have hL_ch : L.IsChain (cliqueBlowup H w).Adj := by
    have haux : ∀ M : List β, M.IsChain H.Adj → (M.flatMap fiber).IsChain (cliqueBlowup H w).Adj := by
      intro M
      induction M with
      | nil => intro _; exact List.IsChain.nil
      | cons u t ih =>
        intro hch
        cases t with
        | nil => simpa using hfib_ch u
        | cons v t' =>
          have huv := (List.isChain_cons_cons.mp hch).1
          have ht := ih (List.isChain_cons_cons.mp hch).2
          change (fiber u ++ (fiber v ++ t'.flatMap fiber)).IsChain (cliqueBlowup H w).Adj
          rw [List.isChain_append]
          refine ⟨hfib_ch u, ht, fun x hx y hy => ?_⟩
          rw [Option.mem_def, List.getLast?_eq_some_getLast (hfib_ne u)] at hx
          have htne : fiber v ++ t'.flatMap fiber ≠ [] :=
            List.append_ne_nil_of_left_ne_nil (hfib_ne v) _
          rw [Option.mem_def, List.head?_eq_some_head htne] at hy
          have hxf : x.1 = u := by
            rw [← Option.some.inj hx]; exact hfib_fst u _ (List.getLast_mem (hfib_ne u))
          have hyf : y.1 = v := by
            rw [← Option.some.inj hy, List.head_append_of_ne_nil (hfib_ne v)]
            exact hfib_fst v _ (List.head_mem (hfib_ne v))
          exact ⟨fun h => H.ne_of_adj huv (hxf.symm.trans ((congrArg Sigma.fst h).trans hyf)),
            Or.inr (by rw [hxf, hyf]; exact huv)⟩
    exact haux L0 hL0_ch
  have : Nonempty (Σ u : β, Fin (w u)) := ⟨⟨a, ⟨0, hw a⟩⟩⟩
  exact hasHamiltonianPath_of_chain L hL_nd hL_ch hL_cov

omit [Fintype β] in
/-- Helper: in an acyclic graph `T`, two distinct neighbors of `v` cannot be connected in `T - {v}`. -/
private lemma acyclic_no_path_between_neighbors {T : SimpleGraph β} (hacyc : T.IsAcyclic)
    {v u₁ u₂ : β} (hu1 : T.Adj v u₁) (hu2 : T.Adj v u₂) (h12 : u₁ ≠ u₂) :
    ¬(T.induce (({v} : Finset β)ᶜ : Set β)).Reachable
      ⟨u₁, by simp [(T.ne_of_adj hu1).symm]⟩ ⟨u₂, by simp [(T.ne_of_adj hu2).symm]⟩ := by
  intro hreach
  obtain ⟨w⟩ := hreach
  let p := w.toPath
  have h1 : p.1.IsPath := p.2
  -- Lift `p.1` into `T` avoiding `v`.
  let f : (T.induce (({v} : Finset β)ᶜ : Set β)) →g T :=
    { toFun := Subtype.val, map_rel' := id }
  let q : T.Walk u₁ u₂ := p.1.map f
  have hq_path : q.IsPath := h1.map Subtype.val_injective
  have hv_not_q : v ∉ q.support := by
    intro hvq
    rw [Walk.support_map] at hvq
    obtain ⟨z, _, hzv⟩ := List.mem_map.mp hvq
    have hz_val : z.1 = v := hzv
    exact z.2 (by simpa using hz_val)
  let cyc : T.Walk v v := Walk.cons hu1 (q.concat hu2.symm)
  have hcyc : cyc.IsCycle := by
    have hv_not_qedge : ∀ w : β, s(v, w) ∉ q.edges := fun w hmem =>
      hv_not_q (Walk.fst_mem_support_of_mem_edges q hmem)
    have hv_not_qedge' : ∀ w : β, s(w, v) ∉ q.edges := fun w hmem =>
      hv_not_q (Walk.snd_mem_support_of_mem_edges q hmem)
    refine ⟨⟨?_, by simp [cyc]⟩, ?_⟩
    · rw [Walk.isTrail_def]
      simp only [cyc, Walk.edges_cons, Walk.edges_concat, List.concat_eq_append,
        List.nodup_cons, List.mem_append, List.mem_singleton]
      refine ⟨?_, ?_⟩
      · rintro (h | h)
        · exact hv_not_qedge u₁ h
        · rw [Sym2.eq_iff] at h
          rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact T.ne_of_adj hu2 h1
          · exact h12 h2
      · rw [List.nodup_append]
        refine ⟨hq_path.isTrail.edges_nodup, List.nodup_singleton _, fun e he e' he' hee => ?_⟩
        rw [List.mem_singleton.mp he'] at hee; subst hee
        exact hv_not_qedge' u₂ he
    · simp only [cyc, Walk.support_cons, Walk.support_concat, List.tail_cons]
      rw [List.nodup_append]
      refine ⟨hq_path.support_nodup, List.nodup_singleton _, fun a ha b hb hab => ?_⟩
      rw [List.mem_singleton.mp hb] at hab; subst hab
      exact hv_not_q ha
  exact hacyc cyc hcyc

omit [Fintype β] in
/-- Inductive rooted-subtree closed-endpoint tour in `cliqueBlowup T w` for an acyclic graph `T`. -/
private lemma tree_blowup_subtree_tour
    (T : SimpleGraph β) (hacyc : T.IsAcyclic) (w : β → ℕ)
    (n : ℕ) :
    open scoped Classical in
    ∀ (S : Finset β) (_hScard : S.card ≤ n) (v : β), v ∈ S →
      (T.induce (S : Set β)).Connected →
      (S.filter (T.Adj v)).card + 1 ≤ w v →
      (∀ x ∈ S, x ≠ v → (S.filter (T.Adj x)).card ≤ w x) →
      ∃ (L : List (Σ u : β, Fin (w u))) (hL : L ≠ []),
        L.Nodup ∧ L.IsChain (cliqueBlowup T w).Adj ∧
        (∀ p, p ∈ L ↔ p.1 ∈ S) ∧
        (L.head hL).1 = v ∧ (L.getLast hL).1 = v := by
  classical
  let G := cliqueBlowup T w
  induction n with
  | zero =>
    intro S hScard v hvS
    have : 0 < S.card := Finset.card_pos.mpr ⟨v, hvS⟩
    omega
  | succ n ih =>
    intro S hScard v hvS hSconn hvw hxw
    let Ch : Finset β := S.filter (T.Adj v)
    -- Every vertex of `S.erase v` belongs to a unique component of `T.induce (S.erase v)`,
    -- and each such component contains a unique child `u ∈ Ch`!
    let H := T.induce ((S.erase v : Finset β) : Set β)
    let compOf (u : β) (hu : u ∈ Ch) : Finset β :=
      (S.erase v).filter (fun x => ∃ hx : x ∈ S.erase v,
        H.Reachable ⟨u, Finset.mem_erase.mpr ⟨(T.ne_of_adj (Finset.mem_filter.mp hu).2).symm,
          (Finset.mem_filter.mp hu).1⟩⟩ ⟨x, hx⟩)
    -- Base case: `Ch = ∅`, so `S = {v}`!
    by_cases hCh_emp : Ch = ∅
    · have hSeq : S = {v} := by
        ext x; simp only [Finset.mem_singleton]
        refine ⟨fun hxS => ?_, fun h => h ▸ hvS⟩
        by_contra hxv
        obtain ⟨p⟩ := hSconn.preconnected ⟨v, hvS⟩ ⟨x, hxS⟩
        cases p with
        | nil => exact hxv rfl
        | @cons _ z _ hvz _ =>
          have hzCh : z.1 ∈ Ch := Finset.mem_filter.mpr ⟨z.2, hvz⟩
          rw [hCh_emp] at hzCh; exact Finset.notMem_empty _ hzCh
      let L : List (Σ u : β, Fin (w u)) := (List.finRange (w v)).map (fun i => ⟨v, i⟩)
      have hwv : 1 ≤ w v := by omega
      have hLne : L ≠ [] := by intro h; have := congrArg List.length h; simp [L] at this; omega
      refine ⟨L, hLne, (List.nodup_finRange (w v)).map (fun _ _ h => by cases h; rfl), ?_, ?_, ?_, ?_⟩
      · rw [List.isChain_iff_getElem]
        intro i hi
        have hlen : L.length = w v := by simp [L]
        have h1 : L[i]'(by omega) = ⟨v, ⟨i, by omega⟩⟩ := by simp [L]
        have h2 : L[i + 1]'hi = ⟨v, ⟨i + 1, by omega⟩⟩ := by simp [L]
        rw [h1, h2]
        refine ⟨fun h => ?_, Or.inl rfl⟩
        have := congrArg (fun z : Σ u : β, Fin (w u) => z.2.1) h; dsimp at this; omega
      · intro p
        rw [hSeq, Finset.mem_singleton]
        simp only [L, List.mem_map, List.mem_finRange, true_and]
        exact ⟨fun ⟨i, hi⟩ => (congrArg Sigma.fst hi).symm,
          fun h => by cases p with | mk u i => dsimp at h; subst h; exact ⟨i, rfl⟩⟩
      · obtain ⟨i, _, hi⟩ := List.mem_map.mp (List.head_mem hLne)
        exact (congrArg Sigma.fst hi).symm
      · obtain ⟨i, _, hi⟩ := List.mem_map.mp (List.getLast_mem hLne)
        exact (congrArg Sigma.fst hi).symm
    · -- `Ch.Nonempty`: get a tour `L_u` for each `u ∈ Ch` via `ih`, then interleave with `C_v`!
      have hCh_ne : Ch.Nonempty := Finset.nonempty_iff_ne_empty.mpr hCh_emp
      have hCh_sub_er : Ch ⊆ S.erase v := fun u hu =>
        Finset.mem_erase.mpr ⟨(T.ne_of_adj (Finset.mem_filter.mp hu).2).symm, (Finset.mem_filter.mp hu).1⟩
      -- Every `x ∈ S.erase v` belongs to `compOf u hu` for some `u ∈ Ch`.
      have hcov_er : ∀ x ∈ S.erase v, ∃ (u : β) (hu : u ∈ Ch), x ∈ compOf u hu := by
        intro x hx
        have hxS : x ∈ S := Finset.mem_of_mem_erase hx
        have hxv : x ≠ v := Finset.ne_of_mem_erase hx
        obtain ⟨p⟩ := hSconn.preconnected ⟨x, hxS⟩ ⟨v, hvS⟩
        have hwalk : ∀ {a b : ↥(S : Set β)} (q : (T.induce (S : Set β)).Walk a b),
            (ha : a.1 ∈ S.erase v) → b.1 = v →
            ∃ (u : β) (hu : u ∈ Ch), a.1 ∈ compOf u hu := by
          intro a b q
          induction q with
          | nil => intro ha hb; exact (Finset.ne_of_mem_erase ha hb).elim
          | @cons a₁ a₂ b₁ hadj q' ihq =>
            intro ha₁ hb₁
            by_cases ha₂v : a₂.1 = v
            · have ha1Ch : a₁.1 ∈ Ch := Finset.mem_filter.mpr ⟨a₁.2, ha₂v ▸ hadj.symm⟩
              exact ⟨a₁.1, ha1Ch, Finset.mem_filter.mpr ⟨ha₁, ha₁, SimpleGraph.Reachable.refl _⟩⟩
            · have ha₂er : a₂.1 ∈ S.erase v := Finset.mem_erase.mpr ⟨ha₂v, a₂.2⟩
              obtain ⟨u, hu, ha₂c⟩ := ihq ha₂er hb₁
              obtain ⟨_, _, hreach⟩ := Finset.mem_filter.mp ha₂c
              refine ⟨u, hu, Finset.mem_filter.mpr ⟨ha₁, ha₁,
                hreach.trans (SimpleGraph.Adj.reachable (show H.Adj ⟨a₂.1, ha₂er⟩ ⟨a₁.1, ha₁⟩ from hadj.symm))⟩⟩
        exact hwalk p hx rfl
      -- Distinct children `u₁ ≠ u₂` in `Ch` have disjoint `compOf` sets (by acyclicity of `T`!).
      have hdisj_comp : ∀ u₁ (hu₁ : u₁ ∈ Ch) u₂ (hu₂ : u₂ ∈ Ch), u₁ ≠ u₂ →
          Disjoint (compOf u₁ hu₁) (compOf u₂ hu₂) := by
        intro u₁ hu₁ u₂ hu₂ h12
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        obtain ⟨_, hx1, hr1⟩ := Finset.mem_filter.mp hx₁
        obtain ⟨_, hx2, hr2⟩ := Finset.mem_filter.mp hx₂
        have hreachH : H.Reachable ⟨u₁, hCh_sub_er hu₁⟩ ⟨u₂, hCh_sub_er hu₂⟩ :=
          hr1.trans ((show H.Reachable ⟨x, hx1⟩ ⟨x, hx2⟩ from SimpleGraph.Reachable.refl _).trans hr2.symm)
        -- Lift `hreachH` to `T.induce ({v}ᶜ)` and contradict `acyclic_no_path_between_neighbors`!
        let f : H →g T.induce (({v} : Finset β)ᶜ : Set β) :=
          { toFun := fun z => ⟨z.1, by simp [Finset.ne_of_mem_erase z.2]⟩, map_rel' := id }
        exact acyclic_no_path_between_neighbors hacyc
          (Finset.mem_filter.mp hu₁).2 (Finset.mem_filter.mp hu₂).2 h12 (hreachH.map f)
      -- Each `compOf u hu` satisfies the induction hypothesis of `ih`!
      have htour_u : ∀ u (hu : u ∈ Ch),
          ∃ (Lu : List (Σ z : β, Fin (w z))) (hLu : Lu ≠ []),
            Lu.Nodup ∧ Lu.IsChain G.Adj ∧
            (∀ p, p ∈ Lu ↔ p.1 ∈ compOf u hu) ∧
            (Lu.head hLu).1 = u ∧ (Lu.getLast hLu).1 = u := by
        intro u hu
        let Su := compOf u hu
        have hSu_sub_er : Su ⊆ S.erase v := Finset.filter_subset _ _
        have hSu_sub_S : Su ⊆ S := hSu_sub_er.trans (Finset.erase_subset v S)
        have hSu_card : Su.card ≤ n := by
          have h1 : Su.card ≤ (S.erase v).card := Finset.card_le_card hSu_sub_er
          rw [Finset.card_erase_of_mem hvS] at h1; omega
        have huSu : u ∈ Su := Finset.mem_filter.mpr ⟨hCh_sub_er hu, hCh_sub_er hu, SimpleGraph.Reachable.refl _⟩
        have hSu_conn : (T.induce (Su : Set β)).Connected := by
          refine { preconnected := fun a b => ?_, nonempty := ⟨⟨u, huSu⟩⟩ }
          have hto_u : ∀ z : ↥(Su : Set β), (T.induce (Su : Set β)).Reachable ⟨u, huSu⟩ z := by
            intro z
            obtain ⟨_, hzer, hreach⟩ := Finset.mem_filter.mp z.2
            obtain ⟨q⟩ := hreach
            have hlift : ∀ {p₁ p₂ : ↥((S.erase v : Finset β) : Set β)} (wp : H.Walk p₁ p₂)
                (hp1 : H.Reachable ⟨u, hCh_sub_er hu⟩ p₁),
                (T.induce (Su : Set β)).Reachable
                  ⟨p₁.1, Finset.mem_filter.mpr ⟨p₁.2, p₁.2, hp1⟩⟩
                  ⟨p₂.1, Finset.mem_filter.mpr ⟨p₂.2, p₂.2, hp1.trans wp.reachable⟩⟩ := by
              intro p₁ p₂ wp
              induction wp with
              | nil => intro _; exact SimpleGraph.Reachable.refl _
              | @cons a₁ a₂ b₁ hadj wp' ihw =>
                intro ha1
                have ha2 : H.Reachable ⟨u, hCh_sub_er hu⟩ a₂ := ha1.trans hadj.reachable
                have hstep : (T.induce (Su : Set β)).Adj
                    ⟨a₁.1, Finset.mem_filter.mpr ⟨a₁.2, a₁.2, ha1⟩⟩
                    ⟨a₂.1, Finset.mem_filter.mpr ⟨a₂.2, a₂.2, ha2⟩⟩ := hadj
                exact hstep.reachable.trans (ihw ha2)
            exact hlift q (SimpleGraph.Reachable.refl _)
          exact (hto_u a).symm.trans (hto_u b)
        have hu_deg : (Su.filter (T.Adj u)).card + 1 ≤ w u := by
          have hv_notSu : v ∉ Su := fun h => (Finset.ne_of_mem_erase (hSu_sub_er h)) rfl
          have hsub : insert v (Su.filter (T.Adj u)) ⊆ S.filter (T.Adj u) := by
            intro y hy
            rcases Finset.mem_insert.mp hy with rfl | hyf
            · exact Finset.mem_filter.mpr ⟨hvS, (Finset.mem_filter.mp hu).2.symm⟩
            · exact Finset.mem_filter.mpr ⟨hSu_sub_S (Finset.mem_filter.mp hyf).1, (Finset.mem_filter.mp hyf).2⟩
          have hle1 := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem (fun h => hv_notSu (Finset.mem_filter.mp h).1)] at hle1
          have hle2 := hxw u (Finset.mem_filter.mp hu).1 (T.ne_of_adj (Finset.mem_filter.mp hu).2).symm
          omega
        have hx_deg : ∀ x ∈ Su, x ≠ u → (Su.filter (T.Adj x)).card ≤ w x := by
          intro x hxSu _
          have hxS : x ∈ S := hSu_sub_S hxSu
          have hxv : x ≠ v := Finset.ne_of_mem_erase (hSu_sub_er hxSu)
          have hle1 : (Su.filter (T.Adj x)).card ≤ (S.filter (T.Adj x)).card :=
            Finset.card_le_card (Finset.filter_subset_filter _ hSu_sub_S)
          exact le_trans hle1 (hxw x hxS hxv)
        exact ih Su hSu_card u huSu hSu_conn hu_deg hx_deg
      -- Interleave the `c = Ch.card` tours `Lu` with `c + 1` nonempty slices of `C_v`!
      let chList : List β := Ch.toList
      have hch_nd : chList.Nodup := Ch.nodup_toList
      have hch_len : chList.length = Ch.card := Finset.length_toList Ch
      have hch_mem : ∀ u, u ∈ chList ↔ u ∈ Ch := fun u => Finset.mem_toList
      set c := Ch.card
      have hc1 : 1 ≤ c := Finset.Nonempty.card_pos hCh_ne
      -- Build `[v_0] ++ L_{u_0} ++ [v_1] ++ L_{u_1} ++ ... ++ [v_{c-1}] ++ L_{u_{c-1}} ++ rest_v`!
      let mkTour : (i : Fin c) → List (Σ z : β, Fin (w z)) := fun i =>
        let u := chList[i.1]'(by omega)
        have hu : u ∈ Ch := (hch_mem u).mp (List.getElem_mem _)
        (htour_u u hu).choose
      have hmk_spec : ∀ (i : Fin c),
          let u := chList[i.1]'(by omega)
          ∃ (hL : mkTour i ≠ []),
            (mkTour i).Nodup ∧ (mkTour i).IsChain G.Adj ∧
            (∀ p, p ∈ mkTour i ↔ p.1 ∈ compOf u ((hch_mem u).mp (List.getElem_mem _))) ∧
            ((mkTour i).head hL).1 = u ∧ ((mkTour i).getLast hL).1 = u := by
        intro i
        exact (htour_u (chList[i.1]'(by omega)) ((hch_mem _).mp (List.getElem_mem _))).choose_spec
      let piece (i : Fin c) : List (Σ z : β, Fin (w z)) :=
        ⟨v, ⟨i.1, by omega⟩⟩ :: mkTour i
      let restV : List (Σ z : β, Fin (w z)) :=
        ((List.finRange (w v)).drop c).map (fun j => ⟨v, j⟩)
      let L : List (Σ z : β, Fin (w z)) :=
        ((List.finRange c).flatMap piece) ++ restV
      have hrest_ne : restV ≠ [] := by
        intro h; have := congrArg List.length h; simp [restV, List.length_drop] at this; omega
      have hrest_nd : restV.Nodup :=
        ((List.nodup_finRange (w v)).sublist (List.drop_sublist c _)).map (fun _ _ h => by cases h; rfl)
      have hrest_ch : restV.IsChain G.Adj := by
        rw [List.isChain_iff_getElem]
        intro i hi
        have hlen : restV.length = w v - c := by simp [restV, List.length_drop]
        have h1 : restV[i]'(by omega) = ⟨v, ⟨c + i, by omega⟩⟩ := by simp [restV]
        have h2 : restV[i + 1]'hi = ⟨v, ⟨c + (i + 1), by omega⟩⟩ := by simp [restV]
        rw [h1, h2]
        refine ⟨fun h => ?_, Or.inl rfl⟩
        have := congrArg (fun z : Σ z : β, Fin (w z) => z.2.1) h; dsimp at this; omega
      have hpiece_ne : ∀ i : Fin c, piece i ≠ [] := fun _ => List.cons_ne_nil _ _
      have hpiece_nd : ∀ i : Fin c, (piece i).Nodup := by
        intro i
        obtain ⟨_, hnd, _, hcov, _, _⟩ := hmk_spec i
        refine List.nodup_cons.mpr ⟨fun hm => ?_, hnd⟩
        have hv_in := (hcov _).mp hm
        exact (Finset.ne_of_mem_erase (Finset.mem_filter.mp hv_in).1) rfl
      have hpiece_ch : ∀ i : Fin c, (piece i).IsChain G.Adj := by
        intro i
        obtain ⟨hLne, _, hch, _, hhead, _⟩ := hmk_spec i
        cases hm : mkTour i with
        | nil => exact (hLne hm).elim
        | cons a t =>
          simp only [piece, hm, List.isChain_cons_cons]
          have haf : a.1 = chList[i.1]'(by omega) := by
            have : (mkTour i).head hLne = a := by simp [hm]
            rw [← this]; exact hhead
          have hv_adj : T.Adj v a.1 := by
            rw [haf]; exact (Finset.mem_filter.mp ((hch_mem _).mp (List.getElem_mem _))).2
          exact ⟨⟨fun h => T.ne_of_adj hv_adj (congrArg Sigma.fst h), Or.inr hv_adj⟩, hm ▸ hch⟩
      have hpiece_disj : ∀ i j : Fin c, i ≠ j → List.Disjoint (piece i) (piece j) := by
        intro i j hij z hz1 hz2
        obtain ⟨_, _, _, hcov1, _, _⟩ := hmk_spec i
        obtain ⟨_, _, _, hcov2, _, _⟩ := hmk_spec j
        rcases List.mem_cons.mp hz1 with rfl | hz1'
        · rcases List.mem_cons.mp hz2 with heq | hz2'
          · have := congrArg (fun p : Σ z : β, Fin (w z) => p.2.1) heq
            dsimp at this; exact hij (Fin.ext this)
          · exact (Finset.ne_of_mem_erase (Finset.mem_filter.mp ((hcov2 _).mp hz2')).1) rfl
        · rcases List.mem_cons.mp hz2 with rfl | hz2'
          · exact (Finset.ne_of_mem_erase (Finset.mem_filter.mp ((hcov1 _).mp hz1')).1) rfl
          · have hne_u : chList[i.1]'(by omega) ≠ chList[j.1]'(by omega) := fun h =>
              hij (Fin.ext ((List.Nodup.getElem_inj_iff hch_nd).mp h))
            exact Finset.disjoint_left.mp
              (hdisj_comp (chList[i.1]'(by omega)) ((hch_mem _).mp (List.getElem_mem _))
                (chList[j.1]'(by omega)) ((hch_mem _).mp (List.getElem_mem _)) hne_u)
              ((hcov1 z).mp hz1') ((hcov2 z).mp hz2')
      have hLne : L ≠ [] := List.append_ne_nil_of_right_ne_nil _ hrest_ne
      have hLnd : L.Nodup := by
        rw [List.nodup_append]
        refine ⟨?_, hrest_nd, fun a ha b hb hab => ?_⟩
        · rw [List.nodup_flatMap]
          exact ⟨fun i _ => hpiece_nd i, (List.nodup_finRange c).imp (fun hne => hpiece_disj _ _ hne)⟩
        · subst hab
          obtain ⟨i, _, hai⟩ := List.mem_flatMap.mp ha
          obtain ⟨j, hj_drop, rfl⟩ := List.mem_map.mp hb
          have hj_ge : c ≤ j.1 := by
            obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hj_drop
            simp only [List.getElem_drop, List.getElem_finRange] at hget
            have := congrArg Fin.val hget; dsimp at this; omega
          rcases List.mem_cons.mp hai with heq | hai'
          · have := congrArg (fun p : Σ z : β, Fin (w z) => p.2.1) heq
            dsimp at this; omega
          · obtain ⟨_, _, _, hcovi, _, _⟩ := hmk_spec i
            exact (Finset.ne_of_mem_erase (Finset.mem_filter.mp ((hcovi _).mp hai')).1) rfl
      have hLch : L.IsChain G.Adj := by
        have hstep_adj : ∀ (i : Fin c) (y : Σ z : β, Fin (w z)), y.1 = v →
            G.Adj ((piece i).getLast (hpiece_ne i)) y := by
          intro i y hy
          obtain ⟨hMne, _, _, _, _, hlast⟩ := hmk_spec i
          have hplast : (piece i).getLast (hpiece_ne i) = (mkTour i).getLast hMne := by
            simp [piece, hMne]
          rw [hplast]
          have hTadj : T.Adj ((mkTour i).getLast hMne).1 v := by
            rw [hlast]; exact (Finset.mem_filter.mp ((hch_mem _).mp (List.getElem_mem _))).2.symm
          exact ⟨fun h => T.ne_of_adj hTadj ((congrArg Sigma.fst h).trans hy), Or.inr (hy.symm ▸ hTadj)⟩
        have hflat_ch : ∀ M : List (Fin c), (M.flatMap piece).IsChain G.Adj := by
          intro M
          induction M with
          | nil => exact List.IsChain.nil
          | cons i t iht =>
            cases t with
            | nil => simpa using hpiece_ch i
            | cons j t' =>
              change (piece i ++ (piece j ++ t'.flatMap piece)).IsChain G.Adj
              rw [List.isChain_append]
              refine ⟨hpiece_ch i, iht, fun x hx y hy => ?_⟩
              rw [Option.mem_def, List.getLast?_eq_some_getLast (hpiece_ne i)] at hx
              have htne : piece j ++ t'.flatMap piece ≠ [] :=
                List.append_ne_nil_of_left_ne_nil (hpiece_ne j) _
              rw [Option.mem_def, List.head?_eq_some_head htne] at hy
              rw [← Option.some.inj hx, ← Option.some.inj hy, List.head_append_of_ne_nil (hpiece_ne j)]
              exact hstep_adj i _ rfl
        rw [List.isChain_append]
        refine ⟨hflat_ch (List.finRange c), hrest_ch, fun x hx y hy => ?_⟩
        have hfr_ne : List.finRange c ≠ [] := by intro h; have := congrArg List.length h; simp at this; omega
        have hfl_ne : (List.finRange c).flatMap piece ≠ [] := by
          intro h
          have : (⟨v, ⟨0, by omega⟩⟩ : Σ z : β, Fin (w z)) ∈ (List.finRange c).flatMap piece :=
            List.mem_flatMap.mpr ⟨⟨0, by omega⟩, List.mem_finRange _, List.mem_cons_self⟩
          rw [h] at this; cases this
        rw [Option.mem_def, List.getLast?_eq_some_getLast hfl_ne] at hx
        rw [Option.mem_def, List.head?_eq_some_head hrest_ne] at hy
        have hhy : y.1 = v := by
          rw [← Option.some.inj hy]
          obtain ⟨j, _, hj⟩ := List.mem_map.mp (List.head_mem hrest_ne)
          exact (congrArg Sigma.fst hj).symm
        -- Last element of `flatMap piece` is last element of `piece ⟨c - 1, _⟩`!
        have hx_eq : x = (piece ⟨c - 1, by omega⟩).getLast (hpiece_ne _) := by
          rw [← Option.some.inj hx]
          have hfr_split : List.finRange c = (List.finRange c).dropLast ++ [⟨c - 1, by omega⟩] := by
            have h1 := (List.dropLast_append_getLast hfr_ne).symm
            have h2 : (List.finRange c).getLast hfr_ne = ⟨c - 1, by omega⟩ := by
              rw [List.getLast_eq_getElem hfr_ne]; simp
            rwa [h2] at h1
          have hfl_split : (List.finRange c).flatMap piece =
              ((List.finRange c).dropLast.flatMap piece) ++ piece ⟨c - 1, by omega⟩ := by
            conv_lhs => rw [hfr_split, List.flatMap_append, List.flatMap_singleton]
          simp only [hfl_split, List.getLast_append_of_ne_nil _ (hpiece_ne _)]
        rw [hx_eq]
        exact hstep_adj ⟨c - 1, by omega⟩ y hhy
      have hLcov : ∀ p, p ∈ L ↔ p.1 ∈ S := by
        intro p
        simp only [L, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
        constructor
        · rintro (⟨i, hpi⟩ | hpr)
          · rcases List.mem_cons.mp hpi with rfl | hpi'
            · exact hvS
            · obtain ⟨_, _, _, hcovi, _, _⟩ := hmk_spec i
              exact Finset.mem_of_mem_erase (Finset.mem_filter.mp ((hcovi p).mp hpi')).1
          · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hpr; exact hvS
        · intro hpS
          by_cases hpv : p.1 = v
          · cases p with
            | mk u j =>
              dsimp at hpv; subst u
              by_cases hjc : j.1 < c
              · exact Or.inl ⟨⟨j.1, hjc⟩, List.mem_cons_self⟩
              · right
                refine List.mem_map.mpr ⟨j, ?_, rfl⟩
                have hidx : j.1 - c < ((List.finRange (w v)).drop c).length := by
                  simp [List.length_drop]; omega
                have hget : ((List.finRange (w v)).drop c)[j.1 - c]'hidx = j := by
                  apply Fin.ext; simp; omega
                exact hget ▸ List.getElem_mem hidx
          · have hper : p.1 ∈ S.erase v := Finset.mem_erase.mpr ⟨hpv, hpS⟩
            obtain ⟨u, hu, hpc⟩ := hcov_er p.1 hper
            obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem ((hch_mem u).mpr hu)
            left
            refine ⟨⟨idx, by omega⟩, List.mem_cons_of_mem _ ?_⟩
            obtain ⟨_, _, _, hcov_idx, _, _⟩ := hmk_spec ⟨idx, by omega⟩
            exact (hcov_idx p).mpr (by simpa only [hget] using hpc)
      have hLhead : (L.head hLne).1 = v := by
        have hfl_ne : (List.finRange c).flatMap piece ≠ [] := by
          intro h
          have : (⟨v, ⟨0, by omega⟩⟩ : Σ z : β, Fin (w z)) ∈ (List.finRange c).flatMap piece :=
            List.mem_flatMap.mpr ⟨⟨0, by omega⟩, List.mem_finRange _, List.mem_cons_self⟩
          rw [h] at this; cases this
        have h1 : L.head hLne = ((List.finRange c).flatMap piece).head hfl_ne :=
          List.head_append_of_ne_nil hfl_ne
        have hfr_ne : List.finRange c ≠ [] := by
          intro h; have := congrArg List.length h; simp at this; omega
        have hfr_head : (List.finRange c).head hfr_ne = ⟨0, by omega⟩ := by
          rw [List.head_eq_getElem_zero hfr_ne]; simp
        have hfr_cons : List.finRange c = ⟨0, by omega⟩ :: (List.finRange c).tail := by
          rw [← hfr_head, List.cons_head_tail hfr_ne]
        have hfl_eq : (List.finRange c).flatMap piece =
            piece ⟨0, by omega⟩ ++ (List.finRange c).tail.flatMap piece := by
          conv_lhs => rw [hfr_cons, List.flatMap_cons]
        have h2 : ((List.finRange c).flatMap piece).head hfl_ne = (piece ⟨0, by omega⟩).head (hpiece_ne _) := by
          simp only [hfl_eq, List.head_append_of_ne_nil (hpiece_ne _)]
        rw [h1, h2]; rfl
      have hLlast : (L.getLast hLne).1 = v := by
        have h1 : L.getLast hLne = restV.getLast hrest_ne := List.getLast_append_of_ne_nil _ hrest_ne
        rw [h1]
        obtain ⟨j, _, hj⟩ := List.mem_map.mp (List.getLast_mem hrest_ne)
        exact (congrArg Sigma.fst hj).symm
      exact ⟨L, hLne, hLnd, hLch, hLcov, hLhead, hLlast⟩

/-- **COMPLETE ALL-`κ` TREE CLIQUE-BLOWUP CHORDAL RESOLUTION (`tree_cliqueBlowup_wow199_complete`)**:
For **every** finite tree `T` (`|V(T)| ≥ 2`, arbitrary diameter/branching) and **every** positive
weight function `w : V(T) → ℕ`, if `G := cliqueBlowup T w` satisfies WOWII Conjecture 199
(`largestInducedTreeSize G - 2 ≤ vertexConnectivity G`), then `HasHamiltonianPath G`! -/
theorem tree_cliqueBlowup_wow199_complete [Nontrivial β]
    (T : SimpleGraph β) (hT : T.IsTree)
    (w : β → ℕ) (hw : ∀ v, 1 ≤ w v)
    (hκ : largestInducedTreeSize (cliqueBlowup T w) - 2 ≤ vertexConnectivity (cliqueBlowup T w)) :
    HasHamiltonianPath (cliqueBlowup T w) := by
  classical
  let G := cliqueBlowup T w
  set m := Fintype.card β
  have hm2 : 2 ≤ m := Fintype.one_lt_card
  -- Base case `m = 2`: `T ≅ K₂` is traceable, so `cliqueBlowup T w` is traceable!
  by_cases hm3 : m ≤ 2
  · obtain ⟨u, v, huv⟩ := exists_pair_ne β
    have huniv : ∀ z : β, z = u ∨ z = v := by
      intro z
      by_contra h
      push Not at h
      have h3 : ({u, v, z} : Finset β).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [huv, Ne.symm h.1]), Finset.card_pair (Ne.symm h.2)]
      have := Finset.card_le_univ ({u, v, z} : Finset β)
      omega
    have hadj : T.Adj u v := by
      obtain ⟨p⟩ := hT.1.preconnected u v
      cases p with
      | nil => exact (huv rfl).elim
      | @cons _ z _ huz _ =>
        by_cases hzu : z = u
        · subst hzu; exact (T.loopless.irrefl z huz).elim
        · have hzv : z = v := (huniv z).resolve_left hzu
          subst hzv; exact huz
    have hhamT : HasHamiltonianPath T :=
      hasHamiltonianPath_of_chain [u, v] (by simp [huv]) (by simp [hadj])
        (fun z => by rcases huniv z with rfl | rfl <;> simp)
    exact cliqueBlowup_hasHamiltonianPath_of_base T w hw hhamT
  have hm_ge3 : 3 ≤ m := by omega
  -- Step 1: `largestInducedTreeSize G = m`.
  have htreeT : largestInducedTreeSize T = m := by
    have hle : largestInducedTreeSize T ≤ m := by
      have hne : ({n : ℕ | ∃ s : Finset β, s.card = n ∧ (T.induce (s : Set β)).IsTree}).Nonempty := by
        obtain ⟨v₀⟩ := (inferInstance : Nonempty β)
        exact ⟨1, {v₀}, Finset.card_singleton v₀, isTree_induce_singleton T v₀⟩
      unfold largestInducedTreeSize
      refine csSup_le hne ?_
      rintro n ⟨s, rfl, _⟩
      exact Finset.card_le_univ s
    have hge : m ≤ largestInducedTreeSize T := by
      let iso : (T.induce ((Finset.univ : Finset β) : Set β)) ≃g T := {
        toFun := Subtype.val
        invFun := fun v => ⟨v, by simp⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl
      }
      have hTu : (T.induce ((Finset.univ : Finset β) : Set β)).IsTree := by
        refine ⟨iso.connected_iff.mpr hT.1, fun {u} p hp => ?_⟩
        exact hT.isAcyclic (p.map iso.toHom) (hp.map iso.injective)
      have := card_le_largestInducedTreeSize hTu
      simpa [m] using this
    exact le_antisymm hle hge
  have htreeG : largestInducedTreeSize G = m := by
    rw [cliqueBlowup_tree_eq T hT.1 w hw, htreeT]
  -- Step 2: Every internal vertex `v` (`2 ≤ deg_T(v)`) is a separator of `G` of size `w v`, so `m - 2 ≤ w v`!
  have hdeg_cut : ∀ v : β, 2 ≤ (Finset.univ.filter (T.Adj v)).card → m - 2 ≤ w v := by
    intro v hdeg
    obtain ⟨u₁, hu1, u₂, hu2, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.filter (T.Adj v)).card)
    have hv1 : T.Adj v u₁ := (Finset.mem_filter.mp hu1).2
    have hv2 : T.Adj v u₂ := (Finset.mem_filter.mp hu2).2
    let Cv : Finset (Σ z : β, Fin (w z)) := Finset.univ.filter (fun p => p.1 = v)
    have hCv_card : Cv.card = w v := by
      have hbij : Cv.card = (Finset.univ : Finset (Fin (w v))).card :=
        Finset.card_bij (fun p hp => by
          have hpv : p.1 = v := (Finset.mem_filter.mp hp).2
          exact hpv ▸ p.2)
          (fun _ _ => Finset.mem_univ _)
          (fun a ha b hb heq => by
            have hav : a.1 = v := (Finset.mem_filter.mp ha).2
            have hbv : b.1 = v := (Finset.mem_filter.mp hb).2
            cases a with | mk a1 a2 =>
            cases b with | mk b1 b2 =>
            dsimp at hav hbv heq; subst hav; subst hbv; congr)
          (fun i _ => ⟨⟨v, i⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    have hnc : ¬(G.induce ((Cv : Set (Σ z : β, Fin (w z)))ᶜ)).Connected := by
      intro hconnC
      have hu1_not : (⟨u₁, ⟨0, hw u₁⟩⟩ : Σ z : β, Fin (w z)) ∉ Cv := by
        simp [Cv, (T.ne_of_adj hv1).symm]
      have hu2_not : (⟨u₂, ⟨0, hw u₂⟩⟩ : Σ z : β, Fin (w z)) ∉ Cv := by
        simp [Cv, (T.ne_of_adj hv2).symm]
      obtain ⟨p⟩ := hconnC.preconnected ⟨⟨u₁, ⟨0, hw u₁⟩⟩, hu1_not⟩ ⟨⟨u₂, ⟨0, hw u₂⟩⟩, hu2_not⟩
      have hproj : ∀ {x y : ↥((Cv : Set (Σ z : β, Fin (w z)))ᶜ)}
          (q : (G.induce ((Cv : Set (Σ z : β, Fin (w z)))ᶜ)).Walk x y),
          (T.induce (({v} : Finset β)ᶜ : Set β)).Reachable
            ⟨x.1.1, by simp [show x.1.1 ≠ v from fun h => x.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)]⟩
            ⟨y.1.1, by simp [show y.1.1 ≠ v from fun h => y.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)]⟩ := by
        intro x y q
        induction q with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons a b c hadj _ ih =>
          rcases hadj.2 with hsame | hTadj
          · have heq : (⟨a.1.1, by simp [show a.1.1 ≠ v from fun h => a.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)]⟩ :
                ↥(({v} : Finset β)ᶜ : Set β)) =
                ⟨b.1.1, by simp [show b.1.1 ≠ v from fun h => b.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)]⟩ :=
              Subtype.ext hsame
            rw [heq]; exact ih
          · exact (SimpleGraph.Adj.reachable (show (T.induce (({v} : Finset β)ᶜ : Set β)).Adj
              ⟨a.1.1, by simp [show a.1.1 ≠ v from fun h => a.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)]⟩
              ⟨b.1.1, by simp [show b.1.1 ≠ v from fun h => b.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)]⟩
              from hTadj)).trans ih
      exact acyclic_no_path_between_neighbors hT.isAcyclic hv1 hv2 h12 (hproj p)
    have hGcard : 2 ≤ Fintype.card (Σ z : β, Fin (w z)) := by
      have h1 : Fintype.card (Σ z : β, Fin (w z)) = ∑ z : β, w z := by
        simp [Fintype.card_sigma, Fintype.card_fin]
      have h2 : m ≤ ∑ z : β, w z := by
        calc m = ∑ _z : β, 1 := by simp [m]
          _ ≤ ∑ z : β, w z := Finset.sum_le_sum (fun z _ => hw z)
      omega
    have hκ_le : vertexConnectivity G ≤ w v := by
      have hnot1 : ¬Fintype.card (Σ z : β, Fin (w z)) ≤ 1 := by omega
      unfold vertexConnectivity; simp only [hnot1, ↓reduceIte]
      exact Nat.sInf_le ⟨Cv, hCv_card, Or.inl hnc⟩
    change largestInducedTreeSize G - 2 ≤ vertexConnectivity G at hκ
    omega
  -- Step 3: Pick a root `r : β` maximizing degree `d(r) = (Finset.univ.filter (T.Adj r)).card`.
  obtain ⟨r, _, hr_max⟩ := Finset.exists_max_image (Finset.univ : Finset β)
    (fun v => (Finset.univ.filter (T.Adj v)).card) Finset.univ_nonempty
  set d := (Finset.univ.filter (T.Adj r)).card
  have hd_ge2 : 2 ≤ d := by
    by_contra hlt
    -- Connected graph on `≥ 3` vertices cannot have max degree `≤ 1`!
    obtain ⟨v₁, v₂, hv12⟩ := exists_pair_ne β
    obtain ⟨v₃, hv31, hv32⟩ : ∃ v₃ : β, v₃ ≠ v₁ ∧ v₃ ≠ v₂ := by
      have hpos : 0 < ((Finset.univ.erase v₁).erase v₂).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hv12, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
      obtain ⟨v₃, hv₃⟩ := Finset.card_pos.mp hpos
      exact ⟨v₃, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hv₃), Finset.ne_of_mem_erase hv₃⟩
    obtain ⟨p1⟩ := hT.1.preconnected v₁ v₂
    obtain ⟨p2⟩ := hT.1.preconnected v₁ v₃
    cases p1 with
    | nil => exact hv12 rfl
    | @cons _ a _ hv1a _ =>
      have ha_eq : ∀ z, T.Adj v₁ z → z = a := by
        intro z hv1z
        by_contra hza
        have h2 : 2 ≤ (Finset.univ.filter (T.Adj v₁)).card := by
          have hsub : ({a, z} : Finset β) ⊆ Finset.univ.filter (T.Adj v₁) := by
            intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1a⟩
            · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1z⟩
          have := Finset.card_le_card hsub
          rw [Finset.card_pair (Ne.symm hza)] at this; omega
        have := hr_max v₁ (Finset.mem_univ v₁); omega
      -- Now walk from `v₁` to whichever of `v₂, v₃` differs from `a` must go through `a` and then leave `a`!
      have hex_other : ∃ y : β, y ≠ v₁ ∧ y ≠ a := by
        by_cases ha2 : a = v₂
        · exact ⟨v₃, hv31, ha2 ▸ hv32⟩
        · exact ⟨v₂, Ne.symm hv12, Ne.symm ha2⟩
      obtain ⟨y, hyv1, hya⟩ := hex_other
      obtain ⟨q⟩ := hT.1.preconnected v₁ y
      rcases q.toPath with ⟨q1, hq1⟩
      cases q1 with
      | nil => exact hyv1 rfl
      | @cons _ b _ hv1b q' =>
        have hba : b = a := ha_eq b hv1b
        subst b
        cases q' with
        | nil => exact hya rfl
        | @cons _ c _ hac q'' =>
          have hcv1 : c ≠ v₁ := by
            have hnd := hq1.support_nodup
            simp only [Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
            intro h
            exact hnd.1 (Or.inr (by rw [← h]; exact Walk.start_mem_support _))
          have h2 : 2 ≤ (Finset.univ.filter (T.Adj a)).card := by
            have hsub : ({v₁, c} : Finset β) ⊆ Finset.univ.filter (T.Adj a) := by
              intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1b.symm⟩
              · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hac⟩
            have := Finset.card_le_card hsub
            rw [Finset.card_pair (Ne.symm hcv1)] at this; omega
          have := hr_max a (Finset.mem_univ a); omega
  have hd_le : d ≤ m - 1 := by
    have hsub : Finset.univ.filter (T.Adj r) ⊆ Finset.univ.erase r := fun x hx =>
      Finset.mem_erase.mpr ⟨(T.ne_of_adj (Finset.mem_filter.mp hx).2).symm, Finset.mem_univ _⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ] at this
    omega
  have hwr_ge : d - 1 ≤ w r := by
    have := hdeg_cut r hd_ge2; omega
  -- Every non-root vertex `x ≠ r` satisfies `deg_T(x) ≤ w x`!
  have hdeg_nonroot : ∀ x : β, x ≠ r → (Finset.univ.filter (T.Adj x)).card ≤ w x := by
    intro x hxr
    by_cases hdx2 : 2 ≤ (Finset.univ.filter (T.Adj x)).card
    · have hwx : m - 2 ≤ w x := hdeg_cut x hdx2
      have hdx_le : (Finset.univ.filter (T.Adj x)).card ≤ m - 2 := by
        by_contra hgt
        have hsub : Finset.univ.filter (T.Adj x) ⊆ Finset.univ.erase x := fun y hy =>
          Finset.mem_erase.mpr ⟨(T.ne_of_adj (Finset.mem_filter.mp hy).2).symm, Finset.mem_univ _⟩
        have hle1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ] at hle1
        have heq_univ : Finset.univ.filter (T.Adj x) = Finset.univ.erase x :=
          Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]; omega)
        -- `x` is adjacent to every other vertex (including `r`), so `r` has no other neighbor!
        have hxr_adj : T.Adj x r := (Finset.mem_filter.mp (heq_univ ▸ Finset.mem_erase.mpr ⟨Ne.symm hxr, Finset.mem_univ r⟩)).2
        have hr_only_x : Finset.univ.filter (T.Adj r) ⊆ {x} := by
          intro y hy
          rw [Finset.mem_singleton]
          by_contra hyx
          have hry : T.Adj r y := (Finset.mem_filter.mp hy).2
          have hxy : T.Adj x y := (Finset.mem_filter.mp (heq_univ ▸ Finset.mem_erase.mpr ⟨hyx, Finset.mem_univ y⟩)).2
          have hyr : y ≠ r := (T.ne_of_adj hry).symm
          exact acyclic_no_path_between_neighbors hT.isAcyclic hxr_adj hxy (Ne.symm hyr)
            (SimpleGraph.Adj.reachable (show (T.induce (({x} : Finset β)ᶜ : Set β)).Adj
              ⟨r, by simp [Ne.symm hxr]⟩ ⟨y, by simp [hyx]⟩ from hry))
        have hd1 : d ≤ 1 := (Finset.card_le_card hr_only_x).trans (by simp)
        omega
      omega
    · have := hw x; omega
  -- Step 4: Decompose `T - {r}` into `d ≥ 2` component subtrees, get closed-endpoint tours via
  -- `tree_blowup_subtree_tour`, and interleave them with `d - 1` slices of `C_r`!
  let Ch : Finset β := Finset.univ.filter (T.Adj r)
  let H := T.induce ((Finset.univ.erase r : Finset β) : Set β)
  let compOf (u : β) (hu : u ∈ Ch) : Finset β :=
    (Finset.univ.erase r).filter (fun x => ∃ hx : x ∈ Finset.univ.erase r,
      H.Reachable ⟨u, Finset.mem_erase.mpr ⟨(T.ne_of_adj (Finset.mem_filter.mp hu).2).symm, Finset.mem_univ u⟩⟩ ⟨x, hx⟩)
  have hCh_sub_er : Ch ⊆ Finset.univ.erase r := fun u hu =>
    Finset.mem_erase.mpr ⟨(T.ne_of_adj (Finset.mem_filter.mp hu).2).symm, Finset.mem_univ u⟩
  have hcov_er : ∀ x ∈ Finset.univ.erase r, ∃ (u : β) (hu : u ∈ Ch), x ∈ compOf u hu := by
    intro x hx
    obtain ⟨p⟩ := hT.1.preconnected x r
    have hwalk : ∀ {a b : β} (q : T.Walk a b), a ∈ Finset.univ.erase r → b = r →
        ∃ (u : β) (hu : u ∈ Ch), a ∈ compOf u hu := by
      intro a b q
      induction q with
      | nil => intro ha hb; exact (Finset.ne_of_mem_erase ha hb).elim
      | @cons a₁ a₂ b₁ hadj q' ihq =>
        intro ha₁ hb₁
        by_cases ha₂r : a₂ = r
        · have ha1Ch : a₁ ∈ Ch := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₂r ▸ hadj.symm⟩
          exact ⟨a₁, ha1Ch, Finset.mem_filter.mpr ⟨ha₁, ha₁, SimpleGraph.Reachable.refl _⟩⟩
        · have ha₂er : a₂ ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨ha₂r, Finset.mem_univ _⟩
          obtain ⟨u, hu, ha₂c⟩ := ihq ha₂er hb₁
          obtain ⟨_, _, hreach⟩ := Finset.mem_filter.mp ha₂c
          exact ⟨u, hu, Finset.mem_filter.mpr ⟨ha₁, ha₁,
            hreach.trans (SimpleGraph.Adj.reachable (show H.Adj ⟨a₂, ha₂er⟩ ⟨a₁, ha₁⟩ from hadj.symm))⟩⟩
    exact hwalk p hx rfl
  have hdisj_comp : ∀ u₁ (hu₁ : u₁ ∈ Ch) u₂ (hu₂ : u₂ ∈ Ch), u₁ ≠ u₂ →
      Disjoint (compOf u₁ hu₁) (compOf u₂ hu₂) := by
    intro u₁ hu₁ u₂ hu₂ h12
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨_, hx1, hr1⟩ := Finset.mem_filter.mp hx₁
    obtain ⟨_, hx2, hr2⟩ := Finset.mem_filter.mp hx₂
    have hreachH : H.Reachable ⟨u₁, hCh_sub_er hu₁⟩ ⟨u₂, hCh_sub_er hu₂⟩ :=
      hr1.trans ((show H.Reachable ⟨x, hx1⟩ ⟨x, hx2⟩ from SimpleGraph.Reachable.refl _).trans hr2.symm)
    let f : H →g T.induce (({r} : Finset β)ᶜ : Set β) :=
      { toFun := fun z => ⟨z.1, by simp [Finset.ne_of_mem_erase z.2]⟩, map_rel' := id }
    exact acyclic_no_path_between_neighbors hT.isAcyclic
      (Finset.mem_filter.mp hu₁).2 (Finset.mem_filter.mp hu₂).2 h12 (hreachH.map f)
  have htour_u : ∀ u (hu : u ∈ Ch),
      ∃ (Lu : List (Σ z : β, Fin (w z))) (hLu : Lu ≠ []),
        Lu.Nodup ∧ Lu.IsChain G.Adj ∧
        (∀ p, p ∈ Lu ↔ p.1 ∈ compOf u hu) ∧
        (Lu.head hLu).1 = u ∧ (Lu.getLast hLu).1 = u := by
    intro u hu
    let Su := compOf u hu
    have hSu_sub_er : Su ⊆ Finset.univ.erase r := Finset.filter_subset _ _
    have huSu : u ∈ Su := Finset.mem_filter.mpr ⟨hCh_sub_er hu, hCh_sub_er hu, SimpleGraph.Reachable.refl _⟩
    have hSu_conn : (T.induce (Su : Set β)).Connected := by
      refine { preconnected := fun a b => ?_, nonempty := ⟨⟨u, huSu⟩⟩ }
      have hto_u : ∀ z : ↥(Su : Set β), (T.induce (Su : Set β)).Reachable ⟨u, huSu⟩ z := by
        intro z
        obtain ⟨_, _, hreach⟩ := Finset.mem_filter.mp z.2
        obtain ⟨q⟩ := hreach
        have hlift : ∀ {p₁ p₂ : ↥((Finset.univ.erase r : Finset β) : Set β)} (wp : H.Walk p₁ p₂)
            (hp1 : H.Reachable ⟨u, hCh_sub_er hu⟩ p₁),
            (T.induce (Su : Set β)).Reachable
              ⟨p₁.1, Finset.mem_filter.mpr ⟨p₁.2, p₁.2, hp1⟩⟩
              ⟨p₂.1, Finset.mem_filter.mpr ⟨p₂.2, p₂.2, hp1.trans wp.reachable⟩⟩ := by
          intro p₁ p₂ wp
          induction wp with
          | nil => intro _; exact SimpleGraph.Reachable.refl _
          | @cons a₁ a₂ b₁ hadj wp' ihw =>
            intro ha1
            have ha2 : H.Reachable ⟨u, hCh_sub_er hu⟩ a₂ := ha1.trans hadj.reachable
            have hstep : (T.induce (Su : Set β)).Adj
                ⟨a₁.1, Finset.mem_filter.mpr ⟨a₁.2, a₁.2, ha1⟩⟩
                ⟨a₂.1, Finset.mem_filter.mpr ⟨a₂.2, a₂.2, ha2⟩⟩ := hadj
            exact hstep.reachable.trans (ihw ha2)
        exact hlift q (SimpleGraph.Reachable.refl _)
      exact (hto_u a).symm.trans (hto_u b)
    have hu_deg : (Su.filter (T.Adj u)).card + 1 ≤ w u := by
      have hr_notSu : r ∉ Su := fun h => (Finset.ne_of_mem_erase (hSu_sub_er h)) rfl
      have hsub : insert r (Su.filter (T.Adj u)) ⊆ Finset.univ.filter (T.Adj u) := by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hyf
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.symm⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hyf).2⟩
      have hle1 := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (fun h => hr_notSu (Finset.mem_filter.mp h).1)] at hle1
      have hle2 := hdeg_nonroot u (T.ne_of_adj (Finset.mem_filter.mp hu).2).symm
      omega
    have hx_deg : ∀ x ∈ Su, x ≠ u → (Su.filter (T.Adj x)).card ≤ w x := by
      intro x hxSu _
      have hxr : x ≠ r := Finset.ne_of_mem_erase (hSu_sub_er hxSu)
      exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _)))
        (hdeg_nonroot x hxr)
    exact tree_blowup_subtree_tour T hT.isAcyclic w Su.card Su le_rfl u huSu hSu_conn hu_deg hx_deg
  -- Assemble `L_0 ++ [r_0] ++ L_1 ++ [r_1] ++ ... ++ L_{d-2} ++ restR ++ L_{d-1}`!
  let chList : List β := Ch.toList
  have hch_nd : chList.Nodup := Ch.nodup_toList
  have hCh_card : Ch.card = d := rfl
  have hch_len : chList.length = d := (Finset.length_toList Ch).trans hCh_card
  have hch_mem : ∀ u, u ∈ chList ↔ u ∈ Ch := fun u => Finset.mem_toList
  let mkTour : (i : Fin d) → List (Σ z : β, Fin (w z)) := fun i =>
    let u := chList[i.1]'(by omega)
    (htour_u u ((hch_mem u).mp (List.getElem_mem _))).choose
  have hmk_spec : ∀ (i : Fin d),
      let u := chList[i.1]'(by omega)
      ∃ (hL : mkTour i ≠ []),
        (mkTour i).Nodup ∧ (mkTour i).IsChain G.Adj ∧
        (∀ p, p ∈ mkTour i ↔ p.1 ∈ compOf u ((hch_mem u).mp (List.getElem_mem _))) ∧
        ((mkTour i).head hL).1 = u ∧ ((mkTour i).getLast hL).1 = u :=
    fun i => (htour_u (chList[i.1]'(by omega)) ((hch_mem _).mp (List.getElem_mem _))).choose_spec
  let piece (i : Fin (d - 1)) : List (Σ z : β, Fin (w z)) :=
    if hlast : i.1 + 1 < d - 1 then
      mkTour ⟨i.1, by omega⟩ ++ [⟨r, ⟨i.1, by omega⟩⟩]
    else
      mkTour ⟨i.1, by omega⟩ ++ ((List.finRange (w r)).drop (d - 2)).map (fun j => ⟨r, j⟩)
  let L : List (Σ z : β, Fin (w z)) :=
    ((List.finRange (d - 1)).flatMap piece) ++ mkTour ⟨d - 1, by omega⟩
  have hrestR_ne : ((List.finRange (w r)).drop (d - 2)).map (fun j : Fin (w r) => (⟨r, j⟩ : Σ z : β, Fin (w z))) ≠ [] := by
    intro h; have := congrArg List.length h; simp [List.length_drop] at this; omega
  have hrestR_ch : (((List.finRange (w r)).drop (d - 2)).map (fun j : Fin (w r) => (⟨r, j⟩ : Σ z : β, Fin (w z)))).IsChain G.Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    have hlen : (((List.finRange (w r)).drop (d - 2)).map (fun j : Fin (w r) => (⟨r, j⟩ : Σ z : β, Fin (w z)))).length =
        w r - (d - 2) := by simp [List.length_drop]
    have h1 : (((List.finRange (w r)).drop (d - 2)).map (fun j : Fin (w r) => (⟨r, j⟩ : Σ z : β, Fin (w z))))[i]'(by omega) =
        ⟨r, ⟨(d - 2) + i, by omega⟩⟩ := by simp
    have h2 : (((List.finRange (w r)).drop (d - 2)).map (fun j : Fin (w r) => (⟨r, j⟩ : Σ z : β, Fin (w z))))[i + 1]'hi =
        ⟨r, ⟨(d - 2) + (i + 1), by omega⟩⟩ := by simp
    rw [h1, h2]
    refine ⟨fun h => ?_, Or.inl rfl⟩
    have := congrArg (fun z : Σ z : β, Fin (w z) => z.2.1) h; dsimp at this; omega
  have hpiece_ne : ∀ i : Fin (d - 1), piece i ≠ [] := by
    intro i
    obtain ⟨hMne, _, _, _, _, _⟩ := hmk_spec ⟨i.1, by omega⟩
    dsimp only [piece]; split_ifs <;> exact List.append_ne_nil_of_left_ne_nil hMne _
  have hpiece_nd : ∀ i : Fin (d - 1), (piece i).Nodup := by
    intro i
    obtain ⟨_, hMnd, _, hMcov, _, _⟩ := hmk_spec ⟨i.1, by omega⟩
    dsimp only [piece]
    split_ifs with hlt
    · rw [List.nodup_append]
      refine ⟨hMnd, List.nodup_singleton _, fun a ha b hb hab => ?_⟩
      rw [List.mem_singleton.mp hb] at hab; subst hab
      exact (Finset.ne_of_mem_erase (Finset.mem_filter.mp ((hMcov _).mp ha)).1) rfl
    · rw [List.nodup_append]
      refine ⟨hMnd, ((List.nodup_finRange (w r)).sublist (List.drop_sublist _ _)).map
        (fun _ _ h => by cases h; rfl), fun a ha b hb hab => ?_⟩
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb; subst hab
      exact (Finset.ne_of_mem_erase (Finset.mem_filter.mp ((hMcov _).mp ha)).1) rfl
  have hpiece_ch : ∀ i : Fin (d - 1), (piece i).IsChain G.Adj := by
    intro i
    obtain ⟨hMne, _, hMch, _, _, hMlast⟩ := hmk_spec ⟨i.1, by omega⟩
    have hTadj : T.Adj ((mkTour ⟨i.1, by omega⟩).getLast hMne).1 r := by
      rw [hMlast]; exact (Finset.mem_filter.mp ((hch_mem _).mp (List.getElem_mem _))).2.symm
    dsimp only [piece]
    split_ifs with hlt
    · rw [List.isChain_append]
      refine ⟨hMch, List.IsChain.singleton _, fun x hx y hy => ?_⟩
      rw [Option.mem_def, List.getLast?_eq_some_getLast hMne] at hx
      have hyr : y = ⟨r, ⟨i.1, by omega⟩⟩ := by simpa using hy.symm
      rw [← Option.some.inj hx, hyr]
      exact ⟨fun h => T.ne_of_adj hTadj (congrArg Sigma.fst h), Or.inr hTadj⟩
    · rw [List.isChain_append]
      refine ⟨hMch, hrestR_ch, fun x hx y hy => ?_⟩
      rw [Option.mem_def, List.getLast?_eq_some_getLast hMne] at hx
      rw [Option.mem_def, List.head?_eq_some_head hrestR_ne] at hy
      have hyr : y.1 = r := by
        rw [← Option.some.inj hy]
        obtain ⟨j, _, hj⟩ := List.mem_map.mp (List.head_mem hrestR_ne)
        exact (congrArg Sigma.fst hj).symm
      rw [← Option.some.inj hx]
      exact ⟨fun h => T.ne_of_adj hTadj ((congrArg Sigma.fst h).trans hyr), Or.inr (hyr.symm ▸ hTadj)⟩
  have hpiece_last_r : ∀ i : Fin (d - 1), ((piece i).getLast (hpiece_ne i)).1 = r := by
    intro i
    dsimp only [piece]
    split_ifs with hlt
    · simp
    · rw [List.getLast_append_of_ne_nil _ hrestR_ne]
      obtain ⟨j, _, hj⟩ := List.mem_map.mp (List.getLast_mem hrestR_ne)
      exact (congrArg Sigma.fst hj).symm
  have hpiece_head_u : ∀ i : Fin (d - 1),
      ((piece i).head (hpiece_ne i)).1 = chList[i.1]'(by omega) := by
    intro i
    obtain ⟨hMne, _, _, _, hMhead, _⟩ := hmk_spec ⟨i.1, by omega⟩
    dsimp only [piece]
    split_ifs <;> rw [List.head_append_of_ne_nil hMne] <;> exact hMhead
  have hpiece_disj : ∀ i j : Fin (d - 1), i ≠ j → List.Disjoint (piece i) (piece j) := by
    intro i j hij z hz1 hz2
    obtain ⟨_, _, _, hcovi, _, _⟩ := hmk_spec ⟨i.1, by omega⟩
    obtain ⟨_, _, _, hcovj, _, _⟩ := hmk_spec ⟨j.1, by omega⟩
    have hsplit : ∀ (k : Fin (d - 1)) (z : Σ u : β, Fin (w u)), z ∈ piece k →
        z ∈ mkTour ⟨k.1, by omega⟩ ∨
        (z.1 = r ∧ ((k.1 + 1 < d - 1 ∧ z.2.1 = k.1) ∨ (¬(k.1 + 1 < d - 1) ∧ d - 2 ≤ z.2.1))) := by
      intro k z hz
      dsimp only [piece] at hz
      split_ifs at hz with hlt
      · rcases List.mem_append.mp hz with h1 | h2
        · exact Or.inl h1
        · rw [List.mem_singleton.mp h2]; exact Or.inr ⟨rfl, Or.inl ⟨hlt, rfl⟩⟩
      · rcases List.mem_append.mp hz with h1 | h2
        · exact Or.inl h1
        · obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp h2
          obtain ⟨t, ht, hget⟩ := List.getElem_of_mem hidx
          simp only [List.getElem_drop, List.getElem_finRange] at hget
          have hval := congrArg Fin.val hget; dsimp at hval
          have hidx_ge : d - 2 ≤ idx.1 := by omega
          exact Or.inr ⟨rfl, Or.inr ⟨hlt, hidx_ge⟩⟩
    rcases hsplit i z hz1 with hi1 | ⟨hzr, hi2⟩ <;> rcases hsplit j z hz2 with hj1 | ⟨hzr', hj2⟩
    · have hne_u : chList[i.1]'(by omega) ≠ chList[j.1]'(by omega) := fun h =>
        hij (Fin.ext ((List.Nodup.getElem_inj_iff hch_nd).mp h))
      exact Finset.disjoint_left.mp
        (hdisj_comp (chList[i.1]'(by omega)) ((hch_mem _).mp (List.getElem_mem _))
          (chList[j.1]'(by omega)) ((hch_mem _).mp (List.getElem_mem _)) hne_u)
        ((hcovi z).mp hi1) ((hcovj z).mp hj1)
    · exact (Finset.ne_of_mem_erase (Finset.mem_filter.mp ((hcovi z).mp hi1)).1) hzr'
    · exact (Finset.ne_of_mem_erase (Finset.mem_filter.mp ((hcovj z).mp hj1)).1) hzr
    · rcases hi2 with ⟨hi_lt, hi_eq⟩ | ⟨hi_nlt, hi_ge⟩ <;> rcases hj2 with ⟨hj_lt, hj_eq⟩ | ⟨hj_nlt, hj_ge⟩
      · exact hij (Fin.ext (hi_eq.symm.trans hj_eq))
      · omega
      · omega
      · exact hij (Fin.ext (by omega))
  have hLnd : L.Nodup := by
    obtain ⟨_, hMlast_nd, _, hMlast_cov, _, _⟩ := hmk_spec ⟨d - 1, by omega⟩
    rw [List.nodup_append]
    refine ⟨?_, hMlast_nd, fun a ha b hb hab => ?_⟩
    · rw [List.nodup_flatMap]
      exact ⟨fun i _ => hpiece_nd i, (List.nodup_finRange (d - 1)).imp (fun hne => hpiece_disj _ _ hne)⟩
    · subst hab
      obtain ⟨i, _, hai⟩ := List.mem_flatMap.mp ha
      obtain ⟨_, _, _, hcovi, _, _⟩ := hmk_spec ⟨i.1, by omega⟩
      dsimp only [piece] at hai
      split_ifs at hai with hlt
      · rcases List.mem_append.mp hai with h1 | h2
        · have hne_u : chList[i.1]'(by omega) ≠ chList[d - 1]'(by omega) := fun h => by
            have := (List.Nodup.getElem_inj_iff hch_nd).mp h; omega
          exact Finset.disjoint_left.mp
            (hdisj_comp (chList[i.1]'(by omega)) ((hch_mem _).mp (List.getElem_mem _))
              (chList[d - 1]'(by omega)) ((hch_mem _).mp (List.getElem_mem _)) hne_u)
            ((hcovi a).mp h1) ((hMlast_cov a).mp hb)
        · rw [List.mem_singleton.mp h2] at hb
          exact (Finset.ne_of_mem_erase (Finset.mem_filter.mp ((hMlast_cov _).mp hb)).1) rfl
      · rcases List.mem_append.mp hai with h1 | h2
        · have hne_u : chList[i.1]'(by omega) ≠ chList[d - 1]'(by omega) := fun h => by
            have := (List.Nodup.getElem_inj_iff hch_nd).mp h; omega
          exact Finset.disjoint_left.mp
            (hdisj_comp (chList[i.1]'(by omega)) ((hch_mem _).mp (List.getElem_mem _))
              (chList[d - 1]'(by omega)) ((hch_mem _).mp (List.getElem_mem _)) hne_u)
            ((hcovi a).mp h1) ((hMlast_cov a).mp hb)
        · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h2
          exact (Finset.ne_of_mem_erase (Finset.mem_filter.mp ((hMlast_cov _).mp hb)).1) rfl
  have hLch : L.IsChain G.Adj := by
    have hflat_ch : ∀ M : List (Fin (d - 1)), (M.flatMap piece).IsChain G.Adj := by
      intro M
      induction M with
      | nil => exact List.IsChain.nil
      | cons i t iht =>
        cases t with
        | nil => simpa using hpiece_ch i
        | cons j t' =>
          change (piece i ++ (piece j ++ t'.flatMap piece)).IsChain G.Adj
          rw [List.isChain_append]
          refine ⟨hpiece_ch i, iht, fun x hx y hy => ?_⟩
          rw [Option.mem_def, List.getLast?_eq_some_getLast (hpiece_ne i)] at hx
          have htne : piece j ++ t'.flatMap piece ≠ [] :=
            List.append_ne_nil_of_left_ne_nil (hpiece_ne j) _
          rw [Option.mem_def, List.head?_eq_some_head htne] at hy
          have hxr : x.1 = r := by rw [← Option.some.inj hx]; exact hpiece_last_r i
          have hyu : y.1 = chList[j.1]'(by omega) := by
            rw [← Option.some.inj hy, List.head_append_of_ne_nil (hpiece_ne j)]; exact hpiece_head_u j
          have hTadj : T.Adj r (chList[j.1]'(by omega)) :=
            (Finset.mem_filter.mp ((hch_mem _).mp (List.getElem_mem _))).2
          exact ⟨fun h => T.ne_of_adj hTadj (hxr.symm.trans ((congrArg Sigma.fst h).trans hyu)),
            Or.inr (by rw [hxr, hyu]; exact hTadj)⟩
    obtain ⟨hMlast_ne, _, hMlast_ch, _, hMlast_head, _⟩ := hmk_spec ⟨d - 1, by omega⟩
    rw [List.isChain_append]
    refine ⟨hflat_ch (List.finRange (d - 1)), hMlast_ch, fun x hx y hy => ?_⟩
    have hfr_ne : List.finRange (d - 1) ≠ [] := by
      intro h; have := congrArg List.length h; simp at this; omega
    have hfl_ne : (List.finRange (d - 1)).flatMap piece ≠ [] := by
      intro h
      have h0 : piece ⟨0, by omega⟩ ≠ [] := hpiece_ne ⟨0, by omega⟩
      obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ h0
      have : z ∈ (List.finRange (d - 1)).flatMap piece :=
        List.mem_flatMap.mpr ⟨⟨0, by omega⟩, List.mem_finRange _, hz⟩
      rw [h] at this; cases this
    rw [Option.mem_def, List.getLast?_eq_some_getLast hfl_ne] at hx
    rw [Option.mem_def, List.head?_eq_some_head hMlast_ne] at hy
    have hxr : x.1 = r := by
      rw [← Option.some.inj hx]
      have hfr_split : List.finRange (d - 1) = (List.finRange (d - 1)).dropLast ++ [⟨d - 2, by omega⟩] := by
        have h1 := (List.dropLast_append_getLast hfr_ne).symm
        have h2 : (List.finRange (d - 1)).getLast hfr_ne = ⟨d - 2, by omega⟩ := by
          apply Fin.ext; rw [List.getLast_eq_getElem hfr_ne]; simp; omega
        rwa [h2] at h1
      have hfl_split : (List.finRange (d - 1)).flatMap piece =
          ((List.finRange (d - 1)).dropLast.flatMap piece) ++ piece ⟨d - 2, by omega⟩ := by
        conv_lhs => rw [hfr_split, List.flatMap_append, List.flatMap_singleton]
      simp only [hfl_split, List.getLast_append_of_ne_nil _ (hpiece_ne _)]
      exact hpiece_last_r ⟨d - 2, by omega⟩
    have hyu : y.1 = chList[d - 1]'(by rw [hch_len]; omega) := by
      rw [← Option.some.inj hy]; exact hMlast_head
    have hTadj : T.Adj r (chList[d - 1]'(by rw [hch_len]; omega)) :=
      (Finset.mem_filter.mp ((hch_mem _).mp (List.getElem_mem _))).2
    exact ⟨fun h => T.ne_of_adj hTadj (hxr.symm.trans ((congrArg Sigma.fst h).trans hyu)),
      Or.inr (by rw [hxr, hyu]; exact hTadj)⟩
  have hLcov : ∀ p : Σ z : β, Fin (w z), p ∈ L := by
    intro p
    simp only [L, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
    by_cases hpr : p.1 = r
    · cases p with
      | mk u j =>
        dsimp at hpr; subst u
        left
        by_cases hjd : j.1 < d - 2
        · refine ⟨⟨j.1, by omega⟩, ?_⟩
          dsimp only [piece]
          simp only [show j.1 + 1 < d - 1 by omega, ↓reduceDIte]
          exact List.mem_append_right _ (List.mem_singleton_self _)
        · refine ⟨⟨d - 2, by omega⟩, ?_⟩
          dsimp only [piece]
          simp only [show ¬((d - 2) + 1 < d - 1) by omega, ↓reduceDIte]
          refine List.mem_append_right _ (List.mem_map.mpr ⟨j, ?_, rfl⟩)
          have hidx : j.1 - (d - 2) < ((List.finRange (w r)).drop (d - 2)).length := by
            simp [List.length_drop]; omega
          have hget : ((List.finRange (w r)).drop (d - 2))[j.1 - (d - 2)]'hidx = j := by
            apply Fin.ext; simp; omega
          exact hget ▸ List.getElem_mem hidx
    · have hper : p.1 ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hpr, Finset.mem_univ _⟩
      obtain ⟨u, hu, hpc⟩ := hcov_er p.1 hper
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem ((hch_mem u).mpr hu)
      by_cases hlast : idx = d - 1
      · right
        obtain ⟨_, _, _, hMlast_cov, _, _⟩ := hmk_spec ⟨d - 1, by omega⟩
        exact (hMlast_cov p).mpr (by simpa only [← hlast, hget] using hpc)
      · left
        refine ⟨⟨idx, by omega⟩, ?_⟩
        obtain ⟨_, _, _, hcov_idx, _, _⟩ := hmk_spec ⟨idx, by omega⟩
        dsimp only [piece]
        split_ifs <;> exact List.mem_append_left _ ((hcov_idx p).mpr (by simpa only [hget] using hpc))
  have : Nonempty (Σ z : β, Fin (w z)) := ⟨⟨r, ⟨0, hw r⟩⟩⟩
  exact hasHamiltonianPath_of_chain L hLnd hLch hLcov

end CliqueBlowup

end WOW199
