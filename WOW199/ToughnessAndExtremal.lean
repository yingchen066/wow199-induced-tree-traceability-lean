/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import WOW199.Defs

/-!
# Clique-Separator Toughness and Extremal Unbounded-`α` Family for WOWII Conjecture 199

This file proves two structural theorems for Written on the Wall II Conjecture 199:

1. `cliqueSeparator_toughness`: For every connected finite graph `G` on `n > 1` vertices satisfying
   `largestInducedTreeSize G - 2 ≤ vertexConnectivity G`, every clique `S` satisfies both the
   traceability toughness bound `c(G - S) ≤ |S| + 1` and the quadratic double-star bound
   `2 * c(G - S) ≤ |S| + 2 * κ(G) + 1`.
2. `unbounded_alpha_family`: For every `m ≥ 1`, there exists a connected graph `M_m` on
   `3m + 2` vertices achieving sharp WOWII #199 equality `κ(M_m) = 2` and
   `largestInducedTreeSize M_m = 4` while containing an independent set of size `m + 2`.
-/

@[expose] public section

namespace WOW199

open SimpleGraph

/-! ### Theorem A: Clique-Separator Toughness (All `κ ≥ 1`) -/

private lemma nat_quad_bound {k s d : ℕ} (hkd : k ≤ d) (hds : d ≤ s) :
    k * s ≤ d * (s - d) + k * d := by
  have h1 : k * (s - d) ≤ d * (s - d) := Nat.mul_le_mul_right (s - d) hkd
  have h2 : k * (s - d) + k * d = k * s := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hds]
  omega

private lemma card_filter_add_card_filter_not {β : Type*} (t : Finset β) (p : β → Prop)
    [DecidablePred p] :
    (t.filter p).card + (t.filter (fun x => ¬p x)).card = t.card := by
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  calc ∑ x ∈ t, ((if p x then 1 else 0) + (if ¬p x then 1 else 0))
      = ∑ _x ∈ t, 1 := Finset.sum_congr rfl (fun x _ => by split_ifs <;> omega)
    _ = t.card := by simp

/-- **Clique-Separator Toughness for All `κ ≥ 1`**:
In any connected graph `G` (`n > 1`) with `largestInducedTreeSize G - 2 ≤ vertexConnectivity G`,
every clique `S` satisfies both the traceability toughness bound `c(G - S) ≤ |S| + 1` and
the quadratic double-star bound `2 * c(G - S) ≤ |S| + 2 * κ(G) + 1`. -/
theorem cliqueSeparator_toughness
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (h : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (S : Finset α) (hS : G.IsClique (S : Set α)) :
    Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent ≤ S.card + 1 ∧
      2 * Nat.card (G.induce ((S : Set α)ᶜ)).ConnectedComponent ≤
        S.card + 2 * vertexConnectivity G + 1 := by
  classical
  set k := vertexConnectivity G
  set s := S.card
  let H := G.induce ((S : Set α)ᶜ)
  let Comp := H.ConnectedComponent
  have hk1 : 1 ≤ k := one_le_vertexConnectivity_of_connected h
  have htree : largestInducedTreeSize G ≤ k + 2 := by omega
  set u := Nat.card Comp
  by_cases hu : u ≤ 1
  · exact ⟨by omega, by omega⟩
  have hu2 : 2 ≤ u := by omega
  have hfinComp : Finite Comp :=
    Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let : Fintype Comp := Fintype.ofFinite Comp
  have hcardComp : Fintype.card Comp = u := (Nat.card_eq_fintype_card (α := Comp)).symm
  -- Adjacency between a vertex `x` and a component `C` of `G - S`.
  let adjComp (x : α) (C : Comp) : Prop :=
    ∃ v : ↥((S : Set α)ᶜ), H.connectedComponentMk v = C ∧ G.Adj x v.1
  let N_S (C : Comp) : Finset α := S.filter (fun x => adjComp x C)
  let d (C : Comp) : ℕ := (N_S C).card
  let M (x : α) : Finset Comp := Finset.univ.filter (fun C => adjComp x C)
  -- Helper: vertices in distinct components of `G - S` are distinct and non-adjacent in `G`.
  have hcomp_sep : ∀ (v w : ↥((S : Set α)ᶜ)),
      H.connectedComponentMk v ≠ H.connectedComponentMk w → v.1 ≠ w.1 ∧ ¬G.Adj v.1 w.1 := by
    intro v w hne
    refine ⟨fun heq => hne (congrArg H.connectedComponentMk (Subtype.ext heq)), ?_⟩
    intro hadj
    have hadjH : H.Adj v w := hadj
    exact hne (SimpleGraph.ConnectedComponent.eq.mpr hadjH.reachable)
  -- Step 1: Connectivity bound `∀ C : Comp, k ≤ d C` and `d C ≤ s`.
  have hd_ge : ∀ C : Comp, k ≤ d C := by
    intro C
    have hnt : Nontrivial Comp := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨C', hC'ne⟩ := exists_ne C
    obtain ⟨v, hv⟩ := Quot.exists_rep C
    obtain ⟨v', hv'⟩ := Quot.exists_rep C'
    change H.connectedComponentMk v = C at hv
    change H.connectedComponentMk v' = C' at hv'
    let T : Finset α := N_S C
    have hTS : T ⊆ S := Finset.filter_subset _ S
    have hvT : v.1 ∈ ((T : Set α)ᶜ) := fun hmem => v.2 (hTS hmem)
    have hv'T : v'.1 ∈ ((T : Set α)ᶜ) := fun hmem => v'.2 (hTS hmem)
    have hnc : ¬(G.induce ((T : Set α)ᶜ)).Connected := by
      intro hconn
      obtain ⟨p⟩ := hconn ⟨v.1, hvT⟩ ⟨v'.1, hv'T⟩
      have hwalk_stay : ∀ {a b : ↥((T : Set α)ᶜ)},
          (G.induce ((T : Set α)ᶜ)).Walk a b →
          ∀ (ha : a.1 ∈ ((S : Set α)ᶜ)), H.connectedComponentMk ⟨a.1, ha⟩ = C →
          ∃ (hb : b.1 ∈ ((S : Set α)ᶜ)), H.connectedComponentMk ⟨b.1, hb⟩ = C := by
        intro a b q
        induction q with
        | nil =>
          intro ha hCa
          exact ⟨ha, hCa⟩
        | @cons a b' b hadj q' ih =>
          intro ha hCa
          have hb'S : b'.1 ∈ ((S : Set α)ᶜ) := by
            intro hb'inS
            have hmemT : b'.1 ∈ T := by
              refine Finset.mem_filter.mpr ⟨hb'inS, ?_⟩
              exact ⟨⟨a.1, ha⟩, hCa, hadj.symm⟩
            exact b'.2 hmemT
          have hadjH : H.Adj ⟨a.1, ha⟩ ⟨b'.1, hb'S⟩ := hadj
          have hCb' : H.connectedComponentMk ⟨b'.1, hb'S⟩ = C := by
            rw [← hCa]
            exact (SimpleGraph.ConnectedComponent.eq.mpr hadjH.reachable).symm
          exact ih hb'S hCb'
      obtain ⟨hv'S, hCv'⟩ := hwalk_stay p v.2 hv
      have heq : (⟨v'.1, hv'S⟩ : ↥((S : Set α)ᶜ)) = v' := Subtype.ext rfl
      rw [heq, hv'] at hCv'
      exact hC'ne hCv'
    exact vertexConnectivity_le_of_not_connected_compl hnc
  have hd_le : ∀ C : Comp, d C ≤ s := fun C =>
    Finset.card_le_card (Finset.filter_subset _ S)
  have hs1 : 1 ≤ s := by
    have hnt : Nontrivial Comp := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨C₀⟩ := (inferInstance : Nonempty Comp)
    have := hd_ge C₀
    have := hd_le C₀
    omega
  -- Step 2: Star bound `∀ x ∈ S, (M x).card ≤ k + 1` and sum `∑ C, d C ≤ s * (k + 1)`.
  have hM_le : ∀ x ∈ S, (M x).card ≤ k + 1 := by
    intro x _hx
    let rep (C : Comp) : α := if hC : adjComp x C then hC.choose.1 else x
    have hrep_spec : ∀ {C : Comp}, C ∈ M x →
        ∃ v : ↥((S : Set α)ᶜ), rep C = v.1 ∧ H.connectedComponentMk v = C ∧ G.Adj x v.1 := by
      intro C hC
      have hadj : adjComp x C := (Finset.mem_filter.mp hC).2
      refine ⟨hadj.choose, ?_, hadj.choose_spec.1, hadj.choose_spec.2⟩
      simp [rep, hadj]
    have hinj : Set.InjOn rep (M x : Set Comp) := by
      intro C₁ hC₁ C₂ hC₂ heq
      by_contra hne
      obtain ⟨v₁, hr₁, hmk₁, _⟩ := hrep_spec hC₁
      obtain ⟨v₂, hr₂, hmk₂, _⟩ := hrep_spec hC₂
      have hsep := hcomp_sep v₁ v₂ (by rw [hmk₁, hmk₂]; exact hne)
      exact hsep.1 (hr₁.symm.trans (heq.trans hr₂))
    let I : Finset α := (M x).image rep
    have hIcard : I.card = (M x).card := Finset.card_image_of_injOn hinj
    have hIadj : ∀ a ∈ I, G.Adj x a := by
      intro a ha
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨v, hr, _, hadj⟩ := hrep_spec hC
      rw [hr]
      exact hadj
    have hIind : G.IsIndepSet (I : Set α) := by
      intro a ha b hb hne hadj
      obtain ⟨C₁, hC₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
      obtain ⟨C₂, hC₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
      have hCne : C₁ ≠ C₂ := fun h => hne (congrArg rep h)
      obtain ⟨v₁, hr₁, hmk₁, _⟩ := hrep_spec hC₁
      obtain ⟨v₂, hr₂, hmk₂, _⟩ := hrep_spec hC₂
      have hsep := hcomp_sep v₁ v₂ (by rw [hmk₁, hmk₂]; exact hCne)
      rw [hr₁, hr₂] at hadj
      exact hsep.2 hadj
    have hstar := card_add_one_le_largestInducedTreeSize_of_star x I hIadj hIind
    omega
  have hsum_d_eq : ∑ C : Comp, d C = ∑ x ∈ S, (M x).card := by
    calc ∑ C : Comp, d C
        = ∑ C : Comp, ∑ x ∈ S, (if adjComp x C then 1 else 0) := by
          congr 1; ext C; exact Finset.card_filter _ S
      _ = ∑ x ∈ S, ∑ C : Comp, (if adjComp x C then 1 else 0) := Finset.sum_comm
      _ = ∑ x ∈ S, (M x).card := by
          congr 1; ext x; exact (Finset.card_filter _ Finset.univ).symm
  have hsum_star : ∑ C : Comp, d C ≤ s * (k + 1) := by
    rw [hsum_d_eq]
    calc ∑ x ∈ S, (M x).card
        ≤ ∑ _x ∈ S, (k + 1) := Finset.sum_le_sum (fun x hx => hM_le x hx)
      _ = s * (k + 1) := by simp [s]
  -- Step 3: Double-star bound `∀ x ∈ S, ∀ y ∈ S, x ≠ y → |M x \ M y| + |M y \ M x| ≤ k`.
  have hdbl : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (M x \ M y).card + (M y \ M x).card ≤ k := by
    intro x hx y hy hxy_ne
    have hxy : G.Adj x y := hS hx hy hxy_ne
    let repX (C : Comp) : α := if hC : adjComp x C then hC.choose.1 else x
    let repY (C : Comp) : α := if hC : adjComp y C then hC.choose.1 else y
    have hrepX : ∀ {C : Comp}, C ∈ M x \ M y →
        ∃ v : ↥((S : Set α)ᶜ), repX C = v.1 ∧ H.connectedComponentMk v = C ∧
          G.Adj x v.1 ∧ ¬adjComp y C := by
      intro C hC
      obtain ⟨hCx, hCy⟩ := Finset.mem_sdiff.mp hC
      have hadj : adjComp x C := (Finset.mem_filter.mp hCx).2
      have hnadj : ¬adjComp y C := fun h => hCy (Finset.mem_filter.mpr ⟨Finset.mem_univ C, h⟩)
      refine ⟨hadj.choose, ?_, hadj.choose_spec.1, hadj.choose_spec.2, hnadj⟩
      simp [repX, hadj]
    have hrepY : ∀ {C : Comp}, C ∈ M y \ M x →
        ∃ v : ↥((S : Set α)ᶜ), repY C = v.1 ∧ H.connectedComponentMk v = C ∧
          G.Adj y v.1 ∧ ¬adjComp x C := by
      intro C hC
      obtain ⟨hCy, hCx⟩ := Finset.mem_sdiff.mp hC
      have hadj : adjComp y C := (Finset.mem_filter.mp hCy).2
      have hnadj : ¬adjComp x C := fun h => hCx (Finset.mem_filter.mpr ⟨Finset.mem_univ C, h⟩)
      refine ⟨hadj.choose, ?_, hadj.choose_spec.1, hadj.choose_spec.2, hnadj⟩
      simp [repY, hadj]
    let A : Finset α := (M x \ M y).image repX
    let B : Finset α := (M y \ M x).image repY
    have hinjX : Set.InjOn repX ((M x \ M y : Finset Comp) : Set Comp) := by
      intro C₁ hC₁ C₂ hC₂ heq
      by_contra hne
      obtain ⟨v₁, hr₁, hmk₁, _, _⟩ := hrepX hC₁
      obtain ⟨v₂, hr₂, hmk₂, _, _⟩ := hrepX hC₂
      have hsep := hcomp_sep v₁ v₂ (by rw [hmk₁, hmk₂]; exact hne)
      exact hsep.1 (hr₁.symm.trans (heq.trans hr₂))
    have hinjY : Set.InjOn repY ((M y \ M x : Finset Comp) : Set Comp) := by
      intro C₁ hC₁ C₂ hC₂ heq
      by_contra hne
      obtain ⟨v₁, hr₁, hmk₁, _, _⟩ := hrepY hC₁
      obtain ⟨v₂, hr₂, hmk₂, _, _⟩ := hrepY hC₂
      have hsep := hcomp_sep v₁ v₂ (by rw [hmk₁, hmk₂]; exact hne)
      exact hsep.1 (hr₁.symm.trans (heq.trans hr₂))
    have hAcard : A.card = (M x \ M y).card := Finset.card_image_of_injOn hinjX
    have hBcard : B.card = (M y \ M x).card := Finset.card_image_of_injOn hinjY
    have hA_notS : ∀ a ∈ A, a ∉ S := by
      intro a ha
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨v, hr, _, _, _⟩ := hrepX hC
      rw [hr]
      exact v.2
    have hB_notS : ∀ b ∈ B, b ∉ S := by
      intro b hb
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨v, hr, _, _, _⟩ := hrepY hC
      rw [hr]
      exact v.2
    have hAx : ∀ a ∈ A, G.Adj x a := by
      intro a ha
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨v, hr, _, hadj, _⟩ := hrepX hC
      rw [hr]; exact hadj
    have hAy : ∀ a ∈ A, ¬G.Adj y a := by
      intro a ha hadj
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨v, hr, hmk, _, hnadj⟩ := hrepX hC
      rw [hr] at hadj
      exact hnadj ⟨v, hmk, hadj⟩
    have hBy : ∀ b ∈ B, G.Adj y b := by
      intro b hb
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨v, hr, _, hadj, _⟩ := hrepY hC
      rw [hr]; exact hadj
    have hBx : ∀ b ∈ B, ¬G.Adj x b := by
      intro b hb hadj
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨v, hr, hmk, _, hnadj⟩ := hrepY hC
      rw [hr] at hadj
      exact hnadj ⟨v, hmk, hadj⟩
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro z hzA hzB
      exact hBx z hzB (hAx z hzA)
    have hindAB : G.IsIndepSet ((A ∪ B : Finset α) : Set α) := by
      intro a ha b hb hne hadj
      rcases Finset.mem_union.mp (Finset.mem_coe.mp ha) with haA | haB <;>
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hb) with hbA | hbB
      · obtain ⟨C₁, hC₁, rfl⟩ := Finset.mem_image.mp haA
        obtain ⟨C₂, hC₂, rfl⟩ := Finset.mem_image.mp hbA
        have hCne : C₁ ≠ C₂ := fun h => hne (congrArg repX h)
        obtain ⟨v₁, hr₁, hmk₁, _, _⟩ := hrepX hC₁
        obtain ⟨v₂, hr₂, hmk₂, _, _⟩ := hrepX hC₂
        rw [hr₁, hr₂] at hadj
        exact (hcomp_sep v₁ v₂ (by rw [hmk₁, hmk₂]; exact hCne)).2 hadj
      · obtain ⟨C₁, hC₁, rfl⟩ := Finset.mem_image.mp haA
        obtain ⟨C₂, hC₂, rfl⟩ := Finset.mem_image.mp hbB
        have hCne : C₁ ≠ C₂ := fun h => (Finset.mem_sdiff.mp hC₂).2 (h ▸ (Finset.mem_sdiff.mp hC₁).1)
        obtain ⟨v₁, hr₁, hmk₁, _, _⟩ := hrepX hC₁
        obtain ⟨v₂, hr₂, hmk₂, _, _⟩ := hrepY hC₂
        rw [hr₁, hr₂] at hadj
        exact (hcomp_sep v₁ v₂ (by rw [hmk₁, hmk₂]; exact hCne)).2 hadj
      · obtain ⟨C₁, hC₁, rfl⟩ := Finset.mem_image.mp haB
        obtain ⟨C₂, hC₂, rfl⟩ := Finset.mem_image.mp hbA
        have hCne : C₁ ≠ C₂ := fun h => (Finset.mem_sdiff.mp hC₁).2 (h ▸ (Finset.mem_sdiff.mp hC₂).1)
        obtain ⟨v₁, hr₁, hmk₁, _, _⟩ := hrepY hC₁
        obtain ⟨v₂, hr₂, hmk₂, _, _⟩ := hrepX hC₂
        rw [hr₁, hr₂] at hadj
        exact (hcomp_sep v₁ v₂ (by rw [hmk₁, hmk₂]; exact hCne)).2 hadj
      · obtain ⟨C₁, hC₁, rfl⟩ := Finset.mem_image.mp haB
        obtain ⟨C₂, hC₂, rfl⟩ := Finset.mem_image.mp hbB
        have hCne : C₁ ≠ C₂ := fun h => hne (congrArg repY h)
        obtain ⟨v₁, hr₁, hmk₁, _, _⟩ := hrepY hC₁
        obtain ⟨v₂, hr₂, hmk₂, _, _⟩ := hrepY hC₂
        rw [hr₁, hr₂] at hadj
        exact (hcomp_sep v₁ v₂ (by rw [hmk₁, hmk₂]; exact hCne)).2 hadj
    have hxA : x ∉ A := fun h => hA_notS x h hx
    have hyA : y ∉ A := fun h => hA_notS y h hy
    have hxB : x ∉ B := fun h => hB_notS x h hx
    have hyB : y ∉ B := fun h => hB_notS y h hy
    have hT := isTree_induce_doubleStar hxy A B hxA hyA hxB hyB hAx hAy hBy hBx hindAB
    have hle := card_le_largestInducedTreeSize hT
    have hcard_ins : (insert x (insert y (A ∪ B))).card = A.card + B.card + 2 := by
      have hyAB : y ∉ A ∪ B := by simp [hyA, hyB]
      have hx_yAB : x ∉ insert y (A ∪ B) := by simp [hxy_ne, hxA, hxB]
      rw [Finset.card_insert_of_notMem hx_yAB, Finset.card_insert_of_notMem hyAB,
        Finset.card_union_of_disjoint hdisj]
    omega
  -- Double-counting the double-star bound over ordered pairs `(x, y)` with `x ≠ y` in `S`.
  have hsum_sdiff : ∑ x ∈ S, ∑ y ∈ S, (M x \ M y).card = ∑ C : Comp, d C * (s - d C) := by
    have h1 : ∑ x ∈ S, ∑ y ∈ S, (M x \ M y).card =
        ∑ x ∈ S, ∑ y ∈ S, ∑ C : Comp, (if adjComp x C ∧ ¬adjComp y C then 1 else 0) := by
      congr 1; ext x; congr 1; ext y
      have hfilt : M x \ M y = Finset.univ.filter (fun C => adjComp x C ∧ ¬adjComp y C) := by
        ext C
        simp [M]
      rw [hfilt, Finset.card_filter]
    rw [h1]
    have h2 : ∑ x ∈ S, ∑ y ∈ S, ∑ C : Comp, (if adjComp x C ∧ ¬adjComp y C then 1 else 0) =
        ∑ C : Comp, ∑ x ∈ S, ∑ y ∈ S, (if adjComp x C ∧ ¬adjComp y C then 1 else 0) := by
      trans (∑ x ∈ S, ∑ C : Comp, ∑ y ∈ S, (if adjComp x C ∧ ¬adjComp y C then 1 else 0))
      · congr 1; ext x; exact Finset.sum_comm
      · exact Finset.sum_comm
    rw [h2]
    congr 1; ext C
    have hcomp_card : (S.filter (fun y => ¬adjComp y C)).card = s - d C := by
      have hadd := card_filter_add_card_filter_not S (fun y => adjComp y C)
      have : d C = (S.filter (fun y => adjComp y C)).card := rfl
      omega
    calc ∑ x ∈ S, ∑ y ∈ S, (if adjComp x C ∧ ¬adjComp y C then 1 else 0)
        = ∑ x ∈ S, (if adjComp x C then (S.filter (fun y => ¬adjComp y C)).card else 0) := by
          congr 1; ext x
          by_cases hxC : adjComp x C
          · simp only [hxC, true_and, ↓reduceIte]
            exact (Finset.card_filter _ S).symm
          · simp [hxC]
      _ = ∑ x ∈ S.filter (fun x => adjComp x C), (s - d C) := by
          rw [Finset.sum_filter, hcomp_card]
      _ = d C * (s - d C) := by
          simp [d, N_S]
  have hsum_dbl : 2 * ∑ C : Comp, d C * (s - d C) ≤ s * (s - 1) * k := by
    have hlhs : 2 * ∑ C : Comp, d C * (s - d C) =
        ∑ x ∈ S, ∑ y ∈ S.erase x, ((M x \ M y).card + (M y \ M x).card) := by
      have hsymm : ∑ x ∈ S, ∑ y ∈ S, (M y \ M x).card = ∑ x ∈ S, ∑ y ∈ S, (M x \ M y).card :=
        Finset.sum_comm
      have herase : ∀ x ∈ S,
          ∑ y ∈ S.erase x, ((M x \ M y).card + (M y \ M x).card) =
          ∑ y ∈ S, ((M x \ M y).card + (M y \ M x).card) := by
        intro x hx
        rw [← Finset.add_sum_erase S (fun y => (M x \ M y).card + (M y \ M x).card) hx]
        simp
      calc 2 * ∑ C : Comp, d C * (s - d C)
          = (∑ x ∈ S, ∑ y ∈ S, (M x \ M y).card) + (∑ x ∈ S, ∑ y ∈ S, (M y \ M x).card) := by
            rw [hsymm, ← hsum_sdiff, two_mul]
        _ = ∑ x ∈ S, ∑ y ∈ S, ((M x \ M y).card + (M y \ M x).card) := by
            simp_rw [← Finset.sum_add_distrib]
        _ = ∑ x ∈ S, ∑ y ∈ S.erase x, ((M x \ M y).card + (M y \ M x).card) :=
            Finset.sum_congr rfl (fun x hx => (herase x hx).symm)
    rw [hlhs]
    calc ∑ x ∈ S, ∑ y ∈ S.erase x, ((M x \ M y).card + (M y \ M x).card)
        ≤ ∑ x ∈ S, ∑ _y ∈ S.erase x, k := by
          refine Finset.sum_le_sum (fun x hx => Finset.sum_le_sum (fun y hy => ?_))
          exact hdbl x hx y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy).symm
      _ = ∑ x ∈ S, (s - 1) * k := by
          refine Finset.sum_congr rfl (fun x hx => ?_)
          rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hx]
      _ = s * (s - 1) * k := by
          rw [Finset.sum_const, smul_eq_mul, Nat.mul_assoc]
  -- Step 4: Exact quadratic combination in `ℕ`.
  have hquad_sum : u * (k * s) ≤ (∑ C : Comp, d C * (s - d C)) + k * (∑ C : Comp, d C) := by
    calc u * (k * s)
        = ∑ _C : Comp, (k * s) := by
          rw [Finset.sum_const, Finset.card_univ, hcardComp, smul_eq_mul]
      _ ≤ ∑ C : Comp, (d C * (s - d C) + k * d C) :=
          Finset.sum_le_sum (fun C _ => nat_quad_bound (hd_ge C) (hd_le C))
      _ = (∑ C : Comp, d C * (s - d C)) + k * (∑ C : Comp, d C) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hquad_mul : (2 * u) * (k * s) ≤ (s + 2 * k + 1) * (k * s) := by
    have h1 : (2 * u) * (k * s) ≤
        2 * (∑ C : Comp, d C * (s - d C)) + 2 * k * (∑ C : Comp, d C) := by
      have h2 := Nat.mul_le_mul_left 2 hquad_sum
      rw [Nat.mul_add] at h2
      calc (2 * u) * (k * s) = 2 * (u * (k * s)) := Nat.mul_assoc 2 u (k * s)
        _ ≤ 2 * (∑ C : Comp, d C * (s - d C)) + 2 * (k * ∑ C : Comp, d C) := h2
        _ = 2 * (∑ C : Comp, d C * (s - d C)) + 2 * k * (∑ C : Comp, d C) := by
            rw [Nat.mul_assoc]
    have h2 : 2 * k * (∑ C : Comp, d C) ≤ 2 * k * (s * (k + 1)) :=
      Nat.mul_le_mul_left (2 * k) hsum_star
    have hrhs : s * (s - 1) * k + 2 * k * (s * (k + 1)) = (s + 2 * k + 1) * (k * s) := by
      have ha : s * (s - 1) * k = (s - 1) * (k * s) := by
        rw [Nat.mul_comm s (s - 1), Nat.mul_assoc, Nat.mul_comm s k]
      have hb : 2 * k * (s * (k + 1)) = (2 * k + 2) * (k * s) := by
        calc 2 * k * (s * (k + 1))
            = 2 * (k * s) * (k + 1) := by
              rw [Nat.mul_assoc 2 k (s * (k + 1)), ← Nat.mul_assoc k s (k + 1),
                ← Nat.mul_assoc 2 (k * s) (k + 1)]
          _ = (2 * (k + 1)) * (k * s) := by
              rw [Nat.mul_comm (2 * (k * s)) (k + 1), ← Nat.mul_assoc (k + 1) 2 (k * s),
                Nat.mul_comm (k + 1) 2]
          _ = (2 * k + 2) * (k * s) := by rw [Nat.mul_add, Nat.mul_one]
      rw [ha, hb, ← Nat.add_mul]
      congr 1
      omega
    omega
  have hquad : 2 * u ≤ s + 2 * k + 1 :=
    Nat.le_of_mul_le_mul_right hquad_mul (Nat.mul_pos (by omega) (by omega))
  -- Step 5: Deduce `u ≤ s + 1`.
  have hu_le : u ≤ s + 1 := by
    by_cases h2ks : 2 * k ≤ s
    · omega
    · have hku : u * k ≤ ∑ C : Comp, d C := by
        calc u * k
            = ∑ _C : Comp, k := by
              rw [Finset.sum_const, Finset.card_univ, hcardComp, smul_eq_mul]
          _ ≤ ∑ C : Comp, d C := Finset.sum_le_sum (fun C _ => hd_ge C)
      have hku_lt : u * k < (s + 2) * k := by
        have hsk : s * (k + 1) = s * k + s := by rw [Nat.mul_add, Nat.mul_one]
        have hs2k : s * k + 2 * k = (s + 2) * k := by rw [Nat.add_mul]
        omega
      have hu_lt : u < s + 2 := Nat.lt_of_mul_lt_mul_right hku_lt
      omega
  exact ⟨hu_le, hquad⟩

/-! ### Theorem B: Unbounded Independence Number at Sharp Equality `κ = 2, tree = 4` -/

/-- The middle clique predicate in the extremal split graph `M_m` on `Fin (3 * m + 2)`. -/
private def inMiddleClique (m : ℕ) (v : Fin (3 * m + 2)) : Prop :=
  2 ≤ v.val ∧ v.val < 2 * m + 2

private instance (m : ℕ) (v : Fin (3 * m + 2)) : Decidable (inMiddleClique m v) :=
  inferInstanceAs (Decidable (2 ≤ v.val ∧ v.val < 2 * m + 2))

/-- Adjacency relation of the extremal split graph `M_m` on `Fin (3 * m + 2)`:
- bottom band `{0, 1}` is completely adjacent to the middle clique `{2, ..., 2m + 1}`;
- middle band `{2, ..., 2m + 1}` is a clique `K_{2m}`;
- top band `u_i = 2m + 2 + i` (`0 ≤ i < m`) is adjacent solely to the pair `{2 + 2i, 3 + 2i}`. -/
private def extremalAdj (m : ℕ) (u v : Fin (3 * m + 2)) : Prop :=
  (inMiddleClique m u ∧ inMiddleClique m v ∧ u ≠ v) ∨
  (u.val < 2 ∧ inMiddleClique m v) ∨
  (v.val < 2 ∧ inMiddleClique m u) ∨
  (2 * m + 2 ≤ u.val ∧ inMiddleClique m v ∧ (v.val - 2) / 2 = u.val - (2 * m + 2)) ∨
  (2 * m + 2 ≤ v.val ∧ inMiddleClique m u ∧ (u.val - 2) / 2 = v.val - (2 * m + 2))

/-- The extremal graph `M_m` on `Fin (3 * m + 2)`. -/
private def extremalGraph (m : ℕ) : SimpleGraph (Fin (3 * m + 2)) where
  Adj := extremalAdj m
  symm := ⟨fun _ _ h => by
    rcases h with ⟨hu, hv, hne⟩ | ⟨hu, hv⟩ | ⟨hv, hu⟩ | ⟨hu, hv, hdiv⟩ | ⟨hv, hu, hdiv⟩
    · exact Or.inl ⟨hv, hu, hne.symm⟩
    · exact Or.inr (Or.inr (Or.inl ⟨hu, hv⟩))
    · exact Or.inr (Or.inl ⟨hv, hu⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hu, hv, hdiv⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hv, hu, hdiv⟩)))⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨_, _, hne⟩ | ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩ | ⟨hu1, hu2, _⟩ | ⟨hu1, hu2, _⟩
    · exact hne rfl
    · exact absurd hu1 (by unfold inMiddleClique at hu2; omega)
    · exact absurd hu1 (by unfold inMiddleClique at hu2; omega)
    · exact absurd hu1 (by unfold inMiddleClique at hu2; omega)
    · exact absurd hu1 (by unfold inMiddleClique at hu2; omega)⟩

private lemma extremalGraph_not_adj_outside {m : ℕ} {u v : Fin (3 * m + 2)}
    (hu : ¬inMiddleClique m u) (hv : ¬inMiddleClique m v) :
    ¬(extremalGraph m).Adj u v := by
  intro h
  rcases h with ⟨h1, _, _⟩ | ⟨_, h2⟩ | ⟨_, h1⟩ | ⟨_, h2, _⟩ | ⟨_, h1, _⟩
  · exact hu h1
  · exact hv h2
  · exact hu h1
  · exact hv h2
  · exact hu h1

private lemma extremalGraph_adj_implies_inMiddleClique {m : ℕ} {u v : Fin (3 * m + 2)}
    (hu : ¬inMiddleClique m u) (hadj : (extremalGraph m).Adj u v) :
    inMiddleClique m v := by
  by_contra hv
  exact extremalGraph_not_adj_outside hu hv hadj

private lemma no_triangle_of_isTree {α : Type*} {G : SimpleGraph α}
    (hT : G.IsTree) {x y z : α}
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x) : False := by
  let p : G.Walk x x := Walk.cons hxy (Walk.cons hyz (Walk.cons hzx Walk.nil))
  have hp : p.IsCycle :=
    { edges_nodup := by
        simp [p, hxy.ne, hyz.ne, hzx.ne, hxy.ne.symm, hzx.ne.symm]
      ne_nil := by simp [p]
      support_nodup := by
        simp [p, hyz.ne, hzx.ne, hxy.ne.symm] }
  exact hT.isAcyclic p hp

private lemma exists_adj_of_walk_ne {α : Type*} {G : SimpleGraph α} {x y : α}
    (p : G.Walk x y) (hne : x ≠ y) : ∃ w : α, G.Adj x w := by
  cases p with
  | nil => exact (hne rfl).elim
  | cons hadj _ => exact ⟨_, hadj⟩

/-- **Unbounded Independence Number at Sharp Equality `κ = 2, tree = 4`**:
For every `m ≥ 1`, there exists a connected graph `M_m` on `3m + 2` vertices with
`vertexConnectivity M_m = 2`, `largestInducedTreeSize M_m = 4` (tight WOWII #199 equality),
and an independent set of size `m + 2`. -/
theorem unbounded_alpha_family (m : ℕ) (hm : 1 ≤ m) :
    ∃ G : SimpleGraph (Fin (3 * m + 2)),
      G.Connected ∧
      vertexConnectivity G = 2 ∧
      largestInducedTreeSize G = 4 ∧
      ∃ I : Finset (Fin (3 * m + 2)),
        G.IsIndepSet (I : Set (Fin (3 * m + 2))) ∧ I.card = m + 2 := by
  let G := extremalGraph m
  refine ⟨G, ?_, ?_, ?_, ?_⟩
  · -- 1. `G.Connected`
    have : Nonempty (Fin (3 * m + 2)) := ⟨⟨0, by omega⟩⟩
    let c : Fin (3 * m + 2) := ⟨2, by omega⟩
    have hcK : inMiddleClique m c := by unfold inMiddleClique; dsimp only [c]; omega
    have hreach : ∀ v : Fin (3 * m + 2), G.Reachable c v := by
      intro v
      by_cases hvA : v.val < 2
      · have hadj : G.Adj c v := Or.inr (Or.inr (Or.inl ⟨hvA, hcK⟩))
        exact hadj.reachable
      · by_cases hvK : v.val < 2 * m + 2
        · by_cases hvc : c = v
          · exact hvc ▸ SimpleGraph.Reachable.refl c
          · have hvK' : inMiddleClique m v := by unfold inMiddleClique; omega
            have hadj : G.Adj c v := Or.inl ⟨hcK, hvK', hvc⟩
            exact hadj.reachable
        · let w : Fin (3 * m + 2) := ⟨2 + 2 * (v.val - (2 * m + 2)), by omega⟩
          have hwK : inMiddleClique m w := by unfold inMiddleClique; dsimp only [w]; omega
          have hcw : G.Reachable c w := by
            by_cases h : c = w
            · exact h ▸ SimpleGraph.Reachable.refl c
            · have hadj : G.Adj c w := Or.inl ⟨hcK, hwK, h⟩
              exact hadj.reachable
          have hwv : G.Adj w v :=
            Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, hwK, by dsimp only [w]; omega⟩)))
          exact hcw.trans hwv.reachable
    exact ⟨fun u v => (hreach u).symm.trans (hreach v)⟩
  · -- 2. `vertexConnectivity G = 2`
    have : Nontrivial (Fin (3 * m + 2)) :=
      ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
    have hle : vertexConnectivity G ≤ 2 := by
      let v2 : Fin (3 * m + 2) := ⟨2, by omega⟩
      let v3 : Fin (3 * m + 2) := ⟨3, by omega⟩
      let S : Finset (Fin (3 * m + 2)) := {v2, v3}
      have hScard : S.card ≤ 2 := by
        calc S.card ≤ ({v3} : Finset _).card + 1 := Finset.card_insert_le _ _
          _ = 2 := by simp
      have hnc : ¬(G.induce ((S : Set (Fin (3 * m + 2)))ᶜ)).Connected := by
        intro hconn
        let a : Fin (3 * m + 2) := ⟨0, by omega⟩
        let u0 : Fin (3 * m + 2) := ⟨2 * m + 2, by omega⟩
        have haS : a ∈ ((S : Set (Fin (3 * m + 2)))ᶜ) := by
          simp [S, a, v2, v3, Fin.ext_iff]
        have hu0S : u0 ∈ ((S : Set (Fin (3 * m + 2)))ᶜ) := by
          simp only [Set.mem_compl_iff, Finset.mem_coe, S, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff, u0, v2, v3]
          omega
        obtain ⟨p⟩ := hconn ⟨u0, hu0S⟩ ⟨a, haS⟩
        have hne_u0a : (⟨u0, hu0S⟩ : ↥((S : Set (Fin (3 * m + 2)))ᶜ)) ≠ ⟨a, haS⟩ := by
          intro h
          have hv := congrArg (fun z : ↥((S : Set (Fin (3 * m + 2)))ᶜ) => z.1.val) h
          dsimp only [u0, a] at hv
          omega
        obtain ⟨w, hadj⟩ := exists_adj_of_walk_ne p hne_u0a
        have hmem : w.1 ∈ S := by
          have hadj' : extremalAdj m u0 w.1 := hadj
          unfold extremalAdj inMiddleClique at hadj'
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, S, v2, v3]
          dsimp only [u0] at hadj'
          omega
        exact w.2 hmem
      exact le_trans (vertexConnectivity_le_of_not_connected_compl hnc) hScard
    have hge : 2 ≤ vertexConnectivity G := by
      refine card_le_vertexConnectivity_of_forall_connected (by simp; omega) ?_
      intro S hScard
      have hpair : ∀ x y : Fin (3 * m + 2), x ≠ y → x ∉ S ∨ y ∉ S := by
        intro x y hne
        by_contra hboth
        push Not at hboth
        have hsub : ({x, y} : Finset (Fin (3 * m + 2))) ⊆ S := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> [exact hboth.1; exact hboth.2]
        have h2 : 2 ≤ S.card := by
          calc 2 = ({x, y} : Finset (Fin (3 * m + 2))).card := by simp [hne]
            _ ≤ S.card := Finset.card_le_card hsub
        omega
      let v2 : Fin (3 * m + 2) := ⟨2, by omega⟩
      let v3 : Fin (3 * m + 2) := ⟨3, by omega⟩
      have hbase_ex : ∃ b : ↥((S : Set (Fin (3 * m + 2)))ᶜ), inMiddleClique m b.1 := by
        rcases hpair v2 v3 (by simp [v2, v3]) with h2 | h3
        · exact ⟨⟨v2, h2⟩, by unfold inMiddleClique; dsimp only [v2]; omega⟩
        · exact ⟨⟨v3, h3⟩, by unfold inMiddleClique; dsimp only [v3]; omega⟩
      obtain ⟨b, hbK⟩ := hbase_ex
      have : Nonempty ↥((S : Set (Fin (3 * m + 2)))ᶜ) := ⟨b⟩
      have hreach : ∀ z : ↥((S : Set (Fin (3 * m + 2)))ᶜ),
          (G.induce ((S : Set (Fin (3 * m + 2)))ᶜ)).Reachable b z := by
        intro z
        by_cases hzA : z.1.val < 2
        · have hadj : (G.induce ((S : Set (Fin (3 * m + 2)))ᶜ)).Adj b z :=
            Or.inr (Or.inr (Or.inl ⟨hzA, hbK⟩))
          exact hadj.reachable
        · by_cases hzK : z.1.val < 2 * m + 2
          · by_cases hbz : b = z
            · exact hbz ▸ SimpleGraph.Reachable.refl b
            · have hzK' : inMiddleClique m z.1 := by unfold inMiddleClique; omega
              have hne : b.1 ≠ z.1 := fun h => hbz (Subtype.ext h)
              have hadj : (G.induce ((S : Set (Fin (3 * m + 2)))ᶜ)).Adj b z :=
                Or.inl ⟨hbK, hzK', hne⟩
              exact hadj.reachable
          · let w0 : Fin (3 * m + 2) := ⟨2 + 2 * (z.1.val - (2 * m + 2)), by omega⟩
            let w1 : Fin (3 * m + 2) := ⟨3 + 2 * (z.1.val - (2 * m + 2)), by omega⟩
            have hne01 : w0 ≠ w1 := by simp [w0, w1, Fin.ext_iff]
            have hw_ex : ∃ w : ↥((S : Set (Fin (3 * m + 2)))ᶜ),
                inMiddleClique m w.1 ∧ G.Adj w.1 z.1 := by
              rcases hpair w0 w1 hne01 with h0 | h1
              · refine ⟨⟨w0, h0⟩, by unfold inMiddleClique; dsimp only [w0]; omega, ?_⟩
                exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega,
                  by unfold inMiddleClique; dsimp only [w0]; omega, by dsimp only [w0]; omega⟩)))
              · refine ⟨⟨w1, h1⟩, by unfold inMiddleClique; dsimp only [w1]; omega, ?_⟩
                exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega,
                  by unfold inMiddleClique; dsimp only [w1]; omega, by dsimp only [w1]; omega⟩)))
            obtain ⟨w, hwK, hwz⟩ := hw_ex
            have hbw : (G.induce ((S : Set (Fin (3 * m + 2)))ᶜ)).Reachable b w := by
              by_cases h : b = w
              · exact h ▸ SimpleGraph.Reachable.refl b
              · have hadj : (G.induce ((S : Set (Fin (3 * m + 2)))ᶜ)).Adj b w :=
                  Or.inl ⟨hbK, hwK, fun heq => h (Subtype.ext heq)⟩
                exact hadj.reachable
            have hwz' : (G.induce ((S : Set (Fin (3 * m + 2)))ᶜ)).Adj w z := hwz
            exact hbw.trans hwz'.reachable
      exact ⟨fun x y => (hreach x).symm.trans (hreach y)⟩
    omega
  · -- 3. `largestInducedTreeSize G = 4`
    have hge4 : 4 ≤ largestInducedTreeSize G := by
      let c : Fin (3 * m + 2) := ⟨2, by omega⟩
      let a0 : Fin (3 * m + 2) := ⟨0, by omega⟩
      let a1 : Fin (3 * m + 2) := ⟨1, by omega⟩
      let u0 : Fin (3 * m + 2) := ⟨2 * m + 2, by omega⟩
      let L : Finset (Fin (3 * m + 2)) := {a0, a1, u0}
      have hLcard : L.card = 3 := by
        have h01 : a0 ≠ a1 := by simp [a0, a1]
        have h0u : a0 ≠ u0 := by simp [a0, u0, Fin.ext_iff]
        have h1u : a1 ≠ u0 := by simp [a1, u0, Fin.ext_iff]
        simp [L, h01, h0u, h1u]
      have hLadj : ∀ x ∈ L, G.Adj c x := by
        intro x hx
        have hcK : inMiddleClique m c := by unfold inMiddleClique; dsimp only [c]; omega
        simp only [L, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inl ⟨by dsimp only [a0]; omega, hcK⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨by dsimp only [a1]; omega, hcK⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by dsimp only [u0]; omega, hcK,
            by dsimp only [c, u0]; omega⟩)))
      have hLind : G.IsIndepSet (L : Set (Fin (3 * m + 2))) := by
        intro x hx y hy _
        have hnotK : ∀ z ∈ L, ¬inMiddleClique m z := by
          intro z hz
          simp only [L, Finset.mem_insert, Finset.mem_singleton] at hz
          unfold inMiddleClique
          rcases hz with rfl | rfl | rfl <;> dsimp only [a0, a1, u0] <;> omega
        exact extremalGraph_not_adj_outside
          (hnotK x (Finset.mem_coe.mp hx)) (hnotK y (Finset.mem_coe.mp hy))
      have hstar := card_add_one_le_largestInducedTreeSize_of_star c L hLadj hLind
      omega
    have hle4 : largestInducedTreeSize G ≤ 4 := by
      unfold largestInducedTreeSize
      have hne : {n | ∃ s : Finset (Fin (3 * m + 2)),
          s.card = n ∧ (G.induce (s : Set (Fin (3 * m + 2)))).IsTree}.Nonempty :=
        ⟨1, {⟨0, by omega⟩}, by simp, isTree_induce_singleton G _⟩
      apply csSup_le hne
      rintro n ⟨s, rfl, hT⟩
      let sK := s.filter (inMiddleClique m)
      let sI := s.filter (fun v => ¬inMiddleClique m v)
      have hsplit : s.card = sK.card + sI.card :=
        (card_filter_add_card_filter_not s (inMiddleClique m)).symm
      -- Every vertex in `sI` has a neighbor in `sK` whenever another vertex exists in `s`.
      have hI_nbr : ∀ v ∈ sI, ∀ w ∈ s, w ≠ v → ∃ x ∈ sK, G.Adj v x := by
        intro v hv w hw hne
        have hvS : v ∈ s := (Finset.mem_filter.mp hv).1
        have hvI : ¬inMiddleClique m v := (Finset.mem_filter.mp hv).2
        obtain ⟨p⟩ := hT.connected ⟨v, hvS⟩ ⟨w, hw⟩
        have hne' : (⟨v, hvS⟩ : ↥(s : Set (Fin (3 * m + 2)))) ≠ ⟨w, hw⟩ :=
          fun h => hne (congrArg Subtype.val h).symm
        obtain ⟨x, hadj⟩ := exists_adj_of_walk_ne p hne'
        have hxK : inMiddleClique m x.1 := extremalGraph_adj_implies_inMiddleClique hvI hadj
        exact ⟨x.1, Finset.mem_filter.mpr ⟨x.2, hxK⟩, hadj⟩
      -- `sK.card ≤ 2` since `sK` is a clique and `G.induce s` is acyclic.
      have hsK_le2 : sK.card ≤ 2 := by
        by_contra hgt
        have h3 : 2 < sK.card := by omega
        obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp h3
        obtain ⟨hxS, hxK⟩ := Finset.mem_filter.mp hx
        obtain ⟨hyS, hyK⟩ := Finset.mem_filter.mp hy
        obtain ⟨hzS, hzK⟩ := Finset.mem_filter.mp hz
        exact no_triangle_of_isTree hT (x := ⟨x, hxS⟩) (y := ⟨y, hyS⟩) (z := ⟨z, hzS⟩)
          (Or.inl ⟨hxK, hyK, hxy⟩) (Or.inl ⟨hyK, hzK, hyz⟩) (Or.inl ⟨hzK, hxK, hxz.symm⟩)
      -- Split on `sK.card ∈ {0, 1, 2}`.
      have hcases : sK.card = 0 ∨ sK.card = 1 ∨ sK.card = 2 := by omega
      rcases hcases with h0 | h1 | h2
      · -- Case `sK.card = 0`: `s ⊆ I`, so `s` has no edges and hence `s.card ≤ 1`.
        have hsK_empty : sK = ∅ := Finset.card_eq_zero.mp h0
        have hs_le1 : s.card ≤ 1 := by
          refine Finset.card_le_one.mpr ?_
          intro u hu v hv
          by_contra hne
          have huI : u ∈ sI := by
            refine Finset.mem_filter.mpr ⟨hu, ?_⟩
            intro huK
            have : u ∈ sK := Finset.mem_filter.mpr ⟨hu, huK⟩
            simp [hsK_empty] at this
          obtain ⟨x, hx, _⟩ := hI_nbr u huI v hv (Ne.symm hne)
          simp [hsK_empty] at hx
        omega
      · -- Case `sK.card = 1`: `sK = {x}`, every `v ∈ sI` is adjacent to `x`, at most 3 such `v`.
        obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp h1
        have hxmem : x ∈ sK := by rw [hx_eq]; exact Finset.mem_singleton_self x
        obtain ⟨hxS, hxK⟩ := Finset.mem_filter.mp hxmem
        have hxK' : 2 ≤ x.val ∧ x.val < 2 * m + 2 := hxK
        let T : Finset (Fin (3 * m + 2)) :=
          {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2 * m + 2 + (x.val - 2) / 2, by omega⟩}
        have hsub : sI ⊆ T := by
          intro v hv
          have hvI : ¬inMiddleClique m v := (Finset.mem_filter.mp hv).2
          have hxv_ne : x ≠ v := fun heq => hvI (heq ▸ hxK)
          obtain ⟨y, hyK, hvy⟩ := hI_nbr v hv x hxS hxv_ne
          have hyx : y = x := by rw [hx_eq] at hyK; exact Finset.mem_singleton.mp hyK
          rw [hyx] at hvy
          have hadj : extremalAdj m v x := hvy
          unfold extremalAdj inMiddleClique at hadj
          unfold inMiddleClique at hvI
          simp only [T, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
          omega
        have hTcard : T.card ≤ 3 := by
          calc T.card ≤ ({⟨1, by omega⟩, ⟨2 * m + 2 + (x.val - 2) / 2, by omega⟩} :
                Finset (Fin (3 * m + 2))).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({⟨2 * m + 2 + (x.val - 2) / 2, by omega⟩} :
                Finset (Fin (3 * m + 2))).card + 1 + 1 := by
                  have := Finset.card_insert_le
                    (⟨1, by omega⟩ : Fin (3 * m + 2))
                    ({⟨2 * m + 2 + (x.val - 2) / 2, by omega⟩} : Finset (Fin (3 * m + 2)))
                  omega
            _ = 3 := by simp
        have hsI_le : sI.card ≤ 3 := le_trans (Finset.card_le_card hsub) hTcard
        omega
      · -- Case `sK.card = 2`: `sK = {x, y}`, no `v ∈ sI` can be adjacent to both `x` and `y`.
        obtain ⟨x, y, hxy_ne, hxy_eq⟩ := Finset.card_eq_two.mp h2
        have hxmem : x ∈ sK := by rw [hxy_eq]; simp
        have hymem : y ∈ sK := by rw [hxy_eq]; simp
        obtain ⟨hxS, hxK⟩ := Finset.mem_filter.mp hxmem
        obtain ⟨hyS, hyK⟩ := Finset.mem_filter.mp hymem
        have hxK' : 2 ≤ x.val ∧ x.val < 2 * m + 2 := hxK
        have hyK' : 2 ≤ y.val ∧ y.val < 2 * m + 2 := hyK
        let T : Finset (Fin (3 * m + 2)) :=
          {⟨2 * m + 2 + (x.val - 2) / 2, by omega⟩, ⟨2 * m + 2 + (y.val - 2) / 2, by omega⟩}
        have hsub : sI ⊆ T := by
          intro v hv
          obtain ⟨hvS, hvI⟩ := Finset.mem_filter.mp hv
          have hxv_ne : x ≠ v := fun heq => hvI (heq ▸ hxK)
          obtain ⟨z, hzK, hvz⟩ := hI_nbr v hv x hxS hxv_ne
          have hnot_both : ¬(G.Adj v x ∧ G.Adj v y) := by
            rintro ⟨hvx, hvy⟩
            exact no_triangle_of_isTree hT (x := ⟨v, hvS⟩) (y := ⟨x, hxS⟩) (z := ⟨y, hyS⟩)
              hvx (Or.inl ⟨hxK, hyK, hxy_ne⟩) hvy.symm
          have hv_ge2 : ¬v.val < 2 := by
            intro hvlt
            exact hnot_both ⟨Or.inr (Or.inl ⟨hvlt, hxK⟩), Or.inr (Or.inl ⟨hvlt, hyK⟩)⟩
          have hz_xy : z = x ∨ z = y := by
            rw [hxy_eq] at hzK
            simpa using hzK
          simp only [T, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
          rcases hz_xy with hzx | hzy
          · rw [hzx] at hvz
            have hadj : extremalAdj m v x := hvz
            unfold extremalAdj inMiddleClique at hadj
            unfold inMiddleClique at hvI
            omega
          · rw [hzy] at hvz
            have hadj : extremalAdj m v y := hvz
            unfold extremalAdj inMiddleClique at hadj
            unfold inMiddleClique at hvI
            omega
        have hTcard : T.card ≤ 2 := by
          calc T.card ≤ ({⟨2 * m + 2 + (y.val - 2) / 2, by omega⟩} :
                Finset (Fin (3 * m + 2))).card + 1 := Finset.card_insert_le _ _
            _ = 2 := by simp
        have hsI_le : sI.card ≤ 2 := le_trans (Finset.card_le_card hsub) hTcard
        omega
    omega
  · -- 4. Independent set of size `m + 2`.
    let f : Fin (m + 2) → Fin (3 * m + 2) := fun i =>
      if hi : i.val < 2 then ⟨i.val, by omega⟩ else ⟨2 * m + i.val, by omega⟩
    have hf_inj : Function.Injective f := by
      intro i j hij
      apply Fin.ext
      dsimp only [f] at hij
      split_ifs at hij <;> simp only [Fin.mk.injEq] at hij <;> omega
    have hf_notK : ∀ i : Fin (m + 2), ¬inMiddleClique m (f i) := by
      intro i
      unfold inMiddleClique
      dsimp only [f]
      split_ifs <;> dsimp only <;> omega
    let I : Finset (Fin (3 * m + 2)) := Finset.univ.map ⟨f, hf_inj⟩
    refine ⟨I, ?_, ?_⟩
    · intro x hx y hy _
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
      exact extremalGraph_not_adj_outside (hf_notK i) (hf_notK j)
    · simp [I]

end WOW199
