/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import Mathlib.Combinatorics.Hall.Finite
public import WOW199.Defs
public import WOW199.UniversalToughness
public import WOW199.SplitTraceable
public import WOW199.SplitGeneral
public import WOW199.WoodallHopping
public import WOW199.K3Structure
public import WOW199.BigalkeJung

/-!
# All-`κ` Structural Theory and Linear-Factor Traceability for Split Graphs (WOWII #199)

This file advances the general-`κ` theory of Written on the Wall II Conjecture 199 on split
graphs `G = (K, I)` across **all** vertex connectivities `κ(G) ≥ 1`:

1. **Split-Graph Universal Toughness (`split_wow199_universal_toughness`)**:
   For every `W ⊆ I`, `|W| ≤ |N_K(W)| + 1`, and `|W| ≤ |N_K(W)|` whenever `N_K(W) ⊂ K`.
2. **Universal Flow / Obstacle-A Elimination (`split_wow199_flow_condition` and
   `split_wow199_strong_flow_condition`)**:
   For every `W ⊆ I`, letting `K₁(W) = {x ∈ K : |N_W(x)| = 1}` and
   `K₂(W) = {x ∈ K : |N_W(x)| ≥ 2}`:
   - `2 * |W| - 2 ≤ |K₁(W)| + 2 * |K₂(W)|` for ALL `κ(G) ≥ 1`, ruling out Chvátal-type
     `(1, 2)`-factor deficit obstructions universally.
   - `2 * |W| - 1 ≤ |K₁(W)| + 2 * |K₂(W)|` for ALL `κ(G) ≥ 3`, `|I| ≤ |K|`, `|W| ≥ 2`.
3. **Two-Line Cancellation & `3/2`-Plotkin Threshold (`split_wow199_twoLine_cancellation` and
   `split_wow199_plotkin_three_halves_threshold`)**:
   - Whenever `Y ⊆ I` has `X := N_K(Y) ⊂ K`, every `y ∈ X` and `x' ∈ K \ X` satisfy
     `2 * |N_Y(y)| + |N_I(x')| ≤ 2 * κ(G) + 1`.
   - Every `W ⊆ I` violating `3/2`-expansion (`2 * |N_K(W)| < 3 * |W|`) satisfies
     `|W| ≤ 4 * κ(G) + 1` and `|N_K(W)| ≤ 6 * κ(G) + 1`.
4. **2-Hall Reduction Theorem (`split_twoHall_reduction`)**:
   In any vertex-minimal non-traceable WOWII #199 split graph `G = (K, I)`, every proper
   `W ⊂ I` satisfies `|K \ N_K(W)| + 1 ≤ 2 * |I \ W|` (and in particular `|K| ≤ 2 * |I| - 1`).
5. **Woodall `(n - 1)`-Cycle Segment Bound (`split_woodall_segment_bound`)**:
   Applying `WOW199.woodall_hopping_lemma` to `G⁺ = joinK1 G` yields `Y ⊆ I`, `X = N_K(Y) ⊂ K`
   with `2 * |X| + 2 ≤ |I| + |Y|`.
6. **Headline All-`κ` Linear-Factor Traceability (`split_wow199_of_card_indep_le_five_fourths`)**:
   Every connected split graph `G = (K, I)` satisfying WOWII #199 with
   `4 * |I| ≤ 5 * κ(G) + 4` has a Hamiltonian path — unconditionally breaking the `α ≤ κ + O(1)`
   barrier of Chvátal–Erdős (1972) and Bigalke–Jung (1979) by an unbounded linear margin `κ / 4`.
7. **Headline Unconditional `α ≤ κ + 3` Split Traceability
   (`split_wow199_of_card_indep_le_kappa_add_three`)**:
   Every connected split graph `G = (K, I)` satisfying WOWII #199 with `|I| ≤ κ(G) + 3` has a
   Hamiltonian path for **every** `κ(G) ≥ 1`.
-/

@[expose] public section

namespace WOW199

open SimpleGraph

/-! ### Section 1: Split-Graph Neighborhoods, Subgraph Heredity, and Universal Toughness -/

/-- The clique neighborhood `N_K(W)` of a subset `W ⊆ I` in a split graph `G = (K, I)`. -/
noncomputable def splitNbhdK {α : Type*} [DecidableEq α]
    (G : SimpleGraph α) (K W : Finset α) : Finset α :=
  open scoped Classical in K.filter (fun x => ∃ u ∈ W, G.Adj u x)

@[simp]
lemma mem_splitNbhdK {α : Type*} [DecidableEq α]
    {G : SimpleGraph α} {K W : Finset α} {x : α} :
    x ∈ splitNbhdK G K W ↔ x ∈ K ∧ ∃ u ∈ W, G.Adj u x := by
  classical
  simp [splitNbhdK]

lemma splitNbhdK_subset {α : Type*} [DecidableEq α]
    (G : SimpleGraph α) (K W : Finset α) : splitNbhdK G K W ⊆ K := by
  classical
  exact Finset.filter_subset _ K

lemma splitNbhdK_mono {α : Type*} [DecidableEq α]
    (G : SimpleGraph α) (K : Finset α) {W₁ W₂ : Finset α} (h : W₁ ⊆ W₂) :
    splitNbhdK G K W₁ ⊆ splitNbhdK G K W₂ := by
  intro x hx
  obtain ⟨hxK, u, hu, hadj⟩ := mem_splitNbhdK.mp hx
  exact mem_splitNbhdK.mpr ⟨hxK, u, h hu, hadj⟩

@[simp]
lemma splitNbhdK_empty {α : Type*} [DecidableEq α]
    (G : SimpleGraph α) (K : Finset α) : splitNbhdK G K ∅ = ∅ := by
  ext x; simp

lemma splitNbhdK_union {α : Type*} [DecidableEq α]
    (G : SimpleGraph α) (K W₁ W₂ : Finset α) :
    splitNbhdK G K (W₁ ∪ W₂) = splitNbhdK G K W₁ ∪ splitNbhdK G K W₂ := by
  ext x
  simp only [mem_splitNbhdK, Finset.mem_union]
  constructor
  · rintro ⟨hxK, u, hu1 | hu2, hadj⟩
    · exact Or.inl ⟨hxK, u, hu1, hadj⟩
    · exact Or.inr ⟨hxK, u, hu2, hadj⟩
  · rintro (⟨hxK, u, hu, hadj⟩ | ⟨hxK, u, hu, hadj⟩)
    · exact ⟨hxK, u, Or.inl hu, hadj⟩
    · exact ⟨hxK, u, Or.inr hu, hadj⟩

/-- Induced split structure on `K' ∪ I'` whenever `K' ⊆ K` and `I' ⊆ I`. -/
lemma isSplitGraph_induce_union {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {K I K' I' : Finset α} (hS : IsSplitGraph G K I)
    (hK' : K' ⊆ K) (hI' : I' ⊆ I) :
    let S : Set α := ((K' ∪ I' : Finset α) : Set α)
    let Ksub : Finset ↥S := Finset.univ.filter (fun v => v.1 ∈ K')
    let Isub : Finset ↥S := Finset.univ.filter (fun v => v.1 ∈ I')
    IsSplitGraph (G.induce S) Ksub Isub ∧ Ksub.card = K'.card ∧ Isub.card = I'.card := by
  classical
  intro S Ksub Isub
  have hdisj' : Disjoint K' I' := hS.disjoint.mono hK' hI'
  have hKcard : Ksub.card = K'.card := by
    refine Finset.card_bij (fun v _ => v.1)
      (fun v hv => (Finset.mem_filter.mp hv).2)
      (fun a _ b _ hab => Subtype.ext hab)
      (fun x hx => ⟨⟨x, Finset.mem_coe.mpr (Finset.mem_union_left I' hx)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
  have hIcard : Isub.card = I'.card := by
    refine Finset.card_bij (fun v _ => v.1)
      (fun v hv => (Finset.mem_filter.mp hv).2)
      (fun a _ b _ hab => Subtype.ext hab)
      (fun u hu => ⟨⟨u, Finset.mem_coe.mpr (Finset.mem_union_right K' hu)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hKcard, hIcard⟩
  · rw [Finset.disjoint_left]
    intro v hvK hvI
    exact Finset.disjoint_left.mp hdisj' (Finset.mem_filter.mp hvK).2 (Finset.mem_filter.mp hvI).2
  · ext v
    simp only [Ksub, Isub, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact Finset.mem_union.mp (Finset.mem_coe.mp v.2)
  · intro a ha b hb hab
    exact hS.clique (hK' (Finset.mem_filter.mp ha).2) (hK' (Finset.mem_filter.mp hb).2)
      (fun h => hab (Subtype.ext h))
  · intro a ha b hb hab
    exact hS.indep (hI' (Finset.mem_filter.mp ha).2) (hI' (Finset.mem_filter.mp hb).2)
      (fun h => hab (Subtype.ext h))

/-- In any split graph `G = (K, I)` where every `u ∈ I` has `|N_K(u)| ≥ k ≥ 1` and `k < |K|`,
`G` is connected and `k ≤ vertexConnectivity G`. -/
lemma split_connected_and_kappa_ge {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    {G : SimpleGraph α} {K I : Finset α} (hS : IsSplitGraph G K I)
    {k : ℕ} (hk1 : 1 ≤ k) (hdeg : open scoped Classical in ∀ u ∈ I, k ≤ (K.filter (G.Adj u)).card)
    (hKgt : k < K.card) :
    G.Connected ∧ k ≤ vertexConnectivity G := by
  classical
  have hconn_of_cut : ∀ S : Finset α, S.card < k → (G.induce ((S : Set α)ᶜ)).Connected := by
    intro S hSlt
    have hKrem_ne : (K \ S).Nonempty := by
      rw [← Finset.card_pos]
      have := Finset.le_card_sdiff S K
      omega
    obtain ⟨x₀, hx₀⟩ := hKrem_ne
    have hx₀K : x₀ ∈ K := (Finset.mem_sdiff.mp hx₀).1
    have hx₀S : x₀ ∉ S := (Finset.mem_sdiff.mp hx₀).2
    have : Nonempty ↥((S : Set α)ᶜ) := ⟨⟨x₀, hx₀S⟩⟩
    refine ⟨fun a b => ?_⟩
    have hreach : ∀ v : ↥((S : Set α)ᶜ),
        (G.induce ((S : Set α)ᶜ)).Reachable ⟨x₀, hx₀S⟩ v := by
      intro v
      rcases hS.mem_K_or_I v.1 with hvK | hvI
      · by_cases hveq : v.1 = x₀
        · have h : (⟨x₀, hx₀S⟩ : ↥((S : Set α)ᶜ)) = v := Subtype.ext hveq.symm
          exact h ▸ SimpleGraph.Reachable.refl _
        · exact SimpleGraph.Adj.reachable (hS.clique hx₀K hvK (Ne.symm hveq))
      · have hnb : ((K.filter (G.Adj v.1)) \ S).Nonempty := by
          rw [← Finset.card_pos]
          have h1 := hdeg v.1 hvI
          have h2 := Finset.le_card_sdiff S (K.filter (G.Adj v.1))
          omega
        obtain ⟨y, hy⟩ := hnb
        have hyK : y ∈ K := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).1
        have hvy : G.Adj v.1 y := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).2
        have hyS : y ∉ S := (Finset.mem_sdiff.mp hy).2
        have hxy : (G.induce ((S : Set α)ᶜ)).Reachable ⟨x₀, hx₀S⟩ ⟨y, hyS⟩ := by
          by_cases hyeq : y = x₀
          · have h : (⟨x₀, hx₀S⟩ : ↥((S : Set α)ᶜ)) = ⟨y, hyS⟩ := Subtype.ext hyeq.symm
            exact h ▸ SimpleGraph.Reachable.refl _
          · exact SimpleGraph.Adj.reachable (hS.clique hx₀K hyK (Ne.symm hyeq))
        exact hxy.trans (SimpleGraph.Adj.reachable hvy.symm)
    exact (hreach a).symm.trans (hreach b)
  have hconn : G.Connected := by
    have h0 := hconn_of_cut ∅ (by simp; omega)
    rw [Finset.coe_empty, Set.compl_empty] at h0
    exact G.induceUnivIso.connected_iff.mp h0
  have hcard_ge : k + 1 ≤ Fintype.card α := by
    have := hS.card_add; omega
  exact ⟨hconn, card_le_vertexConnectivity_of_forall_connected (by omega) hconn_of_cut⟩

/-- **Split-Graph Universal Toughness (All `κ ≥ 1`)**:
In any connected split graph `G = (K, I)` satisfying WOWII #199, every subset `W ⊆ I` satisfies:
1. `|W| ≤ |N_K(W)| + 1`, and
2. `|W| ≤ |N_K(W)|` whenever `|N_K(W)| < |K|`. -/
theorem split_wow199_universal_toughness
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    {G : SimpleGraph α} {K I : Finset α} (hS : IsSplitGraph G K I)
    (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (W : Finset α) (hWI : W ⊆ I) :
    W.card ≤ (splitNbhdK G K W).card + 1 ∧
      ((splitNbhdK G K W).card < K.card → W.card ≤ (splitNbhdK G K W).card) := by
  classical
  set X := splitNbhdK G K W
  have hXsub : X ⊆ K := splitNbhdK_subset G K W
  have hW_notX : ∀ u ∈ W, u ∉ X := fun u hu hmem =>
    hS.not_mem_K_of_mem_I (hWI hu) (hXsub hmem)
  have hisol : ∀ u ∈ W, ∀ w, G.Adj u w → w ∈ X := by
    intro u hu w huw
    rcases hS.mem_K_or_I w with hwK | hwI
    · exact mem_splitNbhdK.mpr ⟨hwK, u, hu, huw⟩
    · exact (hS.indep (hWI hu) hwI huw.ne huw).elim
  have hcomp_ne : ∀ (u : α) (hu : u ∈ W) (w : α) (hw : w ∉ X), u ≠ w →
      (G.induce ((X : Set α)ᶜ)).connectedComponentMk ⟨u, hW_notX u hu⟩ ≠
        (G.induce ((X : Set α)ᶜ)).connectedComponentMk ⟨w, hw⟩ := by
    intro u hu w hw huw heq
    obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact heq
    cases p with
    | nil => exact huw rfl
    | @cons _ y _ hxy _ => exact y.2 (hisol u hu y.1 hxy)
  have htough := (universal_toughness G hconn hκ X).1
  have : Finite (G.induce ((X : Set α)ᶜ)).ConnectedComponent :=
    Finite.of_surjective (G.induce ((X : Set α)ᶜ)).connectedComponentMk Quot.exists_rep
  let : Fintype (G.induce ((X : Set α)ᶜ)).ConnectedComponent := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at htough
  constructor
  · let f : ↥W → (G.induce ((X : Set α)ᶜ)).ConnectedComponent :=
      fun u => (G.induce ((X : Set α)ᶜ)).connectedComponentMk ⟨u.1, hW_notX u.1 u.2⟩
    have hf : Function.Injective f := by
      intro a b hab
      by_contra hne
      exact hcomp_ne a.1 a.2 b.1 (hW_notX b.1 b.2) (fun h => hne (Subtype.ext h)) hab
    have hle := Fintype.card_le_of_injective f hf
    rw [Fintype.card_coe] at hle
    omega
  · intro hXlt
    obtain ⟨x', hx'K, hx'X⟩ := Finset.exists_mem_notMem_of_card_lt_card hXlt
    have hx'W : x' ∉ W := fun h => hS.not_mem_I_of_mem_K hx'K (hWI h)
    have hnotX' : ∀ u ∈ insert x' W, u ∉ X := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | huW
      · exact hx'X
      · exact hW_notX u huW
    let f : ↥(insert x' W) → (G.induce ((X : Set α)ᶜ)).ConnectedComponent :=
      fun u => (G.induce ((X : Set α)ᶜ)).connectedComponentMk ⟨u.1, hnotX' u.1 u.2⟩
    have hf : Function.Injective f := by
      intro a b hab
      by_contra hne
      have hab' : a.1 ≠ b.1 := fun h => hne (Subtype.ext h)
      rcases Finset.mem_insert.mp a.2 with ha | haW
      · rcases Finset.mem_insert.mp b.2 with hb | hbW
        · exact hab' (ha.trans hb.symm)
        · exact hcomp_ne b.1 hbW a.1 (hnotX' a.1 a.2) hab'.symm hab.symm
      · exact hcomp_ne a.1 haW b.1 (hnotX' b.1 b.2) hab' hab
    have hle := Fintype.card_le_of_injective f hf
    rw [Fintype.card_coe, Finset.card_insert_of_notMem hx'W] at hle
    omega

/-- Plotkin bound restricted to ANY subset `W ⊆ I` and its neighborhood `X = N_K(W)`:
`2 * |W| ≤ |N_K(W)| + 2 * k + 1`. -/
lemma split_plotkin_subset
    {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {K I : Finset α} (hS : IsSplitGraph G K I)
    {k : ℕ} (hk1 : 1 ≤ k) (htree : largestInducedTreeSize G ≤ k + 2)
    (hdeg : open scoped Classical in ∀ u ∈ I, k ≤ (K.filter (G.Adj u)).card)
    (W : Finset α) (hWI : W ⊆ I) :
    2 * W.card ≤ (splitNbhdK G K W).card + 2 * k + 1 := by
  classical
  set X := splitNbhdK G K W
  have hXsub : X ⊆ K := splitNbhdK_subset G K W
  let S : Set α := ((X ∪ W : Finset α) : Set α)
  obtain ⟨hSsub, hKcard, hIcard⟩ := isSplitGraph_induce_union hS hXsub hWI
  let Ksub : Finset ↥S := Finset.univ.filter (fun v => v.1 ∈ X)
  let Isub : Finset ↥S := Finset.univ.filter (fun v => v.1 ∈ W)
  have htree_sub : largestInducedTreeSize (G.induce S) ≤ k + 2 :=
    (largestInducedTreeSize_induce_le G S).trans htree
  have hdeg_sub : ∀ u ∈ Isub, k ≤ (Ksub.filter ((G.induce S).Adj u)).card := by
    intro u hu
    have huW : u.1 ∈ W := (Finset.mem_filter.mp hu).2
    have hcard_eq : (Ksub.filter ((G.induce S).Adj u)).card = (K.filter (G.Adj u.1)).card := by
      refine Finset.card_bij (fun x _ => x.1)
        (fun x hx => Finset.mem_filter.mpr
          ⟨hXsub (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2, (Finset.mem_filter.mp hx).2⟩)
        (fun a _ b _ hab => Subtype.ext hab)
        (fun y hy => ?_)
      have hyK : y ∈ K := (Finset.mem_filter.mp hy).1
      have huy : G.Adj u.1 y := (Finset.mem_filter.mp hy).2
      have hyX : y ∈ X := mem_splitNbhdK.mpr ⟨hyK, u.1, huW, huy⟩
      exact ⟨⟨y, Finset.mem_coe.mpr (Finset.mem_union_left W hyX)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyX⟩, huy⟩, rfl⟩
    rw [hcard_eq]
    exact hdeg u.1 (hWI huW)
  have hplot := (split_plotkin_bound hSsub hk1 htree_sub hdeg_sub).1
  change 2 * Isub.card ≤ 2 * k + Ksub.card + 1 at hplot
  change Ksub.card = X.card at hKcard
  change Isub.card = W.card at hIcard
  omega

/-! ### Section 2: Universal Flow / Obstacle-A Elimination (All `κ ≥ 1`) -/

/-- **Universal Flow / Obstacle-A Elimination Theorem (All `κ ≥ 1`)**:
In ANY connected split graph `G = (K, I)` satisfying WOWII #199, for EVERY subset `W ⊆ I`,
letting `K₁(W) = {x ∈ K : |N_W(x)| = 1}` and `K₂(W) = {x ∈ K : |N_W(x)| ≥ 2}`:
`2 * |W| ≤ |K₁(W)| + 2 * |K₂(W)| + 2`.
Consequently, `G⁺ = joinK1 G` ALWAYS satisfies the exact `(2, ≤ 2)`-factor flow condition
`2 * |W| ≤ |K₁⁺(W)| + 2 * |K₂⁺(W)|` across ALL `κ ≥ 1`. -/
theorem split_wow199_flow_condition
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    {G : SimpleGraph α} {K I : Finset α} (hS : IsSplitGraph G K I)
    (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (W : Finset α) (hWI : W ⊆ I) :
    open scoped Classical in
    let K1 := K.filter (fun x => (W.filter (G.Adj x)).card = 1)
    let K2 := K.filter (fun x => 2 ≤ (W.filter (G.Adj x)).card)
    2 * W.card ≤ K1.card + 2 * K2.card + 2 := by
  classical
  intro K1 K2
  set k := vertexConnectivity G
  have hk1 : 1 ≤ k := one_le_vertexConnectivity_of_connected hconn
  have htree : largestInducedTreeSize G ≤ k + 2 := by omega
  by_cases hW1 : W.card ≤ 1
  · omega
  have hI2 : 2 ≤ I.card := le_trans (by omega : 2 ≤ W.card) (Finset.card_le_card hWI)
  have hdegI : ∀ u ∈ I, k ≤ (K.filter (G.Adj u)).card :=
    fun u hu => split_vertexConnectivity_le_deg hS hI2 hu
  have hdegK : ∀ x ∈ K, (I.filter (G.Adj x)).card ≤ k + 1 :=
    fun x hx => split_star_bound hS htree hx
  have hdisj12 : Disjoint K1 K2 := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2
    omega
  have hunion12 : K1 ∪ K2 = splitNbhdK G K W := by
    ext x
    simp only [Finset.mem_union, K1, K2, Finset.mem_filter, mem_splitNbhdK]
    constructor
    · rintro (⟨hxK, h1⟩ | ⟨hxK, h2⟩)
      · obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (W.filter (G.Adj x)).card)
        exact ⟨hxK, u, (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2.symm⟩
      · obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (W.filter (G.Adj x)).card)
        exact ⟨hxK, u, (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2.symm⟩
    · rintro ⟨hxK, u, hu, hux⟩
      have hpos : 1 ≤ (W.filter (G.Adj x)).card :=
        Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hux.symm⟩⟩
      by_cases h1 : (W.filter (G.Adj x)).card = 1
      · exact Or.inl ⟨hxK, h1⟩
      · exact Or.inr ⟨hxK, by omega⟩
  have hXcard : (splitNbhdK G K W).card = K1.card + K2.card := by
    rw [← hunion12, Finset.card_union_of_disjoint hdisj12]
  have htoughW := (split_wow199_universal_toughness hS hconn hκ W hWI).1
  by_cases hK10 : K1.card = 0
  · omega
  -- Case `K1.card ≥ 1`: prove `W.card ≤ K1.card + K2.card` via deleting `K2` in Universal Toughness!
  have hW_le_X : W.card ≤ K1.card + K2.card := by
    by_cases hXlt : (splitNbhdK G K W).card < K.card
    · have := (split_wow199_universal_toughness hS hconn hκ W hWI).2 hXlt
      omega
    · let W_hit := W.filter (fun u => ∃ x ∈ K1, G.Adj u x)
      let W_isol := W \ W_hit
      have hhit_le : W_hit.card ≤ K1.card := by
        have hsum : ∑ u ∈ W_hit, 1 ≤ ∑ x ∈ K1, (W.filter (G.Adj x)).card := by
          have h1 : ∑ u ∈ W_hit, 1 ≤ ∑ u ∈ W_hit, (K1.filter (G.Adj u)).card := by
            refine Finset.sum_le_sum (fun u hu => ?_)
            obtain ⟨x, hx, hux⟩ := (Finset.mem_filter.mp hu).2
            exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hux⟩⟩
          have h2 : ∑ u ∈ W_hit, (K1.filter (G.Adj u)).card ≤ ∑ u ∈ W, (K1.filter (G.Adj u)).card :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ W)
          have h3 : ∑ u ∈ W, (K1.filter (G.Adj u)).card = ∑ x ∈ K1, (W.filter (G.Adj x)).card :=
            (split_sum_deg_eq G K1 W).symm
          omega
        have hK1sum : ∑ x ∈ K1, (W.filter (G.Adj x)).card = K1.card := by
          calc ∑ x ∈ K1, (W.filter (G.Adj x)).card
              = ∑ _x ∈ K1, 1 := Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.mp hx).2)
            _ = K1.card := by simp
        simpa [hK1sum] using hsum
      obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp (by omega : 0 < K1.card)
      have hx₁K : x₁ ∈ K := (Finset.mem_filter.mp hx₁).1
      have hx₁K2 : x₁ ∉ K2 := Finset.disjoint_left.mp hdisj12 hx₁
      have hx₁W : x₁ ∉ W_isol := fun h =>
        hS.not_mem_I_of_mem_K hx₁K (hWI (Finset.mem_sdiff.mp h).1)
      have hW_isol_notK2 : ∀ u ∈ W_isol, u ∉ K2 := fun u hu h2 =>
        hS.not_mem_K_of_mem_I (hWI (Finset.mem_sdiff.mp hu).1) (Finset.mem_filter.mp h2).1
      have hisol_K2 : ∀ u ∈ W_isol, ∀ w, G.Adj u w → w ∈ K2 := by
        intro u hu w huw
        have huW : u ∈ W := (Finset.mem_sdiff.mp hu).1
        have hu_nh : u ∉ W_hit := (Finset.mem_sdiff.mp hu).2
        rcases hS.mem_K_or_I w with hwK | hwI
        · have hwX : w ∈ K1 ∪ K2 := by
            rw [hunion12]; exact mem_splitNbhdK.mpr ⟨hwK, u, huW, huw⟩
          rcases Finset.mem_union.mp hwX with hw1 | hw2
          · exact (hu_nh (Finset.mem_filter.mpr ⟨huW, w, hw1, huw⟩)).elim
          · exact hw2
        · exact (hS.indep (hWI huW) hwI huw.ne huw).elim
      have hnotK2 : ∀ u ∈ insert x₁ W_isol, u ∉ K2 := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | huW
        · exact hx₁K2
        · exact hW_isol_notK2 u huW
      have hcomp_ne : ∀ (u : α) (hu : u ∈ W_isol) (w : α) (hw : w ∉ K2), u ≠ w →
          (G.induce ((K2 : Set α)ᶜ)).connectedComponentMk ⟨u, hW_isol_notK2 u hu⟩ ≠
            (G.induce ((K2 : Set α)ᶜ)).connectedComponentMk ⟨w, hw⟩ := by
        intro u hu w hw huw heq
        obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact heq
        cases p with
        | nil => exact huw rfl
        | @cons _ y _ hxy _ => exact y.2 (hisol_K2 u hu y.1 hxy)
      have htoughK2 := (universal_toughness G hconn hκ K2).1
      have : Finite (G.induce ((K2 : Set α)ᶜ)).ConnectedComponent :=
        Finite.of_surjective (G.induce ((K2 : Set α)ᶜ)).connectedComponentMk Quot.exists_rep
      let : Fintype (G.induce ((K2 : Set α)ᶜ)).ConnectedComponent := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card] at htoughK2
      let f : ↥(insert x₁ W_isol) → (G.induce ((K2 : Set α)ᶜ)).ConnectedComponent :=
        fun u => (G.induce ((K2 : Set α)ᶜ)).connectedComponentMk ⟨u.1, hnotK2 u.1 u.2⟩
      have hf : Function.Injective f := by
        intro a b hab
        by_contra hne
        have hab' : a.1 ≠ b.1 := fun h => hne (Subtype.ext h)
        rcases Finset.mem_insert.mp a.2 with ha | haW
        · rcases Finset.mem_insert.mp b.2 with hb | hbW
          · exact hab' (ha.trans hb.symm)
          · exact hcomp_ne b.1 hbW a.1 (hnotK2 a.1 a.2) hab'.symm hab.symm
        · exact hcomp_ne a.1 haW b.1 (hnotK2 b.1 b.2) hab' hab
      have hle := Fintype.card_le_of_injective f hf
      rw [Fintype.card_coe, Finset.card_insert_of_notMem hx₁W] at hle
      have hsdiff_card : W_isol.card = W.card - W_hit.card :=
        Finset.card_sdiff_of_subset (Finset.filter_subset _ W)
      have hhit_leW : W_hit.card ≤ W.card := Finset.card_le_card (Finset.filter_subset _ W)
      omega
  have hplot := split_plotkin_subset hS hk1 htree hdegI W hWI
  by_cases hk2 : k = 1
  · by_contra hcontra
    push Not at hcontra
    have hK2_le : K2.card = 0 := by omega
    obtain ⟨u₁, hu₁, u₂, hu₂, hu12⟩ := Finset.one_lt_card.mp (by omega : 1 < W.card)
    obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp (by have := hdegI u₁ (hWI hu₁); omega : 0 < (K.filter (G.Adj u₁)).card)
    obtain ⟨x₂, hx₂⟩ := Finset.card_pos.mp (by have := hdegI u₂ (hWI hu₂); omega : 0 < (K.filter (G.Adj u₂)).card)
    have hx1K : x₁ ∈ K := (Finset.mem_filter.mp hx₁).1
    have hx2K : x₂ ∈ K := (Finset.mem_filter.mp hx₂).1
    have hu1x1 : G.Adj u₁ x₁ := (Finset.mem_filter.mp hx₁).2
    have hu2x2 : G.Adj u₂ x₂ := (Finset.mem_filter.mp hx₂).2
    have hx1_K1 : x₁ ∈ K1 := by
      have hm : x₁ ∈ K1 ∪ K2 := hunion12.symm ▸ mem_splitNbhdK.mpr ⟨hx1K, u₁, hu₁, hu1x1⟩
      exact (Finset.mem_union.mp hm).resolve_right (fun h2 => absurd (Finset.card_pos.mpr ⟨x₁, h2⟩) (by omega))
    have hx2_K1 : x₂ ∈ K1 := by
      have hm : x₂ ∈ K1 ∪ K2 := hunion12.symm ▸ mem_splitNbhdK.mpr ⟨hx2K, u₂, hu₂, hu2x2⟩
      exact (Finset.mem_union.mp hm).resolve_right (fun h2 => absurd (Finset.card_pos.mpr ⟨x₂, h2⟩) (by omega))
    have hx1_eq : W.filter (G.Adj x₁) = {u₁} := by
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hx1_K1).2
      have hmem1 : u₁ ∈ W.filter (G.Adj x₁) := Finset.mem_filter.mpr ⟨hu₁, hu1x1.symm⟩
      rw [hz] at hmem1 ⊢; rw [Finset.mem_singleton.mp hmem1]
    have hx2_eq : W.filter (G.Adj x₂) = {u₂} := by
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hx2_K1).2
      have hmem2 : u₂ ∈ W.filter (G.Adj x₂) := Finset.mem_filter.mpr ⟨hu₂, hu2x2.symm⟩
      rw [hz] at hmem2 ⊢; rw [Finset.mem_singleton.mp hmem2]
    have hx12 : x₁ ≠ x₂ := by
      intro heq; subst heq
      exact hu12 (Finset.mem_singleton.mp (hx2_eq ▸ hx1_eq.symm ▸ Finset.mem_singleton_self u₁))
    have hn12 : ¬G.Adj x₁ u₂ := fun h =>
      hu12.symm (Finset.mem_singleton.mp (hx1_eq ▸ Finset.mem_filter.mpr ⟨hu₂, h⟩))
    have hn21 : ¬G.Adj x₂ u₁ := fun h =>
      hu12 (Finset.mem_singleton.mp (hx2_eq ▸ Finset.mem_filter.mpr ⟨hu₁, h⟩))
    have hsd := split_symmDiff_bound hS htree hx1K hx2K hx12
    have h1 : 1 ≤ ((I.filter (G.Adj x₁)) \ (I.filter (G.Adj x₂))).card :=
      Finset.card_pos.mpr ⟨u₁, Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨hWI hu₁, hu1x1.symm⟩, fun h => hn21 (Finset.mem_filter.mp h).2⟩⟩
    have h2 : 1 ≤ ((I.filter (G.Adj x₂)) \ (I.filter (G.Adj x₁))).card :=
      Finset.card_pos.mpr ⟨u₂, Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨hWI hu₂, hu2x2.symm⟩, fun h => hn12 (Finset.mem_filter.mp h).2⟩⟩
    omega
  have hk_ge2 : 2 ≤ k := by omega
  have hedges : W.card * k ≤ K1.card + (k + 1) * K2.card := by
    have h1 : W.card * k ≤ ∑ u ∈ W, (K.filter (G.Adj u)).card := by
      calc W.card * k = ∑ _u ∈ W, k := by simp
        _ ≤ ∑ u ∈ W, (K.filter (G.Adj u)).card := Finset.sum_le_sum (fun u hu => hdegI u (hWI hu))
    have h2 : ∑ u ∈ W, (K.filter (G.Adj u)).card = ∑ x ∈ K, (W.filter (G.Adj x)).card :=
      (split_sum_deg_eq G K W).symm
    have h3 : ∑ x ∈ K, (W.filter (G.Adj x)).card =
        ∑ x ∈ splitNbhdK G K W, (W.filter (G.Adj x)).card := by
      symm
      refine Finset.sum_subset (splitNbhdK_subset G K W) (fun x hxK hxX => ?_)
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u hu hxu
      exact hxX (mem_splitNbhdK.mpr ⟨hxK, u, hu, hxu.symm⟩)
    have h4 : ∑ x ∈ splitNbhdK G K W, (W.filter (G.Adj x)).card =
        ∑ x ∈ K1, (W.filter (G.Adj x)).card + ∑ x ∈ K2, (W.filter (G.Adj x)).card := by
      rw [← hunion12, Finset.sum_union hdisj12]
    have hK1s : ∑ x ∈ K1, (W.filter (G.Adj x)).card = K1.card := by
      calc ∑ x ∈ K1, (W.filter (G.Adj x)).card
          = ∑ _x ∈ K1, 1 := Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.mp hx).2)
        _ = K1.card := by simp
    have hK2s : ∑ x ∈ K2, (W.filter (G.Adj x)).card ≤ (k + 1) * K2.card := by
      calc ∑ x ∈ K2, (W.filter (G.Adj x)).card
          ≤ ∑ _x ∈ K2, (k + 1) := Finset.sum_le_sum (fun x hx =>
            le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hWI))
              (hdegK x (Finset.mem_filter.mp hx).1))
        _ = (k + 1) * K2.card := by simp [Nat.mul_comm]
    omega
  by_contra hcontra
  push Not at hcontra
  set w := W.card
  set s1 := K1.card
  set s2 := K2.card
  have hs2_le_w : s2 + 3 ≤ w := by omega
  have hs2_le_k : s2 + 2 ≤ 2 * k := by omega
  have hlin : (k - 2) * w + 3 ≤ (k - 1) * s2 := by
    have h1 : w * k + 2 * s2 + 3 ≤ 2 * w + (k + 1) * s2 := by omega
    have h2 : (k - 2) * w + 2 * w = w * k := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hk_ge2, Nat.mul_comm]
    have h3 : (k - 1) * s2 + 2 * s2 = (k + 1) * s2 := by
      rw [← Nat.add_mul, show k - 1 + 2 = k + 1 by omega]
    omega
  have hw_ge_3k : 3 * k ≤ w := by
    have h1 : (k - 1) * s2 ≤ (k - 1) * (w - 3) := Nat.mul_le_mul_left _ (by omega)
    have h2 : (k - 1) * (w - 3) + (k - 1) * 3 = (k - 1) * w := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    have h3 : (k - 2) * w + w = (k - 1) * w := by
      have h3' : (k - 2) * w + 1 * w = (k - 1) * w := by
        rw [← Nat.add_mul, show k - 2 + 1 = k - 1 by omega]
      simpa only [Nat.one_mul] using h3'
    omega
  have hlo : (k - 2) * (3 * k) + 3 ≤ (k - 2) * w + 3 :=
    Nat.add_le_add_right (Nat.mul_le_mul_left _ hw_ge_3k) 3
  have hhi : (k - 1) * s2 ≤ (k - 1) * (2 * k - 2) := Nat.mul_le_mul_left _ (by omega)
  have hbad : (k - 2) * (3 * k) + 3 ≤ (k - 1) * (2 * k - 2) := le_trans (le_trans hlo hlin) hhi
  set m := k - 2
  have hk_eq : k = m + 2 := by omega
  have hkm1 : k - 1 = m + 1 := by omega
  have h2km2 : 2 * k - 2 = 2 * m + 2 := by omega
  rw [hkm1, h2km2, hk_eq] at hbad
  have hL : m * (3 * (m + 2)) + 3 = 3 * (m * m) + 6 * m + 3 := by
    rw [Nat.mul_add 3 m 2, Nat.mul_add m (3 * m) (3 * 2), Nat.mul_left_comm m 3 m,
      Nat.mul_comm m (3 * 2)]
  have hR : (m + 1) * (2 * m + 2) = 2 * (m * m) + 4 * m + 2 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_left_comm m 2 m, Nat.mul_comm m 2]; omega
  omega

/-- **Strong Obstacle-A Elimination Theorem (`k ≥ 3`, `|I| ≤ |K|`)**:
For every connected split graph `G = (K, I)` with `κ(G) ≥ 3`, `tree(G) - 2 ≤ κ(G)`, and
`|I| ≤ |K|`, every subset `W ⊆ I` with `|W| ≥ 2` satisfies:
`2 * |W| ≤ |K₁(W)| + 2 * |K₂(W)| + 1`. -/
theorem split_wow199_strong_flow_condition
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    {G : SimpleGraph α} {K I : Finset α} (hS : IsSplitGraph G K I)
    (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hk3 : 3 ≤ vertexConnectivity G)
    (hIK : I.card ≤ K.card)
    (W : Finset α) (hWI : W ⊆ I) (hW2 : 2 ≤ W.card) :
    open scoped Classical in
    let K1 := K.filter (fun x => (W.filter (G.Adj x)).card = 1)
    let K2 := K.filter (fun x => 2 ≤ (W.filter (G.Adj x)).card)
    2 * W.card ≤ K1.card + 2 * K2.card + 1 := by
  classical
  intro K1 K2
  set k := vertexConnectivity G
  have hk1 : 1 ≤ k := by omega
  have htree : largestInducedTreeSize G ≤ k + 2 := by omega
  have hI2 : 2 ≤ I.card := le_trans hW2 (Finset.card_le_card hWI)
  have hdegI : ∀ u ∈ I, k ≤ (K.filter (G.Adj u)).card :=
    fun u hu => split_vertexConnectivity_le_deg hS hI2 hu
  have hdegK : ∀ x ∈ K, (I.filter (G.Adj x)).card ≤ k + 1 :=
    fun x hx => split_star_bound hS htree hx
  have hdisj12 : Disjoint K1 K2 := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2
    omega
  have hunion12 : K1 ∪ K2 = splitNbhdK G K W := by
    ext x
    simp only [Finset.mem_union, K1, K2, Finset.mem_filter, mem_splitNbhdK]
    constructor
    · rintro (⟨hxK, h1⟩ | ⟨hxK, h2⟩)
      · obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (W.filter (G.Adj x)).card)
        exact ⟨hxK, u, (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2.symm⟩
      · obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (W.filter (G.Adj x)).card)
        exact ⟨hxK, u, (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2.symm⟩
    · rintro ⟨hxK, u, hu, hux⟩
      have hpos : 1 ≤ (W.filter (G.Adj x)).card :=
        Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hux.symm⟩⟩
      by_cases h1 : (W.filter (G.Adj x)).card = 1
      · exact Or.inl ⟨hxK, h1⟩
      · exact Or.inr ⟨hxK, by omega⟩
  have hXcard : (splitNbhdK G K W).card = K1.card + K2.card := by
    rw [← hunion12, Finset.card_union_of_disjoint hdisj12]
  have hbase := split_wow199_flow_condition hS hconn hκ W hWI
  change 2 * W.card ≤ K1.card + 2 * K2.card + 2 at hbase
  by_contra hcontra
  push Not at hcontra
  set w := W.card
  set s1 := K1.card
  set s2 := K2.card
  have heq : s1 + 2 * s2 + 2 = 2 * w := by omega
  have hs1_pos : 1 ≤ s1 := by
    by_contra h0
    have hs10 : s1 = 0 := by omega
    have hXlt : (splitNbhdK G K W).card < K.card := by
      have : w ≤ I.card := Finset.card_le_card hWI
      omega
    have := (split_wow199_universal_toughness hS hconn hκ W hWI).2 hXlt
    omega
  have hw_le_X : w ≤ s1 + s2 := by
    by_cases hXlt : (splitNbhdK G K W).card < K.card
    · have := (split_wow199_universal_toughness hS hconn hκ W hWI).2 hXlt
      omega
    · have : w ≤ I.card := Finset.card_le_card hWI
      omega
  have hs2_le_w : s2 + 2 ≤ w := by omega
  have hplot := split_plotkin_subset hS hk1 htree hdegI W hWI
  have hs2_le_k : s2 + 1 ≤ 2 * k := by omega
  have hsum_eq : ∑ u ∈ W, (K.filter (G.Adj u)).card =
      s1 + ∑ x ∈ K2, (W.filter (G.Adj x)).card := by
    have h1 : ∑ u ∈ W, (K.filter (G.Adj u)).card = ∑ x ∈ K, (W.filter (G.Adj x)).card :=
      (split_sum_deg_eq G K W).symm
    have h2 : ∑ x ∈ K, (W.filter (G.Adj x)).card =
        ∑ x ∈ splitNbhdK G K W, (W.filter (G.Adj x)).card := by
      symm
      refine Finset.sum_subset (splitNbhdK_subset G K W) (fun x hxK hxX => ?_)
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro u hu hxu
      exact hxX (mem_splitNbhdK.mpr ⟨hxK, u, hu, hxu.symm⟩)
    have h3 : ∑ x ∈ splitNbhdK G K W, (W.filter (G.Adj x)).card =
        ∑ x ∈ K1, (W.filter (G.Adj x)).card + ∑ x ∈ K2, (W.filter (G.Adj x)).card := by
      rw [← hunion12, Finset.sum_union hdisj12]
    have hK1s : ∑ x ∈ K1, (W.filter (G.Adj x)).card = s1 := by
      calc ∑ x ∈ K1, (W.filter (G.Adj x)).card
          = ∑ _x ∈ K1, 1 := Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.mp hx).2)
        _ = s1 := by simp [s1]
    omega
  have hK2s_ub : ∑ x ∈ K2, (W.filter (G.Adj x)).card ≤ (k + 1) * s2 := by
    calc ∑ x ∈ K2, (W.filter (G.Adj x)).card
        ≤ ∑ _x ∈ K2, (k + 1) := Finset.sum_le_sum (fun x hx =>
          le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hWI))
            (hdegK x (Finset.mem_filter.mp hx).1))
      _ = (k + 1) * s2 := by simp [s2, Nat.mul_comm]
  have hWs_lb : w * k ≤ ∑ u ∈ W, (K.filter (G.Adj u)).card := by
    calc w * k = ∑ _u ∈ W, k := by simp [w]
      _ ≤ ∑ u ∈ W, (K.filter (G.Adj u)).card := Finset.sum_le_sum (fun u hu => hdegI u (hWI hu))
  have hedges : w * k ≤ s1 + (k + 1) * s2 := by omega
  have hlin : (k - 2) * w + 2 ≤ (k - 1) * s2 := by
    have h1 : w * k + 2 * s2 + 2 ≤ 2 * w + (k + 1) * s2 := by omega
    have h2 : (k - 2) * w + 2 * w = w * k := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega), Nat.mul_comm]
    have h3 : (k - 1) * s2 + 2 * s2 = (k + 1) * s2 := by
      rw [← Nat.add_mul, show k - 1 + 2 = k + 1 by omega]
    omega
  have hw_ge_2k : 2 * k ≤ w := by
    have h1 : (k - 1) * s2 ≤ (k - 1) * (w - 2) := Nat.mul_le_mul_left _ (by omega)
    have h2 : (k - 1) * (w - 2) + (k - 1) * 2 = (k - 1) * w := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    have h3 : (k - 2) * w + w = (k - 1) * w := by
      have h3' : (k - 2) * w + 1 * w = (k - 1) * w := by
        rw [← Nat.add_mul, show k - 2 + 1 = k - 1 by omega]
      simpa only [Nat.one_mul] using h3'
    omega
  set slack := s1 + (k + 1) * s2 - w * k
  have hslack_le : 2 * slack + k ≤ s2 := by
    have hs2_ge : 2 * k - 2 ≤ s2 := by
      have h1 : (k - 2) * (2 * k) + 2 ≤ (k - 1) * s2 :=
        le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hw_ge_2k) 2) hlin
      set m := k - 3
      have hkeq : k = m + 3 := by omega
      have hkm1 : k - 1 = m + 2 := by omega
      have hkm2 : k - 2 = m + 1 := by omega
      rw [hkm1, hkm2, hkeq] at h1
      by_contra hlt
      have hle : (m + 2) * s2 ≤ (m + 2) * (2 * m + 3) := Nat.mul_le_mul_left _ (by omega)
      have hL : (m + 1) * (2 * (m + 3)) + 2 = 2 * (m * m) + 8 * m + 8 := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_add 2 m 3, Nat.mul_add m (2 * m) (2 * 3),
          Nat.mul_left_comm m 2 m, Nat.mul_comm m (2 * 3)]; omega
      have hR : (m + 2) * (2 * m + 3) = 2 * (m * m) + 7 * m + 6 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_left_comm m 2 m, Nat.mul_comm m 3]; omega
      omega
    have hcase : s2 = 2 * k - 2 ∨ s2 = 2 * k - 1 := by omega
    rcases hcase with hs2eq | hs2eq
    · have hslack0 : slack = 0 := by
        have h1 : (k - 1) * s2 = (k - 2) * (2 * k) + 2 := by
          set m := k - 3
          have hk' : k = m + 3 := by omega
          have hkm1 : k - 1 = m + 2 := by omega
          have hkm2 : k - 2 = m + 1 := by omega
          have hs2' : s2 = 2 * m + 4 := by omega
          rw [hkm1, hkm2, hs2', hk']
          have hL : (m + 2) * (2 * m + 4) = 2 * (m * m) + 8 * m + 8 := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_left_comm m 2 m, Nat.mul_comm m 4]; omega
          have hR : (m + 1) * (2 * (m + 3)) + 2 = 2 * (m * m) + 8 * m + 8 := by
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_add 2 m 3, Nat.mul_add m (2 * m) (2 * 3),
              Nat.mul_left_comm m 2 m, Nat.mul_comm m (2 * 3)]; omega
          omega
        have h2 : (k - 2) * (2 * k) ≤ (k - 2) * w := Nat.mul_le_mul_left _ hw_ge_2k
        have h3 : (k - 2) * w + 2 * w = w * k := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega), Nat.mul_comm]
        have h4 : (k - 1) * s2 + 2 * s2 = (k + 1) * s2 := by
          rw [← Nat.add_mul, show k - 1 + 2 = k + 1 by omega]
        omega
      omega
    · have hw_ge_2k1 : 2 * k + 1 ≤ w := by omega
      have hslack1 : slack ≤ 1 := by
        have h1 : (k - 1) * s2 = (k - 2) * (2 * k + 1) + 3 := by
          set m := k - 3
          have hk' : k = m + 3 := by omega
          have hkm1 : k - 1 = m + 2 := by omega
          have hkm2 : k - 2 = m + 1 := by omega
          have hs2' : s2 = 2 * m + 5 := by omega
          rw [hkm1, hkm2, hs2', hk']
          have hL : (m + 2) * (2 * m + 5) = 2 * (m * m) + 9 * m + 10 := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_left_comm m 2 m, Nat.mul_comm m 5]; omega
          have hR : (m + 1) * (2 * (m + 3) + 1) + 3 = 2 * (m * m) + 9 * m + 10 := by
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_add 2 m 3, Nat.mul_add m (2 * m + 2 * 3) 1,
              Nat.mul_add m (2 * m) (2 * 3), Nat.mul_left_comm m 2 m, Nat.mul_comm m (2 * 3),
              Nat.mul_one]; omega
          omega
        have h2 : (k - 2) * (2 * k + 1) ≤ (k - 2) * w := Nat.mul_le_mul_left _ hw_ge_2k1
        have h3 : (k - 2) * w + 2 * w = w * k := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega), Nat.mul_comm]
        have h4 : (k - 1) * s2 + 2 * s2 = (k + 1) * s2 := by
          rw [← Nat.add_mul, show k - 1 + 2 = k + 1 by omega]
        omega
      omega
  let K2full := K2.filter (fun y => (W.filter (G.Adj y)).card = k + 1)
  have hK2full_ge : s2 - slack ≤ K2full.card := by
    have hdef : ∑ x ∈ K2, ((k + 1) - (W.filter (G.Adj x)).card) ≤ slack := by
      have hadd : ∑ x ∈ K2, (W.filter (G.Adj x)).card +
          ∑ x ∈ K2, ((k + 1) - (W.filter (G.Adj x)).card) = (k + 1) * s2 := by
        rw [← Finset.sum_add_distrib]
        calc ∑ x ∈ K2, ((W.filter (G.Adj x)).card + ((k + 1) - (W.filter (G.Adj x)).card))
            = ∑ _x ∈ K2, (k + 1) := Finset.sum_congr rfl (fun x hx => by
              have hle : (W.filter (G.Adj x)).card ≤ k + 1 :=
                le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hWI))
                  (hdegK x (Finset.mem_filter.mp hx).1)
              omega)
          _ = (k + 1) * s2 := by simp [s2, Nat.mul_comm]
      omega
    have hlow : (K2 \ K2full).card ≤ ∑ x ∈ K2, ((k + 1) - (W.filter (G.Adj x)).card) := by
      calc (K2 \ K2full).card = ∑ _x ∈ K2 \ K2full, 1 := by simp
        _ ≤ ∑ x ∈ K2 \ K2full, ((k + 1) - (W.filter (G.Adj x)).card) := by
          refine Finset.sum_le_sum (fun x hx => ?_)
          have hx2 : x ∈ K2 := (Finset.mem_sdiff.mp hx).1
          have hnf : x ∉ K2full := (Finset.mem_sdiff.mp hx).2
          have hle : (W.filter (G.Adj x)).card ≤ k + 1 :=
            le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hWI))
              (hdegK x (Finset.mem_filter.mp hx2).1)
          have hne : (W.filter (G.Adj x)).card ≠ k + 1 := fun heq =>
            hnf (Finset.mem_filter.mpr ⟨hx2, heq⟩)
          omega
        _ ≤ ∑ x ∈ K2, ((k + 1) - (W.filter (G.Adj x)).card) :=
          Finset.sum_le_sum_of_subset Finset.sdiff_subset
    have hsdiff : (K2 \ K2full).card = s2 - K2full.card :=
      Finset.card_sdiff_of_subset (Finset.filter_subset _ K2)
    have hle2 : K2full.card ≤ s2 := Finset.card_le_card (Finset.filter_subset _ K2)
    omega
  obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp (by omega : 0 < s1)
  have hx1K : x₁ ∈ K := (Finset.mem_filter.mp hx₁).1
  have hx1_deg1 : (W.filter (G.Adj x₁)).card = 1 := (Finset.mem_filter.mp hx₁).2
  obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp (by omega : 0 < (W.filter (G.Adj x₁)).card)
  have hu1W : u₁ ∈ W := (Finset.mem_filter.mp hu₁).1
  have hx1u1 : G.Adj x₁ u₁ := (Finset.mem_filter.mp hu₁).2
  have hu1_adj_full : ∀ y ∈ K2full, G.Adj u₁ y := by
    intro y hy
    have hyK2 : y ∈ K2 := (Finset.mem_filter.mp hy).1
    have hyK : y ∈ K := (Finset.mem_filter.mp hyK2).1
    have hy_deg : (W.filter (G.Adj y)).card = k + 1 := (Finset.mem_filter.mp hy).2
    have hne : x₁ ≠ y := fun h => Finset.disjoint_left.mp hdisj12 hx₁ (h ▸ hyK2)
    by_contra hnu1y
    have hsd := split_symmDiff_bound hS htree hx1K hyK hne
    have hsub : W.filter (G.Adj y) ⊆ (I.filter (G.Adj y)) \ (I.filter (G.Adj x₁)) := by
      intro u hu
      have huW : u ∈ W := (Finset.mem_filter.mp hu).1
      have hyu : G.Adj y u := (Finset.mem_filter.mp hu).2
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hWI huW, hyu⟩, fun hx1u => ?_⟩
      have hu_in_x1 : u ∈ W.filter (G.Adj x₁) :=
        Finset.mem_filter.mpr ⟨huW, (Finset.mem_filter.mp hx1u).2⟩
      have heq_u : u = u₁ := by
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hx1_deg1
        exact (Finset.mem_singleton.mp (hz ▸ hu_in_x1)).trans
          (Finset.mem_singleton.mp (hz ▸ hu₁)).symm
      exact hnu1y (heq_u ▸ hyu.symm)
    have hcard_sub : k + 1 ≤ ((I.filter (G.Adj y)) \ (I.filter (G.Adj x₁))).card :=
      hy_deg ▸ Finset.card_le_card hsub
    omega
  have hcu1_ge : K2full.card + 1 ≤ (K.filter (G.Adj u₁)).card := by
    have hsub : insert x₁ K2full ⊆ K.filter (G.Adj u₁) := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hyf
      · exact Finset.mem_filter.mpr ⟨hx1K, hx1u1.symm⟩
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hyf).1).1,
          hu1_adj_full y hyf⟩
    have hx1_notf : x₁ ∉ K2full := fun h =>
      Finset.disjoint_left.mp hdisj12 hx₁ (Finset.mem_filter.mp h).1
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hx1_notf] at hle
    exact hle
  have hsum_u1 : (w - 1) * k + (K.filter (G.Adj u₁)).card ≤ ∑ u ∈ W, (K.filter (G.Adj u)).card := by
    rw [← Finset.add_sum_erase W _ hu1W]
    have hrest : (w - 1) * k ≤ ∑ u ∈ W.erase u₁, (K.filter (G.Adj u)).card := by
      calc (w - 1) * k = (W.erase u₁).card * k := by rw [Finset.card_erase_of_mem hu1W]
        _ = ∑ _u ∈ W.erase u₁, k := by simp
        _ ≤ ∑ u ∈ W.erase u₁, (K.filter (G.Adj u)).card :=
          Finset.sum_le_sum (fun u hu => hdegI u (hWI (Finset.mem_of_mem_erase hu)))
    omega
  have hwk_split : (w - 1) * k + k = w * k := by
    have h : (w - 1) * k + 1 * k = w * k := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    simpa only [Nat.one_mul] using h
  omega

/-! ### Section 3: Two-Line Cancellation Theorem and `3/2`-Plotkin Threshold (All `κ ≥ 1`) -/

/-- **Two-Line Cancellation Theorem (All `κ ≥ 1`)**:
For EVERY subset `Y ⊆ I` whose clique neighborhood `X := splitNbhdK G K Y` is strictly contained
in `K`, EVERY `y ∈ X` and EVERY `x' ∈ K \ X` satisfy:
`2 * |N_Y(y)| + |N_I(x')| ≤ 2 * k + 1`. -/
theorem split_wow199_twoLine_cancellation
    {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {K I : Finset α} (hS : IsSplitGraph G K I)
    {k : ℕ} (htree : largestInducedTreeSize G ≤ k + 2)
    {Y : Finset α} (hYI : Y ⊆ I)
    {y x' : α} (hyX : y ∈ splitNbhdK G K Y) (hx'K : x' ∈ K) (hx'X : x' ∉ splitNbhdK G K Y) :
    open scoped Classical in
    2 * (Y.filter (G.Adj y)).card + (I.filter (G.Adj x')).card ≤ 2 * k + 1 := by
  classical
  have hyK : y ∈ K := (mem_splitNbhdK.mp hyX).1
  have hyx' : y ≠ x' := fun h => hx'X (h ▸ hyX)
  have hstar_y : (I.filter (G.Adj y)).card ≤ k + 1 := split_star_bound hS htree hyK
  have hsd := split_symmDiff_bound hS htree hyK hx'K hyx'
  have hY_sub : Y.filter (G.Adj y) ⊆ (I.filter (G.Adj y)) \ (I.filter (G.Adj x')) := by
    intro u hu
    have huY : u ∈ Y := (Finset.mem_filter.mp hu).1
    have hyu : G.Adj y u := (Finset.mem_filter.mp hu).2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hYI huY, hyu⟩, fun hx'u => ?_⟩
    exact hx'X (mem_splitNbhdK.mpr ⟨hx'K, u, huY, (Finset.mem_filter.mp hx'u).2.symm⟩)
  have hpart_y : (Y.filter (G.Adj y)).card + ((I.filter (G.Adj y)) ∩ (I.filter (G.Adj x'))).card ≤
      (I.filter (G.Adj y)).card := by
    have hdisj : Disjoint (Y.filter (G.Adj y)) ((I.filter (G.Adj y)) ∩ (I.filter (G.Adj x'))) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      exact (Finset.mem_sdiff.mp (hY_sub hu1)).2 (Finset.mem_inter.mp hu2).2
    have hsub : Y.filter (G.Adj y) ∪ ((I.filter (G.Adj y)) ∩ (I.filter (G.Adj x'))) ⊆
        I.filter (G.Adj y) :=
      Finset.union_subset (Finset.filter_subset_filter _ hYI) Finset.inter_subset_left
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hsub
  have hpart_x' : (I.filter (G.Adj x')).card =
      ((I.filter (G.Adj x')) \ (I.filter (G.Adj y))).card +
      ((I.filter (G.Adj y)) ∩ (I.filter (G.Adj x'))).card := by
    rw [Finset.inter_comm, Finset.card_sdiff_add_card_inter]
  have hcard_Y : (Y.filter (G.Adj y)).card ≤ ((I.filter (G.Adj y)) \ (I.filter (G.Adj x'))).card :=
    Finset.card_le_card hY_sub
  omega

/-- **`3/2`-Plotkin Toughness Threshold (All `κ ≥ 1`)**:
Every subset `W ⊆ I` violating `3/2`-expansion (`2 * |N_K(W)| < 3 * |W|`) satisfies
`|W| ≤ 4 * k + 1` and `|N_K(W)| ≤ 6 * k + 1`. -/
theorem split_wow199_plotkin_three_halves_threshold
    {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {K I : Finset α} (hS : IsSplitGraph G K I)
    {k : ℕ} (hk1 : 1 ≤ k) (htree : largestInducedTreeSize G ≤ k + 2)
    (hdeg : open scoped Classical in ∀ u ∈ I, k ≤ (K.filter (G.Adj u)).card)
    (W : Finset α) (hWI : W ⊆ I)
    (hfail : 2 * (splitNbhdK G K W).card < 3 * W.card) :
    W.card ≤ 4 * k + 1 ∧ (splitNbhdK G K W).card ≤ 6 * k + 1 := by
  have hplot := split_plotkin_subset hS hk1 htree hdeg W hWI
  omega

/-! ### Section 4: List-Stitching Infrastructure, Small-Block Traceability, and 2-Hall Reduction -/

private lemma isChain_append_adj {α : Type*} {G : SimpleGraph α}
    {L₁ L₂ : List α} (h₁ : L₁.IsChain G.Adj) (h₂ : L₂.IsChain G.Adj)
    (hlink : ∀ (hne₁ : L₁ ≠ []) (hne₂ : L₂ ≠ []), G.Adj (L₁.getLast hne₁) (L₂.head hne₂)) :
    (L₁ ++ L₂).IsChain G.Adj := by
  induction L₁ with
  | nil => simpa using h₂
  | cons a t ih =>
    cases t with
    | nil =>
      cases L₂ with
      | nil => exact List.isChain_singleton a
      | cons b s =>
        exact List.isChain_cons_cons.mpr ⟨hlink (List.cons_ne_nil _ _) (List.cons_ne_nil _ _), h₂⟩
    | cons b t' =>
      rw [List.cons_append]
      have ⟨hab, hbt⟩ := List.isChain_cons_cons.mp h₁
      refine List.isChain_cons_cons.mpr ⟨hab, ih hbt ?_⟩
      intro _ hne₂
      simpa using hlink (List.cons_ne_nil _ _) hne₂

/-- Any complete split graph `G = (K, I)` (every `u ∈ I` adjacent to every `x ∈ K`) with
`|I| ≤ |K|` and `|K| ≥ 1` has a Hamiltonian path. -/
private lemma complete_split_hasHamiltonianPath {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {K I : Finset α} (hS : IsSplitGraph G K I)
    (hKpos : 1 ≤ K.card) (hIK : I.card ≤ K.card)
    (hfull : ∀ u ∈ I, ∀ x ∈ K, G.Adj u x) :
    HasHamiltonianPath G := by
  let KL := K.toList
  let IL := I.toList
  have hKL_nd : KL.Nodup := Finset.nodup_toList K
  have hIL_nd : IL.Nodup := Finset.nodup_toList I
  have hKL_len : KL.length = K.card := Finset.length_toList K
  have hIL_len : IL.length = I.card := Finset.length_toList I
  have hbuildK : ∀ (is ks : List α), is.length ≤ ks.length → ks ≠ [] →
      is.Nodup → ks.Nodup → (∀ u ∈ is, u ∈ I) → (∀ x ∈ ks, x ∈ K) →
      ∃ L : List α, ∃ hL : L ≠ [], L.Nodup ∧ L.IsChain G.Adj ∧ L.head hL ∈ K ∧
        (∀ v, v ∈ L ↔ v ∈ is ∨ v ∈ ks) := by
    intro is
    induction is with
    | nil =>
      intro ks _ hks_ne _ hks_nd _ hksK
      refine ⟨ks, hks_ne, hks_nd, ?_, hksK _ (List.head_mem hks_ne), fun v => by simp⟩
      refine List.isChain_iff_getElem.mpr (fun i hi => ?_)
      have hne : ks[i] ≠ ks[i + 1] := fun h => by
        have := (List.Nodup.getElem_inj_iff hks_nd).mp h; omega
      exact hS.clique (hksK _ (List.getElem_mem (by omega))) (hksK _ (List.getElem_mem hi)) hne
    | cons u us ih =>
      intro ks hlen hks_ne his_nd hks_nd hisI hksK
      cases ks with
      | nil => exact (hks_ne rfl).elim
      | cons x xs =>
        have huI : u ∈ I := hisI u List.mem_cons_self
        have hxK : x ∈ K := hksK x List.mem_cons_self
        have hux : G.Adj x u := (hfull u huI x hxK).symm
        cases xs with
        | nil =>
          have hus0 : us = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons, List.length_nil] at hlen; omega)
          subst hus0
          refine ⟨[x, u], List.cons_ne_nil _ _, by simp [hux.ne], by simp [hux], by simpa using hxK,
            fun v => by simp; tauto⟩
        | cons y ys =>
          obtain ⟨L, hLne, hLnd, hLch, hLheadK, hLmem⟩ := ih (y :: ys) (by simp at hlen ⊢; omega)
            (List.cons_ne_nil y ys) (List.nodup_cons.mp his_nd).2 (List.nodup_cons.mp hks_nd).2
            (fun a ha => hisI a (List.mem_cons_of_mem u ha))
            (fun a ha => hksK a (List.mem_cons_of_mem x ha))
          have hx_notL : x ∉ L := by
            intro hmem
            rcases (hLmem x).mp hmem with h1 | h2
            · exact hS.not_mem_I_of_mem_K hxK (hisI x (List.mem_cons_of_mem u h1))
            · exact (List.nodup_cons.mp hks_nd).1 h2
          have hu_notL : u ∉ L := by
            intro hmem
            rcases (hLmem u).mp hmem with h1 | h2
            · exact (List.nodup_cons.mp his_nd).1 h1
            · exact hS.not_mem_K_of_mem_I huI (hksK u (List.mem_cons_of_mem x h2))
          refine ⟨x :: u :: L, List.cons_ne_nil _ _, ?_, ?_, by simpa using hxK, fun v => ?_⟩
          · rw [List.nodup_cons, List.nodup_cons]
            exact ⟨fun h => by rcases List.mem_cons.mp h with h1 | h2; exact hux.ne h1; exact hx_notL h2,
              hu_notL, hLnd⟩
          · refine List.isChain_cons_cons.mpr ⟨hux, ?_⟩
            cases hLeq : L with
            | nil => exact (hLne hLeq).elim
            | cons z zs =>
              rw [List.isChain_cons_cons]
              have hzK : z ∈ K := by simpa [hLeq] using hLheadK
              exact ⟨hfull u huI z hzK, hLeq ▸ hLch⟩
          · simp only [List.mem_cons, hLmem]; tauto
  obtain ⟨L, hLne, hLnd, hLch, _, hLmem⟩ := hbuildK IL KL (by omega)
    (List.ne_nil_of_length_pos (by omega)) hIL_nd hKL_nd
    (fun u hu => Finset.mem_toList.mp hu) (fun x hx => Finset.mem_toList.mp hx)
  obtain ⟨x₀, _⟩ := Finset.card_pos.mp (by omega : 0 < K.card)
  have : Nonempty α := ⟨x₀⟩
  refine hasHamiltonianPath_of_chain L hLnd hLch (fun v => ?_)
  rw [hLmem]
  rcases hS.mem_K_or_I v with hvK | hvI
  · exact Or.inr (Finset.mem_toList.mpr hvK)
  · exact Or.inl (Finset.mem_toList.mpr hvI)

/-- Strong-induction alternating count for a `G.Adj`-chain with no consecutive `K₀`-pair and no
consecutive `W₀`-pair. -/
private lemma alternating_card_strong {α : Type*} [DecidableEq α]
    {G : SimpleGraph α} {K₀ W₀ : Finset α}
    (hdisj : Disjoint K₀ W₀) (hind : G.IsIndepSet (W₀ : Set α)) :
    ∀ n : ℕ, ∀ L : List α, L.length = n → (hL : L ≠ []) → L.IsChain G.Adj →
      (∀ x ∈ L, x ∈ K₀ ∨ x ∈ W₀) →
      (∀ (i : ℕ) (hi : i + 1 < L.length), ¬(L[i] ∈ K₀ ∧ L[i + 1] ∈ K₀)) →
      (L.head hL ∈ K₀ →
        (L.filter (fun x => decide (x ∈ W₀))).length ≤ (L.filter (fun x => decide (x ∈ K₀))).length) ∧
      (L.head hL ∈ W₀ → L.getLast hL ∈ W₀ →
        (L.filter (fun x => decide (x ∈ W₀))).length = (L.filter (fun x => decide (x ∈ K₀))).length + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro L hlen hne hch hmem hnoKK
    cases L with
    | nil => exact (hne rfl).elim
    | cons a t =>
      cases t with
      | nil =>
        simp only [List.head_cons, List.getLast_singleton, List.filter_cons, List.filter_nil,
          decide_eq_true_eq]
        constructor
        · intro haK
          have haNW : a ∉ W₀ := Finset.disjoint_left.mp hdisj haK
          simp [haK, haNW]
        · intro haW _
          have haNK : a ∉ K₀ := Finset.disjoint_right.mp hdisj haW
          simp [haW, haNK]
      | cons b s =>
        have hbt_ne : b :: s ≠ [] := List.cons_ne_nil b s
        have ⟨hab, hch_bt⟩ := List.isChain_cons_cons.mp hch
        have hnoKK0 : ¬(a ∈ K₀ ∧ b ∈ K₀) := hnoKK 0 (by simp)
        have hnoWW0 : ¬(a ∈ W₀ ∧ b ∈ W₀) := fun ⟨haW, hbW⟩ => hind haW hbW hab.ne hab
        constructor
        · intro haK
          have haK' : a ∈ K₀ := by simpa using haK
          have haNW : a ∉ W₀ := Finset.disjoint_left.mp hdisj haK'
          have hbW : b ∈ W₀ :=
            (hmem b (List.mem_cons_of_mem a List.mem_cons_self)).resolve_left
              (fun hbK => hnoKK0 ⟨haK', hbK⟩)
          have hbNK : b ∉ K₀ := Finset.disjoint_right.mp hdisj hbW
          cases s with
          | nil => simp [haK', haNW, hbW, hbNK]
          | cons c s' =>
            have hcs_ne : c :: s' ≠ [] := List.cons_ne_nil c s'
            have ⟨hbc, hch_cs⟩ := List.isChain_cons_cons.mp hch_bt
            have hcK : c ∈ K₀ :=
              (hmem c (List.mem_cons_of_mem a (List.mem_cons_of_mem b List.mem_cons_self))).resolve_right
                (fun hcW => hind hbW hcW hbc.ne hbc)
            have hcs_le := (ih (c :: s').length (by simp only [List.length_cons] at hlen ⊢; omega) (c :: s') rfl hcs_ne hch_cs
              (fun x hx => hmem x (List.mem_cons_of_mem a (List.mem_cons_of_mem b hx)))
              (fun i hi => hnoKK (i + 2) (by simpa using hi))).1 (by simpa using hcK)
            have hWstep : ((a :: b :: c :: s').filter (fun x => decide (x ∈ W₀))).length =
                ((c :: s').filter (fun x => decide (x ∈ W₀))).length + 1 := by
              rw [List.filter_cons, List.filter_cons]
              simp only [decide_eq_true_eq, haNW, hbW, ↓reduceIte, List.length_cons]
            have hKstep : ((a :: b :: c :: s').filter (fun x => decide (x ∈ K₀))).length =
                ((c :: s').filter (fun x => decide (x ∈ K₀))).length + 1 := by
              rw [List.filter_cons, List.filter_cons]
              simp only [decide_eq_true_eq, haK', hbNK, ↓reduceIte, List.length_cons]
            omega
        · intro haW hlastW
          have haW' : a ∈ W₀ := by simpa using haW
          have haNK : a ∉ K₀ := Finset.disjoint_right.mp hdisj haW'
          have hbK : b ∈ K₀ :=
            (hmem b (List.mem_cons_of_mem a List.mem_cons_self)).resolve_right
              (fun hbW => hnoWW0 ⟨haW', hbW⟩)
          have hbNW : b ∉ W₀ := Finset.disjoint_left.mp hdisj hbK
          cases s with
          | nil =>
            have : b ∈ W₀ := by simpa using hlastW
            exact (hbNW this).elim
          | cons c s' =>
            have hcs_ne : c :: s' ≠ [] := List.cons_ne_nil c s'
            have ⟨hbc, hch_cs⟩ := List.isChain_cons_cons.mp hch_bt
            have hnoKK1 : ¬(b ∈ K₀ ∧ c ∈ K₀) := hnoKK 1 (by simp)
            have hcW : c ∈ W₀ :=
              (hmem c (List.mem_cons_of_mem a (List.mem_cons_of_mem b List.mem_cons_self))).resolve_left
                (fun hcK => hnoKK1 ⟨hbK, hcK⟩)
            have hlast_cs : (c :: s').getLast hcs_ne ∈ W₀ := by
              simpa [List.getLast_cons hbt_ne, List.getLast_cons hcs_ne] using hlastW
            have hcs_eq := (ih (c :: s').length (by simp only [List.length_cons] at hlen ⊢; omega) (c :: s') rfl hcs_ne hch_cs
              (fun x hx => hmem x (List.mem_cons_of_mem a (List.mem_cons_of_mem b hx)))
              (fun i hi => hnoKK (i + 2) (by simpa using hi))).2 (by simpa using hcW) hlast_cs
            have hWstep : ((a :: b :: c :: s').filter (fun x => decide (x ∈ W₀))).length =
                ((c :: s').filter (fun x => decide (x ∈ W₀))).length + 1 := by
              rw [List.filter_cons, List.filter_cons]
              simp only [decide_eq_true_eq, haW', hbNW, ↓reduceIte, List.length_cons]
            have hKstep : ((a :: b :: c :: s').filter (fun x => decide (x ∈ K₀))).length =
                ((c :: s').filter (fun x => decide (x ∈ K₀))).length + 1 := by
              rw [List.filter_cons, List.filter_cons]
              simp only [decide_eq_true_eq, haNK, hbK, ↓reduceIte, List.length_cons]
            omega

/-- **2-Hall Stitching Lemma**:
Given a split graph `G = (K, I)` and a proper subset `W₀ ⊂ I` with `K₀ := splitNbhdK G K W₀`
satisfying 2-Hall on `(K \ K₀, I \ W₀)` and traceability (with `|W₀| ≤ |K₀|`) on `G[K₀ ∪ W₀]`,
`G` has a Hamiltonian path. -/
lemma split_stitch_of_twoHall
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    {G : SimpleGraph α} {K I W₀ : Finset α} (hS : IsSplitGraph G K I)
    (hW₀I : W₀ ⊆ I) (hW₀lt : W₀.card < I.card)
    (h2hall : open scoped Classical in ∀ U ⊆ I \ W₀,
      2 * U.card ≤ ((K \ splitNbhdK G K W₀).filter (fun x => ∃ u ∈ U, G.Adj u x)).card)
    (hG₀ : W₀.Nonempty →
      W₀.card ≤ (splitNbhdK G K W₀).card ∧
      HasHamiltonianPath (G.induce ((splitNbhdK G K W₀ ∪ W₀ : Finset α) : Set α))) :
    HasHamiltonianPath G := by
  classical
  set K₀ := splitNbhdK G K W₀
  set K₁ := K \ K₀
  set I₁ := I \ W₀
  have hK₀sub : K₀ ⊆ K := splitNbhdK_subset G K W₀
  have hI₁ne : I₁.Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset hW₀I]; omega
  let t : Bool × ↥I₁ → Finset α := fun p => K₁.filter (G.Adj p.2.1)
  have hHall : ∀ s : Finset (Bool × ↥I₁), s.card ≤ (s.biUnion t).card := by
    intro s
    let U : Finset α := s.image (fun p => p.2.1)
    have hUsub : U ⊆ I₁ := by
      intro u hu
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hu
      exact p.2.2
    have hs_le : s.card ≤ 2 * U.card := by
      let prodU : Finset (Bool × α) := (Finset.univ : Finset Bool) ×ˢ U
      have hinj : s.card ≤ prodU.card := by
        refine Finset.card_le_card_of_injOn (fun p => (p.1, p.2.1))
          (fun p hp => Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩)
          (fun a _ b _ hab => by
            cases a; cases b; simp only [Prod.mk.injEq] at hab
            exact Prod.ext hab.1 (Subtype.ext hab.2))
      have hpc : prodU.card = 2 * U.card := by simp [prodU, Finset.card_product]
      omega
    have hbi_eq : s.biUnion t = K₁.filter (fun x => ∃ u ∈ U, G.Adj u x) := by
      ext x
      simp only [Finset.mem_biUnion, t, Finset.mem_filter, U, Finset.mem_image]
      constructor
      · rintro ⟨p, hp, hxK1, hpx⟩
        exact ⟨hxK1, p.2.1, ⟨p, hp, rfl⟩, hpx⟩
      · rintro ⟨hxK1, u, ⟨p, hp, rfl⟩, hpx⟩
        exact ⟨p, hp, hxK1, hpx⟩
    rw [hbi_eq]
    exact le_trans hs_le (h2hall U hUsub)
  obtain ⟨f, hf_inj, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hHall
  let usedK : Finset α := Finset.univ.image f
  let leftK : List α := (K₁ \ usedK).toList
  let I₁list : List ↥I₁ := (Finset.univ : Finset ↥I₁).toList
  have hI₁list_ne : I₁list ≠ [] := by
    intro h0
    obtain ⟨u, hu⟩ := hI₁ne
    have : (⟨u, hu⟩ : ↥I₁) ∈ I₁list := Finset.mem_toList.mpr (Finset.mem_univ _)
    rw [h0] at this; exact List.not_mem_nil this
  have hI₁list_nd : I₁list.Nodup := Finset.nodup_toList _
  let buildTriples : List ↥I₁ → List α := fun L =>
    L.flatMap (fun u => [f (false, u), u.1, f (true, u)])
  have hbuild_props : ∀ L : List ↥I₁, L ≠ [] → L.Nodup →
      let T := buildTriples L
      (hT : T ≠ []) ×'
        (T.Nodup ∧ T.IsChain G.Adj ∧ T.head hT ∈ K₁ ∧ T.getLast hT ∈ K₁ ∧
          ∀ x, x ∈ T ↔ (∃ u ∈ L, x = u.1 ∨ x = f (false, u) ∨ x = f (true, u))) := by
    intro L
    induction L with
    | nil => intro hne; exact (hne rfl).elim
    | cons u rest ih =>
      intro _ hnd
      have hu_not_rest : u ∉ rest := (List.nodup_cons.mp hnd).1
      have hfx : f (false, u) ∈ K₁ ∧ G.Adj u.1 (f (false, u)) := Finset.mem_filter.mp (hf_mem (false, u))
      have hfy : f (true, u) ∈ K₁ ∧ G.Adj u.1 (f (true, u)) := Finset.mem_filter.mp (hf_mem (true, u))
      have hxy : f (false, u) ≠ f (true, u) := fun h => by
        have := hf_inj h; simp at this
      have hxu : f (false, u) ≠ u.1 := fun h =>
        hS.not_mem_I_of_mem_K (Finset.mem_sdiff.mp hfx.1).1 (h ▸ (Finset.mem_sdiff.mp u.2).1)
      have hyu : f (true, u) ≠ u.1 := fun h =>
        hS.not_mem_I_of_mem_K (Finset.mem_sdiff.mp hfy.1).1 (h ▸ (Finset.mem_sdiff.mp u.2).1)
      have h3nd : ([f (false, u), u.1, f (true, u)] : List α).Nodup := by
        simp [hxu, hxy, hyu.symm]
      have h3ch : ([f (false, u), u.1, f (true, u)] : List α).IsChain G.Adj := by
        simp [hfx.2.symm, hfy.2]
      cases rest with
      | nil =>
        refine ⟨List.cons_ne_nil _ _, h3nd, h3ch, hfx.1, hfy.1, fun x => ?_⟩
        simp [buildTriples]; tauto
      | cons v vs =>
        obtain ⟨hRne, hRnd, hRch, hRhead, hRlast, hRmem⟩ :=
          ih (List.cons_ne_nil v vs) (List.nodup_cons.mp hnd).2
        have hT_eq : buildTriples (u :: v :: vs) =
            [f (false, u), u.1, f (true, u)] ++ buildTriples (v :: vs) := rfl
        have hdisj_3R : ∀ a ∈ ([f (false, u), u.1, f (true, u)] : List α), a ∉ buildTriples (v :: vs) := by
          intro a ha hmemR
          obtain ⟨w, hw, hw_eq⟩ := (hRmem a).mp hmemR
          have huw : u ≠ w := fun h => hu_not_rest (h ▸ hw)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl
          · rcases hw_eq with h1 | h1 | h1
            · exact hS.not_mem_I_of_mem_K (Finset.mem_sdiff.mp hfx.1).1
                (h1 ▸ (Finset.mem_sdiff.mp w.2).1)
            · have := hf_inj h1; exact huw (Prod.mk.inj this).2
            · have := hf_inj h1; simp at this
          · rcases hw_eq with h1 | h1 | h1
            · exact huw (Subtype.ext h1)
            · have hfw : f (false, w) ∈ K₁ := (Finset.mem_filter.mp (hf_mem (false, w))).1
              exact hS.not_mem_I_of_mem_K (Finset.mem_sdiff.mp hfw).1
                (h1 ▸ (Finset.mem_sdiff.mp u.2).1)
            · have hfw : f (true, w) ∈ K₁ := (Finset.mem_filter.mp (hf_mem (true, w))).1
              exact hS.not_mem_I_of_mem_K (Finset.mem_sdiff.mp hfw).1
                (h1 ▸ (Finset.mem_sdiff.mp u.2).1)
          · rcases hw_eq with h1 | h1 | h1
            · exact hS.not_mem_I_of_mem_K (Finset.mem_sdiff.mp hfy.1).1
                (h1 ▸ (Finset.mem_sdiff.mp w.2).1)
            · have := hf_inj h1; simp at this
            · have := hf_inj h1; exact huw (Prod.mk.inj this).2
        have hTnd : (buildTriples (u :: v :: vs)).Nodup := by
          rw [hT_eq, List.nodup_append]
          exact ⟨h3nd, hRnd, fun a ha b hb hab => hdisj_3R a ha (hab ▸ hb)⟩
        have hTch : (buildTriples (u :: v :: vs)).IsChain G.Adj := by
          rw [hT_eq]
          refine isChain_append_adj h3ch hRch (fun _ hne2 => ?_)
          have hlast3 : ([f (false, u), u.1, f (true, u)] : List α).getLast (List.cons_ne_nil _ _) =
              f (true, u) := rfl
          rw [hlast3]
          have hne_end : f (true, u) ≠ (buildTriples (v :: vs)).head hne2 := fun h =>
            hdisj_3R (f (true, u)) (by simp) (h ▸ List.head_mem hne2)
          exact hS.clique (Finset.mem_sdiff.mp hfy.1).1 (Finset.mem_sdiff.mp hRhead).1 hne_end
        have hTne : buildTriples (u :: v :: vs) ≠ [] := by rw [hT_eq]; exact List.cons_ne_nil _ _
        refine ⟨hTne, hTnd, hTch, ?_, ?_, fun x => ?_⟩
        · simpa [hT_eq] using hfx.1
        · have hTlast_eq : (buildTriples (u :: v :: vs)).getLast hTne =
              (buildTriples (v :: vs)).getLast hRne := by
            calc (buildTriples (u :: v :: vs)).getLast hTne
                = ([f (false, u), u.1, f (true, u)] ++ buildTriples (v :: vs)).getLast
                    (hT_eq ▸ hTne) := by congr 1
              _ = (buildTriples (v :: vs)).getLast hRne := List.getLast_append_of_ne_nil _ hRne
          rw [hTlast_eq]
          exact hRlast
        · rw [hT_eq, List.mem_append, hRmem]
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro ((rfl | rfl | rfl) | ⟨w, hw, hwx⟩)
            · exact ⟨u, Or.inl rfl, Or.inr (Or.inl rfl)⟩
            · exact ⟨u, Or.inl rfl, Or.inl rfl⟩
            · exact ⟨u, Or.inl rfl, Or.inr (Or.inr rfl)⟩
            · exact ⟨w, Or.inr hw, hwx⟩
          · rintro ⟨w, hw, hwx⟩
            rcases hw with rfl | hwr
            · rcases hwx with rfl | rfl | rfl <;> simp
            · exact Or.inr ⟨w, hwr, hwx⟩
  obtain ⟨hTne, hTnd, hTch, hThead, hTlast, hTmem⟩ := hbuild_props I₁list hI₁list_ne hI₁list_nd
  set T := buildTriples I₁list
  let M : List α := T ++ leftK
  have hMne : M ≠ [] := List.append_ne_nil_of_left_ne_nil hTne leftK
  have hleftK_nd : leftK.Nodup := Finset.nodup_toList _
  have hleftK_ch : leftK.IsChain G.Adj := by
    refine List.isChain_iff_getElem.mpr (fun i hi => ?_)
    have hi0 : i < leftK.length := by omega
    have h1 : leftK[i] ∈ K₁ \ usedK := Finset.mem_toList.mp (List.getElem_mem hi0)
    have h2 : leftK[i + 1] ∈ K₁ \ usedK := Finset.mem_toList.mp (List.getElem_mem hi)
    have hne : leftK[i] ≠ leftK[i + 1] := fun h => by
      have := (List.Nodup.getElem_inj_iff hleftK_nd).mp h; omega
    exact hS.clique (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h1).1).1
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2).1).1 hne
  have hT_disj_leftK : ∀ x ∈ T, x ∉ leftK := by
    intro x hxT hxL
    have hxL' := Finset.mem_sdiff.mp (Finset.mem_toList.mp hxL)
    obtain ⟨u, _, hu_eq⟩ := (hTmem x).mp hxT
    rcases hu_eq with rfl | rfl | rfl
    · exact hS.not_mem_I_of_mem_K (Finset.mem_sdiff.mp hxL'.1).1 (Finset.mem_sdiff.mp u.2).1
    · exact hxL'.2 (Finset.mem_image.mpr ⟨(false, u), Finset.mem_univ _, rfl⟩)
    · exact hxL'.2 (Finset.mem_image.mpr ⟨(true, u), Finset.mem_univ _, rfl⟩)
  have hMnd : M.Nodup :=
    List.nodup_append.mpr ⟨hTnd, hleftK_nd, fun a ha b hb hab => hT_disj_leftK a ha (hab ▸ hb)⟩
  have hMch : M.IsChain G.Adj := by
    refine isChain_append_adj hTch hleftK_ch (fun hne1 hne2 => ?_)
    have h1 : T.getLast hne1 ∈ K₁ := hTlast
    have h2 : leftK.head hne2 ∈ K₁ :=
      (Finset.mem_sdiff.mp (Finset.mem_toList.mp (List.head_mem hne2))).1
    have hne : T.getLast hne1 ≠ leftK.head hne2 := fun h =>
      hT_disj_leftK (T.getLast hne1) (List.getLast_mem hne1) (h ▸ List.head_mem hne2)
    exact hS.clique (Finset.mem_sdiff.mp h1).1 (Finset.mem_sdiff.mp h2).1 hne
  have hMhead : M.head hMne ∈ K₁ := by rw [List.head_append_of_ne_nil hTne]; exact hThead
  have hMlast : M.getLast hMne ∈ K₁ := by
    by_cases hL : leftK = []
    · simp only [M, hL, List.append_nil]; exact hTlast
    · rw [List.getLast_append_of_ne_nil _ hL]
      exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp (List.getLast_mem hL))).1
  have hMmem : ∀ x, x ∈ M ↔ x ∈ K₁ ∨ x ∈ I₁ := by
    intro x
    simp only [M, List.mem_append, hTmem]
    constructor
    · rintro (⟨u, _, rfl | rfl | rfl⟩ | hxL)
      · exact Or.inr u.2
      · exact Or.inl (Finset.mem_filter.mp (hf_mem (false, u))).1
      · exact Or.inl (Finset.mem_filter.mp (hf_mem (true, u))).1
      · exact Or.inl (Finset.mem_sdiff.mp (Finset.mem_toList.mp hxL)).1
    · rintro (hxK1 | hxI1)
      · by_cases hxu : x ∈ usedK
        · obtain ⟨⟨b, u⟩, _, rfl⟩ := Finset.mem_image.mp hxu
          refine Or.inl ⟨u, Finset.mem_toList.mpr (Finset.mem_univ u), ?_⟩
          cases b <;> simp
        · exact Or.inr (Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨hxK1, hxu⟩))
      · exact Or.inl ⟨⟨x, hxI1⟩, Finset.mem_toList.mpr (Finset.mem_univ _), Or.inl rfl⟩
  by_cases hW₀ne : W₀.Nonempty
  · obtain ⟨hW₀_le_K₀, hham₀⟩ := hG₀ hW₀ne
    obtain ⟨a₀, b₀, p₀, hp₀⟩ := hham₀
    let L₀ : List α := p₀.support.map Subtype.val
    have hL₀ne : L₀ ≠ [] := mt List.map_eq_nil_iff.mp p₀.support_ne_nil
    have hL₀nd : L₀.Nodup :=
      List.Nodup.map Subtype.val_injective (hp₀.isPath.support_nodup)
    have hL₀ch : L₀.IsChain G.Adj := by
      rw [List.isChain_map]; exact p₀.isChain_adj_support
    have hL₀mem : ∀ x, x ∈ L₀ ↔ x ∈ K₀ ∨ x ∈ W₀ := by
      intro x
      constructor
      · intro hx
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
        exact Finset.mem_union.mp (Finset.mem_coe.mp v.2)
      · intro hx
        let v : ↥((K₀ ∪ W₀ : Finset α) : Set α) := ⟨x, Finset.mem_coe.mpr (Finset.mem_union.mpr hx)⟩
        have hv : v ∈ p₀.support := by
          have hc := hp₀ v
          by_contra hn
          have h0 : @List.count _ instBEqOfDecidableEq v p₀.support = 0 :=
            (@List.count_eq_zero _ instBEqOfDecidableEq _ _ _).mpr hn
          omega
        exact List.mem_map.mpr ⟨v, hv, rfl⟩
    have hdisj_L₀M : ∀ x ∈ L₀, x ∉ M := by
      intro x hxL hxM
      rcases (hL₀mem x).mp hxL with hxK₀ | hxW₀ <;> rcases (hMmem x).mp hxM with hxK₁ | hxI₁
      · exact (Finset.mem_sdiff.mp hxK₁).2 hxK₀
      · exact hS.not_mem_I_of_mem_K (hK₀sub hxK₀) (Finset.mem_sdiff.mp hxI₁).1
      · exact hS.not_mem_I_of_mem_K (Finset.mem_sdiff.mp hxK₁).1 (hW₀I hxW₀)
      · exact (Finset.mem_sdiff.mp hxI₁).2 hxW₀
    have hcov_union : ∀ L : List α, (∀ x, x ∈ L ↔ x ∈ L₀ ∨ x ∈ M) → ∀ x : α, x ∈ L := by
      intro L hL x
      rw [hL, hL₀mem, hMmem]
      rcases hS.mem_K_or_I x with hxK | hxI
      · by_cases hx0 : x ∈ K₀
        · exact Or.inl (Or.inl hx0)
        · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨hxK, hx0⟩))
      · by_cases hx0 : x ∈ W₀
        · exact Or.inl (Or.inr hx0)
        · exact Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨hxI, hx0⟩))
    by_cases hlastK : L₀.getLast hL₀ne ∈ K₀
    · refine hasHamiltonianPath_of_chain (L₀ ++ M)
        (List.nodup_append.mpr ⟨hL₀nd, hMnd, fun a ha b hb hab => hdisj_L₀M a ha (hab ▸ hb)⟩)
        (isChain_append_adj hL₀ch hMch (fun _ _ =>
          hS.clique (hK₀sub hlastK) (Finset.mem_sdiff.mp hMhead).1
            (fun h => hdisj_L₀M _ (List.getLast_mem hL₀ne) (h ▸ List.head_mem hMne))))
        (hcov_union (L₀ ++ M) (fun x => List.mem_append))
    · by_cases hheadK : L₀.head hL₀ne ∈ K₀
      · refine hasHamiltonianPath_of_chain (M ++ L₀)
          (List.nodup_append.mpr ⟨hMnd, hL₀nd, fun a ha b hb hab => hdisj_L₀M b hb (hab ▸ ha)⟩)
          (isChain_append_adj hMch hL₀ch (fun _ _ =>
            hS.clique (Finset.mem_sdiff.mp hMlast).1 (hK₀sub hheadK)
              (fun h => hdisj_L₀M _ (List.head_mem hL₀ne) (h ▸ List.getLast_mem hMne))))
          (hcov_union (M ++ L₀) (fun x => by rw [List.mem_append]; tauto))
      · have hheadW : L₀.head hL₀ne ∈ W₀ :=
          ((hL₀mem _).mp (List.head_mem hL₀ne)).resolve_left hheadK
        have hlastW : L₀.getLast hL₀ne ∈ W₀ :=
          ((hL₀mem _).mp (List.getLast_mem hL₀ne)).resolve_left hlastK
        have hdisj0 : Disjoint K₀ W₀ := hS.disjoint.mono hK₀sub hW₀I
        have hind0 : G.IsIndepSet (W₀ : Set α) := hS.indep.mono (Finset.coe_subset.mpr hW₀I)
        have hexKK : ∃ i : ℕ, ∃ hi : i + 1 < L₀.length, L₀[i] ∈ K₀ ∧ L₀[i + 1] ∈ K₀ := by
          by_contra hno
          push Not at hno
          have heq := (alternating_card_strong hdisj0 hind0 L₀.length L₀ rfl hL₀ne hL₀ch
            (fun x hx => (hL₀mem x).mp hx) (fun i hi ⟨h1, h2⟩ => hno i hi h1 h2)).2 hheadW hlastW
          have hWlen : (L₀.filter (fun x => decide (x ∈ W₀))).length = W₀.card := by
            rw [← List.toFinset_card_of_nodup (hL₀nd.filter _)]
            congr 1; ext x
            simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, hL₀mem]
            exact ⟨fun h => h.2, fun h => ⟨Or.inr h, h⟩⟩
          have hKlen : (L₀.filter (fun x => decide (x ∈ K₀))).length = K₀.card := by
            rw [← List.toFinset_card_of_nodup (hL₀nd.filter _)]
            congr 1; ext x
            simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, hL₀mem]
            exact ⟨fun h => h.2, fun h => ⟨Or.inl h, h⟩⟩
          omega
        obtain ⟨i, hi, hiK, hi1K⟩ := hexKK
        let P₁ := L₀.take (i + 1)
        let P₂ := L₀.drop (i + 1)
        have hP12 : P₁ ++ P₂ = L₀ := List.take_append_drop (i + 1) L₀
        have hP1ne : P₁ ≠ [] := List.ne_nil_of_length_pos (by simp [P₁]; omega)
        have hP2ne : P₂ ≠ [] := List.ne_nil_of_length_pos (by simp [P₂]; omega)
        have hP1last : P₁.getLast hP1ne = L₀[i] := by
          rw [List.getLast_eq_getElem]
          have hlen1 : (L₀.take (i + 1)).length = i + 1 := List.length_take_of_le (by omega)
          simp only [P₁, List.getElem_take]
          congr 1; omega
        have hP2head : P₂.head hP2ne = L₀[i + 1] := by
          rw [List.head_eq_getElem_zero]; simp [P₂]
        have hP1ch : P₁.IsChain G.Adj := (List.isChain_append.mp (hP12.symm ▸ hL₀ch)).1
        have hP2ch : P₂.IsChain G.Adj := (List.isChain_append.mp (hP12.symm ▸ hL₀ch)).2.1
        have hP12nd := List.nodup_append.mp (hP12.symm ▸ hL₀nd)
        let H := P₁ ++ M ++ P₂
        have hHne : H ≠ [] :=
          List.append_ne_nil_of_left_ne_nil (List.append_ne_nil_of_left_ne_nil hP1ne M) P₂
        have hHnd : H.Nodup := by
          have hP1M_nd : (P₁ ++ M).Nodup := List.nodup_append.mpr ⟨hP12nd.1, hMnd, fun a ha b hb hab =>
            hdisj_L₀M a (hP12 ▸ List.mem_append_left P₂ ha) (hab ▸ hb)⟩
          refine List.nodup_append.mpr ⟨hP1M_nd, hP12nd.2.1, fun a ha b hb hab => ?_⟩
          rcases List.mem_append.mp ha with ha1 | haM
          · exact hP12nd.2.2 a ha1 b hb hab
          · exact hdisj_L₀M b (hP12 ▸ List.mem_append_right P₁ hb) (hab ▸ haM)
        have hP1M_ch : (P₁ ++ M).IsChain G.Adj := by
          refine isChain_append_adj hP1ch hMch (fun _ _ => ?_)
          rw [hP1last]
          exact hS.clique (hK₀sub hiK) (Finset.mem_sdiff.mp hMhead).1
            (fun h => hdisj_L₀M L₀[i] (List.getElem_mem (by omega)) (h ▸ List.head_mem hMne))
        have hHch : H.IsChain G.Adj := by
          refine isChain_append_adj hP1M_ch hP2ch (fun _ _ => ?_)
          rw [List.getLast_append_of_ne_nil _ hMne, hP2head]
          exact hS.clique (Finset.mem_sdiff.mp hMlast).1 (hK₀sub hi1K)
            (fun h => hdisj_L₀M L₀[i + 1] (List.getElem_mem hi) (h ▸ List.getLast_mem hMne))
        refine hasHamiltonianPath_of_chain H hHnd hHch (hcov_union H (fun x => ?_))
        simp only [H, List.mem_append, ← hP12]
        tauto
  · have hW₀emp : W₀ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hW₀ne
    have hK₀emp : K₀ = ∅ := by simp [K₀, hW₀emp]
    refine hasHamiltonianPath_of_chain M hMnd hMch (fun x => ?_)
    rw [hMmem]
    rcases hS.mem_K_or_I x with hxK | hxI
    · exact Or.inl (by simp [K₁, hK₀emp, hxK])
    · exact Or.inr (by simp [I₁, hW₀emp, hxI])

/-- **2-Hall Reduction Theorem (All `κ ≥ 1`)**:
In any vertex-minimal (`Fintype.card`-minimal) non-traceable WOWII #199 split graph `G = (K, I)`
with `|I| < |K|` and `|I| ≥ 2`, we have `splitNbhdK G K I = K`, AND for EVERY proper subset
`W ⊂ I`: `K.card - (splitNbhdK G K W).card + 1 ≤ 2 * (I.card - W.card)`.
In particular (taking `W = ∅`), `K.card + 1 ≤ 2 * I.card`. -/
theorem split_twoHall_reduction
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    {G : SimpleGraph α} {K I : Finset α} (hS : IsSplitGraph G K I)
    (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hI2 : 2 ≤ I.card) (hIK : I.card < K.card)
    (hnoham : ¬HasHamiltonianPath G)
    (hmin : ∀ (S : Set α) [Fintype ↥S] [DecidableEq ↥S] [Nontrivial ↥S]
      (K' I' : Finset ↥S),
      IsSplitGraph (G.induce S) K' I' → (G.induce S).Connected →
      Fintype.card ↥S < Fintype.card α → I'.card ≤ I.card →
      vertexConnectivity G ≤ vertexConnectivity (G.induce S) →
      largestInducedTreeSize (G.induce S) ≤ vertexConnectivity G + 2 →
      HasHamiltonianPath (G.induce S)) :
    splitNbhdK G K I = K ∧
      ∀ W ⊆ I, W.card < I.card → K.card - (splitNbhdK G K W).card + 1 ≤ 2 * (I.card - W.card) := by
  classical
  set k := vertexConnectivity G
  have hk1 : 1 ≤ k := one_le_vertexConnectivity_of_connected hconn
  have htree : largestInducedTreeSize G ≤ k + 2 := by omega
  have hdegI : ∀ u ∈ I, k ≤ (K.filter (G.Adj u)).card :=
    fun u hu => split_vertexConnectivity_le_deg hS hI2 hu
  -- First prove `splitNbhdK G K I = K`: if `x₀ ∈ K \ N_K(I)`, delete `x₀` and reinsert via
  -- `split_clique_vertex_reinsertion_of_card_lt`!
  have hNKI : splitNbhdK G K I = K := by
    by_contra hne
    have hlt : (splitNbhdK G K I).card < K.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨splitNbhdK_subset G K I, hne⟩)
    obtain ⟨x₀, hx₀K, hx₀N⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hx₀_noI : ∀ u ∈ I, ¬G.Adj u x₀ := fun u hu h =>
      hx₀N (mem_splitNbhdK.mpr ⟨hx₀K, u, hu, h⟩)
    have hKge : 2 * k ≤ K.card := by
      by_contra hlt2
      exact hnoham (split_wow199_of_card_clique_lt_two_mul G hS hconn hκ (by omega))
    have hKer_gt : k < (K.erase x₀).card := by
      rw [Finset.card_erase_of_mem hx₀K]; omega
    let S : Set α := ((K.erase x₀ ∪ I : Finset α) : Set α)
    have hSeq : S = ({x₀}ᶜ : Set α) := by
      ext v
      simp only [S, Finset.mem_coe, Finset.mem_union, Finset.mem_erase, Set.mem_compl_iff,
        Set.mem_singleton_iff]
      rcases hS.mem_K_or_I v with hvK | hvI
      · exact ⟨fun h => by rcases h with ⟨hne', _⟩ | hI; exact hne'; exact fun heq => hS.not_mem_I_of_mem_K hx₀K (heq ▸ hI),
          fun hne' => Or.inl ⟨hne', hvK⟩⟩
      · exact ⟨fun _ heq => hS.not_mem_I_of_mem_K hx₀K (heq ▸ hvI), fun _ => Or.inr hvI⟩
    obtain ⟨hSsub', hKsub_card, hIsub_card⟩ :=
      isSplitGraph_induce_union hS (Finset.erase_subset x₀ K) Finset.Subset.rfl
    let Ksub : Finset ↥S := Finset.univ.filter (fun v => v.1 ∈ K.erase x₀)
    let Isub : Finset ↥S := Finset.univ.filter (fun v => v.1 ∈ I)
    have hSsub : IsSplitGraph (G.induce S) Ksub Isub := hSsub'
    change Ksub.card = (K.erase x₀).card at hKsub_card
    change Isub.card = I.card at hIsub_card
    have hSsub_card : Fintype.card ↥S = Ksub.card + Isub.card := hSsub.card_add.symm
    have hcard_lt : Fintype.card ↥S < Fintype.card α := by
      have h2 := hS.card_add
      have h3 := Finset.card_erase_of_mem hx₀K
      omega
    have : Nontrivial ↥S := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hdeg_sub : ∀ u ∈ Isub, k ≤ (Ksub.filter ((G.induce S).Adj u)).card := by
      intro u hu
      have huI : u.1 ∈ I := (Finset.mem_filter.mp hu).2
      have hceq : (Ksub.filter ((G.induce S).Adj u)).card = (K.filter (G.Adj u.1)).card := by
        refine Finset.card_bij (fun x _ => x.1)
          (fun x hx => Finset.mem_filter.mpr
            ⟨Finset.mem_of_mem_erase (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2,
              (Finset.mem_filter.mp hx).2⟩)
          (fun a _ b _ hab => Subtype.ext hab)
          (fun y hy => ?_)
        have hyK : y ∈ K := (Finset.mem_filter.mp hy).1
        have huy : G.Adj u.1 y := (Finset.mem_filter.mp hy).2
        have hyne : y ≠ x₀ := fun h => hx₀_noI u.1 huI (h ▸ huy)
        have hyEr : y ∈ K.erase x₀ := Finset.mem_erase.mpr ⟨hyne, hyK⟩
        exact ⟨⟨y, Finset.mem_coe.mpr (Finset.mem_union_left I hyEr)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyEr⟩, huy⟩, rfl⟩
      rw [hceq]; exact hdegI u.1 huI
    obtain ⟨hconn_sub, hκ_sub⟩ := split_connected_and_kappa_ge hSsub hk1 hdeg_sub (by omega)
    have hham_sub : HasHamiltonianPath (G.induce S) :=
      hmin S Ksub Isub hSsub hconn_sub hcard_lt (by omega) hκ_sub
        ((largestInducedTreeSize_induce_le G S).trans htree)
    have hham_compl : HasHamiltonianPath (G.induce ({x₀}ᶜ : Set α)) := by
      rw [← hSeq]; exact hham_sub
    exact hnoham (split_clique_vertex_reinsertion_of_card_lt hS hIK hx₀K hham_compl)
  refine ⟨hNKI, fun W hWI hWlt => ?_⟩
  by_contra hbad
  push Not at hbad
  -- Maximize `φ(U) := 2 * U.card + (K.card - (splitNbhdK G K U).card)` over proper subsets of `I`.
  let Proper : Finset (Finset α) := I.powerset.filter (fun U => U.card < I.card)
  have hProper_ne : Proper.Nonempty := ⟨W, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hWI, hWlt⟩⟩
  let φ : Finset α → ℕ := fun U => 2 * U.card + (K.card - (splitNbhdK G K U).card)
  obtain ⟨W₀, hW₀P, hW₀max⟩ := Finset.exists_max_image Proper φ hProper_ne
  have hW₀I : W₀ ⊆ I := Finset.mem_powerset.mp (Finset.mem_filter.mp hW₀P).1
  have hW₀lt : W₀.card < I.card := (Finset.mem_filter.mp hW₀P).2
  have hφ_ge_I : 2 * I.card ≤ φ W₀ := by
    have h1 : φ W ≤ φ W₀ := hW₀max W (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hWI, hWlt⟩)
    have h2 : 2 * I.card ≤ φ W := by
      have := Finset.card_le_card (splitNbhdK_subset G K W)
      dsimp [φ]; omega
    omega
  -- Verify 2-Hall on `(K \ K₀, I \ W₀)`:
  have h2hall : ∀ U ⊆ I \ W₀,
      2 * U.card ≤ ((K \ splitNbhdK G K W₀).filter (fun x => ∃ u ∈ U, G.Adj u x)).card := by
    intro U hU
    have hUI : U ⊆ I := Finset.Subset.trans hU Finset.sdiff_subset
    have hdisjUW : Disjoint W₀ U := Finset.disjoint_right.mpr (fun u hu => (Finset.mem_sdiff.mp (hU hu)).2)
    have hUunionI : W₀ ∪ U ⊆ I := Finset.union_subset hW₀I hUI
    have hφ_le : φ (W₀ ∪ U) ≤ φ W₀ := by
      by_cases hlt : (W₀ ∪ U).card < I.card
      · exact hW₀max (W₀ ∪ U) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hUunionI, hlt⟩)
      · have heqI : W₀ ∪ U = I :=
          Finset.eq_of_subset_of_card_le hUunionI (by omega)
        rw [heqI]
        dsimp [φ]
        rw [hNKI, Nat.sub_self, Nat.add_zero]
        exact hφ_ge_I
    have hnb_eq : splitNbhdK G K (W₀ ∪ U) \ splitNbhdK G K W₀ =
        (K \ splitNbhdK G K W₀).filter (fun x => ∃ u ∈ U, G.Adj u x) := by
      ext x
      simp only [Finset.mem_sdiff, splitNbhdK_union, Finset.mem_union, mem_splitNbhdK,
        Finset.mem_filter]
      constructor
      · rintro ⟨(h1 | ⟨hxK, u, hu, hadj⟩), hn1⟩
        · exact (hn1 h1).elim
        · exact ⟨⟨hxK, fun h => hn1 h⟩, u, hu, hadj⟩
      · rintro ⟨⟨hxK, hn1⟩, u, hu, hadj⟩
        exact ⟨Or.inr ⟨hxK, u, hu, hadj⟩, fun h => hn1 h⟩
    have hsubN : splitNbhdK G K W₀ ⊆ splitNbhdK G K (W₀ ∪ U) :=
      splitNbhdK_mono G K Finset.subset_union_left
    have hcard_sdiff : (splitNbhdK G K (W₀ ∪ U) \ splitNbhdK G K W₀).card =
        (splitNbhdK G K (W₀ ∪ U)).card - (splitNbhdK G K W₀).card :=
      Finset.card_sdiff_of_subset hsubN
    have hle1 : (splitNbhdK G K W₀).card ≤ (splitNbhdK G K (W₀ ∪ U)).card :=
      Finset.card_le_card hsubN
    have hle2 : (splitNbhdK G K (W₀ ∪ U)).card ≤ K.card :=
      Finset.card_le_card (splitNbhdK_subset G K _)
    have hcardU : (W₀ ∪ U).card = W₀.card + U.card := Finset.card_union_of_disjoint hdisjUW
    rw [← hnb_eq, hcard_sdiff]
    dsimp [φ] at hφ_le
    omega
  -- Verify `hG₀`: when `W₀.Nonempty`, `|W₀| ≤ |K₀|` and `G[K₀ ∪ W₀]` has a Hamiltonian path!
  have hG₀ : W₀.Nonempty →
      W₀.card ≤ (splitNbhdK G K W₀).card ∧
      HasHamiltonianPath (G.induce ((splitNbhdK G K W₀ ∪ W₀ : Finset α) : Set α)) := by
    intro hW₀ne
    set K₀ := splitNbhdK G K W₀
    have hK₀sub : K₀ ⊆ K := splitNbhdK_subset G K W₀
    have hK₀lt : K₀.card < K.card := by
      have hU2 := h2hall (I \ W₀) Finset.Subset.rfl
      have hcard_IW : 1 ≤ (I \ W₀).card := by
        rw [Finset.card_sdiff_of_subset hW₀I]; omega
      have hle_K1 : ((K \ K₀).filter (fun x => ∃ u ∈ I \ W₀, G.Adj u x)).card ≤ (K \ K₀).card :=
        Finset.card_filter_le _ _
      have hsdiff : (K \ K₀).card = K.card - K₀.card := Finset.card_sdiff_of_subset hK₀sub
      have hleK : K₀.card ≤ K.card := Finset.card_le_card hK₀sub
      omega
    have hW₀_le_K₀ : W₀.card ≤ K₀.card :=
      (split_wow199_universal_toughness hS hconn hκ W₀ hW₀I).2 hK₀lt
    refine ⟨hW₀_le_K₀, ?_⟩
    let S : Set α := ((K₀ ∪ W₀ : Finset α) : Set α)
    obtain ⟨hSsub', hKsub_c, hIsub_c⟩ := isSplitGraph_induce_union hS hK₀sub hW₀I
    let Ksub : Finset ↥S := Finset.univ.filter (fun v => v.1 ∈ K₀)
    let Isub : Finset ↥S := Finset.univ.filter (fun v => v.1 ∈ W₀)
    have hSsub : IsSplitGraph (G.induce S) Ksub Isub := hSsub'
    change Ksub.card = K₀.card at hKsub_c
    change Isub.card = W₀.card at hIsub_c
    have hSsub_card : Fintype.card ↥S = Ksub.card + Isub.card := hSsub.card_add.symm
    have hdeg_sub : ∀ u ∈ Isub, k ≤ (Ksub.filter ((G.induce S).Adj u)).card := by
      intro u hu
      have huW : u.1 ∈ W₀ := (Finset.mem_filter.mp hu).2
      have hceq : (Ksub.filter ((G.induce S).Adj u)).card = (K.filter (G.Adj u.1)).card := by
        refine Finset.card_bij (fun x _ => x.1)
          (fun x hx => Finset.mem_filter.mpr
            ⟨hK₀sub (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2, (Finset.mem_filter.mp hx).2⟩)
          (fun a _ b _ hab => Subtype.ext hab)
          (fun y hy => ?_)
        have hyK : y ∈ K := (Finset.mem_filter.mp hy).1
        have huy : G.Adj u.1 y := (Finset.mem_filter.mp hy).2
        have hyK₀ : y ∈ K₀ := mem_splitNbhdK.mpr ⟨hyK, u.1, huW, huy⟩
        exact ⟨⟨y, Finset.mem_coe.mpr (Finset.mem_union_left W₀ hyK₀)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyK₀⟩, huy⟩, rfl⟩
      rw [hceq]; exact hdegI u.1 (hW₀I huW)
    have hK₀ge_k : k ≤ K₀.card := by
      obtain ⟨u, hu⟩ := hW₀ne
      let uS : ↥S := ⟨u, Finset.mem_coe.mpr (Finset.mem_union_right K₀ hu)⟩
      have huI : uS ∈ Isub := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
      have h1 := hdeg_sub uS huI
      have h2 := Finset.card_filter_le Ksub ((G.induce S).Adj uS)
      omega
    by_cases hK₀eq_k : K₀.card = k
    · -- Complete split graph `K_k ∨ \overline{K_{|W₀|}}` with `|W₀| ≤ k`!
      refine complete_split_hasHamiltonianPath hSsub (by omega) (by omega) (fun u hu x hx => ?_)
      have hcard_nb : (Ksub.filter ((G.induce S).Adj u)).card = Ksub.card := by
        have h1 := hdeg_sub u hu
        have h2 := Finset.card_filter_le Ksub ((G.induce S).Adj u)
        omega
      have heq_nb : Ksub.filter ((G.induce S).Adj u) = Ksub :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ Ksub) (by omega)
      have hx' : x ∈ Ksub := hx
      exact (Finset.mem_filter.mp (heq_nb.symm ▸ hx')).2
    · -- `k < K₀.card`: strictly smaller connected split graph with `κ ≥ k`, apply `hmin`!
      have hcard_lt : Fintype.card ↥S < Fintype.card α := by
        have h2 := hS.card_add
        omega
      have : Nontrivial ↥S := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨hconn_sub, hκ_sub⟩ := split_connected_and_kappa_ge hSsub hk1 hdeg_sub (by omega)
      exact hmin S Ksub Isub hSsub hconn_sub hcard_lt (by omega) hκ_sub
        ((largestInducedTreeSize_induce_le G S).trans htree)
  exact hnoham (split_stitch_of_twoHall hS hW₀I hW₀lt h2hall hG₀)

/-! ### Section 5: Woodall `(n - 1)`-Cycle Segment Bound on Split Graphs (All `κ ≥ 1`) -/

/-- Stabilization of Woodall's `hopY` sequence by step `C.length` (matching `WoodallHopping.lean`). -/
private lemma split_hopY_stabilizes {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (C : List α) (v : α) :
    hopY G C v (C.length + 1) = hopY G C v C.length := by
  have hstep : ∀ j : ℕ, hopY G C v (j + 1) = hopY G C v j →
      hopY G C v (j + 2) = hopY G C v (j + 1) := by
    intro j hj
    have hXeq : hopX G C v (j + 2) = hopX G C v (j + 1) := by
      ext w; simp only [mem_hopX_succ, hj]
    ext u; simp only [mem_hopY_succ, hXeq]
  have hstay : ∀ j m : ℕ, hopY G C v (j + 1) = hopY G C v j →
      hopY G C v (j + m + 1) = hopY G C v (j + m) := by
    intro j m hj
    induction m with
    | zero => simpa using hj
    | succ m ih => simpa [Nat.add_assoc] using hstep (j + m) ih
  by_contra hne
  have hgrow : ∀ j : ℕ, j ≤ C.length + 1 → j ≤ (hopY G C v j).card := by
    intro j
    induction j with
    | zero => intro _; exact Nat.zero_le _
    | succ j ih =>
      intro hj
      have hj_ne : hopY G C v (j + 1) ≠ hopY G C v j := by
        intro heq
        have := hstay j (C.length - j) heq
        rw [show j + (C.length - j) = C.length by omega] at this
        exact hne this
      have hss : hopY G C v j ⊂ hopY G C v (j + 1) :=
        Finset.ssubset_iff_subset_ne.mpr ⟨(hopX_mono_step G C v j).2, hj_ne.symm⟩
      have hlt := Finset.card_lt_card hss
      have hle := ih (by omega)
      omega
  have hle_card : (hopY G C v (C.length + 1)).card ≤ C.length :=
    le_trans (Finset.card_le_card (hopY_subset_cycle G C v _)) (List.toFinset_card_le C)
  have hge_card := hgrow (C.length + 1) le_rfl
  omega

/-- A simple cycle `C` in a finite graph `H` covering all vertices of `H` gives `H.IsHamiltonian`. -/
private lemma isHamiltonian_of_isSimpleCycle_full {β : Type*} [Fintype β] [DecidableEq β]
    {H : SimpleGraph β} {C : List β} (hC : IsSimpleCycle H C) (hfull : C.length = Fintype.card β) :
    H.IsHamiltonian := by
  intro _
  obtain ⟨hC3, hCnd, hCch, hCcl⟩ := hC
  have hCne : C ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hCcov : ∀ x : β, x ∈ C := by
    have hcard : C.toFinset.card = Fintype.card β := by
      rw [List.toFinset_card_of_nodup hCnd, hfull]
    have heq : C.toFinset = Finset.univ := Finset.eq_univ_of_card C.toFinset hcard
    intro x; exact List.mem_toFinset.mp (heq.symm ▸ Finset.mem_univ x)
  let p := walkOfChain C hCne hCch
  have hp_supp : p.support = C := support_walkOfChain C hCne hCch
  have hlast_head : H.Adj (C.getLast hCne) (C.head hCne) := hCcl hCne
  let cyc : H.Walk (C.head hCne) (C.head hCne) := p.concat hlast_head
  refine ⟨C.head hCne, cyc, ?_⟩
  have hcyc_supp : cyc.support = C ++ [C.head hCne] := by
    simp [cyc, Walk.support_concat, hp_supp]
  have hcyc_tail : cyc.tail.support = C.tail ++ [C.head hCne] := by
    have hnot_nil : ¬cyc.Nil := by
      intro hnil
      have h1 : cyc.support.length = 1 := by rw [Walk.nil_iff_support_eq.mp hnil]; rfl
      rw [hcyc_supp, List.length_append, List.length_singleton] at h1
      omega
    rw [Walk.support_tail_of_not_nil cyc hnot_nil, hcyc_supp]
    cases C with
    | nil => exact (hCne rfl).elim
    | cons a t => simp
  have hcyc_perm : cyc.tail.support.Perm C := by
    rw [hcyc_tail]
    cases C with
    | nil => exact (hCne rfl).elim
    | cons a t =>
      simp only [List.tail_cons, List.head_cons]
      exact List.perm_append_singleton a t
  have hcyc_nd : cyc.tail.support.Nodup := hcyc_perm.nodup_iff.mpr hCnd
  have hcyc_isCycle : cyc.IsCycle := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have hp_path : p.IsPath := Walk.IsPath.mk' (hp_supp.symm ▸ hCnd)
      rw [Walk.isTrail_def]
      simp only [cyc, Walk.edges_concat, List.concat_eq_append, List.nodup_append,
        List.nodup_singleton, true_and]
      refine ⟨hp_path.isTrail.edges_nodup, fun e he e' he' => ?_⟩
      rw [List.mem_singleton.mp he']
      intro heq
      subst heq
      have hmem_zip : s(C.getLast hCne, C.head hCne) ∈ p.support.zipWith (fun x y => s(x, y)) p.support.tail := by
        rwa [← Walk.edges_eq_zipWith_support]
      rw [hp_supp, List.mem_iff_getElem] at hmem_zip
      obtain ⟨j, hj, hj_eq⟩ := hmem_zip
      have hj_lt : j + 1 < C.length := by
        simp only [List.length_zipWith, List.length_tail] at hj; omega
      simp only [List.getElem_zipWith, List.getElem_tail] at hj_eq
      rw [List.getLast_eq_getElem, List.head_eq_getElem_zero, Sym2.eq_iff] at hj_eq
      rcases hj_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have := (List.Nodup.getElem_inj_iff hCnd).mp h1; omega
      · have hi1 := (List.Nodup.getElem_inj_iff hCnd).mp h1
        have hi2 := (List.Nodup.getElem_inj_iff hCnd).mp h2
        omega
    · intro hnil
      have h1 : cyc.support.length = 1 := by rw [hnil]; rfl
      rw [hcyc_supp, List.length_append, List.length_singleton] at h1
      omega
    · rw [hcyc_supp]
      cases C with
      | nil => exact (hCne rfl).elim
      | cons a t =>
        simp only [List.cons_append, List.tail_cons]
        exact (List.perm_append_singleton a t).nodup_iff.mpr hCnd
  refine ⟨hcyc_isCycle, fun x => ?_⟩
  have h1 : @List.count β instBEqOfDecidableEq x cyc.tail.support =
      @List.count β instBEqOfDecidableEq x C := hcyc_perm.count_eq x
  rw [h1, List.Nodup.count hCnd]
  simp [hCcov x]

/-- Extract a list of vertices covering `{u₀}ᶜ` from a Hamiltonian path of `G - u₀`. -/
private lemma split_hamPath_delete_to_list {α : Type*} [DecidableEq α]
    {G : SimpleGraph α} {u₀ : α}
    (hham : HasHamiltonianPath (G.induce ({u₀}ᶜ : Set α))) :
    ∃ L : List α, L ≠ [] ∧ L.Nodup ∧ L.IsChain G.Adj ∧ u₀ ∉ L ∧ ∀ x, x ≠ u₀ → x ∈ L := by
  obtain ⟨a, b, p, hp⟩ := hham
  refine ⟨p.support.map Subtype.val, mt List.map_eq_nil_iff.mp p.support_ne_nil,
    List.Nodup.map Subtype.val_injective hp.isPath.support_nodup,
    by rw [List.isChain_map]; exact p.isChain_adj_support, ?_, ?_⟩
  · intro hmem
    obtain ⟨v, _, hv⟩ := List.mem_map.mp hmem
    exact v.2 (by simpa using hv)
  · intro x hx
    have hcnt := hp ⟨x, by simpa using hx⟩
    have hv : (⟨x, by simpa using hx⟩ : ↥({u₀}ᶜ : Set α)) ∈ p.support := by
      by_contra hn
      have h0 : @List.count _ instBEqOfDecidableEq (⟨x, by simpa using hx⟩ : ↥({u₀}ᶜ : Set α)) p.support = 0 :=
        (@List.count_eq_zero _ instBEqOfDecidableEq _ _ _).mpr hn
      omega
    exact List.mem_map.mpr ⟨⟨x, by simpa using hx⟩, hv, rfl⟩

/-- **Woodall `(n - 1)`-Cycle Segment Bound on Split Graphs (All `κ ≥ 1`)**:
Let `G = (K, I)` be a split graph with `|I| < |K|`, `|I| ≥ 2`, `¬HasHamiltonianPath G`,
and some `u₀ ∈ I` such that `G - u₀` has a Hamiltonian path.
Then applying `WOW199.woodall_hopping_lemma` to `G⁺ = joinK1 G` yields subsets `Y ⊆ I` and
`X := splitNbhdK G K Y ⊆ K` such that:
1. `u₀ ∈ Y` (so `1 ≤ Y.card`),
2. `X.card < K.card` (strict subset of `K`!), and
3. `2 * X.card + 2 ≤ I.card + Y.card` (i.e. `I.card ≥ 2 * X.card - Y.card + 2`)! -/
theorem split_woodall_segment_bound
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    {G : SimpleGraph α} {K I : Finset α} (hS : IsSplitGraph G K I)
    (hI2 : 2 ≤ I.card) (hIK : I.card < K.card)
    (hnoham : ¬HasHamiltonianPath G)
    {u₀ : α} (hu₀I : u₀ ∈ I)
    (hham_del : HasHamiltonianPath (G.induce ({u₀}ᶜ : Set α))) :
    ∃ Y ⊆ I,
      u₀ ∈ Y ∧
      (splitNbhdK G K Y).card < K.card ∧
      2 * (splitNbhdK G K Y).card + 2 ≤ I.card + Y.card := by
  classical
  -- Build the `(n - 1)`-cycle `C` of `H := joinK1 G` omitting ONLY `v := some u₀`!
  set H := joinK1 G
  have hH_noham : ¬H.IsHamiltonian := fun h =>
    hnoham ((joinK1_isHamiltonian_iff_hasHamiltonianPath G).mp h)
  obtain ⟨L, hLne, hLnd, hLch, hu₀_not_L, hLcov⟩ := split_hamPath_delete_to_list hham_del
  let C : List (Option α) := none :: L.map some
  have hLlen : L.length = Fintype.card α - 1 := by
    have hto : L.toFinset = Finset.univ.erase u₀ := by
      ext x; simp only [List.mem_toFinset, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h heq => hu₀_not_L (heq ▸ h), fun hne => hLcov x hne⟩
    rw [← List.toFinset_card_of_nodup hLnd, hto, Finset.card_erase_of_mem (Finset.mem_univ u₀),
      Finset.card_univ]
  have hcard_ge : 4 ≤ Fintype.card α := by
    have := hS.card_add; omega
  have hClen : C.length = Fintype.card α := by
    simp only [C, List.length_cons, List.length_map, hLlen]; omega
  have hCnd : C.Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, List.Nodup.map (Option.some_injective α) hLnd⟩
    intro h; obtain ⟨_, _, h2⟩ := List.mem_map.mp h; exact Option.some_ne_none _ h2
  have hCch : C.IsChain H.Adj := by
    cases hLeq : L with
    | nil => exact (hLne hLeq).elim
    | cons a t =>
      simp only [C, hLeq, List.map_cons, List.isChain_cons_cons]
      refine ⟨joinK1_adj_none_some G a, ?_⟩
      rw [← List.map_cons, List.isChain_map]
      exact hLeq ▸ hLch
  have hCcl : ∀ h : C ≠ [], H.Adj (C.getLast h) (C.head h) := by
    intro h
    have hmap_ne : L.map some ≠ [] := by simp [hLne]
    have hlast : C.getLast h = some (L.getLast hLne) := by
      simp only [C, List.getLast_cons hmap_ne, List.getLast_map hmap_ne]
    have hhead : C.head h = none := rfl
    rw [hlast, hhead]; exact joinK1_adj_some_none G _
  have hC : IsSimpleCycle H C := ⟨by omega, hCnd, hCch, hCcl⟩
  -- `C` has length `Fintype.card α = Fintype.card (Option α) - 1`, so `C` is a LONGEST cycle of `H`
  -- AND `H - V(C)` has ONLY 1 vertex (`some u₀`), hence 1 component (automatically minimum components!).
  have hmax : ∀ C' : List (Option α), IsSimpleCycle H C' → C'.length ≤ C.length := by
    intro C' hC'
    have hle_univ : C'.length ≤ Fintype.card (Option α) := by
      rw [← List.toFinset_card_of_nodup hC'.2.1]
      exact Finset.card_le_univ _
    have hcard_opt : Fintype.card (Option α) = Fintype.card α + 1 := Fintype.card_option
    by_contra hgt
    have heq : C'.length = Fintype.card (Option α) := by omega
    exact hH_noham (isHamiltonian_of_isSimpleCycle_full hC' heq)
  have hvC : (some u₀ : Option α) ∉ C := by
    intro hmem
    simp only [C, List.mem_cons, List.mem_map] at hmem
    rcases hmem with h1 | ⟨a, ha, h2⟩
    · exact Option.some_ne_none _ h1
    · exact hu₀_not_L (Option.some.inj h2 ▸ ha)
  have hC_compl : ∀ x : Option α, x ∉ C ↔ x = some u₀ := by
    intro x
    cases x with
    | none => simp [C]
    | some a =>
      simp only [C, List.mem_cons, Option.some_ne_none, false_or, List.mem_map, Option.some.injEq,
        exists_eq_right]
      exact ⟨fun hna => by by_contra hne; exact hna (hLcov a hne), fun h => h ▸ hu₀_not_L⟩
  have hminComp : ∀ C' : List (Option α), IsSimpleCycle H C' → C'.length = C.length →
      Nat.card (H.induce ((C.toFinset : Set (Option α))ᶜ)).ConnectedComponent ≤
        Nat.card (H.induce ((C'.toFinset : Set (Option α))ᶜ)).ConnectedComponent := by
    intro C' hC' hC'len
    -- `C` omits exactly 1 vertex, so `H - V(C)` has 1 component; `C'` has length `|V(H)| - 1`, so
    -- `H - V(C')` is nonempty, hence has ≥ 1 component!
    have hC_sub : Subsingleton (H.induce ((C.toFinset : Set (Option α))ᶜ)).ConnectedComponent := by
      refine ⟨fun c₁ c₂ => ?_⟩
      rcases Quot.exists_rep c₁ with ⟨⟨x, hx⟩, rfl⟩
      rcases Quot.exists_rep c₂ with ⟨⟨y, hy⟩, rfl⟩
      have hx' : x = some u₀ := (hC_compl x).mp (by simpa using hx)
      have hy' : y = some u₀ := (hC_compl y).mp (by simpa using hy)
      have hxy : (⟨x, hx⟩ : ↥((C.toFinset : Set (Option α))ᶜ)) = ⟨y, hy⟩ :=
        Subtype.ext (hx'.trans hy'.symm)
      rw [hxy]
    have hle1 : Nat.card (H.induce ((C.toFinset : Set (Option α))ᶜ)).ConnectedComponent ≤ 1 := by
      have := Nat.card_le_card_of_injective
        (fun (_ : (H.induce ((C.toFinset : Set (Option α))ᶜ)).ConnectedComponent) => ())
        (fun a b _ => Subsingleton.elim a b)
      simpa using this
    have hC'compl_ne : ∃ w : Option α, w ∉ C'.toFinset := by
      have hlt : C'.toFinset.card < (Finset.univ : Finset (Option α)).card := by
        rw [List.toFinset_card_of_nodup hC'.2.1, Finset.card_univ, Fintype.card_option, hC'len, hClen]
        omega
      obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      exact ⟨w, hw⟩
    obtain ⟨w, hw⟩ := hC'compl_ne
    have hne_comp : Nonempty (H.induce ((C'.toFinset : Set (Option α))ᶜ)).ConnectedComponent :=
      ⟨(H.induce ((C'.toFinset : Set (Option α))ᶜ)).connectedComponentMk ⟨w, hw⟩⟩
    have hge1 : 1 ≤ Nat.card (H.induce ((C'.toFinset : Set (Option α))ᶜ)).ConnectedComponent :=
      Nat.one_le_iff_ne_zero.mpr (Nat.card_pos.ne')
    omega
  have hvisol : ∀ w : Option α, H.Adj (some u₀) w → w ∈ C := by
    intro w hw
    by_contra hnw
    have hweq : w = some u₀ := (hC_compl w).mp hnw
    exact H.loopless.irrefl _ (hweq ▸ hw)
  -- Invoke `woodall_hopping_lemma` on `(H, C, some u₀)`!
  set Klen := C.length
  set Yopt := hopY H C (some u₀) Klen
  set Xopt := hopX H C (some u₀) (Klen + 1)
  obtain ⟨hXsub, hYsub, hclosed, hnoConsec, hdisjXY, hYind, ⟨hL_ind, hL_card⟩, ⟨hR_ind, hR_card⟩⟩ :=
    woodall_hopping_lemma H hC hmax hminComp hvC hvisol
  -- Define `K⁺ := insert none (K.image some)` (clique of `H` of size `K.card + 1`).
  let Kplus : Finset (Option α) := insert none (K.image some)
  have hKplus_clique : H.IsClique (Kplus : Set (Option α)) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Kplus, Finset.mem_insert, Finset.mem_image] at ha hb
    rcases ha with rfl | ⟨x, hxK, rfl⟩
    · rcases hb with rfl | ⟨y, hyK, rfl⟩
      · exact (hab rfl).elim
      · exact joinK1_adj_none_some G y
    · rcases hb with rfl | ⟨y, hyK, rfl⟩
      · exact joinK1_adj_some_none G x
      · exact hS.clique hxK hyK (fun h => hab (congrArg some h))
  have hKplus_card : Kplus.card = K.card + 1 := by
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective K (Option.some_injective α)]
  -- Step 1: `2 * Xopt.card ≤ C.length = K.card + I.card`, so `Xopt.card < K.card`!
  have h2X_le : 2 * Xopt.card ≤ C.length := by
    let Sx := Xopt.image (cycSucc C)
    have hSx_sub : Sx ⊆ C.toFinset := by
      intro z hz; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
      exact List.mem_toFinset.mpr (cycSucc_mem (by omega) x)
    have hdisj_XSx : Disjoint Xopt Sx := by
      rw [Finset.disjoint_right]
      intro z hz hx
      obtain ⟨x, hxX, rfl⟩ := Finset.mem_image.mp hz
      exact hnoConsec x hxX hx
    have hSx_card : Sx.card = Xopt.card := by
      refine Finset.card_image_of_injOn (fun a ha b hb hab => ?_)
      have h1 := congrArg (cycPred C) hab
      rwa [cycPred_cycSucc hCnd (by omega) (List.mem_toFinset.mp (hXsub ha)),
        cycPred_cycSucc hCnd (by omega) (List.mem_toFinset.mp (hXsub hb))] at h1
    have hunion_sub : Xopt ∪ Sx ⊆ C.toFinset := Finset.union_subset hXsub hSx_sub
    have hle := Finset.card_le_card hunion_sub
    rw [Finset.card_union_of_disjoint hdisj_XSx, hSx_card, List.toFinset_card_of_nodup hCnd] at hle
    omega
  have hXopt_lt_K : Xopt.card < K.card := by
    have := hS.card_add; omega
  -- Step 2: Every vertex of `Yopt` lies in `I.image some` (2-line proof via `hXopt_lt_K`!!)!
  have hYopt_sub_I : Yopt ⊆ I.image some := by
    intro y hy
    cases y with
    | none =>
      -- `none` is adjacent to `some u₀`, contradicting `hYind`!
      exact (hYind (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hy)
        (Option.some_ne_none u₀) (joinK1_adj_some_none G u₀)).elim
    | some a =>
      rcases hS.mem_K_or_I a with haK | haI
      · -- If `some a ∈ Yopt` with `a ∈ K`, then `Kplus.erase (some a) ⊆ Xopt`, so `K.card ≤ Xopt.card`, contradiction!
        have hsub : Kplus.erase (some a) ⊆ Xopt := by
          intro z hz
          have hne : z ≠ some a := (Finset.mem_erase.mp hz).1
          have hzK : z ∈ Kplus := (Finset.mem_erase.mp hz).2
          have haKp : some a ∈ Kplus := Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a, haK, rfl⟩)
          exact hclosed (some a) (Finset.mem_insert_of_mem hy) z (hKplus_clique haKp hzK hne.symm)
        have haKp : some a ∈ Kplus := Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a, haK, rfl⟩)
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem haKp, hKplus_card] at hle
        omega
      · exact Finset.mem_image.mpr ⟨a, haI, rfl⟩
  -- Project `Y := insert u₀ (I.filter (fun u => some u ∈ Yopt))`!
  let Y : Finset α := insert u₀ (I.filter (fun u => some u ∈ Yopt))
  have hYI : Y ⊆ I := Finset.insert_subset hu₀I (Finset.filter_subset _ I)
  have hu₀Y : u₀ ∈ Y := Finset.mem_insert_self u₀ _
  have hY_iff : ∀ u : α, u ∈ Y ↔ some u ∈ insert (some u₀) Yopt := by
    intro u
    simp only [Y, Finset.mem_insert, Finset.mem_filter, Option.some.injEq]
    constructor
    · rintro (rfl | ⟨_, huY⟩)
      · exact Or.inl rfl
      · exact Or.inr huY
    · rintro (rfl | huY)
      · exact Or.inl rfl
      · obtain ⟨a, haI, haeq⟩ := Finset.mem_image.mp (hYopt_sub_I huY)
        exact Or.inr ⟨Option.some.inj haeq ▸ haI, huY⟩
  have hYcard : Y.card = Yopt.card + 1 := by
    have hnot : some u₀ ∉ Yopt := fun h => hvC (List.mem_toFinset.mp (hYsub h))
    have hbij : Y.card = (insert (some u₀) Yopt).card := by
      refine Finset.card_bij (fun u _ => some u)
        (fun u hu => (hY_iff u).mp hu)
        (fun a _ b _ hab => Option.some.inj hab)
        (fun z hz => ?_)
      rcases Finset.mem_insert.mp hz with rfl | hzY
      · exact ⟨u₀, hu₀Y, rfl⟩
      · obtain ⟨a, haI, rfl⟩ := Finset.mem_image.mp (hYopt_sub_I hzY)
        exact ⟨a, (hY_iff a).mpr hz, rfl⟩
    rw [hbij, Finset.card_insert_of_notMem hnot]
  -- Characterize `Xopt = insert none ((splitNbhdK G K Y).image some)`!
  set X := splitNbhdK G K Y
  have hXopt_eq : Xopt = insert none (X.image some) := by
    ext z
    simp only [Finset.mem_insert, Finset.mem_image]
    constructor
    · intro hz
      obtain ⟨w, hw, hwz⟩ := mem_hopX_succ.mp hz
      cases z with
      | none => exact Or.inl rfl
      | some x =>
        refine Or.inr ⟨x, ?_, rfl⟩
        -- Since `w ∈ insert (some u₀) Yopt`, `w = some u` for some `u ∈ Y`!
        have hw_some : ∃ u ∈ Y, w = some u := by
          rcases Finset.mem_insert.mp hw with rfl | hwY
          · exact ⟨u₀, hu₀Y, rfl⟩
          · obtain ⟨u, huI, rfl⟩ := Finset.mem_image.mp (hYopt_sub_I hwY)
            exact ⟨u, (hY_iff u).mpr hw, rfl⟩
        obtain ⟨u, huY, rfl⟩ := hw_some
        have hux : G.Adj u x := hwz
        have hxK : x ∈ K := (hS.mem_K_or_I x).resolve_right (fun hxI => hS.indep (hYI huY) hxI hux.ne hux)
        exact mem_splitNbhdK.mpr ⟨hxK, u, huY, hux⟩
    · rintro (rfl | ⟨x, hxX, rfl⟩)
      · exact hclosed (some u₀) (Finset.mem_insert_self _ _) none (joinK1_adj_some_none G u₀)
      · obtain ⟨_, u, huY, hux⟩ := mem_splitNbhdK.mp hxX
        exact hclosed (some u) ((hY_iff u).mp huY) (some x) hux
  have hXopt_card : Xopt.card = X.card + 1 := by
    rw [hXopt_eq, Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective X (Option.some_injective α)]
  -- Step 3: 5-line Finset inclusion-exclusion on `L := Xopt.image (cycSucc C)` and `R := Xopt.image (cycPred C)`!
  let Lset := Xopt.image (cycSucc C)
  let Rset := Xopt.image (cycPred C)
  have hLcard_eq : Lset.card = Xopt.card := by
    have hnot : some u₀ ∉ Lset := fun h => by
      obtain ⟨x, _, hxv⟩ := Finset.mem_image.mp h
      exact hvC (hxv ▸ cycSucc_mem (by omega) x)
    change (insert (some u₀) Lset).card = Xopt.card + 1 at hL_card
    rw [Finset.card_insert_of_notMem hnot] at hL_card; omega
  have hRcard_eq : Rset.card = Xopt.card := by
    have hnot : some u₀ ∉ Rset := fun h => by
      obtain ⟨x, _, hxv⟩ := Finset.mem_image.mp h
      exact hvC (hxv ▸ cycPred_mem (by omega) x)
    change (insert (some u₀) Rset).card = Xopt.card + 1 at hR_card
    rw [Finset.card_insert_of_notMem hnot] at hR_card; omega
  -- `Lset ∩ Rset ⊆ Yopt` via `split_hopY_stabilizes`!
  have hLR_inter_sub : Lset ∩ Rset ⊆ Yopt := by
    intro w hw
    obtain ⟨x₁, hx₁, h1⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hw).1
    obtain ⟨x₂, hx₂, h2⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hw).2
    have hwC : w ∈ C := h1 ▸ cycSucc_mem (by omega) x₁
    have hp : cycPred C w ∈ Xopt := by
      rw [← h1, cycPred_cycSucc hCnd (by omega) (List.mem_toFinset.mp (hXsub hx₁))]
      exact hx₁
    have hs : cycSucc C w ∈ Xopt := by
      rw [← h2, cycSucc_cycPred hCnd (by omega) (List.mem_toFinset.mp (hXsub hx₂))]
      exact hx₂
    change w ∈ hopY H C (some u₀) C.length
    rw [← split_hopY_stabilizes H C (some u₀)]
    exact mem_hopY_succ.mpr ⟨hwC, hp, hs⟩
  have hLR_union_ge : 2 * Xopt.card ≤ (Lset ∪ Rset).card + Yopt.card := by
    have h1 := Finset.card_union_add_card_inter Lset Rset
    have h2 : (Lset ∩ Rset).card ≤ Yopt.card := Finset.card_le_card hLR_inter_sub
    omega
  -- At most 1 vertex of `Lset` lies in the clique `Kplus`, and at most 1 vertex of `Rset` lies in `Kplus`!
  have hL_inter_K : (Lset ∩ Kplus).card ≤ 1 := by
    by_contra hgt
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (Lset ∩ Kplus).card)
    exact hL_ind (Finset.mem_insert_of_mem (Finset.mem_inter.mp ha).1)
      (Finset.mem_insert_of_mem (Finset.mem_inter.mp hb).1) hab
      (hKplus_clique (Finset.mem_inter.mp ha).2 (Finset.mem_inter.mp hb).2 hab)
  have hR_inter_K : (Rset ∩ Kplus).card ≤ 1 := by
    by_contra hgt
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (Rset ∩ Kplus).card)
    exact hR_ind (Finset.mem_insert_of_mem (Finset.mem_inter.mp ha).1)
      (Finset.mem_insert_of_mem (Finset.mem_inter.mp hb).1) hab
      (hKplus_clique (Finset.mem_inter.mp ha).2 (Finset.mem_inter.mp hb).2 hab)
  have hLR_inter_K : ((Lset ∪ Rset) ∩ Kplus).card ≤ 2 := by
    have heq : (Lset ∪ Rset) ∩ Kplus = (Lset ∩ Kplus) ∪ (Rset ∩ Kplus) := Finset.union_inter_distrib_right _ _ _
    rw [heq]
    have hle := Finset.card_union_le (Lset ∩ Kplus) (Rset ∩ Kplus)
    omega
  -- Every vertex of `(Lset ∪ Rset) \ Kplus` lies in `(I.erase u₀).image some`!
  have hLR_sdiff_sub : (Lset ∪ Rset) \ Kplus ⊆ (I.erase u₀).image some := by
    intro w hw
    have hwLR : w ∈ Lset ∪ Rset := (Finset.mem_sdiff.mp hw).1
    have hwNK : w ∉ Kplus := (Finset.mem_sdiff.mp hw).2
    have hwC : w ∈ C := by
      rcases Finset.mem_union.mp hwLR with hL | hR
      · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hL; exact cycSucc_mem (by omega) x
      · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hR; exact cycPred_mem (by omega) x
    cases w with
    | none => exact (hwNK (Finset.mem_insert_self none _)).elim
    | some a =>
      have haI : a ∈ I := (hS.mem_K_or_I a).resolve_left (fun haK =>
        hwNK (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a, haK, rfl⟩)))
      have hane : a ≠ u₀ := fun h => hvC (h ▸ hwC)
      exact Finset.mem_image.mpr ⟨a, Finset.mem_erase.mpr ⟨hane, haI⟩, rfl⟩
  have hLR_sdiff_le : ((Lset ∪ Rset) \ Kplus).card ≤ I.card - 1 := by
    calc ((Lset ∪ Rset) \ Kplus).card
        ≤ ((I.erase u₀).image some).card := Finset.card_le_card hLR_sdiff_sub
      _ = (I.erase u₀).card := Finset.card_image_of_injective _ (Option.some_injective α)
      _ = I.card - 1 := Finset.card_erase_of_mem hu₀I
  have hpart_LR : ((Lset ∪ Rset) \ Kplus).card + ((Lset ∪ Rset) ∩ Kplus).card = (Lset ∪ Rset).card :=
    Finset.card_sdiff_add_card_inter (Lset ∪ Rset) Kplus
  refine ⟨Y, hYI, hu₀Y, ?_, ?_⟩
  · change X.card < K.card; omega
  · change 2 * X.card + 2 ≤ I.card + Y.card; omega

/-! ### Section 6: Master Minimal-Obstruction Theorem & All-`κ` Headline Theorems -/

/-- **Master Vertex-Minimal Split-Graph Obstruction Theorem (All `κ ≥ 1`)**:
If `G = (K, I)` is a vertex-minimal non-traceable WOWII #199 split graph (minimal `Fintype.card`),
then `4 ≤ k`, `2 * k ≤ K.card`, `k + 3 ≤ I.card`, `I.card < K.card`, AND there exists `Y ⊆ I`
with `X := splitNbhdK G K Y` satisfying ALL structural bounds simultaneously — in particular
`K.card + 3 * X.card + 5 ≤ 4 * I.card` and `5 * k + 5 ≤ 4 * I.card`! -/
theorem split_minimal_obstruction
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    {G : SimpleGraph α} {K I : Finset α} (hS : IsSplitGraph G K I)
    (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hnoham : ¬HasHamiltonianPath G)
    (hmin : ∀ (S : Set α) [Fintype ↥S] [DecidableEq ↥S] [Nontrivial ↥S]
      (K' I' : Finset ↥S),
      IsSplitGraph (G.induce S) K' I' → (G.induce S).Connected →
      Fintype.card ↥S < Fintype.card α → I'.card ≤ I.card →
      vertexConnectivity G ≤ vertexConnectivity (G.induce S) →
      largestInducedTreeSize (G.induce S) ≤ vertexConnectivity G + 2 →
      HasHamiltonianPath (G.induce S)) :
    let k := vertexConnectivity G
    4 ≤ k ∧ 2 * k ≤ K.card ∧ k + 3 ≤ I.card ∧ I.card < K.card ∧
    2 * I.card ≤ K.card + 2 * k + 1 ∧
    ∃ Y ⊆ I,
      let X := splitNbhdK G K Y
      1 ≤ Y.card ∧ k ≤ X.card ∧ Y.card ≤ X.card ∧ X.card < K.card ∧
      K.card - X.card + 1 ≤ 2 * (I.card - Y.card) ∧
      2 * X.card + 2 ≤ I.card + Y.card ∧
      K.card + 3 * X.card + 5 ≤ 4 * I.card ∧
      5 * k + 5 ≤ 4 * I.card := by
  classical
  set k := vertexConnectivity G
  have hk1 : 1 ≤ k := one_le_vertexConnectivity_of_connected hconn
  have htree : largestInducedTreeSize G ≤ k + 2 := by omega
  have hk4 : 4 ≤ k := by
    by_contra hle
    exact hnoham (split_wow199_of_vertexConnectivity_le_three G hS hconn hκ (by omega))
  have hK2k : 2 * k ≤ K.card := by
    by_contra hlt
    exact hnoham (split_wow199_of_card_clique_lt_two_mul G hS hconn hκ (by omega))
  -- Clean ordering: (1) `I.card ≥ 2`, (2) `I.card < K.card`, (3) `split_twoHall_reduction` gives `N_K(I) = K`,
  -- (4) `α(G) ≤ I.card`, so Bigalke–Jung gives `k + 3 ≤ I.card`!
  have hI2 : 2 ≤ I.card := by
    by_contra hlt
    -- If `I.card ≤ 1`, every independent set has size `≤ 2 ≤ k + 2`, so Bigalke–Jung closes it!
    refine hnoham (wow199_traceable_of_alpha_le_kappa_add_two G (by omega) hκ (fun J hJind => ?_))
    have hJK : (J ∩ K).card ≤ 1 := by
      by_contra hgt
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (J ∩ K).card)
      exact hJind (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp hb).1 hab
        (hS.clique (Finset.mem_inter.mp ha).2 (Finset.mem_inter.mp hb).2 hab)
    have hJeq : J = (J ∩ K) ∪ (J ∩ I) := by
      ext v; simp only [Finset.mem_union, Finset.mem_inter]
      exact ⟨fun hv => (hS.mem_K_or_I v).imp (And.intro hv) (And.intro hv),
        fun h => h.elim And.left And.left⟩
    have hle1 : J.card ≤ (J ∩ K).card + (J ∩ I).card := by
      calc J.card = ((J ∩ K) ∪ (J ∩ I)).card := congrArg Finset.card hJeq
        _ ≤ (J ∩ K).card + (J ∩ I).card := Finset.card_union_le _ _
    have hle2 : (J ∩ I).card ≤ I.card := Finset.card_le_card Finset.inter_subset_right
    omega
  have hdegI : ∀ u ∈ I, k ≤ (K.filter (G.Adj u)).card :=
    fun u hu => split_vertexConnectivity_le_deg hS hI2 hu
  have hplot_full := split_plotkin_bound hS hk1 htree hdegI
  have hIK : I.card < K.card := by
    have hle : I.card ≤ K.card := by omega
    by_contra hge
    have heq : I.card = K.card := by omega
    exact hnoham (split_wow199_of_card_indep_eq_card_clique G hS hconn hκ heq)
  obtain ⟨hNKI, h2Hall⟩ := split_twoHall_reduction hS hconn hκ hI2 hIK hnoham hmin
  -- Now prove `∀ J, G.IsIndepSet J → J.card ≤ I.card` (since `N_K(I) = K`, no `x ∈ K` is non-adjacent to all of `I`)!
  have hα_le_I : ∀ J : Finset α, G.IsIndepSet (J : Set α) → J.card ≤ I.card := by
    intro J hJind
    have hJK : (J ∩ K).card ≤ 1 := by
      by_contra hgt
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (J ∩ K).card)
      exact hJind (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp hb).1 hab
        (hS.clique (Finset.mem_inter.mp ha).2 (Finset.mem_inter.mp hb).2 hab)
    have hJeq : J = (J ∩ K) ∪ (J ∩ I) := by
      ext v; simp only [Finset.mem_union, Finset.mem_inter]
      exact ⟨fun hv => (hS.mem_K_or_I v).imp (And.intro hv) (And.intro hv),
        fun h => h.elim And.left And.left⟩
    have hle1 : J.card ≤ (J ∩ K).card + (J ∩ I).card := by
      calc J.card = ((J ∩ K) ∪ (J ∩ I)).card := congrArg Finset.card hJeq
        _ ≤ (J ∩ K).card + (J ∩ I).card := Finset.card_union_le _ _
    by_cases hJK0 : (J ∩ K).card = 0
    · have hle2 : (J ∩ I).card ≤ I.card := Finset.card_le_card Finset.inter_subset_right
      omega
    · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (J ∩ K).card)
      have hxJ : x ∈ J := (Finset.mem_inter.mp hx).1
      have hxK : x ∈ K := (Finset.mem_inter.mp hx).2
      -- Since `x ∈ K = splitNbhdK G K I`, `x` has some neighbor `u ∈ I`, so `u ∉ J ∩ I`!
      obtain ⟨_, u, huI, hux⟩ := mem_splitNbhdK.mp (hNKI.symm ▸ hxK)
      have hu_notJI : u ∉ J ∩ I := fun h =>
        hJind (Finset.mem_inter.mp h).1 hxJ hux.ne hux
      have hsub : J ∩ I ⊆ I.erase u := by
        intro v hv
        exact Finset.mem_erase.mpr ⟨fun h => hu_notJI (h ▸ hv), (Finset.mem_inter.mp hv).2⟩
      have hle2 : (J ∩ I).card ≤ I.card - 1 := by
        calc (J ∩ I).card ≤ (I.erase u).card := Finset.card_le_card hsub
          _ = I.card - 1 := Finset.card_erase_of_mem huI
      omega
  have hIge' : k + 3 ≤ I.card := by
    by_contra hle
    exact hnoham (wow199_traceable_of_alpha_le_kappa_add_two G (by omega) hκ
      (fun J hJind => le_trans (hα_le_I J hJind) (by omega)))
  -- Pick ANY `u₀ ∈ I` and obtain a Hamiltonian path of `G - u₀` via `hmin`!
  obtain ⟨u₀, hu₀I⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
  let S₀ : Set α := ((K ∪ I.erase u₀ : Finset α) : Set α)
  have hS₀eq : S₀ = ({u₀}ᶜ : Set α) := by
    ext v
    simp only [S₀, Finset.mem_coe, Finset.mem_union, Finset.mem_erase, Set.mem_compl_iff,
      Set.mem_singleton_iff]
    rcases hS.mem_K_or_I v with hvK | hvI
    · exact ⟨fun _ heq => hS.not_mem_I_of_mem_K hvK (heq ▸ hu₀I), fun _ => Or.inl hvK⟩
    · exact ⟨fun h => by rcases h with hK | ⟨hne', _⟩; exact (hS.not_mem_K_of_mem_I hvI hK).elim; exact hne',
        fun hne' => Or.inr ⟨hne', hvI⟩⟩
  obtain ⟨hS₀sub', hK₀sub_c, hI₀sub_c⟩ :=
    isSplitGraph_induce_union hS Finset.Subset.rfl (Finset.erase_subset u₀ I)
  let K₀sub : Finset ↥S₀ := Finset.univ.filter (fun v => v.1 ∈ K)
  let I₀sub : Finset ↥S₀ := Finset.univ.filter (fun v => v.1 ∈ I.erase u₀)
  have hS₀sub : IsSplitGraph (G.induce S₀) K₀sub I₀sub := hS₀sub'
  change K₀sub.card = K.card at hK₀sub_c
  change I₀sub.card = (I.erase u₀).card at hI₀sub_c
  have hS₀_card : Fintype.card ↥S₀ = K₀sub.card + I₀sub.card := hS₀sub.card_add.symm
  have hcard₀_lt : Fintype.card ↥S₀ < Fintype.card α := by
    have h2 := hS.card_add
    have h3 := Finset.card_erase_of_mem hu₀I
    omega
  have : Nontrivial ↥S₀ := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hdeg₀ : ∀ u ∈ I₀sub, k ≤ (K₀sub.filter ((G.induce S₀).Adj u)).card := by
    intro u hu
    have huI : u.1 ∈ I := Finset.mem_of_mem_erase (Finset.mem_filter.mp hu).2
    have hceq : (K₀sub.filter ((G.induce S₀).Adj u)).card = (K.filter (G.Adj u.1)).card := by
      refine Finset.card_bij (fun x _ => x.1)
        (fun x hx => Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2, (Finset.mem_filter.mp hx).2⟩)
        (fun a _ b _ hab => Subtype.ext hab)
        (fun y hy => ⟨⟨y, Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_filter.mp hy).1)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).1⟩,
            (Finset.mem_filter.mp hy).2⟩, rfl⟩)
    rw [hceq]; exact hdegI u.1 huI
  obtain ⟨hconn₀, hκ₀⟩ := split_connected_and_kappa_ge hS₀sub hk1 hdeg₀ (by omega)
  have hham_del : HasHamiltonianPath (G.induce ({u₀}ᶜ : Set α)) := by
    rw [← hS₀eq]
    exact hmin S₀ K₀sub I₀sub hS₀sub hconn₀ hcard₀_lt (by rw [hI₀sub_c]; exact Finset.card_le_card (Finset.erase_subset u₀ I)) hκ₀
      ((largestInducedTreeSize_induce_le G S₀).trans htree)
  -- Apply `split_woodall_segment_bound`!
  obtain ⟨Y, hYI, hu₀Y, hXlt, hseg⟩ := split_woodall_segment_bound hS hI2 hIK hnoham hu₀I hham_del
  set X := splitNbhdK G K Y
  have hY1 : 1 ≤ Y.card := Finset.card_pos.mpr ⟨u₀, hu₀Y⟩
  have hXk : k ≤ X.card := by
    have hsub : K.filter (G.Adj u₀) ⊆ X := fun x hx =>
      mem_splitNbhdK.mpr ⟨(Finset.mem_filter.mp hx).1, u₀, hu₀Y, (Finset.mem_filter.mp hx).2⟩
    exact le_trans (hdegI u₀ hu₀I) (Finset.card_le_card hsub)
  have hYleX : Y.card ≤ X.card := (split_wow199_universal_toughness hS hconn hκ Y hYI).2 hXlt
  have hYltI : Y.card < I.card := by omega
  have h2HY := h2Hall Y hYI hYltI
  change K.card - X.card + 1 ≤ 2 * (I.card - Y.card) at h2HY
  change 2 * X.card + 2 ≤ I.card + Y.card at hseg
  refine ⟨hk4, hK2k, hIge', hIK, by omega, Y, hYI, hY1, hXk, hYleX, hXlt, h2HY, hseg, ?_, ?_⟩
  · change K.card + 3 * X.card + 5 ≤ 4 * I.card; omega
  · omega

/-- **HEADLINE THEOREM A (All-`κ` Linear-Factor Split-Graph Traceability)**:
For **every** `κ(G) ≥ 1`, every connected split graph `G = (K, I)` satisfying WOWII Conjecture 199
(`largestInducedTreeSize G - 2 ≤ vertexConnectivity G`) and
`4 * I.card ≤ 5 * vertexConnectivity G + 4`
has a Hamiltonian path! -/
theorem split_wow199_of_card_indep_le_five_fourths
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) {K I : Finset α} (hS : IsSplitGraph G K I)
    (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hI : 4 * I.card ≤ 5 * vertexConnectivity G + 4) :
    HasHamiltonianPath G := by
  -- Strong induction on `n = Fintype.card α` over the SAME universe `u`!
  suffices h : ∀ (n : ℕ) {β : Type _} [Fintype β] [DecidableEq β] [Nontrivial β]
      (H : SimpleGraph β) (K' I' : Finset β),
      Fintype.card β = n → IsSplitGraph H K' I' → H.Connected →
      largestInducedTreeSize H - 2 ≤ vertexConnectivity H →
      4 * I'.card ≤ 5 * vertexConnectivity H + 4 →
      HasHamiltonianPath H from
    h (Fintype.card α) G K I rfl hS hconn hκ hI
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro β _ _ _ H K' I' hcard hS' hconn' hκ' hI'
    by_contra hnoham
    have hmin : ∀ (S : Set β) [Fintype ↥S] [DecidableEq ↥S] [Nontrivial ↥S]
        (Ks Is : Finset ↥S),
        IsSplitGraph (H.induce S) Ks Is → (H.induce S).Connected →
        Fintype.card ↥S < Fintype.card β → Is.card ≤ I'.card →
        vertexConnectivity H ≤ vertexConnectivity (H.induce S) →
        largestInducedTreeSize (H.induce S) ≤ vertexConnectivity H + 2 →
        HasHamiltonianPath (H.induce S) := by
      intro S _ _ _ Ks Is hSsub hconn_sub hlt hIle hκ_sub htree_sub
      exact ih (Fintype.card ↥S) (by omega) (H.induce S) Ks Is rfl hSsub hconn_sub (by omega) (by omega)
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h54⟩ :=
      split_minimal_obstruction hS' hconn' hκ' hnoham hmin
    omega

/-- **HEADLINE THEOREM B (Unconditional `|I| ≤ κ(G) + 3` Split-Graph Traceability, All `κ ≥ 1`)**:
For **every** `κ(G) ≥ 1` (including `κ = 4, 5, 6, 7`), every connected split graph `G = (K, I)`
satisfying WOWII Conjecture 199 (`largestInducedTreeSize G - 2 ≤ vertexConnectivity G`) and
`I.card ≤ vertexConnectivity G + 3` has a Hamiltonian path! -/
theorem split_wow199_of_card_indep_le_kappa_add_three
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) {K I : Finset α} (hS : IsSplitGraph G K I)
    (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hI : I.card ≤ vertexConnectivity G + 3) :
    HasHamiltonianPath G := by
  suffices h : ∀ (n : ℕ) {β : Type _} [Fintype β] [DecidableEq β] [Nontrivial β]
      (H : SimpleGraph β) (K' I' : Finset β),
      Fintype.card β = n → IsSplitGraph H K' I' → H.Connected →
      largestInducedTreeSize H - 2 ≤ vertexConnectivity H →
      I'.card ≤ vertexConnectivity H + 3 →
      HasHamiltonianPath H from
    h (Fintype.card α) G K I rfl hS hconn hκ hI
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro β _ _ _ H K' I' hcard hS' hconn' hκ' hI'
    classical
    by_contra hnoham
    have hmin : ∀ (S : Set β) [Fintype ↥S] [DecidableEq ↥S] [Nontrivial ↥S]
        (Ks Is : Finset ↥S),
        IsSplitGraph (H.induce S) Ks Is → (H.induce S).Connected →
        Fintype.card ↥S < Fintype.card β → Is.card ≤ I'.card →
        vertexConnectivity H ≤ vertexConnectivity (H.induce S) →
        largestInducedTreeSize (H.induce S) ≤ vertexConnectivity H + 2 →
        HasHamiltonianPath (H.induce S) := by
      intro S _ _ _ Ks Is hSsub hconn_sub hlt hIle hκ_sub htree_sub
      exact ih (Fintype.card ↥S) (by omega) (H.induce S) Ks Is rfl hSsub hconn_sub (by omega) (by omega)
    set k := vertexConnectivity H
    obtain ⟨hk4, hK2k, hIge, hIK, _, Y, hYI, hY1, hXk, hYleX, hXlt, h2HY, hseg, hK3X, h54⟩ :=
      split_minimal_obstruction hS' hconn' hκ' hnoham hmin
    have hIeq : I'.card = k + 3 := by omega
    have hk_le7 : k ≤ 7 := by omega
    set X := splitNbhdK H K' Y
    have hXsub : X ⊆ K' := splitNbhdK_subset H K' Y
    have htree : largestInducedTreeSize H ≤ k + 2 := by omega
    have hdegI : ∀ u ∈ I', k ≤ (K'.filter (H.Adj u)).card :=
      fun u hu => split_vertexConnectivity_le_deg hS' (by omega) hu
    have hdegK : ∀ x ∈ K', (I'.filter (H.Adj x)).card ≤ k + 1 :=
      fun x hx => split_star_bound hS' htree hx
    -- From `K'.card + 3 * X.card + 5 ≤ 4 * (k + 3) = 4 * k + 12`, `K'.card ≥ 2 * k`, `X.card ≥ k`,
    -- `2 * X.card + 2 ≤ k + 3 + Y.card`, `Y.card ≤ X.card`, and `K'.card - X.card + 1 ≤ 2 * (k + 3 - Y.card)`,
    -- splitting on `X.card = k` vs `X.card ≥ k + 1` leaves three finite regimes:
    --   Subcase 1a (`X.card = k`, `Y.card = k`): ruled out by two-line cancellation + edge count on `I' \ Y`;
    --   Subcase 1b (`X.card = k`, `Y.card = k - 1`, `4 ≤ k ≤ 7`): ruled out by `d_H ≤ 1` set theory on `I' \ Y`;
    --   Case 2 (`k = 4`, `K'.card = 8`, `X.card = Y.card = 5`): ruled out by zero-slack edge count + Hamming forcing.
    set Z := I' \ Y
    set P := K' \ X
    have hZcard : Z.card = I'.card - Y.card := Finset.card_sdiff_of_subset hYI
    have hPcard : P.card = K'.card - X.card := Finset.card_sdiff_of_subset hXsub
    have hZdisj : Disjoint Y Z := Finset.disjoint_sdiff
    have hPdisj : Disjoint X P := Finset.disjoint_sdiff
    have hYZ_eq : Y ∪ Z = I' := Finset.union_sdiff_of_subset hYI
    have hXP_eq : X ∪ P = K' := Finset.union_sdiff_of_subset hXsub
    -- Any `x' ∈ P` has NO neighbors in `Y`.
    have hP_noY : ∀ x' ∈ P, ∀ u ∈ Y, ¬H.Adj x' u := fun x' hx' u hu hadj =>
      (Finset.mem_sdiff.mp hx').2 (mem_splitNbhdK.mpr ⟨(Finset.mem_sdiff.mp hx').1, u, hu, hadj.symm⟩)
    -- Case split: `X.card = k` vs `k + 1 ≤ X.card`!
    by_cases hXeqk : X.card = k
    · -- Then `Y.card ∈ {k - 1, k}` (since `2 * k + 2 ≤ k + 3 + Y.card` and `Y.card ≤ k`).
      by_cases hYeqk : Y.card = k
      · -- Subcase 1a: `X.card = k, Y.card = k`: every `u ∈ Y` sees ALL of `X`, so `d_Y(y) = k` for all `y ∈ X`.
        -- By `split_wow199_twoLine_cancellation`, every `x' ∈ P` has `d_I(x') ≤ 1`!
        have hP_deg1 : ∀ x' ∈ P, (I'.filter (H.Adj x')).card ≤ 1 := by
          intro x' hx'
          obtain ⟨y, hyX⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
          have hdy : (Y.filter (H.Adj y)).card = k := by
            have hsub : Y.filter (H.Adj y) = Y := by
              ext u; simp only [Finset.mem_filter, and_iff_left_iff_imp]
              intro huY
              -- `K'.filter (H.Adj u) ⊆ X` has card `≥ k = X.card`, so equals `X`!
              have hsubX : K'.filter (H.Adj u) ⊆ X := fun x hx =>
                mem_splitNbhdK.mpr ⟨(Finset.mem_filter.mp hx).1, u, huY, (Finset.mem_filter.mp hx).2⟩
              have heqX : K'.filter (H.Adj u) = X :=
                Finset.eq_of_subset_of_card_le hsubX (by have := hdegI u (hYI huY); omega)
              exact (Finset.mem_filter.mp (heqX.symm ▸ hyX)).2.symm
            rw [hsub]; exact hYeqk
          have hcan := split_wow199_twoLine_cancellation hS' htree hYI hyX
            (Finset.mem_sdiff.mp hx').1 (Finset.mem_sdiff.mp hx').2
          omega
        -- Count edges incident to `Z = I' \ Y` (`|Z| = 3`, needs `≥ 3 * k` edges!):
        -- Every `y ∈ X` has `d_Z(y) ≤ 1`, and every `x' ∈ P` has `d_Z(x') ≤ 1`, total `≤ K'.card ≤ k + 5`!
        have hZ_lb : Z.card * k ≤ ∑ x ∈ K', (Z.filter (H.Adj x)).card := by
          rw [split_sum_deg_eq H K' Z]
          calc Z.card * k = ∑ _u ∈ Z, k := by simp
            _ ≤ ∑ u ∈ Z, (K'.filter (H.Adj u)).card :=
              Finset.sum_le_sum (fun u hu => hdegI u (Finset.mem_sdiff.mp hu).1)
        have hZ_ub : ∑ x ∈ K', (Z.filter (H.Adj x)).card ≤ K'.card := by
          calc ∑ x ∈ K', (Z.filter (H.Adj x)).card
              ≤ ∑ _x ∈ K', 1 := Finset.sum_le_sum (fun x hxK => ?_)
            _ = K'.card := by simp
          by_cases hxX : x ∈ X
          · have hdy : (Y.filter (H.Adj x)).card = k := by
              have hsub : Y.filter (H.Adj x) = Y := by
                ext u; simp only [Finset.mem_filter, and_iff_left_iff_imp]
                intro huY
                have hsubX : K'.filter (H.Adj u) ⊆ X := fun w hw =>
                  mem_splitNbhdK.mpr ⟨(Finset.mem_filter.mp hw).1, u, huY, (Finset.mem_filter.mp hw).2⟩
                have heqX : K'.filter (H.Adj u) = X :=
                  Finset.eq_of_subset_of_card_le hsubX (by have := hdegI u (hYI huY); omega)
                exact (Finset.mem_filter.mp (heqX.symm ▸ hxX)).2.symm
              rw [hsub]; exact hYeqk
            have hpart : (Y.filter (H.Adj x)).card + (Z.filter (H.Adj x)).card = (I'.filter (H.Adj x)).card := by
              rw [← Finset.card_union_of_disjoint (hZdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
                ← Finset.filter_union, hYZ_eq]
            have := hdegK x hxK
            omega
          · exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset))
              (hP_deg1 x (Finset.mem_sdiff.mpr ⟨hxK, hxX⟩))
        rw [show Z.card = 3 by omega] at hZ_lb
        omega
      · -- Subcase 1b: `X.card = k, Y.card = k - 1, Z.card = 4, P.card ≤ 7 < 2 * k`!
        have hYeq : Y.card = k - 1 := by omega
        have hZ4 : Z.card = 4 := by omega
        have hPle7 : P.card ≤ 7 := by omega
        -- Every `y ∈ X` is adjacent to ALL of `Y` (since every `u ∈ Y` has `N_K(u) = X`)!
        have hX_allY : ∀ y ∈ X, ∀ u ∈ Y, H.Adj y u := by
          intro y hyX u huY
          have hsubX : K'.filter (H.Adj u) ⊆ X := fun w hw =>
            mem_splitNbhdK.mpr ⟨(Finset.mem_filter.mp hw).1, u, huY, (Finset.mem_filter.mp hw).2⟩
          have heqX : K'.filter (H.Adj u) = X :=
            Finset.eq_of_subset_of_card_le hsubX (by have := hdegI u (hYI huY); omega)
          exact (Finset.mem_filter.mp (heqX.symm ▸ hyX)).2.symm
        -- Hence for every `y ∈ X`: `|Z.filter (H.Adj y)| ≤ 2`, AND for every `x' ∈ P`,
        -- `|Z.filter (H.Adj y) △ Z.filter (H.Adj x')| ≤ 1`!
        have hX_degZ : ∀ y ∈ X, (Z.filter (H.Adj y)).card ≤ 2 := by
          intro y hyX
          have hdy : (Y.filter (H.Adj y)).card = k - 1 := by
            have heq : Y.filter (H.Adj y) = Y := Finset.filter_eq_self.mpr (hX_allY y hyX)
            rw [heq, hYeq]
          have hpart : (Y.filter (H.Adj y)).card + (Z.filter (H.Adj y)).card = (I'.filter (H.Adj y)).card := by
            rw [← Finset.card_union_of_disjoint (hZdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
              ← Finset.filter_union, hYZ_eq]
          have := hdegK y (hXsub hyX)
          omega
        have hXP_sd1 : ∀ y ∈ X, ∀ x' ∈ P,
            ((Z.filter (H.Adj y)) \ (Z.filter (H.Adj x'))).card +
            ((Z.filter (H.Adj x')) \ (Z.filter (H.Adj y))).card ≤ 1 := by
          intro y hyX x' hx'P
          have hyK : y ∈ K' := hXsub hyX
          have hx'K : x' ∈ K' := (Finset.mem_sdiff.mp hx'P).1
          have hyx' : y ≠ x' := fun h => (Finset.mem_sdiff.mp hx'P).2 (h ▸ hyX)
          have hsd := split_symmDiff_bound hS' htree hyK hx'K hyx'
          -- Decompose `N_I(y) \ N_I(x') = Y ∪ (N_Z(y) \ N_Z(x'))` (disjoint)!
          have hY_in_sd : Y ⊆ (I'.filter (H.Adj y)) \ (I'.filter (H.Adj x')) := fun u hu =>
            Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hYI hu, hX_allY y hyX u hu⟩,
              fun h => hP_noY x' hx'P u hu (Finset.mem_filter.mp h).2⟩
          have hZ1_in_sd : (Z.filter (H.Adj y)) \ (Z.filter (H.Adj x')) ⊆
              (I'.filter (H.Adj y)) \ (I'.filter (H.Adj x')) := fun u hu => by
            have h1 := Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1
            have h2 := (Finset.mem_sdiff.mp hu).2
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp h1.1).1, h1.2⟩,
              fun h => h2 (Finset.mem_filter.mpr ⟨h1.1, (Finset.mem_filter.mp h).2⟩)⟩
          have hZ2_in_sd : (Z.filter (H.Adj x')) \ (Z.filter (H.Adj y)) ⊆
              (I'.filter (H.Adj x')) \ (I'.filter (H.Adj y)) := fun u hu => by
            have h1 := Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1
            have h2 := (Finset.mem_sdiff.mp hu).2
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp h1.1).1, h1.2⟩,
              fun h => h2 (Finset.mem_filter.mpr ⟨h1.1, (Finset.mem_filter.mp h).2⟩)⟩
          have hdisj_YZ1 : Disjoint Y ((Z.filter (H.Adj y)) \ (Z.filter (H.Adj x'))) :=
            hZdisj.mono Finset.Subset.rfl (Finset.Subset.trans Finset.sdiff_subset (Finset.filter_subset _ Z))
          have hcard1 : Y.card + ((Z.filter (H.Adj y)) \ (Z.filter (H.Adj x'))).card ≤
              ((I'.filter (H.Adj y)) \ (I'.filter (H.Adj x'))).card := by
            rw [← Finset.card_union_of_disjoint hdisj_YZ1]
            exact Finset.card_le_card (Finset.union_subset hY_in_sd hZ1_in_sd)
          have hcard2 := Finset.card_le_card hZ2_in_sd
          omega
        -- Split into two pure set-theory subcases on `{Z.filter (H.Adj y) | y ∈ X}`!
        obtain ⟨y₀, hy₀X⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
        let T0 := Z.filter (H.Adj y₀)
        by_cases hall_eq : ∀ y ∈ X, Z.filter (H.Adj y) = T0
        · -- Subcase 1b-i: ALL `y ∈ X` have identical `Z`-neighborhood `T0` (`|T0| ≤ 2`, so `|Z \ T0| ≥ 2`)!
          have hZT0_ge2 : 2 ≤ (Z \ T0).card := by
            rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ Z)]
            have := hX_degZ y₀ hy₀X
            omega
          obtain ⟨u₁, hu₁, u₂, hu₂, hu12⟩ := Finset.one_lt_card.mp (by omega : 1 < (Z \ T0).card)
          have hu1Z : u₁ ∈ Z := (Finset.mem_sdiff.mp hu₁).1
          have hu2Z : u₂ ∈ Z := (Finset.mem_sdiff.mp hu₂).1
          have hu1NT : u₁ ∉ T0 := (Finset.mem_sdiff.mp hu₁).2
          have hu2NT : u₂ ∉ T0 := (Finset.mem_sdiff.mp hu₂).2
          -- Neither `u₁` nor `u₂` has ANY neighbor in `X`, so ALL their `≥ k` neighbors lie in `P`!
          have hu1P : k ≤ (P.filter (H.Adj u₁)).card := by
            have heq : P.filter (H.Adj u₁) = K'.filter (H.Adj u₁) := by
              ext x; simp only [Finset.mem_filter, P, Finset.mem_sdiff]
              refine ⟨fun ⟨⟨hxK, _⟩, h⟩ => ⟨hxK, h⟩, fun ⟨hxK, h⟩ => ⟨⟨hxK, fun hxX => ?_⟩, h⟩⟩
              have : u₁ ∈ Z.filter (H.Adj x) := Finset.mem_filter.mpr ⟨hu1Z, h.symm⟩
              rw [hall_eq x hxX] at this; exact hu1NT this
            rw [heq]; exact hdegI u₁ (Finset.mem_sdiff.mp hu1Z).1
          have hu2P : k ≤ (P.filter (H.Adj u₂)).card := by
            have heq : P.filter (H.Adj u₂) = K'.filter (H.Adj u₂) := by
              ext x; simp only [Finset.mem_filter, P, Finset.mem_sdiff]
              refine ⟨fun ⟨⟨hxK, _⟩, h⟩ => ⟨hxK, h⟩, fun ⟨hxK, h⟩ => ⟨⟨hxK, fun hxX => ?_⟩, h⟩⟩
              have : u₂ ∈ Z.filter (H.Adj x) := Finset.mem_filter.mpr ⟨hu2Z, h.symm⟩
              rw [hall_eq x hxX] at this; exact hu2NT this
            rw [heq]; exact hdegI u₂ (Finset.mem_sdiff.mp hu2Z).1
          -- No `x' ∈ P` can be adjacent to BOTH `u₁` and `u₂` (else `|N_Z(x') \ T0| ≥ 2`, contradicting `hXP_sd1`!)
          have hdisj12 : Disjoint (P.filter (H.Adj u₁)) (P.filter (H.Adj u₂)) := by
            rw [Finset.disjoint_left]
            intro x' hx1 hx2
            have hx'P : x' ∈ P := (Finset.mem_filter.mp hx1).1
            have h1 : H.Adj x' u₁ := (Finset.mem_filter.mp hx1).2.symm
            have h2 : H.Adj x' u₂ := (Finset.mem_filter.mp hx2).2.symm
            have hsd1 := hXP_sd1 y₀ hy₀X x' hx'P
            have hsub2 : ({u₁, u₂} : Finset β) ⊆ (Z.filter (H.Adj x')) \ T0 := by
              intro u hu
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl
              · exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hu1Z, h1⟩, hu1NT⟩
              · exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hu2Z, h2⟩, hu2NT⟩
            have hcard2 : 2 ≤ ((Z.filter (H.Adj x')) \ T0).card := by
              have := Finset.card_le_card hsub2
              rw [Finset.card_pair hu12] at this; exact this
            dsimp only [T0] at hcard2
            omega
          have hleP : (P.filter (H.Adj u₁)).card + (P.filter (H.Adj u₂)).card ≤ P.card := by
            rw [← Finset.card_union_of_disjoint hdisj12]
            exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ P) (Finset.filter_subset _ P))
          omega
        · -- Subcase 1b-ii: There exist `y₁, y₂ ∈ X` with `T1 := N_Z(y₁) ≠ N_Z(y₂) =: T2`!
          push Not at hall_eq
          obtain ⟨y₂, hy₂X, hneT⟩ := hall_eq
          let T1 := Z.filter (H.Adj y₀)
          let T2 := Z.filter (H.Adj y₂)
          -- Every `x' ∈ P` satisfies `N_Z(x') ⊆ T1 ∪ T2`!
          -- (Proof: if `u ∈ N_Z(x') \ (T1 ∪ T2)`, then `u ∈ N_Z(x') \ T1` AND `u ∈ N_Z(x') \ T2`;
          --  since `d_H(N_Z(x'), T1) ≤ 1` and `d_H(N_Z(x'), T2) ≤ 1`, this forces `N_Z(x') = insert u T1`
          --  AND `N_Z(x') = insert u T2`, hence `T1 = T2`, contradicting `hneT`!!)
          have hP_sub_U : ∀ x' ∈ P, Z.filter (H.Adj x') ⊆ T1 ∪ T2 := by
            intro x' hx'P u hu
            by_contra huNU
            have huNT1 : u ∉ T1 := fun h => huNU (Finset.mem_union_left T2 h)
            have huNT2 : u ∉ T2 := fun h => huNU (Finset.mem_union_right T1 h)
            have hsd1 := hXP_sd1 y₀ hy₀X x' hx'P
            have hsd2 := hXP_sd1 y₂ hy₂X x' hx'P
            change (T1 \ (Z.filter (H.Adj x'))).card + ((Z.filter (H.Adj x')) \ T1).card ≤ 1 at hsd1
            change (T2 \ (Z.filter (H.Adj x'))).card + ((Z.filter (H.Adj x')) \ T2).card ≤ 1 at hsd2
            have h1_pos : 1 ≤ ((Z.filter (H.Adj x')) \ T1).card :=
              Finset.card_pos.mpr ⟨u, Finset.mem_sdiff.mpr ⟨hu, huNT1⟩⟩
            have h2_pos : 1 ≤ ((Z.filter (H.Adj x')) \ T2).card :=
              Finset.card_pos.mpr ⟨u, Finset.mem_sdiff.mpr ⟨hu, huNT2⟩⟩
            have hT1_sub : T1 ⊆ Z.filter (H.Adj x') := by
              rw [← Finset.sdiff_eq_empty_iff_subset, ← Finset.card_eq_zero]; omega
            have hT2_sub : T2 ⊆ Z.filter (H.Adj x') := by
              rw [← Finset.sdiff_eq_empty_iff_subset, ← Finset.card_eq_zero]; omega
            have hsdiff1_eq : (Z.filter (H.Adj x')) \ T1 = {u} := by
              obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (by omega : ((Z.filter (H.Adj x')) \ T1).card = 1)
              have huin : u ∈ (Z.filter (H.Adj x')) \ T1 := Finset.mem_sdiff.mpr ⟨hu, huNT1⟩
              rw [hz] at huin ⊢; rw [Finset.mem_singleton.mp huin]
            have hsdiff2_eq : (Z.filter (H.Adj x')) \ T2 = {u} := by
              obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (by omega : ((Z.filter (H.Adj x')) \ T2).card = 1)
              have huin : u ∈ (Z.filter (H.Adj x')) \ T2 := Finset.mem_sdiff.mpr ⟨hu, huNT2⟩
              rw [hz] at huin ⊢; rw [Finset.mem_singleton.mp huin]
            -- Hence `T1 = (Z.filter (H.Adj x')).erase u = T2`, contradicting `hneT`!
            have hT1_eq : T1 = (Z.filter (H.Adj x')).erase u := by
              ext w
              simp only [Finset.mem_erase]
              constructor
              · intro hw; exact ⟨fun h => huNT1 (h ▸ hw), hT1_sub hw⟩
              · rintro ⟨hne_w, hwx'⟩
                by_contra hwNT1
                have : w ∈ (Z.filter (H.Adj x')) \ T1 := Finset.mem_sdiff.mpr ⟨hwx', hwNT1⟩
                rw [hsdiff1_eq, Finset.mem_singleton] at this
                exact hne_w this
            have hT2_eq : T2 = (Z.filter (H.Adj x')).erase u := by
              ext w
              simp only [Finset.mem_erase]
              constructor
              · intro hw; exact ⟨fun h => huNT2 (h ▸ hw), hT2_sub hw⟩
              · rintro ⟨hne_w, hwx'⟩
                by_contra hwNT2
                have : w ∈ (Z.filter (H.Adj x')) \ T2 := Finset.mem_sdiff.mpr ⟨hwx', hwNT2⟩
                rw [hsdiff2_eq, Finset.mem_singleton] at this
                exact hne_w this
            exact hneT (hT2_eq.trans hT1_eq.symm)
          -- Also `|T1 ∪ T2| ≤ 3`! Because `P` is nonempty (pick `x'₀ ∈ P`), so
          -- `d_H(T1, T2) ≤ d_H(T1, S') + d_H(S', T2) ≤ 2`, and `|T1|, |T2| ≤ 2`,
          -- while `2 * |T1 ∪ T2| = |T1| + |T2| + |T1 \ T2| + |T2 \ T1| ≤ 2 + 2 + 2 = 6`!!
          have hU_le3 : (T1 ∪ T2).card ≤ 3 := by
            obtain ⟨x'₀, hx'₀P⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
            let S0 := Z.filter (H.Adj x'₀)
            have hsd1 := hXP_sd1 y₀ hy₀X x'₀ hx'₀P
            have hsd2 := hXP_sd1 y₂ hy₂X x'₀ hx'₀P
            change (T1 \ S0).card + (S0 \ T1).card ≤ 1 at hsd1
            change (T2 \ S0).card + (S0 \ T2).card ≤ 1 at hsd2
            have htri1 : (T1 \ T2).card ≤ (T1 \ S0).card + (S0 \ T2).card := by
              have hsub : T1 \ T2 ⊆ (T1 \ S0) ∪ (S0 \ T2) := by
                intro w hw
                by_cases hwS : w ∈ S0
                · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwS, (Finset.mem_sdiff.mp hw).2⟩)
                · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hw).1, hwS⟩)
              exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
            have htri2 : (T2 \ T1).card ≤ (T2 \ S0).card + (S0 \ T1).card := by
              have hsub : T2 \ T1 ⊆ (T2 \ S0) ∪ (S0 \ T1) := by
                intro w hw
                by_cases hwS : w ∈ S0
                · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwS, (Finset.mem_sdiff.mp hw).2⟩)
                · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hw).1, hwS⟩)
              exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
            -- Identity: `2 * (T1 ∪ T2).card = T1.card + T2.card + (T1 \ T2).card + (T2 \ T1).card`!
            have hU1 : (T1 ∪ T2).card = T1.card + (T2 \ T1).card := by
              rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union]
            have hU2 : (T1 ∪ T2).card = T2.card + (T1 \ T2).card := by
              rw [Finset.union_comm, ← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
                Finset.union_sdiff_self_eq_union]
            have h1 : T1.card ≤ 2 := hX_degZ y₀ hy₀X
            have h2 : T2.card ≤ 2 := hX_degZ y₂ hy₂X
            omega
          -- Pick `u* ∈ Z \ (T1 ∪ T2)` (exists since `|Z| = 4 > 3 ≥ |T1 ∪ T2|`!):
          -- `u*` has NO neighbors in `P` (by `hP_sub_U`) AND is NOT adjacent to `y₀ ∈ X`, so `c(u*) ≤ k - 1 < k`!
          have hZ_sdiff_pos : 0 < (Z \ (T1 ∪ T2)).card := by
            have hsub : T1 ∪ T2 ⊆ Z := Finset.union_subset (Finset.filter_subset _ Z) (Finset.filter_subset _ Z)
            rw [Finset.card_sdiff_of_subset hsub]; omega
          obtain ⟨u_star, hu_star⟩ := Finset.card_pos.mp hZ_sdiff_pos
          have husZ : u_star ∈ Z := (Finset.mem_sdiff.mp hu_star).1
          have husNU : u_star ∉ T1 ∪ T2 := (Finset.mem_sdiff.mp hu_star).2
          have hsub_er : K'.filter (H.Adj u_star) ⊆ X.erase y₀ := by
            intro x hx
            have hxK : x ∈ K' := (Finset.mem_filter.mp hx).1
            have hux : H.Adj u_star x := (Finset.mem_filter.mp hx).2
            have hxX : x ∈ X := by
              by_contra hxNX
              have hxP : x ∈ P := Finset.mem_sdiff.mpr ⟨hxK, hxNX⟩
              exact husNU (hP_sub_U x hxP (Finset.mem_filter.mpr ⟨husZ, hux.symm⟩))
            have hxne : x ≠ y₀ := fun h =>
              husNU (Finset.mem_union_left T2 (Finset.mem_filter.mpr ⟨husZ, h ▸ hux.symm⟩))
            exact Finset.mem_erase.mpr ⟨hxne, hxX⟩
          have hcu_le : (K'.filter (H.Adj u_star)).card ≤ k - 1 := by
            calc (K'.filter (H.Adj u_star)).card
                ≤ (X.erase y₀).card := Finset.card_le_card hsub_er
              _ = X.card - 1 := Finset.card_erase_of_mem hy₀X
              _ = k - 1 := by omega
          have hcu_ge := hdegI u_star (Finset.mem_sdiff.mp husZ).1
          omega
    · -- Case 2: `k + 1 ≤ X.card`! From `K'.card + 3 * X.card + 5 ≤ 4 * k + 12`, `K'.card ≥ 2 * k`,
      -- `k ≥ 4`, this forces `k = 4, K'.card = 8, X.card = 5, Y.card = 5, P.card = 3, Z.card = 2`!
      have hk4eq : k = 4 := by omega
      have hK8 : K'.card = 8 := by omega
      have hX5 : X.card = 5 := by omega
      have hY5 : Y.card = 5 := by omega
      have hP3 : P.card = 3 := by omega
      have hZ2 : Z.card = 2 := by omega
      -- Every `x' ∈ P` has `d_I(x') ≤ 1` (by `split_wow199_twoLine_cancellation` summed over `X`:
      -- `∑ y ∈ X, (2 * d_Y(y) + d_I(x')) ≤ 5 * 9 = 45`, while `2 * ∑ y ∈ X, d_Y(y) ≥ 2 * 5 * 4 = 40`,
      -- so `5 * d_I(x') ≤ 5 => d_I(x') ≤ 1`!!)!
      have hP_deg1 : ∀ x' ∈ P, (I'.filter (H.Adj x')).card ≤ 1 := by
        intro x' hx'P
        have hsum_can : ∑ y ∈ X, (2 * (Y.filter (H.Adj y)).card + (I'.filter (H.Adj x')).card) ≤
            X.card * (2 * k + 1) := by
          calc ∑ y ∈ X, (2 * (Y.filter (H.Adj y)).card + (I'.filter (H.Adj x')).card)
              ≤ ∑ _y ∈ X, (2 * k + 1) := Finset.sum_le_sum (fun y hyX =>
                split_wow199_twoLine_cancellation hS' htree hYI hyX
                  (Finset.mem_sdiff.mp hx'P).1 (Finset.mem_sdiff.mp hx'P).2)
            _ = X.card * (2 * k + 1) := by simp
        have hsum_Y : Y.card * k ≤ ∑ y ∈ X, (Y.filter (H.Adj y)).card := by
          have h1 : ∑ y ∈ X, (Y.filter (H.Adj y)).card = ∑ y ∈ K', (Y.filter (H.Adj y)).card := by
            refine Finset.sum_subset hXsub (fun y hyK hyX => ?_)
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro u hu hyu; exact hyX (mem_splitNbhdK.mpr ⟨hyK, u, hu, hyu.symm⟩)
          rw [h1, split_sum_deg_eq H K' Y]
          calc Y.card * k = ∑ _u ∈ Y, k := by simp
            _ ≤ ∑ u ∈ Y, (K'.filter (H.Adj u)).card :=
              Finset.sum_le_sum (fun u hu => hdegI u (hYI hu))
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, hX5, hk4eq] at hsum_can
        rw [hY5, hk4eq] at hsum_Y
        omega
      -- Count total edges of `H` between `K'` and `I'`:
      -- `∑ u ∈ I', c(u) ≥ 7 * 4 = 28`, while `∑ x ∈ K', d_I(x) = ∑ x ∈ X, d_I(x) + ∑ x' ∈ P, d_I(x') ≤ 5*5 + 3*1 = 28`!
      -- EXACT ZERO SLACK!! So EVERY `y ∈ X` has `d_I(y) = 5`, EVERY `x' ∈ P` has `d_I(x') = 1`,
      -- and EVERY `u ∈ I'` has `c(u) = 4`!
      have htot_eq : ∑ u ∈ I', (K'.filter (H.Adj u)).card = ∑ x ∈ K', (I'.filter (H.Adj x)).card :=
        (split_sum_deg_eq H K' I').symm
      have htot_lb : 28 ≤ ∑ u ∈ I', (K'.filter (H.Adj u)).card := by
        calc 28 = I'.card * k := by rw [hIeq, hk4eq]
          _ = ∑ _u ∈ I', k := by simp
          _ ≤ ∑ u ∈ I', (K'.filter (H.Adj u)).card := Finset.sum_le_sum hdegI
      have htot_split : ∑ x ∈ K', (I'.filter (H.Adj x)).card =
          ∑ x ∈ X, (I'.filter (H.Adj x)).card + ∑ x' ∈ P, (I'.filter (H.Adj x')).card := by
        rw [← hXP_eq, Finset.sum_union hPdisj]
      have hX_ub : ∑ x ∈ X, (I'.filter (H.Adj x)).card ≤ 25 := by
        calc ∑ x ∈ X, (I'.filter (H.Adj x)).card
            ≤ ∑ _x ∈ X, (k + 1) := Finset.sum_le_sum (fun x hx => hdegK x (hXsub hx))
          _ = 25 := by simp [hX5, hk4eq]
      have hP_ub : ∑ x' ∈ P, (I'.filter (H.Adj x')).card ≤ 3 := by
        calc ∑ x' ∈ P, (I'.filter (H.Adj x')).card
            ≤ ∑ _x' ∈ P, 1 := Finset.sum_le_sum hP_deg1
          _ = 3 := by simp [hP3]
      -- Pick `x'₀ ∈ P`: its degree in `I'` MUST be `1`, and every `y ∈ X` MUST have degree `5`!
      obtain ⟨x'₀, hx'₀P⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
      have hx'₀_deg1 : (I'.filter (H.Adj x'₀)).card = 1 := by
        by_contra hne
        have h0 : (I'.filter (H.Adj x'₀)).card = 0 := by have := hP_deg1 x'₀ hx'₀P; omega
        have hP_ub2 : ∑ x' ∈ P, (I'.filter (H.Adj x')).card ≤ 2 := by
          rw [← Finset.add_sum_erase P _ hx'₀P, h0, Nat.zero_add]
          calc ∑ x' ∈ P.erase x'₀, (I'.filter (H.Adj x')).card
              ≤ ∑ _x' ∈ P.erase x'₀, 1 := Finset.sum_le_sum (fun x' hx' => hP_deg1 x' (Finset.mem_of_mem_erase hx'))
            _ = 2 := by simp [Finset.card_erase_of_mem hx'₀P, hP3]
        omega
      have hX_all5 : ∀ y ∈ X, (I'.filter (H.Adj y)).card = 5 := by
        intro y hyX
        by_contra hne
        have hle4 : (I'.filter (H.Adj y)).card ≤ 4 := by have := hdegK y (hXsub hyX); omega
        have hX_ub2 : ∑ x ∈ X, (I'.filter (H.Adj x)).card ≤ 24 := by
          rw [← Finset.add_sum_erase X _ hyX]
          have hrest : ∑ x ∈ X.erase y, (I'.filter (H.Adj x)).card ≤ 20 := by
            calc ∑ x ∈ X.erase y, (I'.filter (H.Adj x)).card
                ≤ ∑ _x ∈ X.erase y, (k + 1) :=
                  Finset.sum_le_sum (fun x hx => hdegK x (hXsub (Finset.mem_of_mem_erase hx)))
              _ = 20 := by simp [Finset.card_erase_of_mem hyX, hX5, hk4eq]
          omega
        omega
      -- Let `u₁` be the unique neighbor of `x'₀` in `I'`; every `y ∈ X` (degree 5) MUST be adjacent to `u₁`
      -- (else `d_H(x'₀, y) = 1 + 5 = 6 > 4`!!), so `c(u₁) ≥ 6 > 4`, contradicting zero slack!
      obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp (by omega : 0 < (I'.filter (H.Adj x'₀)).card)
      have hu1I : u₁ ∈ I' := (Finset.mem_filter.mp hu₁).1
      have hx0u1 : H.Adj x'₀ u₁ := (Finset.mem_filter.mp hu₁).2
      have hX_adj_u1 : ∀ y ∈ X, H.Adj u₁ y := by
        intro y hyX
        by_contra hnu
        have hsd := split_symmDiff_bound hS' htree (hXsub hyX) (Finset.mem_sdiff.mp hx'₀P).1
          (fun h => (Finset.mem_sdiff.mp hx'₀P).2 (h ▸ hyX))
        have hsub5 : I'.filter (H.Adj y) ⊆ (I'.filter (H.Adj y)) \ (I'.filter (H.Adj x'₀)) := by
          intro u hu
          refine Finset.mem_sdiff.mpr ⟨hu, fun hx0u => ?_⟩
          obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hx'₀_deg1
          have heq : u = u₁ := (Finset.mem_singleton.mp (hz ▸ hx0u)).trans
            (Finset.mem_singleton.mp (hz ▸ hu₁)).symm
          exact hnu (heq ▸ (Finset.mem_filter.mp hu).2.symm)
        have h5le : 5 ≤ ((I'.filter (H.Adj y)) \ (I'.filter (H.Adj x'₀))).card :=
          (hX_all5 y hyX) ▸ Finset.card_le_card hsub5
        omega
      have hcu1_ge6 : 6 ≤ (K'.filter (H.Adj u₁)).card := by
        have hsub : insert x'₀ X ⊆ K'.filter (H.Adj u₁) := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxX
          · exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx'₀P).1, hx0u1.symm⟩
          · exact Finset.mem_filter.mpr ⟨hXsub hxX, hX_adj_u1 x hxX⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hx'₀P).2, hX5] at hle
        exact hle
      have htot_lb2 : 30 ≤ ∑ u ∈ I', (K'.filter (H.Adj u)).card := by
        rw [← Finset.add_sum_erase I' _ hu1I]
        have hrest : 24 ≤ ∑ u ∈ I'.erase u₁, (K'.filter (H.Adj u)).card := by
          calc 24 = (I'.erase u₁).card * k := by rw [Finset.card_erase_of_mem hu1I, hIeq, hk4eq]
            _ = ∑ _u ∈ I'.erase u₁, k := by simp
            _ ≤ ∑ u ∈ I'.erase u₁, (K'.filter (H.Adj u)).card :=
              Finset.sum_le_sum (fun u hu => hdegI u (Finset.mem_of_mem_erase hu))
        omega
      omega

end WOW199
