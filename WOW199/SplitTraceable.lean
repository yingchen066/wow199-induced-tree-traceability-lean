/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import WOW199.Defs

/-!
# Split-Graph Traceability for WOWII Conjecture 199 (All `κ ≥ 1`)

This file formalizes the split-graph infrastructure and traceability theorems for Written on the
Wall II Conjecture 199 (`largestInducedTreeSize G - 2 ≤ vertexConnectivity G`):

1. **Split-Graph Invariants**:
   - `split_vertexConnectivity_le_deg`: for `|I| ≥ 2`, `κ(G) ≤ |N_K(u)|` for all `u ∈ I`.
   - `split_star_bound`: `|N_I(x)| ≤ κ(G) + 1` for all `x ∈ K`.
   - `split_symmDiff_bound`: `|N_I(x) \ N_I(y)| + |N_I(y) \ N_I(x)| ≤ κ(G)` for distinct `x, y ∈ K`.
   - `split_plotkin_bound`: `2 * |I| ≤ 2 * κ(G) + |K| + 1` (and `|I| ≤ |K| + 1`, plus `|I| ≤ |K|`
     whenever `2 * κ(G) ≤ |K|`).
2. **Self-Contained Bondy–Chvátal Bipartite Hamiltonicity (`bipartite_chvatal_hamiltonian`)**:
   Unsorted degree-count version requiring no sorting, proved via bipartite closure + crossover.
3. **Dense-Clique Split Traceability (`split_wow199_of_card_clique_lt_two_mul`)**:
   Every connected split graph satisfying WOWII #199 with `|K| < 2 * κ(G)` is traceable (ALL `κ ≥ 1`).
4. **Inductive Reduction Lemmas (for `|I| ≤ |K|`)**:
   - `split_clique_vertex_reinsertion_of_adj_indep` and `split_clique_vertex_reinsertion_of_card_lt`:
     reinserting a clique vertex `y ∈ K` into a Hamiltonian path of `G - y`.
   - `split_high_deg_reinsertion`: reinserting an independent vertex `u₀ ∈ I` with
     `|N_K(u₀)| ≥ |I|` into a Hamiltonian path of `G - u₀`.
-/

@[expose] public section

namespace WOW199

open SimpleGraph

/-! ### Split-Graph Definition and Core Invariants -/

/-- A split partition `(K, I)` of `G`: `K` is a clique, `I` is an independent set, and `K, I`
partition all vertices of `α`. -/
structure IsSplitGraph {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (K I : Finset α) : Prop where
  disjoint : Disjoint K I
  union_eq : K ∪ I = Finset.univ
  clique : G.IsClique (K : Set α)
  indep : G.IsIndepSet (I : Set α)

lemma IsSplitGraph.mem_K_or_I {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {K I : Finset α} (hS : IsSplitGraph G K I) (v : α) :
    v ∈ K ∨ v ∈ I := by
  have hv : v ∈ K ∪ I := hS.union_eq.symm ▸ Finset.mem_univ v
  exact Finset.mem_union.mp hv

lemma IsSplitGraph.not_mem_I_of_mem_K {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {K I : Finset α} (hS : IsSplitGraph G K I) {v : α} (hv : v ∈ K) :
    v ∉ I :=
  Finset.disjoint_left.mp hS.disjoint hv

lemma IsSplitGraph.not_mem_K_of_mem_I {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {K I : Finset α} (hS : IsSplitGraph G K I) {v : α} (hv : v ∈ I) :
    v ∉ K :=
  Finset.disjoint_right.mp hS.disjoint hv

lemma IsSplitGraph.card_add {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {K I : Finset α} (hS : IsSplitGraph G K I) :
    K.card + I.card = Fintype.card α := by
  rw [← Finset.card_union_of_disjoint hS.disjoint, hS.union_eq, Finset.card_univ]

/-- For a split graph `G = (K, I)` with `|I| ≥ 2`, every vertex `u ∈ I` has at least `κ(G)`
neighbors in `K`. -/
lemma split_vertexConnectivity_le_deg
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    {G : SimpleGraph α} {K I : Finset α} (hS : IsSplitGraph G K I)
    (hI2 : 2 ≤ I.card) {u : α} (hu : u ∈ I) :
    open scoped Classical in
    vertexConnectivity G ≤ (K.filter (G.Adj u)).card := by
  classical
  let S : Finset α := K.filter (G.Adj u)
  have huS : u ∉ S := fun h => hS.not_mem_K_of_mem_I hu (Finset.mem_filter.mp h).1
  have hIerase : (I.erase u).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hu]; omega
  obtain ⟨v, hv_er⟩ := hIerase
  have hvu : v ≠ u := (Finset.mem_erase.mp hv_er).1
  have hvI : v ∈ I := (Finset.mem_erase.mp hv_er).2
  have hvS : v ∉ S := fun h => hS.not_mem_K_of_mem_I hvI (Finset.mem_filter.mp h).1
  have hnc : ¬(G.induce ((S : Set α)ᶜ)).Connected := by
    intro hconn
    obtain ⟨p⟩ := hconn ⟨u, huS⟩ ⟨v, hvS⟩
    cases p with
    | nil => exact hvu rfl
    | @cons _ w _ hadj _ =>
      have hw_adj : G.Adj u w.1 := hadj
      rcases hS.mem_K_or_I w.1 with hwK | hwI
      · exact w.2 (Finset.mem_filter.mpr ⟨hwK, hw_adj⟩)
      · exact hS.indep hu hwI hw_adj.ne hw_adj
  exact vertexConnectivity_le_of_not_connected_compl hnc

/-- Star bound in a split graph: every `x ∈ K` has at most `k + 1` neighbors in `I`. -/
lemma split_star_bound
    {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {K I : Finset α} (hS : IsSplitGraph G K I)
    {k : ℕ} (htree : largestInducedTreeSize G ≤ k + 2)
    {x : α} (_hx : x ∈ K) :
    open scoped Classical in
    (I.filter (G.Adj x)).card ≤ k + 1 := by
  classical
  have hle := card_add_one_le_largestInducedTreeSize_of_star x (I.filter (G.Adj x))
    (fun v hv => (Finset.mem_filter.mp hv).2)
    (hS.indep.mono (by intro v hv; exact (Finset.mem_filter.mp hv).1))
  omega

/-- Double-star symmetric-difference bound in a split graph: for distinct `x, y ∈ K`,
`|N_I(x) \ N_I(y)| + |N_I(y) \ N_I(x)| ≤ k`. -/
lemma split_symmDiff_bound
    {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {K I : Finset α} (hS : IsSplitGraph G K I)
    {k : ℕ} (htree : largestInducedTreeSize G ≤ k + 2)
    {x y : α} (hx : x ∈ K) (hy : y ∈ K) (hxy : x ≠ y) :
    open scoped Classical in
    ((I.filter (G.Adj x)) \ (I.filter (G.Adj y))).card +
      ((I.filter (G.Adj y)) \ (I.filter (G.Adj x))).card ≤ k := by
  classical
  let A := (I.filter (G.Adj x)) \ (I.filter (G.Adj y))
  let B := (I.filter (G.Adj y)) \ (I.filter (G.Adj x))
  have hAI : A ⊆ I := Finset.Subset.trans Finset.sdiff_subset (Finset.filter_subset _ I)
  have hBI : B ⊆ I := Finset.Subset.trans Finset.sdiff_subset (Finset.filter_subset _ I)
  have hxA : x ∉ A := fun h => hS.not_mem_I_of_mem_K hx (hAI h)
  have hyA : y ∉ A := fun h => hS.not_mem_I_of_mem_K hy (hAI h)
  have hxB : x ∉ B := fun h => hS.not_mem_I_of_mem_K hx (hBI h)
  have hyB : y ∉ B := fun h => hS.not_mem_I_of_mem_K hy (hBI h)
  have hT := isTree_induce_doubleStar (hS.clique hx hy hxy) A B hxA hyA hxB hyB
    (fun a ha => (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).2)
    (fun a ha hya => (Finset.mem_sdiff.mp ha).2 (Finset.mem_filter.mpr ⟨hAI ha, hya⟩))
    (fun b hb => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb).1).2)
    (fun b hb hxb => (Finset.mem_sdiff.mp hb).2 (Finset.mem_filter.mpr ⟨hBI hb, hxb⟩))
    (hS.indep.mono (by
      intro v hv
      rcases Finset.mem_union.mp hv with h1 | h2
      · exact hAI h1
      · exact hBI h2))
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    exact (Finset.mem_sdiff.mp hvA).2 (Finset.mem_sdiff.mp hvB).1
  have hcard : (insert x (insert y (A ∪ B))).card = A.card + B.card + 2 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxA, hxB]),
      Finset.card_insert_of_notMem (by simp [hyA, hyB]),
      Finset.card_union_of_disjoint hdisj]
  have hle := card_le_largestInducedTreeSize hT
  have hAeq : A.card = ((I.filter (G.Adj x)) \ (I.filter (G.Adj y))).card := rfl
  have hBeq : B.card = ((I.filter (G.Adj y)) \ (I.filter (G.Adj x))).card := rfl
  omega

/-- Double counting of edges between `K` and `I`. -/
lemma split_sum_deg_eq {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (K I : Finset α) :
    open scoped Classical in
    ∑ x ∈ K, (I.filter (G.Adj x)).card = ∑ u ∈ I, (K.filter (G.Adj u)).card := by
  classical
  calc ∑ x ∈ K, (I.filter (G.Adj x)).card
      = ∑ x ∈ K, ∑ u ∈ I, (if G.Adj x u then 1 else 0) := by
          congr 1; ext x; rw [Finset.card_filter]
    _ = ∑ u ∈ I, ∑ x ∈ K, (if G.Adj x u then 1 else 0) := Finset.sum_comm
    _ = ∑ u ∈ I, ∑ x ∈ K, (if G.Adj u x then 1 else 0) := by
          congr 1; ext u; congr 1; ext x
          by_cases h : G.Adj x u
          · simp [h, h.symm]
          · have h' : ¬G.Adj u x := fun hux => h hux.symm
            simp [h, h']
    _ = ∑ u ∈ I, (K.filter (G.Adj u)).card := by
          congr 1; ext u; rw [Finset.card_filter]

/-- **Plotkin Double-Star Bound** for split graphs:
If every `u ∈ I` has `|N_K(u)| ≥ k` (`k ≥ 1`) and `largestInducedTreeSize G ≤ k + 2`, then
`2 * |I| ≤ 2 * k + |K| + 1` and `|I| ≤ |K| + 1`. -/
lemma split_plotkin_bound
    {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {K I : Finset α} (hS : IsSplitGraph G K I)
    {k : ℕ} (hk1 : 1 ≤ k) (htree : largestInducedTreeSize G ≤ k + 2)
    (hdeg : open scoped Classical in ∀ u ∈ I, k ≤ (K.filter (G.Adj u)).card) :
    2 * I.card ≤ 2 * k + K.card + 1 ∧ I.card ≤ K.card + 1 := by
  classical
  set s := K.card
  set t := I.card
  by_cases ht0 : t = 0
  · omega
  have hks : k ≤ s := by
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
    have h1 := hdeg u hu
    have h2 : (K.filter (G.Adj u)).card ≤ s := Finset.card_filter_le K _
    omega
  -- Quadratic double-counting on `∑_{x,y ∈ K} |N_I(x) \ N_I(y)|`.
  let N (x : α) := I.filter (G.Adj x)
  let d (u : α) := (K.filter (G.Adj u)).card
  have hsum_sdiff_eq :
      ∑ x ∈ K, ∑ y ∈ K, (N x \ N y).card = ∑ u ∈ I, d u * (s - d u) := by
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
    have hcompl : (K.filter (fun y => ¬G.Adj y u)).card = s - d u := by
      have hadd : (K.filter (fun y => G.Adj y u)).card +
          (K.filter (fun y => ¬G.Adj y u)).card = s := by
        rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
        calc ∑ y ∈ K, ((if G.Adj y u then 1 else 0) + (if ¬G.Adj y u then 1 else 0))
            = ∑ _y ∈ K, 1 := Finset.sum_congr rfl (fun y _ => by split_ifs <;> omega)
          _ = s := by simp [s]
      have hsym : (K.filter (fun y => G.Adj y u)).card = d u := by
        congr 1; ext y; simp only [Finset.mem_filter]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩⟩
      omega
    calc ∑ x ∈ K, ∑ y ∈ K, (if G.Adj x u ∧ ¬G.Adj y u then 1 else 0)
        = ∑ x ∈ K, (if G.Adj x u then (K.filter (fun y => ¬G.Adj y u)).card else 0) := by
            congr 1; ext x
            by_cases hxu : G.Adj x u
            · simp [hxu, Finset.card_filter]
            · simp [hxu]
      _ = (K.filter (fun x => G.Adj x u)).card * (s - d u) := by
            rw [hcompl, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      _ = d u * (s - d u) := by
            congr 1; congr 1; ext x; simp only [Finset.mem_filter]
            exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩⟩
  have hsum_sdiff_upper : 2 * ∑ x ∈ K, ∑ y ∈ K, (N x \ N y).card ≤ s * (s - 1) * k := by
    have hsym : ∑ x ∈ K, ∑ y ∈ K, (N y \ N x).card = ∑ x ∈ K, ∑ y ∈ K, (N x \ N y).card :=
      Finset.sum_comm
    have h2eq : 2 * ∑ x ∈ K, ∑ y ∈ K, (N x \ N y).card =
        ∑ x ∈ K, ∑ y ∈ K, ((N x \ N y).card + (N y \ N x).card) := by
      have : 2 * ∑ x ∈ K, ∑ y ∈ K, (N x \ N y).card =
          ∑ x ∈ K, ∑ y ∈ K, (N x \ N y).card + ∑ x ∈ K, ∑ y ∈ K, (N y \ N x).card := by omega
      rw [this, ← Finset.sum_add_distrib]
      congr 1; ext x; exact (Finset.sum_add_distrib).symm
    rw [h2eq]
    calc ∑ x ∈ K, ∑ y ∈ K, ((N x \ N y).card + (N y \ N x).card)
        ≤ ∑ x ∈ K, ∑ y ∈ K, (if x = y then 0 else k) := by
          refine Finset.sum_le_sum (fun x hx => Finset.sum_le_sum (fun y hy => ?_))
          split_ifs with hxy
          · subst hxy; simp
          · exact split_symmDiff_bound hS htree hx hy hxy
      _ = ∑ x ∈ K, (K.erase x).card * k := by
          congr 1; ext x
          have hfilt : K.filter (fun y => x ≠ y) = K.erase x := by
            ext y; simp only [Finset.mem_filter, Finset.mem_erase, ne_eq, eq_comm]; tauto
          have : ∑ y ∈ K, (if x = y then 0 else k) = ∑ y ∈ K.filter (fun y => x ≠ y), k := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl (fun y _ => ?_)
            by_cases h : x = y <;> simp [h]
          rw [this, hfilt, Finset.sum_const, smul_eq_mul]
      _ = s * (s - 1) * k := by
          have : ∑ x ∈ K, (K.erase x).card * k = ∑ _x ∈ K, (s - 1) * k :=
            Finset.sum_congr rfl (fun x hx => by rw [Finset.card_erase_of_mem hx])
          rw [this, Finset.sum_const, smul_eq_mul, ← Nat.mul_assoc]
  have hsum_d_le : ∑ u ∈ I, d u ≤ s * (k + 1) := by
    rw [← split_sum_deg_eq G K I]
    calc ∑ x ∈ K, (N x).card
        ≤ ∑ _x ∈ K, (k + 1) := Finset.sum_le_sum (fun x hx => split_star_bound hS htree hx)
      _ = s * (k + 1) := by simp [s]
  have hquad : ∀ u ∈ I, k * s ≤ d u * (s - d u) + k * d u := by
    intro u hu
    have hkd : k ≤ d u := hdeg u hu
    have hds : d u ≤ s := Finset.card_filter_le K _
    have h1 : k * (s - d u) ≤ d u * (s - d u) := Nat.mul_le_mul_right (s - d u) hkd
    have h2 : k * (s - d u) + k * d u = k * s := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hds]
    omega
  have hsum_quad : t * (k * s) ≤ (∑ u ∈ I, d u * (s - d u)) + k * ∑ u ∈ I, d u := by
    calc t * (k * s) = ∑ _u ∈ I, k * s := by simp [t]
      _ ≤ ∑ u ∈ I, (d u * (s - d u) + k * d u) := Finset.sum_le_sum hquad
      _ = (∑ u ∈ I, d u * (s - d u)) + ∑ u ∈ I, k * d u := Finset.sum_add_distrib
      _ = (∑ u ∈ I, d u * (s - d u)) + k * ∑ u ∈ I, d u := by rw [← Finset.mul_sum]
  have h2t : 2 * t * (k * s) ≤ (2 * k + s + 1) * (k * s) := by
    have hA : 2 * (∑ u ∈ I, d u * (s - d u)) ≤ s * (s - 1) * k := by
      rw [← hsum_sdiff_eq]; exact hsum_sdiff_upper
    have hB : 2 * (k * ∑ u ∈ I, d u) ≤ 2 * k * (s * (k + 1)) := by
      have := Nat.mul_le_mul_left (2 * k) hsum_d_le
      have hmul : 2 * (k * ∑ u ∈ I, d u) = 2 * k * ∑ u ∈ I, d u := by rw [Nat.mul_assoc]
      omega
    have hC : 2 * t * (k * s) ≤ 2 * (∑ u ∈ I, d u * (s - d u)) + 2 * (k * ∑ u ∈ I, d u) := by
      have := Nat.mul_le_mul_left 2 hsum_quad
      rw [Nat.mul_add] at this
      have : 2 * (t * (k * s)) = 2 * t * (k * s) := by rw [Nat.mul_assoc]
      omega
    have hD : s * (s - 1) * k + 2 * k * (s * (k + 1)) = (2 * k + s + 1) * (k * s) := by
      have hs1 : 1 ≤ s := by omega
      have hsub : s * (s - 1) + s = s * s := by
        calc s * (s - 1) + s = s * (s - 1) + s * 1 := by simp
          _ = s * (s - 1 + 1) := by rw [← Nat.mul_add]
          _ = s * s := by rw [Nat.sub_add_cancel hs1]
      have hsub2 : s * (s - 1) * k + s * k = s * s * k := by
        rw [← Nat.add_mul, hsub]
      -- Direct polynomial identity in `ℕ` without `ring`.
      have h1 : 2 * k * (s * (k + 1)) = 2 * k * (k * s) + 2 * (k * s) := by
        calc 2 * k * (s * (k + 1)) = 2 * k * (s * k + s) := by rw [Nat.mul_add, Nat.mul_one]
          _ = 2 * k * (k * s + s) := by rw [Nat.mul_comm s k]
          _ = 2 * k * (k * s) + 2 * k * s := by rw [Nat.mul_add]
          _ = 2 * k * (k * s) + 2 * (k * s) := by congr 1; rw [Nat.mul_assoc]
      have h2 : (2 * k + s + 1) * (k * s) = 2 * k * (k * s) + s * (k * s) + k * s := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      have h3 : s * (k * s) = s * s * k := by
        rw [Nat.mul_comm k s, ← Nat.mul_assoc]
      have h4 : k * s = s * k := Nat.mul_comm k s
      omega
    omega
  have hks_pos : 0 < k * s := Nat.mul_pos hk1 (by omega)
  have hplotkin : 2 * t ≤ 2 * k + s + 1 := Nat.le_of_mul_le_mul_right h2t hks_pos
  -- Also prove `t ≤ s + 1`: if `2 * k ≤ s` then `2 * t ≤ 2 * s + 1`, else `t * k ≤ s * (k + 1) < (s + 2) * k`.
  have ht_le : t ≤ s + 1 := by
    by_cases h2k : 2 * k ≤ s
    · omega
    · have hstar : t * k ≤ s * (k + 1) := by
        calc t * k = ∑ _u ∈ I, k := by simp [t]
          _ ≤ ∑ u ∈ I, d u := Finset.sum_le_sum hdeg
          _ ≤ s * (k + 1) := hsum_d_le
      have hlt : s * (k + 1) < (s + 2) * k := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
        omega
      have hlt2 : t * k < (s + 2) * k := lt_of_le_of_lt hstar hlt
      have : t < s + 2 := Nat.lt_of_mul_lt_mul_right hlt2
      omega
  exact ⟨hplotkin, ht_le⟩

/-! ### Base Case: Split Graph with `|I| ≤ 1` -/

/-- Any connected split graph `G = (K, I)` with `|I| ≤ 1` is traceable. -/
lemma split_traceable_of_card_indep_le_one
    {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {G : SimpleGraph α} {K I : Finset α} (hS : IsSplitGraph G K I)
    (hconn : G.Connected) (hI1 : I.card ≤ 1) :
    HasHamiltonianPath G := by
  classical
  have hclique_chain : ∀ (L : List α), L.Nodup → (∀ v ∈ L, v ∈ K) → L.IsChain G.Adj := by
    intro L
    induction L with
    | nil => intro _ _; simp
    | cons a t ih =>
      intro hnd hmem
      cases t with
      | nil => simp
      | cons b rest =>
        rw [List.isChain_cons_cons]
        have hab_ne : a ≠ b := by
          intro heq; subst heq
          exact (List.nodup_cons.mp hnd).1 (List.mem_cons_self ..)
        exact ⟨hS.clique (hmem a (by simp)) (hmem b (by simp)) hab_ne,
          ih (List.nodup_cons.mp hnd).2 (fun v hv => hmem v (List.mem_cons_of_mem a hv))⟩
  by_cases hI0 : I.card = 0
  · have hIempty : I = ∅ := Finset.card_eq_zero.mp hI0
    have hKuniv : K = Finset.univ := by simpa [hIempty] using hS.union_eq
    let L := K.toList
    refine hasHamiltonianPath_of_chain L K.nodup_toList
      (hclique_chain L K.nodup_toList (fun v hv => Finset.mem_toList.mp hv)) (fun v => ?_)
    rw [Finset.mem_toList, hKuniv]; exact Finset.mem_univ v
  · have hIeq1 : I.card = 1 := by omega
    obtain ⟨u, huEq⟩ := Finset.card_eq_one.mp hIeq1
    have huI : u ∈ I := by simp [huEq]
    by_cases hKempty : K = ∅
    · refine hasHamiltonianPath_of_chain [u] (by simp) (by simp) (fun v => ?_)
      rcases hS.mem_K_or_I v with hvK | hvI
      · simp [hKempty] at hvK
      · simp [huEq] at hvI; simp [hvI]
    · obtain ⟨w0, hw0K⟩ := Finset.nonempty_iff_ne_empty.mpr hKempty
      -- Since `G` is connected and `u ∉ K`, `u` has a neighbor `x ∈ K`.
      obtain ⟨p⟩ := hconn u w0
      have hx_ex : ∃ x ∈ K, G.Adj u x := by
        cases p with
        | nil => exact (hS.not_mem_K_of_mem_I huI hw0K).elim
        | @cons _ z _ huz _ =>
          rcases hS.mem_K_or_I z with hzK | hzI
          · exact ⟨z, hzK, huz⟩
          · exact (hS.indep huI hzI huz.ne huz).elim
      obtain ⟨x, hxK, hux⟩ := hx_ex
      let K' := K.erase x
      let L : List α := u :: x :: K'.toList
      have hx_not_K' : x ∉ K'.toList := by simp [K']
      have hu_not_K' : u ∉ K'.toList := by
        intro h; exact hS.not_mem_K_of_mem_I huI (Finset.mem_of_mem_erase (Finset.mem_toList.mp h))
      have hnd : L.Nodup := by
        rw [List.nodup_cons]
        refine ⟨by simp [hux.ne, hu_not_K'], ?_⟩
        rw [List.nodup_cons]
        exact ⟨hx_not_K', K'.nodup_toList⟩
      have hch : L.IsChain G.Adj := by
        rw [List.isChain_cons_cons]
        refine ⟨hux, hclique_chain (x :: K'.toList) (List.nodup_cons.mp hnd).2 (fun v hv => ?_)⟩
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact hxK
        · exact Finset.mem_of_mem_erase (Finset.mem_toList.mp hv')
      refine hasHamiltonianPath_of_chain L hnd hch (fun v => ?_)
      rcases hS.mem_K_or_I v with hvK | hvI
      · by_cases hvx : v = x
        · subst hvx; simp [L]
        · exact List.mem_cons_of_mem u (List.mem_cons_of_mem x
            (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hvx, hvK⟩)))
      · simp [huEq] at hvI; subst hvI; simp [L]

/-! ### Self-Contained Bondy–Chvátal Bipartite Hamiltonicity -/

/-- Next index modulo `m` on `Fin m`. -/
def finNext {m : ℕ} (i : Fin m) : Fin m :=
  ⟨(i.1 + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩

/-- An alternating Hamiltonian cycle in a balanced bipartite graph `B : X → Y → Prop` of part size
`m`, presented as bijections `f : Fin m ≃ X`, `g : Fin m ≃ Y` with edges `f i ~ g i` and
`f (finNext i) ~ g i` for all `i : Fin m`. -/
def IsBipHamCycle {X Y : Type*} {m : ℕ} (B : X → Y → Prop)
    (f : Fin m ≃ X) (g : Fin m ≃ Y) : Prop :=
  ∀ i : Fin m, B (f i) (g i) ∧ B (f (finNext i)) (g i)

/-- A balanced bipartite graph `B : X → Y → Prop` of part size `m` is Hamiltonian. -/
def HasBipHamCycle {X Y : Type*} (m : ℕ) (B : X → Y → Prop) : Prop :=
  ∃ (f : Fin m ≃ X) (g : Fin m ≃ Y), IsBipHamCycle B f g

private lemma bip_degree_crossover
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
      (fun a _ b _ hab => g.injective hab) (fun y hy => ?_)
    · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk
    · refine ⟨g.symm y, ?_, g.apply_symm_apply y⟩
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rwa [g.apply_symm_apply]
  have hCcard : C.card = (Finset.univ.filter (fun x => B x y0)).card := by
    refine Finset.card_bij (fun k _ => f k) (fun k hk => ?_)
      (fun a _ b _ hab => f.injective hab) (fun x hx => ?_)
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
  -- Define involutions `σX` (reverses `[k+1 .. m-1]`) and `σY` (reverses `[k .. m-1]`).
  let σX_fn : Fin m → Fin m := fun t =>
    if h : t.1 ≤ k.1 then t else ⟨m + k.1 - t.1, by omega⟩
  have hσX_inv : Function.Involutive σX_fn := by
    intro t
    dsimp only [σX_fn]
    by_cases h1 : t.1 ≤ k.1
    · rw [dite_eq_left h1, dite_eq_left h1]
    · rw [dite_eq_right h1, dite_eq_right (by dsimp; omega)]
      exact Fin.ext (by dsimp; omega)
  let σX : Fin m ≃ Fin m := hσX_inv.toPerm
  let σY_fn : Fin m → Fin m := fun t =>
    if h : t.1 < k.1 then t else ⟨m - 1 + k.1 - t.1, by omega⟩
  have hσY_inv : Function.Involutive σY_fn := by
    intro t
    dsimp only [σY_fn]
    by_cases h1 : t.1 < k.1
    · rw [dite_eq_left h1, dite_eq_left h1]
    · rw [dite_eq_right h1, dite_eq_right (by dsimp; omega)]
      exact Fin.ext (by dsimp; omega)
  let σY : Fin m ≃ Fin m := hσY_inv.toPerm
  refine ⟨σX.trans f, σY.trans g, fun t => ?_⟩
  change B (f (σX_fn t)) (g (σY_fn t)) ∧ B (f (σX_fn (finNext t))) (g (σY_fn t))
  constructor
  · -- First edge: `B (f (σX_fn t)) (g (σY_fn t))`
    by_cases htk : t.1 < k.1
    · have h1 : σX_fn t = t := by dsimp [σX_fn]; rw [dite_eq_left (by omega)]
      have h2 : σY_fn t = t := by dsimp [σY_fn]; rw [dite_eq_left htk]
      rw [h1, h2]; exact hfg t
    · by_cases hteq : t.1 = k.1
      · have h1 : σX_fn t = k := by
          dsimp [σX_fn]; rw [dite_eq_left (by omega)]; exact Fin.ext hteq
        have h2 : σY_fn t = ⟨m - 1, by omega⟩ := by
          dsimp [σY_fn]; rw [dite_eq_right htk]; exact Fin.ext (by dsimp; omega)
        rw [h1, h2]; exact hkC
      · -- `k < t < m`
        let s : ℕ := m - 1 + k.1 - t.1
        have hs1 : s + 1 < m := by omega
        have h1 : σX_fn t = ⟨s + 1, hs1⟩ := by
          dsimp [σX_fn]; rw [dite_eq_right (by omega)]; exact Fin.ext (by dsimp [s]; omega)
        have h2 : σY_fn t = ⟨s, by omega⟩ := by
          dsimp [σY_fn]; rw [dite_eq_right htk]
        rw [h1, h2]; exact hgf s hs1
  · -- Second edge: `B (f (σX_fn (finNext t))) (g (σY_fn t))`
    by_cases htk : t.1 < k.1
    · have hnext : finNext t = ⟨t.1 + 1, by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      have h1 : σX_fn (finNext t) = ⟨t.1 + 1, by omega⟩ := by
        rw [hnext]; dsimp [σX_fn]; rw [dite_eq_left (by omega)]
      have h2 : σY_fn t = ⟨t.1, by omega⟩ := by
        dsimp [σY_fn]; rw [dite_eq_left htk]
      rw [h1, h2]; exact hgf t.1 (by omega)
    · by_cases htm : t.1 + 1 < m
      · have hnext : finNext t = ⟨t.1 + 1, htm⟩ :=
          Fin.ext (Nat.mod_eq_of_lt htm)
        let s : ℕ := m - 1 + k.1 - t.1
        have h1 : σX_fn (finNext t) = ⟨s, by omega⟩ := by
          rw [hnext]; dsimp [σX_fn]; rw [dite_eq_right (by omega)]; exact Fin.ext (by dsimp [s]; omega)
        have h2 : σY_fn t = ⟨s, by omega⟩ := by
          dsimp [σY_fn]; rw [dite_eq_right htk]
        rw [h1, h2]; exact hfg ⟨s, by omega⟩
      · -- `t.1 = m - 1`
        have htm1 : t.1 = m - 1 := by omega
        have hnext : finNext t = ⟨0, by omega⟩ := by
          apply Fin.ext
          change (t.1 + 1) % m = 0
          rw [show t.1 + 1 = m by omega, Nat.mod_self]
        have h1 : σX_fn (finNext t) = ⟨0, by omega⟩ := by
          rw [hnext]; dsimp only [σX_fn]; rw [dite_eq_left (Nat.zero_le _)]
        have h2 : σY_fn t = k := by
          dsimp [σY_fn]; rw [dite_eq_right htk]; exact Fin.ext (by dsimp; omega)
        rw [h1, h2]; exact hkA

/-- **Bipartite Closure Lemma**: Adding a non-edge `(x₀, y₀)` with `deg(x₀) + deg(y₀) ≥ m + 1`
preserves non-Hamiltonicity of a balanced bipartite graph of part size `m ≥ 2`. -/
private lemma bip_closure_step
    {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {m : ℕ} (hm2 : 2 ≤ m)
    {B : X → Y → Prop} [∀ x y, Decidable (B x y)]
    {x0 : X} {y0 : Y} (hno : ¬B x0 y0)
    (hdeg : m + 1 ≤ (Finset.univ.filter (fun y => B x0 y)).card +
      (Finset.univ.filter (fun x => B x y0)).card)
    (hham : HasBipHamCycle m (fun x y => B x y ∨ (x = x0 ∧ y = y0))) :
    HasBipHamCycle m B := by
  classical
  obtain ⟨f, g, hcyc⟩ := hham
  by_cases hall : ∀ i : Fin m, B (f i) (g i) ∧ B (f (finNext i)) (g i)
  · exact ⟨f, g, hall⟩
  push Not at hall
  obtain ⟨i0, hi0⟩ := hall
  have hcases : (f i0 = x0 ∧ g i0 = y0) ∨ (f (finNext i0) = x0 ∧ g i0 = y0) := by
    by_cases h1 : B (f i0) (g i0)
    · have h2 : ¬B (f (finNext i0)) (g i0) := hi0 h1
      exact Or.inr ((hcyc i0).2.resolve_left h2)
    · exact Or.inl ((hcyc i0).1.resolve_left h1)
  rcases hcases with ⟨hfx, hgy⟩ | ⟨hfx, hgy⟩
  · -- Edge `(f i0, g i0) = (x0, y0)`: reverse around `i0`!
    -- `f'(j) = f((i0 + m - j) % m)`, `g'(j) = g((i0 + m - 1 - j) % m)`.
    let rX : Fin m → Fin m := fun j => ⟨(i0.1 + m - j.1) % m, Nat.mod_lt _ (by omega)⟩
    let rXinv : Fin m → Fin m := fun t => ⟨(i0.1 + m - t.1) % m, Nat.mod_lt _ (by omega)⟩
    have hrX_inv : Function.LeftInverse rXinv rX := by
      intro j; apply Fin.ext; dsimp [rX, rXinv]
      by_cases hj : j.1 ≤ i0.1
      · have h1 : (i0.1 + m - j.1) % m = i0.1 - j.1 := by
          rw [show i0.1 + m - j.1 = (i0.1 - j.1) + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [h1, show i0.1 + m - (i0.1 - j.1) = j.1 + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt j.2]
      · have h1 : (i0.1 + m - j.1) % m = i0.1 + m - j.1 := Nat.mod_eq_of_lt (by omega)
        rw [h1, show i0.1 + m - (i0.1 + m - j.1) = j.1 by omega, Nat.mod_eq_of_lt j.2]
    let eX : Fin m ≃ Fin m := ⟨rX, rXinv, hrX_inv, hrX_inv⟩
    let rY : Fin m → Fin m := fun j => ⟨(i0.1 + 2 * m - 1 - j.1) % m, Nat.mod_lt _ (by omega)⟩
    let rYinv : Fin m → Fin m := fun t => ⟨(i0.1 + 2 * m - 1 - t.1) % m, Nat.mod_lt _ (by omega)⟩
    have hrY_inv : Function.LeftInverse rYinv rY := by
      intro j; apply Fin.ext; dsimp [rY, rYinv]
      have hmod : ∀ a : ℕ, a < m →
          ((i0.1 + 2 * m - 1 - ((i0.1 + 2 * m - 1 - a) % m)) % m) = a := by
        intro a ha
        set v := (i0.1 + 2 * m - 1 - a) % m
        have hvlt : v < m := Nat.mod_lt _ (by omega)
        have hcong : (v + a) % m = (i0.1 + m - 1) % m := by
          have : (i0.1 + 2 * m - 1 - a) + a = (i0.1 + m - 1) + m := by omega
          calc (v + a) % m = ((i0.1 + 2 * m - 1 - a) + a) % m := by rw [Nat.mod_add_mod]
            _ = ((i0.1 + m - 1) + m) % m := by rw [this]
            _ = (i0.1 + m - 1) % m := Nat.add_mod_right _ m
        have hsum : (i0.1 + 2 * m - 1 - v) % m = a := by
          have h1 : ((i0.1 + 2 * m - 1 - v) + v) % m = (i0.1 + m - 1) % m := by
            rw [show i0.1 + 2 * m - 1 - v + v = (i0.1 + m - 1) + m by omega, Nat.add_mod_right]
          have h2 : (v + ((i0.1 + 2 * m - 1 - v) % m)) % m = (v + a) % m := by
            rw [Nat.add_mod_mod, Nat.add_comm, h1, hcong]
          set b := (i0.1 + 2 * m - 1 - v) % m
          have hblt : b < m := Nat.mod_lt _ (by omega)
          -- `v + b ≡ v + a (mod m)` with `a, b < m` implies `b = a`.
          have hva : (v + b) % m = (v + a) % m := h2
          by_cases hvb : v + b < m
          · by_cases hva' : v + a < m
            · rw [Nat.mod_eq_of_lt hvb, Nat.mod_eq_of_lt hva'] at hva; omega
            · rw [Nat.mod_eq_of_lt hvb, show v + a = (v + a - m) + m by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hva; omega
          · by_cases hva' : v + a < m
            · rw [Nat.mod_eq_of_lt hva', show v + b = (v + b - m) + m by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hva; omega
            · rw [show v + b = (v + b - m) + m by omega, show v + a = (v + a - m) + m by omega,
                Nat.add_mod_right, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hva; omega
        exact hsum
      exact hmod j.1 j.2
    let eY : Fin m ≃ Fin m := ⟨rY, rYinv, hrY_inv, hrY_inv⟩
    let f' := eX.trans f
    let g' := eY.trans g
    have hf'0 : f' ⟨0, by omega⟩ = x0 := by
      have : rX ⟨0, by omega⟩ = i0 := Fin.ext (by
        dsimp [rX]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt i0.2])
      change f (rX ⟨0, by omega⟩) = x0
      rw [this, hfx]
    have hg'last : g' ⟨m - 1, by omega⟩ = y0 := by
      have : rY ⟨m - 1, by omega⟩ = i0 := Fin.ext (by
        dsimp [rY]
        rw [show i0.1 + 2 * m - 1 - (m - 1) = i0.1 + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i0.2])
      change g (rY ⟨m - 1, by omega⟩) = y0
      rw [this, hgy]
    have hnext_rY : ∀ j : Fin m, finNext (rY j) = rX j := by
      intro j; apply Fin.ext
      change ((i0.1 + 2 * m - 1 - j.1) % m + 1) % m = (i0.1 + m - j.1) % m
      rw [Nat.mod_add_mod, show i0.1 + 2 * m - 1 - j.1 + 1 = (i0.1 + m - j.1) + m by omega,
        Nat.add_mod_right]
    have hstep_rY : ∀ (j : ℕ) (hj : j + 1 < m), rX ⟨j + 1, hj⟩ = rY ⟨j, by omega⟩ := by
      intro j hj; apply Fin.ext
      dsimp [rX, rY]
      rw [show i0.1 + 2 * m - 1 - j = (i0.1 + m - (j + 1)) + m by omega, Nat.add_mod_right]
    have hf'g' : ∀ j : Fin m, B (f' j) (g' j) := by
      intro j
      have hB' := (hcyc (rY j)).2
      rw [hnext_rY j] at hB'
      rcases hB' with hB | ⟨hx', hy'⟩
      · exact hB
      · exfalso
        have h1 : rX j = i0 := f.injective (hx'.trans hfx.symm)
        have h2 : rY j = i0 := g.injective (hy'.trans hgy.symm)
        have h3 : finNext i0 = i0 :=
          calc finNext i0 = finNext (rY j) := by rw [h2]
            _ = rX j := hnext_rY j
            _ = i0 := h1
        have hval : (i0.1 + 1) % m = i0.1 := congrArg Fin.val h3
        by_cases hlt : i0.1 + 1 < m
        · rw [Nat.mod_eq_of_lt hlt] at hval; omega
        · rw [show i0.1 + 1 = m by omega, Nat.mod_self] at hval; omega
    have hg'f' : ∀ (j : ℕ) (hj : j + 1 < m), B (f' ⟨j + 1, hj⟩) (g' ⟨j, by omega⟩) := by
      intro j hj
      have hB' := (hcyc (rY ⟨j, by omega⟩)).1
      change B (f (rX ⟨j + 1, hj⟩)) (g (rY ⟨j, by omega⟩))
      rw [hstep_rY j hj]
      rcases hB' with hB | ⟨hx', hy'⟩
      · exact hB
      · exfalso
        have h2 : rY ⟨j, by omega⟩ = i0 := g.injective (hy'.trans hgy.symm)
        have h3 : (⟨j, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := eY.injective (by
          change rY ⟨j, by omega⟩ = rY ⟨m - 1, by omega⟩
          rw [h2]; symm; apply Fin.ext; dsimp [rY]
          rw [show i0.1 + 2 * m - 1 - (m - 1) = i0.1 + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt i0.2])
        have := congrArg Fin.val h3; dsimp at this; omega
    exact bip_degree_crossover hm2 f' g' hf'g' hg'f'
      (by rw [hf'0, hg'last]; exact hno)
      (by rw [hf'0, hg'last]; exact hdeg)
  · -- Edge `(f (finNext i0), g i0) = (x0, y0)`: rotate forward by `i0 + 1`!
    let rot : Fin m → Fin m := fun j => ⟨(i0.1 + 1 + j.1) % m, Nat.mod_lt _ (by omega)⟩
    let rotInv : Fin m → Fin m := fun t => ⟨(t.1 + 2 * m - (i0.1 + 1)) % m, Nat.mod_lt _ (by omega)⟩
    have hrot_left : Function.LeftInverse rotInv rot := by
      intro j; apply Fin.ext; dsimp [rot, rotInv]
      set v := (i0.1 + 1 + j.1) % m
      have hvlt : v < m := Nat.mod_lt _ (by omega)
      have h1 : (v + 2 * m - (i0.1 + 1)) % m = j.1 := by
        have hadd : ((v + 2 * m - (i0.1 + 1)) + (i0.1 + 1)) % m = (i0.1 + 1 + j.1) % m := by
          rw [show v + 2 * m - (i0.1 + 1) + (i0.1 + 1) = v + 2 * m by omega,
            show 2 * m = m + m by omega, ← Nat.add_assoc, Nat.add_mod_right, Nat.add_mod_right,
            Nat.mod_eq_of_lt hvlt]
        set b := (v + 2 * m - (i0.1 + 1)) % m
        have hblt : b < m := Nat.mod_lt _ (by omega)
        have h2 : (b + (i0.1 + 1)) % m = (j.1 + (i0.1 + 1)) % m := by
          rw [Nat.mod_add_mod, hadd, Nat.add_comm]
        -- `b + c ≡ j + c (mod m)` with `b, j < m` implies `b = j`.
        have hdiff : ∀ (a c d : ℕ), a < m → c < m → (a + d) % m = (c + d) % m → a = c := by
          intro a c d ha hc heq
          have hdm : (a + d % m) % m = (c + d % m) % m := by
            rw [Nat.add_mod_mod, Nat.add_mod_mod]; exact heq
          set r := d % m
          have hr : r < m := Nat.mod_lt _ (by omega)
          by_cases h1 : a + r < m
          · by_cases h2 : c + r < m
            · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hdm; omega
            · rw [Nat.mod_eq_of_lt h1, show c + r = (c + r - m) + m by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hdm; omega
          · by_cases h2 : c + r < m
            · rw [Nat.mod_eq_of_lt h2, show a + r = (a + r - m) + m by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hdm; omega
            · rw [show a + r = (a + r - m) + m by omega, show c + r = (c + r - m) + m by omega,
                Nat.add_mod_right, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hdm; omega
        exact hdiff b j.1 (i0.1 + 1) hblt j.2 h2
      exact h1
    have hrot_right : Function.RightInverse rotInv rot := by
      intro t; apply Fin.ext; dsimp [rot, rotInv]
      rw [Nat.add_mod_mod,
        show i0.1 + 1 + (t.1 + 2 * m - (i0.1 + 1)) = t.1 + m + m by omega,
        Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt t.2]
    let eR : Fin m ≃ Fin m := ⟨rot, rotInv, hrot_left, hrot_right⟩
    let f' := eR.trans f
    let g' := eR.trans g
    have hf'0 : f' ⟨0, by omega⟩ = x0 := by
      have : rot ⟨0, by omega⟩ = finNext i0 := Fin.ext (by simp [rot, finNext])
      change f (rot ⟨0, by omega⟩) = x0
      rw [this, hfx]
    have hg'last : g' ⟨m - 1, by omega⟩ = y0 := by
      have : rot ⟨m - 1, by omega⟩ = i0 := Fin.ext (by
        dsimp [rot]; rw [show i0.1 + 1 + (m - 1) = i0.1 + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i0.2])
      change g (rot ⟨m - 1, by omega⟩) = y0
      rw [this, hgy]
    have hnext_rot : ∀ (j : ℕ) (hj : j + 1 < m), finNext (rot ⟨j, by omega⟩) = rot ⟨j + 1, hj⟩ := by
      intro j hj; apply Fin.ext
      change ((i0.1 + 1 + j) % m + 1) % m = (i0.1 + 1 + (j + 1)) % m
      rw [Nat.mod_add_mod, Nat.add_assoc]
    have hf'g' : ∀ j : Fin m, B (f' j) (g' j) := by
      intro j
      rcases (hcyc (rot j)).1 with hB | ⟨hx', hy'⟩
      · exact hB
      · exfalso
        have h1 : rot j = finNext i0 := f.injective (hx'.trans hfx.symm)
        have h2 : rot j = i0 := g.injective (hy'.trans hgy.symm)
        have h3 : finNext i0 = i0 := h1.symm.trans h2
        have hval : (i0.1 + 1) % m = i0.1 := congrArg Fin.val h3
        by_cases hlt : i0.1 + 1 < m
        · rw [Nat.mod_eq_of_lt hlt] at hval; omega
        · rw [show i0.1 + 1 = m by omega, Nat.mod_self] at hval; omega
    have hg'f' : ∀ (j : ℕ) (hj : j + 1 < m), B (f' ⟨j + 1, hj⟩) (g' ⟨j, by omega⟩) := by
      intro j hj
      have hB' := (hcyc (rot ⟨j, by omega⟩)).2
      rw [hnext_rot j hj] at hB'
      rcases hB' with hB | ⟨hx', hy'⟩
      · exact hB
      · exfalso
        have h2 : rot ⟨j, by omega⟩ = i0 := g.injective (hy'.trans hgy.symm)
        have h3 : (⟨j, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := eR.injective (by
          change rot ⟨j, by omega⟩ = rot ⟨m - 1, by omega⟩
          rw [h2]; symm; apply Fin.ext; dsimp [rot]
          rw [show i0.1 + 1 + (m - 1) = i0.1 + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt i0.2])
        have := congrArg Fin.val h3; dsimp at this; omega
    exact bip_degree_crossover hm2 f' g' hf'g' hg'f'
      (by rw [hf'0, hg'last]; exact hno)
      (by rw [hf'0, hg'last]; exact hdeg)

/-- **Bondy–Chvátal Bipartite Hamiltonicity Theorem (Unsorted Count Form)**:
Let `B : X → Y → Prop` be a balanced bipartite graph with `|X| = |Y| = m ≥ 2`. If there are no
integers `r, q < m` with `r + q ≤ m` such that at least `m - q` vertices in `X` have degree `≤ r`
and at least `m - r` vertices in `Y` have degree `≤ q`, then `B` has a Hamiltonian cycle. -/
theorem bipartite_chvatal_hamiltonian
    {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {m : ℕ} (hm2 : 2 ≤ m) (hX : Fintype.card X = m) (hY : Fintype.card Y = m)
    (B : X → Y → Prop)
    (hchv : open scoped Classical in
      ∀ r q : ℕ, r < m → q < m → r + q ≤ m →
        ¬(m - q ≤ (Finset.univ.filter (fun x : X => (Finset.univ.filter (fun y => B x y)).card ≤ r)).card ∧
          m - r ≤ (Finset.univ.filter (fun y : Y => (Finset.univ.filter (fun x => B x y)).card ≤ q)).card)) :
    HasBipHamCycle m B := by
  classical
  -- Induction on the number of missing edges `miss(B) = |{(x, y) | ¬B x y}|`.
  have hgen : ∀ (n : ℕ) (B : X → Y → Prop),
      (Finset.univ.filter (fun p : X × Y => ¬B p.1 p.2)).card = n →
      (∀ r q : ℕ, r < m → q < m → r + q ≤ m →
        ¬(m - q ≤ (Finset.univ.filter (fun x : X => (Finset.univ.filter (fun y => B x y)).card ≤ r)).card ∧
          m - r ≤ (Finset.univ.filter (fun y : Y => (Finset.univ.filter (fun x => B x y)).card ≤ q)).card)) →
      HasBipHamCycle m B := by
    intro n
    induction n with
    | zero =>
      intro B hmiss _
      have hall : ∀ x y, B x y := by
        intro x y
        by_contra hno
        have hmem : (x, y) ∈ Finset.univ.filter (fun p : X × Y => ¬B p.1 p.2) := by simp [hno]
        have hpos : 0 < (Finset.univ.filter (fun p : X × Y => ¬B p.1 p.2)).card :=
          Finset.card_pos.mpr ⟨(x, y), hmem⟩
        omega
      let f : Fin m ≃ X := (Fintype.equivFinOfCardEq hX).symm
      let g : Fin m ≃ Y := (Fintype.equivFinOfCardEq hY).symm
      exact ⟨f, g, fun i => ⟨hall _ _, hall _ _⟩⟩
    | succ n ih =>
      intro B hmiss hchvB
      let M : Finset (X × Y) := Finset.univ.filter (fun p : X × Y => ¬B p.1 p.2)
      have hMcard : M.card = n + 1 := hmiss
      have hMne : M.Nonempty := Finset.card_pos.mp (by omega)
      let degX (x : X) := (Finset.univ.filter (fun y => B x y)).card
      let degY (y : Y) := (Finset.univ.filter (fun x => B x y)).card
      obtain ⟨⟨x0, y0⟩, hpM, hpmax⟩ :=
        Finset.exists_max_image M (fun p => degX p.1 + degY p.2) hMne
      have hno : ¬B x0 y0 := (Finset.mem_filter.mp hpM).2
      have hsum_ge : m + 1 ≤ degX x0 + degY y0 := by
        by_contra hle
        set r := degX x0
        set q := degY y0
        have hr_lt : r < m := by
          have hsub : Finset.univ.filter (fun y => B x0 y) ⊆ Finset.univ.erase y0 := by
            intro y hy; rw [Finset.mem_erase]
            refine ⟨fun heq => hno (heq ▸ (Finset.mem_filter.mp hy).2), Finset.mem_univ y⟩
          have hle' := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_univ y0), Finset.card_univ, hY] at hle'
          change (Finset.univ.filter (fun y => B x0 y)).card < m
          omega
        have hq_lt : q < m := by
          have hsub : Finset.univ.filter (fun x => B x y0) ⊆ Finset.univ.erase x0 := by
            intro x hx; rw [Finset.mem_erase]
            refine ⟨fun heq => hno (heq ▸ (Finset.mem_filter.mp hx).2), Finset.mem_univ x⟩
          have hle' := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_univ x0), Finset.card_univ, hX] at hle'
          change (Finset.univ.filter (fun x => B x y0)).card < m
          omega
        have hXcnt : m - q ≤ (Finset.univ.filter (fun x : X => degX x ≤ r)).card := by
          have hsub : Finset.univ.filter (fun x : X => ¬B x y0) ⊆
              Finset.univ.filter (fun x : X => degX x ≤ r) := by
            intro x hx
            have hnx : ¬B x y0 := (Finset.mem_filter.mp hx).2
            have hle_max := hpmax (x, y0) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnx⟩)
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, by dsimp [r, q] at hle_max ⊢; omega⟩
          have hcompl : q + (Finset.univ.filter (fun x : X => ¬B x y0)).card = m := by
            rw [← hX, ← Finset.card_univ]
            dsimp [q, degY]
            rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
            calc ∑ x : X, ((if B x y0 then 1 else 0) + (if ¬B x y0 then 1 else 0))
                = ∑ _x : X, 1 := Finset.sum_congr rfl (fun x _ => by split_ifs <;> omega)
              _ = (Finset.univ : Finset X).card := by simp
          have hle' := Finset.card_le_card hsub
          omega
        have hYcnt : m - r ≤ (Finset.univ.filter (fun y : Y => degY y ≤ q)).card := by
          have hsub : Finset.univ.filter (fun y : Y => ¬B x0 y) ⊆
              Finset.univ.filter (fun y : Y => degY y ≤ q) := by
            intro y hy
            have hny : ¬B x0 y := (Finset.mem_filter.mp hy).2
            have hle_max := hpmax (x0, y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hny⟩)
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, by dsimp [r, q] at hle_max ⊢; omega⟩
          have hcompl : r + (Finset.univ.filter (fun y : Y => ¬B x0 y)).card = m := by
            rw [← hY, ← Finset.card_univ]
            dsimp [r, degX]
            rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
            calc ∑ y : Y, ((if B x0 y then 1 else 0) + (if ¬B x0 y then 1 else 0))
                = ∑ _y : Y, 1 := Finset.sum_congr rfl (fun y _ => by split_ifs <;> omega)
              _ = (Finset.univ : Finset Y).card := by simp
          have hle' := Finset.card_le_card hsub
          omega
        exact hchvB r q hr_lt hq_lt (by omega) ⟨hXcnt, hYcnt⟩
      -- Add edge `(x0, y0)` to form `B'`, apply IH, then `bip_closure_step`!
      let B' : X → Y → Prop := fun x y => B x y ∨ (x = x0 ∧ y = y0)
      have hmiss' : (Finset.univ.filter (fun p : X × Y => ¬B' p.1 p.2)).card = n := by
        have heq : Finset.univ.filter (fun p : X × Y => ¬B' p.1 p.2) = M.erase (x0, y0) := by
          ext ⟨x, y⟩
          simp only [M, B', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
            ne_eq, Prod.mk.injEq, not_or, not_and]
          tauto
        rw [heq, Finset.card_erase_of_mem hpM, hmiss]; omega
      have hchvB' : ∀ r q : ℕ, r < m → q < m → r + q ≤ m →
          ¬(m - q ≤ (Finset.univ.filter (fun x : X => (Finset.univ.filter (fun y => B' x y)).card ≤ r)).card ∧
            m - r ≤ (Finset.univ.filter (fun y : Y => (Finset.univ.filter (fun x => B' x y)).card ≤ q)).card) := by
        intro r q hr hq hrq ⟨h1, h2⟩
        have hsub1 : Finset.univ.filter (fun x : X => (Finset.univ.filter (fun y => B' x y)).card ≤ r) ⊆
            Finset.univ.filter (fun x : X => degX x ≤ r) := by
          intro x hx
          have hdeg_le : degX x ≤ (Finset.univ.filter (fun y => B' x y)).card :=
            Finset.card_le_card (fun y hy => Finset.mem_filter.mpr
              ⟨Finset.mem_univ y, Or.inl (Finset.mem_filter.mp hy).2⟩)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, le_trans hdeg_le (Finset.mem_filter.mp hx).2⟩
        have hsub2 : Finset.univ.filter (fun y : Y => (Finset.univ.filter (fun x => B' x y)).card ≤ q) ⊆
            Finset.univ.filter (fun y : Y => degY y ≤ q) := by
          intro y hy
          have hdeg_le : degY y ≤ (Finset.univ.filter (fun x => B' x y)).card :=
            Finset.card_le_card (fun x hx => Finset.mem_filter.mpr
              ⟨Finset.mem_univ x, Or.inl (Finset.mem_filter.mp hx).2⟩)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, le_trans hdeg_le (Finset.mem_filter.mp hy).2⟩
        exact hchvB r q hr hq hrq
          ⟨le_trans h1 (Finset.card_le_card hsub1), le_trans h2 (Finset.card_le_card hsub2)⟩
      have hham' := ih B' (by convert hmiss') (by convert hchvB')
      exact bip_closure_step hm2 hno hsum_ge hham'
  exact hgen _ B rfl hchv

/-! ### Converting a Padded Bipartite Hamiltonian Cycle into a Split-Graph Hamiltonian Path -/

/-- If the padded bipartite graph `B'` on `(K ⊕ Unit)` vs `(I ⊕ Fin (s + 1 - t))` (with dummy
vertices universal) has a Hamiltonian cycle, then the split graph `G = (K, I)` is traceable. -/
lemma split_hasHamiltonianPath_of_padded_bipHamCycle
    {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {G : SimpleGraph α} {K I : Finset α} (hS : IsSplitGraph G K I)
    (_hts : I.card ≤ K.card + 1)
    (hham : HasBipHamCycle (K.card + 1)
      (X := ↥K ⊕ Unit) (Y := ↥I ⊕ Fin (K.card + 1 - I.card))
      (fun x y => match x, y with
        | Sum.inl kx, Sum.inl iy => G.Adj kx.1 iy.1
        | _, _ => True)) :
    HasHamiltonianPath G := by
  classical
  set s := K.card
  set t := I.card
  set m := s + 1
  have hm_pos : 1 ≤ m := by omega
  obtain ⟨f, g, hcyc⟩ := hham
  -- Rotate `(f, g)` so `f' 0 = Sum.inr ()`.
  let i0 : Fin m := f.symm (Sum.inr ())
  let rot : Fin m → Fin m := fun j => ⟨(i0.1 + j.1) % m, Nat.mod_lt _ hm_pos⟩
  let rotInv : Fin m → Fin m := fun j => ⟨(j.1 + m - i0.1) % m, Nat.mod_lt _ hm_pos⟩
  have hrot_left : Function.LeftInverse rotInv rot := by
    intro j; apply Fin.ext; dsimp [rot, rotInv]
    set v := (i0.1 + j.1) % m
    have hvlt : v < m := Nat.mod_lt _ hm_pos
    by_cases hij : i0.1 + j.1 < m
    · have hv : v = i0.1 + j.1 := Nat.mod_eq_of_lt hij
      rw [hv, show i0.1 + j.1 + m - i0.1 = j.1 + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
    · have hv : v = i0.1 + j.1 - m := by
        have h1 : i0.1 + j.1 = (i0.1 + j.1 - m) + m := by omega
        calc v = ((i0.1 + j.1 - m) + m) % m := by rw [← h1]
          _ = (i0.1 + j.1 - m) % m := Nat.add_mod_right _ m
          _ = i0.1 + j.1 - m := Nat.mod_eq_of_lt (by omega)
      rw [hv, show i0.1 + j.1 - m + m - i0.1 = j.1 by omega, Nat.mod_eq_of_lt j.2]
  have hrot_right : Function.RightInverse rotInv rot := by
    intro j; apply Fin.ext; dsimp [rot, rotInv]
    rw [Nat.add_mod_mod, show i0.1 + (j.1 + m - i0.1) = j.1 + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
  let eR : Fin m ≃ Fin m := ⟨rot, rotInv, hrot_left, hrot_right⟩
  let f' := eR.trans f
  let g' := eR.trans g
  have hf'0 : f' ⟨0, hm_pos⟩ = Sum.inr () := by
    have h0 : rot ⟨0, hm_pos⟩ = i0 := Fin.ext (by simp [rot, Nat.mod_eq_of_lt i0.2])
    change f (rot ⟨0, hm_pos⟩) = Sum.inr ()
    rw [h0, Equiv.apply_symm_apply]
  have hf'_pos : ∀ (j : Fin m), 0 < j.1 → ∃ kx : ↥K, f' j = Sum.inl kx := by
    intro j hj
    cases hfj : f' j with
    | inl kx => exact ⟨kx, rfl⟩
    | inr u =>
      cases u
      have : j = ⟨0, hm_pos⟩ := f'.injective (hfj.trans hf'0.symm)
      have hval := congrArg Fin.val this; dsimp at hval; omega
  -- Build the alternating list on `X ⊕ Y`, starting at `g' 0, f' 1, g' 1, ..., f' (m-1), g' (m-1)`,
  -- dropping `Sum.inr` dummy vertices in `Y`!
  let optY (j : Fin m) : List α :=
    match g' j with
    | Sum.inl iy => [iy.1]
    | Sum.inr _ => []
  let optX (j : Fin m) : List α :=
    match f' j with
    | Sum.inl kx => [kx.1]
    | Sum.inr _ => []
  -- Construct `L` recursively from index `0` up to `m - 1`:
  -- `L_raw = (List.finRange m).flatMap (fun j => optX j ++ optY j)` (note `optX 0 = []`!).
  let L : List α := (List.finRange m).flatMap (fun j => optX j ++ optY j)
  -- Check `L` covers every vertex of `α`.
  have hcov : ∀ v : α, v ∈ L := by
    intro v
    rcases hS.mem_K_or_I v with hvK | hvI
    · let j := f'.symm (Sum.inl ⟨v, hvK⟩)
      rw [List.mem_flatMap]
      refine ⟨j, List.mem_finRange j, List.mem_append_left _ ?_⟩
      simp [optX, j]
    · let j := g'.symm (Sum.inl ⟨v, hvI⟩)
      rw [List.mem_flatMap]
      refine ⟨j, List.mem_finRange j, List.mem_append_right _ ?_⟩
      simp [optY, j]
  let buildFrom (k : ℕ) : List α :=
    ((List.finRange m).drop k).flatMap (fun j => optX j ++ optY j)
  have hL_eq : L = buildFrom 0 := by simp [L, buildFrom]
  have hbuild_step : ∀ (k : ℕ) (hk : k < m),
      buildFrom k = optX ⟨k, hk⟩ ++ optY ⟨k, hk⟩ ++ buildFrom (k + 1) := by
    intro k hk
    have hdrop : (List.finRange m).drop k = ⟨k, hk⟩ :: (List.finRange m).drop (k + 1) := by
      rw [List.drop_eq_getElem_cons (by simp [hk])]
      simp
    simp only [buildFrom, hdrop, List.flatMap_cons, List.append_assoc]
  have hbuild_end : buildFrom m = [] := by
    have hnil : (List.finRange m).drop m = [] := List.drop_eq_nil_iff.mpr (by simp)
    simp [buildFrom, hnil]
  -- Prove `L.Nodup` via `List.nodup_flatMap`.
  have hnd : L.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun j _ => ?_, ?_⟩
    · cases hfj : f' j with
      | inr _ =>
        cases hgj : g' j with
        | inr _ => simp [optX, optY, hfj, hgj]
        | inl iy => simp [optX, optY, hfj, hgj]
      | inl kx =>
        cases hgj : g' j with
        | inr _ => simp [optX, optY, hfj, hgj]
        | inl iy =>
          have hne : kx.1 ≠ iy.1 := fun h => hS.not_mem_I_of_mem_K kx.2 (h ▸ iy.2)
          simp [optX, optY, hfj, hgj, hne]
    · refine (List.nodup_finRange m).imp_of_mem (fun {j1 j2} _ _ hne => ?_)
      change List.Disjoint (optX j1 ++ optY j1) (optX j2 ++ optY j2)
      rw [List.disjoint_left]
      intro v hv1 hv2
      have hmem : ∀ (j : Fin m), v ∈ optX j ++ optY j →
          (∃ hx : v ∈ K, f' j = Sum.inl ⟨v, hx⟩) ∨ (∃ hi : v ∈ I, g' j = Sum.inl ⟨v, hi⟩) := by
        intro j hv
        rcases List.mem_append.mp hv with h1 | h2
        · cases hfj : f' j with
          | inr _ => simp [optX, hfj] at h1
          | inl kx =>
            have hvx : v = kx.1 := by simpa [optX, hfj] using h1
            have hvK : v ∈ K := hvx ▸ kx.2
            exact Or.inl ⟨hvK, congrArg Sum.inl (Subtype.ext hvx.symm)⟩
        · cases hgj : g' j with
          | inr _ => simp [optY, hgj] at h2
          | inl iy =>
            have hvi : v = iy.1 := by simpa [optY, hgj] using h2
            have hvI : v ∈ I := hvi ▸ iy.2
            exact Or.inr ⟨hvI, congrArg Sum.inl (Subtype.ext hvi.symm)⟩
      rcases hmem j1 hv1 with ⟨hx1, hf1⟩ | ⟨hi1, hg1⟩ <;>
        rcases hmem j2 hv2 with ⟨hx2, hf2⟩ | ⟨hi2, hg2⟩
      · exact hne (f'.injective (hf1.trans hf2.symm))
      · exact hS.not_mem_I_of_mem_K hx1 hi2
      · exact hS.not_mem_I_of_mem_K hx2 hi1
      · exact hne (g'.injective (hg1.trans hg2.symm))
  -- Prove `(buildFrom k).IsChain G.Adj` and head characterization by downward induction on `k`.
  have hbuild_inv : ∀ (d : ℕ) (hd : d ≤ m),
      let k := m - d
      (buildFrom k).IsChain G.Adj ∧
        ∀ (hk0 : 0 < k) (hkm : k < m) (kx : ↥K), f' ⟨k, hkm⟩ = Sum.inl kx →
          ∃ t : List α, buildFrom k = kx.1 :: t := by
    intro d
    induction d with
    | zero =>
      intro _
      simp only [Nat.sub_zero, hbuild_end]
      exact ⟨by simp, fun _ hkm => by omega⟩
    | succ d ih =>
      intro hd
      set k := m - (d + 1)
      have hkm : k < m := by omega
      have hk1 : k + 1 = m - d := by omega
      obtain ⟨hch_next, hhead_next⟩ := ih (by omega)
      rw [← hk1] at hch_next hhead_next
      have hstep := hbuild_step k hkm
      have hrot_next : ∀ (hkm1 : k + 1 < m), finNext (rot ⟨k, hkm⟩) = rot ⟨k + 1, hkm1⟩ := by
        intro hkm1; apply Fin.ext
        change ((i0.1 + k) % m + 1) % m = (i0.1 + (k + 1)) % m
        rw [Nat.mod_add_mod, Nat.add_assoc]
      -- First build `optY ⟨k, hkm⟩ ++ buildFrom (k + 1)`.
      have hYbuild_ch : (optY ⟨k, hkm⟩ ++ buildFrom (k + 1)).IsChain G.Adj := by
        cases hgk : g' ⟨k, hkm⟩ with
        | inr _ => simpa [optY, hgk] using hch_next
        | inl iy =>
          simp only [optY, hgk, List.singleton_append]
          by_cases hkm1 : k + 1 < m
          · obtain ⟨kx_next, hfk1⟩ := hf'_pos ⟨k + 1, hkm1⟩ (Nat.succ_pos k)
            obtain ⟨t, ht⟩ := hhead_next (by omega) hkm1 kx_next hfk1
            rw [ht, List.isChain_cons_cons]
            refine ⟨?_, ht ▸ hch_next⟩
            have hadjB := (hcyc (rot ⟨k, hkm⟩)).2
            rw [hrot_next hkm1] at hadjB
            change (match f' ⟨k + 1, hkm1⟩, g' ⟨k, hkm⟩ with
              | Sum.inl kx, Sum.inl iy => G.Adj kx.1 iy.1
              | _, _ => True) at hadjB
            rw [hfk1, hgk] at hadjB
            exact hadjB.symm
          · have hkeq : k + 1 = m := by omega
            rw [hkeq, hbuild_end]; simp
      constructor
      · rw [hstep]
        by_cases hk0 : k = 0
        · have hX0 : optX ⟨k, hkm⟩ = [] := by
            have : f' ⟨k, hkm⟩ = Sum.inr () := by
              convert hf'0 using 2; exact Fin.ext hk0
            simp [optX, this]
          simpa [hX0] using hYbuild_ch
        · obtain ⟨kx, hfk⟩ := hf'_pos ⟨k, hkm⟩ (Nat.pos_of_ne_zero hk0)
          have hXk : optX ⟨k, hkm⟩ = [kx.1] := by simp [optX, hfk]
          rw [hXk, List.append_assoc, List.singleton_append]
          cases hgk : g' ⟨k, hkm⟩ with
          | inl iy =>
            simp only [optY, hgk, List.singleton_append] at hYbuild_ch ⊢
            rw [List.isChain_cons_cons]
            refine ⟨?_, hYbuild_ch⟩
            have hadjB := (hcyc (rot ⟨k, hkm⟩)).1
            change (match f' ⟨k, hkm⟩, g' ⟨k, hkm⟩ with
              | Sum.inl kx, Sum.inl iy => G.Adj kx.1 iy.1
              | _, _ => True) at hadjB
            rw [hfk, hgk] at hadjB
            exact hadjB
          | inr _ =>
            simp only [optY, hgk, List.nil_append] at hYbuild_ch ⊢
            by_cases hkm1 : k + 1 < m
            · obtain ⟨kx_next, hfk1⟩ := hf'_pos ⟨k + 1, hkm1⟩ (Nat.succ_pos k)
              obtain ⟨t, ht⟩ := hhead_next (by omega) hkm1 kx_next hfk1
              rw [ht, List.isChain_cons_cons]
              refine ⟨?_, ht ▸ hch_next⟩
              have hne : kx.1 ≠ kx_next.1 := by
                intro heq
                have hkx_eq : kx = kx_next := Subtype.ext heq
                have hf_eq : f' ⟨k, hkm⟩ = f' ⟨k + 1, hkm1⟩ := by rw [hfk, hfk1, hkx_eq]
                have hval := congrArg Fin.val (f'.injective hf_eq); dsimp at hval; omega
              exact hS.clique kx.2 kx_next.2 hne
            · have hkeq : k + 1 = m := by omega
              rw [hkeq, hbuild_end]; simp
      · intro hk0 hkm' kx hfk
        rw [hstep]
        have hXk : optX ⟨k, hkm⟩ = [kx.1] := by
          have : f' ⟨k, hkm⟩ = Sum.inl kx := hfk
          simp [optX, this]
        exact ⟨optY ⟨k, hkm⟩ ++ buildFrom (k + 1), by rw [hXk, List.append_assoc, List.singleton_append]⟩
  have hch : L.IsChain G.Adj := by
    rw [hL_eq]
    simpa [Nat.sub_self] using (hbuild_inv m le_rfl).1
  exact hasHamiltonianPath_of_chain L hnd hch hcov

/-! ### Dense-Clique Split Traceability (`|K| < 2 * κ(G)`, All `κ ≥ 1`) -/

/-- **Dense-Clique Split-Graph Traceability for WOWII #199 (All `κ ≥ 1`)**:
Every connected split graph `G = (K, I)` satisfying `largestInducedTreeSize G - 2 ≤ κ(G)` with
`|K| < 2 * κ(G)` has a Hamiltonian path. -/
theorem split_wow199_of_card_clique_lt_two_mul
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) {K I : Finset α} (hS : IsSplitGraph G K I)
    (hconn : G.Connected)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (hKlt : K.card < 2 * vertexConnectivity G) :
    HasHamiltonianPath G := by
  classical
  by_cases hI1 : I.card ≤ 1
  · exact split_traceable_of_card_indep_le_one hS hconn hI1
  have hI2 : 2 ≤ I.card := by omega
  set k := vertexConnectivity G
  set s := K.card
  set t := I.card
  have hk1 : 1 ≤ k := one_le_vertexConnectivity_of_connected hconn
  have htree : largestInducedTreeSize G ≤ k + 2 := by omega
  have hdegI : ∀ u ∈ I, k ≤ (K.filter (G.Adj u)).card :=
    fun u hu => split_vertexConnectivity_le_deg hS hI2 hu
  have hts : t ≤ s + 1 := (split_plotkin_bound hS hk1 htree hdegI).2
  have hks : k ≤ s := by
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
    have h1 := hdegI u hu
    have h2 : (K.filter (G.Adj u)).card ≤ s := Finset.card_filter_le K _
    omega
  set m := s + 1
  set qDummy := m - t
  have hm2 : 2 ≤ m := by omega
  let X := ↥K ⊕ Unit
  let Y := ↥I ⊕ Fin qDummy
  let B : X → Y → Prop := fun x y =>
    match x, y with
    | Sum.inl kx, Sum.inl iy => G.Adj kx.1 iy.1
    | _, _ => True
  have hXcard : Fintype.card X = m := by
    simp [X, m, s, Fintype.card_sum, Fintype.card_coe]
  have hYcard : Fintype.card Y = m := by
    simp [Y, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
    omega
  -- Compute degrees in `B`.
  have hdegX_dummy : (Finset.univ.filter (fun y : Y => B (Sum.inr ()) y)).card = m := by
    have : Finset.univ.filter (fun y : Y => B (Sum.inr ()) y) = Finset.univ := by
      ext y; simp [B]
    rw [this, Finset.card_univ, hYcard]
  have hdegY_dummy : ∀ d : Fin qDummy,
      (Finset.univ.filter (fun x : X => B x (Sum.inr d))).card = m := by
    intro d
    have : Finset.univ.filter (fun x : X => B x (Sum.inr d)) = Finset.univ := by
      ext x; cases x <;> simp [B]
    rw [this, Finset.card_univ, hXcard]
  have hdegX_real : ∀ kx : ↥K,
      (Finset.univ.filter (fun y : Y => B (Sum.inl kx) y)).card =
        (I.filter (G.Adj kx.1)).card + qDummy := by
    intro kx
    let fL : Finset Y := (Finset.univ.filter (fun iy : ↥I => G.Adj kx.1 iy.1)).map
      ⟨Sum.inl, Sum.inl_injective⟩
    let fR : Finset Y := (Finset.univ : Finset (Fin qDummy)).map ⟨Sum.inr, Sum.inr_injective⟩
    have heq : Finset.univ.filter (fun y : Y => B (Sum.inl kx) y) = fL ∪ fR := by
      ext y
      cases y with
      | inl iy => simp [fL, fR, B]
      | inr d => simp [fL, fR, B]
    have hdisj : Disjoint fL fR := by
      rw [Finset.disjoint_left]
      intro y h1 h2
      simp only [fL, fR, Finset.mem_map] at h1 h2
      obtain ⟨_, _, rfl⟩ := h1
      obtain ⟨_, _, heq'⟩ := h2
      exact Sum.inr_ne_inl heq'
    rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
      Finset.card_univ, Fintype.card_fin]
    congr 1
    refine Finset.card_bij (fun iy _ => iy.1) (fun iy hiy => ?_)
      (fun a _ b _ hab => Subtype.ext hab) (fun u hu => ?_)
    · exact Finset.mem_filter.mpr ⟨iy.2, (Finset.mem_filter.mp hiy).2⟩
    · exact ⟨⟨u, (Finset.mem_filter.mp hu).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩, rfl⟩
  have hdegY_real : ∀ iy : ↥I,
      (Finset.univ.filter (fun x : X => B x (Sum.inl iy))).card =
        (K.filter (G.Adj iy.1)).card + 1 := by
    intro iy
    let fL : Finset X := (Finset.univ.filter (fun kx : ↥K => G.Adj kx.1 iy.1)).map
      ⟨Sum.inl, Sum.inl_injective⟩
    let fR : Finset X := {Sum.inr ()}
    have heq : Finset.univ.filter (fun x : X => B x (Sum.inl iy)) = fL ∪ fR := by
      ext x
      cases x with
      | inl kx => simp [fL, fR, B]
      | inr u => cases u; simp [fL, fR, B]
    have hdisj : Disjoint fL fR := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      simp only [fL, fR, Finset.mem_map, Finset.mem_singleton] at h1 h2
      obtain ⟨_, _, rfl⟩ := h1
      exact Sum.inl_ne_inr h2
    rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_singleton]
    congr 1
    refine Finset.card_bij (fun kx _ => kx.1) (fun kx hkx => ?_)
      (fun a _ b _ hab => Subtype.ext hab) (fun x hx => ?_)
    · exact Finset.mem_filter.mpr ⟨kx.2, (Finset.mem_filter.mp hkx).2.symm⟩
    · exact ⟨⟨x, (Finset.mem_filter.mp hx).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.symm⟩, rfl⟩
  -- Verify the Bondy–Chvátal condition on `B`!
  have hham : HasBipHamCycle m B := by
    refine bipartite_chvatal_hamiltonian hm2 hXcard hYcard B ?_
    intro r q hr hq hrq ⟨hXcnt, hYcnt⟩
    -- Since `r < m`, `Y_{≤ q}` is nonempty; dummy vertices in `Y` have degree `m > q`, so `q ≥ k + 1`.
    have hYne : (Finset.univ.filter (fun y : Y =>
        (Finset.univ.filter (fun x : X => B x y)).card ≤ q)).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨y1, hy1⟩ := hYne
    have hy1_deg : (Finset.univ.filter (fun x : X => B x y1)).card ≤ q :=
      (Finset.mem_filter.mp hy1).2
    have hq_ge : k + 1 ≤ q := by
      cases y1 with
      | inr d => rw [hdegY_dummy d] at hy1_deg; omega
      | inl iy =>
        rw [hdegY_real iy] at hy1_deg
        have := hdegI iy.1 iy.2
        omega
    set p := m - q
    have hp_pos : 1 ≤ p := by omega
    have hp_lt_k : p < k := by omega
    have hr_le_p : r ≤ p := by omega
    -- Extract the subset `A ⊆ K` of real clique vertices with `deg_B ≤ r`.
    let A : Finset α := K.filter (fun x => (I.filter (G.Adj x)).card + qDummy ≤ r)
    have hA_card_ge : p ≤ A.card := by
      have hcard_eq : A.card = (Finset.univ.filter (fun x : X =>
          (Finset.univ.filter (fun y : Y => B x y)).card ≤ r)).card := by
        refine Finset.card_bij (fun x hx => Sum.inl ⟨x, (Finset.mem_filter.mp hx).1⟩)
          (fun x hx => ?_) (fun x1 _ x2 _ heq => ?_) (fun x hx => ?_)
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hEq : (Finset.univ.filter (fun y : Y => B (Sum.inl ⟨x, (Finset.mem_filter.mp hx).1⟩) y)).card =
              (I.filter (G.Adj x)).card + qDummy := by convert hdegX_real ⟨x, (Finset.mem_filter.mp hx).1⟩
          have hle := (Finset.mem_filter.mp hx).2
          omega
        · exact congrArg Subtype.val (Sum.inl.inj heq)
        · cases x with
          | inl kx =>
            have hle := (Finset.mem_filter.mp hx).2
            have hEq : (Finset.univ.filter (fun y : Y => B (Sum.inl kx) y)).card =
                (I.filter (G.Adj kx.1)).card + qDummy := by convert hdegX_real kx
            exact ⟨kx.1, Finset.mem_filter.mpr ⟨kx.2, by omega⟩, rfl⟩
          | inr u =>
            cases u
            have hle : (Finset.univ.filter (fun y : Y => B (Sum.inr ()) y)).card ≤ r := by
              convert (Finset.mem_filter.mp hx).2
            rw [hdegX_dummy] at hle
            omega
      omega
    have hA_sub : A ⊆ K := Finset.filter_subset _ K
    have hA_le_s : A.card ≤ s := Finset.card_le_card hA_sub
    obtain ⟨x0, hx0A⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    have hqDummy_le_p : qDummy ≤ p := by
      have := (Finset.mem_filter.mp hx0A).2
      omega
    set d := p - qDummy
    have hd_eq : p + t = s + 1 + d := by omega
    have hA_deg : ∀ x ∈ A, (I.filter (G.Adj x)).card ≤ d := by
      intro x hx
      have := (Finset.mem_filter.mp hx).2
      omega
    have hsum_lower : t * k ≤ ∑ x ∈ K, (I.filter (G.Adj x)).card := by
      rw [split_sum_deg_eq G K I]
      calc t * k = ∑ _u ∈ I, k := by simp [t]
        _ ≤ ∑ u ∈ I, (K.filter (G.Adj u)).card := Finset.sum_le_sum hdegI
    have hsum_split : ∑ x ∈ K, (I.filter (G.Adj x)).card =
        (∑ x ∈ A, (I.filter (G.Adj x)).card) + ∑ x ∈ K \ A, (I.filter (G.Adj x)).card := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hA_sub]
    have hcard_sdiff : (K \ A).card = s - A.card := Finset.card_sdiff_of_subset hA_sub
    by_cases hd0 : d = 0
    · -- Case `d = 0`: `x0 ∈ A` has no neighbors in `I`, so EVERY `y ∈ K \ A` has `|N_I(y)| ≤ k`!
      have hx0_empty : I.filter (G.Adj x0) = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hd0 ▸ hA_deg x0 hx0A))
      have hKA_le_k : ∀ y ∈ K \ A, (I.filter (G.Adj y)).card ≤ k := by
        intro y hy
        have hyK : y ∈ K := (Finset.mem_sdiff.mp hy).1
        have hyne : y ≠ x0 := fun heq => (Finset.mem_sdiff.mp hy).2 (heq ▸ hx0A)
        have hsd := split_symmDiff_bound hS htree hyK (hA_sub hx0A) hyne
        rw [hx0_empty, Finset.sdiff_empty] at hsd
        omega
      have hA_sum0 : ∑ x ∈ A, (I.filter (G.Adj x)).card = 0 :=
        Finset.sum_eq_zero (fun x hx => Nat.eq_zero_of_le_zero (hd0 ▸ hA_deg x hx))
      have hKA_sum : ∑ y ∈ K \ A, (I.filter (G.Adj y)).card ≤ (s - A.card) * k := by
        calc ∑ y ∈ K \ A, (I.filter (G.Adj y)).card
            ≤ ∑ _y ∈ K \ A, k := Finset.sum_le_sum hKA_le_k
          _ = (s - A.card) * k := by rw [Finset.sum_const, smul_eq_mul, hcard_sdiff]
      have htk_le : t * k ≤ (s - p) * k := by
        have hle1 : (s - A.card) * k ≤ (s - p) * k := Nat.mul_le_mul_right k (by omega)
        omega
      have ht_le_sp : t ≤ s - p := Nat.le_of_mul_le_mul_right htk_le hk1
      omega
    · -- Case `d ≥ 1`: identity `(s + 1 + d - p) * k - (p * d + (s - p) * (k + 1)) = (k - p) * (d - 1) + (2 * k - s) ≥ 1`!
      have hd1 : 1 ≤ d := by omega
      have hd_le_k1 : d ≤ k + 1 := by omega
      have hA_sum : ∑ x ∈ A, (I.filter (G.Adj x)).card ≤ A.card * d := by
        calc ∑ x ∈ A, (I.filter (G.Adj x)).card
            ≤ ∑ _x ∈ A, d := Finset.sum_le_sum hA_deg
          _ = A.card * d := by simp
      have hKA_sum : ∑ y ∈ K \ A, (I.filter (G.Adj y)).card ≤ (s - A.card) * (k + 1) := by
        calc ∑ y ∈ K \ A, (I.filter (G.Adj y)).card
            ≤ ∑ _y ∈ K \ A, (k + 1) :=
              Finset.sum_le_sum (fun y hy => split_star_bound hS htree (Finset.mem_sdiff.mp hy).1)
          _ = (s - A.card) * (k + 1) := by rw [Finset.sum_const, smul_eq_mul, hcard_sdiff]
      have hmono : A.card * d + (s - A.card) * (k + 1) ≤ p * d + (s - p) * (k + 1) := by
        have h1 : A.card * d = p * d + (A.card - p) * d := by
          rw [← Nat.add_mul, Nat.add_sub_of_le hA_card_ge]
        have h2 : (s - p) * (k + 1) = (s - A.card) * (k + 1) + (A.card - p) * (k + 1) := by
          rw [← Nat.add_mul, show s - A.card + (A.card - p) = s - p by omega]
        have h3 : (A.card - p) * d ≤ (A.card - p) * (k + 1) :=
          Nat.mul_le_mul_left (A.card - p) hd_le_k1
        omega
      have htk_le : t * k ≤ p * d + (s - p) * (k + 1) := by omega
      -- Expand `t * k + p * k = (s + 1 + d) * k` and compare with `p * d + (s - p) * (k + 1) + p * k`.
      have hlhs : t * k + p * k = s * k + k + d * k := by
        rw [← Nat.add_mul, show t + p = s + 1 + d by omega, Nat.add_mul, Nat.add_mul, Nat.one_mul]
      have hrhs : p * d + (s - p) * (k + 1) + p * k = p * d + s * k + (s - p) := by
        have hsp : (s - p) * (k + 1) + p * k = s * k + (s - p) := by
          rw [Nat.mul_add, Nat.mul_one]
          have : (s - p) * k + p * k = s * k := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          omega
        omega
      -- Now `s * k + k + d * k ≤ p * d + s * k + (s - p)` ⇒ `k + d * k + p ≤ p * d + s`.
      -- Yet `d * k = p * d + (k - p) * d` and `(k - p) * d ≥ (k - p) * 1 = k - p`, giving `2 * k ≤ s`!
      have hdk : d * k = p * d + (k - p) * d := by
        calc d * k = k * d := Nat.mul_comm d k
          _ = (p + (k - p)) * d := by rw [Nat.add_sub_of_le (by omega)]
          _ = p * d + (k - p) * d := Nat.add_mul p (k - p) d
      have hkpd : k - p ≤ (k - p) * d := by
        calc k - p = (k - p) * 1 := (Nat.mul_one _).symm
          _ ≤ (k - p) * d := Nat.mul_le_mul_left (k - p) hd1
      omega
  exact split_hasHamiltonianPath_of_padded_bipHamCycle hS hts (by
    obtain ⟨f, g, hcyc⟩ := hham
    refine ⟨f, g, fun i => ⟨?_, ?_⟩⟩
    · have h1 := (hcyc i).1
      cases hf : f i <;> cases hg : g i
      · simpa [B, hf, hg] using h1
      all_goals trivial
    · have h2 := (hcyc i).2
      cases hf : f (finNext i) <;> cases hg : g i
      · simpa [B, hf, hg] using h2
      all_goals trivial)

/-! ### Inductive Reinsertion Lemmas for Split Graphs -/

/-- Helper: extract a `Nodup`, `IsChain G.Adj` list on `α` covering all of `{z}ᶜ` from a
Hamiltonian path of `G.induce ({z}ᶜ)`. -/
private lemma hamPath_delete_to_list
    {α : Type*} [DecidableEq α]
    {G : SimpleGraph α} {z : α}
    (hham : HasHamiltonianPath (G.induce ({z}ᶜ : Set α))) :
    ∃ (L : List α), L ≠ [] ∧ L.Nodup ∧ L.IsChain G.Adj ∧ z ∉ L ∧ ∀ v : α, v ≠ z → v ∈ L := by
  obtain ⟨a, b, p, hp⟩ := hham
  let L : List α := p.support.map Subtype.val
  have hLnd : L.Nodup := by
    have hnd_p : p.support.Nodup := by
      rw [List.nodup_iff_count_le_one]
      intro v
      have hc := hp v
      convert le_of_eq hc
    exact hnd_p.map Subtype.val_injective
  have hLch : L.IsChain G.Adj := by
    have hmap : ∀ (l : List ↥({z}ᶜ : Set α)),
        l.IsChain (G.induce ({z}ᶜ : Set α)).Adj → (l.map Subtype.val).IsChain G.Adj := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons x t ih =>
        intro hch
        cases t with
        | nil => simp
        | cons w rest =>
          rw [List.map_cons, List.map_cons, List.isChain_cons_cons]
          exact ⟨(List.isChain_cons_cons.mp hch).1, ih (List.isChain_cons_cons.mp hch).2⟩
    exact hmap p.support p.isChain_adj_support
  have hLcov : ∀ v : α, v ≠ z → v ∈ L := by
    intro v hvz
    have hmem : (⟨v, hvz⟩ : ↥({z}ᶜ : Set α)) ∈ p.support := by
      have hc := hp ⟨v, hvz⟩
      have hpos : 0 < p.support.count ⟨v, hvz⟩ := by
        rw [show p.support.count ⟨v, hvz⟩ = 1 by convert hc]
        exact Nat.zero_lt_one
      exact List.count_pos_iff.mp hpos
    exact List.mem_map.mpr ⟨⟨v, hvz⟩, hmem, rfl⟩
  have hz_not_L : z ∉ L := by
    intro hzL
    obtain ⟨v, _, hv⟩ := List.mem_map.mp hzL
    exact v.2 (Set.mem_singleton_iff.mpr hv)
  have hLne : L ≠ [] := by
    intro h; exact p.support_ne_nil (List.map_eq_nil_iff.mp h)
  exact ⟨L, hLne, hLnd, hLch, hz_not_L, hLcov⟩

/-- Helper: insert `z ∉ L` at position `j` (between `L[j - 1]` and `L[j]` when `0 < j < L.length`,
or at the front when `j = 0`, or at the back when `j = L.length`) to extend a Hamiltonian path of
`G - z` to `G`. -/
private lemma hasHamiltonianPath_insert_at
    {α : Type*} [DecidableEq α] [Nonempty α]
    {G : SimpleGraph α} {z : α}
    {L : List α} (hLnd : L.Nodup) (hLch : L.IsChain G.Adj)
    (hz : z ∉ L) (hLcov : ∀ v : α, v ≠ z → v ∈ L)
    (L1 L2 : List α) (hsplit : L = L1 ++ L2)
    (hleft : ∀ a ∈ L1.getLast?, G.Adj a z)
    (hright : ∀ b ∈ L2.head?, G.Adj z b) :
    HasHamiltonianPath G := by
  subst hsplit
  have hnd1 : L1.Nodup := (List.nodup_append.mp hLnd).1
  have hnd2 : L2.Nodup := (List.nodup_append.mp hLnd).2.1
  have hdisj12 : ∀ a ∈ L1, ∀ b ∈ L2, a ≠ b := (List.nodup_append.mp hLnd).2.2
  have hz1 : z ∉ L1 := fun h => hz (List.mem_append_left L2 h)
  have hz2 : z ∉ L2 := fun h => hz (List.mem_append_right L1 h)
  have hch1 : L1.IsChain G.Adj := (List.isChain_append.mp hLch).1
  have hch2 : L2.IsChain G.Adj := (List.isChain_append.mp hLch).2.1
  let L' : List α := L1 ++ (z :: L2)
  have hnd' : L'.Nodup := by
    rw [List.nodup_append]
    refine ⟨hnd1, List.nodup_cons.mpr ⟨hz2, hnd2⟩, fun a ha b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb2
    · exact fun heq => hz1 (heq ▸ ha)
    · exact hdisj12 a ha b hb2
  have hch_zL2 : (z :: L2).IsChain G.Adj := by
    cases L2 with
    | nil => simp
    | cons b t =>
      rw [List.isChain_cons_cons]
      exact ⟨hright b (by simp), hch2⟩
  have hch' : L'.IsChain G.Adj := by
    rw [List.isChain_append]
    refine ⟨hch1, hch_zL2, fun a ha b hb => ?_⟩
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
    rw [← hb]
    exact hleft a ha
  refine hasHamiltonianPath_of_chain L' hnd' hch' (fun v => ?_)
  by_cases hvz : v = z
  · subst hvz; exact List.mem_append_right L1 (List.mem_cons_self ..)
  · rcases List.mem_append.mp (hLcov v hvz) with h1 | h2
    · exact List.mem_append_left _ h1
    · exact List.mem_append_right _ (List.mem_cons_of_mem z h2)

/-- **Clique-Vertex Reinsertion (with any `I`-neighbor)**:
In any split graph `G = (K, I)`, if `y ∈ K` is adjacent to at least one `u ∈ I` and `G - y` has a
Hamiltonian path, then `G` has a Hamiltonian path. -/
lemma split_clique_vertex_reinsertion_of_adj_indep
    {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {G : SimpleGraph α} {K I : Finset α} (hS : IsSplitGraph G K I)
    {y u : α} (hyK : y ∈ K) (huI : u ∈ I) (hyu : G.Adj y u)
    (hham : HasHamiltonianPath (G.induce ({y}ᶜ : Set α))) :
    HasHamiltonianPath G := by
  obtain ⟨L, _, hLnd, hLch, hy_not_L, hLcov⟩ := hamPath_delete_to_list hham
  have huL : u ∈ L := hLcov u hyu.ne.symm
  obtain ⟨L1, L2, hsplit⟩ := List.append_of_mem huL
  -- `L = L1 ++ u :: L2`: insert `y` right before `u`!
  refine hasHamiltonianPath_insert_at hLnd hLch hy_not_L hLcov L1 (u :: L2) hsplit ?_ ?_
  · intro a ha
    have hau : G.Adj a u := by
      have h1 := (List.isChain_append.mp (hsplit ▸ hLch)).2.2 a ha u (by simp)
      exact h1
    have haK : a ∈ K := by
      rcases hS.mem_K_or_I a with haK | haI
      · exact haK
      · exact (hS.indep haI huI hau.ne hau).elim
    have hay : a ≠ y := fun heq =>
      hy_not_L (hsplit ▸ List.mem_append_left (u :: L2) (heq ▸ List.mem_of_mem_getLast? ha))
    exact hS.clique haK hyK hay
  · intro b hb
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
    rw [← hb]; exact hyu

/-- **Clique-Vertex Reinsertion (`|I| < |K|`)**:
In any split graph `G = (K, I)` with `|I| < |K|`, if `y ∈ K` and `G - y` has a Hamiltonian path,
then `G` has a Hamiltonian path (even if `y` has no neighbors in `I`). -/
lemma split_clique_vertex_reinsertion_of_card_lt
    {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {G : SimpleGraph α} {K I : Finset α} (hS : IsSplitGraph G K I)
    (hIK : I.card < K.card) {y : α} (hyK : y ∈ K)
    (hham : HasHamiltonianPath (G.induce ({y}ᶜ : Set α))) :
    HasHamiltonianPath G := by
  classical
  obtain ⟨L, hLne, hLnd, hLch, hy_not_L, hLcov⟩ := hamPath_delete_to_list hham
  -- Check if `L.head ∈ K` or `L.getLast ∈ K` or there is an adjacent `K-K` pair in `L`.
  by_cases hhead : L.head hLne ∈ K
  · refine hasHamiltonianPath_insert_at hLnd hLch hy_not_L hLcov [] L rfl (by simp) (fun b hb => ?_)
    rw [Option.mem_def, List.head?_eq_some_head hLne] at hb
    rw [← Option.some.inj hb]
    exact hS.clique hyK hhead (fun heq => hy_not_L (heq ▸ List.head_mem hLne))
  · by_cases hlast : L.getLast hLne ∈ K
    · refine hasHamiltonianPath_insert_at hLnd hLch hy_not_L hLcov L [] (List.append_nil L).symm
        (fun a ha => ?_) (by simp)
      rw [Option.mem_def, List.getLast?_eq_some_getLast hLne] at ha
      rw [← Option.some.inj ha]
      exact hS.clique hlast hyK (fun heq => hy_not_L (heq ▸ List.getLast_mem hLne))
    · -- Both endpoints of `L` are in `I`; show there exists `L1, a, b, L2` with `a ∈ K ∧ b ∈ K`.
      have hcount_alt : ∀ (M : List α) (hM : M ≠ []), M.IsChain G.Adj →
          (∀ (M1 M2 : List α) (a b : α), M = M1 ++ a :: b :: M2 → ¬(a ∈ K ∧ b ∈ K)) →
          (M.countP (fun v => decide (v ∈ K))) +
            (if M.head hM ∈ I then 1 else 0) +
            (if M.getLast hM ∈ I then 1 else 0) ≤
            (M.countP (fun v => decide (v ∈ I))) + 1 := by
        intro M
        induction M with
        | nil => intro h; exact (h rfl).elim
        | cons x t ih =>
          intro _ hch hnoKK
          cases t with
          | nil =>
            rcases hS.mem_K_or_I x with hxK | hxI
            · simp [hxK, hS.not_mem_I_of_mem_K hxK]
            · simp [hxI, hS.not_mem_K_of_mem_I hxI]
          | cons w rest =>
            have hne' : w :: rest ≠ [] := List.cons_ne_nil w rest
            have hch' : (w :: rest).IsChain G.Adj := (List.isChain_cons_cons.mp hch).2
            have hxw : G.Adj x w := (List.isChain_cons_cons.mp hch).1
            have hnoKK' : ∀ M1 M2 a b, w :: rest = M1 ++ a :: b :: M2 → ¬(a ∈ K ∧ b ∈ K) := by
              intro M1 M2 a b heq
              exact hnoKK (x :: M1) M2 a b (by simp [heq])
            have hrec := ih hne' hch' hnoKK'
            have hnot_both_K : ¬(x ∈ K ∧ w ∈ K) := hnoKK [] rest x w rfl
            have hlast_eq : (x :: w :: rest).getLast (List.cons_ne_nil x (w :: rest)) =
                (w :: rest).getLast hne' := List.getLast_cons hne'
            rw [hlast_eq]
            simp only [List.countP_cons, List.head_cons] at hrec ⊢
            rcases hS.mem_K_or_I x with hxK | hxI
            · have hwI : w ∈ I := by
                rcases hS.mem_K_or_I w with hwK | hwI
                · exact (hnot_both_K ⟨hxK, hwK⟩).elim
                · exact hwI
              have hxnotI : x ∉ I := hS.not_mem_I_of_mem_K hxK
              simp only [hxK, hxnotI, hwI, decide_true, decide_false, ↓reduceIte,
                Bool.false_eq_true] at hrec ⊢
              omega
            · have hwK : w ∈ K := by
                rcases hS.mem_K_or_I w with hwK | hwI
                · exact hwK
                · exact (hS.indep hxI hwI hxw.ne hxw).elim
              have hxnotK : x ∉ K := hS.not_mem_K_of_mem_I hxI
              have hwnotI : w ∉ I := hS.not_mem_I_of_mem_K hwK
              simp only [hxI, hxnotK, hwnotI, decide_true, decide_false, ↓reduceIte,
                Bool.false_eq_true] at hrec ⊢
              omega
      have hexKK : ∃ M1 M2 a b, L = M1 ++ a :: b :: M2 ∧ a ∈ K ∧ b ∈ K := by
        by_contra hno
        push Not at hno
        have hineq := hcount_alt L hLne hLch (fun M1 M2 a b heq hab => hno M1 M2 a b heq hab.1 hab.2)
        have hheadI : L.head hLne ∈ I := (hS.mem_K_or_I _).resolve_left hhead
        have hlastI : L.getLast hLne ∈ I := (hS.mem_K_or_I _).resolve_left hlast
        have hcntK : L.countP (fun v => decide (v ∈ K)) = K.card - 1 := by
          have heq : L.toFinset.filter (· ∈ K) = K.erase y := by
            ext v; simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_erase]
            refine ⟨fun ⟨hvL, hvK⟩ => ⟨fun h => hy_not_L (h ▸ hvL), hvK⟩,
              fun ⟨hvy, hvK⟩ => ⟨hLcov v hvy, hvK⟩⟩
          have h1 : L.countP (fun v => decide (v ∈ K)) = (L.filter (fun v => decide (v ∈ K))).length :=
            List.countP_eq_length_filter
          have h2 : (L.filter (fun v => decide (v ∈ K))).Nodup := hLnd.filter _
          have h3 : (L.filter (fun v => decide (v ∈ K))).toFinset = L.toFinset.filter (· ∈ K) := by
            ext v; simp
          rw [h1, ← List.toFinset_card_of_nodup h2, h3, heq, Finset.card_erase_of_mem hyK]
        have hcntI : L.countP (fun v => decide (v ∈ I)) = I.card := by
          have heq : L.toFinset.filter (· ∈ I) = I := by
            ext v; simp only [Finset.mem_filter, List.mem_toFinset]
            refine ⟨fun ⟨_, hvI⟩ => hvI, fun hvI => ⟨hLcov v (fun h => hS.not_mem_I_of_mem_K hyK (h ▸ hvI)), hvI⟩⟩
          have h1 : L.countP (fun v => decide (v ∈ I)) = (L.filter (fun v => decide (v ∈ I))).length :=
            List.countP_eq_length_filter
          have h2 : (L.filter (fun v => decide (v ∈ I))).Nodup := hLnd.filter _
          have h3 : (L.filter (fun v => decide (v ∈ I))).toFinset = L.toFinset.filter (· ∈ I) := by
            ext v; simp
          rw [h1, ← List.toFinset_card_of_nodup h2, h3, heq]
        simp only [hheadI, hlastI, ↓reduceIte, hcntK, hcntI] at hineq
        omega
      obtain ⟨M1, M2, a, b, hsplit, haK, hbK⟩ := hexKK
      have hsplit' : L = (M1 ++ [a]) ++ (b :: M2) := by simpa [List.append_assoc] using hsplit
      refine hasHamiltonianPath_insert_at hLnd hLch hy_not_L hLcov (M1 ++ [a]) (b :: M2) hsplit' ?_ ?_
      · intro x hx
        simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil a []),
          List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
        rw [← hx]
        have hay : a ≠ y := fun heq =>
          hy_not_L (hsplit ▸ List.mem_append_right M1 (heq ▸ List.mem_cons_self ..))
        exact hS.clique haK hyK hay
      · intro x hx
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
        rw [← hx]
        have hby : y ≠ b := fun heq =>
          hy_not_L (hsplit ▸ List.mem_append_right M1 (List.mem_cons_of_mem a (heq ▸ List.mem_cons_self ..)))
        exact hS.clique hyK hbK hby

/-! ### High-Degree Independent-Vertex Reinsertion (`|N_K(u₀)| ≥ |I|` and `|I| ≤ |K|`) -/

/-- Split a list `L` at every consecutive `K-K` pair into maximal alternating blocks. -/
private def splitKBlocks {α : Type*} [DecidableEq α] (K : Finset α) : List α → List (List α)
  | [] => []
  | [a] => [[a]]
  | a :: b :: t =>
    if a ∈ K ∧ b ∈ K then
      [a] :: splitKBlocks K (b :: t)
    else
      match splitKBlocks K (b :: t) with
      | [] => [[a]]
      | P :: rest => (a :: P) :: rest

private lemma splitKBlocks_flatten {α : Type*} [DecidableEq α] (K : Finset α) :
    ∀ L : List α, (splitKBlocks K L).flatten = L
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by
    unfold splitKBlocks
    split_ifs with hab
    · simp [splitKBlocks_flatten K (b :: t)]
    · have ih := splitKBlocks_flatten K (b :: t)
      cases h : splitKBlocks K (b :: t) with
      | nil => rw [h] at ih; simp at ih
      | cons P rest => rw [h] at ih; simpa using congrArg (a :: ·) ih

private lemma splitKBlocks_ne_nil {α : Type*} [DecidableEq α] (K : Finset α) :
    ∀ {L : List α}, L ≠ [] → splitKBlocks K L ≠ []
  | [], h => (h rfl).elim
  | [_], _ => List.cons_ne_nil _ _
  | a :: b :: t, _ => by
    unfold splitKBlocks
    split_ifs
    · exact List.cons_ne_nil _ _
    · cases splitKBlocks K (b :: t) <;> exact List.cons_ne_nil _ _

private lemma splitKBlocks_mem_ne_nil {α : Type*} [DecidableEq α] (K : Finset α) :
    ∀ {L : List α} {P : List α}, P ∈ splitKBlocks K L → P ≠ []
  | [], _, h => by simp [splitKBlocks] at h
  | [a], P, h => by simp [splitKBlocks] at h; subst h; exact List.cons_ne_nil a []
  | a :: b :: t, P, h => by
    unfold splitKBlocks at h
    split_ifs at h
    · rcases List.mem_cons.mp h with rfl | h'
      · exact List.cons_ne_nil a []
      · exact splitKBlocks_mem_ne_nil K h'
    · cases hsp : splitKBlocks K (b :: t) with
      | nil => exact (splitKBlocks_ne_nil K (List.cons_ne_nil b t) hsp).elim
      | cons Q rest =>
        rw [hsp] at h
        rcases List.mem_cons.mp h with rfl | h'
        · exact List.cons_ne_nil a Q
        · exact splitKBlocks_mem_ne_nil K (hsp.symm ▸ List.mem_cons_of_mem Q h')

private lemma splitKBlocks_head_eq {α : Type*} [DecidableEq α] (K : Finset α) :
    ∀ {L : List α} (hL : L ≠ []) {P : List α} {rest : List (List α)},
      splitKBlocks K L = P :: rest →
      ∃ hP : P ≠ [], P.head hP = L.head hL
  | [], hL, _, _, _ => (hL rfl).elim
  | [a], _, _, _, h => by
    simp [splitKBlocks] at h; rcases h with ⟨rfl, rfl⟩
    exact ⟨List.cons_ne_nil a [], rfl⟩
  | a :: b :: t, _, _, _, h => by
    unfold splitKBlocks at h
    split_ifs at h
    · simp only [List.cons.injEq] at h; rcases h with ⟨rfl, _⟩
      exact ⟨List.cons_ne_nil a [], rfl⟩
    · cases hsp : splitKBlocks K (b :: t) with
      | nil => exact (splitKBlocks_ne_nil K (List.cons_ne_nil b t) hsp).elim
      | cons Q qs =>
        rw [hsp] at h
        simp only [List.cons.injEq] at h; rcases h with ⟨rfl, _⟩
        exact ⟨List.cons_ne_nil a Q, rfl⟩

private lemma splitKBlocks_last_eq {α : Type*} [DecidableEq α] (K : Finset α) :
    ∀ {L : List α} (hL : L ≠ []) (hBs : splitKBlocks K L ≠ [])
      (hLast : (splitKBlocks K L).getLast hBs ≠ []),
      ((splitKBlocks K L).getLast hBs).getLast hLast = L.getLast hL
  | [], hL, _, _ => (hL rfl).elim
  | [a], _, _, _ => rfl
  | a :: b :: t, _, hBs, hLast => by
    have hbt : b :: t ≠ [] := List.cons_ne_nil b t
    have hne_bt : splitKBlocks K (b :: t) ≠ [] := splitKBlocks_ne_nil K hbt
    have ih := splitKBlocks_last_eq K hbt hne_bt
    have hLlast : (a :: b :: t).getLast (List.cons_ne_nil a (b :: t)) = (b :: t).getLast hbt :=
      List.getLast_cons hbt
    rw [hLlast]
    by_cases hab : a ∈ K ∧ b ∈ K
    · have hsp : splitKBlocks K (a :: b :: t) = [a] :: splitKBlocks K (b :: t) := by
        rw [splitKBlocks]; simp [hab]
      have hgl : (splitKBlocks K (a :: b :: t)).getLast hBs =
          (splitKBlocks K (b :: t)).getLast hne_bt := by
        simp only [hsp, List.getLast_cons hne_bt]
      have hLast' : (splitKBlocks K (b :: t)).getLast hne_bt ≠ [] := hgl ▸ hLast
      calc ((splitKBlocks K (a :: b :: t)).getLast hBs).getLast hLast
          = ((splitKBlocks K (b :: t)).getLast hne_bt).getLast hLast' := by
              congr 1
        _ = (b :: t).getLast hbt := ih hLast'
    · cases hsp_bt : splitKBlocks K (b :: t) with
      | nil => exact (hne_bt hsp_bt).elim
      | cons Q rest =>
        have hsp : splitKBlocks K (a :: b :: t) = (a :: Q) :: rest := by
          unfold splitKBlocks; simp [hab, hsp_bt]
        have hQne : Q ≠ [] := splitKBlocks_mem_ne_nil K (hsp_bt.symm ▸ List.mem_cons_self ..)
        cases rest with
        | nil =>
          have hgl1 : (splitKBlocks K (a :: b :: t)).getLast hBs = a :: Q := by simp [hsp]
          have hgl2 : (splitKBlocks K (b :: t)).getLast hne_bt = Q := by simp [hsp_bt]
          have hLast' : (splitKBlocks K (b :: t)).getLast hne_bt ≠ [] := hgl2.symm ▸ hQne
          have hih := ih hLast'
          have hQlast : Q.getLast hQne = (b :: t).getLast hbt := by
            calc Q.getLast hQne
                = ((splitKBlocks K (b :: t)).getLast hne_bt).getLast hLast' := by congr 1; exact hgl2.symm
              _ = (b :: t).getLast hbt := hih
          calc ((splitKBlocks K (a :: b :: t)).getLast hBs).getLast hLast
              = (a :: Q).getLast (List.cons_ne_nil a Q) := by congr 1
            _ = Q.getLast hQne := List.getLast_cons hQne
            _ = (b :: t).getLast hbt := hQlast
        | cons R rs =>
          have hRne : R :: rs ≠ [] := List.cons_ne_nil R rs
          have hgl : (splitKBlocks K (a :: b :: t)).getLast hBs =
              (splitKBlocks K (b :: t)).getLast hne_bt := by
            simp only [hsp, hsp_bt, List.getLast_cons hRne]
          have hLast' : (splitKBlocks K (b :: t)).getLast hne_bt ≠ [] := hgl ▸ hLast
          calc ((splitKBlocks K (a :: b :: t)).getLast hBs).getLast hLast
              = ((splitKBlocks K (b :: t)).getLast hne_bt).getLast hLast' := by congr 1
            _ = (b :: t).getLast hbt := ih hLast'

private lemma splitKBlocks_junctions {α : Type*} [DecidableEq α] (K : Finset α) :
    ∀ (L : List α),
      (splitKBlocks K L).IsChain (fun P Q =>
        (∃ hP : P ≠ [], P.getLast hP ∈ K) ∧ (∃ hQ : Q ≠ [], Q.head hQ ∈ K))
  | [] => by simp [splitKBlocks]
  | [_] => by simp [splitKBlocks]
  | a :: b :: t => by
    have hbt : b :: t ≠ [] := List.cons_ne_nil b t
    have ih := splitKBlocks_junctions K (b :: t)
    unfold splitKBlocks
    split_ifs with hab
    · cases hsp : splitKBlocks K (b :: t) with
      | nil => exact (splitKBlocks_ne_nil K hbt hsp).elim
      | cons Q rest =>
        rw [hsp] at ih
        obtain ⟨hQne, hQhead⟩ := splitKBlocks_head_eq K hbt hsp
        rw [List.isChain_cons_cons]
        exact ⟨⟨⟨List.cons_ne_nil a [], by simpa using hab.1⟩,
          ⟨hQne, by rw [hQhead]; simpa using hab.2⟩⟩, ih⟩
    · cases hsp : splitKBlocks K (b :: t) with
      | nil => exact (splitKBlocks_ne_nil K hbt hsp).elim
      | cons Q rest =>
        rw [hsp] at ih
        cases rest with
        | nil => simp
        | cons R rest' =>
          rw [List.isChain_cons_cons] at ih ⊢
          have hQne : Q ≠ [] := ih.1.1.1
          have hlast : (a :: Q).getLast (List.cons_ne_nil a Q) = Q.getLast hQne :=
            List.getLast_cons hQne
          exact ⟨⟨⟨List.cons_ne_nil a Q, hlast ▸ ih.1.1.2⟩, ih.1.2⟩, ih.2⟩

private lemma splitKBlocks_block_props {α : Type*} [DecidableEq α] (K : Finset α)
    {G : SimpleGraph α} :
    ∀ {L : List α}, L.IsChain G.Adj →
      ∀ P ∈ splitKBlocks K L, P.IsChain G.Adj ∧
        ∀ (M1 M2 : List α) (x y : α), P = M1 ++ x :: y :: M2 → ¬(x ∈ K ∧ y ∈ K)
  | [], _, P, hP => by simp [splitKBlocks] at hP
  | [a], _, P, hP => by
    simp [splitKBlocks] at hP; subst hP
    refine ⟨by simp, fun M1 M2 x y heq => ?_⟩
    have := congrArg List.length heq; simp at this; omega
  | a :: b :: t, hch, P, hP => by
    have hbt : b :: t ≠ [] := List.cons_ne_nil b t
    have hab_adj : G.Adj a b := (List.isChain_cons_cons.mp hch).1
    have hch_bt : (b :: t).IsChain G.Adj := (List.isChain_cons_cons.mp hch).2
    have ih := splitKBlocks_block_props K hch_bt
    unfold splitKBlocks at hP
    split_ifs at hP with hab
    · rcases List.mem_cons.mp hP with rfl | hP'
      · refine ⟨by simp, fun M1 M2 x y heq => ?_⟩
        have := congrArg List.length heq; simp at this; omega
      · exact ih P hP'
    · cases hsp : splitKBlocks K (b :: t) with
      | nil => exact (splitKBlocks_ne_nil K hbt hsp).elim
      | cons Q rest =>
        rw [hsp] at hP
        rcases List.mem_cons.mp hP with rfl | hP'
        · obtain ⟨hQch, hQnoKK⟩ := ih Q (hsp.symm ▸ List.mem_cons_self ..)
          obtain ⟨hQne, hQhead⟩ := splitKBlocks_head_eq K hbt hsp
          cases hQeq : Q with
          | nil => exact (hQne hQeq).elim
          | cons q0 qrest =>
            have hq0b : q0 = b := by simpa [hQeq] using hQhead
            subst hq0b
            refine ⟨by rw [List.isChain_cons_cons]; exact ⟨hab_adj, hQeq ▸ hQch⟩, ?_⟩
            intro M1 M2 x y heq
            cases M1 with
            | nil =>
              simp only [List.nil_append, List.cons.injEq] at heq
              obtain ⟨rfl, rfl, _⟩ := heq
              exact hab
            | cons m0 mrest =>
              simp only [List.cons_append, List.cons.injEq] at heq
              exact hQnoKK mrest M2 x y (hQeq ▸ heq.2)
        · exact ih P (hsp.symm ▸ List.mem_cons_of_mem Q hP')

/-- Concatenate a list of blocks whose internal junctions are all in `K` into a `G.Adj`-chain. -/
private lemma isChain_flatten_of_clique_junctions
    {α : Type*} [DecidableEq α]
    {G : SimpleGraph α} {K : Finset α} (hK : G.IsClique (K : Set α)) :
    ∀ (Bs : List (List α)),
      Bs.flatten.Nodup →
      (∀ P ∈ Bs, P ≠ [] ∧ P.IsChain G.Adj) →
      Bs.IsChain (fun P Q =>
        (∃ hP : P ≠ [], P.getLast hP ∈ K) ∧ (∃ hQ : Q ≠ [], Q.head hQ ∈ K)) →
      Bs.flatten.IsChain G.Adj
  | [], _, _, _ => by simp
  | [P], _, hP, _ => by simpa using (hP P (List.mem_cons_self ..)).2
  | P :: Q :: rest, hnd, hprops, hjunc => by
    rw [List.flatten_cons, List.isChain_append]
    have hPne : P ≠ [] := (hprops P (by simp)).1
    have hPch : P.IsChain G.Adj := (hprops P (by simp)).2
    have hQne : Q ≠ [] := (hprops Q (by simp)).1
    have hnd_tail : (Q :: rest).flatten.Nodup := by
      rw [List.flatten_cons] at hnd
      exact (List.nodup_append.mp hnd).2.1
    have hch_tail : (Q :: rest).flatten.IsChain G.Adj :=
      isChain_flatten_of_clique_junctions hK (Q :: rest) hnd_tail
        (fun R hR => hprops R (List.mem_cons_of_mem P hR))
        (List.isChain_cons_cons.mp hjunc).2
    refine ⟨hPch, hch_tail, fun a ha b hb => ?_⟩
    have hj := (List.isChain_cons_cons.mp hjunc).1
    rw [Option.mem_def, List.getLast?_eq_some_getLast hPne] at ha
    have haeq : a = P.getLast hPne := (Option.some.inj ha).symm
    have hQhead_eq : ((Q :: rest).flatten).head? = Q.head? := by
      rw [List.flatten_cons]
      cases Q with
      | nil => exact (hQne rfl).elim
      | cons q0 qt => simp
    rw [hQhead_eq, Option.mem_def, List.head?_eq_some_head hQne] at hb
    have hbeq : b = Q.head hQne := (Option.some.inj hb).symm
    have haK : a ∈ K := haeq ▸ hj.1.2
    have hbK : b ∈ K := hbeq ▸ hj.2.2
    have hab_ne : a ≠ b := by
      rw [List.flatten_cons] at hnd
      exact (List.nodup_append.mp hnd).2.2 a (haeq ▸ List.getLast_mem hPne)
        b (List.mem_flatten.mpr ⟨Q, List.mem_cons_self .., hbeq ▸ List.head_mem hQne⟩)
    exact hK haK hbK hab_ne

/-- Alternating block vertex counts (for `K`-vertices vs `I`-vertices). -/
private lemma alternating_block_counts
    {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} {K I : Finset α} (hS : IsSplitGraph G K I) :
    ∀ (P : List α) (hP : P ≠ []), P.IsChain G.Adj → P.Nodup →
      (∀ M1 M2 x y, P = M1 ++ x :: y :: M2 → ¬(x ∈ K ∧ y ∈ K)) →
      let cK := P.countP (fun v => decide (v ∈ K))
      let cI := P.countP (fun v => decide (v ∈ I))
      let eK := (if P.head hP ∈ K then 1 else 0) +
                (if P.length ≥ 2 ∧ P.getLast hP ∈ K then 1 else 0)
      (P.head hP ∈ K ∧ P.getLast hP ∈ K → cK = cI + 1 ∧ cK - eK ≤ cI) ∧
      (P.head hP ∈ K ∧ P.getLast hP ∈ I → cK = cI ∧ cK - eK + 1 = cI) ∧
      (P.head hP ∈ I ∧ P.getLast hP ∈ K → cK = cI ∧ cK - eK + 1 = cI) ∧
      (P.head hP ∈ I ∧ P.getLast hP ∈ I → cK + 1 = cI) := by
  intro P
  induction P with
  | nil => intro h; exact (h rfl).elim
  | cons a t ih =>
    intro _ hch hnd hnoKK
    cases t with
    | nil =>
      rcases hS.mem_K_or_I a with haK | haI
      · have hanI : a ∉ I := hS.not_mem_I_of_mem_K haK
        simp [haK, hanI]
      · have hanK : a ∉ K := hS.not_mem_K_of_mem_I haI
        simp [haI, hanK]
    | cons b rest =>
      have hne' : b :: rest ≠ [] := List.cons_ne_nil b rest
      have hab : G.Adj a b := (List.isChain_cons_cons.mp hch).1
      have hch' : (b :: rest).IsChain G.Adj := (List.isChain_cons_cons.mp hch).2
      have hnd' : (b :: rest).Nodup := (List.nodup_cons.mp hnd).2
      have hnoKK' : ∀ M1 M2 x y, b :: rest = M1 ++ x :: y :: M2 → ¬(x ∈ K ∧ y ∈ K) :=
        fun M1 M2 x y heq => hnoKK (a :: M1) M2 x y (by simp [heq])
      have hrec := ih hne' hch' hnd' hnoKK'
      have hlast_eq : (a :: b :: rest).getLast (List.cons_ne_nil a (b :: rest)) =
          (b :: rest).getLast hne' := List.getLast_cons hne'
      have hnot_ab_K : ¬(a ∈ K ∧ b ∈ K) := hnoKK [] rest a b rfl
      have hlen_ge2 : (a :: b :: rest).length ≥ 2 := by simp
      rcases hS.mem_K_or_I a with haK | haI
      · have hbI : b ∈ I := (hS.mem_K_or_I b).resolve_left (fun hbK => hnot_ab_K ⟨haK, hbK⟩)
        have hanI : a ∉ I := hS.not_mem_I_of_mem_K haK
        have hbnK : b ∉ K := hS.not_mem_K_of_mem_I hbI
        refine ⟨fun ⟨_, hlK⟩ => ?_, fun ⟨_, hlI⟩ => ?_,
          fun ⟨haI', _⟩ => (hanI haI').elim, fun ⟨haI', _⟩ => (hanI haI').elim⟩
        · have hlK' : (b :: rest).getLast hne' ∈ K := hlast_eq ▸ hlK
          have h1 := hrec.2.2.1 ⟨by simpa using hbI, hlK'⟩
          have hlen_b : (b :: rest).length ≥ 2 := by
            cases rest with
            | nil => simp [hbnK] at hlK'
            | cons _ _ => simp
          simp only [List.countP_cons, List.head_cons, hlast_eq, haK, hanI, hbI, hbnK,
            hlK', hlen_ge2, hlen_b, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true,
            and_self] at h1 ⊢
          omega
        · have hlI' : (b :: rest).getLast hne' ∈ I := hlast_eq ▸ hlI
          have h1 := hrec.2.2.2 ⟨by simpa using hbI, hlI'⟩
          have hlnK : (b :: rest).getLast hne' ∉ K := hS.not_mem_K_of_mem_I hlI'
          simp only [List.countP_cons, List.head_cons, hlast_eq, haK, hanI, hbI, hbnK,
            hlnK, hlen_ge2, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true,
            and_false] at h1 ⊢
          omega
      · have hbK : b ∈ K := (hS.mem_K_or_I b).resolve_right (fun hbI => hS.indep haI hbI hab.ne hab)
        have hanK : a ∉ K := hS.not_mem_K_of_mem_I haI
        have hbnI : b ∉ I := hS.not_mem_I_of_mem_K hbK
        refine ⟨fun ⟨haK', _⟩ => (hanK haK').elim, fun ⟨haK', _⟩ => (hanK haK').elim,
          fun ⟨_, hlK⟩ => ?_, fun ⟨_, hlI⟩ => ?_⟩
        · have hlK' : (b :: rest).getLast hne' ∈ K := hlast_eq ▸ hlK
          have h1 := hrec.1 ⟨by simpa using hbK, hlK'⟩
          simp only [List.countP_cons, List.head_cons, hlast_eq, haI, hanK, hbK, hbnI,
            hlK', hlen_ge2, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true,
            and_self] at h1 ⊢
          omega
        · have hlI' : (b :: rest).getLast hne' ∈ I := hlast_eq ▸ hlI
          have h1 := hrec.2.1 ⟨by simpa using hbK, hlI'⟩
          have hlnK : (b :: rest).getLast hne' ∉ K := hS.not_mem_K_of_mem_I hlI'
          simp only [List.countP_cons, List.head_cons, haI, hanK, hbK, hbnI,
            hlnK, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true,
            and_false] at h1 ⊢
          omega

/-- The finset of `K`-endpoints of a block `P`. -/
private def blockKEnds {α : Type*} [DecidableEq α] (K : Finset α) (P : List α) : Finset α :=
  match P with
  | [] => ∅
  | [a] => if a ∈ K then {a} else ∅
  | a :: b :: t =>
    (if a ∈ K then {a} else ∅) ∪
    (if (b :: t).getLast (List.cons_ne_nil b t) ∈ K then
      {(b :: t).getLast (List.cons_ne_nil b t)} else ∅)

private lemma card_blockKEnds {α : Type*} [DecidableEq α] (K : Finset α)
    {P : List α} (hP : P ≠ []) (hnd : P.Nodup) :
    (blockKEnds K P).card =
      (if P.head hP ∈ K then 1 else 0) +
      (if P.length ≥ 2 ∧ P.getLast hP ∈ K then 1 else 0) := by
  cases P with
  | nil => exact (hP rfl).elim
  | cons a t =>
    cases t with
    | nil =>
      unfold blockKEnds
      by_cases ha : a ∈ K <;> simp [ha]
    | cons b rest =>
      set z := (b :: rest).getLast (List.cons_ne_nil b rest)
      have hlast_eq : (a :: b :: rest).getLast (List.cons_ne_nil a (b :: rest)) = z :=
        List.getLast_cons (List.cons_ne_nil b rest)
      have hne_az : a ≠ z := by
        intro heq
        exact (List.nodup_cons.mp hnd).1 (heq ▸ List.getLast_mem (List.cons_ne_nil b rest))
      unfold blockKEnds
      simp only [List.head_cons, hlast_eq, List.length_cons, ge_iff_le, Nat.reduceLeDiff, true_and]
      change ((if a ∈ K then ({a} : Finset α) else ∅) ∪ (if z ∈ K then ({z} : Finset α) else ∅)).card =
        (if a ∈ K then 1 else 0) + (if z ∈ K then 1 else 0)
      by_cases ha : a ∈ K <;> by_cases hz : z ∈ K
      · simp only [ha, hz, ↓reduceIte]
        rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton.mpr hne_az)]
        simp
      · simp [ha, hz]
      · simp [ha, hz]
      · simp [ha, hz]

private lemma mem_blockKEnds_iff {α : Type*} [DecidableEq α] (K : Finset α)
    {P : List α} (hP : P ≠ []) {x : α} :
    x ∈ blockKEnds K P ↔ x ∈ K ∧ (x = P.head hP ∨ x = P.getLast hP) := by
  cases P with
  | nil => exact (hP rfl).elim
  | cons a t =>
    cases t with
    | nil =>
      unfold blockKEnds
      by_cases ha : a ∈ K
      · simp only [ha, ↓reduceIte, Finset.mem_singleton, List.head_cons, List.getLast_singleton,
          or_self]
        exact ⟨fun h => ⟨h ▸ ha, h⟩, fun h => h.2⟩
      · simp only [ha, ↓reduceIte, Finset.notMem_empty, List.head_cons, List.getLast_singleton,
          or_self, false_iff, not_and]
        intro hxK hxa; exact ha (hxa ▸ hxK)
    | cons b rest =>
      set z := (b :: rest).getLast (List.cons_ne_nil b rest)
      have hlast_eq : (a :: b :: rest).getLast (List.cons_ne_nil a (b :: rest)) = z :=
        List.getLast_cons (List.cons_ne_nil b rest)
      unfold blockKEnds
      simp only [List.head_cons, hlast_eq]
      change x ∈ ((if a ∈ K then ({a} : Finset α) else ∅) ∪ (if z ∈ K then ({z} : Finset α) else ∅)) ↔
        x ∈ K ∧ (x = a ∨ x = z)
      by_cases ha : a ∈ K <;> by_cases hz : z ∈ K
      · simp only [ha, hz, ↓reduceIte, Finset.mem_union, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl)
          · exact ⟨ha, Or.inl rfl⟩
          · exact ⟨hz, Or.inr rfl⟩
        · exact fun ⟨_, h⟩ => h
      · simp only [ha, hz, ↓reduceIte, Finset.union_empty, Finset.mem_singleton]
        constructor
        · rintro rfl; exact ⟨ha, Or.inl rfl⟩
        · rintro ⟨hxK, rfl | rfl⟩
          · rfl
          · exact (hz hxK).elim
      · simp only [ha, hz, ↓reduceIte, Finset.empty_union, Finset.mem_singleton]
        constructor
        · rintro rfl; exact ⟨hz, Or.inr rfl⟩
        · rintro ⟨hxK, rfl | rfl⟩
          · exact (ha hxK).elim
          · rfl
      · simp only [ha, hz, ↓reduceIte, Finset.union_empty, Finset.notMem_empty, false_iff, not_and]
        rintro hxK (rfl | rfl)
        · exact ha hxK
        · exact hz hxK

private lemma blockKEnds_subset_inter_K {α : Type*} [DecidableEq α] (K : Finset α)
    {P : List α} (hP : P ≠ []) :
    blockKEnds K P ⊆ P.toFinset.filter (· ∈ K) := by
  intro x hx
  obtain ⟨hxK, hxend⟩ := (mem_blockKEnds_iff K hP).mp hx
  refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ?_, hxK⟩
  rcases hxend with rfl | rfl
  · exact List.head_mem hP
  · exact List.getLast_mem hP

private lemma reverse_block_props {α : Type*} {G : SimpleGraph α}
    {P : List α} (hP : P ≠ []) (hch : P.IsChain G.Adj) :
    P.reverse ≠ [] ∧ P.reverse.IsChain G.Adj ∧
    P.reverse.head (List.reverse_ne_nil_iff.mpr hP) = P.getLast hP ∧
    P.reverse.getLast (List.reverse_ne_nil_iff.mpr hP) = P.head hP := by
  have hrev_ne : P.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hP
  have hrev_ch : P.reverse.IsChain G.Adj := by
    rw [List.isChain_reverse]
    exact hch.imp (fun _ _ h => h.symm)
  exact ⟨hrev_ne, hrev_ch, List.head_reverse hrev_ne, List.getLast_reverse hrev_ne⟩

private lemma list_eq_singleton_of_length_eq_one {β : Type*} {L : List β} (h : L.length = 1) :
    L = [L[0]'(by omega)] := by
  cases L with
  | nil => simp at h
  | cons a t =>
    cases t with
    | nil => rfl
    | cons _ _ => simp at h

private lemma list_map_sum_eq_fin_sum {β : Type*} (Ls : List β) (F : β → ℕ) :
    (Ls.map F).sum = ∑ i : Fin Ls.length, F Ls[i.1] := by
  induction Ls with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hsplit : ∑ i : Fin (t.length + 1), F (a :: t)[i.1] =
        F a + ∑ i : Fin t.length, F t[i.1] := by
      have h0 : (Finset.univ : Finset (Fin (t.length + 1))) =
          insert (0 : Fin (t.length + 1))
            ((Finset.univ : Finset (Fin t.length)).map ⟨Fin.succ, Fin.succ_injective _⟩) := by
        ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map,
          Function.Embedding.coeFn_mk, true_and, true_iff]
        exact Fin.cases (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) i
      have h0not : (0 : Fin (t.length + 1)) ∉
          (Finset.univ : Finset (Fin t.length)).map ⟨Fin.succ, Fin.succ_injective _⟩ := by
        simp [Fin.succ_ne_zero]
      rw [h0, Finset.sum_insert h0not, Finset.sum_map]
      simp
    rw [hsplit, ih]

private lemma flatten_perm_of_perm {β : Type*} {A B : List (List β)} (h : A.Perm B) :
    A.flatten.Perm B.flatten := by
  induction h with
  | nil => exact List.Perm.refl []
  | cons x _ ih => simp only [List.flatten_cons]; exact ih.append_left x
  | swap x y l =>
    simp only [List.flatten_cons, ← List.append_assoc]
    exact (List.perm_append_comm).append_right l.flatten
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private lemma perm_cons_eraseIdx {β : Type*} (Ls : List β) (i : ℕ) (hi : i < Ls.length) :
    (Ls[i] :: Ls.eraseIdx i).Perm Ls := by
  have hsplit : Ls = Ls.take i ++ Ls[i] :: Ls.drop (i + 1) := by
    have := List.take_append_drop i Ls
    rw [List.drop_eq_getElem_cons hi] at this
    exact this.symm
  rw [List.eraseIdx_eq_take_drop_succ]
  conv_rhs => rw [hsplit]
  exact List.perm_middle.symm

private lemma getLast_flatten_eq {β : Type*} :
    ∀ (Ls : List (List β)) (hLs : Ls ≠ [])
      (hmem : ∀ P ∈ Ls, P ≠ []) (hf : Ls.flatten ≠ []),
      Ls.flatten.getLast hf = (Ls.getLast hLs).getLast (hmem _ (List.getLast_mem hLs))
  | [], hLs, _, _ => (hLs rfl).elim
  | [P], _, _, _ => by simp
  | P :: Q :: rest, _, hmem, hf => by
    have hne_tail : Q :: rest ≠ [] := List.cons_ne_nil Q rest
    have hft : (Q :: rest).flatten ≠ [] := by
      intro h
      have hQne := hmem Q (by simp)
      have : Q.head hQne ∈ (Q :: rest).flatten :=
        List.mem_flatten.mpr ⟨Q, List.mem_cons_self .., List.head_mem hQne⟩
      simp [h] at this
    have h1 : (P ++ (Q :: rest).flatten).getLast (by simpa using hf) =
        (Q :: rest).flatten.getLast hft := List.getLast_append_of_ne_nil _ hft
    have ih := getLast_flatten_eq (Q :: rest) hne_tail
      (fun R hR => hmem R (List.mem_cons_of_mem P hR)) hft
    have hgl : (P :: Q :: rest).getLast (List.cons_ne_nil P (Q :: rest)) =
        (Q :: rest).getLast hne_tail := List.getLast_cons hne_tail
    calc (P :: Q :: rest).flatten.getLast hf
        = (P ++ (Q :: rest).flatten).getLast (by simpa using hf) := by simp
      _ = (Q :: rest).flatten.getLast hft := h1
      _ = ((Q :: rest).getLast hne_tail).getLast (hmem _ (List.mem_cons_of_mem P (List.getLast_mem hne_tail))) := ih
      _ = ((P :: Q :: rest).getLast (List.cons_ne_nil P (Q :: rest))).getLast _ := by congr 1

private lemma orient_block_last {α : Type*} [DecidableEq α]
    {G : SimpleGraph α} {K : Finset α}
    (P : List α) (hP : P ≠ []) (hch : P.IsChain G.Adj)
    (hhK : P.head hP ∈ K) (hlK : P.getLast hP ∈ K)
    {x : α} (hx : x ∈ blockKEnds K P) :
    ∃ Q : List α, Q.Perm P ∧ Q ≠ [] ∧ Q.IsChain G.Adj ∧
      ∀ hQ : Q ≠ [], Q.head hQ ∈ K ∧ Q.getLast hQ = x := by
  obtain ⟨_, hxend⟩ := (mem_blockKEnds_iff K hP).mp hx
  rcases hxend with rfl | rfl
  · obtain ⟨hrev_ne, hrev_ch, hrev_head, hrev_last⟩ := reverse_block_props hP hch
    exact ⟨P.reverse, List.reverse_perm P, hrev_ne, hrev_ch, fun _ => ⟨hrev_head ▸ hlK, hrev_last⟩⟩
  · exact ⟨P, List.Perm.refl P, hP, hch, fun _ => ⟨hhK, rfl⟩⟩

private lemma orient_block_first {α : Type*} [DecidableEq α]
    {G : SimpleGraph α} {K : Finset α}
    (P : List α) (hP : P ≠ []) (hch : P.IsChain G.Adj)
    (hhK : P.head hP ∈ K) (hlK : P.getLast hP ∈ K)
    {x : α} (hx : x ∈ blockKEnds K P) :
    ∃ Q : List α, Q.Perm P ∧ Q ≠ [] ∧ Q.IsChain G.Adj ∧
      ∀ hQ : Q ≠ [], Q.head hQ = x ∧ Q.getLast hQ ∈ K := by
  obtain ⟨_, hxend⟩ := (mem_blockKEnds_iff K hP).mp hx
  rcases hxend with rfl | rfl
  · exact ⟨P, List.Perm.refl P, hP, hch, fun _ => ⟨rfl, hlK⟩⟩
  · obtain ⟨hrev_ne, hrev_ch, hrev_head, hrev_last⟩ := reverse_block_props hP hch
    exact ⟨P.reverse, List.reverse_perm P, hrev_ne, hrev_ch, fun _ => ⟨hrev_head, hrev_last ▸ hhK⟩⟩

private lemma build_hamPath_append_u0
    {α : Type*} [DecidableEq α] [Nonempty α]
    {G : SimpleGraph α} {K : Finset α} (hK : G.IsClique (K : Set α))
    {L : List α} (hLnd : L.Nodup) {u0 : α} (hu0 : u0 ∉ L) (hLcov : ∀ v, v ≠ u0 → v ∈ L)
    (Bs' : List (List α)) (hBs'ne : Bs' ≠ [])
    (hperm : Bs'.flatten.Perm L)
    (hprops : ∀ P ∈ Bs', P ≠ [] ∧ P.IsChain G.Adj)
    (hjunc : Bs'.IsChain (fun P Q =>
      (∃ hP : P ≠ [], P.getLast hP ∈ K) ∧ (∃ hQ : Q ≠ [], Q.head hQ ∈ K)))
    (hadj_end : ∀ hlast : (Bs'.getLast hBs'ne) ≠ [], G.Adj ((Bs'.getLast hBs'ne).getLast hlast) u0) :
    HasHamiltonianPath G := by
  have hnd_flat : Bs'.flatten.Nodup := (hperm.nodup_iff).mpr hLnd
  have hch_flat : Bs'.flatten.IsChain G.Adj :=
    isChain_flatten_of_clique_junctions hK Bs' hnd_flat hprops hjunc
  have hu0_not : u0 ∉ Bs'.flatten := fun h => hu0 (hperm.subset h)
  have hcov' : ∀ v : α, v ≠ u0 → v ∈ Bs'.flatten := fun v hv => hperm.symm.subset (hLcov v hv)
  have hlast_ne : Bs'.getLast hBs'ne ≠ [] := (hprops _ (List.getLast_mem hBs'ne)).1
  have hflat_ne : Bs'.flatten ≠ [] := by
    intro h
    have : (Bs'.getLast hBs'ne).getLast hlast_ne ∈ Bs'.flatten :=
      List.mem_flatten.mpr ⟨Bs'.getLast hBs'ne, List.getLast_mem hBs'ne, List.getLast_mem hlast_ne⟩
    simp [h] at this
  refine hasHamiltonianPath_insert_at hnd_flat hch_flat hu0_not hcov' Bs'.flatten []
    (List.append_nil _).symm (fun a ha => ?_) (by simp)
  rw [Option.mem_def, List.getLast?_eq_some_getLast hflat_ne] at ha
  rw [← Option.some.inj ha, getLast_flatten_eq Bs' hBs'ne (fun P hP => (hprops P hP).1) hflat_ne]
  exact hadj_end _

private lemma build_hamPath_splice_u0
    {α : Type*} [DecidableEq α] [Nonempty α]
    {G : SimpleGraph α} {K : Finset α} (hK : G.IsClique (K : Set α))
    {L : List α} (hLnd : L.Nodup) {u0 : α} (hu0 : u0 ∉ L) (hLcov : ∀ v, v ≠ u0 → v ∈ L)
    (LeftBs RightBs : List (List α)) (hLbs : LeftBs ≠ []) (hRbs : RightBs ≠ [])
    (hperm : (LeftBs ++ RightBs).flatten.Perm L)
    (hprops : ∀ P ∈ LeftBs ++ RightBs, P ≠ [] ∧ P.IsChain G.Adj)
    (hjL : LeftBs.IsChain (fun P Q =>
      (∃ hP : P ≠ [], P.getLast hP ∈ K) ∧ (∃ hQ : Q ≠ [], Q.head hQ ∈ K)))
    (hjR : RightBs.IsChain (fun P Q =>
      (∃ hP : P ≠ [], P.getLast hP ∈ K) ∧ (∃ hQ : Q ≠ [], Q.head hQ ∈ K)))
    (hadj1 : ∀ h1 : LeftBs.getLast hLbs ≠ [], G.Adj ((LeftBs.getLast hLbs).getLast h1) u0)
    (hadj2 : ∀ h2 : RightBs.head hRbs ≠ [], G.Adj u0 ((RightBs.head hRbs).head h2)) :
    HasHamiltonianPath G := by
  have hnd_all : (LeftBs ++ RightBs).flatten.Nodup := (hperm.nodup_iff).mpr hLnd
  rw [List.flatten_append] at hnd_all hperm
  have hndL : LeftBs.flatten.Nodup := (List.nodup_append.mp hnd_all).1
  have hndR : RightBs.flatten.Nodup := (List.nodup_append.mp hnd_all).2.1
  have hchL : LeftBs.flatten.IsChain G.Adj :=
    isChain_flatten_of_clique_junctions hK LeftBs hndL
      (fun P hP => hprops P (List.mem_append_left RightBs hP)) hjL
  have hchR : RightBs.flatten.IsChain G.Adj :=
    isChain_flatten_of_clique_junctions hK RightBs hndR
      (fun P hP => hprops P (List.mem_append_right LeftBs hP)) hjR
  have hu0_not : u0 ∉ LeftBs.flatten ++ RightBs.flatten := fun h => hu0 (hperm.subset h)
  have hcov' : ∀ v : α, v ≠ u0 → v ∈ LeftBs.flatten ++ RightBs.flatten :=
    fun v hv => hperm.symm.subset (hLcov v hv)
  have h1ne : LeftBs.getLast hLbs ≠ [] := (hprops _ (List.mem_append_left _ (List.getLast_mem hLbs))).1
  have h2ne : RightBs.head hRbs ≠ [] := (hprops _ (List.mem_append_right _ (List.head_mem hRbs))).1
  have hLflat_ne : LeftBs.flatten ≠ [] := by
    intro h
    have : (LeftBs.getLast hLbs).getLast h1ne ∈ LeftBs.flatten :=
      List.mem_flatten.mpr ⟨LeftBs.getLast hLbs, List.getLast_mem hLbs, List.getLast_mem h1ne⟩
    simp [h] at this
  have hRflat_ne : RightBs.flatten ≠ [] := by
    intro h
    have : (RightBs.head hRbs).head h2ne ∈ RightBs.flatten :=
      List.mem_flatten.mpr ⟨RightBs.head hRbs, List.head_mem hRbs, List.head_mem h2ne⟩
    simp [h] at this
  have hhead_eq : RightBs.flatten.head hRflat_ne = (RightBs.head hRbs).head h2ne := by
    cases RightBs with
    | nil => exact (hRbs rfl).elim
    | cons Q rest =>
      simp only [List.flatten_cons, List.head_cons]
      exact List.head_append_of_ne_nil h2ne
  let L' := LeftBs.flatten ++ (u0 :: RightBs.flatten)
  have hnd' : L'.Nodup := by
    rw [List.nodup_append]
    refine ⟨hndL, List.nodup_cons.mpr ⟨fun h => hu0_not (List.mem_append_right _ h), hndR⟩,
      fun a ha b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hbR
    · exact fun heq => hu0_not (List.mem_append_left _ (heq ▸ ha))
    · exact (List.nodup_append.mp hnd_all).2.2 a ha b hbR
  have hch_u0R : (u0 :: RightBs.flatten).IsChain G.Adj := by
    cases hR : RightBs.flatten with
    | nil => exact (hRflat_ne hR).elim
    | cons r0 rt =>
      rw [List.isChain_cons_cons]
      have hr0 : r0 = RightBs.flatten.head hRflat_ne := by simp [hR]
      exact ⟨hr0 ▸ hhead_eq ▸ hadj2 h2ne, hR ▸ hchR⟩
  have hch' : L'.IsChain G.Adj := by
    rw [List.isChain_append]
    refine ⟨hchL, hch_u0R, fun a ha b hb => ?_⟩
    rw [Option.mem_def, List.getLast?_eq_some_getLast hLflat_ne] at ha
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
    rw [← Option.some.inj ha, ← hb,
      getLast_flatten_eq LeftBs hLbs (fun P hP => (hprops P (List.mem_append_left _ hP)).1) hLflat_ne]
    exact hadj1 _
  refine hasHamiltonianPath_of_chain L' hnd' hch' (fun v => ?_)
  by_cases hvu : v = u0
  · subst hvu; exact List.mem_append_right _ (List.mem_cons_self ..)
  · rcases List.mem_append.mp (hcov' v hvu) with h1' | h2'
    · exact List.mem_append_left _ h1'
    · exact List.mem_append_right _ (List.mem_cons_of_mem u0 h2')

private lemma isChain_junctions_of_ends {α : Type*} (K : Finset α) (Ls : List (List α))
    (hheads : ∀ (i : ℕ) (hi : i < Ls.length), 0 < i → ∃ h : Ls[i] ≠ [], Ls[i].head h ∈ K)
    (hlasts : ∀ (i : ℕ) (hi : i < Ls.length), i + 1 < Ls.length → ∃ h : Ls[i] ≠ [], Ls[i].getLast h ∈ K) :
    Ls.IsChain (fun P Q =>
      (∃ hP : P ≠ [], P.getLast hP ∈ K) ∧ (∃ hQ : Q ≠ [], Q.head hQ ∈ K)) := by
  rw [List.isChain_iff_getElem]
  intro i hi
  exact ⟨hlasts i (by omega) hi, hheads (i + 1) hi (by omega)⟩

/-- Core reinsertion from an explicit list Hamiltonian path `L` of `G - u₀`, assuming
`L.head ∈ I` whenever `L.getLast ∈ I` (the remaining symmetric case follows by reversing `L`). -/
private lemma split_reinsert_from_list_oriented
    {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {G : SimpleGraph α} {K I : Finset α} (hS : IsSplitGraph G K I)
    (hIK : I.card ≤ K.card) {u0 : α} (hu0I : u0 ∈ I)
    (hdeg : open scoped Classical in I.card ≤ (K.filter (G.Adj u0)).card)
    {L : List α} (hLne : L ≠ []) (hLnd : L.Nodup) (hLch : L.IsChain G.Adj)
    (hu0_not_L : u0 ∉ L) (hLcov : ∀ v : α, v ≠ u0 → v ∈ L)
    (horient : L.getLast hLne ∈ I → L.head hLne ∈ I) :
    HasHamiltonianPath G := by
  classical
  let Bs := splitKBlocks K L
  have hBs_ne : Bs ≠ [] := splitKBlocks_ne_nil K hLne
  have hBs_flat : Bs.flatten = L := splitKBlocks_flatten K L
  have hBs_nd_flat : Bs.flatten.Nodup := hBs_flat ▸ hLnd
  have hBs_props : ∀ P ∈ Bs, P.IsChain G.Adj ∧
      ∀ (M1 M2 : List α) (x y : α), P = M1 ++ x :: y :: M2 → ¬(x ∈ K ∧ y ∈ K) :=
    splitKBlocks_block_props K hLch
  have hBs_junc : Bs.IsChain (fun P Q =>
      (∃ hP : P ≠ [], P.getLast hP ∈ K) ∧ (∃ hQ : Q ≠ [], Q.head hQ ∈ K)) :=
    splitKBlocks_junctions K L
  have hBs_mem_ne : ∀ P ∈ Bs, P ≠ [] := fun P hP => splitKBlocks_mem_ne_nil K hP
  have hBs_mem_nd : ∀ P ∈ Bs, P.Nodup := fun P hP => (List.nodup_flatten.mp hBs_nd_flat).1 P hP
  have hBs_pos : 0 < Bs.length := List.length_pos_of_ne_nil hBs_ne
  have hBs0_head : ∀ h0 : Bs[0] ≠ [], Bs[0].head h0 = L.head hLne := by
    intro h0
    obtain ⟨P0, rest, hBs_eq⟩ := List.exists_cons_of_ne_nil hBs_ne
    obtain ⟨hP0ne, hP0head⟩ := splitKBlocks_head_eq K hLne hBs_eq
    have hEq0 : Bs[0] = P0 := by simp [hBs_eq]
    calc Bs[0].head h0 = P0.head hP0ne := by congr 1
      _ = L.head hLne := hP0head
  have hBsLast_last : ∀ hL' : Bs[Bs.length - 1] ≠ [], Bs[Bs.length - 1].getLast hL' = L.getLast hLne := by
    intro hL'
    have hEqL : Bs[Bs.length - 1] = Bs.getLast hBs_ne := (List.getLast_eq_getElem hBs_ne).symm
    have hLast_ne : Bs.getLast hBs_ne ≠ [] := hEqL ▸ hL'
    calc Bs[Bs.length - 1].getLast hL' = (Bs.getLast hBs_ne).getLast hLast_ne := by congr 1
      _ = L.getLast hLne := splitKBlocks_last_eq K hLne hBs_ne hLast_ne
  -- Total `K` and `I` counts in `L`.
  have hL_cntK : L.countP (fun v => decide (v ∈ K)) = K.card := by
    have heq : L.toFinset.filter (· ∈ K) = K := by
      ext v; simp only [Finset.mem_filter, List.mem_toFinset]
      exact ⟨fun ⟨_, hvK⟩ => hvK,
        fun hvK => ⟨hLcov v (fun h => hS.not_mem_K_of_mem_I hu0I (h ▸ hvK)), hvK⟩⟩
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hLnd.filter _)]
    have h3 : (L.filter (fun v => decide (v ∈ K))).toFinset = L.toFinset.filter (· ∈ K) := by
      ext v; simp
    rw [h3, heq]
  have hL_cntI : L.countP (fun v => decide (v ∈ I)) = I.card - 1 := by
    have heq : L.toFinset.filter (· ∈ I) = I.erase u0 := by
      ext v; simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_erase]
      exact ⟨fun ⟨hvL, hvI⟩ => ⟨fun h => hu0_not_L (h ▸ hvL), hvI⟩,
        fun ⟨hvu, hvI⟩ => ⟨hLcov v hvu, hvI⟩⟩
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hLnd.filter _)]
    have h3 : (L.filter (fun v => decide (v ∈ I))).toFinset = L.toFinset.filter (· ∈ I) := by
      ext v; simp
    rw [h3, heq, Finset.card_erase_of_mem hu0I]
  have hP_cntK : ∀ P ∈ Bs, P.countP (fun v => decide (v ∈ K)) = (P.toFinset.filter (· ∈ K)).card := by
    intro P hP
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((hBs_mem_nd P hP).filter _)]
    congr 1; ext v; simp
  -- Internal junction ends are in `K`.
  have hBs_junc_head : ∀ (i : ℕ) (hi : i < Bs.length), 0 < i →
      ∀ h : Bs[i] ≠ [], Bs[i].head h ∈ K := by
    intro i hi hi0 h
    have hj := (List.isChain_iff_getElem.mp hBs_junc (i - 1) (by omega)).2
    have hidx : i - 1 + 1 = i := by omega
    obtain ⟨h', hh'⟩ := hj
    have hEq : Bs[i] = Bs[i - 1 + 1]'(by omega) := by congr 1; omega
    have : Bs[i].head h = (Bs[i - 1 + 1]'(by omega)).head h' := by congr 1
    exact this ▸ hh'
  have hBs_junc_last : ∀ (i : ℕ) (hi : i < Bs.length), i + 1 < Bs.length →
      ∀ h : Bs[i] ≠ [], Bs[i].getLast h ∈ K := by
    intro i hi hilt h
    obtain ⟨h', hl'⟩ := (List.isChain_iff_getElem.mp hBs_junc i hilt).1
    exact hl'
  -- No block has both ends in `I` (else `Bs = [L]` and `|K| = |I| - 2`).
  have hBs_not_both_I : ∀ (i : ℕ) (hi : i < Bs.length) (hP : Bs[i] ≠ []),
      Bs[i].head hP ∈ K ∨ Bs[i].getLast hP ∈ K := by
    intro i hi hP
    by_cases hlen1 : Bs.length = 1
    · have hi0 : i = 0 := by omega
      subst hi0
      have hBeq : Bs = [Bs[0]] := list_eq_singleton_of_length_eq_one hlen1
      have hPL : Bs[0] = L := by
        have hf : Bs.flatten = Bs[0] := by conv_lhs => rw [hBeq]; simp
        exact hf.symm.trans hBs_flat
      by_contra hneither
      push Not at hneither
      have hhI : Bs[0].head hP ∈ I := (hS.mem_K_or_I _).resolve_left hneither.1
      have hlI : Bs[0].getLast hP ∈ I := (hS.mem_K_or_I _).resolve_left hneither.2
      obtain ⟨hchP, hnoKKP⟩ := hBs_props Bs[0] (List.getElem_mem hi)
      have hcnt := (alternating_block_counts hS Bs[0] hP hchP (hBs_mem_nd _ (List.getElem_mem hi))
        hnoKKP).2.2.2 ⟨hhI, hlI⟩
      rw [hPL, hL_cntK, hL_cntI] at hcnt
      omega
    · by_cases hi0 : 0 < i
      · exact Or.inl (hBs_junc_head i hi hi0 hP)
      · exact Or.inr (hBs_junc_last i hi (by omega) hP)
  -- Define `E_K` = union of `blockKEnds K P` across `P ∈ Bs`, and prove `|NK ∩ E_K|` lower bound!
  let E_K : Finset α := Bs.foldr (fun P acc => blockKEnds K P ∪ acc) ∅
  have hmem_EK : ∀ x, x ∈ E_K ↔ ∃ P ∈ Bs, x ∈ blockKEnds K P := by
    have hfold : ∀ (Ls : List (List α)) (x : α),
        x ∈ Ls.foldr (fun P acc => blockKEnds K P ∪ acc) ∅ ↔ ∃ P ∈ Ls, x ∈ blockKEnds K P := by
      intro Ls x; induction Ls with
      | nil => simp
      | cons P rest ih => simp [ih]
    exact hfold Bs
  let NK : Finset α := K.filter (G.Adj u0)
  have hNK_inter_EK : 1 + (if L.head hLne ∈ I then 1 else 0) + (if L.getLast hLne ∈ I then 1 else 0) ≤
      (NK ∩ E_K).card := by
    have hsum_sdiff : (K \ E_K).card ≤
        (Bs.map (fun P => (P.toFinset.filter (· ∈ K) \ blockKEnds K P).card)).sum := by
      have hsub : K \ E_K ⊆ Bs.foldr (fun P acc => (P.toFinset.filter (· ∈ K) \ blockKEnds K P) ∪ acc) ∅ := by
        intro x hx
        have hxK : x ∈ K := (Finset.mem_sdiff.mp hx).1
        have hxnotE : x ∉ E_K := (Finset.mem_sdiff.mp hx).2
        have hxL : x ∈ Bs.flatten := hBs_flat.symm ▸
          hLcov x (fun h => hS.not_mem_K_of_mem_I hu0I (h ▸ hxK))
        obtain ⟨P, hP, hxP⟩ := List.mem_flatten.mp hxL
        have hfold_mem : ∀ (Ls : List (List α)), P ∈ Ls →
            x ∈ Ls.foldr (fun Q acc => (Q.toFinset.filter (· ∈ K) \ blockKEnds K Q) ∪ acc) ∅ := by
          intro Ls hPLs
          induction Ls with
          | nil => simp at hPLs
          | cons Q rest ih =>
            rcases List.mem_cons.mp hPLs with rfl | hrest
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
                ⟨Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hxP, hxK⟩,
                 fun hxend => hxnotE ((hmem_EK x).mpr ⟨P, hP, hxend⟩)⟩)
            · exact Finset.mem_union_right _ (ih hrest)
        exact hfold_mem Bs hP
      have hcard_fold : ∀ (Ls : List (List α)),
          (Ls.foldr (fun P acc => (P.toFinset.filter (· ∈ K) \ blockKEnds K P) ∪ acc) ∅).card ≤
          (Ls.map (fun P => (P.toFinset.filter (· ∈ K) \ blockKEnds K P).card)).sum := by
        intro Ls; induction Ls with
        | nil => simp
        | cons P rest ih =>
          simp only [List.foldr_cons, List.map_cons, List.sum_cons]
          exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left ih _)
      exact le_trans (Finset.card_le_card hsub) (hcard_fold Bs)
    have hblock_bound : ∀ (i : Fin Bs.length),
        let P := Bs[i.1]
        have hP : P ≠ [] := hBs_mem_ne P (List.getElem_mem i.2)
        (P.toFinset.filter (· ∈ K) \ blockKEnds K P).card +
          (if P.head hP ∈ I then 1 else 0) + (if P.getLast hP ∈ I then 1 else 0) ≤
          P.countP (fun v => decide (v ∈ I)) := by
      intro i
      dsimp only
      have hPin : Bs[i.1] ∈ Bs := List.getElem_mem i.2
      have hP : Bs[i.1] ≠ [] := hBs_mem_ne Bs[i.1] hPin
      have hndP : Bs[i.1].Nodup := hBs_mem_nd Bs[i.1] hPin
      obtain ⟨hchP, hnoKKP⟩ := hBs_props Bs[i.1] hPin
      have hcnts := alternating_block_counts hS Bs[i.1] hP hchP hndP hnoKKP
      have hsdiff : (Bs[i.1].toFinset.filter (· ∈ K) \ blockKEnds K Bs[i.1]).card =
          Bs[i.1].countP (fun v => decide (v ∈ K)) -
            ((if Bs[i.1].head hP ∈ K then 1 else 0) + (if Bs[i.1].length ≥ 2 ∧ Bs[i.1].getLast hP ∈ K then 1 else 0)) := by
        rw [Finset.card_sdiff_of_subset (blockKEnds_subset_inter_K K hP), ← hP_cntK Bs[i.1] hPin,
          card_blockKEnds K hP hndP]
      rw [hsdiff]
      rcases hBs_not_both_I i.1 i.2 hP with hhK | hlK
      · rcases hS.mem_K_or_I (Bs[i.1].getLast hP) with hlK' | hlI
        · have h1 := (hcnts.1 ⟨hhK, hlK'⟩).2
          simp only [hS.not_mem_I_of_mem_K hhK, hS.not_mem_I_of_mem_K hlK', ↓reduceIte]
          omega
        · have h1 := (hcnts.2.1 ⟨hhK, hlI⟩).2
          simp only [hS.not_mem_I_of_mem_K hhK, hlI, ↓reduceIte]
          omega
      · rcases hS.mem_K_or_I (Bs[i.1].head hP) with hhK' | hhI
        · have h1 := (hcnts.1 ⟨hhK', hlK⟩).2
          simp only [hS.not_mem_I_of_mem_K hhK', hS.not_mem_I_of_mem_K hlK, ↓reduceIte]
          omega
        · have h1 := (hcnts.2.2.1 ⟨hhI, hlK⟩).2
          simp only [hhI, hS.not_mem_I_of_mem_K hlK, ↓reduceIte]
          omega
    have hsum_ineq := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin Bs.length)))
      (fun i _ => hblock_bound i)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_ineq
    have hsum_cI : ∑ i : Fin Bs.length, Bs[i.1].countP (fun v => decide (v ∈ I)) = I.card - 1 := by
      rw [← list_map_sum_eq_fin_sum Bs (fun P => P.countP (fun v => decide (v ∈ I))),
        ← List.countP_flatten, hBs_flat, hL_cntI]
    have hsum_Kdiff : ∑ i : Fin Bs.length, (Bs[i.1].toFinset.filter (· ∈ K) \ blockKEnds K Bs[i.1]).card =
        (Bs.map (fun P => (P.toFinset.filter (· ∈ K) \ blockKEnds K P).card)).sum :=
      (list_map_sum_eq_fin_sum Bs (fun P => (P.toFinset.filter (· ∈ K) \ blockKEnds K P).card)).symm
    have hhead_term : (if L.head hLne ∈ I then 1 else 0) ≤
        ∑ i : Fin Bs.length, (if Bs[i.1].head (hBs_mem_ne _ (List.getElem_mem i.2)) ∈ I then 1 else 0) := by
      have h0 := Finset.single_le_sum
        (f := fun i : Fin Bs.length => if Bs[i.1].head (hBs_mem_ne _ (List.getElem_mem i.2)) ∈ I then 1 else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, hBs_pos⟩ : Fin Bs.length))
      simpa [hBs0_head _] using h0
    have hlast_term : (if L.getLast hLne ∈ I then 1 else 0) ≤
        ∑ i : Fin Bs.length, (if Bs[i.1].getLast (hBs_mem_ne _ (List.getElem_mem i.2)) ∈ I then 1 else 0) := by
      have hLidx : Bs.length - 1 < Bs.length := by omega
      have hl := Finset.single_le_sum
        (f := fun i : Fin Bs.length => if Bs[i.1].getLast (hBs_mem_ne _ (List.getElem_mem i.2)) ∈ I then 1 else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨Bs.length - 1, hLidx⟩ : Fin Bs.length))
      simpa [hBsLast_last _] using hl
    have hsplit : NK.card = (NK ∩ E_K).card + (NK \ E_K).card :=
      (Finset.card_inter_add_card_sdiff NK E_K).symm
    have hsdiff_le : (NK \ E_K).card ≤ (K \ E_K).card :=
      Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.filter_subset _ K) Finset.Subset.rfl)
    have hIpos : 1 ≤ I.card := Finset.card_pos.mpr ⟨u0, hu0I⟩
    have hdeg' : I.card ≤ NK.card := by convert hdeg
    omega
  -- Now dispatch the 3 non-redundant endpoint configurations!
  by_cases hheadI : L.head hLne ∈ I
  · by_cases hlastI : L.getLast hLne ∈ I
    · -- **Case `b_K = 0`**: Both `L.head ∈ I` and `L.getLast ∈ I`, so `Bs.length ≥ 3`, `|NK ∩ E_K| ≥ 3`.
      have hlen3 : 3 ≤ Bs.length := by
        by_contra hlt
        have hge2 : 2 ≤ Bs.length := by
          by_contra hlt2
          have h1 : Bs.length = 1 := by omega
          have hBeq : Bs = [Bs[0]] := list_eq_singleton_of_length_eq_one h1
          have hPL : Bs[0] = L := by
            have hf : Bs.flatten = Bs[0] := by conv_lhs => rw [hBeq]; simp
            exact hf.symm.trans hBs_flat
          have h0 := hBs_not_both_I 0 (by omega) (hBs_mem_ne _ (List.getElem_mem (by omega)))
          rcases h0 with hhK | hlK
          · exact hS.not_mem_K_of_mem_I hheadI (hBs0_head _ ▸ hhK)
          · have hEq : Bs[0].getLast (hBs_mem_ne _ (List.getElem_mem (by omega))) = L.getLast hLne := by
              have hidx : 0 = Bs.length - 1 := by omega
              calc Bs[0].getLast _ = Bs[Bs.length - 1].getLast (hBs_mem_ne _ (List.getElem_mem (by omega))) := by
                    congr 1; congr 1
                _ = L.getLast hLne := hBsLast_last _
            exact hS.not_mem_K_of_mem_I hlastI (hEq ▸ hlK)
        have hlen2 : Bs.length = 2 := by omega
        cases hBeq : Bs with
        | nil => simp [hBeq] at hlen2
        | cons P0 rest =>
          cases rest with
          | nil => simp [hBeq] at hlen2
          | cons P1 rest2 =>
            cases rest2 with
            | cons _ _ => simp [hBeq] at hlen2
            | nil =>
              have hP0in : P0 ∈ Bs := by simp [hBeq]
              have hP1in : P1 ∈ Bs := by simp [hBeq]
              have hP0ne : P0 ≠ [] := hBs_mem_ne P0 hP0in
              have hP1ne : P1 ≠ [] := hBs_mem_ne P1 hP1in
              have hEq0 : Bs[0]'(by omega) = P0 := by simp [hBeq]
              have hEq1 : Bs[1]'(by omega) = P1 := by simp [hBeq]
              have hP0head : P0.head hP0ne ∈ I := by
                have := hBs0_head (hEq0.symm ▸ hP0ne)
                have hA : P0.head hP0ne = Bs[0].head (hEq0.symm ▸ hP0ne) := by congr 1; exact hEq0.symm
                rw [hA, this]; exact hheadI
              have hP0last : P0.getLast hP0ne ∈ K := by
                have := hBs_junc_last 0 (by omega) (by omega) (hEq0.symm ▸ hP0ne)
                have hA : P0.getLast hP0ne = Bs[0].getLast (hEq0.symm ▸ hP0ne) := by congr 1; exact hEq0.symm
                rw [hA]; exact this
              have hP1head : P1.head hP1ne ∈ K := by
                have := hBs_junc_head 1 (by omega) (by omega) (hEq1.symm ▸ hP1ne)
                have hA : P1.head hP1ne = Bs[1].head (hEq1.symm ▸ hP1ne) := by congr 1; exact hEq1.symm
                rw [hA]; exact this
              have hP1last : P1.getLast hP1ne ∈ I := by
                have hEqL : Bs[Bs.length - 1] = P1 := by simp [hBeq]
                have := hBsLast_last (hEqL.symm ▸ hP1ne)
                have hA : P1.getLast hP1ne = Bs[Bs.length - 1].getLast (hEqL.symm ▸ hP1ne) := by
                  congr 1; exact hEqL.symm
                rw [hA, this]; exact hlastI
              have hc0 := (alternating_block_counts hS P0 hP0ne
                (hBs_props P0 hP0in).1 (hBs_mem_nd P0 hP0in) (hBs_props P0 hP0in).2).2.2.1 ⟨hP0head, hP0last⟩
              have hc1 := (alternating_block_counts hS P1 hP1ne
                (hBs_props P1 hP1in).1 (hBs_mem_nd P1 hP1in) (hBs_props P1 hP1in).2).2.1 ⟨hP1head, hP1last⟩
              have hKtot : P0.countP (fun v => decide (v ∈ K)) + P1.countP (fun v => decide (v ∈ K)) = K.card := by
                rw [← hL_cntK, ← hBs_flat, hBeq]; simp
              have hItot : P0.countP (fun v => decide (v ∈ I)) + P1.countP (fun v => decide (v ∈ I)) = I.card - 1 := by
                rw [← hL_cntI, ← hBs_flat, hBeq]; simp
              omega
      have hcard3 : 3 ≤ (NK ∩ E_K).card := by simp [hheadI, hlastI] at hNK_inter_EK; omega
      have hblock0_card1 : (blockKEnds K Bs[0]).card = 1 := by
        have hP0ne : Bs[0] ≠ [] := hBs_mem_ne _ (List.getElem_mem (by omega))
        rw [card_blockKEnds K hP0ne (hBs_mem_nd _ (List.getElem_mem (by omega)))]
        have hhI : Bs[0].head hP0ne ∈ I := (hBs0_head hP0ne).symm ▸ hheadI
        have hlK : Bs[0].getLast hP0ne ∈ K := hBs_junc_last 0 (by omega) (by omega) hP0ne
        have hlen2 : Bs[0].length ≥ 2 := by
          cases h : Bs[0] with
          | nil => exact (hP0ne h).elim
          | cons a t =>
            cases t with
            | nil =>
              have h1 : a ∈ I := by simpa [h] using hhI
              have h2 : a ∈ K := by simpa [h] using hlK
              exact (hS.not_mem_K_of_mem_I h1 h2).elim
            | cons _ _ => simp
        simp [hS.not_mem_K_of_mem_I hhI, hlK, hlen2]
      have hblockL_card1 : (blockKEnds K Bs[Bs.length - 1]).card = 1 := by
        have hPLne : Bs[Bs.length - 1] ≠ [] := hBs_mem_ne _ (List.getElem_mem (by omega))
        rw [card_blockKEnds K hPLne (hBs_mem_nd _ (List.getElem_mem (by omega)))]
        have hlI : Bs[Bs.length - 1].getLast hPLne ∈ I := (hBsLast_last hPLne).symm ▸ hlastI
        have hhK : Bs[Bs.length - 1].head hPLne ∈ K := hBs_junc_head (Bs.length - 1) (by omega) (by omega) hPLne
        simp [hhK, hS.not_mem_K_of_mem_I hlI]
      have hlt0L : (blockKEnds K Bs[0] ∪ blockKEnds K Bs[Bs.length - 1]).card < (NK ∩ E_K).card := by
        have := Finset.card_union_le (blockKEnds K Bs[0]) (blockKEnds K Bs[Bs.length - 1])
        omega
      obtain ⟨x, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt0L
      have hxNK : x ∈ NK := (Finset.mem_inter.mp hx.1).1
      obtain ⟨Pm, hPmin, hxPm⟩ := (hmem_EK x).mp (Finset.mem_inter.mp hx.1).2
      obtain ⟨m, hm, hPmeq⟩ := List.getElem_of_mem hPmin
      subst hPmeq
      have hm0 : 0 < m := by
        by_contra h0; have hmEq : m = 0 := by omega
        exact hx.2 (Finset.mem_union_left _ (hmEq ▸ hxPm))
      have hmL : m + 1 < Bs.length := by
        by_contra hge; have hmEq : m = Bs.length - 1 := by omega
        exact hx.2 (Finset.mem_union_right _ (hmEq ▸ hxPm))
      have hcard_m : (blockKEnds K Bs[m]).card ≤ 2 := by
        rw [card_blockKEnds K (hBs_mem_ne _ (List.getElem_mem hm)) (hBs_mem_nd _ (List.getElem_mem hm))]
        split_ifs <;> omega
      obtain ⟨y, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card (by omega :
        (blockKEnds K Bs[m]).card < (NK ∩ E_K).card)
      have hyNK : y ∈ NK := (Finset.mem_inter.mp hy.1).1
      obtain ⟨Pj, hPjin, hyPj⟩ := (hmem_EK y).mp (Finset.mem_inter.mp hy.1).2
      obtain ⟨j, hj, hPjeq⟩ := List.getElem_of_mem hPjin
      subst hPjeq
      have hjm : j ≠ m := fun heq => hy.2 (heq ▸ hyPj)
      -- Decompose `Bs = Pfirst :: Mid ++ [Plast]`.
      let Pfirst := Bs[0]
      let Plast := Bs[Bs.length - 1]
      let Mid := (Bs.drop 1).take (Bs.length - 2)
      have hMid_len : Mid.length = Bs.length - 2 := by simp [Mid]; omega
      have hMid_get : ∀ (i : ℕ) (hi : i < Mid.length), Mid[i] = Bs[i + 1]'(by omega) := by
        intro i hi; simp only [Mid, List.getElem_take, List.getElem_drop]; congr 1; omega
      have hBs_decomp : Bs = Pfirst :: (Mid ++ [Plast]) := by
        apply List.ext_getElem
        · simp [hMid_len]; omega
        · intro i hi1 hi2
          cases i with
          | zero => simp [Pfirst]
          | succ i' =>
            simp only [List.getElem_cons_succ]
            by_cases hiM : i' < Mid.length
            · rw [List.getElem_append_left hiM, hMid_get i' hiM]
            · have hiEq : i' = Mid.length := by simp at hi2; omega
              rw [List.getElem_append_right (by omega)]
              simp only [hiEq, Nat.sub_self, List.getElem_singleton, Plast]
              congr 1; omega
      have hMid_KK : ∀ P ∈ Mid, ∃ hP : P ≠ [], P.IsChain G.Adj ∧ P.head hP ∈ K ∧ P.getLast hP ∈ K := by
        intro P hP
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hP
        rw [hMid_get i hi]
        have hiB : i + 1 < Bs.length := by omega
        have hPne := hBs_mem_ne _ (List.getElem_mem hiB)
        exact ⟨hPne, (hBs_props _ (List.getElem_mem hiB)).1,
          hBs_junc_head (i + 1) hiB (by omega) hPne, hBs_junc_last (i + 1) hiB (by omega) hPne⟩
      have hPf_ne : Pfirst ≠ [] := hBs_mem_ne Pfirst (List.getElem_mem (by omega))
      have hPf_ch : Pfirst.IsChain G.Adj := (hBs_props Pfirst (List.getElem_mem (by omega))).1
      have hPf_lK : Pfirst.getLast hPf_ne ∈ K := hBs_junc_last 0 (by omega) (by omega) hPf_ne
      have hPl_ne : Plast ≠ [] := hBs_mem_ne Plast (List.getElem_mem (by omega))
      have hPl_ch : Plast.IsChain G.Adj := (hBs_props Plast (List.getElem_mem (by omega))).1
      have hPl_hK : Plast.head hPl_ne ∈ K := hBs_junc_head (Bs.length - 1) (by omega) (by omega) hPl_ne
      let m' := m - 1
      have hm'_lt : m' < Mid.length := by omega
      have hMid_m' : Mid[m'] = Bs[m] := by rw [hMid_get m' hm'_lt]; congr 1; omega
      obtain ⟨hPm_ne, hPm_ch, hPm_hK, hPm_lK⟩ := hMid_KK (Mid[m']) (List.getElem_mem hm'_lt)
      by_cases hj0 : j = 0
      · -- Subcase `j = 0`: `LeftBs = [Pfirst]`, `RightBs = Qm :: (Mid.eraseIdx m' ++ [Plast])`.
        have hy_P0 : y ∈ blockKEnds K Pfirst := by simpa [Pfirst, hj0] using hyPj
        have hy_last : y = Pfirst.getLast hPf_ne := by
          obtain ⟨hyK, hyend⟩ := (mem_blockKEnds_iff K hPf_ne).mp hy_P0
          rcases hyend with hhd | hls
          · exfalso
            have hhI : Pfirst.head hPf_ne ∈ I := (hBs0_head hPf_ne).symm ▸ hheadI
            exact hS.not_mem_K_of_mem_I hhI (hhd ▸ hyK)
          · exact hls
        obtain ⟨Qm, hQm_perm, hQm_ne, hQm_ch, hQm_ends⟩ :=
          orient_block_first (Mid[m']) hPm_ne hPm_ch hPm_hK hPm_lK (hMid_m'.symm ▸ hxPm)
        let LeftBs := [Pfirst]
        let RightBs := Qm :: (Mid.eraseIdx m' ++ [Plast])
        have hperm_LR : (LeftBs ++ RightBs).flatten.Perm L := by
          rw [← hBs_flat, hBs_decomp]
          simp only [LeftBs, RightBs, List.singleton_append, List.flatten_cons, List.flatten_append]
          refine List.Perm.append_left Pfirst ?_
          have h1 : (Qm :: Mid.eraseIdx m').flatten.Perm (Mid[m'] :: Mid.eraseIdx m').flatten := by
            simp only [List.flatten_cons]; exact hQm_perm.append_right _
          have hMidP := h1.trans (flatten_perm_of_perm (perm_cons_eraseIdx Mid m' hm'_lt))
          simpa [List.append_assoc] using hMidP.append_right [Plast].flatten
        refine build_hamPath_splice_u0 hS.clique hLnd hu0_not_L hLcov LeftBs RightBs
          (List.cons_ne_nil Pfirst []) (List.cons_ne_nil Qm _) hperm_LR ?_ (by simp [LeftBs]) ?_ ?_ ?_
        · intro P hP
          rcases List.mem_append.mp hP with hL' | hR'
          · rw [List.mem_singleton.mp hL']; exact ⟨hPf_ne, hPf_ch⟩
          · rcases List.mem_cons.mp hR' with rfl | hR''
            · exact ⟨hQm_ne, hQm_ch⟩
            · rcases List.mem_append.mp hR'' with hM | hPl'
              · obtain ⟨h1, h2, _, _⟩ := hMid_KK P (List.mem_of_mem_eraseIdx hM); exact ⟨h1, h2⟩
              · rw [List.mem_singleton.mp hPl']; exact ⟨hPl_ne, hPl_ch⟩
        · refine isChain_junctions_of_ends K RightBs (fun idx hidx hpos => ?_) (fun idx hidx hilt => ?_)
          · cases idx with
            | zero => omega
            | succ k =>
              have hmem : RightBs[k + 1] ∈ Mid.eraseIdx m' ++ [Plast] := by
                simp only [RightBs, List.getElem_cons_succ]; exact List.getElem_mem (by simpa [RightBs] using hidx)
              rcases List.mem_append.mp hmem with hM | hPl'
              · obtain ⟨h1, _, h3, _⟩ := hMid_KK _ (List.mem_of_mem_eraseIdx hM); exact ⟨h1, h3⟩
              · rw [List.mem_singleton.mp hPl']; exact ⟨hPl_ne, hPl_hK⟩
          · cases idx with
            | zero => exact ⟨hQm_ne, (hQm_ends hQm_ne).2⟩
            | succ k =>
              have hltM : k < (Mid.eraseIdx m').length := by
                simp only [RightBs, List.length_cons, List.length_append, List.length_nil] at hilt; omega
              have hmem : RightBs[k + 1] ∈ Mid.eraseIdx m' := by
                simp only [RightBs, List.getElem_cons_succ, List.getElem_append_left hltM]
                exact List.getElem_mem hltM
              obtain ⟨h1, _, _, h4⟩ := hMid_KK _ (List.mem_of_mem_eraseIdx hmem); exact ⟨h1, h4⟩
        · intro _; simpa [LeftBs, ← hy_last] using (Finset.mem_filter.mp hyNK).2.symm
        · intro _; simpa [RightBs, (hQm_ends hQm_ne).1] using (Finset.mem_filter.mp hxNK).2
      · by_cases hjL : j = Bs.length - 1
        · -- Subcase `j = Bs.length - 1`: `LeftBs = Pfirst :: (Mid.eraseIdx m' ++ [Qm])`, `RightBs = [Plast]`.
          have hy_PL : y ∈ blockKEnds K Plast := by simpa [Plast, hjL] using hyPj
          have hy_head : y = Plast.head hPl_ne := by
            obtain ⟨hyK, hyend⟩ := (mem_blockKEnds_iff K hPl_ne).mp hy_PL
            rcases hyend with hhd | hls
            · exact hhd
            · exfalso
              have hlI : Plast.getLast hPl_ne ∈ I := (hBsLast_last hPl_ne).symm ▸ hlastI
              exact hS.not_mem_K_of_mem_I hlI (hls ▸ hyK)
          obtain ⟨Qm, hQm_perm, hQm_ne, hQm_ch, hQm_ends⟩ :=
            orient_block_last (Mid[m']) hPm_ne hPm_ch hPm_hK hPm_lK (hMid_m'.symm ▸ hxPm)
          let LeftBs := Pfirst :: (Mid.eraseIdx m' ++ [Qm])
          let RightBs := [Plast]
          have hperm_LR : (LeftBs ++ RightBs).flatten.Perm L := by
            rw [← hBs_flat, hBs_decomp]
            simp only [LeftBs, RightBs, List.cons_append, List.flatten_cons, List.flatten_append]
            refine List.Perm.append_left Pfirst ?_
            have h1 : (Mid.eraseIdx m' ++ [Qm]).flatten.Perm (Qm :: Mid.eraseIdx m').flatten := by
              simpa using List.perm_append_comm
            have h2 : (Qm :: Mid.eraseIdx m').flatten.Perm (Mid[m'] :: Mid.eraseIdx m').flatten := by
              simp only [List.flatten_cons]; exact hQm_perm.append_right _
            have hMidP := (h1.trans h2).trans (flatten_perm_of_perm (perm_cons_eraseIdx Mid m' hm'_lt))
            simpa [List.append_assoc] using hMidP.append_right [Plast].flatten
          refine build_hamPath_splice_u0 hS.clique hLnd hu0_not_L hLcov LeftBs RightBs
            (List.cons_ne_nil Pfirst _) (List.cons_ne_nil Plast []) hperm_LR ?_ ?_ (by simp [RightBs]) ?_ ?_
          · intro P hP
            rcases List.mem_append.mp hP with hL' | hR'
            · rcases List.mem_cons.mp hL' with rfl | hL''
              · exact ⟨hPf_ne, hPf_ch⟩
              · rcases List.mem_append.mp hL'' with hM | hQ
                · obtain ⟨h1, h2, _, _⟩ := hMid_KK P (List.mem_of_mem_eraseIdx hM); exact ⟨h1, h2⟩
                · rw [List.mem_singleton.mp hQ]; exact ⟨hQm_ne, hQm_ch⟩
            · rw [List.mem_singleton.mp hR']; exact ⟨hPl_ne, hPl_ch⟩
          · refine isChain_junctions_of_ends K LeftBs (fun idx hidx hpos => ?_) (fun idx hidx hilt => ?_)
            · cases idx with
              | zero => omega
              | succ k =>
                have hmem : LeftBs[k + 1] ∈ Mid.eraseIdx m' ++ [Qm] := by
                  simp only [LeftBs, List.getElem_cons_succ]; exact List.getElem_mem (by simpa [LeftBs] using hidx)
                rcases List.mem_append.mp hmem with hM | hQ
                · obtain ⟨h1, _, h3, _⟩ := hMid_KK _ (List.mem_of_mem_eraseIdx hM); exact ⟨h1, h3⟩
                · rw [List.mem_singleton.mp hQ]; exact ⟨hQm_ne, (hQm_ends hQm_ne).1⟩
            · cases idx with
              | zero => exact ⟨hPf_ne, hPf_lK⟩
              | succ k =>
                have hltM : k < (Mid.eraseIdx m').length := by
                  simp only [LeftBs, List.length_cons, List.length_append, List.length_nil] at hilt; omega
                have hmem : LeftBs[k + 1] ∈ Mid.eraseIdx m' := by
                  simp only [LeftBs, List.getElem_cons_succ, List.getElem_append_left hltM]
                  exact List.getElem_mem hltM
                obtain ⟨h1, _, _, h4⟩ := hMid_KK _ (List.mem_of_mem_eraseIdx hmem); exact ⟨h1, h4⟩
          · intro h1
            have hlastL : LeftBs.getLast (List.cons_ne_nil Pfirst _) = Qm := by
              dsimp [LeftBs]
              rw [List.getLast_cons (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil Qm []))]
              simp
            have hEq : (LeftBs.getLast (List.cons_ne_nil Pfirst _)).getLast h1 = x := by
              calc (LeftBs.getLast (List.cons_ne_nil Pfirst _)).getLast h1
                  = Qm.getLast hQm_ne := by congr 1
                _ = x := (hQm_ends hQm_ne).2
            rw [hEq]; exact (Finset.mem_filter.mp hxNK).2.symm
          · intro _; simpa [RightBs, ← hy_head] using (Finset.mem_filter.mp hyNK).2
        · -- Subcase `0 < j < Bs.length - 1`, `j ≠ m`: BOTH `Bs[m]` and `Bs[j]` lie in `Mid`.
          let j0 := j - 1
          have hj0_lt : j0 < Mid.length := by omega
          have hMid_j0 : Mid[j0] = Bs[j] := by rw [hMid_get j0 hj0_lt]; congr 1; omega
          let Mid' := Mid.eraseIdx m'
          have hj_in_Mid' : Mid[j0] ∈ Mid' := by
            have hne_idx : j0 ≠ m' := by omega
            rw [show Mid' = Mid.take m' ++ Mid.drop (m' + 1) from List.eraseIdx_eq_take_drop_succ Mid m']
            by_cases hlt : j0 < m'
            · refine List.mem_append_left _ ?_
              have : (Mid.take m')[j0]'(by simp; omega) = Mid[j0] := List.getElem_take
              rw [← this]; exact List.getElem_mem _
            · refine List.mem_append_right _ ?_
              have hidx : j0 - (m' + 1) < (Mid.drop (m' + 1)).length := by simp; omega
              have : (Mid.drop (m' + 1))[j0 - (m' + 1)]'hidx = Mid[j0] := by
                rw [List.getElem_drop]; congr 1; omega
              rw [← this]; exact List.getElem_mem _
          obtain ⟨j', hj'_lt, hj'_eq⟩ := List.getElem_of_mem hj_in_Mid'
          let Rest := Mid'.eraseIdx j'
          have hRest_sub : ∀ P ∈ Rest, P ∈ Mid :=
            fun P hP => List.mem_of_mem_eraseIdx (List.mem_of_mem_eraseIdx hP)
          have hPerm_Mid : (Mid[m'] :: Mid'[j'] :: Rest).Perm Mid :=
            ((perm_cons_eraseIdx Mid' j' hj'_lt).cons Mid[m']).trans (perm_cons_eraseIdx Mid m' hm'_lt)
          obtain ⟨hPj_ne, hPj_ch, hPj_hK, hPj_lK⟩ := hMid_KK (Mid[j0]) (List.getElem_mem hj0_lt)
          obtain ⟨Qm, hQm_perm, hQm_ne, hQm_ch, hQm_ends⟩ :=
            orient_block_last (Mid[m']) hPm_ne hPm_ch hPm_hK hPm_lK (hMid_m'.symm ▸ hxPm)
          obtain ⟨Qj, hQj_perm, hQj_ne, hQj_ch, hQj_ends⟩ :=
            orient_block_first (Mid[j0]) hPj_ne hPj_ch hPj_hK hPj_lK (hMid_j0.symm ▸ hyPj)
          let LeftBs := [Pfirst, Qm]
          let RightBs := Qj :: (Rest ++ [Plast])
          have hperm_LR : (LeftBs ++ RightBs).flatten.Perm L := by
            rw [← hBs_flat, hBs_decomp]
            simp only [LeftBs, RightBs, List.cons_append, List.nil_append,
              List.flatten_cons, List.flatten_append]
            refine List.Perm.append_left Pfirst ?_
            have h1 : (Qm ++ (Qj ++ Rest.flatten)).Perm (Mid[m'] ++ (Mid'[j'] ++ Rest.flatten)) :=
              hQm_perm.append ((hj'_eq.symm ▸ hQj_perm).append (List.Perm.refl _))
            have hMidP := h1.trans (by simpa [List.flatten_cons] using flatten_perm_of_perm hPerm_Mid)
            simpa [List.append_assoc] using hMidP.append_right [Plast].flatten
          refine build_hamPath_splice_u0 hS.clique hLnd hu0_not_L hLcov LeftBs RightBs
            (List.cons_ne_nil Pfirst [Qm]) (List.cons_ne_nil Qj _) hperm_LR ?_ ?_ ?_ ?_ ?_
          · intro P hP
            rcases List.mem_append.mp hP with hL' | hR'
            · rcases List.mem_cons.mp hL' with rfl | hQ
              · exact ⟨hPf_ne, hPf_ch⟩
              · rw [List.mem_singleton.mp hQ]; exact ⟨hQm_ne, hQm_ch⟩
            · rcases List.mem_cons.mp hR' with rfl | hR''
              · exact ⟨hQj_ne, hQj_ch⟩
              · rcases List.mem_append.mp hR'' with hR3 | hPl'
                · obtain ⟨h1, h2, _, _⟩ := hMid_KK P (hRest_sub P hR3); exact ⟨h1, h2⟩
                · rw [List.mem_singleton.mp hPl']; exact ⟨hPl_ne, hPl_ch⟩
          · rw [List.isChain_cons_cons]
            exact ⟨⟨⟨hPf_ne, hPf_lK⟩, ⟨hQm_ne, (hQm_ends hQm_ne).1⟩⟩, by simp⟩
          · refine isChain_junctions_of_ends K RightBs (fun idx hidx hpos => ?_) (fun idx hidx hilt => ?_)
            · cases idx with
              | zero => omega
              | succ k =>
                have hmem : RightBs[k + 1] ∈ Rest ++ [Plast] := by
                  simp only [RightBs, List.getElem_cons_succ]; exact List.getElem_mem (by simpa [RightBs] using hidx)
                rcases List.mem_append.mp hmem with hR3 | hPl'
                · obtain ⟨h1, _, h3, _⟩ := hMid_KK _ (hRest_sub _ hR3); exact ⟨h1, h3⟩
                · rw [List.mem_singleton.mp hPl']; exact ⟨hPl_ne, hPl_hK⟩
            · cases idx with
              | zero => exact ⟨hQj_ne, (hQj_ends hQj_ne).2⟩
              | succ k =>
                have hltR : k < Rest.length := by
                  simp only [RightBs, List.length_cons, List.length_append, List.length_nil] at hilt; omega
                have hmem : RightBs[k + 1] ∈ Rest := by
                  simp only [RightBs, List.getElem_cons_succ, List.getElem_append_left hltR]
                  exact List.getElem_mem hltR
                obtain ⟨h1, _, _, h4⟩ := hMid_KK _ (hRest_sub _ hmem); exact ⟨h1, h4⟩
          · intro _; simpa [LeftBs, (hQm_ends hQm_ne).2] using (Finset.mem_filter.mp hxNK).2.symm
          · intro _; simpa [RightBs, (hQj_ends hQj_ne).1] using (Finset.mem_filter.mp hyNK).2
    · -- **Case `b_K = 1` (`L.head ∈ I`, `L.getLast ∈ K`)**: `|NK ∩ E_K| ≥ 2`, `Bs[0]` has 1 end, pick `m ≥ 1`!
      have hlastK : L.getLast hLne ∈ K := (hS.mem_K_or_I _).resolve_right hlastI
      have hcard2 : 2 ≤ (NK ∩ E_K).card := by simp [hheadI, hlastI] at hNK_inter_EK; omega
      have hlen2 : 2 ≤ Bs.length := by
        by_contra hlt
        have h1 : Bs.length = 1 := by omega
        have hBeq : Bs = [Bs[0]] := list_eq_singleton_of_length_eq_one h1
        have hP0ne : Bs[0] ≠ [] := hBs_mem_ne _ (List.getElem_mem (by omega))
        have hcard1 : (blockKEnds K Bs[0]).card ≤ 1 := by
          rw [card_blockKEnds K hP0ne (hBs_mem_nd _ (List.getElem_mem (by omega)))]
          have hhI : Bs[0].head hP0ne ∈ I := (hBs0_head hP0ne).symm ▸ hheadI
          simp only [hS.not_mem_K_of_mem_I hhI, ↓reduceIte]; split_ifs <;> omega
        have hEK_eq : E_K = blockKEnds K Bs[0] := by
          change Bs.foldr (fun P acc => blockKEnds K P ∪ acc) ∅ = blockKEnds K Bs[0]
          conv_lhs => rw [hBeq]
          simp
        have hle : (NK ∩ E_K).card ≤ E_K.card := Finset.card_le_card Finset.inter_subset_right
        have hEK_le1 : E_K.card ≤ 1 := hEK_eq.symm ▸ hcard1
        omega
      have hblock0_card1 : (blockKEnds K Bs[0]).card = 1 := by
        have hP0ne : Bs[0] ≠ [] := hBs_mem_ne _ (List.getElem_mem (by omega))
        rw [card_blockKEnds K hP0ne (hBs_mem_nd _ (List.getElem_mem (by omega)))]
        have hhI : Bs[0].head hP0ne ∈ I := (hBs0_head hP0ne).symm ▸ hheadI
        have hlK : Bs[0].getLast hP0ne ∈ K := hBs_junc_last 0 (by omega) (by omega) hP0ne
        have hlen2' : Bs[0].length ≥ 2 := by
          cases h : Bs[0] with
          | nil => exact (hP0ne h).elim
          | cons a t =>
            cases t with
            | nil =>
              have h1 : a ∈ I := by simpa [h] using hhI
              have h2 : a ∈ K := by simpa [h] using hlK
              exact (hS.not_mem_K_of_mem_I h1 h2).elim
            | cons _ _ => simp
        simp [hS.not_mem_K_of_mem_I hhI, hlK, hlen2']
      obtain ⟨x, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card (by omega :
        (blockKEnds K Bs[0]).card < (NK ∩ E_K).card)
      have hxNK : x ∈ NK := (Finset.mem_inter.mp hx.1).1
      obtain ⟨Pm, hPmin, hxPm⟩ := (hmem_EK x).mp (Finset.mem_inter.mp hx.1).2
      obtain ⟨m, hm, hPmeq⟩ := List.getElem_of_mem hPmin
      subst hPmeq
      have hm0 : 0 < m := by
        by_contra h0; have hmEq : m = 0 := by omega
        subst hmEq; exact hx.2 hxPm
      have htail_KK : ∀ (i : ℕ) (hi : i < Bs.length), 0 < i →
          ∃ h : Bs[i] ≠ [], Bs[i].IsChain G.Adj ∧ Bs[i].head h ∈ K ∧ Bs[i].getLast h ∈ K := by
        intro i hi hi0
        have hne := hBs_mem_ne _ (List.getElem_mem hi)
        refine ⟨hne, (hBs_props _ (List.getElem_mem hi)).1, hBs_junc_head i hi hi0 hne, ?_⟩
        by_cases hilt : i + 1 < Bs.length
        · exact hBs_junc_last i hi hilt hne
        · have hiEq : i = Bs.length - 1 := by omega
          have hLne' : Bs[Bs.length - 1] ≠ [] := hiEq ▸ hne
          have hEq : Bs[i].getLast hne = Bs[Bs.length - 1].getLast hLne' := by
            congr 1; congr 1
          rw [hEq, hBsLast_last hLne']; exact hlastK
      obtain ⟨hPm_ne, hPm_ch, hPm_hK, hPm_lK⟩ := htail_KK m hm hm0
      obtain ⟨Qm, hQm_perm, hQm_ne, hQm_ch, hQm_ends⟩ :=
        orient_block_last Bs[m] hPm_ne hPm_ch hPm_hK hPm_lK hxPm
      let Tail := Bs.drop 1
      have hTail_len : Tail.length = Bs.length - 1 := List.length_drop
      have hTail_get : ∀ (i : ℕ) (hi : i < Tail.length), Tail[i] = Bs[i + 1]'(by omega) := by
        intro i hi; simp only [Tail, List.getElem_drop]; congr 1; omega
      have hBs_cons : Bs = Bs[0] :: Tail := by
        apply List.ext_getElem
        · simp [hTail_len]; omega
        · intro i hi1 hi2
          cases i with
          | zero => rfl
          | succ k => simp only [List.getElem_cons_succ]; exact (hTail_get k (by simp at hi2; omega)).symm
      let m' := m - 1
      have hm'_lt : m' < Tail.length := by omega
      have hTail_m' : Tail[m'] = Bs[m] := by rw [hTail_get m' hm'_lt]; congr 1; omega
      let Bs' := Bs[0] :: (Tail.eraseIdx m' ++ [Qm])
      have hperm' : Bs'.flatten.Perm L := by
        rw [← hBs_flat]
        conv_rhs => rw [hBs_cons]
        simp only [Bs', List.flatten_cons, List.flatten_append]
        refine List.Perm.append_left Bs[0] ?_
        have h1 : (Tail.eraseIdx m' ++ [Qm]).flatten.Perm (Qm :: Tail.eraseIdx m').flatten := by
          simpa using List.perm_append_comm
        have h2 : (Qm :: Tail.eraseIdx m').flatten.Perm (Tail[m'] :: Tail.eraseIdx m').flatten := by
          simp only [List.flatten_cons]; exact (hTail_m'.symm ▸ hQm_perm).append_right _
        simpa [List.flatten_append, List.flatten_cons] using
          (h1.trans h2).trans (flatten_perm_of_perm (perm_cons_eraseIdx Tail m' hm'_lt))
      have hTail_mem_KK : ∀ P ∈ Tail, ∃ hP : P ≠ [], P.IsChain G.Adj ∧ P.head hP ∈ K ∧ P.getLast hP ∈ K := by
        intro P hP
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hP
        rw [hTail_get i hi]; exact htail_KK (i + 1) (by omega) (by omega)
      refine build_hamPath_append_u0 hS.clique hLnd hu0_not_L hLcov Bs' (List.cons_ne_nil Bs[0] _) hperm' ?_ ?_ ?_
      · intro P hP
        rcases List.mem_cons.mp hP with rfl | hP'
        · exact ⟨hBs_mem_ne _ (List.getElem_mem (by omega)), (hBs_props _ (List.getElem_mem (by omega))).1⟩
        · rcases List.mem_append.mp hP' with hT | hQ
          · obtain ⟨h1, h2, _, _⟩ := hTail_mem_KK P (List.mem_of_mem_eraseIdx hT); exact ⟨h1, h2⟩
          · rw [List.mem_singleton.mp hQ]; exact ⟨hQm_ne, hQm_ch⟩
      · refine isChain_junctions_of_ends K Bs' (fun idx hidx hpos => ?_) (fun idx hidx hilt => ?_)
        · cases idx with
          | zero => omega
          | succ k =>
            have hmem : Bs'[k + 1] ∈ Tail.eraseIdx m' ++ [Qm] := by
              simp only [Bs', List.getElem_cons_succ]; exact List.getElem_mem (by simpa [Bs'] using hidx)
            rcases List.mem_append.mp hmem with hT | hQ
            · obtain ⟨h1, _, h3, _⟩ := hTail_mem_KK _ (List.mem_of_mem_eraseIdx hT); exact ⟨h1, h3⟩
            · rw [List.mem_singleton.mp hQ]; exact ⟨hQm_ne, (hQm_ends hQm_ne).1⟩
        · cases idx with
          | zero =>
            have h0ne : Bs[0] ≠ [] := hBs_mem_ne Bs[0] (List.getElem_mem hBs_pos)
            exact ⟨h0ne, hBs_junc_last 0 hBs_pos (by omega) h0ne⟩
          | succ k =>
            have hltT : k < (Tail.eraseIdx m').length := by
              simp only [Bs', List.length_cons, List.length_append, List.length_nil] at hilt; omega
            have hmem : Bs'[k + 1] ∈ Tail.eraseIdx m' := by
              simp only [Bs', List.getElem_cons_succ, List.getElem_append_left hltT]
              exact List.getElem_mem hltT
            obtain ⟨h1, _, _, h4⟩ := hTail_mem_KK _ (List.mem_of_mem_eraseIdx hmem); exact ⟨h1, h4⟩
      · intro hlast
        have hlastB : Bs'.getLast (List.cons_ne_nil Bs[0] _) = Qm := by
          dsimp [Bs']
          rw [List.getLast_cons (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil Qm []))]
          simp
        have hEq : (Bs'.getLast (List.cons_ne_nil Bs[0] _)).getLast hlast = x := by
          calc (Bs'.getLast (List.cons_ne_nil Bs[0] _)).getLast hlast
              = Qm.getLast hQm_ne := by congr 1
            _ = x := (hQm_ends hQm_ne).2
        rw [hEq]; exact (Finset.mem_filter.mp hxNK).2.symm
  · -- **Case `b_K = 2` (`L.head ∈ K` and `L.getLast ∈ K`)** (since `horient` excludes `L.getLast ∈ I`).
    have hheadK : L.head hLne ∈ K := (hS.mem_K_or_I _).resolve_right hheadI
    have hlastI : L.getLast hLne ∉ I := fun hlI => hheadI (horient hlI)
    have hlastK : L.getLast hLne ∈ K := (hS.mem_K_or_I _).resolve_right hlastI
    have hcard1 : 1 ≤ (NK ∩ E_K).card := by
      simp only [hheadI, hlastI, ↓reduceIte] at hNK_inter_EK; omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (NK ∩ E_K).card)
    have hxNK : x ∈ NK := (Finset.mem_inter.mp hx).1
    obtain ⟨Pm, hPmin, hxPm⟩ := (hmem_EK x).mp (Finset.mem_inter.mp hx).2
    obtain ⟨m, hm, hPmeq⟩ := List.getElem_of_mem hPmin
    subst hPmeq
    have hall_KK : ∀ (i : ℕ) (hi : i < Bs.length),
        ∃ h : Bs[i] ≠ [], Bs[i].IsChain G.Adj ∧ Bs[i].head h ∈ K ∧ Bs[i].getLast h ∈ K := by
      intro i hi
      have hne := hBs_mem_ne _ (List.getElem_mem hi)
      refine ⟨hne, (hBs_props _ (List.getElem_mem hi)).1, ?_, ?_⟩
      · by_cases hi0 : 0 < i
        · exact hBs_junc_head i hi hi0 hne
        · have hiEq : i = 0 := by omega
          have h0ne : Bs[0] ≠ [] := hiEq ▸ hne
          have hEq : Bs[i].head hne = Bs[0].head h0ne := by congr 1; congr 1
          rw [hEq, hBs0_head h0ne]; exact hheadK
      · by_cases hilt : i + 1 < Bs.length
        · exact hBs_junc_last i hi hilt hne
        · have hiEq : i = Bs.length - 1 := by omega
          have hLne' : Bs[Bs.length - 1] ≠ [] := hiEq ▸ hne
          have hEq : Bs[i].getLast hne = Bs[Bs.length - 1].getLast hLne' := by congr 1; congr 1
          rw [hEq, hBsLast_last hLne']; exact hlastK
    obtain ⟨hPm_ne, hPm_ch, hPm_hK, hPm_lK⟩ := hall_KK m hm
    obtain ⟨Qm, hQm_perm, hQm_ne, hQm_ch, hQm_ends⟩ :=
      orient_block_last Bs[m] hPm_ne hPm_ch hPm_hK hPm_lK hxPm
    let Bs' := Bs.eraseIdx m ++ [Qm]
    have hperm' : Bs'.flatten.Perm L := by
      rw [← hBs_flat]
      have h1 : (Bs.eraseIdx m ++ [Qm]).flatten.Perm (Qm :: Bs.eraseIdx m).flatten := by
        simpa using List.perm_append_comm
      have h2 : (Qm :: Bs.eraseIdx m).flatten.Perm (Bs[m] :: Bs.eraseIdx m).flatten := by
        simp only [List.flatten_cons]; exact hQm_perm.append_right _
      exact (h1.trans h2).trans (flatten_perm_of_perm (perm_cons_eraseIdx Bs m hm))
    have hBs_mem_KK : ∀ P ∈ Bs, ∃ hP : P ≠ [], P.IsChain G.Adj ∧ P.head hP ∈ K ∧ P.getLast hP ∈ K := by
      intro P hP
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hP
      exact hall_KK i hi
    refine build_hamPath_append_u0 hS.clique hLnd hu0_not_L hLcov Bs'
      (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil Qm [])) hperm' ?_ ?_ ?_
    · intro P hP
      rcases List.mem_append.mp hP with hB | hQ
      · obtain ⟨h1, h2, _, _⟩ := hBs_mem_KK P (List.mem_of_mem_eraseIdx hB); exact ⟨h1, h2⟩
      · rw [List.mem_singleton.mp hQ]; exact ⟨hQm_ne, hQm_ch⟩
    · refine isChain_junctions_of_ends K Bs' (fun idx hidx _ => ?_) (fun idx hidx _ => ?_)
      · rcases List.mem_append.mp (List.getElem_mem hidx) with hB | hQ
        · obtain ⟨h1, _, h3, _⟩ := hBs_mem_KK _ (List.mem_of_mem_eraseIdx hB); exact ⟨h1, h3⟩
        · rw [List.mem_singleton.mp hQ]; exact ⟨hQm_ne, (hQm_ends hQm_ne).1⟩
      · rcases List.mem_append.mp (List.getElem_mem hidx) with hB | hQ
        · obtain ⟨h1, _, _, h4⟩ := hBs_mem_KK _ (List.mem_of_mem_eraseIdx hB); exact ⟨h1, h4⟩
        · rw [List.mem_singleton.mp hQ]
          exact ⟨hQm_ne, (hQm_ends hQm_ne).2.symm ▸ (Finset.mem_filter.mp hxNK).1⟩
    · intro hlast
      have hlastB : Bs'.getLast (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil Qm [])) = Qm := by
        simp [Bs']
      have hEq : (Bs'.getLast (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil Qm []))).getLast hlast = x := by
        calc (Bs'.getLast _).getLast hlast = Qm.getLast hQm_ne := by congr 1
          _ = x := (hQm_ends hQm_ne).2
      rw [hEq]; exact (Finset.mem_filter.mp hxNK).2.symm

/-- **High-Degree Independent-Vertex Reinsertion Lemma**:
In a split graph `G = (K, I)` with `|I| ≤ |K|`, if `u₀ ∈ I` has `|N_K(u₀)| ≥ |I|` and `G - u₀`
has a Hamiltonian path, then `G` has a Hamiltonian path. -/
theorem split_high_deg_reinsertion
    {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {G : SimpleGraph α} {K I : Finset α} (hS : IsSplitGraph G K I)
    (hIK : I.card ≤ K.card) {u0 : α} (hu0I : u0 ∈ I)
    (hdeg : open scoped Classical in I.card ≤ (K.filter (G.Adj u0)).card)
    (hham : HasHamiltonianPath (G.induce ({u0}ᶜ : Set α))) :
    HasHamiltonianPath G := by
  obtain ⟨L, hLne, hLnd, hLch, hu0_not_L, hLcov⟩ := hamPath_delete_to_list hham
  by_cases h : L.getLast hLne ∈ I → L.head hLne ∈ I
  · exact split_reinsert_from_list_oriented hS hIK hu0I hdeg hLne hLnd hLch hu0_not_L hLcov h
  · push Not at h
    obtain ⟨hlastI, hhead_not_I⟩ := h
    obtain ⟨hrev_ne, hrev_ch, hrev_head, hrev_last⟩ := reverse_block_props hLne hLch
    exact split_reinsert_from_list_oriented hS hIK hu0I hdeg hrev_ne
      (List.nodup_reverse.mpr hLnd) hrev_ch
      (fun hm => hu0_not_L (List.mem_reverse.mp hm))
      (fun v hv => List.mem_reverse.mpr (hLcov v hv))
      (fun _ => hrev_head.symm ▸ hlastI)

end WOW199
